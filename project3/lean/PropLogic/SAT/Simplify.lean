/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Models

/-!
# Eager simplification and the Substitution Lemma  —  LEAN PROJECT 3

One proof in this file has been replaced by `sorry`, marked

    EXERCISE 2

with a hint.  Restore it.  Do not change any definition or theorem statement.
The sharp form of **Lemma 8**, `value_substE`, is left intact directly above it:
it is both the model and the lemma the proof needs.

Exercise numbers run 1--4 across the four assigned modules and follow the
handout's order, which is roughly increasing difficulty and is deliberately
*not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the four `#print axioms`
lines listed in the handout mention only `propext`, `Classical.choice` and
`Quot.sound`.

This file formalizes the paragraph *Eager simplification* of §2.5 ("SAT
Solving") of the notes: the smart constructors `∘(φ₁, φ₂)`, the eager
substitution `φ[p → c]`, and the Substitution Lemma (**Lemma 8**).  Numbering
refers to the course notes (`main.pdf`).

## Why a new type `EFml`

The notes' `φ[p → c]` does *not* land in `Form`.  Substituting `p ↦ T` into the
formula `p` yields the symbol `T`, and `T`, `F` are not in the alphabet of
§2.1; the notes acknowledge this with "by abuse of notation, we let
`φ` denote either elements from `Form` or `T` and `F`".  We make that abuse
honest with `EFml P`, the formulas extended by two constants.  It is deliberately
introduced *here* rather than in `Syntax/`, because it is an artifact of SAT
solving and not part of the object language: `Fml.toE` embeds the real syntax
into it, and `value_toE` says the embedding is semantics-preserving, so nothing
about `Fml` changes.

## The smart constructors

The notes give a simplification table for each connective; `negS`, `orS`,
`andS`, `impS` and `iffS` below are those tables.  Two points about the
correspondence.

**Totality is enforced, not assumed.**  Each table has to cover every pairing of
`Form` with the two constants — the `→` table, for instance, needs `→(p, T) = T`
just as much as it needs `→(F, φ₂) = T`, since the general row requires both
arguments in `Form` and `T ∉ Form`.  Writing the constructors as Lean functions
over `EFml P` makes that a compiler obligation: the case-splits below are checked
exhaustive, so no input is left without a value.

**`↔` is not a connective of this logic.**  `Conn` in `Syntax/Basic.lean` has
exactly `∧`, `∨`, `→`, matching the alphabet of §2.1; `↔` is the
abbreviation `((φ₁ → φ₂) ∧ (φ₂ → φ₁))`, as the notes say when they give its
table.  So `EFml` has no `↔` node and `substE` never meets one; `iffS` is the
notes' table as a function of the two simplified sides, and `value_iffS_abbrev`
says it agrees with simplifying the abbreviation with `impS` and `andS`.  Its
first and seventh rows compare formulas syntactically (`φ₁ = φ₂`,
`φ₂ = (¬φ₁)`), which is why `EFml` derives `DecidableEq`.

## The sharp form of the Substitution Lemma

The notes state **Lemma 8** as `v ⊨ φ` iff `v \ {p} ⊨ φ[p → v(p)]`,
where `v \ {p}` is an assignment that simply does not mention `p`.  Since an
`Assign P` here is a total function, "does not mention `p`" is a property of the
*formula*, not of the assignment.  So we prove the sharper, assignment-free
equation `value_substE`:

  `EFml.value v (substE φ p c) = EFml.value (Function.update v p c) φ`

which holds for *every* `v` and makes no side condition at all, and separately
prove `vars_substE`, that `p` really has disappeared from the result.  The
notes' own phrasing is then the corollary `substitution_lemma`, where `v \ {p}`
is modelled as any `w` agreeing with `v` off `p`.
-/

namespace PropLogic

universe u

variable {P : Type u}

/-! ## Formulas extended with the constants `T` and `F` -/

/-- Formulas extended with the constants `T` and `F`: the codomain of eager
simplification.  This is the notes' "abuse of notation" made
explicit; see the module docstring. -/
inductive EFml (P : Type u) where
  | const (b : Bool)
  | atom (p : P)
  | neg (φ : EFml P)
  | bin (c : Conn) (φ₁ φ₂ : EFml P)
  deriving Repr, DecidableEq

namespace EFml

/-- The value of an extended formula under an assignment:
**Definition 6**, with the extra clause `v[c] = c` for a constant. -/
def value (v : Assign P) : EFml P → Bool
  | .const b => b
  | .atom p => v p
  | .neg φ => !(value v φ)
  | .bin .and φ₁ φ₂ => value v φ₁ && value v φ₂
  | .bin .or φ₁ φ₂ => value v φ₁ || value v φ₂
  | .bin .imp φ₁ φ₂ => !(value v φ₁) || value v φ₂

@[simp] theorem value_const (v : Assign P) (b : Bool) : value v (.const b) = b := rfl

@[simp] theorem value_atom (v : Assign P) (p : P) : value v (.atom p) = v p := rfl

@[simp] theorem value_neg (v : Assign P) (φ : EFml P) : value v (.neg φ) = !(value v φ) := rfl

@[simp] theorem value_and (v : Assign P) (φ₁ φ₂ : EFml P) :
    value v (.bin .and φ₁ φ₂) = (value v φ₁ && value v φ₂) := rfl

@[simp] theorem value_or (v : Assign P) (φ₁ φ₂ : EFml P) :
    value v (.bin .or φ₁ φ₂) = (value v φ₁ || value v φ₂) := rfl

@[simp] theorem value_imp (v : Assign P) (φ₁ φ₂ : EFml P) :
    value v (.bin .imp φ₁ φ₂) = (!(value v φ₁) || value v φ₂) := rfl

/-- `v` satisfies an extended formula — **Definition 5**
transported along **Lemma 4**. -/
def Sat (v : Assign P) (φ : EFml P) : Prop := value v φ = true

/-- An extended formula is satisfiable when some assignment satisfies it —
**Definition 10**. -/
def Satisfiable (φ : EFml P) : Prop := ∃ v : Assign P, Sat v φ

theorem sat_iff_value (v : Assign P) (φ : EFml P) : Sat v φ ↔ value v φ = true := Iff.rfl

theorem satisfiable_iff (φ : EFml P) : Satisfiable φ ↔ ∃ v : Assign P, value v φ = true := Iff.rfl

end EFml

/-! ## The embedding of the real syntax -/

/-- The inclusion `Form ↪ Form ∪ {T, F}`: an ordinary formula is an extended
formula that happens to use no constants. -/
def Fml.toE : Fml P → EFml P
  | .atom p => .atom p
  | .neg φ => .neg (Fml.toE φ)
  | .bin c φ₁ φ₂ => .bin c (Fml.toE φ₁) (Fml.toE φ₂)

/-- The embedding is semantics-preserving, so `EFml` is a conservative
extension: nothing proved about `EFml` can change the meaning of a formula of
`Form`. -/
@[simp] theorem value_toE (v : Assign P) (φ : Fml P) : EFml.value v φ.toE = value v φ := by
  induction φ with
  | atom p => rfl
  | neg φ ih => simp [Fml.toE, ih]
  | bin c φ₁ φ₂ ih₁ ih₂ => cases c <;> simp [Fml.toE, ih₁, ih₂]

theorem sat_toE (v : Assign P) (φ : Fml P) : EFml.Sat v φ.toE ↔ v ⊨ φ := by
  rw [EFml.Sat, value_toE, ← sat_iff_value]

theorem satisfiable_toE (φ : Fml P) : EFml.Satisfiable φ.toE ↔ Satisfiable φ := by
  rw [EFml.satisfiable_iff, satisfiable_iff]
  exact exists_congr fun v => by rw [value_toE, ← sat_iff_value]

/-! ## The smart constructors `∘(φ₁, φ₂)`

Each is the notes' table, made total, and each is proved semantics-preserving:
`∘(φ₁, φ₂)` is semantically equivalent to `(φ₁ ∘ φ₂)`, which is exactly the
notes' requirement that the table produce "the simplest formula that is
semantically equivalent to `(φ₁ ∘ φ₂)`". -/

/-- The notes' `¬(φ)` table: `¬T = F`, `¬F = T`, and otherwise the syntactic
negation. -/
def negS : EFml P → EFml P
  | .const b => .const (!b)
  | φ => .neg φ

/-- The notes' `∨(φ₁, φ₂)` table. -/
def orS : EFml P → EFml P → EFml P
  | .const true, _ => .const true
  | .const false, b => b
  | _, .const true => .const true
  | a, .const false => a
  | a, b => .bin .or a b

/-- The notes' `∧(φ₁, φ₂)` table. -/
def andS : EFml P → EFml P → EFml P
  | .const false, _ => .const false
  | .const true, b => b
  | _, .const false => .const false
  | a, .const true => a
  | a, b => .bin .and a b

/-- The notes' `→(φ₁, φ₂)` table.  Its first row ranges over both arguments —
`T` if `φ₁ = F` or `φ₂ = T` — which is the first and third clauses below. -/
def impS : EFml P → EFml P → EFml P
  | .const false, _ => .const true
  | .const true, b => b
  | _, .const true => .const true
  | a, .const false => .neg a
  | a, b => .bin .imp a b

@[simp] theorem value_negS (v : Assign P) (a : EFml P) :
    EFml.value v (negS a) = !(EFml.value v a) := by
  unfold negS; split <;> simp

@[simp] theorem value_orS (v : Assign P) (a b : EFml P) :
    EFml.value v (orS a b) = (EFml.value v a || EFml.value v b) := by
  unfold orS; split <;> simp

@[simp] theorem value_andS (v : Assign P) (a b : EFml P) :
    EFml.value v (andS a b) = (EFml.value v a && EFml.value v b) := by
  unfold andS; split <;> simp

@[simp] theorem value_impS (v : Assign P) (a b : EFml P) :
    EFml.value v (impS a b) = (!(EFml.value v a) || EFml.value v b) := by
  unfold impS; split <;> simp

/-- The notes' `↔(φ₁, φ₂)` table, row by row.  The rows overlap (`↔(φ, φ)`
matches both the first row and the last), and, as the notes say, are read top
to bottom, so `↔(φ, φ) = T`. -/
def iffS [DecidableEq P] (a b : EFml P) : EFml P :=
  if a = b then .const true else
    match a, b with
    | .const _, .const _ => .const false
    | .const true, b => b
    | a, .const true => a
    | .const false, b => .neg b
    | a, .const false => .neg a
    | a, b =>
        if b = .neg a ∨ a = .neg b then .const false
        else .bin .and (.bin .imp a b) (.bin .imp b a)

/-- The `↔` table is semantics-preserving: `↔(φ₁, φ₂)` has the value of
`(φ₁ ↔ φ₂)`. -/
@[simp] theorem value_iffS [DecidableEq P] (v : Assign P) (a b : EFml P) :
    EFml.value v (iffS a b) = (EFml.value v a == EFml.value v b) := by
  unfold iffS
  split_ifs with hab
  · subst hab; simp
  · split
    · rename_i x y
      have hxy : x ≠ y := fun h => hab (h ▸ rfl)
      cases x <;> cases y <;> simp_all
    · simp
    · simp
    · simp
    · simp
    · split_ifs with h
      · rcases h with rfl | rfl <;> simp
      · simp only [EFml.value_and, EFml.value_imp]
        cases EFml.value v _ <;> cases EFml.value v _ <;> rfl

/-- `↔(φ₁, φ₂)` agrees with the abbreviation `((φ₁ → φ₂) ∧ (φ₂ → φ₁))`,
simplified with the `→` and `∧` tables. -/
theorem value_iffS_abbrev [DecidableEq P] (v : Assign P) (a b : EFml P) :
    EFml.value v (iffS a b) = EFml.value v (andS (impS a b) (impS b a)) := by
  rw [value_iffS, value_andS, value_impS, value_impS]
  cases EFml.value v a <;> cases EFml.value v b <;> rfl

/-- The notes' reason for the four middle rows of the `↔` table: `↔(p, T)`
simplifies to `p`. -/
example : iffS (.atom 0 : EFml (Fin 1)) (.const true) = .atom 0 := by decide

/-- The rows of the `↔` table overlap, and the notes read them top to bottom:
`↔(p, p) = T` by the first row and `↔(p, (¬p)) = F` by the seventh, although the
last row matches both. -/
example : iffS (.atom 0 : EFml (Fin 1)) (.atom 0) = .const true := by decide

example : iffS (.atom 0 : EFml (Fin 1)) (.neg (.atom 0)) = .const false := by decide

/-! ## The variables of an extended formula -/

section Subst

variable [DecidableEq P]

/-- The propositions occurring in an extended formula.  This is what makes the
notes' `v \ {p}` expressible: `p ∉ φ.vars` says `φ` does not mention `p`. -/
def EFml.vars : EFml P → Finset P
  | .const _ => ∅
  | .atom p => {p}
  | .neg φ => vars φ
  | .bin _ φ₁ φ₂ => vars φ₁ ∪ vars φ₂

@[simp] theorem EFml.vars_const (b : Bool) : (EFml.const b : EFml P).vars = ∅ := rfl

@[simp] theorem EFml.vars_atom (p : P) : (EFml.atom p).vars = {p} := rfl

@[simp] theorem EFml.vars_neg (φ : EFml P) : (EFml.neg φ).vars = φ.vars := rfl

@[simp] theorem EFml.vars_bin (c : Conn) (φ₁ φ₂ : EFml P) :
    (EFml.bin c φ₁ φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl

/-- The value of a formula depends only on the propositions it mentions.  This
is the content of the notes' informal restriction of an assignment to a subset
of `Prop`. -/
theorem value_congr {v w : Assign P} (φ : EFml P) (h : ∀ q ∈ φ.vars, v q = w q) :
    EFml.value v φ = EFml.value w φ := by
  induction φ with
  | const b => rfl
  | atom p => exact h p (by simp)
  | neg φ ih => simp [ih fun q hq => h q (by simpa using hq)]
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      have h₁ : EFml.value v φ₁ = EFml.value w φ₁ :=
        ih₁ fun q hq => h q (by simp [Finset.mem_union, hq])
      have h₂ : EFml.value v φ₂ = EFml.value w φ₂ :=
        ih₂ fun q hq => h q (by simp [Finset.mem_union, hq])
      cases c <;> simp [h₁, h₂]

/-! ## Eager substitution `φ[p → c]` -/

/-- Eager substitution `φ[p → c]` of §2.5: replace `p` by the constant
`c` and simplify with the smart constructors as you go back up. -/
def substE : EFml P → P → Bool → EFml P
  | .const b, _, _ => .const b
  | .atom q, p, c => if q = p then .const c else .atom q
  | .neg ψ, p, c => negS (substE ψ p c)
  | .bin .and ψ₁ ψ₂, p, c => andS (substE ψ₁ p c) (substE ψ₂ p c)
  | .bin .or ψ₁ ψ₂, p, c => orS (substE ψ₁ p c) (substE ψ₂ p c)
  | .bin .imp ψ₁ ψ₂, p, c => impS (substE ψ₁ p c) (substE ψ₂ p c)

@[simp] theorem substE_const (b : Bool) (p : P) (c : Bool) :
    substE (.const b) p c = .const b := rfl

theorem substE_atom (q p : P) (c : Bool) :
    substE (.atom q) p c = if q = p then .const c else .atom q := rfl

@[simp] theorem substE_neg (ψ : EFml P) (p : P) (c : Bool) :
    substE (.neg ψ) p c = negS (substE ψ p c) := rfl

@[simp] theorem substE_and (ψ₁ ψ₂ : EFml P) (p : P) (c : Bool) :
    substE (.bin .and ψ₁ ψ₂) p c = andS (substE ψ₁ p c) (substE ψ₂ p c) := rfl

@[simp] theorem substE_or (ψ₁ ψ₂ : EFml P) (p : P) (c : Bool) :
    substE (.bin .or ψ₁ ψ₂) p c = orS (substE ψ₁ p c) (substE ψ₂ p c) := rfl

@[simp] theorem substE_imp (ψ₁ ψ₂ : EFml P) (p : P) (c : Bool) :
    substE (.bin .imp ψ₁ ψ₂) p c = impS (substE ψ₁ p c) (substE ψ₂ p c) := rfl

/-- **Substitution Lemma** (**Lemma 8**), in its sharp form:
substituting `p ↦ c` syntactically is the same as updating the assignment at
`p`.  Unlike the notes' statement this has no side condition on the assignment,
and it is an equation of truth values rather than a bi-implication, so it
composes: see `value_substE` used twice inside `dpll_correct`. -/
theorem value_substE (v : Assign P) (φ : EFml P) (p : P) (c : Bool) :
    EFml.value v (substE φ p c) = EFml.value (Function.update v p c) φ := by
  induction φ with
  | const b => rfl
  | atom q =>
      rw [substE_atom]
      by_cases h : q = p
      · subst h; simp
      · simp [h, Function.update_apply]
  | neg ψ ih => simp [ih]
  | bin cn ψ₁ ψ₂ ih₁ ih₂ => cases cn <;> simp [ih₁, ih₂]

/-! ## The substituted proposition really is gone -/

theorem vars_negS (a : EFml P) : (negS a).vars ⊆ a.vars := by
  unfold negS; split <;> simp

theorem vars_orS (a b : EFml P) : (orS a b).vars ⊆ a.vars ∪ b.vars := by
  unfold orS; split <;> simp

theorem vars_andS (a b : EFml P) : (andS a b).vars ⊆ a.vars ∪ b.vars := by
  unfold andS; split <;> simp

theorem vars_impS (a b : EFml P) : (impS a b).vars ⊆ a.vars ∪ b.vars := by
  unfold impS; split <;> simp

/-- Eager substitution removes `p`, and introduces nothing new.  This is what
the notes' `v \ {p}` presupposes: after the substitution the formula no longer
mentions `p`, so the value of the assignment at `p` is irrelevant. -/
theorem vars_substE (φ : EFml P) (p : P) (c : Bool) :
    (substE φ p c).vars ⊆ φ.vars.erase p := by
  induction φ with
  | const b => simp
  | atom q =>
      rw [substE_atom]
      by_cases h : q = p
      · subst h; simp
      · simp [h, Finset.singleton_subset_iff]
  | neg ψ ih => exact (vars_negS _).trans (by simpa using ih)
  | bin cn ψ₁ ψ₂ ih₁ ih₂ =>
      have h : (substE ψ₁ p c).vars ∪ (substE ψ₂ p c).vars
          ⊆ (EFml.bin cn ψ₁ ψ₂).vars.erase p := by
        rw [EFml.vars_bin, Finset.erase_union_distrib]
        exact Finset.union_subset_union ih₁ ih₂
      cases cn
      · exact (vars_andS _ _).trans h
      · exact (vars_orS _ _).trans h
      · exact (vars_impS _ _).trans h

/-- **The notes' form of Lemma 8**: `v ⊨ φ` iff
`v \ {p} ⊨ φ[p → v(p)]`, where `v \ {p}` is modelled by any assignment `w`
agreeing with `v` away from `p` (its value at `p` is immaterial, by
`vars_substE`). -/
/- EXERCISE 2  **Lemma 8** as the notes state it.  `value_substE` above already
has all the content; the work is getting the notes' `v \ {p}` into a shape it
accepts.  Prove the single `have` that `w`, updated at `p` to `v p`, *is* `v`
— `funext`, then `by_cases q = p`, exactly as the `atom` case of `value_substE`
does it — and one `rw` chain closes the goal.  Note where the hypothesis `hw` is
used, and satisfy yourself that nothing needs to be assumed about `w p`. -/
theorem substitution_lemma (v : Assign P) (φ : EFml P) (p : P) (w : Assign P)
    (hw : ∀ q ≠ p, w q = v q) :
    EFml.Sat v φ ↔ EFml.Sat w (substE φ p (v p)) := by
    have h_eq : Function.update w p (v p) = v := by
      funext q
      by_cases h : q = p
      { -- q = p
         subst h --substitute q to p
         rw [Function.update_self] } -- v p = v p
      { --q != p
      rw [Function.update_of_ne h]
      exact hw q h
       }
    dsimp [EFml.Sat]
    rw [value_substE, h_eq]

/-- The notes' example after **Lemma 8**: `(p ∧ q)[p → T] = q`, so with
`v = {p, q}`, `v ⊨ (p ∧ q)` iff `{q} ⊨ q`.  (Here `p = 0` and `q = 1`.) -/
example : substE (Fml.bin .and (.atom 0) (.atom 1) : Fml (Fin 2)).toE 0 true = .atom 1 := by
  decide

/-! ## Pruning the search space

The three observations that open §2.5's discussion of modern solvers, before
eager simplification is introduced. -/

omit [DecidableEq P] in
/-- "`φ₁ ∧ ⋯ ∧ (p ∧ (¬p)) ∧ ⋯ ∧ φₙ` is unsatisfiable": `(p ∧ (¬p))` is
unsatisfiable, ... -/
theorem unsatisfiable_contra (p : P) :
    Unsatisfiable (Fml.bin .and (.atom p) (.neg (.atom p))) := by
  rw [unsatisfiable_iff]
  intro v
  simp

omit [DecidableEq P] in
/-- ... and a conjunction with an unsatisfiable conjunct is unsatisfiable,
whatever the other conjuncts are. -/
theorem unsatisfiable_and_of_left {φ₁ : Fml P} (h : Unsatisfiable φ₁) (φ₂ : Fml P) :
    Unsatisfiable (Fml.bin .and φ₁ φ₂) := by
  rw [unsatisfiable_iff] at h ⊢
  exact fun v hv => h v hv.1

omit [DecidableEq P] in
theorem unsatisfiable_and_of_right (φ₁ : Fml P) {φ₂ : Fml P} (h : Unsatisfiable φ₂) :
    Unsatisfiable (Fml.bin .and φ₁ φ₂) := by
  rw [unsatisfiable_iff] at h ⊢
  exact fun v hv => h v hv.2

omit [DecidableEq P] in
/-- "`(ψ ∨ p)` is satisfiable: any assignment that sets `p` to `T` satisfies it,
regardless of `ψ`." -/
theorem sat_or_atom_of (ψ : Fml P) {p : P} {v : Assign P} (h : v p = true) :
    v ⊨ Fml.bin .or ψ (.atom p) :=
  Or.inr h

omit [DecidableEq P] in
theorem satisfiable_or_atom (ψ : Fml P) (p : P) : Satisfiable (Fml.bin .or ψ (.atom p)) :=
  (satisfiable_iff _).2 ⟨fun _ => true, sat_or_atom_of ψ rfl⟩

omit [DecidableEq P] in
/-- "A satisfying assignment of `(ψ ∧ p)` must set `p` to `T`." -/
theorem atom_of_sat_and_atom {ψ : Fml P} {p : P} {v : Assign P}
    (h : v ⊨ Fml.bin .and ψ (.atom p)) : v p = true :=
  h.2

/-- "Hence it is sufficient to evaluate `ψ` under the partial assignment that `p`
has been set to `T`": `(ψ ∧ p)` is satisfiable iff `ψ[p → T]` is. -/
theorem satisfiable_and_atom_iff (ψ : Fml P) (p : P) :
    Satisfiable (Fml.bin .and ψ (.atom p)) ↔ EFml.Satisfiable (substE ψ.toE p true) := by
  rw [satisfiable_iff]
  constructor
  · rintro ⟨v, hψ, hp⟩
    refine ⟨v, ?_⟩
    rw [EFml.Sat, value_substE, show Function.update v p true = v by
      rw [← (show v p = true from hp), Function.update_eq_self], value_toE, ← sat_iff_value]
    exact hψ
  · rintro ⟨w, hw⟩
    refine ⟨Function.update w p true, ?_, by simp⟩
    rw [EFml.Sat, value_substE, value_toE, ← sat_iff_value] at hw
    exact hw

end Subst

end PropLogic

#print axioms PropLogic.substitution_lemma
