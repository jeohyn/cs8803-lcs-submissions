/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.CNF

/-!
# Normal forms from the truth table  —  LEAN PROJECT 3

One proof in this file has been replaced by `sorry`, marked

    EXERCISE 4

with a hint.  Restore it.  Do not change any definition or theorem statement.
It is **Theorem 3**, and `equiv_dnfFml` --- the same argument for `DNF(φ)`, from
Step 1 --- is left intact thirty lines above as the model.

Exercise numbers run 1--4 across the four assigned modules and follow the
handout's order, which is roughly increasing difficulty and is deliberately
*not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the four `#print axioms`
lines listed in the handout mention only `propext`, `Classical.choice` and
`Quot.sound`.

This file formalizes Steps 1 and 2 of §2.6 ("Significance of CNF") of the notes
*as the notes state them*, on formulas: the CNF shape (**Definition 12**) and the
DNF shape (**Definition 13**) as predicates on `Fml`, the formulas `DNF(φ)` and
`CNF(φ)` read off the truth table of `φ`, `φ ≡ DNF(φ)`, **Theorem 3**
(`φ ≡ CNF(φ)`, hence `Form ≡ CNF`), the bound of `2^|occ(φ)|` clauses, and the
remark that a DNF formula's satisfiability can be read off its terms.  Step 3
(the Tseitin encoding) is `SAT/Tseitin.lean`.  Numbering refers to the course
notes (`main.pdf`).

## Two representations of CNF

`SAT/Clause.lean` represents a CNF formula as a `Finset` of clauses, which is
what §2.8's resolution works with, and `SAT/CNF.lean` proves the direct
conversion there (`canonicalCNF`, compared with `φ` via `EquivCNF`).  Theorem 3,
however, is a statement about `Form`: `φ ≡ CNF(φ)` in the sense of
**Definition 9**, with `CNF(φ)` itself a formula.  So here CNF and DNF are
*shapes of formulas*: `Fml.IsCNF` and `Fml.IsDNF`, with `Fml.IsClause` and
`Fml.IsTerm` for their pieces.  The notes drop the parentheses of iterated `∧`
and `∨`; the predicates accept any way of reinstating them, and the formulas
built here associate to the left, as the notes suggest.  `CNF ⊆ Form` is then
true by construction: a formula in CNF is a formula.

## The rows of the truth table

The notes fix `occ(φ) = {q₁, …, qₙ}` and identify an assignment with a row of
the truth table.  Here `Fml.varList φ` lists `occ(φ)` without repetition, in
order of first occurrence, and a row is the list of literals `ℓ^v_{q₁}, …, ℓ^v_{qₙ}`
(`rows`, `rowOf`).  The rows are enumerated with `T` before `F` and `q₁` varying
slowest, so `DNF(φ)` and `CNF(φ)` come out literally as the notes write them:
`dnf_imp_example` and `cnf_imp_example` check the notes' `(p → q)` example by `rfl`.

Which rows satisfy `φ` is computed with the value `v[φ]` (**Definition 6**), as a
truth table computes it; **Lemma 4** connects it to `⊨`.  The proofs are the
notes': by the Relevance Lemma (**Lemma 5**), an assignment satisfies `φ` iff its
row does.

## The empty cases

If `φ` is unsatisfiable, the disjunction defining `DNF(φ)` is empty and the notes
take `(q₁ ∧ (¬q₁))`; if `φ` is valid, the conjunction defining `CNF(φ)` is empty
and they take `(q₁ ∨ (¬q₁))`.  `Fml.bigOr` and `Fml.bigAnd` build exactly these
defaults for an empty list, with `q₁ = Fml.firstVar φ`, the head of
`Fml.varList φ` (`Fml.head?_varList`).

## What is not formalized

That CNF-SAT is NP-complete, that a polynomial-time conversion to DNF would give
`P = NP`, and that the DNF satisfiability check runs in polynomial time are
complexity claims and need a machine model.  The algorithmic content of the last
one is proved: `dnfSat_iff`.
-/

namespace PropLogic

universe u

variable {V : Type u}

/-! ## Definitions 12 and 13 on formulas -/

/-- A *literal*: a proposition `p` or its negation `(¬p)` — **Definition 12**. -/
inductive Fml.IsLit : Fml V → Prop
  | atom (p : V) : Fml.IsLit (.atom p)
  | neg (p : V) : Fml.IsLit (.neg (.atom p))

/-- A *clause* `(ℓ₁ ∨ ⋯ ∨ ℓₖ)`, `k ≥ 1`, parenthesized in any way —
**Definition 12**. -/
inductive Fml.IsClause : Fml V → Prop
  | lit {φ : Fml V} : φ.IsLit → Fml.IsClause φ
  | or {φ₁ φ₂ : Fml V} : Fml.IsClause φ₁ → Fml.IsClause φ₂ → Fml.IsClause (.bin .or φ₁ φ₂)

/-- A formula in *conjunctive normal form* `C₁ ∧ ⋯ ∧ Cₘ`, `m ≥ 1`, each `Cᵢ` a
clause — **Definition 12**. -/
inductive Fml.IsCNF : Fml V → Prop
  | clause {φ : Fml V} : φ.IsClause → Fml.IsCNF φ
  | and {φ₁ φ₂ : Fml V} : Fml.IsCNF φ₁ → Fml.IsCNF φ₂ → Fml.IsCNF (.bin .and φ₁ φ₂)

/-- A *term* `(ℓ₁ ∧ ⋯ ∧ ℓₖ)`, `k ≥ 1`, parenthesized in any way —
**Definition 13**. -/
inductive Fml.IsTerm : Fml V → Prop
  | lit {φ : Fml V} : φ.IsLit → Fml.IsTerm φ
  | and {φ₁ φ₂ : Fml V} : Fml.IsTerm φ₁ → Fml.IsTerm φ₂ → Fml.IsTerm (.bin .and φ₁ φ₂)

/-- A formula in *disjunctive normal form* `t₁ ∨ ⋯ ∨ tₘ`, `m ≥ 1`, each `tᵢ` a
term — **Definition 13**. -/
inductive Fml.IsDNF : Fml V → Prop
  | term {φ : Fml V} : φ.IsTerm → Fml.IsDNF φ
  | or {φ₁ φ₂ : Fml V} : Fml.IsDNF φ₁ → Fml.IsDNF φ₂ → Fml.IsDNF (.bin .or φ₁ φ₂)

theorem Lit.isLit_toFml (l : Lit V) : l.toFml.IsLit := by
  obtain ⟨p, b⟩ := l
  cases b
  · exact .neg p
  · exact .atom p

/-- The literal formulas are exactly the `Lit.toFml l`. -/
theorem Fml.isLit_iff {φ : Fml V} : φ.IsLit ↔ ∃ l : Lit V, l.toFml = φ := by
  constructor
  · rintro (p | p)
    · exact ⟨(p, true), rfl⟩
    · exact ⟨(p, false), rfl⟩
  · rintro ⟨l, rfl⟩
    exact l.isLit_toFml

/-! ## Iterated conjunction and disjunction -/

/-- `((φ ∧ ψ₁) ∧ ψ₂) ∧ ⋯ ∧ ψₖ`, associated to the left. -/
def Fml.andList (φ : Fml V) : List (Fml V) → Fml V
  | [] => φ
  | ψ :: l => Fml.andList (.bin .and φ ψ) l

/-- `((φ ∨ ψ₁) ∨ ψ₂) ∨ ⋯ ∨ ψₖ`, associated to the left. -/
def Fml.orList (φ : Fml V) : List (Fml V) → Fml V
  | [] => φ
  | ψ :: l => Fml.orList (.bin .or φ ψ) l

theorem Fml.sat_andList (v : Assign V) (φ : Fml V) (l : List (Fml V)) :
    v ⊨ φ.andList l ↔ v ⊨ φ ∧ ∀ ψ ∈ l, v ⊨ ψ := by
  induction l generalizing φ with
  | nil => simp [Fml.andList]
  | cons ψ l ih =>
      simp only [Fml.andList, ih, sat_and, List.mem_cons, forall_eq_or_imp]
      tauto

theorem Fml.sat_orList (v : Assign V) (φ : Fml V) (l : List (Fml V)) :
    v ⊨ φ.orList l ↔ v ⊨ φ ∨ ∃ ψ ∈ l, v ⊨ ψ := by
  induction l generalizing φ with
  | nil => simp [Fml.orList]
  | cons ψ l ih =>
      simp only [Fml.orList, ih, sat_or, List.mem_cons, exists_eq_or_imp]
      tauto

/-- Iterating `∧` preserves any shape closed under `∧`. -/
theorem Fml.andList_induction (S : Fml V → Prop)
    (hand : ∀ φ₁ φ₂, S φ₁ → S φ₂ → S (.bin .and φ₁ φ₂)) {φ : Fml V} {l : List (Fml V)}
    (hφ : S φ) (hl : ∀ ψ ∈ l, S ψ) : S (φ.andList l) := by
  induction l generalizing φ with
  | nil => exact hφ
  | cons ψ l ih =>
      exact ih (hand _ _ hφ (hl ψ (List.mem_cons_self _ _)))
        fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)

/-- Iterating `∨` preserves any shape closed under `∨`. -/
theorem Fml.orList_induction (S : Fml V → Prop)
    (hor : ∀ φ₁ φ₂, S φ₁ → S φ₂ → S (.bin .or φ₁ φ₂)) {φ : Fml V} {l : List (Fml V)}
    (hφ : S φ) (hl : ∀ ψ ∈ l, S ψ) : S (φ.orList l) := by
  induction l generalizing φ with
  | nil => exact hφ
  | cons ψ l ih =>
      exact ih (hor _ _ hφ (hl ψ (List.mem_cons_self _ _)))
        fun θ hθ => hl θ (List.mem_cons_of_mem _ hθ)

/-- `(q ∧ (¬q))`, the notes' stand-in for an empty disjunction. -/
def Fml.contra (q : V) : Fml V := .bin .and (.atom q) (.neg (.atom q))

/-- `(q ∨ (¬q))`, the notes' stand-in for an empty conjunction. -/
def Fml.taut (q : V) : Fml V := .bin .or (.atom q) (.neg (.atom q))

@[simp] theorem Fml.not_sat_contra (v : Assign V) (q : V) : ¬ (v ⊨ Fml.contra q) := by
  simp [Fml.contra]

@[simp] theorem Fml.sat_taut (v : Assign V) (q : V) : v ⊨ Fml.taut q := by
  cases h : v q <;> simp [Fml.taut, h]

/-- The conjunction of a list of formulas, `(q ∨ (¬q))` if the list is empty. -/
def Fml.bigAnd (q : V) : List (Fml V) → Fml V
  | [] => Fml.taut q
  | φ :: l => φ.andList l

/-- The disjunction of a list of formulas, `(q ∧ (¬q))` if the list is empty. -/
def Fml.bigOr (q : V) : List (Fml V) → Fml V
  | [] => Fml.contra q
  | φ :: l => φ.orList l

@[simp] theorem Fml.sat_bigAnd (v : Assign V) (q : V) (l : List (Fml V)) :
    v ⊨ Fml.bigAnd q l ↔ ∀ ψ ∈ l, v ⊨ ψ := by
  cases l with
  | nil => simp [Fml.bigAnd]
  | cons φ l => simp [Fml.bigAnd, Fml.sat_andList]

@[simp] theorem Fml.sat_bigOr (v : Assign V) (q : V) (l : List (Fml V)) :
    v ⊨ Fml.bigOr q l ↔ ∃ ψ ∈ l, v ⊨ ψ := by
  cases l with
  | nil => simp [Fml.bigOr]
  | cons φ l => simp [Fml.bigOr, Fml.sat_orList]

/-! ### Shapes of the building blocks -/

theorem Fml.IsTerm.isDNF {φ : Fml V} (h : φ.IsTerm) : φ.IsDNF := .term h

theorem Fml.IsClause.isCNF {φ : Fml V} (h : φ.IsClause) : φ.IsCNF := .clause h

theorem Fml.isTerm_contra (q : V) : (Fml.contra q).IsTerm :=
  .and (.lit (.atom q)) (.lit (.neg q))

theorem Fml.isClause_taut (q : V) : (Fml.taut q).IsClause :=
  .or (.lit (.atom q)) (.lit (.neg q))

/-- `(q ∧ (¬q))` is also in CNF: two one-literal clauses. -/
theorem Fml.isCNF_contra (q : V) : (Fml.contra q).IsCNF :=
  .and (.clause (.lit (.atom q))) (.clause (.lit (.neg q)))

/-- `(q ∨ (¬q))` is also in DNF: two one-literal terms. -/
theorem Fml.isDNF_taut (q : V) : (Fml.taut q).IsDNF :=
  .or (.term (.lit (.atom q))) (.term (.lit (.neg q)))

theorem Fml.isCNF_bigAnd (q : V) {l : List (Fml V)} (hl : ∀ ψ ∈ l, ψ.IsCNF) :
    (Fml.bigAnd q l).IsCNF := by
  cases l with
  | nil => exact (Fml.isClause_taut q).isCNF
  | cons φ l =>
      exact Fml.andList_induction _ (fun _ _ h₁ h₂ => .and h₁ h₂)
        (hl φ (List.mem_cons_self _ _)) fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)

theorem Fml.isDNF_bigOr (q : V) {l : List (Fml V)} (hl : ∀ ψ ∈ l, ψ.IsDNF) :
    (Fml.bigOr q l).IsDNF := by
  cases l with
  | nil => exact (Fml.isTerm_contra q).isDNF
  | cons φ l =>
      exact Fml.orList_induction _ (fun _ _ h₁ h₂ => .or h₁ h₂)
        (hl φ (List.mem_cons_self _ _)) fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)

/-! ## The propositions `q₁, …, qₙ` of a formula -/

section Rows

variable [DecidableEq V]

/-- `occ(φ) = {q₁, …, qₙ}` as a list without repetition, in order of first
occurrence. -/
def Fml.varList : Fml V → List V
  | .atom p => [p]
  | .neg φ => φ.varList
  | .bin _ φ₁ φ₂ => φ₁.varList ++ φ₂.varList.filter fun q => q ∉ φ₁.varList

/-- `q₁`: the first proposition occurring in `φ`. -/
def Fml.firstVar : Fml V → V
  | .atom p => p
  | .neg φ => φ.firstVar
  | .bin _ φ₁ _ => φ₁.firstVar

@[simp] theorem Fml.mem_varList {φ : Fml V} {p : V} : p ∈ φ.varList ↔ p ∈ φ.occ := by
  induction φ with
  | atom q => simp [Fml.varList]
  | neg φ ih => simpa [Fml.varList] using ih
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      simp only [Fml.varList, List.mem_append, List.mem_filter, decide_eq_true_eq, ih₁, ih₂,
        Fml.occ_bin, Set.mem_union]
      tauto

theorem Fml.nodup_varList (φ : Fml V) : φ.varList.Nodup := by
  induction φ with
  | atom q => simp [Fml.varList]
  | neg φ ih => simpa [Fml.varList] using ih
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      refine List.nodup_append.2 ⟨ih₁, ih₂.filter _, fun p h₁ h₂ => ?_⟩
      simp only [List.mem_filter, decide_eq_true_eq] at h₂
      exact h₂.2 h₁

theorem Fml.varList_ne_nil (φ : Fml V) : φ.varList ≠ [] := by
  induction φ with
  | atom q => simp [Fml.varList]
  | neg φ ih => simpa [Fml.varList] using ih
  | bin c φ₁ φ₂ ih₁ _ => simp [Fml.varList, ih₁]

/-- `q₁` is the head of the list `q₁, …, qₙ`. -/
theorem Fml.head?_varList (φ : Fml V) : φ.varList.head? = some φ.firstVar := by
  induction φ with
  | atom q => rfl
  | neg φ ih => exact ih
  | bin c φ₁ φ₂ ih₁ _ => simp [Fml.varList, Fml.firstVar, List.head?_append, ih₁]

/-- `n = |occ(φ)|`. -/
theorem Fml.length_varList (φ : Fml V) : φ.varList.length = φ.vars.card := by
  rw [← List.toFinset_card_of_nodup φ.nodup_varList]
  congr 1
  ext p
  simp

/-! ## Rows of the truth table -/

/-- The rows of the truth table over the propositions `xs`: each row lists, for
every `q ∈ xs` in order, the literal `ℓ^v_q` that the row makes true.  `T` comes
before `F`, and the first proposition varies slowest. -/
def rows : List V → List (List (Lit V))
  | [] => [[]]
  | q :: qs => (rows qs).map (List.cons (q, true)) ++ (rows qs).map (List.cons (q, false))

omit [DecidableEq V] in
/-- The rows over `xs` are exactly the lists of literals over `xs`, one per
proposition, in order. -/
theorem mem_rows {xs : List V} {r : List (Lit V)} : r ∈ rows xs ↔ r.map Prod.fst = xs := by
  induction xs generalizing r with
  | nil => cases r <;> simp [rows]
  | cons q qs ih =>
      cases r with
      | nil => simp [rows]
      | cons l r =>
          obtain ⟨x, b⟩ := l
          cases b <;> simp [rows, ih, eq_comm] <;> tauto

omit [DecidableEq V] in
/-- There are `2ⁿ` rows. -/
theorem length_rows (xs : List V) : (rows xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons q qs ih => simp [rows, ih, pow_succ]; ring

/-- The assignment a row describes (`F` off the row's propositions). -/
def rowAssign (r : List (Lit V)) : Assign V := fun x => decide ((x, true) ∈ r)

/-- The row of the assignment `w` over `xs`. -/
def rowOf (xs : List V) (w : Assign V) : List (Lit V) := xs.map fun x => (x, w x)

omit [DecidableEq V] in
theorem rowOf_mem_rows (xs : List V) (w : Assign V) : rowOf xs w ∈ rows xs := by
  simp [mem_rows, rowOf, Function.comp_def]

omit [DecidableEq V] in
theorem lit_sat_of_mem_rowOf {xs : List V} {w : Assign V} {l : Lit V} (h : l ∈ rowOf xs w) :
    Lit.Sat w l := by
  simp only [rowOf, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h
  rfl

/-- In a row with no repeated proposition, the literal over `x` is the value
the row's assignment gives `x`. -/
theorem rowAssign_eq_of_mem {r : List (Lit V)} (hnd : (r.map Prod.fst).Nodup) {x : V} {b : Bool}
    (h : (x, b) ∈ r) : rowAssign r x = b := by
  cases b
  · simp only [rowAssign, decide_eq_false_iff_not]
    intro ht
    exact Bool.noConfusion (Prod.ext_iff.1 (List.inj_on_of_nodup_map hnd ht h rfl)).2
  · simpa [rowAssign] using h

/-- The row of `w` describes `w`, on the propositions of the row. -/
theorem rowAssign_rowOf {xs : List V} (hnd : xs.Nodup) (w : Assign V) {x : V} (hx : x ∈ xs) :
    rowAssign (rowOf xs w) x = w x := by
  refine rowAssign_eq_of_mem ?_ (List.mem_map.2 ⟨x, hx, rfl⟩)
  simpa [rowOf, Function.comp_def] using hnd

/-- An assignment that makes every literal of a row over `xs` true agrees with the
row on `xs` — "an assignment `w` satisfies `t_v` iff `w = v`", the direction
that needs work. -/
theorem agree_of_forall_sat {xs : List V} (hnd : xs.Nodup) {r : List (Lit V)}
    (hr : r ∈ rows xs) {w : Assign V} (hw : ∀ l ∈ r, Lit.Sat w l) :
    ∀ x ∈ xs, w x = rowAssign r x := by
  rw [mem_rows] at hr
  intro x hx
  rw [← hr] at hx hnd
  obtain ⟨⟨y, b⟩, hl, rfl⟩ := List.mem_map.1 hx
  rw [rowAssign_eq_of_mem hnd hl]
  exact hw _ hl

/-! ## The term `t_v` and the clause `c_v` of a row -/

/-- `t_v = (ℓ^v_{q₁} ∧ ⋯ ∧ ℓ^v_{qₙ})` for the row `v`. -/
def rowTerm (q : V) (r : List (Lit V)) : Fml V := Fml.bigAnd q (r.map Lit.toFml)

/-- `c_v = (\overline{ℓ^v_{q₁}} ∨ ⋯ ∨ \overline{ℓ^v_{qₙ}})` for the row `v`. -/
def rowClause (q : V) (r : List (Lit V)) : Fml V :=
  Fml.bigOr q (r.map fun l => Lit.toFml (l.1, !l.2))

omit [DecidableEq V] in
theorem sat_rowTerm (w : Assign V) (q : V) (r : List (Lit V)) :
    w ⊨ rowTerm q r ↔ ∀ l ∈ r, Lit.Sat w l := by
  rw [rowTerm, Fml.sat_bigAnd]
  constructor
  · intro h l hl
    exact (Lit.sat_iff_sat_toFml w l).2 (h _ (List.mem_map_of_mem _ hl))
  · intro h ψ hψ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hψ
    exact (Lit.sat_iff_sat_toFml w l).1 (h l hl)

omit [DecidableEq V] in
theorem sat_rowClause (w : Assign V) (q : V) (r : List (Lit V)) :
    w ⊨ rowClause q r ↔ ∃ l ∈ r, ¬ Lit.Sat w l := by
  rw [rowClause, Fml.sat_bigOr]
  constructor
  · rintro ⟨ψ, hψ, hs⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hψ
    exact ⟨l, hl, (Lit.sat_compl_iff w l).1 ((Lit.sat_iff_sat_toFml _ _).2 hs)⟩
  · rintro ⟨l, hl, hn⟩
    exact ⟨_, List.mem_map_of_mem _ hl,
      (Lit.sat_iff_sat_toFml _ _).1 ((Lit.sat_compl_iff w l).2 hn)⟩

/-- **`w` satisfies `t_v` iff `w = v`** (on `q₁, …, qₙ`). -/
theorem sat_rowTerm_iff {xs : List V} (hnd : xs.Nodup) {r : List (Lit V)} (hr : r ∈ rows xs)
    (q : V) (w : Assign V) : w ⊨ rowTerm q r ↔ ∀ x ∈ xs, w x = rowAssign r x := by
  rw [sat_rowTerm]
  refine ⟨agree_of_forall_sat hnd hr, fun h => ?_⟩
  rintro ⟨x, b⟩ hl
  have hx : x ∈ xs := by rw [← mem_rows.1 hr]; exact List.mem_map_of_mem _ hl
  have hnd' : (r.map Prod.fst).Nodup := by rw [mem_rows.1 hr]; exact hnd
  show w x = b
  rw [h x hx, rowAssign_eq_of_mem hnd' hl]

/-- **`w` falsifies `c_v` iff `w = v`** (on `q₁, …, qₙ`). -/
theorem not_sat_rowClause_iff {xs : List V} (hnd : xs.Nodup) {r : List (Lit V)}
    (hr : r ∈ rows xs) (q : V) (w : Assign V) :
    ¬ (w ⊨ rowClause q r) ↔ ∀ x ∈ xs, w x = rowAssign r x := by
  rw [← sat_rowTerm_iff hnd hr q, sat_rowClause, sat_rowTerm]
  push_neg
  rfl

omit [DecidableEq V] in
theorem isTerm_rowTerm_or_nil (q : V) (r : List (Lit V)) :
    r = [] ∨ (rowTerm q r).IsTerm := by
  cases r with
  | nil => exact Or.inl rfl
  | cons l r =>
      exact Or.inr (Fml.andList_induction _ (fun _ _ h₁ h₂ => .and h₁ h₂)
        (.lit l.isLit_toFml) fun ψ hψ => by
          obtain ⟨l', -, rfl⟩ := List.mem_map.1 hψ
          exact .lit l'.isLit_toFml)

omit [DecidableEq V] in
theorem isDNF_rowTerm (q : V) (r : List (Lit V)) : (rowTerm q r).IsDNF := by
  rcases isTerm_rowTerm_or_nil q r with rfl | h
  · exact Fml.isDNF_taut q
  · exact h.isDNF

omit [DecidableEq V] in
theorem isCNF_rowClause (q : V) (r : List (Lit V)) : (rowClause q r).IsCNF := by
  cases r with
  | nil => exact Fml.isCNF_contra q
  | cons l r =>
      refine Fml.IsClause.isCNF (Fml.orList_induction _ (fun _ _ h₁ h₂ => .or h₁ h₂)
        (.lit (Lit.isLit_toFml _)) fun ψ hψ => ?_)
      obtain ⟨l', -, rfl⟩ := List.mem_map.1 hψ
      exact .lit (Lit.isLit_toFml _)

/-! ## A formula agrees with its rows -/

/-- By the Relevance Lemma (**Lemma 5**), `w` and the row of `w` give `φ` the
same value. -/
theorem value_rowAssign_rowOf (φ : Fml V) (w : Assign V) :
    value (rowAssign (rowOf φ.varList w)) φ = value w φ :=
  value_eq_of_agree_on_occ φ fun _ hp =>
    rowAssign_rowOf φ.nodup_varList w (Fml.mem_varList.2 hp)

/-- An assignment that agrees with a row on `occ(φ)` gives `φ` the row's value. -/
theorem value_eq_of_agree_row (φ : Fml V) {r : List (Lit V)} {w : Assign V}
    (h : ∀ x ∈ φ.varList, w x = rowAssign r x) : value w φ = value (rowAssign r) φ :=
  value_eq_of_agree_on_occ φ fun p hp => h p (Fml.mem_varList.2 hp)

/-! ## Step 1: `DNF(φ)` -/

/-- The rows of the truth table of `φ` on which `φ` is `T`. -/
def satRows (φ : Fml V) : List (List (Lit V)) :=
  (rows φ.varList).filter fun r => value (rowAssign r) φ

/-- The rows of the truth table of `φ` on which `φ` is `F`. -/
def falsRows (φ : Fml V) : List (List (Lit V)) :=
  (rows φ.varList).filter fun r => !value (rowAssign r) φ

/-- `DNF(φ) = ⋁_{v ⊨ φ} t_v`, and `(q₁ ∧ (¬q₁))` if no row satisfies `φ`. -/
def dnfFml (φ : Fml V) : Fml V := Fml.bigOr φ.firstVar ((satRows φ).map (rowTerm φ.firstVar))

theorem isDNF_dnfFml (φ : Fml V) : (dnfFml φ).IsDNF :=
  Fml.isDNF_bigOr _ fun ψ hψ => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hψ
    exact isDNF_rowTerm _ r

/-- **`φ ≡ DNF(φ)`**: "an assignment satisfies `DNF(φ)` iff it is one of the
assignments that satisfy `φ`." -/
theorem equiv_dnfFml (φ : Fml V) : φ ≡ᶠ dnfFml φ := by
  rw [equiv_iff_forall]
  intro w
  simp only [dnfFml, Fml.sat_bigOr, List.mem_map, satRows, List.mem_filter]
  constructor
  · intro hw
    refine ⟨_, ⟨rowOf φ.varList w, ⟨rowOf_mem_rows _ w, ?_⟩, rfl⟩, ?_⟩
    · rw [value_rowAssign_rowOf, ← sat_iff_value]
      exact hw
    · exact (sat_rowTerm w _ _).2 fun _ => lit_sat_of_mem_rowOf
  · rintro ⟨_, ⟨r, ⟨hr, hval⟩, rfl⟩, hw⟩
    rw [sat_iff_value, value_eq_of_agree_row φ
      ((sat_rowTerm_iff φ.nodup_varList hr _ w).1 hw)]
    exact hval

/-! ## Step 2: `CNF(φ)` and Theorem 3 -/

/-- The clauses `c_v` of `CNF(φ)`, one per row on which `φ` is `F`. -/
def cnfClauses (φ : Fml V) : List (Fml V) := (falsRows φ).map (rowClause φ.firstVar)

/-- `CNF(φ) = ⋀_{v ⊭ φ} c_v`, and `(q₁ ∨ (¬q₁))` if no row falsifies `φ`. -/
def cnfFml (φ : Fml V) : Fml V := Fml.bigAnd φ.firstVar (cnfClauses φ)

/-- `CNF(φ)` is in conjunctive normal form (**Definition 12**). -/
theorem isCNF_cnfFml (φ : Fml V) : (cnfFml φ).IsCNF :=
  Fml.isCNF_bigAnd _ fun ψ hψ => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hψ
    exact isCNF_rowClause _ r

/-- **Theorem 3**: `φ ≡ CNF(φ)`.  The notes' two cases: an assignment falsifying
`φ` falsifies its own clause `c_w`, and an assignment satisfying `φ` differs from
every row that falsifies `φ`, so satisfies every clause. -/
/- EXERCISE 4  **Theorem 3**: every formula is equivalent to the CNF formula
read off the rows of its truth table.  `equiv_dnfFml`, thirty lines above, is
Step 1's version of the same argument and is the model for every move here: the
opening `rw [equiv_iff_forall]`, the `simp only` that unfolds `CNF(φ)` into a
quantifier over the falsifying rows, and the two directions.

The notes' proof is two bullets, and so is this one, but both are contrapositive
— an equivalence between "satisfies" statements proved by way of "falsifies"
ones.  Each direction therefore opens with `by_contra`.  Forward: the offending
clause is `c_r` for a row `r` that falsifies `φ`, and `not_sat_rowClause_iff`
says an assignment falsifying `c_r` *is* `r`, so `w` agrees with a row on which
`φ` is false.  Backward: the row to instantiate the hypothesis at is `w`'s own,
`rowOf φ.varList w`; `sat_rowClause` then produces a literal of that clause
which `w` satisfies, and `lit_sat_of_mem_rowOf` says it cannot.

Useful to know: `value_eq_of_agree_row` and `value_rowAssign_rowOf` are the two
places the Relevance Lemma enters, and `← Bool.not_eq_true` with
`← sat_iff_value` is how a `value … = false` becomes a `¬ (w ⊨ φ)`. -/
theorem equiv_cnfFml (φ : Fml V) : φ ≡ᶠ cnfFml φ := by
  rw [equiv_iff_forall]
  intro w
  unfold cnfFml cnfClauses
  simp only [Fml.sat_bigAnd, List.mem_map, falsRows, List.mem_filter]
  constructor
  -- →
  -- w ⊧ φ → w ⊧ cnfFml φ
  · intro hw ψ ⟨r, ⟨hr, hr_falsify⟩, hψ⟩
    by_contra h_not_sat
    rw [← hψ] at h_not_sat
    rw [not_sat_rowClause_iff φ.nodup_varList] at h_not_sat
    have h_val_eq := value_eq_of_agree_row φ h_not_sat
    rw [PropLogic.sat_iff_value] at hw
    rw [hw] at h_val_eq
    rw [← h_val_eq] at hr_falsify
    simp at hr_falsify
    -- unsolved goal 해결: Context에 있는 hr을 직접 제공하여 서브골을 닫습니다.
    exact hr

  -- ←
  -- w ⊧ cnfFml φ → w ⊧ φ
  · intro h_cnf
    by_contra hw -- ¬w ⊧ φ
    rw [PropLogic.sat_iff_value] at hw
    rw [Bool.not_eq_true] at hw

    --should be false but return true
    have h_clause_sat := h_cnf (rowClause φ.firstVar (rowOf φ.varList w)) ⟨rowOf φ.varList w, ⟨rowOf_mem_rows _ w, ?_⟩, rfl⟩
    · rw [sat_rowClause] at h_clause_sat
      obtain ⟨l, hl_mem, hl_sat⟩ := h_clause_sat
      have h_contradict := PropLogic.lit_sat_of_mem_rowOf hl_mem
      contradiction
    · rw [value_rowAssign_rowOf]
      simp [hw]

/-- **Theorem 3**, second sentence: `Form ≡ CNF`.  Every formula is equivalent to
one in CNF (namely `CNF(φ)`), and every formula in CNF is equivalent to one in
`Form` — itself, since `CNF ⊆ Form`. -/
theorem form_equiv_cnf :
    (∀ φ : Fml V, ∃ ψ : Fml V, ψ.IsCNF ∧ φ ≡ᶠ ψ) ∧
      (∀ ψ : Fml V, ψ.IsCNF → ∃ φ : Fml V, ψ ≡ᶠ φ) :=
  ⟨fun φ => ⟨cnfFml φ, isCNF_cnfFml φ, equiv_cnfFml φ⟩, fun ψ _ => ⟨ψ, equiv_refl ψ⟩⟩

/-- Every formula is equivalent to one in DNF — what Step 1 shows. -/
theorem exists_equiv_dnf (φ : Fml V) : ∃ ψ : Fml V, ψ.IsDNF ∧ φ ≡ᶠ ψ :=
  ⟨dnfFml φ, isDNF_dnfFml φ, equiv_dnfFml φ⟩

/-- "`CNF(φ)` can have up to `2^|Prop|` clauses": at most `2^|occ(φ)|`. -/
theorem length_cnfClauses_le (φ : Fml V) : (cnfClauses φ).length ≤ 2 ^ φ.vars.card := by
  rw [cnfClauses, List.length_map, ← Fml.length_varList, ← length_rows]
  exact List.length_filter_le _ _

end Rows

/-! ## A CNF formula as a set of clauses

The remark after **Definition 12**: "an assignment satisfies `Φ` iff it satisfies
at least one literal of every clause", and "we often identify a clause with the
set of its literals, and `Φ` with the set of its clauses".  `Fml.toCNF` is that
identification, from the formula-level CNF of this file to the `Finset` CNF of
`SAT/Clause.lean` that §2.8 works with, and `Fml.IsCNF.equivCNF_toCNF` says it
preserves the models. -/

/-- The literals of a clause, read left to right. -/
def Fml.clauseLits : Fml V → List (Lit V)
  | .atom p => [(p, true)]
  | .neg (.atom p) => [(p, false)]
  | .bin .or φ₁ φ₂ => φ₁.clauseLits ++ φ₂.clauseLits
  | _ => []

/-- The clauses of a CNF formula, read left to right. -/
def Fml.cnfClauseFmls : Fml V → List (Fml V)
  | .bin .and φ₁ φ₂ => φ₁.cnfClauseFmls ++ φ₂.cnfClauseFmls
  | φ => [φ]

/-- A clause is the disjunction of its literals. -/
theorem Fml.IsClause.sat_iff {φ : Fml V} (h : φ.IsClause) (v : Assign V) :
    v ⊨ φ ↔ ∃ l ∈ φ.clauseLits, Lit.Sat v l := by
  induction h with
  | lit hl =>
      cases hl <;> simp [Fml.clauseLits, Lit.Sat]
  | or _ _ ih₁ ih₂ =>
      simp only [sat_or, ih₁, ih₂, Fml.clauseLits, List.mem_append]
      aesop

theorem Fml.IsClause.cnfClauseFmls_eq {φ : Fml V} (h : φ.IsClause) : φ.cnfClauseFmls = [φ] := by
  cases h with
  | lit hl => cases hl <;> rfl
  | or => rfl

theorem Fml.IsCNF.isClause_of_mem {φ : Fml V} (h : φ.IsCNF) {C : Fml V}
    (hC : C ∈ φ.cnfClauseFmls) : C.IsClause := by
  induction h with
  | clause h' =>
      rw [h'.cnfClauseFmls_eq, List.mem_singleton] at hC
      exact hC ▸ h'
  | and _ _ ih₁ ih₂ =>
      rcases List.mem_append.1 hC with hC | hC
      · exact ih₁ hC
      · exact ih₂ hC

/-- **An assignment satisfies a CNF formula iff it satisfies at least one literal
of every clause.** -/
theorem Fml.IsCNF.sat_iff {φ : Fml V} (h : φ.IsCNF) (v : Assign V) :
    v ⊨ φ ↔ ∀ C ∈ φ.cnfClauseFmls, ∃ l ∈ C.clauseLits, Lit.Sat v l := by
  induction h with
  | clause hC => simp [hC.cnfClauseFmls_eq, hC.sat_iff]
  | and _ _ ih₁ ih₂ =>
      simp only [sat_and, ih₁, ih₂, Fml.cnfClauseFmls, List.mem_append]
      aesop

/-- `Φ` as the set of its clauses, each clause as the set of its literals. -/
def Fml.toCNF [DecidableEq V] (φ : Fml V) : CNF V :=
  (φ.cnfClauseFmls.map fun C => C.clauseLits.toFinset).toFinset

/-- **The identification preserves the models**: a formula in CNF and its set of
clauses are satisfied by the same assignments. -/
theorem Fml.IsCNF.equivCNF_toCNF [DecidableEq V] {φ : Fml V} (h : φ.IsCNF) :
    EquivCNF φ φ.toCNF := by
  intro v
  rw [h.sat_iff]
  simp only [Fml.toCNF, CNF.Sat, Clause.Sat, List.mem_toFinset, List.mem_map,
    forall_exists_index, and_imp]
  constructor
  · rintro hv _ C hC rfl
    obtain ⟨l, hl, hs⟩ := hv C hC
    exact ⟨l, List.mem_toFinset.2 hl, hs⟩
  · intro hv C hC
    obtain ⟨l, hl, hs⟩ := hv _ C hC rfl
    exact ⟨l, List.mem_toFinset.1 hl, hs⟩

/-! ## DNF-SAT: satisfiability of a DNF formula can be read off its terms -/

/-- The literals of a term, read left to right. -/
def Fml.termLits : Fml V → List (Lit V)
  | .atom p => [(p, true)]
  | .neg (.atom p) => [(p, false)]
  | .bin .and φ₁ φ₂ => φ₁.termLits ++ φ₂.termLits
  | _ => []

/-- The terms of a DNF formula, read left to right. -/
def Fml.dnfTerms : Fml V → List (Fml V)
  | .bin .or φ₁ φ₂ => φ₁.dnfTerms ++ φ₂.dnfTerms
  | φ => [φ]

/-- A term is the conjunction of its literals. -/
theorem Fml.IsTerm.sat_iff {φ : Fml V} (h : φ.IsTerm) (v : Assign V) :
    v ⊨ φ ↔ ∀ l ∈ φ.termLits, Lit.Sat v l := by
  induction h with
  | lit hl =>
      cases hl <;> simp [Fml.termLits, Lit.Sat]
  | and _ _ ih₁ ih₂ =>
      simp only [sat_and, ih₁, ih₂, Fml.termLits, List.mem_append]
      aesop

theorem Fml.IsTerm.dnfTerms_eq {φ : Fml V} (h : φ.IsTerm) : φ.dnfTerms = [φ] := by
  cases h with
  | lit hl => cases hl <;> rfl
  | and => rfl

/-- A DNF formula is the disjunction of its terms. -/
theorem Fml.IsDNF.sat_iff {φ : Fml V} (h : φ.IsDNF) (v : Assign V) :
    v ⊨ φ ↔ ∃ t ∈ φ.dnfTerms, v ⊨ t := by
  induction h with
  | term ht => simp [ht.dnfTerms_eq]
  | or _ _ ih₁ ih₂ =>
      simp only [sat_or, ih₁, ih₂, Fml.dnfTerms, List.mem_append]
      aesop

theorem Fml.IsDNF.isTerm_of_mem {φ : Fml V} (h : φ.IsDNF) {t : Fml V} (ht : t ∈ φ.dnfTerms) :
    t.IsTerm := by
  induction h with
  | term h' =>
      rw [h'.dnfTerms_eq, List.mem_singleton] at ht
      exact ht ▸ h'
  | or _ _ ih₁ ih₂ =>
      rcases List.mem_append.1 ht with ht | ht
      · exact ih₁ ht
      · exact ih₂ ht

/-- A list of literals is *consistent* when it contains no pair of complementary
literals. -/
def Consistent (ls : List (Lit V)) : Prop := ∀ l ∈ ls, (l.1, !l.2) ∉ ls

instance [DecidableEq V] (ls : List (Lit V)) : Decidable (Consistent ls) :=
  inferInstanceAs (Decidable (∀ l ∈ ls, (l.1, !l.2) ∉ ls))

/-- A term is satisfiable iff it contains no pair of complementary literals. -/
theorem Fml.IsTerm.satisfiable_iff [DecidableEq V] {φ : Fml V} (h : φ.IsTerm) :
    Satisfiable φ ↔ Consistent φ.termLits := by
  rw [PropLogic.satisfiable_iff]
  constructor
  · rintro ⟨v, hv⟩ l hl hc
    rw [h.sat_iff] at hv
    exact (Lit.sat_compl_iff v l).1 (hv _ hc) (hv l hl)
  · intro hcon
    refine ⟨rowAssign φ.termLits, (h.sat_iff _).2 ?_⟩
    rintro ⟨x, b⟩ hl
    cases b
    · show rowAssign φ.termLits x = false
      simpa [rowAssign] using hcon _ hl
    · simpa [Lit.Sat, rowAssign] using hl

/-- **A DNF formula is satisfiable iff one of its terms contains no pair of
complementary literals.** -/
theorem Fml.IsDNF.satisfiable_iff [DecidableEq V] {φ : Fml V} (h : φ.IsDNF) :
    Satisfiable φ ↔ ∃ t ∈ φ.dnfTerms, Consistent t.termLits := by
  rw [PropLogic.satisfiable_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t, ht, hvt⟩ := (h.sat_iff v).1 hv
    exact ⟨t, ht, ((h.isTerm_of_mem ht).satisfiable_iff).1 ⟨v, hvt⟩⟩
  · rintro ⟨t, ht, hcon⟩
    obtain ⟨v, hv⟩ := ((h.isTerm_of_mem ht).satisfiable_iff).2 hcon
    exact ⟨v, (h.sat_iff v).2 ⟨t, ht, hv⟩⟩

/-- The check behind "DNF-SAT is in `PTIME`": one pass over the terms, looking for
a term with no complementary pair. -/
def dnfSat [DecidableEq V] (φ : Fml V) : Bool :=
  φ.dnfTerms.any fun t => decide (Consistent t.termLits)

theorem dnfSat_iff [DecidableEq V] {φ : Fml V} (h : φ.IsDNF) :
    dnfSat φ = true ↔ Satisfiable φ := by
  rw [h.satisfiable_iff, dnfSat, List.any_eq_true]
  simp

/-! ## The notes' example -/

namespace NormalFormExample

/-- The two propositions of the example. -/
inductive PQ
  | p | q
  deriving DecidableEq

open PQ

/-- `(p → q)`. -/
def impFml : Fml PQ := .bin .imp (.atom p) (.atom q)

/-- `DNF((p → q)) = (p ∧ q) ∨ ((¬p) ∧ q) ∨ ((¬p) ∧ (¬q))`, from the rows
`(T, T)`, `(F, T)`, `(F, F)`. -/
theorem dnf_imp_example :
    dnfFml impFml =
      .bin .or
        (.bin .or (.bin .and (.atom p) (.atom q)) (.bin .and (.neg (.atom p)) (.atom q)))
        (.bin .and (.neg (.atom p)) (.neg (.atom q))) := rfl

/-- `CNF((p → q)) = ((¬p) ∨ q)`, from the single row `(T, F)`. -/
theorem cnf_imp_example : cnfFml impFml = .bin .or (.neg (.atom p)) (.atom q) := rfl

end NormalFormExample

end PropLogic

#print axioms PropLogic.equiv_cnfFml
