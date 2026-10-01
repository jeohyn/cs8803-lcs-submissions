/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.Clause
import PropLogic.Semantics.Models
import PropLogic.Semantics.Relevance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Conjunctive normal form

This file formalizes the paragraph *Conjunctive Normal Form (CNF)* of §2.5
("SAT Solving") of the notes, and Step 2 of §2.6 ("Significance of CNF"):
the literals of **Definition 12**
as formulas, the two degenerate cases, the direct conversion of a formula into an
*equivalent* set of clauses (**Theorem 3** for the set representation), and the
lower bound showing that conversion cannot avoid an exponential blow-up.
**Theorem 3** as the notes state it, with `CNF(φ)` a formula, is
`SAT/NormalForm.lean`.  The Tseitin encoding, which avoids the blow-up by
settling for equisatisfiability, is `SAT/Tseitin.lean`.  Numbering refers to the course
notes (`main.pdf`).

## Where the definitions live

`Lit`, `Clause` and `CNF`, and their satisfaction relations, are defined in
`SAT/Clause.lean`, following arlib's conventions.  This file adds the rest of
what the notes say about them: that a literal is the formula `p` or `(¬p)`
(`Lit.toFml`), that a clause containing both polarities is valid, and that the
empty CNF is satisfied by *every* assignment.

## The direct conversion

The notes' argument (§2.6, Step 2, and **Theorem 3**) is the Relevance Lemma
(**Lemma 5**) applied to the rows of the truth table: only `occ(φ)` matters, so
enumerate the assignments to `occ(φ)` that falsify `φ` and block each with the
one clause it alone falsifies.  Here
`occ(φ)` must be a `Finset` to be enumerated, so we introduce `Fml.vars`, with
`Fml.mem_vars` identifying it with `Fml.occ`, and enumerate the subsets of
`φ.vars` (`canonicalCNF`).  The proof of equivalence is `sat_iff_of_agree_on_occ`
in both directions.

## The lower bound

The notes claim, without proof, that every CNF equivalent to
`((p₁ ∧ q₁) ∨ ⋯ ∨ (pₙ ∧ qₙ))` has at least `2ⁿ` clauses.  `two_pow_le_card` proves
it for any CNF with the same models, over any `2n` distinct propositions.  The
argument: for each way `f` of choosing, for every `i`, which of `pᵢ`, `qᵢ` to make
false, the assignment `σ_f` so described falsifies the formula, hence falsifies
some clause `C_f`.  Every such clause must contain `pᵢ` or `qᵢ` positively for
each `i` — otherwise making `pᵢ` and `qᵢ` both true would satisfy the formula and
still falsify `C_f` — and `σ_f` falsifies that literal, so `C_f` determines `f`.
Hence `f ↦ C_f` is injective, and there are `2ⁿ` choices of `f`.
-/

namespace PropLogic

universe u

variable {V : Type u}

/-! ## Literals, clauses and CNF formulas as formulas -/

/-- A literal as the formula it abbreviates — **Definition 12**: `(p, true)` is
the proposition `p` and `(p, false)` its negation `(¬p)`. -/
def Lit.toFml : Lit V → Fml V
  | (p, true) => .atom p
  | (p, false) => .neg (.atom p)

/-- An assignment satisfies a literal exactly when it satisfies the formula the
literal abbreviates. -/
theorem Lit.sat_iff_sat_toFml (v : Assign V) (l : Lit V) : Lit.Sat v l ↔ v ⊨ l.toFml := by
  obtain ⟨p, b⟩ := l
  cases b <;> simp [Lit.Sat, Lit.toFml]

/-- The two polarities of `p` are *complementary* — **Definition 12**: every
assignment satisfies exactly one of them. -/
theorem Lit.sat_compl_iff (v : Assign V) (l : Lit V) :
    Lit.Sat v (l.1, !l.2) ↔ ¬ Lit.Sat v l := by
  obtain ⟨p, b⟩ := l
  cases h : v p <;> cases b <;> simp [Lit.Sat, h]

/-- A clause containing both polarities of a proposition is **valid**: nothing in
**Definition 12** forbids a clause such as `{p, (¬p)}`, and every assignment
satisfies it. -/
theorem Clause.sat_of_complementary {C : Clause V} {p : V} (h₁ : (p, true) ∈ C)
    (h₂ : (p, false) ∈ C) (v : Assign V) : C.Sat v := by
  cases h : v p
  · exact ⟨(p, false), h₂, h⟩
  · exact ⟨(p, true), h₁, h⟩

/-- **The empty CNF is satisfied by every assignment** — the remark after
**Definition 12**: it is the empty conjunction. -/
theorem CNF.sat_empty (v : Assign V) : (∅ : CNF V).Sat v :=
  fun C hC => absurd hC (Finset.not_mem_empty C)

/-- `{∅}`, the CNF whose only clause is the empty one, is unsatisfiable — the
notes' remark after **Definition 12** that the two degenerate readings of `∅`
point in opposite directions. -/
theorem CNF.unsatisfiable_singleton_empty : ({∅} : CNF V).Unsatisfiable :=
  CNF.unsatisfiable_of_empty_mem (Finset.mem_singleton_self _)

/-- `φ` and the CNF `Φ` are *equivalent* — **Definition 9**, across the two
representations: they have the same models. -/
def EquivCNF (φ : Fml V) (Φ : CNF V) : Prop := ∀ v : Assign V, v ⊨ φ ↔ Φ.Sat v

/-! ## The propositions of a formula, as a finite set -/

section Canonical

variable [DecidableEq V]

/-- `occ(φ)` (**Definition 7**) as a `Finset`, so that the assignments to it can
be enumerated.  `Fml.mem_vars` says it has the same elements as `Fml.occ`. -/
def Fml.vars : Fml V → Finset V
  | .atom p => {p}
  | .neg φ => φ.vars
  | .bin _ φ₁ φ₂ => φ₁.vars ∪ φ₂.vars

@[simp] theorem Fml.mem_vars {φ : Fml V} {p : V} : p ∈ φ.vars ↔ p ∈ φ.occ := by
  induction φ with
  | atom q => simp [Fml.vars]
  | neg φ ih => simpa [Fml.vars] using ih
  | bin c φ₁ φ₂ ih₁ ih₂ => simp [Fml.vars, ih₁, ih₂]

/-! ## The direct conversion into an equivalent CNF -/

/-- The assignment that sets exactly the propositions of `T` to `T`. -/
def indicator (T : Finset V) : Assign V := fun q => decide (q ∈ T)

/-- The clause over `S` that the assignment `w`, restricted to `S`, alone
falsifies: for each `q ∈ S` it contains `(¬q)` if `w` sets `q` to `T`, and `q`
otherwise. -/
def blockingClause (S : Finset V) (w : Assign V) : Clause V :=
  S.image fun q => (q, !(w q))

/-- `v` satisfies the blocking clause of `w` over `S` iff `v` differs from `w`
somewhere on `S`. -/
theorem blockingClause_sat_iff {S : Finset V} {w v : Assign V} :
    (blockingClause S w).Sat v ↔ ∃ q ∈ S, v q ≠ w q := by
  simp only [blockingClause, Clause.Sat, Finset.mem_image, Lit.Sat]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    refine ⟨q, hq, ?_⟩
    cases hv : v q <;> cases hw : w q <;> simp_all
  · rintro ⟨q, hq, h⟩
    refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
    cases hv : v q <;> cases hw : w q <;> simp_all

/-- Whether the assignment `T` falsifies `φ`, decided classically.

Classically, and explicitly so: the instance `decidableSat` would otherwise be
found, and it rests on the proof of **Lemma 4** in `Semantics/Basic.lean`.
Deciding classically keeps this file independent of that proof. -/
noncomputable def falsifies (φ : Fml V) (T : Finset V) : Bool :=
  @decide (¬ (indicator T ⊨ φ)) (Classical.propDecidable _)

theorem falsifies_eq_true {φ : Fml V} {T : Finset V} :
    falsifies φ T = true ↔ ¬ (indicator T ⊨ φ) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The direct conversion of the notes: one blocking clause over `occ(φ)` for
each assignment to `occ(φ)` that falsifies `φ`.  The subsets `T ⊆ occ(φ)` are the
assignments to `occ(φ)`, in the notes' set notation. -/
noncomputable def canonicalCNF (φ : Fml V) : CNF V :=
  (φ.vars.powerset.filter fun T => falsifies φ T = true).image
    fun T => blockingClause φ.vars (indicator T)

/-- **The direct conversion is correct**: `canonicalCNF φ` is equivalent to `φ`
(**Theorem 3** for the set representation; the notes' form is `equiv_cnfFml`).
"The conjunction of these clauses is falsified by exactly the assignments that
falsify `φ`."  Both directions are the Relevance Lemma (**Lemma 5**). -/
theorem equivCNF_canonicalCNF (φ : Fml V) : EquivCNF φ (canonicalCNF φ) := by
  intro v
  constructor
  · intro hv C hC
    simp only [canonicalCNF, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset] at hC
    obtain ⟨T, ⟨-, hT⟩, rfl⟩ := hC
    rw [falsifies_eq_true] at hT
    rw [blockingClause_sat_iff]
    by_contra h
    push_neg at h
    exact hT ((sat_iff_of_agree_on_occ φ fun p hp => h p (Fml.mem_vars.2 hp)).1 hv)
  · intro hΦ
    refine Classical.byContradiction fun hv => ?_
    let T := φ.vars.filter fun q => v q = true
    have hagree : ∀ p ∈ φ.occ, v p = indicator T p := by
      intro p hp
      have hp' := Fml.mem_vars.2 hp
      cases h : v p <;> simp [indicator, T, hp', h]
    have hT : ¬ (indicator T ⊨ φ) := fun h => hv ((sat_iff_of_agree_on_occ φ hagree).2 h)
    have hC := hΦ (blockingClause φ.vars (indicator T)) (by
      simp only [canonicalCNF]
      exact Finset.mem_image.2
        ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
          falsifies_eq_true.2 hT⟩, rfl⟩)
    obtain ⟨q, hq, hne⟩ := blockingClause_sat_iff.1 hC
    exact hne (hagree q (Fml.mem_vars.1 hq))

/-- Every formula has an equivalent CNF. -/
theorem exists_equivCNF (φ : Fml V) : ∃ Φ : CNF V, EquivCNF φ Φ :=
  ⟨canonicalCNF φ, equivCNF_canonicalCNF φ⟩

/-- "The price is size": the direct conversion has at most `2^|occ(φ)|`
clauses. -/
theorem card_canonicalCNF_le (φ : Fml V) : (canonicalCNF φ).card ≤ 2 ^ φ.vars.card :=
  Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (Finset.card_powerset _).le)

end Canonical

/-! ## No equivalent CNF avoids the blow-up -/

/-- The formula `((p₀ ∧ q₀) ∨ ((p₁ ∧ q₁) ∨ ⋯ ∨ (pₙ ∧ qₙ)))` of the notes, with
`n + 1` pairs (a formula cannot be an empty disjunction). -/
def pairsFml : (n : ℕ) → (Fin (n + 1) → V) → (Fin (n + 1) → V) → Fml V
  | 0, p, q => .bin .and (.atom (p 0)) (.atom (q 0))
  | n + 1, p, q =>
      .bin .or (.bin .and (.atom (p 0)) (.atom (q 0))) (pairsFml n (Fin.tail p) (Fin.tail q))

theorem sat_pairsFml (v : Assign V) :
    ∀ (n : ℕ) (p q : Fin (n + 1) → V),
      v ⊨ pairsFml n p q ↔ ∃ i, v (p i) = true ∧ v (q i) = true
  | 0, p, q => by simp [pairsFml, Fin.exists_fin_one]
  | n + 1, p, q => by
      simp only [pairsFml, sat_or, sat_and, sat_atom, sat_pairsFml v n, Fin.exists_fin_succ]
      rfl

open Classical in
/-- **Any CNF with the models of `(p₁ ∧ q₁) ∨ ⋯ ∨ (pₙ ∧ qₙ)` has at least `2ⁿ`
clauses**, for any `2n` distinct propositions.  See the module docstring for the
argument. -/
theorem two_pow_le_card {n : ℕ} (p q : Fin n → V) (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j) (Φ : CNF V)
    (hΦ : ∀ v : Assign V, Φ.Sat v ↔ ∃ i, v (p i) = true ∧ v (q i) = true) :
    2 ^ n ≤ Φ.card := by
  -- `σ f` makes `pᵢ` false when `f i`, and `qᵢ` false otherwise.
  let σ : (Fin n → Bool) → Assign V := fun f x =>
    decide ((∃ i, q i = x ∧ f i = true) ∨ (∃ i, p i = x ∧ f i = false))
  have hσp : ∀ f i, σ f (p i) = !f i := by
    intro f i
    have hqp : ∀ j, q j ≠ p i := fun j h => hpq i j h.symm
    cases h : f i <;> simp [σ, hqp, hp.eq_iff, h]
  have hσq : ∀ f i, σ f (q i) = f i := by
    intro f i
    have hpq' : ∀ j, p j ≠ q i := fun j => hpq j i
    cases h : f i <;> simp [σ, hpq', hq.eq_iff, h]
  -- Each `σ f` falsifies the formula, hence some clause `C f`.
  have hfalse : ∀ f, ∃ C ∈ Φ, ¬ C.Sat (σ f) := by
    intro f
    by_contra h
    push_neg at h
    obtain ⟨i, h₁, h₂⟩ := (hΦ (σ f)).1 h
    rw [hσp] at h₁
    rw [hσq] at h₂
    simp_all
  choose C hCΦ hCσ using hfalse
  -- Every such clause contains `pᵢ` or `qᵢ` positively, for every `i`.
  have key : ∀ f i, (p i, true) ∈ C f ∨ (q i, true) ∈ C f := by
    intro f i
    by_contra h
    push_neg at h
    let τ := Function.update (Function.update (σ f) (p i) true) (q i) true
    have hτ : Φ.Sat τ := (hΦ τ).2
      ⟨i, by simp [τ, Function.update_of_ne (hpq i i)], by simp [τ]⟩
    obtain ⟨⟨x, b⟩, hl, hs⟩ := hτ (C f) (hCΦ f)
    by_cases hx₁ : x = q i
    · subst hx₁
      simp only [Lit.Sat, τ, Function.update_self] at hs
      subst hs
      exact h.2 hl
    by_cases hx₂ : x = p i
    · subst hx₂
      simp only [Lit.Sat, τ, Function.update_of_ne hx₁, Function.update_self] at hs
      subst hs
      exact h.1 hl
    · simp only [Lit.Sat, τ, Function.update_of_ne hx₁, Function.update_of_ne hx₂] at hs
      exact hCσ f ⟨(x, b), hl, hs⟩
  -- ... and `σ f` falsifies that literal, which pins down `f i`.
  have hpf : ∀ f i, (p i, true) ∈ C f → f i = true := by
    intro f i h
    by_contra hf
    exact hCσ f ⟨(p i, true), h, by simp [Lit.Sat, hσp, hf]⟩
  have hqf : ∀ f i, (q i, true) ∈ C f → f i = false := by
    intro f i h
    by_contra hf
    exact hCσ f ⟨(q i, true), h, by simpa [Lit.Sat, hσq] using hf⟩
  have hinj : Set.InjOn C (Finset.univ : Finset (Fin n → Bool)) := by
    intro f _ g _ hfg
    funext i
    rcases key f i with h | h
    · rw [hpf f i h, hpf g i (hfg ▸ h)]
    · rw [hqf f i h, hqf g i (hfg ▸ h)]
  have hcard := Finset.card_le_card_of_injOn C (fun f _ => hCΦ f) hinj
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using hcard

/-- **The notes' lower bound**, for the formula itself: every CNF equivalent to
`((p₀ ∧ q₀) ∨ ⋯ ∨ (pₙ ∧ qₙ))` has at least `2ⁿ⁺¹` clauses. -/
theorem two_pow_le_card_of_equivCNF {n : ℕ} (p q : Fin (n + 1) → V)
    (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (Φ : CNF V) (hΦ : EquivCNF (pairsFml n p q) Φ) : 2 ^ (n + 1) ≤ Φ.card :=
  two_pow_le_card p q hp hq hpq Φ fun v => (hΦ v).symm.trans (sat_pairsFml v n p q)

end PropLogic
