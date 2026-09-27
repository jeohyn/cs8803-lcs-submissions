/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Basic
import PropLogic.Semantics.Relevance

/-!
# Models, satisfiability and validity  —  LEAN PROJECT 2

Three proofs in this file have been replaced by `sorry`, each marked

    EXERCISE n

with a hint.  Restore them.  Do not change any definition or theorem
statement.  Every one of them has a sibling left intact nearby: for Exercise 1
it is `unsatisfiable_iff`, and for Exercises 3 and 6 it is **Lemma 6**,
`valid_iff_neg_unsatisfiable`, whose proof has the same skeleton as both.

The project's other three exercises are in `Semantics/Basic.lean` and
`Semantics/Relevance.lean`.  Exercise numbers run 1–6 across the three files
and follow the handout's order, which is roughly increasing difficulty and is
deliberately *not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the `#print axioms`
audit listed in the handout mentions only `propext`, `Classical.choice`,
`Quot.sound`.

This file formalizes §2.4 ("Satisfiability and Validity") of the notes: the set
`model(φ)` of **Definition 8**, semantic equivalence (**Definition 9**), the
trichotomy satisfiable / unsatisfiable / valid of **Definition 10**, the two
lemmas that reduce validity and equivalence to unsatisfiability (**Lemma 6** and
**Lemma 7**).  Numbering refers to the course notes (`main.pdf`).

## Sets of assignments, not truth tables

The notes phrase everything through `model(φ) ⊆ 2^Prop`, so we do too:
`models` is a `Set (Assign P)`, `Satisfiable` is `(models φ).Nonempty`,
`Unsatisfiable` is `models φ = ∅` and `Valid` is `models φ = Set.univ`.  Each
definition is immediately paired with an "unfolding" lemma
(`satisfiable_iff`, `unsatisfiable_iff`, `valid_iff`, `equiv_iff_forall`)
turning it into the pointwise statement that later proofs actually use.  Keeping
both presentations is what makes the notes' set-level arguments (e.g. "there
cannot exist an element of `model(...)`") transcribe directly.

## Classical reasoning

`valid_iff_neg_unsatisfiable`, `equiv_iff_xor_unsatisfiable` and
`unsatisfiable_iff_not_satisfiable` are all classical: `Sat` is `Prop`-valued
and the notes' proofs are by contradiction.  We use `by_contra` freely.  Nothing
in this file is `Bool`-valued or computable; the decision procedure that makes
`Satisfiable` a *problem* is **Algorithm 1**, in `SAT/Naive.lean`, because it
belongs to §2.5 and this module is §2.4.
-/

namespace PropLogic

universe u

variable {P : Type u}

/-! ## Models -/

/-- `models φ`, the set of all assignments satisfying `φ` — **Definition 8**:
`model(φ) = {v | v ⊨ φ}`. -/
def models (φ : Fml P) : Set (Assign P) := {v | v ⊨ φ}

@[simp] theorem mem_models {v : Assign P} {φ : Fml P} : v ∈ models φ ↔ v ⊨ φ := Iff.rfl

/-! ## Semantic equivalence -/

/-- Semantic equivalence — **Definition 9**: `φ ≡ θ` when
`model(φ) = model(θ)`. -/
def Equiv (φ θ : Fml P) : Prop := models φ = models θ

@[inherit_doc] scoped infix:50 " ≡ᶠ " => Equiv

/-! ## Satisfiable, unsatisfiable, valid -/

/-- `φ` is *satisfiable* when `model(φ) ≠ ∅` — **Definition 10**. -/
def Satisfiable (φ : Fml P) : Prop := (models φ).Nonempty

/-- `φ` is *unsatisfiable* when `model(φ) = ∅` — **Definition 10**. -/
def Unsatisfiable (φ : Fml P) : Prop := models φ = ∅

/-- `φ` is *valid* when `model(φ) = 2^Prop`, i.e. every assignment satisfies it
— **Definition 10**. -/
def Valid (φ : Fml P) : Prop := models φ = Set.univ

/-! ## Unfolding lemmas -/

theorem satisfiable_iff (φ : Fml P) : Satisfiable φ ↔ ∃ v, v ⊨ φ := Iff.rfl

theorem unsatisfiable_iff (φ : Fml P) : Unsatisfiable φ ↔ ∀ v, ¬ (v ⊨ φ) := by
  simp [Unsatisfiable, models, Set.eq_empty_iff_forall_not_mem]

/- EXERCISE 1  One line, and `unsatisfiable_iff` directly above is the model:
   the same `simp [<the definition>, models, <a Mathlib lemma about sets>]`.
   The set lemma you want is the `Set.univ` counterpart of
   `Set.eq_empty_iff_forall_not_mem`.  `exact?` will not find it (the goal is
   not closed by a single lemma), but `simp?` and Mathlib's naming convention
   — the statement read left to right, in words — will. -/
theorem valid_iff (φ : Fml P) : Valid φ ↔ ∀ v, v ⊨ φ := by
  simp [Valid, models, Set.eq_univ_iff_forall]

theorem equiv_iff_forall (φ θ : Fml P) : φ ≡ᶠ θ ↔ ∀ v, (v ⊨ φ ↔ v ⊨ θ) := by
  simp [Equiv, models, Set.ext_iff]

/-! ## `≡ᶠ` is an equivalence relation -/

theorem equiv_refl (φ : Fml P) : φ ≡ᶠ φ := rfl

theorem equiv_symm {φ θ : Fml P} (h : φ ≡ᶠ θ) : θ ≡ᶠ φ := Eq.symm h

theorem equiv_trans {φ θ ψ : Fml P} (h₁ : φ ≡ᶠ θ) (h₂ : θ ≡ᶠ ψ) : φ ≡ᶠ ψ := Eq.trans h₁ h₂

/-- Semantic equivalence is an equivalence relation — implicit in the notes'
use of the symbol `≡`. -/
theorem equivalence_equiv : Equivalence (PropLogic.Equiv (P := P)) :=
  ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-! ## Reducing validity and equivalence to unsatisfiability -/

/-- **Lemma 6**: `φ` is valid iff `(¬φ)` is unsatisfiable. -/
theorem valid_iff_neg_unsatisfiable (φ : Fml P) : Valid φ ↔ Unsatisfiable (Fml.neg φ) := by
  rw [valid_iff, unsatisfiable_iff]
  constructor
  · intro h v hv
    exact hv (h v)
  · intro h v
    by_contra hv
    exact h v hv

/-- **Lemma 7**: `φ₁ ≡ φ₂` iff `((φ₁ ∧ (¬φ₂)) ∨ (φ₂ ∧ (¬φ₁)))` is
unsatisfiable. -/
/- EXERCISE 6  **Lemma 7**, and the longest proof in the project.  **Lemma 6**
   above is the model for its skeleton; the notes' proof is the model for its
   content.  Transcribe that: four cases, two per direction, three lines
   each.

   * Rewrite both sides pointwise (`equiv_iff_forall`, `unsatisfiable_iff`) and
     `constructor`.
   * In both directions, `simp only [sat_or, sat_and, sat_neg]` turns the big
     formula's satisfaction into a statement built from `∨`, `∧` and `¬` that
     you can take apart — or assemble — directly.
   * Forward: `rcases` the disjunction into the notes' two cases; in each,
     the equivalence at `v` contradicts one of the two negations.
   * Backward: prove the two implications of the biconditional separately, each
     by `by_contra`, and in each case feed the unsatisfiability hypothesis the
     disjunct you have just built with `Or.inl` / `Or.inr`. -/
theorem equiv_iff_xor_unsatisfiable (φ₁ φ₂ : Fml P) :
    φ₁ ≡ᶠ φ₂ ↔ Unsatisfiable
      (Fml.bin .or (Fml.bin .and φ₁ (Fml.neg φ₂)) (Fml.bin .and φ₂ (Fml.neg φ₁))) := by
  -- rewrite both sides
  rw[equiv_iff_forall, unsatisfiable_iff]
  -- constructor
  constructor
  -- → start
  intro h v
  simp only [sat_or, sat_and, sat_neg]
  specialize h v
  intro h_or
  rcases h_or with ⟨h1, h2⟩ | ⟨h3, h4⟩
  --φ₁ true φ₂ false - h(v ⊨ φ₁ ↔ v ⊨ φ₂) contradict
  exact h2 (h.mp h1)
  --φ₂ true φ₁ false - h(v ⊨ φ₁ ↔ v ⊨ φ₂) contradict
  exact h4 (h.mpr h3)

  -- ← start
  -- h ¬(v ⊨ φ₁ ∧ ¬v ⊨ φ₂ ∨ v ⊨ φ₂ ∧ ¬v ⊨ φ₁)
  intro h v
  simp only [sat_or, sat_and, sat_neg] at h
  constructor
  -- φ₁ →  φ₂ φ₁ true, φ₂ false
  intro h1
  by_contra h2
  -- h left(v ⊨ φ₁ ∧ ¬v ⊨ φ₂) - contradict
  exact h v (Or.inl ⟨h1, h2⟩)
  -- φ₂ →  φ₁ φ₁ false, φ₂ true
  intro h3
  by_contra h4
  --h right(v ⊨ φ₂ ∧ ¬v ⊨ φ₁) - contradict
  exact h v (Or.inr ⟨h3, h4⟩)


/-- The notes state satisfiability and unsatisfiability as complementary; here
that is a theorem, since `Unsatisfiable` is stated as `model(φ) = ∅`. -/
/- EXERCISE 3  Rewrite both sides pointwise, `constructor`, and prove the two
   directions.  **Lemma 6** above is the model — same skeleton — and this one
   is shorter, because neither direction needs `by_contra`: each is a direct
   contradiction.

   * Forward, the hypothesis after `rw` is `∀ v, ¬ (v ⊨ φ)` and the goal is
     `¬ ∃ v, v ⊨ φ`, so `rintro ⟨v, hv⟩` destructs the witness on the way in.
   * Backward, you have `¬ ∃ v, v ⊨ φ` and a `v` with `v ⊨ φ`; the anonymous
     constructor builds the existential that contradicts it. -/
theorem unsatisfiable_iff_not_satisfiable (φ : Fml P) : Unsatisfiable φ ↔ ¬ Satisfiable φ := by
  rw [unsatisfiable_iff, satisfiable_iff]
  constructor
  -- →
  --∀ v, ¬ (v ⊨ φ)
  intro h
  -- hv: v ⊨ φ
  rintro ⟨v, hv⟩
  --contradict
  --assign v to h and then assign hv
  exact h v hv

  -- ←
  -- h : ¬ ∃ v, v ⊨ φ
  -- hv : v ⊨ φ
  intro h v hv
  --contradict
  -- assign ⟨v, hv⟩ to h together
  exact h ⟨v, hv⟩

end PropLogic

#print axioms PropLogic.valid_iff -- 1
#print axioms PropLogic.relevance -- 2
#print axioms PropLogic.unsatisfiable_iff_not_satisfiable -- 3
#print axioms PropLogic.sat_iff_of_agree_on_occ -- 4
#print axioms PropLogic.sat_iff_value -- 5
#print axioms PropLogic.equiv_iff_xor_unsatisfiable -- 6
