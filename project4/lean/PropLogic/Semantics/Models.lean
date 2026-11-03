/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Basic

/-!
# Models, satisfiability and validity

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
theorem equiv_iff_xor_unsatisfiable (φ₁ φ₂ : Fml P) :
    φ₁ ≡ᶠ φ₂ ↔ Unsatisfiable
      (Fml.bin .or (Fml.bin .and φ₁ (Fml.neg φ₂)) (Fml.bin .and φ₂ (Fml.neg φ₁))) := by
  rw [equiv_iff_forall, unsatisfiable_iff]
  constructor
  · intro h v hv
    simp only [sat_or, sat_and, sat_neg] at hv
    rcases hv with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · exact h₂ ((h v).mp h₁)
    · exact h₁ ((h v).mpr h₂)
  · intro h v
    have hv := h v
    simp only [sat_or, sat_and, sat_neg] at hv
    constructor
    · intro h₁
      by_contra h₂
      exact hv (Or.inl ⟨h₁, h₂⟩)
    · intro h₂
      by_contra h₁
      exact hv (Or.inr ⟨h₂, h₁⟩)

/-- The notes state satisfiability and unsatisfiability as complementary; here
that is a theorem, since `Unsatisfiable` is stated as `model(φ) = ∅`. -/
theorem unsatisfiable_iff_not_satisfiable (φ : Fml P) : Unsatisfiable φ ↔ ¬ Satisfiable φ := by
  rw [unsatisfiable_iff, satisfiable_iff]
  constructor
  · rintro h ⟨v, hv⟩
    exact h v hv
  · intro h v hv
    exact h ⟨v, hv⟩

end PropLogic
