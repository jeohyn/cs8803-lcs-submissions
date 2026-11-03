/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Basic

/-!
# The Relevance Lemma

This file formalizes the *Relevance* paragraph of §2.3 ("Semantics") of the
notes: the set `occ(φ)` of propositions occurring in a formula
(**Definition 7**) and the **Relevance Lemma** (**Lemma 5**), which
says the value of `φ` under an assignment depends only on what the assignment
does on `occ(φ)`.  Numbering refers to the course notes (`main.pdf`).

## Set notation, and the pointwise form

The notes state the hypothesis in set notation, `v₁ ∩ occ(φ) = v₂ ∩ occ(φ)`,
reading an assignment as the set `{p | v p = T}`, and then remark that this
says exactly `v₁(p) = v₂(p)` for every `p ∈ occ(φ)`.  We prove the pointwise
form `value_eq_of_agree_on_occ` — it is the one the induction wants, and the
one later proofs apply — and derive the notes' statement `relevance` from it
via `inter_occ_eq_iff`, which is that remark.

## Independence from Lemma 4

The notes' closing remark obtains the `⊨` form of the lemma from **Lemma 4**
(`sat_iff_value`).  `sat_iff_of_agree_on_occ` is instead proved here by its own
induction, the same one as for `value`, so that nothing in this file depends on
the proofs in `Semantics/Basic.lean`.

That is a choice, not a constraint, and Exercise 4 is where it shows: the
notes' two-line derivation through **Lemma 4** proves the same statement and is
accepted, but it makes this file's axiom profile depend on Exercise 5.
Writing the induction instead keeps the two modules independent — which is also
why the module is worth reading before `Semantics/Models.lean`, whose every
proof does lean on **Lemma 4**.
-/

namespace PropLogic

universe u

variable {P : Type u}

/-! ## Occurring propositions -/

/-- `φ.occ`, the set of propositions occurring in `φ` — **Definition 7**.

A `Set` rather than a `Finset`, to match the notes' `occ : Form → 2^Prop` and to
avoid a `DecidableEq P` assumption the lemma does not need. -/
def Fml.occ : Fml P → Set P
  | .atom p => {p}
  | .neg φ => occ φ
  | .bin _ φ₁ φ₂ => occ φ₁ ∪ occ φ₂

@[simp] theorem Fml.occ_atom (p : P) : (Fml.atom p).occ = {p} := rfl

@[simp] theorem Fml.occ_neg (φ : Fml P) : (Fml.neg φ).occ = φ.occ := rfl

@[simp] theorem Fml.occ_bin (c : Conn) (φ₁ φ₂ : Fml P) :
    (Fml.bin c φ₁ φ₂).occ = φ₁.occ ∪ φ₂.occ := rfl

/-! ## The Relevance Lemma -/

/-- **Lemma 5** (Relevance Lemma), pointwise form: if `v₁` and `v₂` agree on every
proposition occurring in `φ`, then `v₁[φ] = v₂[φ]`.

The notes prove this by induction on the strata; here the induction is
structural over `Fml`, which is the same case analysis.  In the `bin` case the
notes' `occ(φₖ) ⊆ occ(φ')` is `Set.mem_union_left` / `Set.mem_union_right`. -/
theorem value_eq_of_agree_on_occ {v₁ v₂ : Assign P} (φ : Fml P)
    (h : ∀ p ∈ φ.occ, v₁ p = v₂ p) : value v₁ φ = value v₂ φ := by
  induction φ with
  | atom p => exact h p rfl
  | neg φ ih => simp [ih h]
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      have h₁ : value v₁ φ₁ = value v₂ φ₁ :=
        ih₁ fun p hp => h p (Set.mem_union_left _ hp)
      have h₂ : value v₁ φ₂ = value v₂ φ₂ :=
        ih₂ fun p hp => h p (Set.mem_union_right _ hp)
      cases c <;> simp [h₁, h₂]

/-- The notes' remark after the statement of the Relevance Lemma: read in set
notation, `v₁ ∩ occ(φ) = v₂ ∩ occ(φ)` says exactly that `v₁` and `v₂` agree on
`occ(φ)`. -/
theorem inter_occ_eq_iff {v₁ v₂ : Assign P} (φ : Fml P) :
    {p | v₁ p = true} ∩ φ.occ = {p | v₂ p = true} ∩ φ.occ ↔
      ∀ p ∈ φ.occ, v₁ p = v₂ p := by
  constructor
  · intro h p hp
    have hp' := Set.ext_iff.mp h p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_iff_left hp] at hp'
    cases h₁ : v₁ p <;> cases h₂ : v₂ p <;> simp_all
  · intro h
    ext p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hv, hp⟩
      exact ⟨(h p hp) ▸ hv, hp⟩
    · rintro ⟨hv, hp⟩
      exact ⟨(h p hp).symm ▸ hv, hp⟩

/-- **Lemma 5** (Relevance Lemma), as the notes state it: if
`v₁ ∩ occ(φ) = v₂ ∩ occ(φ)`, then `v₁[φ] = v₂[φ]`. -/
theorem relevance {v₁ v₂ : Assign P} (φ : Fml P)
    (h : {p | v₁ p = true} ∩ φ.occ = {p | v₂ p = true} ∩ φ.occ) :
    value v₁ φ = value v₂ φ :=
  value_eq_of_agree_on_occ φ ((inter_occ_eq_iff φ).mp h)

/-- The Relevance Lemma for `⊨`: if `v₁` and `v₂` agree on `occ(φ)`, then
`v₁ ⊨ φ` iff `v₂ ⊨ φ` — the notes' closing remark.  Proved by the same induction
as `value_eq_of_agree_on_occ` rather than through **Lemma 4**; see the module
docstring. -/
theorem sat_iff_of_agree_on_occ {v₁ v₂ : Assign P} (φ : Fml P)
    (h : ∀ p ∈ φ.occ, v₁ p = v₂ p) : v₁ ⊨ φ ↔ v₂ ⊨ φ := by
  induction φ with
  | atom p => simp [h p rfl]
  | neg φ ih => simp [ih h]
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      have h₁ : v₁ ⊨ φ₁ ↔ v₂ ⊨ φ₁ :=
        ih₁ fun p hp => h p (Set.mem_union_left _ hp)
      have h₂ : v₁ ⊨ φ₂ ↔ v₂ ⊨ φ₂ :=
        ih₂ fun p hp => h p (Set.mem_union_right _ hp)
      cases c <;> simp [h₁, h₂]

end PropLogic

-- #print axioms PropLogic.valid_iff
#print axioms PropLogic.relevance
-- #print axioms PropLogic.unsatisfiable_iff_not_satisfiable
#print axioms PropLogic.sat_iff_of_agree_on_occ

-- #print axioms PropLogic.equiv_iff_xor_unsatisfiable
