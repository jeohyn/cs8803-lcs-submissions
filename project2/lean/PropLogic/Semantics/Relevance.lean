/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Basic

/-!
# The Relevance Lemma  —  LEAN PROJECT 2

Two proofs in this file have been replaced by `sorry`, each marked

    EXERCISE n

with a hint.  Restore them.  Do not change any definition or theorem
statement.  The induction that carries the lemma, `value_eq_of_agree_on_occ`,
is given in full, and is the model for Exercise 4.

The project's other four exercises are in `Semantics/Basic.lean` and
`Semantics/Models.lean`.  Exercise numbers run 1–6 across the three files and
follow the handout's order, which is roughly increasing difficulty and is
deliberately *not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the `#print axioms`
audit listed in the handout mentions only `propext`, `Classical.choice`,
`Quot.sound`.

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
/- EXERCISE 2  **Lemma 5** in the notes' own words, and one term: everything it
   needs is proved directly above it.

   `inter_occ_eq_iff` converts the notes' set-notation hypothesis into the
   pointwise one, and `value_eq_of_agree_on_occ` consumes exactly that.  The
   only thing to get right is that `inter_occ_eq_iff` is a biconditional, so
   only one of its two directions applies here. -/
theorem relevance {v₁ v₂ : Assign P} (φ : Fml P)
    (h : {p | v₁ p = true} ∩ φ.occ = {p | v₂ p = true} ∩ φ.occ) :
    value v₁ φ = value v₂ φ :=
    -- h: {p | v₁ p = true} ∩ φ.occ = {p | v₂ p = true} ∩ φ.occ
  value_eq_of_agree_on_occ φ ((inter_occ_eq_iff φ).mp h)

/-- The Relevance Lemma for `⊨`: if `v₁` and `v₂` agree on `occ(φ)`, then
`v₁ ⊨ φ` iff `v₂ ⊨ φ` — the notes' closing remark.  Proved by the same induction
as `value_eq_of_agree_on_occ` rather than through **Lemma 4**; see the module
docstring. -/
/- EXERCISE 4  The Relevance Lemma for `⊨` instead of `[·]`.  There are two
   routes, and both are accepted.

   The one this file takes is `value_eq_of_agree_on_occ` above, transposed:
   the same three-case induction, line for line, with an `Iff` wherever it has
   an equation.  In the `atom` case the hypothesis applies at `p`, and `rfl`
   proves `p ∈ occ(p)` because `occ(p)` is the singleton `{p}`; the `neg` case
   is one `simp` with the induction hypothesis; the `bin` case names both
   induction hypotheses, restricting the agreement to each side with
   `Set.mem_union_left` and `Set.mem_union_right`, and then splits on the
   connective.

   The other is the notes' closing remark: **Lemma 4** turns each `⊨` into a
   claim about `value`, and `value_eq_of_agree_on_occ` finishes.  It is two
   lines.  It also makes this theorem depend on **Lemma 4**, which is
   Exercise 5, so the axiom audit will show it — see the module docstring.
   Write one, then write the other and compare them. -/
theorem sat_iff_of_agree_on_occ {v₁ v₂ : Assign P} (φ : Fml P)
    (h : ∀ p ∈ φ.occ, v₁ p = v₂ p) : v₁ ⊨ φ ↔ v₂ ⊨ φ := by
  -- change v₁ ⊨ φ ↔ v₂ ⊨ φ to value v₁ φ = true ↔ value v₂ φ = true
  simp only [sat_iff_value]
  rw [value_eq_of_agree_on_occ φ h]

end PropLogic

#print axioms PropLogic.relevance
#print axioms PropLogic.sat_iff_of_agree_on_occ
