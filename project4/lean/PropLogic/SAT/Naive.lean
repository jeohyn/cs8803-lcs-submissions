/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Models
import Mathlib.Data.Fintype.Pi

/-!
# The naive SAT algorithm

This file formalizes the opening of §2.5 ("SAT Solving") of the notes: the SAT
problem (**Definition 11**) and the naive procedure that decides it
(**Algorithm 1**).  Numbering refers to the course notes (`main.pdf`).

## Why this is its own module

`naiveSat` needs nothing from §2.5 beyond `Satisfiable`, so it could have lived
in `Semantics/Models.lean` next to that definition.  It lives here because
module boundaries follow the notes' section boundaries: `Semantics/Models.lean`
is exactly §2.4, and **Algorithm 1** is §2.5.

## `Definition 11` is `Satisfiable`

The notes define the SAT *problem* — given `φ`, decide whether it is
satisfiable.  There is nothing to add to `Satisfiable` (**Definition 10**) to
say that: what makes it a *problem* rather than a proposition is that it is
decidable, and `naiveSat` is the witness.  So **Definition 11** is recorded here
as the pair `naiveSat` / `naiveSat_correct` rather than as a definition of its
own.

## Finiteness

`naiveSat` quantifies over all of `Assign P = P → Bool`.  That is a decidable
quantifier exactly when `P` is a finite type with decidable equality, which is
the notes' standing assumption that `Prop` is a finite alphabet with
`2^|Prop|` assignments.  `Fintype P` and `DecidableEq P` give
`Fintype (P → Bool)` via `Pi.fintype`, hence `Fintype.decidableExistsFintype`.

The enumeration that instance performs *is* the notes' loop over all
`2^|Prop|` assignments; the algorithm has not disappeared into the notation.
-/

namespace PropLogic

universe u

variable {P : Type u}

/-! ## The naive SAT algorithm

It enumerates all `2^|Prop|` assignments and evaluates `value` on each;
**Lemma 4** is what makes that `Bool`-valued computation agree with the
`Prop`-valued specification. -/

section Finite

variable [Fintype P] [DecidableEq P]

/-- **Algorithm 1** (Naive SAT): try every assignment, and return the
disjunction of the results. -/
def naiveSat (φ : Fml P) : Bool :=
  decide (∃ v : Assign P, value v φ = true)

/-- **Algorithm 1** decides satisfiability — and so **Definition 11**'s SAT
problem is decidable for a finite alphabet. -/
theorem naiveSat_correct (φ : Fml P) : naiveSat φ = true ↔ Satisfiable φ := by
  rw [satisfiable_iff]
  simp only [naiveSat, decide_eq_true_eq]
  exact exists_congr fun v => (sat_iff_value v φ).symm

end Finite

end PropLogic
