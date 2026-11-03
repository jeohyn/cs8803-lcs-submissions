/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.ThreeColor.Problem

/-!
# Encoding D — the notes' encoding, constraint by constraint

The author's description, as submitted:

> This is the notes' `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃` over the propositions `P_{ij}`, with
> one change of presentation: instead of choosing three pairs of colours for
> `Ψ₃`, I forbid every ordered pair `(j, k)` with `j ≠ k`.  That is six pairs
> rather than three, but there is no hand-written list to get wrong.
-/

namespace PropLogic.ThreeColor.EncodingD

open Finset

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The propositions: `(i, j)` is `P_{ij}`, "vertex `i` has colour `j`". -/
abbrev Var (V : Type u) := V × Fin 3

/-- "Vertex `i` does not have colour `j`": the literal `¬P_{ij}`. -/
def notHas (i : V) (j : Fin 3) : Lit (Var V) := ((i, j), false)

/-- `Ψ₁`: for each edge `(m, n)` and colour `j`, the clause `¬P_{mj} ∨ ¬P_{nj}`. -/
def psi1 (E : Finset (V × V)) : CNF (Var V) :=
  E.biUnion fun e =>
    (univ : Finset (Fin 3)).image fun j => ({notHas e.1 j, notHas e.2 j} : Clause (Var V))

/-- `Ψ₂`: for each vertex `i`, the clause `P_{i0} ∨ P_{i1} ∨ P_{i2}`. -/
def psi2 : CNF (Var V) :=
  (univ : Finset V).image fun i =>
    (univ : Finset (Fin 3)).image fun j => ((i, j), true)

/-- `Ψ₃`: for each vertex `i` and colours `j ≠ k`, the clause `¬P_{ij} ∨ ¬P_{ik}`. -/
def psi3 : CNF (Var V) :=
  (univ : Finset V).biUnion fun i =>
    ((univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 ≠ p.2).image fun p =>
      ({notHas i p.1, notHas i p.2} : Clause (Var V))

/-- The encoding: `Ψ₁ ∧ Ψ₂ ∧ Ψ₃`. -/
def psi (E : Finset (V × V)) : CNF (Var V) :=
  psi1 E ∪ psi2 ∪ psi3

/-- A colouring as an assignment: `P_{ij}` is true iff `c i = j`. -/
def encode (c : V → Fin 3) : Assign (Var V) :=
  fun p => decide (c p.1 = p.2)

/-- An assignment as a colouring: the colour `j` with `P_{ij}` true. -/
def decode (v : Assign (Var V)) : V → Fin 3 :=
  fun i => if v (i, 0) then 0 else if v (i, 1) then 1 else 2

/-- **Theorem 1.** -/
theorem equisat : Equisat (psi (V := V)) := by
  sorry

/-- **Theorem 2.** -/
theorem correspondence : Correspondence (psi (V := V)) encode decode := by
  sorry

/-! ## Counterexample

This statement is not part of the author's encoding: it is the one you may
prove.  It says the encoding is **incorrect** — for some vertex type, Theorem 1
or Theorem 2 fails.

* If you believe the encoding is **incorrect**, replace the `sorry` with a proof.
  The proof is your counterexample: pick a vertex type and a graph, and show that
  one of the two theorems breaks on it.  Every counterexample in this project
  is a small graph.
* If you believe the encoding is **correct**, leave the `sorry` in place.  You
  do not prove in Lean that an encoding is correct: why it is correct goes in
  your PDF, as a proof sketch.

Do not change the statement, or the author's encoding above.  You may add
lemmas of your own just above this statement. -/

/-- **Counterexample.** -/
theorem counterexample :
    ¬ ∀ (V : Type) [DecidableEq V] [Fintype V],
      Equisat (psi (V := V)) ∧ Correspondence (psi (V := V)) encode decode := by
  sorry

#print axioms counterexample

end PropLogic.ThreeColor.EncodingD
