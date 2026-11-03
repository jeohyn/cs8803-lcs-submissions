/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.ThreeColor.Problem

/-!
# Encoding E — the notes' encoding, without degenerate clauses

The author's description, as submitted:

> This is the notes' `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃`, with the three colour pairs of `Ψ₃`
> exactly as the notes list them.
>
> One clean-up: a self-loop `(i, i)` would make `Ψ₁` emit the clauses
> `¬P_{ij} ∨ ¬P_{ij}`, which as sets of literals collapse to the one-literal
> clauses `¬P_{ij}`.  Those are degenerate, so `Ψ₁` only ranges over the edges
> between two different vertices.
-/

namespace PropLogic.ThreeColor.EncodingE

open Finset

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The propositions: `(i, j)` is `P_{ij}`, "vertex `i` has colour `j`". -/
abbrev Var (V : Type u) := V × Fin 3

/-- The edges between two different vertices. -/
def properEdges (E : Finset (V × V)) : Finset (V × V) :=
  E.filter fun e => e.1 ≠ e.2

/-- `Ψ₁`: for each edge `(m, n)` with `m ≠ n` and each colour `j`, the clause
`¬P_{mj} ∨ ¬P_{nj}`. -/
def psi1 (E : Finset (V × V)) : CNF (Var V) :=
  (properEdges E).biUnion fun e =>
    (univ : Finset (Fin 3)).image fun j =>
      ({((e.1, j), false), ((e.2, j), false)} : Clause (Var V))

/-- `Ψ₂`: for each vertex `i`, the clause `P_{i0} ∨ P_{i1} ∨ P_{i2}`. -/
def psi2 : CNF (Var V) :=
  (univ : Finset V).image fun i =>
    (univ : Finset (Fin 3)).image fun j => ((i, j), true)

/-- The notes' three pairs of colours, `(1, 2)`, `(2, 3)`, `(3, 1)`, numbered from
`0`. -/
def colorPairs : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}

/-- `Ψ₃`: for each vertex `i` and each pair `(j, k)` in `colorPairs`, the clause
`¬P_{ij} ∨ ¬P_{ik}`. -/
def psi3 : CNF (Var V) :=
  (univ : Finset V).biUnion fun i =>
    colorPairs.image fun p => ({((i, p.1), false), ((i, p.2), false)} : Clause (Var V))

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
  intro h
  classical

  --one vertex, self-loop
  let E : Finset (Fin 1 × Fin 1) := {((0 : Fin 1), 0)}

  --one vertex, self-loop : not 3-colorable b/c c(0) != c(0) in the edge(self-loop)
  have hnotcolor : ¬ ThreeColorable E := by
    rw[threeColorable_iff_exists_properColoring]
    rintro ⟨c, hc⟩
    have hloop := hc (( 0 : Fin 1 ), 0) (by simp [E])
    exact hloop rfl

    --but cnf is SAT
    --assign the color 0 to vertex 0
  have hsat : (psi (V := Fin 1) E).Satisfiable := by
    refine ⟨encode (fun _ => (0 : Fin 3)), ?_⟩
    simp [CNF.Sat, psi, psi1, properEdges, psi2, psi3,
      colorPairs, encode, Lit.Sat, Clause.Sat, E] <;> aesop

   --b/c cnf is SAT, should be 3-colorable
  have heq := (h (Fin 1)).1 E

  exact hnotcolor (heq.mpr hsat)

#print axioms counterexample

end PropLogic.ThreeColor.EncodingE
