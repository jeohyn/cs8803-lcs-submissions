/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.ThreeColor.Problem

/-!
# Encoding A — the notes' encoding, without the redundant constraint

The author's description, as submitted:

> I use the notes' propositions `P_{ij}`, "vertex `i` has colour `j`", and two of
> the notes' three constraint families: `Ψ₁` (the endpoints of an edge do not
> share a colour) and `Ψ₂` (every vertex has at least one colour).
>
> I leave out `Ψ₃` ("no vertex has two colours") on purpose.  It is redundant:
> if an assignment gives a vertex several colours, just pick one of them — `Ψ₁`
> forbids *every* colour on an edge from appearing at both endpoints, so whichever
> one you pick, the endpoints still differ.  Dropping `Ψ₃` saves `3|V|` clauses
> and gives the solver more freedom.  `decode` does the picking: it takes the
> first colour the assignment sets to true.
-/

namespace PropLogic.ThreeColor.EncodingA

open Finset

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The propositions: `(i, j)` is `P_{ij}`, "vertex `i` has colour `j`". -/
abbrev Var (V : Type u) := V × Fin 3

/-- `Ψ₁`: for each edge `(m, n)` and colour `j`, the clause `¬P_{mj} ∨ ¬P_{nj}`. -/
def edgeClauses (E : Finset (V × V)) : CNF (Var V) :=
  E.biUnion fun e =>
    (univ : Finset (Fin 3)).image fun j =>
      ({((e.1, j), false), ((e.2, j), false)} : Clause (Var V))

/-- `Ψ₂`: for each vertex `i`, the clause `P_{i0} ∨ P_{i1} ∨ P_{i2}`. -/
def atLeastOne : CNF (Var V) :=
  (univ : Finset V).image fun i =>
    (univ : Finset (Fin 3)).image fun j => ((i, j), true)

/-- The encoding: `Ψ₁ ∧ Ψ₂`. -/
def psi (E : Finset (V × V)) : CNF (Var V) :=
  edgeClauses E ∪ atLeastOne

/-- A colouring as an assignment: `P_{ij}` is true iff `c i = j`. -/
def encode (c : V → Fin 3) : Assign (Var V) :=
  fun p => decide (c p.1 = p.2)

/-- An assignment as a colouring: the first colour `j` with `P_{ij}` true
(and colour `2` if there is none). -/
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
  -- graph w/ one vertex, no edge
  let v : Assign (Fin 1 × Fin 3) :=
     fun p => p.2 = 0 ∨ p.2 = 1 --two color - no Ψ₃
  --satisifies the encoding
  have hv:
    (psi (V := Fin 1) ( ∅ : Finset (Fin 1 × Fin 1))).Sat v := by
    simp [ psi, edgeClauses, atLeastOne, CNF.Sat, Clause.Sat, Lit.Sat, v]
  --correspondence property
  have hcorr := ((h (Fin 1)).2) (∅ : Finset (Fin 1 × Fin 1))
  --satisfying assignment must be recovered by encode
  have hroundtrip := (hcorr.2 v hv).2
  --encode( decode v ) != v
  have hneq :
    encode ( V:= Fin 1 ) (decode (V := Fin 1) v ) ≠ v := by
    intro heq
    have hval :=
       congrArg (fun f : Assign (Var (Fin 1)) => f ((0 : Fin 1), (1 : Fin 3))) heq
    simp [encode, decode, v] at hval
  exact hneq hroundtrip

#print axioms counterexample

end PropLogic.ThreeColor.EncodingA
