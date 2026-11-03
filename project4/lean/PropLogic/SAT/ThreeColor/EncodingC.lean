/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.ThreeColor.Problem

/-!
# Encoding C — the notes' encoding, with the colour pairs computed

The author's description, as submitted:

> This is the notes' `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃` over the propositions `P_{ij}`.  The
> notes write out the three pairs of colours in `Ψ₃` by hand; I would rather
> not, because a hand-written list is easy to get wrong and does not scale if
> anyone ever wants 4-COLOR.  So `colorPairs` *computes* the pairs, by filtering
> all of `Fin 3 × Fin 3` down to one representative of each unordered pair.
>
> I also build `Ψ₁` from the product `E × {0, 1, 2}` directly, which reads more
> like the notes' "for every edge and every colour".
-/

namespace PropLogic.ThreeColor.EncodingC

open Finset

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The propositions: `(i, j)` is `P_{ij}`, "vertex `i` has colour `j`". -/
abbrev Var (V : Type u) := V × Fin 3

/-- `Ψ₁`: for each pair `((m, n), j)` of an edge and a colour, the clause
`¬P_{mj} ∨ ¬P_{nj}`. -/
def edgeClauses (E : Finset (V × V)) : CNF (Var V) :=
  (E ×ˢ (univ : Finset (Fin 3))).image fun x =>
    ({((x.1.1, x.2), false), ((x.1.2, x.2), false)} : Clause (Var V))

/-- `Ψ₂`: for each vertex `i`, the clause `P_{i0} ∨ P_{i1} ∨ P_{i2}`. -/
def atLeastOne : CNF (Var V) :=
  (univ : Finset V).image fun i =>
    (univ : Finset (Fin 3)).image fun j => ((i, j), true)

/-- The pairs of distinct colours a vertex may not have together, each unordered
pair `{j, k}` listed once, as `(j, k)` with `j ≤ k`. -/
def colorPairs : Finset (Fin 3 × Fin 3) :=
  (univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 ≤ p.2

/-- `Ψ₃`: for each vertex `i` and each pair `(j, k)` in `colorPairs`, the clause
`¬P_{ij} ∨ ¬P_{ik}`. -/
def atMostOne : CNF (Var V) :=
  (univ : Finset V).biUnion fun i =>
    colorPairs.image fun p => ({((i, p.1), false), ((i, p.2), false)} : Clause (Var V))

/-- The encoding: `Ψ₁ ∧ Ψ₂ ∧ Ψ₃`. -/
def psi (E : Finset (V × V)) : CNF (Var V) :=
  edgeClauses E ∪ atLeastOne ∪ atMostOne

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
  -- Assume that Encoding C is correct for every finite vertex type.
  intro h
  classical

  -- Define a graph - one vertex, no edge
  let E : Finset (Fin 1 × Fin 1) := ∅

  -- 3-colorable b/c it has no edges.
  -- assign color 0 to vertex.
  have hcolor : ThreeColorable E := by
    rw [threeColorable_iff_exists_properColoring]
    refine ⟨fun _ => 0, ?_⟩
    simp [ProperColoring, E]


  -- For color 0, colorPairs contains (0,0).
  -- atMostOne generates the unit clause: ¬P(0,0).
  have h0mem :
      ({(((0 : Fin 1), (0 : Fin 3)), false)} :
        Clause (Var (Fin 1))) ∈ psi (V := Fin 1) E := by
    decide

  -- For color 1, colorPairs contains (1,1).
  -- atMostOne generates the unit clause: ¬P(1,1).
  have h1mem :
      ({(((0 : Fin 1), (1 : Fin 3)), false)} :
        Clause (Var (Fin 1))) ∈ psi (V := Fin 1) E := by
    decide

  -- For color 2, colorPairs contains (2,2).
  -- atMostOne generates the unit clause: ¬P(2,2).
  have h2mem :
      ({(((0 : Fin 1), (2 : Fin 3)), false)} :
        Clause (Var (Fin 1))) ∈ psi (V := Fin 1) E := by
    decide

  -- If an assignment v satisfies psi -> P(0,0) must be false.

  have hfalse0 (v : Assign (Var (Fin 1)))
      (hv : (psi (V := Fin 1) E).Sat v) :
      v ((0 : Fin 1), (0 : Fin 3)) = false := by
    -- Since hv satisfies every clause in psi,
    -- it must satisfy the clause ¬P(0,0).
    have hs := hv _ h0mem

    -- Extract the literal that satisfies this clause.
    rcases hs with ⟨l, hl, hlsat⟩

    -- The clause contains only one literal -> l must be ((0,0), false).
    simp only [Finset.mem_singleton] at hl
    subst l

    -- literal is SAT when v(0,0) = false.
    simpa [Lit.Sat] using hlsat

  -- The same reasoning - P(0,1) must be false.
  have hfalse1 (v : Assign (Var (Fin 1)))
      (hv : (psi (V := Fin 1) E).Sat v) :
      v ((0 : Fin 1), (1 : Fin 3)) = false := by
    have hs := hv _ h1mem
    rcases hs with ⟨l, hl, hlsat⟩
    simp only [Finset.mem_singleton] at hl
    subst l
    simpa [Lit.Sat] using hlsat

  --  P(0,2) must be false.
  have hfalse2 (v : Assign (Var (Fin 1)))
      (hv : (psi (V := Fin 1) E).Sat v) :
      v ((0 : Fin 1), (2 : Fin 3)) = false := by
    have hs := hv _ h2mem
    rcases hs with ⟨l, hl, hlsat⟩
    simp only [Finset.mem_singleton] at hl
    subst l
    simpa [Lit.Sat] using hlsat

  -- NtLeastOne clause.
  -- For vertex 0, it requires at least one of the following:
  -- P(0,0) OR P(0,1) OR P(0,2).
  --
  -- positive clause ∈  psi.
  have hone_mem :
      ({(((0 : Fin 1), (0 : Fin 3)), true),
        (((0 : Fin 1), (1 : Fin 3)), true),
        (((0 : Fin 1), (2 : Fin 3)), true)} :
        Clause (Var (Fin 1))) ∈ psi (V := Fin 1) E := by
    decide

  -- Assume there exists an assignment v satisfying psi.
  have hunsat :
      ¬ (psi (V := Fin 1) E).Satisfiable := by
    rintro ⟨v, hv⟩

    -- b/c v SAT psi, it must also satisfy the atLeastOne clause.
    have hone := hv _ hone_mem

    --  Extract SAT literal.
    rcases hone with ⟨l, hl, hlsat⟩

    -- The SAT literal must be one of the three
    -- positive color variables.
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with h0 | h1 | h2

    -- Case 1: P(0,0) is true.
    · subst l
      -- Convert to Boolean equality.
      have ht :
          v ((0 : Fin 1), (0 : Fin 3)) = true := by
        simpa [Lit.Sat] using hlsat

      -- hfalse0 : P(0,0) must be false.
      have hf := hfalse0 v hv

      -- impossible.
      rw [hf] at ht
      contradiction

    -- Case 2: P(0,1) is true.
    · subst l
      have ht :
          v ((0 : Fin 1), (1 : Fin 3)) = true := by
        simpa [Lit.Sat] using hlsat

      have hf := hfalse1 v hv
      rw [hf] at ht
      contradiction

    -- Case 3: P(0,2) is true.
    · subst l
      have ht :
          v ((0 : Fin 1), (2 : Fin 3)) = true := by
        simpa [Lit.Sat] using hlsat

      have hf := hfalse2 v hv
      rw [hf] at ht
      contradiction

  -- if E is 3-colorable, then psi(E) is satisfiable.
  have heq := (h (Fin 1)).1 E

  -- hcolor : E is 3-colorable,
  -- Equisat gives us a satisfying assignment.
  have hs : (psi (V := Fin 1) E).Satisfiable :=
    heq.mp hcolor

  -- hunsat : no such assignment exists.
  -- contradiction.
  exact hunsat hs

#print axioms counterexample

end PropLogic.ThreeColor.EncodingC
