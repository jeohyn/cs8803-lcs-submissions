/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.ThreeColor.Problem
import PropLogic.SAT.Tseitin

/-!
# Encoding F — the notes' constraints as formulas, clausified by Tseitin

The author's description, as submitted:

> The notes first state the three constraints as *formulas* — `¬(P_{mj} ∧ P_{nj})`
> for an edge, `(P_{i0} ∨ P_{i1} ∨ P_{i2})` for a vertex, `¬(P_{ij} ∧ P_{ik})` for
> two colours of a vertex — and only then rewrite them as clauses by hand.  I
> skip the hand-rewriting: I write each constraint as a formula `Fml`, exactly as
> the notes state it, and hand it to the Tseitin encoding `tseitin` of
> `SAT/Tseitin.lean` (**Definition 14**).  **Theorem 4** says Tseitin preserves
> satisfiability, so this cannot go wrong.
>
> I Tseitin-encode each constraint separately and take the union of the
> results.  Each constraint gets its own fresh propositions, tagged with the
> constraint, so two constraints never share one.  Within a constraint, the
> two non-atomic subformulas have different depths (`2` for the whole
> constraint, `1` for the part under its top connective), so naming a
> subformula by `(constraint, depth)` is injective — which is what
> `FreshNaming` asks.
>
> `encode` sets every fresh proposition to the truth value of the subformula it
> names, exactly as the notes' extended assignment `v'` does in the proof of
> **Theorem 4**.  `decode` reads the colouring off the original propositions and
> ignores the fresh ones.
-/

namespace PropLogic.ThreeColor.EncodingF

open Finset

universe u

/-- The constraints of the encoding, one constructor per family of the notes. -/
inductive Constraint (V : Type u)
  /-- Edge `(m, n)` and colour `j`: not both endpoints have colour `j`. -/
  | edge (m n : V) (j : Fin 3)
  /-- Vertex `i` has at least one colour. -/
  | atLeastOne (i : V)
  /-- Vertex `i` does not have both colour `j` and colour `k`. -/
  | atMostOne (i : V) (j k : Fin 3)
  deriving DecidableEq, Repr

/-- The propositions: `.inl (i, j)` is the notes' `P_{ij}`, and `.inr (χ, d)` is
the fresh Tseitin proposition naming the subformula of depth `d` of the
constraint `χ`. -/
abbrev Var (V : Type u) := (V × Fin 3) ⊕ (Constraint V × ℕ)

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The atom `P_{ij}`. -/
def P (i : V) (j : Fin 3) : Fml (Var V) := .atom (.inl (i, j))

/-- The part of a constraint under its top connective. -/
def Constraint.inner : Constraint V → Fml (Var V)
  | .edge m n j => .bin .and (P m j) (P n j)
  | .atLeastOne i => .bin .or (P i 1) (P i 2)
  | .atMostOne i j k => .bin .and (P i j) (P i k)

/-- Each constraint as the notes state it:
`¬(P_{mj} ∧ P_{nj})`, `(P_{i0} ∨ (P_{i1} ∨ P_{i2}))` and `¬(P_{ij} ∧ P_{ik})`. -/
def Constraint.fml : Constraint V → Fml (Var V)
  | χ@(.edge _ _ _) => .neg χ.inner
  | χ@(.atLeastOne i) => .bin .or (P i 0) χ.inner
  | χ@(.atMostOne _ _ _) => .neg χ.inner

/-- The fresh proposition naming a subformula `ψ` of the constraint `χ`:
`(χ, depth of ψ)`. -/
def Constraint.name (χ : Constraint V) (ψ : Fml (Var V)) : Var V :=
  .inr (χ, ψ.depth)

/-- The constraints for the graph `E`: one per edge and colour, one per vertex,
and one per vertex and pair of colours `j < k`. -/
def constraints (E : Finset (V × V)) : Finset (Constraint V) :=
  (E ×ˢ (univ : Finset (Fin 3))).image (fun x => .edge x.1.1 x.1.2 x.2) ∪
  (univ : Finset V).image .atLeastOne ∪
  ((univ : Finset V) ×ˢ (univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2)).image
    (fun x => .atMostOne x.1 x.2.1 x.2.2)

/-- The encoding: the union of the Tseitin encodings of the constraints. -/
def psi (E : Finset (V × V)) : CNF (Var V) :=
  (constraints E).biUnion fun χ => tseitin χ.name χ.fml

/-- A colouring as an assignment to the original propositions only. -/
def colorAssign (c : V → Fin 3) : Assign (Var V)
  | .inl p => decide (c p.1 = p.2)
  | .inr _ => false

/-- A colouring as an assignment: `P_{ij}` is true iff `c i = j`, and each fresh
proposition takes the value of the subformula it names. -/
def encode (c : V → Fin 3) : Assign (Var V)
  | .inl p => decide (c p.1 = p.2)
  | .inr (χ, 2) => value (colorAssign c) χ.fml
  | .inr (χ, 1) => value (colorAssign c) χ.inner
  | .inr _ => false

/-- An assignment as a colouring: the colour `j` with `P_{ij}` true. -/
def decode (v : Assign (Var V)) : V → Fin 3 :=
  fun i => if v (.inl (i, 0)) then 0 else if v (.inl (i, 1)) then 1 else 2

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

  -- One vertex, no edges
  let c : Fin 1 → Fin 3 := fun _ => 0
  let x : Var (Fin 1) :=
    .inr (.edge (0 : Fin 1) 0 0, 0)

  let E : Finset (Fin 1 × Fin 1) := ∅

  let v : Assign (Var (Fin 1)) :=
    fun y => if y = x then true else encode c y

  -- Proper coloring of the empty graph
  have hproper : ProperColoring E c := by
    intro e he
    simp [E] at he

  -- Extract Correspondence
  have hCorr : Correspondence (psi (V := Fin 1)) encode decode :=
    (h (Fin 1)).2

  have hCorrEmpty := hCorr E

  -- encode c satisfies psi E
  have hencSat : (psi E).Sat (encode c) :=
    (hCorrEmpty.1 c hproper).1

  -- The auxiliary variable x does not occur in psi E.
  -- (depth of x = 0, and no edge constraint)
  have hnotx :
      ∀ C ∈ psi E, ∀ l ∈ C, l.1 ≠ x := by
    decide

  -- Transfer satisfiability from encode c to v
  -- b/c x not appear in E, even we change x value, no change in CNF satisfiability
  have hv : (psi E).Sat v := by
    intro C hC
    obtain ⟨l, hl, hlsat⟩ := hencSat C hC

    have hne : l.1 ≠ x := hnotx C hC l hl

    refine ⟨l, hl, ?_⟩
    change v l.1 = l.2

    have heq : v l.1 = encode c l.1 := by
      simp [v, hne]

    change encode c l.1 = l.2 at hlsat
    exact heq.trans hlsat

  -- Correspondence : encode (decode v) = v
  have hround : encode (decode v) = v :=
    (hCorrEmpty.2 v hv).2

  -- But the two assignments differ at x.
  have hx : v x = true := by
    simp [v]

  have hencode : encode (decode v) x = false := by
    simp [encode, x]

  have hbad : (false : Bool) = true := by
    calc
      false = encode (decode v) x := hencode.symm
      _ = v x := congrFun hround x
      _ = true := hx

  cases hbad

#print axioms counterexample

end PropLogic.ThreeColor.EncodingF
