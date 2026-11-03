/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.ThreeColor.Problem

/-!
# Encoding B — colours in binary

The author's description, as submitted:

> The notes spend three propositions per vertex, one per colour.  Two bits are
> enough to write a number below 3, so I spend two: `(i, 0)` is the low bit of
> vertex `i`'s colour and `(i, 1)` the high bit, giving
>
> | colour | high bit `(i, 1)` | low bit `(i, 0)` |
> |--------|-------------------|------------------|
> | `0`    | false             | false            |
> | `1`    | false             | true             |
> | `2`    | true              | false            |
>
> That is `2|V|` propositions instead of `3|V|`.
>
> Every pair of bits names a colour except `11` (which would be colour 3), so I
> need no "at least one colour" constraint and no "at most one colour"
> constraint, only one clause per vertex forbidding `11`.  For the edges, I
> forbid each colour at both endpoints: for each edge `(m, n)` and each colour
> `k`, one clause saying "`m`'s bits are not `k`'s bits, or `n`'s bits are not
> `k`'s bits".  A bit differs from `k`'s bit exactly when it takes the
> *opposite* value, hence the `!` in `notColor`.
-/

namespace PropLogic.ThreeColor.EncodingB

open Finset

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The propositions: `(i, b)` is bit `b` of vertex `i`'s colour, `b = 0` the
low bit and `b = 1` the high bit. -/
abbrev Var (V : Type u) := V × Fin 2

/-- Bit `b` of colour `k`, in binary: the table in the module docstring. -/
def bit (k : Fin 3) (b : Fin 2) : Bool :=
  k.val.testBit b.val

/-- The literals saying "vertex `i` does not have colour `k`": one per bit, each
requiring the bit to differ from the corresponding bit of `k`.  Their
disjunction is false exactly when every bit of `i` agrees with `k`. -/
def notColor (i : V) (k : Fin 3) : Clause (Var V) :=
  (univ : Finset (Fin 2)).image fun b => ((i, b), !bit k b)

/-- For each edge `(m, n)` and colour `k`, the clause "`m` is not `k`, or `n` is
not `k`" — four literals. -/
def edgeClauses (E : Finset (V × V)) : CNF (Var V) :=
  E.biUnion fun e =>
    (univ : Finset (Fin 3)).image fun k => notColor e.1 k ∪ notColor e.2 k

/-- For each vertex `i`, the clause `¬(i, 0) ∨ ¬(i, 1)`: the bit pattern `11`
is not a colour. -/
def noFourthColor : CNF (Var V) :=
  (univ : Finset V).image fun i =>
    ({((i, 0), false), ((i, 1), false)} : Clause (Var V))

/-- The encoding. -/
def psi (E : Finset (V × V)) : CNF (Var V) :=
  edgeClauses E ∪ noFourthColor

/-- A colouring as an assignment: write each vertex's colour in binary. -/
def encode (c : V → Fin 3) : Assign (Var V) :=
  fun p => bit (c p.1) p.2

/-- An assignment as a colouring: read each vertex's two bits as a number
(reading `11` as `2`). -/
def decode (v : Assign (Var V)) : V → Fin 3 :=
  fun i => if v (i, 1) then 2 else if v (i, 0) then 1 else 0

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

end PropLogic.ThreeColor.EncodingB
