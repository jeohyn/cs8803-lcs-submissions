/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.Clause
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
-- `Repr (Finset _)`, so that `#eval` prints an encoding's clauses (Lean Project 4 §4).
import Mathlib.Data.Finset.Sort

/-!
# 3-COLOR, and what it means to encode it in CNF

This file fixes the *problem* side of §2.6.1 ("Example: Encoding 3-Colorability
in CNF") of the notes: 3-COLOR (**Definition 15**), proper colourings, and two
properties that a CNF encoding of 3-COLOR may or may not have.  It contains no
encoding.  Numbering refers to the course notes (`main.pdf`).

## Graphs

The notes' `G = (V, E)`.  We take `V` a finite vertex type and
`E : Finset (V × V)` a finite set of edges given as ordered pairs.  Nothing
forces `E` to be symmetric or irreflexive: a graph in this file may contain both
`(m, n)` and `(n, m)`, only one of them, or a self-loop `(v, v)`.  Every
definition below quantifies over the pairs in `E` exactly as **Definition 15**
does, so each of these cases has a definite meaning.

## The two properties

An *encoding* is a function `Ψ` from graphs on `V` to CNF formulas over some
type `W` of propositions.  We ask two things of it.

* `ThreeColor.Equisat Ψ` — the shape of **Claim 2**: for every graph `E`, `E` is
  3-colourable iff `Ψ E` is satisfiable.  This is what makes `Ψ` a *reduction*:
  a SAT solver run on `Ψ E` answers the question "is `E` 3-colourable?".
* `ThreeColor.Correspondence Ψ encode decode` — the colourings of `E` and the
  models of `Ψ E` are in one-to-one correspondence, via the two given
  translations `encode` (colouring ↦ assignment) and `decode` (assignment ↦
  colouring), which are mutually inverse.  This is what lets a solver's *model*
  be read back as a colouring, and what makes `#models(Ψ E)` equal to the
  number of proper 3-colourings of `E`.

`CNF`, `CNF.Sat` and `CNF.Satisfiable` are those of `SAT/Clause.lean`
(**Definition 12**): a CNF is a `Finset` of clauses, a clause a `Finset` of
literals, and a literal `(p, b)` is satisfied by `v` when `v p = b`.
-/

namespace PropLogic

universe u w

variable {V : Type u} [DecidableEq V] [Fintype V]

/-! ## The problem -/

/-- **Definition 15** (3-COLOR): `G = (V, E)` is 3-colorable when some `c : V → {1,2,3}`
gives the endpoints of every edge different colors.  The colours `1, 2, 3` of the
notes are `0, 1, 2 : Fin 3` here. -/
def ThreeColorable (E : Finset (V × V)) : Prop :=
  ∃ c : V → Fin 3, ∀ e ∈ E, c e.1 ≠ c e.2

/-- `c` is a *proper* 3-colouring of `E`: the endpoints of every edge get
different colours. -/
def ProperColoring (E : Finset (V × V)) (c : V → Fin 3) : Prop :=
  ∀ e ∈ E, c e.1 ≠ c e.2

omit [DecidableEq V] [Fintype V] in
/-- A graph is 3-colourable exactly when it has a proper 3-colouring. -/
theorem threeColorable_iff_exists_properColoring (E : Finset (V × V)) :
    ThreeColorable E ↔ ∃ c, ProperColoring E c :=
  Iff.rfl

namespace ThreeColor

/-! ## What an encoding may promise -/

/-- **Theorem 1 of every encoding file** — the shape of **Claim 2**.

`Ψ` is *equisatisfiable* with 3-COLOR: for every graph `E` on `V`, `E` is
3-colourable iff the CNF `Ψ E` is satisfiable. -/
def Equisat {W : Type w} (Ψ : Finset (V × V) → CNF W) : Prop :=
  ∀ E : Finset (V × V), ThreeColorable E ↔ (Ψ E).Satisfiable

/-- **Theorem 2 of every encoding file** — every colouring has a corresponding
model, and vice versa.

For every graph `E` on `V`:
* every proper colouring `c` is sent by `encode` to a model of `Ψ E`, from which
  `decode` recovers `c`; and
* every model `v` of `Ψ E` is sent by `decode` to a proper colouring, from which
  `encode` recovers `v`.

So `encode` and `decode` are mutually inverse bijections between the proper
3-colourings of `E` and the models of `Ψ E`. -/
def Correspondence {W : Type w} (Ψ : Finset (V × V) → CNF W)
    (encode : (V → Fin 3) → Assign W) (decode : Assign W → V → Fin 3) : Prop :=
  ∀ E : Finset (V × V),
    (∀ c : V → Fin 3, ProperColoring E c → (Ψ E).Sat (encode c) ∧ decode (encode c) = c) ∧
    (∀ v : Assign W, (Ψ E).Sat v → ProperColoring E (decode v) ∧ encode (decode v) = v)

end ThreeColor

end PropLogic
