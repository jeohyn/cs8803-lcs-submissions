/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.Clause
import PropLogic.SAT.ThreeColor.Problem
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Encoding 3-colorability in CNF

This file formalizes §2.6.1 ("Example: Encoding 3-Colorability in CNF") of the
notes: the encoding `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃` of 3-COLOR, its size, and **Claim 2**,
its correctness.  3-COLOR itself (**Definition 15**) is in
`SAT/ThreeColor/Problem.lean`.  Numbering refers to the course notes (`main.pdf`).

The naive `O(3^|V| · |E|)` algorithm and Karp's NP-completeness of 3-COLOR are
not formalized: the first is a running time, the second needs a machine model.

## Why the target is `CNF`, not `Fml`

The notes build a single formula `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃` and observe that it is in
CNF, "so it can be handed to a SAT solver as is"; they also count it in clauses
("each clause in `Ψ₁` is of length 2 and there are `3|E|` many clauses").  So we
build it directly as a CNF, a set of clauses.

This also sidesteps a real gap in `Fml`: the notes' alphabet
(`1_pl_syntax.tex`) has no constants `T`/`F`, so `Fml P` has no formula to serve
as the empty conjunction — and `Ψ₁` *is* the empty conjunction when the graph has
no edges.  A `CNF` is a `Finset` of clauses, for which the empty case is `∅` and
is satisfied by everything, exactly as an empty conjunction should be.  Nothing
about the reduction is lost: `CNF.Sat` is the conjunction of the clauses'
disjunctions, which is what `Ψ` means.

## Graphs

The notes' `G = (V, E)`.  We take `V` a finite vertex type and `E : Finset (V × V)`
a finite set of edges given as ordered pairs; `3-COLOR` quantifies over the pairs
in `E` exactly as `def:3-color` does.  Nothing forces `E` to be symmetric or
irreflexive, and the theorem does not need it: a self-loop `(v, v) ∈ E` makes
both sides false, which is correct.
-/

namespace PropLogic

open Finset

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-! ## The problem

3-COLOR (**Definition 15**), `ThreeColorable`, is defined in
`SAT/ThreeColor/Problem.lean`, which this file shares with the encodings of Lean
Project 4. -/

/-! ## The propositions

The notes' `P_{ij}` — "vertex `i` has color `j`" — for `i ∈ V` and `j ∈ {1,2,3}`.
There are `3|V|` of them, as the notes count. -/

/-- The proposition type of the encoding: `P_{i,j}` is `(i, j)`. -/
abbrev ColorVar (V : Type u) := V × Fin 3

/-! ## The three constraint families -/

/-- **Constraint 1 (`Ψ₁`)**: no two endpoints of an edge share a color.

For each edge `(m, n)` and colour `j`, the clause `¬P_{m,j} ∨ ¬P_{n,j}` — the
notes' `¬(P_{mj} ∧ P_{nj})` put in clausal form. -/
def psi1 (E : Finset (V × V)) : CNF (ColorVar V) :=
  E.biUnion fun e =>
    (univ : Finset (Fin 3)).image fun j =>
      ({((e.1, j), false), ((e.2, j), false)} : Clause (ColorVar V))

/-- **Constraint 2 (`Ψ₂`)**: every vertex gets at least one colour.

For each vertex `i`, the clause `P_{i,1} ∨ P_{i,2} ∨ P_{i,3}`. -/
def psi2 : CNF (ColorVar V) :=
  (univ : Finset V).image fun i =>
    (univ : Finset (Fin 3)).image fun j => ((i, j), true)

/-- The three pairs of colours `(1, 2)`, `(2, 3)`, `(3, 1)` of Constraint 3
(colours numbered from `0` in `Fin 3`). -/
def colorPairs : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}

/-- **Constraint 3 (`Ψ₃`)**: no vertex gets two colours.

For each vertex `i`, the notes' three clauses `(¬P_{i1} ∨ ¬P_{i2})`,
`(¬P_{i2} ∨ ¬P_{i3})`, `(¬P_{i3} ∨ ¬P_{i1})`. -/
def psi3 : CNF (ColorVar V) :=
  (univ : Finset V).biUnion fun i =>
    colorPairs.image fun jk => ({((i, jk.1), false), ((i, jk.2), false)} : Clause (ColorVar V))

/-- Every pair of distinct colours is one of the three pairs of Constraint 3, in
some order — so Constraint 3 rules out every pair of colours. -/
theorem exists_colorPairs {j k : Fin 3} (hjk : j ≠ k) :
    ∃ jk ∈ colorPairs, ({jk.1, jk.2} : Finset (Fin 3)) = {j, k} := by
  revert j k
  decide

theorem ne_of_mem_colorPairs {jk : Fin 3 × Fin 3} (h : jk ∈ colorPairs) : jk.1 ≠ jk.2 := by
  simp only [colorPairs, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- The encoding `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃`. -/
def psi (E : Finset (V × V)) : CNF (ColorVar V) := psi1 E ∪ psi2 ∪ psi3

/-! ## Reading the constraints back off an assignment -/

theorem sat_psi1 {E : Finset (V × V)} {v : Assign (ColorVar V)} (h : (psi E).Sat v)
    {e : V × V} (he : e ∈ E) (j : Fin 3) :
    v (e.1, j) = false ∨ v (e.2, j) = false := by
  have hmem : ({((e.1, j), false), ((e.2, j), false)} : Clause (ColorVar V)) ∈ psi E := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨l, hl, hsat⟩ := h _ hmem
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact Or.inl hsat
  · rcases Finset.mem_singleton.mp hl with rfl
    exact Or.inr hsat

theorem sat_psi2 {E : Finset (V × V)} {v : Assign (ColorVar V)} (h : (psi E).Sat v) (i : V) :
    ∃ j : Fin 3, v (i, j) = true := by
  have hmem : ((univ : Finset (Fin 3)).image fun j => ((i, j), true)) ∈ psi E := by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨l, hl, hsat⟩ := h _ hmem
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨j, hsat⟩

theorem sat_psi3 {E : Finset (V × V)} {v : Assign (ColorVar V)} (h : (psi E).Sat v)
    (i : V) {j k : Fin 3} (hjk : j ≠ k) :
    v (i, j) = false ∨ v (i, k) = false := by
  have hmem : ({((i, j), false), ((i, k), false)} : Clause (ColorVar V)) ∈ psi E := by
    refine Finset.mem_union_right _ ?_
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    obtain ⟨jk, hjk', hset⟩ := exists_colorPairs hjk
    refine Finset.mem_image.mpr ⟨jk, hjk', ?_⟩
    have h' := congrArg (Finset.image fun c => ((i, c), false)) hset
    simpa [Finset.image_insert, Finset.image_singleton] using h'
  obtain ⟨l, hl, hsat⟩ := h _ hmem
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact Or.inl hsat
  · rcases Finset.mem_singleton.mp hl with rfl
    exact Or.inr hsat

/-- Under `Ψ₂ ∧ Ψ₃` each vertex has *exactly* one colour, so the assignment really
does encode a colouring — the notes' "`c` is a well-defined function from `Ψ₂` and
`Ψ₃`". -/
theorem exists_unique_color {E : Finset (V × V)} {v : Assign (ColorVar V)}
    (h : (psi E).Sat v) (i : V) : ∃! j : Fin 3, v (i, j) = true := by
  obtain ⟨j, hj⟩ := sat_psi2 h i
  refine ⟨j, hj, fun k hk => ?_⟩
  by_contra hne
  rcases sat_psi3 h i (Ne.symm hne) with hc | hc
  · rw [hj] at hc; exact Bool.noConfusion hc
  · rw [hk] at hc; exact Bool.noConfusion hc

/-! ## Correctness of the reduction -/

/-- **Claim 2**: `G` is 3-colorable iff `Ψ` is satisfiable. -/
theorem threeColorable_iff_satisfiable (E : Finset (V × V)) :
    ThreeColorable E ↔ (psi E).Satisfiable := by
  constructor
  · -- (⇒) read the notes' assignment `P_{ij} = T ↔ c i = j` off the colouring.
    rintro ⟨c, hc⟩
    refine ⟨fun q => decide (c q.1 = q.2), ?_⟩
    intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · rcases Finset.mem_union.mp hC with hC | hC
      · -- `Ψ₁`
        obtain ⟨e, he, hC⟩ := Finset.mem_biUnion.mp hC
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hC
        by_cases h1 : c e.1 = j
        · refine ⟨((e.2, j), false), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          have : c e.2 ≠ j := fun h2 => hc e he (h1.trans h2.symm)
          simpa [Lit.Sat] using this
        · exact ⟨((e.1, j), false), Finset.mem_insert_self _ _, by simpa [Lit.Sat] using h1⟩
      · -- `Ψ₂`
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC
        exact ⟨((i, c i), true), Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, rfl⟩, by
          simp [Lit.Sat]⟩
    · -- `Ψ₃`
      obtain ⟨i, -, hC⟩ := Finset.mem_biUnion.mp hC
      obtain ⟨jk, hjk, rfl⟩ := Finset.mem_image.mp hC
      have hne : jk.1 ≠ jk.2 := ne_of_mem_colorPairs hjk
      by_cases h1 : c i = jk.1
      · refine ⟨((i, jk.2), false), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        have : c i ≠ jk.2 := fun h2 => hne (h1.symm.trans h2)
        simpa [Lit.Sat] using this
      · exact ⟨((i, jk.1), false), Finset.mem_insert_self _ _, by simpa [Lit.Sat] using h1⟩
  · -- (⇐) read the colouring off the assignment.
    rintro ⟨v, hv⟩
    choose c hc using fun i => sat_psi2 hv i
    refine ⟨c, ?_⟩
    intro e he hcol
    rcases sat_psi1 hv he (c e.1) with h1 | h2
    · rw [hc e.1] at h1; exact Bool.noConfusion h1
    · rw [hcol, hc e.2] at h2; exact Bool.noConfusion h2

/-! ## The size of the encoding

The notes' count: `3|V|` propositions; `Ψ₁` has `3|E|` clauses of length 2, `Ψ₂`
has `|V|` clauses of length 3, and `Ψ₃` has `3|V|` clauses of length 2, so `Ψ`
has total length `6|E| + 9|V|`.  A `Finset` merges coinciding clauses (for
instance those of the edges `(m, n)` and `(n, m)`), so the counts are upper
bounds. -/

/-- The *length* of a CNF: the total number of literal occurrences. -/
def CNF.length {W : Type*} (Φ : CNF W) : ℕ := ∑ C ∈ Φ, C.card

omit [DecidableEq V] in
/-- **`3|V|` propositions.** -/
theorem card_colorVar : Fintype.card (ColorVar V) = 3 * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

omit [Fintype V] in
theorem card_psi1_le (E : Finset (V × V)) : (psi1 E).card ≤ 3 * E.card := by
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum fun e _ => Finset.card_image_le) ?_
  simp [Finset.sum_const, Nat.mul_comm]

theorem card_psi2_le : (psi2 (V := V)).card ≤ Fintype.card V :=
  Finset.card_image_le.trans (by simp [Finset.card_univ])

theorem card_psi3_le : (psi3 (V := V)).card ≤ 3 * Fintype.card V := by
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le) ?_
  simp [Finset.sum_const, Finset.card_univ, colorPairs, Nat.mul_comm]

omit [Fintype V] in
theorem card_le_of_mem_psi1 {E : Finset (V × V)} {C : Clause (ColorVar V)} (h : C ∈ psi1 E) :
    C.card ≤ 2 := by
  obtain ⟨e, -, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
  exact Finset.card_le_two

theorem card_le_of_mem_psi2 {C : Clause (ColorVar V)} (h : C ∈ psi2) : C.card ≤ 3 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  exact Finset.card_image_le.trans (by simp)

theorem card_le_of_mem_psi3 {C : Clause (ColorVar V)} (h : C ∈ psi3) : C.card ≤ 2 := by
  obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨jk, -, rfl⟩ := Finset.mem_image.1 h
  exact Finset.card_le_two

theorem CNF.length_union_le {W : Type*} [DecidableEq W] (Φ Ψ : CNF W) :
    (Φ ∪ Ψ).length ≤ Φ.length + Ψ.length := by
  unfold CNF.length
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

theorem CNF.length_le {W : Type*} {Φ : CNF W} {k : ℕ} (h : ∀ C ∈ Φ, C.card ≤ k) :
    Φ.length ≤ Φ.card * k := by
  have := Finset.sum_le_card_nsmul Φ Finset.card k h
  simpa [CNF.length] using this

/-- **`Ψ` has at most `3|E| + |V| + 3|V|` clauses.** -/
theorem card_psi_le (E : Finset (V × V)) :
    (psi E).card ≤ 3 * E.card + Fintype.card V + 3 * Fintype.card V := by
  calc (psi E).card
      ≤ (psi1 E ∪ psi2).card + (psi3 (V := V)).card := Finset.card_union_le _ _
    _ ≤ ((psi1 E).card + (psi2 (V := V)).card) + (psi3 (V := V)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (card_psi1_le E) card_psi2_le) card_psi3_le

/-- **The length of `Ψ` is at most `6|E| + 9|V|`** — polynomial in the size of
the graph. -/
theorem length_psi_le (E : Finset (V × V)) :
    (psi E).length ≤ 6 * E.card + 9 * Fintype.card V := by
  have h1 : (psi1 E).length ≤ 6 * E.card :=
    (CNF.length_le fun _ h => card_le_of_mem_psi1 h).trans
      (by have := card_psi1_le E; omega)
  have h2 : (psi2 (V := V)).length ≤ 3 * Fintype.card V :=
    (CNF.length_le fun _ h => card_le_of_mem_psi2 h).trans
      (by have := card_psi2_le (V := V); omega)
  have h3 : (psi3 (V := V)).length ≤ 6 * Fintype.card V :=
    (CNF.length_le fun _ h => card_le_of_mem_psi3 h).trans
      (by have := card_psi3_le (V := V); omega)
  calc (psi E).length
      ≤ (psi1 E ∪ psi2).length + (psi3 (V := V)).length := CNF.length_union_le _ _
    _ ≤ ((psi1 E).length + (psi2 (V := V)).length) + (psi3 (V := V)).length :=
        Nat.add_le_add_right (CNF.length_union_le _ _) _
    _ ≤ 6 * E.card + 9 * Fintype.card V := by omega

end PropLogic
