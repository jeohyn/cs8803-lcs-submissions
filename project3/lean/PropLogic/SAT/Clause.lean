/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Semantics.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Literals, clauses and CNF

This file sets up the vocabulary of the paragraph *Conjunctive Normal Form
(CNF)* of §2.5 ("SAT Solving") of the notes: literals, clauses and CNF
formulas (all three in **Definition 12**), and what it means for an assignment
to satisfy them.  What the notes go on to say about them — a literal as a
formula, the direct conversion to an equivalent CNF (§2.6, Step 2), and the
Tseitin encoding (§2.6, Step 3) — is in `SAT/CNF.lean`, `SAT/NormalForm.lean`
and `SAT/Tseitin.lean`.  Numbering
refers to the course notes (`main.pdf`).

## The encoding, and why it matches `arlib`

A literal is a proposition paired with the value it is required to take, so
`(p, true)` is `p` and `(p, false)` is `(¬p)`.  This is exactly the convention
of `Arlib.KnowledgeCompilation.Lit` (`Arlib/KnowledgeCompilation/Circuits/DNF.lean`),
and a clause is a `Finset` of such literals, exactly as
`Arlib.KnowledgeCompilation.Tseitin.Clause`
(`Arlib/KnowledgeCompilation/Tseitin/Regular.lean`) has it.  We redeclare rather
than import: those files sit under a knowledge-compilation development whose
other dependencies have nothing to do with this chapter, and the definitions
are one line each.  Matching the convention means material migrates in either
direction with no porting.

The notes identify a clause with the *set* of its literals, and a CNF formula
with the set of its clauses, so `Finset` is the faithful reading on both levels:
a clause is read disjunctively, a CNF conjunctively.  Nothing forces a clause to
be consistent — `{(p,true), (p,false)}` is a legitimate clause, which happens to
be valid — and nothing forces a CNF to be nonempty.  Both degenerate cases of
the remark after **Definition 12** are here: the empty clause is unsatisfiable
(`Clause.not_sat_empty`), and the empty CNF is satisfiable
(`CNF.satisfiable_empty`).

## Relation to `PropLogic.Fml`

`Fml P` (`PropLogic/Syntax/Trees.lean`) is the syntax of arbitrary formulas.
Clauses are *not* defined as a subset of it: keeping them as sets of literals
makes every proof about them a proof about `Finset` operations rather than
about a normal-form predicate on trees.  The bridge back to `Fml` is
`Lit.toFml`, in `SAT/CNF.lean`.
-/

namespace PropLogic

universe u

variable {V : Type u}

/-! ## Literals, clauses, CNF -/

/-- A literal: a variable together with the value it is required to take.
`(p, true)` is the literal `p`, and `(p, false)` is `¬p`.

Matches `Arlib.KnowledgeCompilation.Lit`. -/
abbrev Lit (V : Type u) := V × Bool

/-- A clause: a finite set of literals, read as their **disjunction**.

Matches `Arlib.KnowledgeCompilation.Tseitin.Clause`. -/
abbrev Clause (V : Type u) := Finset (Lit V)

/-- A CNF formula: a finite set of clauses, read as their **conjunction**. -/
abbrev CNF (V : Type u) := Finset (Clause V)

/-! ## Satisfaction -/

/-- `v` satisfies the literal `l` when it gives `l`'s variable the value `l`
demands: `v ⊨ (p, true)` iff `v p = true`, and `v ⊨ (p, false)` iff `v p = false`. -/
def Lit.Sat (v : Assign V) (l : Lit V) : Prop := v l.1 = l.2

instance (v : Assign V) (l : Lit V) : Decidable (Lit.Sat v l) :=
  inferInstanceAs (Decidable (v l.1 = l.2))

/-- `v` satisfies the clause `C` when it satisfies **some** literal of `C` — a
clause is a disjunction. -/
def Clause.Sat (C : Clause V) (v : Assign V) : Prop := ∃ l ∈ C, Lit.Sat v l

/-- `v` satisfies the CNF `Φ` when it satisfies **every** clause of `Φ` — a CNF
is a conjunction. -/
def CNF.Sat (Φ : CNF V) (v : Assign V) : Prop := ∀ C ∈ Φ, C.Sat v

/-- `Φ` is satisfiable when some assignment satisfies it. -/
def CNF.Satisfiable (Φ : CNF V) : Prop := ∃ v, Φ.Sat v

/-- `Φ` is unsatisfiable when no assignment satisfies it. -/
def CNF.Unsatisfiable (Φ : CNF V) : Prop := ∀ v, ¬ Φ.Sat v

theorem CNF.not_satisfiable_iff_unsatisfiable (Φ : CNF V) :
    ¬ Φ.Satisfiable ↔ Φ.Unsatisfiable := by
  simp only [CNF.Satisfiable, CNF.Unsatisfiable, not_exists]

/-! ## Variables -/

/-- The variables occurring in a clause, irrespective of polarity. -/
def Clause.vars [DecidableEq V] (C : Clause V) : Finset V := C.image Prod.fst

/-- The variables occurring in a CNF, irrespective of polarity. -/
def CNF.vars [DecidableEq V] (Φ : CNF V) : Finset V := Φ.biUnion Clause.vars

@[simp] theorem Clause.mem_vars [DecidableEq V] {C : Clause V} {p : V} :
    p ∈ C.vars ↔ ∃ b : Bool, (p, b) ∈ C := by
  constructor
  · intro h
    obtain ⟨⟨q, b⟩, hl, hl'⟩ := Finset.mem_image.1 h
    cases hl'
    exact ⟨b, hl⟩
  · rintro ⟨b, hb⟩
    exact Finset.mem_image.2 ⟨(p, b), hb, rfl⟩

theorem Clause.mem_vars_of_mem [DecidableEq V] {C : Clause V} {l : Lit V}
    (h : l ∈ C) : l.1 ∈ C.vars :=
  Finset.mem_image_of_mem _ h

@[simp] theorem CNF.mem_vars [DecidableEq V] {Φ : CNF V} {p : V} :
    p ∈ Φ.vars ↔ ∃ C ∈ Φ, p ∈ C.vars := by
  simp [CNF.vars]

/-- The variables of a clause of `Φ` are variables of `Φ`. -/
theorem CNF.vars_subset_of_mem [DecidableEq V] {Φ : CNF V} {C : Clause V}
    (h : C ∈ Φ) : C.vars ⊆ Φ.vars := by
  intro p hp
  exact CNF.mem_vars.2 ⟨C, h, hp⟩

/-! ## Congruence: satisfaction depends only on the variables that occur -/

/-- Satisfaction of a clause depends only on the values the assignment gives to
the variables of that clause — the Relevance Lemma (**Lemma 5**) for clauses.
In particular, changing the value of `p` cannot disturb a `p`-free clause. -/
theorem Clause.sat_congr [DecidableEq V] {C : Clause V} {v w : Assign V}
    (h : ∀ p ∈ C.vars, v p = w p) : C.Sat v ↔ C.Sat w := by
  have key : ∀ v w : Assign V, (∀ p ∈ C.vars, v p = w p) → C.Sat v → C.Sat w := by
    rintro v w h ⟨l, hl, hlv⟩
    exact ⟨l, hl, by rw [Lit.Sat, ← h l.1 (Clause.mem_vars_of_mem hl)]; exact hlv⟩
  exact ⟨key v w h, key w v fun p hp => (h p hp).symm⟩

/-- Satisfaction of a CNF depends only on the values the assignment gives to the
variables of that CNF. -/
theorem CNF.sat_congr [DecidableEq V] {Φ : CNF V} {v w : Assign V}
    (h : ∀ p ∈ Φ.vars, v p = w p) : Φ.Sat v ↔ Φ.Sat w := by
  have key : ∀ v w : Assign V, (∀ p ∈ Φ.vars, v p = w p) → Φ.Sat v → Φ.Sat w := by
    intro v w h hv C hC
    exact (Clause.sat_congr (C := C) (v := v) (w := w)
      fun p hp => h p (CNF.vars_subset_of_mem hC hp)).1 (hv C hC)
  exact ⟨key v w h, key w v fun p hp => (h p hp).symm⟩

/-! ## The two degenerate cases -/

/-- **The empty clause is unsatisfiable.**  It is the disjunction of no
literals, i.e. `False` — the remark after **Definition 12**. -/
theorem Clause.not_sat_empty (v : Assign V) : ¬ (∅ : Clause V).Sat v := by
  rintro ⟨l, hl, -⟩
  exact absurd hl (Finset.not_mem_empty l)

/-- A CNF containing the empty clause is unsatisfiable. -/
theorem CNF.unsatisfiable_of_empty_mem {Φ : CNF V} (h : (∅ : Clause V) ∈ Φ) :
    Φ.Unsatisfiable :=
  fun v hv => Clause.not_sat_empty v (hv ∅ h)

/-- **The empty CNF is satisfiable**: it is the conjunction of no clauses, i.e.
`True` — the remark after **Definition 12**. -/
theorem CNF.satisfiable_empty : (∅ : CNF V).Satisfiable :=
  ⟨fun _ => true, fun C hC => absurd hC (Finset.not_mem_empty C)⟩

/-! ## Monotonicity -/

/-- Adding literals to a clause can only help: `Clause.Sat` is monotone in the
literal set (a clause is a disjunction). -/
theorem Clause.Sat.mono {C D : Clause V} {v : Assign V} (hsub : C ⊆ D)
    (hv : C.Sat v) : D.Sat v :=
  let ⟨l, hl, hl'⟩ := hv; ⟨l, hsub hl, hl'⟩

/-- Satisfying a CNF means satisfying every sub-CNF of it: `CNF.Sat` is
antitone in the clause set. -/
theorem CNF.Sat.mono {Φ Ψ : CNF V} {v : Assign V} (hsub : Ψ ⊆ Φ) (hv : Φ.Sat v) :
    Ψ.Sat v :=
  fun C hC => hv C (hsub hC)

/-- Contrapositive form: an unsatisfiable sub-CNF makes the whole CNF
unsatisfiable. -/
theorem CNF.unsatisfiable_of_subset {Φ Ψ : CNF V} (hsub : Ψ ⊆ Φ)
    (h : Ψ.Unsatisfiable) : Φ.Unsatisfiable :=
  fun v hv => h v (CNF.Sat.mono hsub hv)

end PropLogic
