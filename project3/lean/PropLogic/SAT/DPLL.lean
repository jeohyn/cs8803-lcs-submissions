/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.Simplify

/-!
# The DPLL procedure  —  LEAN PROJECT 3

One proof in this file has been replaced by `sorry`, marked

    EXERCISE 3

with a hint.  Restore it.  Do not change any definition or theorem statement.
It is **Corollary 2**, the one result of §2.5 whose proof the notes write out in
full: work from the notes rather than from the goal.

Exercise numbers run 1--4 across the four assigned modules and follow the
handout's order, which is roughly increasing difficulty and is deliberately
*not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the four `#print axioms`
lines listed in the handout mention only `propext`, `Classical.choice` and
`Quot.sound`.

This file formalizes the paragraph *Better SAT Algorithm/DPLL Procedure* of §2.5
("SAT Solving") of the notes: **Corollary 2** and **Algorithm 2** (DPLL),
together with a full correctness proof, in two versions: `dpll`, which splits on
the propositions in a fixed order and tries `T` first, and `dpllWith`, which
leaves both choices to an arbitrary strategy, as the notes' pseudocode does.  Numbering refers to the course notes
(`main.pdf`).

## From the corollary to the algorithm

**Corollary 2** says satisfiability of `φ` is the disjunction of
satisfiability of `φ[p → T]` and of `φ[p → F]`, so a decision procedure follows
by recursion on the propositions.  The notes' pseudocode branches on whether the
current formula "is `T`" or "is `F`" and picks a fresh `p ∈ Prop` otherwise;
that termination argument is exactly "the alphabet is finite and each recursive
call has one fewer proposition", which `vars_substE` of `Simplify.lean` makes
precise.  Rather than reconstruct that argument from the `T`/`F` test, we make
the list `ps` of propositions still to split on an explicit parameter, so `dpll`
is structurally recursive and needs no termination proof.  This is the same
algorithm: the notes' `T`/`F` base cases are subsumed by evaluating a
constant-free-of-`ps` formula at the end, and the eager simplification is still
what keeps the intermediate formulas small.

## The hypothesis of `dpll_correct`

`dpll ps φ` is correct on formulas whose propositions all lie in `ps`
(`hvars`).  It has to be: `dpll [] (atom p)` returns `false` while `atom p` is
satisfiable.  The hypothesis is discharged automatically in the top-level
corollary `dpll_correct_fml`, where `ps` is all of a finite `Prop`.
-/

namespace PropLogic

universe u

variable {P : Type u}

section DPLL

variable [DecidableEq P]

/-- **Corollary 2**: `φ` is satisfiable iff `φ[p → T]` or
`φ[p → F]` is satisfiable.

The forward direction is the notes' "let `v ⊨ φ`; by the Substitution Lemma
`v \ {p} ⊨ φ[p → v(p)]`, and `v(p)` is either `T` or `F`".  The reverse
direction is the notes' explicit construction of `v'` from `v` by overriding it
at `p`, which here is literally `Function.update`. -/
/- EXERCISE 3  **Corollary 2**, the result that turns the Substitution Lemma
into an algorithm.  The notes prove it in full, in two directions, and this is a
transcription — work from the notes, not from the goal.

Forward: take a model `v` of `φ`.  The notes apply **Lemma 8** at `v(p)`, which
here is `value_substE` read right to left, with `Function.update_eq_self` to see
that updating `v` at `p` to its own value changes nothing.  Then `cases hvp : v p`
— the *named* form, because each branch needs the equation — decides which
disjunct to supply.

Backward: the notes construct `v'` from `v` by overriding it at `p`, which is
literally `Function.update v p c`.  Both branches are the same three lines; a
`show` is the way to state the goal in the form `value_substE` rewrites. -/
theorem satisfiable_iff_substE (φ : EFml P) (p : P) :
    EFml.Satisfiable φ ↔
      EFml.Satisfiable (substE φ p true) ∨ EFml.Satisfiable (substE φ p false) := by
      constructor
      -- →
      rintro ⟨v, hv⟩
      cases hvp : v p
      {
      -- case false : v p = false
        right
        use v
        dsimp [EFml.Sat] at *
        rw [value_substE, ← hvp, Function.update_eq_self]
        exact hv
      }
      --case true : v p = true
      {
        left
        use v
        dsimp [EFml.Sat] at *
        rw [value_substE]
        have h_eq : Function.update v p true = v := by
          rw[← hvp, Function.update_eq_self]
        rw [h_eq]
        exact hv
      }
      -- ←
      rintro (⟨v, hv⟩ | ⟨v, hv⟩)
      {--φ[p → T]
        use Function.update v p true
        dsimp [EFml.Sat] at *
        rw[← value_substE]
        exact hv
      }
      { --φ[p → F]
        use Function.update v p false
        dsimp [EFml.Sat] at *
        rw [← value_substE]
        exact hv
      }

/-- **Algorithm 2** (DPLL): split on each proposition in turn,
eagerly simplifying.  `ps` is the list of propositions still to split on; when
it is exhausted the formula mentions no proposition left to guess and is simply
evaluated. -/
def dpll : List P → EFml P → Bool
  | [], φ => EFml.value (fun _ => false) φ
  | p :: ps, φ => dpll ps (substE φ p true) || dpll ps (substE φ p false)

@[simp] theorem dpll_nil (φ : EFml P) : dpll [] φ = EFml.value (fun _ => false) φ := rfl

@[simp] theorem dpll_cons (p : P) (ps : List P) (φ : EFml P) :
    dpll (p :: ps) φ = (dpll ps (substE φ p true) || dpll ps (substE φ p false)) := rfl

/-- **DPLL is correct**: on a formula all of whose propositions it may split on,
DPLL returns `true` exactly when the formula is satisfiable.

By induction on `ps`, generalizing `φ` — the formula changes at every recursive
call, so it must be generalized.  The base case uses `value_congr`: a formula
with no propositions has the same value under every assignment, so the single
probe `fun _ => false` decides it.  The step case uses `vars_substE` to
discharge the hypothesis for both recursive calls, and **Corollary 2**
(`satisfiable_iff_substE`) to match the `||`. -/
theorem dpll_correct (ps : List P) (φ : EFml P) (hvars : ∀ q ∈ φ.vars, q ∈ ps) :
    dpll ps φ = true ↔ EFml.Satisfiable φ := by
  induction ps generalizing φ with
  | nil =>
      have hempty : ∀ q, q ∉ φ.vars := fun q hq => by simpa using hvars q hq
      rw [dpll_nil]
      constructor
      · intro h
        exact ⟨fun _ => false, h⟩
      · rintro ⟨v, hv⟩
        have hcongr : EFml.value (fun _ => false) φ = EFml.value v φ :=
          value_congr φ fun q hq => absurd hq (hempty q)
        rw [hcongr]
        exact hv
  | cons p ps ih =>
      have hsub : ∀ c : Bool, ∀ q ∈ (substE φ p c).vars, q ∈ ps := by
        intro c q hq
        have hq' := vars_substE φ p c hq
        rw [Finset.mem_erase] at hq'
        rcases List.mem_cons.mp (hvars q hq'.2) with h | h
        · exact absurd h hq'.1
        · exact h
      rw [dpll_cons, Bool.or_eq_true, ih _ (hsub true), ih _ (hsub false)]
      exact (satisfiable_iff_substE φ p).symm

/-- DPLL decides SAT (**Definition 11**) for ordinary, constant-free formulas
over a finite alphabet: split on every proposition of `Prop`. -/
theorem dpll_correct_fml [Fintype P] (φ : Fml P) :
    dpll (Finset.univ.toList) φ.toE = true ↔ Satisfiable φ := by
  rw [dpll_correct _ _ fun q _ => by simp]
  exact satisfiable_toE φ

/-! ## Algorithm 2 with its choices left open

Algorithm 2 leaves two choices open at every call: which `p` to split on and
which `c` to try first — the choices the heuristics of §2.5 make.  `dpllWith`
takes them from an arbitrary *strategy* `σ`, which may inspect the current
formula, and is correct whatever `σ` does.  It stops, as the notes' algorithm
does when `φ = T` or `φ = F`, as soon as the formula mentions no proposition;
such a formula has the same value under every assignment (`value_congr`).
Termination is `vars_substE`: every split removes the chosen proposition. -/

/-- A branching strategy: for a formula that still mentions some proposition,
one of its propositions `p` and the value `c` to try first. -/
def Strategy (P : Type u) [DecidableEq P] : Type u :=
  (φ : EFml P) → φ.vars.Nonempty → {pc : P × Bool // pc.1 ∈ φ.vars}

theorem card_vars_substE_lt {φ : EFml P} {p : P} (hp : p ∈ φ.vars) (c : Bool) :
    (substE φ p c).vars.card < φ.vars.card :=
  lt_of_le_of_lt (Finset.card_le_card (vars_substE φ p c)) (Finset.card_erase_lt_of_mem hp)

/-- **Algorithm 2** (DPLL) with the choices of `p` and `c` made by `σ`. -/
def dpllWith (σ : Strategy P) (φ : EFml P) : Bool :=
  if h : φ.vars.Nonempty then
    have _hp := (σ φ h).2
    dpllWith σ (substE φ (σ φ h).1.1 (σ φ h).1.2) ||
      dpllWith σ (substE φ (σ φ h).1.1 (!(σ φ h).1.2))
  else EFml.value (fun _ => false) φ
termination_by φ.vars.card
decreasing_by all_goals exact card_vars_substE_lt _hp _

/-- **DPLL is correct under every strategy**: whichever proposition is split on
and whichever value is tried first, `dpllWith σ φ` returns `true` exactly when
`φ` is satisfiable. -/
theorem dpllWith_correct (σ : Strategy P) (φ : EFml P) :
    dpllWith σ φ = true ↔ EFml.Satisfiable φ := by
  induction' h : φ.vars.card using Nat.strong_induction_on with n ih generalizing φ
  rw [dpllWith]
  split_ifs with hne
  · obtain ⟨⟨p, c⟩, hp⟩ := σ φ hne
    simp only [Bool.or_eq_true]
    rw [ih _ (h ▸ card_vars_substE_lt hp c) _ rfl, ih _ (h ▸ card_vars_substE_lt hp !c) _ rfl,
      satisfiable_iff_substE φ p]
    cases c
    · exact or_comm
    · rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    constructor
    · intro hv
      exact ⟨fun _ => false, hv⟩
    · rintro ⟨v, hv⟩
      rw [EFml.Sat, ← value_congr φ fun q hq => by simp [hne] at hq] at hv
      exact hv

/-- `dpllWith` decides SAT (**Definition 11**) for ordinary formulas, under every
strategy. -/
theorem dpllWith_correct_fml (σ : Strategy P) (φ : Fml P) :
    dpllWith σ φ.toE = true ↔ Satisfiable φ :=
  (dpllWith_correct σ φ.toE).trans (satisfiable_toE φ)

end DPLL

end PropLogic

#print axioms PropLogic.satisfiable_iff_substE
