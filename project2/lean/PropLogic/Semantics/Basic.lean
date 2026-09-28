/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.Syntax.Trees

/-!
# Semantics of propositional logic  —  LEAN PROJECT 2

One proof in this file has been replaced by `sorry`, marked

    EXERCISE 5

with a hint.  Restore it.  Do not change any definition or theorem statement.
It is one *case* of a three-case induction; the other two cases are given, but
they are much the easier ones — read them for the shape, not for the argument.

The project's other five exercises are in `Semantics/Relevance.lean` and
`Semantics/Models.lean`.  Exercise numbers run 1–6 across the three files and
follow the handout's order, which is roughly increasing difficulty and is
deliberately *not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the `#print axioms`
audit listed in the handout mentions only `propext`, `Classical.choice`,
`Quot.sound`.

This file formalizes §2.3 ("Semantics") of the notes: assignments
(**Definition 4**), the satisfaction relation `v ⊨ φ` (**Definition 5**), the
value `v[φ]` of a formula (**Definition 6**), and **Lemma 4**, which says the
two agree.  The *Relevance* paragraph of the same section is
`Semantics/Relevance.lean`.  Numbering refers to the course notes (`main.pdf`).

## Why the recursion is over `Fml`, not over strings

The notes are explicit that defining semantics is *licensed by* the Unique
Readability Theorem (**Theorem 1**): "we can define the semantics of any formula
unambiguously, as we've shown there is only exactly one way to read any
formula."

Here that licence is discharged structurally.  `Sat` and `value` recurse over
`Fml P`, where the primary connective and immediate subformulas are the
constructor and its arguments, so the recursion is manifestly well defined.  What
unique readability buys is that this is a definition *about strings*: since
`Fml.str` is injective (`Syntax/UniqueReadability.lean`), each well-formed string
has exactly one tree, so `Sat` transports to `Form P` without ambiguity.  That
transport is `satStr` at the end of this file — the definition the notes actually
state — and `satStr_str_of_sat` says it agrees with `Sat` on every tree.

## `Prop`-valued and `Bool`-valued semantics

The notes give both: `v ⊨ φ` (**Definition 5**, a relation) and `v[φ]`
(**Definition 6**, a truth value), then prove them equivalent.  We keep both for
the same reason the notes do — `⊨` is what later proofs reason with, `value` is
what an algorithm computes — and `sat_iff_value` (**Lemma 4**) is the bridge.
-/

namespace PropLogic

universe u

variable {P : Type u}

/-! ## Assignments -/

/-- An assignment (valuation) `v : P → {T, F}` — **Definition 4**.

The notes also use the *set* notation for an assignment, identifying `v` with
`{p | v p = T} ⊆ P`.  The two are interchangeable: `v` here is the characteristic
function of that subset, and `Set.indicator`-free translation is
`fun p => decide (p ∈ S)` in one direction and `{p | v p}` in the other. -/
abbrev Assign (P : Type u) := P → Bool

/-! ## The satisfaction relation `v ⊨ φ` -/

/-- `Sat v φ`, written `v ⊨ φ`: the assignment `v` satisfies `φ` —
**Definition 5**. -/
def Sat (v : Assign P) : Fml P → Prop
  | .atom p => v p = true
  | .neg φ => ¬ Sat v φ
  | .bin .and φ₁ φ₂ => Sat v φ₁ ∧ Sat v φ₂
  | .bin .or φ₁ φ₂ => Sat v φ₁ ∨ Sat v φ₂
  | .bin .imp φ₁ φ₂ => Sat v φ₁ → Sat v φ₂

@[inherit_doc] scoped infix:50 " ⊨ " => Sat

@[simp] theorem sat_atom (v : Assign P) (p : P) : v ⊨ Fml.atom p ↔ v p = true := Iff.rfl

@[simp] theorem sat_neg (v : Assign P) (φ : Fml P) : v ⊨ Fml.neg φ ↔ ¬ (v ⊨ φ) := Iff.rfl

@[simp] theorem sat_and (v : Assign P) (φ₁ φ₂ : Fml P) :
    v ⊨ Fml.bin .and φ₁ φ₂ ↔ (v ⊨ φ₁) ∧ (v ⊨ φ₂) := Iff.rfl

@[simp] theorem sat_or (v : Assign P) (φ₁ φ₂ : Fml P) :
    v ⊨ Fml.bin .or φ₁ φ₂ ↔ (v ⊨ φ₁) ∨ (v ⊨ φ₂) := Iff.rfl

@[simp] theorem sat_imp (v : Assign P) (φ₁ φ₂ : Fml P) :
    v ⊨ Fml.bin .imp φ₁ φ₂ ↔ ((v ⊨ φ₁) → (v ⊨ φ₂)) := Iff.rfl

/-! ## The value `v[φ]` -/

/-- `value v φ`, written `v[φ]`: the truth value of `φ` under `v` —
**Definition 6**. -/
def value (v : Assign P) : Fml P → Bool
  | .atom p => v p
  | .neg φ => !(value v φ)
  | .bin .and φ₁ φ₂ => value v φ₁ && value v φ₂
  | .bin .or φ₁ φ₂ => value v φ₁ || value v φ₂
  | .bin .imp φ₁ φ₂ => !(value v φ₁) || value v φ₂

@[simp] theorem value_atom (v : Assign P) (p : P) : value v (Fml.atom p) = v p := rfl

@[simp] theorem value_neg (v : Assign P) (φ : Fml P) :
    value v (Fml.neg φ) = !(value v φ) := rfl

@[simp] theorem value_and (v : Assign P) (φ₁ φ₂ : Fml P) :
    value v (Fml.bin .and φ₁ φ₂) = (value v φ₁ && value v φ₂) := rfl

@[simp] theorem value_or (v : Assign P) (φ₁ φ₂ : Fml P) :
    value v (Fml.bin .or φ₁ φ₂) = (value v φ₁ || value v φ₂) := rfl

@[simp] theorem value_imp (v : Assign P) (φ₁ φ₂ : Fml P) :
    value v (Fml.bin .imp φ₁ φ₂) = (!(value v φ₁) || value v φ₂) := rfl

/-- **Lemma 4**: `v ⊨ φ` iff `v[φ] = T`.

The notes prove this by induction on the strata with a case analysis on the
primary connective; here the induction is structural over `Fml`, which is the
same case analysis. -/
theorem sat_iff_value (v : Assign P) (φ : Fml P) : v ⊨ φ ↔ value v φ = true := by
  induction φ with
  | atom p => simp
  | neg φ ih => simp [ih]
  /- EXERCISE 5  The `bin` case of **Lemma 4** — the notes' Or, And and
     Implication cases at once, and the only exercise in this file.  The
     `atom` and `neg` cases above are given, but neither is a real model for
     this one: build it.

     * The three connectives are the constructors of `Conn`, so `cases c`
       splits the goal three ways.  All three then have the same shape, which
       is what `<;>` is for: write the rest once.
     * `simp only [...]` with the `sat_*` and `value_*` lemmas for the three
       connectives, together with `ih₁` and `ih₂`, reduces each goal to a
       claim about two `Bool`s.
     * A `Bool` is `true` or `false` and nothing else, so split on both values
       and finish.  Use the *named* form `cases h : e`: it records which branch
       you are in as a hypothesis, and that hypothesis is what lets the final
       `simp` close the goal. -/
  | bin c φ₁ φ₂ ih₁ ih₂ =>
    --and, or, imp
    cases c <;>
    (simp only [Sat, value, ih₁, ih₂]) <;>
    (cases h₁ : value v φ₁ <;>
     cases h₂ : value v φ₂ <;>
     simp[h₁, h₂])

/-- Satisfaction is decidable, by evaluating `value` — the computational
payoff of **Lemma 4**, and what lets `decide` close a satisfaction goal. -/
instance decidableSat (v : Assign P) (φ : Fml P) : Decidable (v ⊨ φ) :=
  decidable_of_iff _ (sat_iff_value v φ).symm

theorem not_sat_iff_value_false (v : Assign P) (φ : Fml P) :
    ¬ (v ⊨ φ) ↔ value v φ = false := by
  rw [sat_iff_value]
  simp

/-! ## Transporting the semantics to strings

The notes define `⊨` on the *strings* in `Form`.  Unique readability
(**Theorem 1**) is what makes that well defined; here we obtain it by pushing
`Sat` along the bijection `Fml P ≃ Form P`. -/

/-- Satisfaction as a relation on well-formed *strings*: `v` satisfies the string
`s` when `s` is denoted by some tree that `v` satisfies.

`satStr_str_of_sat` shows this agrees with `Sat` on every tree, and — because
`Fml.str` is injective — the existential here is unambiguous, i.e. it is the
notes' definition rather than a weakening of it. -/
def satStr (v : Assign P) (s : Str P) : Prop := ∃ φ : Fml P, φ.str = s ∧ v ⊨ φ

theorem satStr_str_of_sat {v : Assign P} {φ : Fml P} (h : v ⊨ φ) : satStr v φ.str :=
  ⟨φ, rfl, h⟩

end PropLogic

#print axioms PropLogic.sat_iff_value
