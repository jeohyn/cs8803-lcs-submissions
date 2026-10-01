/-
Copyright (c) 2026 Suguman Bansal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Suguman Bansal
-/
import PropLogic.SAT.CNF
import Mathlib.Data.Set.Finite.Basic

/-!
# The Tseitin encoding  —  LEAN PROJECT 3

One proof in this file has been replaced by `sorry`, marked

    EXERCISE 1

with a hint.  Restore it.  Do not change any definition or theorem statement.
It is **Theorem 4** itself, and both of its halves are proved above it.

Exercise numbers run 1--4 across the four assigned modules and follow the
handout's order, which is roughly increasing difficulty and is deliberately
*not* the order any of the files is written in.

When you are done, `lake build` reports no `sorry`, and the four `#print axioms`
lines listed in the handout mention only `propext`, `Classical.choice` and
`Quot.sound`.

This file formalizes Step 3 (*Tseitin encoding*) of §2.6 ("Significance of
CNF"): the subformulas `Sub(φ)`,
the Tseitin encoding `Ts(φ)` (**Definition 14**), and the **Tseitin Theorem**
(**Theorem 4**) — `φ` and `Ts(φ)` are equisatisfiable, and `Ts(φ)` has at most
`3|Sub(φ)| + 1` clauses of at most three literals each.  It also proves the
remarks that follow the theorem: every model of `φ` extends to a model of
`Ts(φ)`, every model of `Ts(φ)` is a model of `φ`, and `Ts(φ)` is nevertheless
*not* equivalent to `φ`.  Numbering refers to the course notes (`main.pdf`).

## Fresh propositions

The notes pick, for each non-atomic `ψ ∈ Sub(φ)`, "a fresh proposition not in
`occ(φ)`, distinct for distinct `ψ`".  We take the choice as a parameter
`name : Fml P → P` and the two requirements as hypotheses, bundled in
`FreshNaming name φ`; `Fml.tv name ψ` is then the notes' `x_ψ`, which is `p` itself
for an atom `p`.  So the encoding lives over the *same* propositions as `φ`, as in
the notes, and the forward direction of the theorem genuinely needs the Relevance
Lemma (**Lemma 5**) — which is exactly the point of the notes' closing remark.
`exists_freshNaming` shows a fresh naming exists whenever there are infinitely
many propositions.

The reverse direction (`sat_of_sat_tseitin`) needs neither hypothesis: *any*
model of `Ts(φ)` is a model of `φ`, whatever names were used.

## `Def(ψ)` for atoms

The notes take the union of `Def(ψ)` over the *non-atomic* `ψ ∈ Sub(φ)`.  We set
`defClauses name (atom p) = ∅` and take the union over all of `Sub(φ)`, which is
the same set of clauses.

## What is not formalized

"It can be computed in polynomial time" needs a machine model, like the other
complexity claims of the chapter.  The size bound it rests on is proved:
`card_tseitin_le_length`.
-/

namespace PropLogic

universe u

variable {P : Type u}

deriving instance DecidableEq for Fml

/-! ## Connectives as operations on truth values -/

/-- The meaning of a binary connective, as an operation on `Prop`. -/
def Conn.denote : Conn → Prop → Prop → Prop
  | .and, a, b => a ∧ b
  | .or, a, b => a ∨ b
  | .imp, a, b => a → b

/-- **Definition 5** for the binary connectives, uniformly: the value of
`(φ₁ ∘ φ₂)` is determined by `∘` together with the values of `φ₁` and `φ₂`. -/
theorem sat_bin (v : Assign P) (c : Conn) (φ₁ φ₂ : Fml P) :
    v ⊨ Fml.bin c φ₁ φ₂ ↔ c.denote (v ⊨ φ₁) (v ⊨ φ₂) := by
  cases c <;> rfl

/-- `ψ` is a proposition. -/
def Fml.IsAtom : Fml P → Prop
  | .atom _ => True
  | _ => False

/-! ## Naming the subformulas -/

/-- `x_ψ`: the proposition naming the subformula `ψ` — `p` itself when `ψ` is the
proposition `p`, and `name ψ` otherwise. -/
def Fml.tv (name : Fml P → P) : Fml P → P
  | .atom p => p
  | .neg ψ => name (.neg ψ)
  | .bin c ψ₁ ψ₂ => name (.bin c ψ₁ ψ₂)

theorem Fml.tv_of_not_isAtom (name : Fml P → P) {ψ : Fml P} (h : ¬ ψ.IsAtom) :
    ψ.tv name = name ψ := by
  cases ψ with
  | atom p => exact absurd trivial h
  | neg ψ => rfl
  | bin c ψ₁ ψ₂ => rfl

section Tseitin

variable [DecidableEq P]

/-! ## Subformulas -/

/-- `Sub(φ)`, the subformulas of `φ`: `Sub(p) = {p}`,
`Sub((¬ψ)) = {(¬ψ)} ∪ Sub(ψ)` and `Sub((ψ₁ ∘ ψ₂)) = {(ψ₁ ∘ ψ₂)} ∪ Sub(ψ₁) ∪ Sub(ψ₂)`. -/
def Fml.subf : Fml P → Finset (Fml P)
  | .atom p => {.atom p}
  | .neg ψ => insert (.neg ψ) ψ.subf
  | .bin c ψ₁ ψ₂ => insert (.bin c ψ₁ ψ₂) (ψ₁.subf ∪ ψ₂.subf)

theorem Fml.mem_subf_self (φ : Fml P) : φ ∈ φ.subf := by
  cases φ <;> simp [Fml.subf]

theorem Fml.subf_trans {φ ψ θ : Fml P} (h₁ : θ ∈ ψ.subf) (h₂ : ψ ∈ φ.subf) :
    θ ∈ φ.subf := by
  induction φ with
  | atom p =>
      simp only [Fml.subf, Finset.mem_singleton] at h₂
      subst h₂
      exact h₁
  | neg φ ih =>
      simp only [Fml.subf, Finset.mem_insert] at h₂ ⊢
      rcases h₂ with rfl | h₂
      · simpa [Fml.subf] using h₁
      · exact Or.inr (ih h₂)
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      simp only [Fml.subf, Finset.mem_insert, Finset.mem_union] at h₂ ⊢
      rcases h₂ with rfl | h₂ | h₂
      · simpa [Fml.subf] using h₁
      · exact Or.inr (Or.inl (ih₁ h₂))
      · exact Or.inr (Or.inr (ih₂ h₂))

theorem Fml.mem_subf_of_neg {φ ψ : Fml P} (h : Fml.neg ψ ∈ φ.subf) : ψ ∈ φ.subf :=
  Fml.subf_trans (by simp [Fml.subf, Fml.mem_subf_self]) h

theorem Fml.mem_subf_of_bin_left {φ ψ₁ ψ₂ : Fml P} {c : Conn}
    (h : Fml.bin c ψ₁ ψ₂ ∈ φ.subf) : ψ₁ ∈ φ.subf :=
  Fml.subf_trans (by simp [Fml.subf, Fml.mem_subf_self]) h

theorem Fml.mem_subf_of_bin_right {φ ψ₁ ψ₂ : Fml P} {c : Conn}
    (h : Fml.bin c ψ₁ ψ₂ ∈ φ.subf) : ψ₂ ∈ φ.subf :=
  Fml.subf_trans (by simp [Fml.subf, Fml.mem_subf_self]) h

/-- "Every subformula of `φ` uses only propositions in `occ(φ)`." -/
theorem Fml.occ_subset_of_mem_subf {φ ψ : Fml P} (h : ψ ∈ φ.subf) : ψ.occ ⊆ φ.occ := by
  induction φ with
  | atom p =>
      simp only [Fml.subf, Finset.mem_singleton] at h
      subst h
      exact subset_rfl
  | neg φ ih =>
      simp only [Fml.subf, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact subset_rfl
      · exact ih h
  | bin c φ₁ φ₂ ih₁ ih₂ =>
      simp only [Fml.subf, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact subset_rfl
      · exact (ih₁ h).trans Set.subset_union_left
      · exact (ih₂ h).trans Set.subset_union_right

/-- `|Sub(φ)| ≤ |φ|`, with `|φ|` the length of `φ` as a string. -/
theorem Fml.card_subf_le_length (φ : Fml P) : φ.subf.card ≤ φ.str.length := by
  induction φ with
  | atom p => simp [Fml.subf]
  | neg ψ ih =>
      have h := Finset.card_insert_le (Fml.neg ψ) ψ.subf
      simp only [Fml.subf, Fml.str_neg, negStr, List.length_append, List.length_singleton]
      omega
  | bin c ψ₁ ψ₂ ih₁ ih₂ =>
      have h := Finset.card_insert_le (Fml.bin c ψ₁ ψ₂) (ψ₁.subf ∪ ψ₂.subf)
      have h' := Finset.card_union_le ψ₁.subf ψ₂.subf
      simp only [Fml.subf, Fml.str_bin, binStr, List.length_append, List.length_singleton]
      omega

/-! ## Fresh propositions -/

/-- The requirements of **Definition 14** on the fresh propositions: for the
non-atomic `ψ ∈ Sub(φ)`, `x_ψ` is not in `occ(φ)`, and distinct `ψ` get distinct
`x_ψ`. -/
structure FreshNaming (name : Fml P → P) (φ : Fml P) : Prop where
  not_mem_occ : ∀ ψ ∈ φ.subf, ¬ ψ.IsAtom → name ψ ∉ φ.occ
  inj : ∀ ψ ∈ φ.subf, ∀ θ ∈ φ.subf, ¬ ψ.IsAtom → ¬ θ.IsAtom → name ψ = name θ → ψ = θ

/-- **Fresh propositions exist** whenever there are infinitely many
propositions: number the subformulas, and send the `i`-th one to the `i`-th
proposition outside `occ(φ)`. -/
theorem exists_freshNaming [Infinite P] (φ : Fml P) : ∃ name : Fml P → P, FreshNaming name φ := by
  have hinf : ((↑φ.vars : Set P)ᶜ).Infinite := φ.vars.finite_toSet.infinite_compl
  haveI := hinf.to_subtype
  let g := Infinite.natEmbedding (↥((↑φ.vars : Set P)ᶜ))
  let l := φ.subf.toList
  refine ⟨fun ψ => (g (l.indexOf ψ)).1, ⟨?_, ?_⟩⟩
  · intro ψ _ _ hocc
    exact (g (l.indexOf ψ)).2 (Finset.mem_coe.2 (Fml.mem_vars.2 hocc))
  · intro ψ hψ θ hθ _ _ h
    exact (List.indexOf_inj (Finset.mem_toList.2 hψ) (Finset.mem_toList.2 hθ)).1
      (g.injective (Subtype.ext h))

/-! ## The encoding -/

/-- `Def(ψ)`, the clauses defining `x_ψ` from the names of the immediate
subformulas of `ψ` — **Definition 14**.  Empty for a proposition. -/
def defClauses (name : Fml P → P) : Fml P → CNF P
  | .atom _ => ∅
  | .neg ψ₁ =>
      {{(name (.neg ψ₁), false), (ψ₁.tv name, false)},
       {(name (.neg ψ₁), true), (ψ₁.tv name, true)}}
  | .bin .and ψ₁ ψ₂ =>
      {{(name (.bin .and ψ₁ ψ₂), false), (ψ₁.tv name, true)},
       {(name (.bin .and ψ₁ ψ₂), false), (ψ₂.tv name, true)},
       {(name (.bin .and ψ₁ ψ₂), true), (ψ₁.tv name, false), (ψ₂.tv name, false)}}
  | .bin .or ψ₁ ψ₂ =>
      {{(name (.bin .or ψ₁ ψ₂), false), (ψ₁.tv name, true), (ψ₂.tv name, true)},
       {(name (.bin .or ψ₁ ψ₂), true), (ψ₁.tv name, false)},
       {(name (.bin .or ψ₁ ψ₂), true), (ψ₂.tv name, false)}}
  | .bin .imp ψ₁ ψ₂ =>
      {{(name (.bin .imp ψ₁ ψ₂), false), (ψ₁.tv name, false), (ψ₂.tv name, true)},
       {(name (.bin .imp ψ₁ ψ₂), true), (ψ₁.tv name, true)},
       {(name (.bin .imp ψ₁ ψ₂), true), (ψ₂.tv name, false)}}

/-- `Ts(φ) = {{x_φ}} ∪ ⋃_{ψ ∈ Sub(φ)} Def(ψ)` — **Definition 14**. -/
def tseitin (name : Fml P → P) (φ : Fml P) : CNF P :=
  insert {(φ.tv name, true)} (φ.subf.biUnion (defClauses name))

variable {name : Fml P → P}

/-- `Def((¬ψ₁))` is equivalent to `(x_ψ ↔ (¬x_ψ₁))` — the notes' "truth table
over three propositions", here over two. -/
theorem sat_defClauses_neg (w : Assign P) (ψ₁ : Fml P) :
    (defClauses name (.neg ψ₁)).Sat w ↔
      (w (name (.neg ψ₁)) = true ↔ ¬ w (ψ₁.tv name) = true) := by
  simp only [defClauses, CNF.Sat, Clause.Sat, Lit.Sat, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  cases w (name (.neg ψ₁)) <;> cases w (ψ₁.tv name) <;> simp

/-- `Def((ψ₁ ∘ ψ₂))` is equivalent to `(x_ψ ↔ (x_ψ₁ ∘ x_ψ₂))` — the notes'
truth table over three propositions. -/
theorem sat_defClauses_bin (w : Assign P) (c : Conn) (ψ₁ ψ₂ : Fml P) :
    (defClauses name (.bin c ψ₁ ψ₂)).Sat w ↔
      (w (name (.bin c ψ₁ ψ₂)) = true ↔
        c.denote (w (ψ₁.tv name) = true) (w (ψ₂.tv name) = true)) := by
  cases c <;>
    simp only [defClauses, CNF.Sat, Clause.Sat, Lit.Sat, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left,
      Conn.denote] <;>
    cases w (name _) <;> cases w (ψ₁.tv name) <;> cases w (ψ₂.tv name) <;> simp

theorem defClauses_subset_tseitin {φ ψ : Fml P} (h : ψ ∈ φ.subf) :
    defClauses name ψ ⊆ tseitin name φ :=
  fun _ hC => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨ψ, h, hC⟩)

/-- A model of `Ts(φ)` satisfies the unit clause `{x_φ}`. -/
theorem tv_of_sat_tseitin {φ : Fml P} {w : Assign P} (hw : (tseitin name φ).Sat w) :
    w (φ.tv name) = true := by
  obtain ⟨l, hl, hs⟩ := hw _ (Finset.mem_insert_self _ _)
  rw [Finset.mem_singleton] at hl
  subst hl
  exact hs

/-! ## The Tseitin Theorem, reverse direction -/

/-- The induction of the reverse direction: every model `w` of `Ts(φ)` assigns
each `x_ψ`, `ψ ∈ Sub(φ)`, the value of `ψ`. -/
theorem tv_iff_of_sat_tseitin {φ : Fml P} {w : Assign P} (hw : (tseitin name φ).Sat w) :
    ∀ ψ ∈ φ.subf, (w (ψ.tv name) = true ↔ w ⊨ ψ) := by
  intro ψ
  induction ψ with
  | atom p => intro _; rfl
  | neg ψ₁ ih =>
      intro hψ
      have hdef := (sat_defClauses_neg w ψ₁).1 (CNF.Sat.mono (defClauses_subset_tseitin hψ) hw)
      rw [Fml.tv, hdef, ih (Fml.mem_subf_of_neg hψ)]
      rfl
  | bin c ψ₁ ψ₂ ih₁ ih₂ =>
      intro hψ
      have hdef :=
        (sat_defClauses_bin w c ψ₁ ψ₂).1 (CNF.Sat.mono (defClauses_subset_tseitin hψ) hw)
      rw [Fml.tv, hdef, ih₁ (Fml.mem_subf_of_bin_left hψ), ih₂ (Fml.mem_subf_of_bin_right hψ),
        sat_bin]

/-- **Every model of `Ts(φ)` is a model of `φ`.**  No freshness is needed. -/
theorem sat_of_sat_tseitin {φ : Fml P} {w : Assign P} (hw : (tseitin name φ).Sat w) : w ⊨ φ :=
  (tv_iff_of_sat_tseitin hw φ (Fml.mem_subf_self φ)).1 (tv_of_sat_tseitin hw)

/-! ## The Tseitin Theorem, forward direction -/

open Classical in
/-- The notes' `v'`: agrees with `v` except on the fresh propositions, where
`v'(x_ψ) = v[ψ]`.

`v ⊨ ψ` is decided classically, and explicitly so: the instance `decidableSat`
rests on the proof of **Lemma 4** in `Semantics/Basic.lean`, and deciding
classically keeps this file independent of that proof. -/
noncomputable def tseitinExtend (name : Fml P → P) (φ : Fml P) (v : Assign P) : Assign P :=
  fun q => if h : ∃ ψ ∈ φ.subf, ¬ ψ.IsAtom ∧ name ψ = q then
    @decide (v ⊨ h.choose) (Classical.propDecidable _) else v q

theorem tseitinExtend_eq {φ : Fml P} (hN : FreshNaming name φ) (v : Assign P) {q : P}
    (hq : q ∈ φ.occ) : tseitinExtend name φ v q = v q := by
  rw [tseitinExtend, dif_neg]
  rintro ⟨ψ, hψ, hna, rfl⟩
  exact hN.not_mem_occ ψ hψ hna hq

theorem tseitinExtend_name {φ ψ : Fml P} (hN : FreshNaming name φ) (v : Assign P)
    (hψ : ψ ∈ φ.subf) (hna : ¬ ψ.IsAtom) :
    tseitinExtend name φ v (name ψ) = true ↔ v ⊨ ψ := by
  have h : ∃ θ ∈ φ.subf, ¬ θ.IsAtom ∧ name θ = name ψ := ⟨ψ, hψ, hna, rfl⟩
  have hc : h.choose = ψ :=
    hN.inj _ h.choose_spec.1 _ hψ h.choose_spec.2.1 hna h.choose_spec.2.2
  rw [tseitinExtend, dif_pos h, @decide_eq_true_iff _ (Classical.propDecidable _), hc]

/-- By the Relevance Lemma, `v'` and `v` agree on every subformula of `φ`. -/
theorem sat_tseitinExtend_iff {φ ψ : Fml P} (hN : FreshNaming name φ) (v : Assign P)
    (hψ : ψ ∈ φ.subf) : tseitinExtend name φ v ⊨ ψ ↔ v ⊨ ψ :=
  sat_iff_of_agree_on_occ ψ fun _ hp =>
    tseitinExtend_eq hN v (Fml.occ_subset_of_mem_subf hψ hp)

/-- `v'(x_ψ) = v'[ψ]` for every `ψ ∈ Sub(φ)`, atomic or not. -/
theorem tv_iff_tseitinExtend {φ ψ : Fml P} (hN : FreshNaming name φ) (v : Assign P)
    (hψ : ψ ∈ φ.subf) : tseitinExtend name φ v (ψ.tv name) = true ↔ tseitinExtend name φ v ⊨ ψ := by
  cases ψ with
  | atom p => rfl
  | neg ψ₁ =>
      rw [Fml.tv, tseitinExtend_name hN v hψ id, sat_tseitinExtend_iff hN v hψ]
  | bin c ψ₁ ψ₂ =>
      rw [Fml.tv, tseitinExtend_name hN v hψ id, sat_tseitinExtend_iff hN v hψ]

/-- **Every model of `φ` extends to a model of `Ts(φ)`**, changing only the fresh
propositions. -/
theorem sat_tseitinExtend {φ : Fml P} (hN : FreshNaming name φ) {v : Assign P} (hv : v ⊨ φ) :
    (tseitin name φ).Sat (tseitinExtend name φ v) := by
  have inv := fun ψ (hψ : ψ ∈ φ.subf) => tv_iff_tseitinExtend hN v hψ
  intro C hC
  rcases Finset.mem_insert.1 hC with rfl | hC
  · exact ⟨_, Finset.mem_singleton_self _,
      (inv φ (Fml.mem_subf_self φ)).2 ((sat_tseitinExtend_iff hN v (Fml.mem_subf_self φ)).2 hv)⟩
  · obtain ⟨ψ, hψ, hC⟩ := Finset.mem_biUnion.1 hC
    cases ψ with
    | atom p => simp [defClauses] at hC
    | neg ψ₁ =>
        refine (sat_defClauses_neg _ ψ₁).2 ?_ C hC
        rw [show name (.neg ψ₁) = (Fml.neg ψ₁).tv name from rfl, inv _ hψ,
          inv ψ₁ (Fml.mem_subf_of_neg hψ)]
        rfl
    | bin c ψ₁ ψ₂ =>
        refine (sat_defClauses_bin _ c ψ₁ ψ₂).2 ?_ C hC
        rw [show name (.bin c ψ₁ ψ₂) = (Fml.bin c ψ₁ ψ₂).tv name from rfl, inv _ hψ,
          inv ψ₁ (Fml.mem_subf_of_bin_left hψ), inv ψ₂ (Fml.mem_subf_of_bin_right hψ),
          sat_bin]

/-- The notes' remark after the theorem, as one statement: every model of `φ`
extends to a model of `Ts(φ)` that agrees with it on `occ(φ)`. -/
theorem exists_extension_sat_tseitin {φ : Fml P} (hN : FreshNaming name φ) {v : Assign P}
    (hv : v ⊨ φ) :
    ∃ v' : Assign P, (∀ q ∈ φ.occ, v' q = v q) ∧ (tseitin name φ).Sat v' :=
  ⟨tseitinExtend name φ v, fun _ hq => tseitinExtend_eq hN v hq, sat_tseitinExtend hN hv⟩

/-! ## The Tseitin Theorem -/

/-- **Tseitin Theorem** (**Theorem 4**), equisatisfiability: `φ` is satisfiable
iff `Ts(φ)` is. -/
/- EXERCISE 1  **Theorem 4**, equisatisfiability — the result the whole file
exists for, and one term once you see that both halves are already proved:
`sat_tseitinExtend` for `⇒` and `sat_of_sat_tseitin` for `⇐`.  `Satisfiable` is
an existential on both sides, so the anonymous constructor is doing three things
at once; `exists_extension_sat_tseitin` directly above assembles the same pieces
and is the model.  Note which half needs `hN` and which does not. -/
theorem satisfiable_iff_tseitin {φ : Fml P} (hN : FreshNaming name φ) :
    Satisfiable φ ↔ (tseitin name φ).Satisfiable := by
  constructor
  -- →
  intro h
  rcases h with ⟨v, hv⟩
  rcases exists_extension_sat_tseitin hN hv with ⟨v', h_agree, h_sat⟩
  exact ⟨v', h_sat⟩
  -- ←
  intro h
  rcases h with ⟨w, hw⟩
  exact ⟨w, sat_of_sat_tseitin hw⟩

theorem card_defClauses_le (ψ : Fml P) : (defClauses name ψ).card ≤ 3 := by
  cases ψ with
  | atom p => simp [defClauses]
  | neg ψ₁ => exact Finset.card_le_two.trans (by norm_num)
  | bin c ψ₁ ψ₂ => cases c <;> exact Finset.card_le_three

/-- **Tseitin Theorem** (**Theorem 4**), size: at most `3|Sub(φ)| + 1` clauses. -/
theorem card_tseitin_le (φ : Fml P) : (tseitin name φ).card ≤ 3 * φ.subf.card + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_biUnion_le.trans ?_
  have := Finset.sum_le_card_nsmul φ.subf (fun ψ => (defClauses name ψ).card) 3
    fun ψ _ => card_defClauses_le ψ
  rw [smul_eq_mul, Nat.mul_comm] at this
  exact this

/-- **Tseitin Theorem** (**Theorem 4**), size: every clause of `Ts(φ)` has at most
three literals. -/
theorem card_le_three_of_mem_tseitin {C : Clause P} {φ : Fml P}
    (hC : C ∈ tseitin name φ) : C.card ≤ 3 := by
  rcases Finset.mem_insert.1 hC with rfl | hC
  · simp
  obtain ⟨ψ, -, hC⟩ := Finset.mem_biUnion.1 hC
  cases ψ with
  | atom p => simp [defClauses] at hC
  | neg ψ₁ =>
      simp only [defClauses, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> exact Finset.card_le_two.trans (by norm_num)
  | bin c ψ₁ ψ₂ =>
      cases c <;> simp only [defClauses, Finset.mem_insert, Finset.mem_singleton] at hC <;>
        rcases hC with rfl | rfl | rfl <;>
        first
        | exact Finset.card_le_three
        | exact Finset.card_le_two.trans (by norm_num)

/-- **Tseitin Theorem** (**Theorem 4**), size: linear in `|φ|`. -/
theorem card_tseitin_le_length (φ : Fml P) : (tseitin name φ).card ≤ 3 * φ.str.length + 1 :=
  (card_tseitin_le φ).trans (by have := φ.card_subf_le_length; omega)

/-! ## `Ts(φ)` is not equivalent to `φ` -/

/-- An assignment that sets `x_φ` to `F` falsifies `Ts(φ)`. -/
theorem not_sat_tseitin_of_tv_false {φ : Fml P} {w : Assign P} (h : w (φ.tv name) = false) :
    ¬ (tseitin name φ).Sat w := by
  intro hw
  rw [tv_of_sat_tseitin hw] at h
  exact Bool.noConfusion h

/-- **`Ts(φ)` is not equivalent to `φ`** for satisfiable non-atomic `φ`: a model
of `φ` with `x_φ` set to `F` is still a model of `φ` (by the Relevance Lemma,
since `x_φ ∉ occ(φ)`), but falsifies `Ts(φ)`. -/
theorem not_equivCNF_tseitin {φ : Fml P} (hN : FreshNaming name φ) (hna : ¬ φ.IsAtom)
    (hsat : Satisfiable φ) : ¬ EquivCNF φ (tseitin name φ) := by
  obtain ⟨v, hv⟩ := hsat
  have hocc := hN.not_mem_occ φ (Fml.mem_subf_self φ) hna
  let w := Function.update v (name φ) false
  have hw : w ⊨ φ := (sat_iff_of_agree_on_occ φ fun q hq => by
    have : q ≠ name φ := fun h => hocc (h ▸ hq)
    simp [w, Function.update_of_ne this]).1 hv
  intro heq
  exact not_sat_tseitin_of_tv_false (by simp [w, Fml.tv_of_not_isAtom name hna]) ((heq w).1 hw)

end Tseitin

/-! ## The notes' example

`φ = ((p ∧ q) ∨ (¬p))`, with `a = x_(p ∧ q)`, `b = x_(¬p)` and `c = x_φ`. -/

namespace TseitinExample

/-- The five propositions of the example. -/
inductive ExProp
  | p | q | a | b | c
  deriving DecidableEq

open ExProp

/-- `((p ∧ q) ∨ (¬p))`. -/
def exFml : Fml ExProp := .bin .or (.bin .and (.atom p) (.atom q)) (.neg (.atom p))

/-- The naming `a = x_(p ∧ q)`, `b = x_(¬p)`, `c = x_φ`. -/
def exName (ψ : Fml ExProp) : ExProp :=
  if ψ = .bin .and (.atom p) (.atom q) then a else if ψ = .neg (.atom p) then b else c

/-- `Ts(φ)` is the nine clauses the notes list. -/
theorem tseitin_exFml : tseitin exName exFml =
    {{(c, true)},
     {(a, false), (p, true)}, {(a, false), (q, true)}, {(a, true), (p, false), (q, false)},
     {(b, false), (p, false)}, {(b, true), (p, true)},
     {(c, false), (a, true), (b, true)}, {(c, true), (a, false)}, {(c, true), (b, false)}} := by
  decide

end TseitinExample

end PropLogic

#print axioms PropLogic.satisfiable_iff_tseitin
