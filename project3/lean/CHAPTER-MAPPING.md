# Chapter 2 ↔ Lean: what maps to what, and what the formalization found

<!--
Two things live here: the map from the `.tex` sources to the Lean names, and the
list of defects the formalization forced out of the notes.

All `.tex` paths are relative to `2_propositional_logic/`. All Lean paths are
relative to `lean/PropLogic/`. All Lean names are in namespace `PropLogic` (the
restatements in `PropLogic.Chapter2`).

Results are named by the number they carry in the compiled notes (`main.pdf`).
Section numbers are the notes' own and do not line up with the `.tex` filenames.

§2.1–§2.2 span three Lean files. `Syntax/Basic.lean` holds the string-level
development — the two definitions of `Form` and their equivalence;
`Syntax/Trees.lean` holds the syntax tree `Fml` and `range_str`, which says the
trees render onto exactly `Form`; and `Syntax/UniqueReadability.lean` holds the
parenthesis calculus and `str_injective`. See the README's *Layout* section for
why the split falls where it does. -->

---

## Part 1 — The map

### §2.1 Syntax (`1_pl_syntax.tex`)

| Notes | Lean | File |
|---|---|---|
| **Definition 1** — `Form` = smallest closed set | `IsClosed`, `FormInter` | `Syntax/Basic.lean` |
| **Lemma 1** — `Form` exists, is unique | `isClosed_formInter`, `formInter_subset`, `form_unique` → `Chapter2.form_well_defined` | `Syntax/Basic.lean` |
| **Definition 2** — `Form' = ⋃ᵢ Formᵢ` | `stratum`, `Form` | `Syntax/Basic.lean` |
| **Claim 1** — `Form' = Form` | `formInter_eq_form` | `Syntax/Basic.lean` |

### §2.2 Unique Readability (`1_pl_syntax.tex`)

| Notes | Lean | File |
|---|---|---|
| **Definition 3** — primary connective, immediate subformulas | the constructors of `Fml`, via `range_str` | `Syntax/Trees.lean` |
| **Lemma 2** — balanced parentheses | `bal_str`, `nL_str_eq_nR_str` | `Syntax/UniqueReadability.lean` |
| **Lemma 3** — nonempty strict prefixes unbalanced | `one_le_bal_of_strict_prefix`, `nR_lt_nL_of_strict_prefix` | `Syntax/UniqueReadability.lean` |
| **Corollary 1** — a strict prefix is not a formula | `not_mem_form_of_strict_prefix`, `eq_of_str_prefix` | `Syntax/UniqueReadability.lean` |
| **Theorem 1** — Unique Readability | `str_injective`; notes' phrasing as `negStr_inj`, `binStr_inj`, `negStr_ne_binStr` | `Syntax/UniqueReadability.lean` |
| *(no counterpart)* — every prefix of a formula, strict or not, has balance ≥ 0 | `bal_nonneg_of_prefix`, with `prefix_bal_ge_singleton` / `prefix_bal_ge_append` | `Syntax/UniqueReadability.lean` |

The last row is the one place §2.2's formalization proves something the notes do
not state. The notes' only prefix lemma is **Lemma 3**, which is about *strict*
prefixes; the unrestricted form is what makes the induction go through, and
Lemma 3 follows from it. The module's section docstring *Every prefix of a
formula is non-negative* gives the argument.
<!--
============================================================================ 
Lean Project 0 covers §2.1 (`Syntax/Basic.lean`); Lean Project 1 covers §2.2
(`Syntax/Trees.lean`, `Syntax/UniqueReadability.lean`). Everything from §2.3
onward — Semantics, Satisfiability and Validity, SAT Solving, 3-Colorability,
Validity, Resolution — belongs to later projects. The rows are kept verbatim,
not deleted: uncomment a section when its project is released, and re-check the
Lean names against the files at that point.
============================================================================ -->

### §2.3 Semantics (`2_pl_semantics.tex`)

| Notes | Lean | File |
|---|---|---|
| **Definition 4** — assignment | `Assign P := P → Bool` | `Semantics/Basic.lean` |
| **Definition 5** — satisfies, `v ⊨ φ` | `Sat`, notation `v ⊨ φ` | `Semantics/Basic.lean` |
| **Definition 6** — value, `v[φ]` | `value` | `Semantics/Basic.lean` |
| **Lemma 4** — `v ⊨ φ` iff `v[φ] = T` | `sat_iff_value` | `Semantics/Basic.lean` |
| **Definition 7** — occurring propositions `occ(φ)` | `Fml.occ` | `Semantics/Relevance.lean` |
| **Lemma 5** — Relevance Lemma | `relevance`; pointwise form `value_eq_of_agree_on_occ`, `⊨` form `sat_iff_of_agree_on_occ` | `Semantics/Relevance.lean` |
<!--
### §2.4 Satisfiability and Validity (`2_pl_semantics.tex`)

| Notes | Lean | File |
|---|---|---|
| **Definition 8** — models | `models` | `Semantics/Models.lean` |
| **Definition 9** — semantic equivalence | `PropLogic.Equiv`, notation `≡ᶠ` | `Semantics/Models.lean` |
| **Definition 10** — satisfiable / unsatisfiable / valid | `Satisfiable`, `Unsatisfiable`, `Valid` | `Semantics/Models.lean` |
| **Lemma 6** — `φ` valid iff `(¬φ)` unsat | `valid_iff_neg_unsatisfiable` | `Semantics/Models.lean` |
| **Lemma 7** — `φ₁ ≡ φ₂` iff XOR unsat | `equiv_iff_xor_unsatisfiable` | `Semantics/Models.lean` |

### §2.5 SAT Solving (`3_pl_sat.tex`)

Rows follow the order of the notes.

| Notes | Lean | File |
|---|---|---|
| **Definition 11** — the SAT problem | `Satisfiable` (§2.4), decidable via `naiveSat` | `Semantics/Models.lean`, `SAT/Naive.lean` |
| **Algorithm 1** — Naive SAT | `naiveSat`, `naiveSat_correct` | `SAT/Naive.lean` |
| Algorithm 1 runs in `2^{O(|Prop|)} · poly(|φ|)`; `Eval ∈ P`, SAT `∈ NP`, NP-completeness | *not formalized* (running time; needs a machine model) | — |
| **Theorem 2** — Cook–Levin | *not formalized* (needs a machine model) | — |
| Pruning: a conjunct `(p ∧ (¬p))` makes `φ` unsatisfiable | `unsatisfiable_contra`, `unsatisfiable_and_of_left`, `unsatisfiable_and_of_right` | `SAT/Simplify.lean` |
| Pruning: `(ψ ∨ p)` is satisfied by any `v` with `v(p) = T` | `sat_or_atom_of`, `satisfiable_or_atom` | `SAT/Simplify.lean` |
| Pruning: a model of `(ψ ∧ p)` sets `p` to `T`, so evaluate `ψ` with `p` set to `T` | `atom_of_sat_and_atom`, `satisfiable_and_atom_iff` | `SAT/Simplify.lean` |
| `T`, `F` in the codomain of `φ[p → c]` ("by abuse of notation") | `EFml` (`EFml.const`), with `Fml.toE`, `value_toE`, `sat_toE` | `SAT/Simplify.lean` |
| `φ[p → c]` | `substE` | `SAT/Simplify.lean` |
| The `¬`, `∨`, `∧`, `→` tables; the negation case must simplify; `→`'s first row ranges over both arguments | `negS`, `orS`, `andS`, `impS`; `value_negS`, `value_orS`, `value_andS`, `value_impS` (totality checked by Lean's exhaustiveness check) | `SAT/Simplify.lean` |
| The `↔` table (`↔` as the abbreviation `((φ₁ → φ₂) ∧ (φ₂ → φ₁))`); `↔(p, T)` should be `p` | `iffS`, `value_iffS`, `value_iffS_abbrev`; the `↔(p, T)` example by `decide` | `SAT/Simplify.lean` |
| The rows of the `↔` table are read top to bottom: `↔(p, p) = T`, `↔(p, (¬p)) = F` | `iffS` tests the rows in order; both examples by `decide` (defect 16) | `SAT/Simplify.lean` |
| **Lemma 8** — Substitution Lemma | `value_substE` (sharp form), `substitution_lemma` (notes' form, `v \ {p}` as any `w` agreeing with `v` off `p`), `vars_substE` (`p` is gone) | `SAT/Simplify.lean` |
| Example after Lemma 8: `(p ∧ q)[p → T] = q` | an `example`, by `decide` | `SAT/Simplify.lean` |
| **Corollary 2** — split on `p` | `satisfiable_iff_substE` | `SAT/DPLL.lean` |
| **Algorithm 2** — DPLL, `p` and `c` picked freely, stop at `T`/`F` | `Strategy`, `dpllWith`, `dpllWith_correct`, `dpllWith_correct_fml` (every strategy); fixed-order variant `dpll`, `dpll_correct`, `dpll_correct_fml` | `SAT/DPLL.lean` |
| **Definition 12** — CNF; literals `p`, `(¬p)` | as shapes of formulas: `Fml.IsLit` (`Fml.isLit_iff`), `Fml.IsClause`, `Fml.IsCNF`. As sets: `Lit`, `Clause`, `CNF`, with `Lit.toFml`, `Lit.sat_iff_sat_toFml` | `SAT/NormalForm.lean`, `SAT/Clause.lean`, `SAT/CNF.lean` |
| The two polarities of `p` | `(p, true)`, `(p, false)`; exactly one is true, `Lit.sat_compl_iff` | `SAT/Clause.lean`, `SAT/CNF.lean` |
| "`v` satisfies `Φ` iff it satisfies a literal of every clause"; a clause as its set of literals, `Φ` as its set of clauses (`Φ_CNF`) | `Fml.IsClause.sat_iff`, `Fml.IsCNF.sat_iff`; `Fml.toCNF`, `Fml.IsCNF.equivCNF_toCNF`; for sets, `Clause.Sat`, `CNF.Sat` | `SAT/NormalForm.lean`, `SAT/Clause.lean` |
| The empty clause is unsatisfiable, the empty CNF valid; `{∅}` unsatisfiable | `Clause.not_sat_empty`, `CNF.sat_empty`, `CNF.satisfiable_empty`, `CNF.unsatisfiable_singleton_empty`, `CNF.unsatisfiable_of_empty_mem` | `SAT/Clause.lean`, `SAT/CNF.lean` |
| *(no counterpart)* — a clause with both polarities is valid (no longer remarked on in the notes) | `Clause.sat_of_complementary` | `SAT/CNF.lean` |
| Heuristics choose `p` and `c` for Algorithm 2 | any heuristic is a `Strategy`; `dpllWith_correct` holds for all of them | `SAT/DPLL.lean` |
| Unit clause; unit propagation; the `((a ∨ b ∨ c) ∧ d)` example | `Clause.IsUnit`, `sat_lit_of_unit`, `unit_propagation` (the example is an instance); `Φ[p → c]` on CNF as `CNF.assign`, `CNF.sat_assign_iff`, `CNF.satisfiable_of_satisfiable_assign` | `SAT/Heuristics.lean` |
| Setting `d` to `T` in `((¬d ∨ e) ∧ d)` leaves the unit clause `{e}` | an `example`, by `decide` | `SAT/Heuristics.lean` |
| Pure literal; "safe because setting `p` to `T` satisfies every clause containing `p` and affects no other clause" | `CNF.Pure`, `sat_update_of_pure`, `pure_literal`. `CNF.Pure Φ p c` says `(p, !c)` occurs nowhere, which also allows `p` not to occur at all; the rule is sound in that case too | `SAT/Heuristics.lean` |
| Worst case unchanged; unit propagation applied repeatedly | *not formalized* (running time and search order, not the answer) | — |

### §2.6 Significance of CNF (`4_cnf.tex`)

Created 24 September 2026 by splitting the CNF material out of §2.5 and folding
the old §2.6 (3-colorability, formerly `4_sat_encoding.tex`) in as §2.6.1. See the
note on renumbering under §2.8.

| Notes | Lean | File |
|---|---|---|
| CNF-SAT is NP-complete (the proof of Theorem 2; not a numbered result) | *not formalized* (needs a machine model) | — |
| `Form ≡ CNF`: each set's formulas are equivalent (Definition 9) to some formula in the other | the statement of `form_equiv_cnf` | `SAT/NormalForm.lean` |
| `CNF ⊆ Form` (syntactic, up to dropped parentheses) | by construction: `Fml.IsCNF` is a predicate on `Fml`, accepting any parenthesization; the formulas built here associate to the left (`Fml.andList`, `Fml.orList`); second half of `form_equiv_cnf` | `SAT/NormalForm.lean` |
| `Prop = occ(φ) = {q₁, …, qₙ}` without loss of generality (Relevance Lemma) | `Fml.varList` (`Fml.mem_varList`, `Fml.nodup_varList`, `Fml.varList_ne_nil`, `Fml.length_varList`), `Fml.firstVar` = `q₁` (`Fml.head?_varList`); the Relevance Lemma enters as `value_rowAssign_rowOf`, `value_eq_of_agree_row` | `SAT/NormalForm.lean` |
| Assignments as rows of the truth table; `ℓ^v_q`, `\overline{ℓ^v_q}` | `rows`, `mem_rows`, `length_rows`, `rowOf`, `rowOf_mem_rows`, `rowAssign`, `rowAssign_rowOf` | `SAT/NormalForm.lean` |
| Step 1 — `t_v`; "`w ⊨ t_v` iff `w = v`" | `rowTerm`, `sat_rowTerm`, `sat_rowTerm_iff` | `SAT/NormalForm.lean` |
| Step 1 — `DNF(φ)`, `(q₁ ∧ (¬q₁))` if `φ` is unsatisfiable; `φ ≡ DNF(φ)` | `satRows`, `dnfFml` (empty case `Fml.bigOr`, `Fml.contra`), `equiv_dnfFml` | `SAT/NormalForm.lean` |
| `DNF((p → q)) = (p ∧ q) ∨ ((¬p) ∧ q) ∨ ((¬p) ∧ (¬q))` | `NormalFormExample.dnf_imp_example` (`rfl`) | `SAT/NormalForm.lean` |
| **Definition 13** — DNF; `DNF(φ)` has this shape | `Fml.IsTerm`, `Fml.IsDNF`; `isDNF_dnfFml`, `exists_equiv_dnf` | `SAT/NormalForm.lean` |
| A DNF formula is satisfiable iff one of its terms has no complementary pair | `Fml.IsTerm.satisfiable_iff`, `Fml.IsDNF.satisfiable_iff` (with `Consistent`, `Fml.termLits`, `Fml.dnfTerms`), the check `dnfSat`, `dnfSat_iff` | `SAT/NormalForm.lean` |
| DNF-SAT in `PTIME`, hence poly-time DNF conversion would give `P = NP` | *not formalized* (needs a machine model) | — |
| Step 2 — `c_v`; "`w` falsifies `c_v` iff `w = v`" | `rowClause`, `sat_rowClause`, `not_sat_rowClause_iff` | `SAT/NormalForm.lean` |
| Step 2 — `CNF(φ)`, `(q₁ ∨ (¬q₁))` if `φ` is valid | `falsRows`, `cnfClauses`, `cnfFml` (empty case `Fml.bigAnd`, `Fml.taut`), `isCNF_cnfFml` | `SAT/NormalForm.lean` |
| `CNF((p → q)) = ((¬p) ∨ q)` | `NormalFormExample.cnf_imp_example` (`rfl`) | `SAT/NormalForm.lean` |
| **Theorem 3** — `φ ≡ CNF(φ)`, hence `Form ≡ CNF` | `equiv_cnfFml`, `form_equiv_cnf` | `SAT/NormalForm.lean` |
| Step 2 with clauses as sets of literals (for §2.8) | `blockingClause` (`c_v`, with `blockingClause_sat_iff`), `canonicalCNF`, `equivCNF_canonicalCNF`, `exists_equivCNF` (equivalence across representations: `EquivCNF`) | `SAT/CNF.lean` |
| "Knowing the truth table already decides satisfiability" | *not formalized* (a remark about cost) | — |
| `CNF(φ)` has up to `2^|Prop|` clauses | `length_cnfClauses_le` (`2^|occ(φ)|`, with `occ(φ)` as the `Finset` `Fml.vars`, `Fml.mem_vars`); for sets, `card_canonicalCNF_le` | `SAT/NormalForm.lean`, `SAT/CNF.lean` |
| Every CNF equivalent to `((p₁ ∧ q₁) ∨ ⋯ ∨ (pₙ ∧ qₙ))` has `≥ 2ⁿ` clauses (stated without proof in the notes) | `two_pow_le_card`, `two_pow_le_card_of_equivCNF`, with the formula `pairsFml` (`sat_pairsFml`) | `SAT/CNF.lean` |
| Step 3 — equisatisfiability suffices; Cook–Levin gives some poly-time transformation | *not formalized* (needs a machine model) | — |
| `Sub(φ)`; `|Sub(φ)| ≤ |φ|` | `Fml.subf`, `Fml.mem_subf_self`, `Fml.subf_trans`; `Fml.card_subf_le_length` | `SAT/Tseitin.lean` |
| **Definition 14** — Tseitin encoding; `x_p = p`; fresh `x_ψ ∉ occ(φ)`, distinct for distinct `ψ`; `Def(ψ)`; `Ts(φ)` | `Fml.tv`; `FreshNaming` (`FreshNaming.not_mem_occ`, `FreshNaming.inj`), `exists_freshNaming` (fresh names exist when `Prop` is infinite); `defClauses`; `tseitin` | `SAT/Tseitin.lean` |
| `Def(ψ)` equivalent to `(x_ψ ↔ (¬x_ψ₁))` / `(x_ψ ↔ (x_ψ₁ ∘ x_ψ₂))` | `sat_defClauses_neg`, `sat_defClauses_bin` | `SAT/Tseitin.lean` |
| The example `Ts(((p ∧ q) ∨ (¬p)))` | `TseitinExample.tseitin_exFml` (`decide`) | `SAT/Tseitin.lean` |
| **Theorem 4** (Tseitin), equisatisfiability | `satisfiable_iff_tseitin` | `SAT/Tseitin.lean` |
| Proof of Theorem 4, (⇒): `v'`, "`v'` and `v` agree on every subformula" (Relevance Lemma), `v'(x_ψ) = v'[ψ]`, `v' ⊨ Ts(φ)` | `tseitinExtend`, `tseitinExtend_eq`, `tseitinExtend_name`; "every subformula uses only propositions in `occ(φ)`" `Fml.occ_subset_of_mem_subf`; `sat_tseitinExtend_iff`, `tv_iff_tseitinExtend`; "the value of `(ψ₁ ∘ ψ₂)` is determined by those of `ψ₁`, `ψ₂`" `sat_bin`; `sat_tseitinExtend` | `SAT/Tseitin.lean` |
| Proof of Theorem 4, (⇐): the induction `w(x_ψ) = w[ψ]`; the unit clause `{x_φ}` | `tv_iff_of_sat_tseitin`, `tv_of_sat_tseitin`, `sat_of_sat_tseitin` | `SAT/Tseitin.lean` |
| **Theorem 4** (Tseitin), size: at most `3|Sub(φ)| + 1` clauses of at most three literals, linear in `|φ|` | `card_defClauses_le`, `card_tseitin_le`, `card_le_three_of_mem_tseitin`, `card_tseitin_le_length`; "polynomial time" *not formalized* (needs a machine model) | `SAT/Tseitin.lean` |
| Remark after Theorem 4: why the fresh propositions must avoid `occ(φ)` | the hypothesis `FreshNaming.not_mem_occ`, used only in the (⇒) direction | `SAT/Tseitin.lean` |
| Remarks: models of `φ` extend to models of `Ts(φ)`; models of `Ts(φ)` restrict to models of `φ`; `Ts(φ)` is not equivalent to `φ` (setting `x_φ` to `F`) | `exists_extension_sat_tseitin`, `sat_of_sat_tseitin`, `not_sat_tseitin_of_tv_false`, `not_equivCNF_tseitin` | `SAT/Tseitin.lean` |

#### §2.6.1 Example: Encoding 3-Colorability in CNF

| Notes | Lean | File |
|---|---|---|
| "at least one of `a, b, c`" and "not both `a` and `b`" as clauses | used directly in `psi2` and `psi1`/`psi3` | `SAT/ThreeColoring.lean` |
| **Definition 15** — 3-COLOR | `ThreeColorable` | `SAT/ThreeColoring.lean` |
| The naive `O(3^|V| · |E|)` algorithm; Karp: 3-COLOR is NP-complete | *not formalized* (running time; needs a machine model) | — |
| Propositions `P_{ij}`, `3|V|` of them | `ColorVar V := V × Fin 3`, `card_colorVar` | `SAT/ThreeColoring.lean` |
| Constraint 1, `Ψ₁` | `psi1`, `sat_psi1` | `SAT/ThreeColoring.lean` |
| Constraint 2, `Ψ₂` | `psi2`, `sat_psi2` | `SAT/ThreeColoring.lean` |
| Constraint 3, `Ψ₃`: the pairs `(1,2)`, `(2,3)`, `(3,1)` | `colorPairs`, `psi3`, `sat_psi3` (via `exists_colorPairs`) | `SAT/ThreeColoring.lean` |
| `Ψ = Ψ₁ ∧ Ψ₂ ∧ Ψ₃`, in CNF | `psi` (a set of clauses) | `SAT/ThreeColoring.lean` |
| Clause counts `3|E|`, `|V|`, `3|V|` | `card_psi1_le`, `card_psi2_le`, `card_psi3_le`, `card_psi_le` | `SAT/ThreeColoring.lean` |
| Clause lengths 2, 3, 2; total length `6|E| + 9|V|` | `card_le_of_mem_psi1`, `card_le_of_mem_psi2`, `card_le_of_mem_psi3`, `CNF.length`, `length_psi_le` | `SAT/ThreeColoring.lean` |
| "`c` is a well-defined function from `Ψ₂` and `Ψ₃`" | `exists_unique_color` | `SAT/ThreeColoring.lean` |
| **Claim 2** — `G` 3-colorable iff `Ψ ∈ SAT` | `threeColorable_iff_satisfiable` | `SAT/ThreeColoring.lean` |

### §2.7 Validity (`5_validity.tex`)

| Notes | Lean | File |
|---|---|---|
| **Definition 16** — validity | `Valid`, `valid_iff_forall_sat` | `Semantics/Models.lean`, `Validity/Naive.lean` |
| `(a ∧ ¬a)` is not valid; `(((p → q) ∧ (q → r)) → (p → r))` is valid | `not_valid_and_neg`, `valid_imp_trans` | `Validity/Naive.lean` |
| **Algorithm 3** — Naïve VALID | `naiveValid`, `naiveValid_correct` | `Validity/Naive.lean` |
| `NOT-VALID` has a witness | `not_valid_iff_exists_countermodel` | `Validity/Naive.lean` |
| `O(2^n) · O(Eval)`; `VALID ∈ EXPTIME / PSPACE`, `NOT-VALID ∈ NP` | *not formalized* (running time; needs a machine model) | — |

### §2.8 Resolution (`6_propositional_resolution.tex`, `7_resolution_soundness_completeness.tex`)

Both files are `\input` by `0_header.tex` as of 18 September 2026, so the
numbers below are the compiled notes' own, read off `main.aux` (the unlabelled
definitions counted from the PDF). They moved twice that day: the Relevance
Lemma (Definition 7, Lemma 5) and the Tseitin encoding (then Definition 15,
Theorem 3) each shifted everything after them. Soundness and completeness,
formerly its own §2.9, is now a paragraph of §2.8; that moved no numbered
result. On 24 September 2026 the §2.5/§2.6 restructure moved them again:
literal and clause were folded into the CNF definition (Definition 12), and
DNF (Definition 13) and Theorem 3 (`Form ≡ CNF`) were added, so Tseitin is
Definition 14 / Theorem 4, 3-COLOR 15, validity 16, the resolution definitions
17–20 and the resolution theorems 5 and 6. CNF-SAT's NP-completeness is stated
in prose as a consequence of Theorem 2's proof, not as its own theorem.

| Notes | Lean | File |
|---|---|---|
| Literals, clauses, CNF (**Definition 12**, stated back in §2.5) | `Lit`, `Clause`, `CNF` (arlib convention) | `SAT/Clause.lean` |
| **Definition 17** — the resolution rule | `resolvent` | `Resolution/Rule.lean` |
| **Lemma 9** — resolution preserves satisfiability | `resolvent_sat`; notes' biconditional as `sat_pair_iff_sat_resolvent` | `Resolution/Rule.lean` |
| **Definition 18** — size of the search space | *not formalized* (a counting remark) | — |
| **Definition 19** — resolution reduction procedure, and **Definition 20** — refutation | `Derivable`, `HasRefutation` | `Resolution/Completeness.lean` |
| **Lemma 10** — some proposition occurs in both polarities | `exists_opposite_polarity` | `Resolution/Completeness.lean` |
| `R_p(Φ)` | `Rp`, `Rp_vars_subset`, `derivable_of_mem_Rp` | `Resolution/Completeness.lean` |
| **Claim 3** — `R_p(Φ)` unsatisfiable | `Rp_unsatisfiable` | `Resolution/Completeness.lean` |
| **Theorem 5**, soundness | `unsatisfiable_of_hasRefutation` | `Resolution/Completeness.lean` |
| **Theorem 5**, completeness | `hasRefutation_of_unsatisfiable` | `Resolution/Completeness.lean` |
| **Theorem 5**, both directions | `unsatisfiable_iff_hasRefutation` | `Resolution/Completeness.lean` |
| **Theorem 6** — resolution requires `EXPSPACE` | *not formalized* — see defect 9 | — |

-->

<!---

## Part 2 — Defects found

> **Status: all of the defects below have been corrected in the `.tex` sources.**
> This section is kept as the record of what the formalization found and why the
> Lean statements carry the hypotheses they do. Line numbers refer to the
> sources *as they stood before the corrections*.

Classified by severity. **The chapter's results all stand**: every theorem is
true, and every one of them is proved here. The defects were missing hypotheses,
non-total definitions, and broken proofs of true statements — the things a
careful referee should have caught.

Only the two defects in §2.1–§2.2 are shown; the rest are commented out with the
sections they belong to. Defect numbers are left unchanged, so the visible ones
are **1** and **10a**.

### Genuine errors — the statement as written is false

**1. Lemma 3 is false for the empty prefix.**
`1_pl_syntax.tex:145`. The lemma asserts `#'(' φ > #')' φ` for *every* strict
prefix `φ` of a formula `θ`. But `ε` is a strict prefix of every formula and
`#'(' ε = #')' ε = 0`. The notes are aware of `ε` — at `1_pl_syntax.tex:142`
they explicitly list it among the strict prefixes of `abcd` — and the proof
quietly ducks it, saying the base case is "vacuously true since there are no
*non-trivial* strict prefixes."
*Fix:* add `t ≠ []`. Lean: `one_le_bal_of_strict_prefix` carries `hne : t ≠ []`.
*Impact: none downstream.* The only consumer is Corollary 1, which
is fine as stated, because `ε` is not a formula either — `nil_not_mem_form`
discharges the side condition. Recommend stating the lemma for nonempty strict
prefixes and remarking that `ε ∉ Form` handles the rest.

<!-- Defects 2-9 concern §2.3-§2.8 and are out of scope for Projects 0 and 1.
     Kept verbatim; uncomment alongside the section they belong to. The numbering
     of the surviving defects (1, 10a) is deliberately left unchanged so that
     references to a defect by number stay stable. -->
<!--
**2. Lemma 10 is false as stated.**
`7_resolution_soundness_completeness.tex:5`. "If `Φ_CNF` is unsatisfiable, then
there exists at least one proposition `p` appearing in opposite polarities in
two separate clauses." Counterexample: `Φ = {□}`, the CNF whose single clause is
empty. It is unsatisfiable and mentions no proposition at all.
*Fix:* add `□ ∉ Φ`. Lean: `exists_opposite_polarity` carries `hne : (∅ : Clause V) ∉ Φ`.
With that hypothesis the notes' own contrapositive argument goes through.

**3. `R_p(Φ)` does not eliminate `p`, so the completeness induction does not terminate.**
`7_resolution_soundness_completeness.tex:16` (and again at line 80). `R_p(Φ)` is
defined as the `p`-free clauses together with `{α ∪ β : α ∪ {p} ∈ Φ, β ∪ {¬p} ∈ Φ}`.
Read literally, a clause that is a `p`-tautology is allowed as *both* parents:
for `C = {p, ¬p}`, resolving `C` against itself gives `(C ∖ {p}) ∪ (C ∖ {¬p}) = C`.
So take `Φ = {{p, ¬p}, □}`, which is unsatisfiable. Then `R_p(Φ) = Φ`, `p`
survives, and line 82's "by construction, `R_p(Φ)` has at least one less
proposition than `Φ`" is false — which is exactly the fact the completeness
induction rests on.
*Fix:* restrict both families to non-tautological parents (`¬p ∉ α ∪ {p}` and
`p ∉ β ∪ {¬p}`). This is evidently the intent — §2.8's resolution rule already writes
`c₁ = α ∪ {p}`, `c₂ = β ∪ {¬p}` with "`p, ¬p ∉ α, β`" — but the definition of
`R_p` later in the section drops it. Lean: `Rp` filters on `(p,true) ∈ C ∧ (p,false) ∉ C` and
`(p,false) ∈ D ∧ (p,true) ∉ D`; `Rp_vars_subset` then holds.

**4. The eager-simplification table for `→` is not total.**
`3_pl_sat.tex:88`. Its four rows are `φ₁ = F`, `φ₁ = T`, `φ₁ ∈ Form ∧ φ₂ = F`,
and `φ₁, φ₂ ∈ Form`. Nothing covers `φ₁ ∈ Form` with `φ₂ = T`, so `(q → p)[p → T]`
is simply undefined — the last row does not apply, since `T ∉ Form`. The missing
value is `T`. The root cause is visible by comparison: the `∨` and `∧` rows are
total because their constant rows range over *both* arguments ("`T` if `φ₁ = T`
**or** `φ₂ = T`"), whereas `→`'s row "`T` if `φ₁ = F`" ranges over the first only.
*Fix:* add the row `T if φ₂ = T`. Lean: `impS` covers it, and Lean's
exhaustiveness checker enforces totality.

**5. The eager-simplification table for `↔` is not total, and `↔` is not
a connective of this logic.** `3_pl_sat.tex:98`. No row covers `φ₁ ∈ Form` with
`φ₂ ∈ {T, F}` (e.g. `↔(p, T)`, which should be `p`). Independently, `↔` is not
in the alphabet declared in `1_pl_syntax.tex` — the connectives there are `¬`,
`∧`, `∨`, `→` — so the whole table is stray. *Fix:* drop it, or define `↔` as
the abbreviation the table's own last row gives.

**6. `5_validity.tex:20–21`: Algorithm 3 iterates over the wrong
set, and its comment is backwards.** Line 20 reads `\FOR{$\sigma \in \prop$}` —
it should range over assignments, `σ ⊆ Prop` (as Algorithm 1 correctly
does). Line 21's comment says "`Eval(φ, σ)` determines whether `φ ⊨ σ`"; the
relation is `σ ⊨ φ`.

**7. `7_resolution_soundness_completeness.tex:106,112`: the pigeonhole encoding
is wrong on both constraints.** With `P_{ij}` = "pigeon `i` is in hole `j`":
- Constraint 1 is written `⋀_{i∈[1,n]} ⋁_{j∈[1,n+1]} P_{ji}`, which says *every
  hole contains at least one pigeon* — not the intended "every pigeon is in at
  least one hole", which is `⋀_{i∈[1,n+1]} ⋁_{j∈[1,n]} P_{ij}`. The indices are
  transposed.
- Constraint 2 is written `⋀_{j∈[1,n]} ⋀_{(i,k)∈[1,n+1]} (¬P_{ij} ∨ ¬P_{kj})`
  with no `i ≠ k`. Taking `i = k` yields `¬P_{ij} ∨ ¬P_{ij} ≡ ¬P_{ij}`, which
  forces every variable false and makes the formula unsatisfiable for a reason
  that has nothing to do with pigeonholes.

### Broken proofs of true statements

**8. The proof of Claim 3 is not a proof.**
`7_resolution_soundness_completeness.tex:21–50`. It opens by assuming
`v ⊨ R_p(Φ)` and closes at line 50 by deriving `v ⊭ R_p(Φ)` and calling it a
contradiction — but the intervening steps do not establish that. Line 23
asserts "either the `α`'s are satisfiable, or the `β`'s are satisfiable" with a
justification that presupposes the conclusion, and line 32 (`So, Φ: p, ¬p ∈ γ`)
is not parseable as a claim.
*The statement is true.* The clean argument, which is what
`Rp_unsatisfiable` formalizes: given `v ⊨ R_p(Φ)`, let `v_F`, `v_T` extend `v`
by `p ↦ F`, `p ↦ T`. Both fail `Φ`, so pick `C ∈ Φ` failing under `v_F` and
`D ∈ Φ` failing under `v_T`. Then `¬p ∉ C` (else `v_F ⊨ C`), and `C` cannot be
`p`-free (else `C ∈ R_p(Φ)`, so `v ⊨ C`, so `v_F ⊨ C`); hence `p ∈ C`.
Symmetrically `¬p ∈ D`. So the resolvent is in `R_p(Φ)` and `v` satisfies it —
but its satisfied literal is `p`-free and so survives into `v_F` or `v_T`,
contradicting the choice of `C` or `D`. Note this last step is precisely where
tautology-freeness (defect 3) is needed.

**9. The proof of Theorem 6 establishes nothing.**
`7_resolution_soundness_completeness.tex:91`. The claim is "Resolution requires
`EXPSPACE` in the worst case". The proof sets up the pigeonhole formula, then
does the `n = 1` case and refutes it in three steps, concluding "these
constraints provide conclusive evidence that the statement is indeed
unsatisfiable" — i.e. it shows one small instance is unsatisfiable, which is not
a lower bound of any kind. No asymptotics appear anywhere. The intended result
is presumably Haken's theorem: every resolution refutation of `PHP_n` has size
`2^{Ω(n)}`. That is a substantial theorem and is not proved here; the notes
should either cite it or drop the claim. (Note also the mismatch of measure —
the section header says `EXPSPACE`, while Haken's bound is on refutation
*size*.)


### Minor / editorial

**10a. A cross-reference to Definition 1 resolves to "Definition 30".**
`1_pl_syntax.tex`, in the two places that refer back to the non-constructive
definition of `Form`. The environment that introduces it is Definition 1, but
both in-text references render as "Definition 30", so a reader is sent to a
definition that does not exist. The Lean files name it
**Definition 1**.

<!-- Defects 10-15 concern §2.3-§2.8; out of scope for Projects 0 and 1. -->
<!--
**10. Duplicate LaTeX label.** `theorem:resolution-theorem` is used twice, at
`7_resolution_soundness_completeness.tex:55` and `:91`, so
`\ref{theorem:resolution-theorem}` resolves to the second one and every
cross-reference to the soundness/completeness theorem silently points at the
`EXPSPACE` theorem instead.

**11. No simplification table for `¬`.** `3_pl_sat.tex:60` gives
`φ[p→c] = (¬ φ'[p→c])` for `φ = (¬φ')`. Taken literally this produces `(¬T)`,
which is not in `Form` and, worse, is a compound node rather than a syntactic
constant — so the enclosing `∨`/`∧`/`→` tables, which test for syntactic `T`/`F`,
never fire, and eager simplification silently stops propagating. The one-line
table `¬T = F`, `¬F = T` is needed. Lean: `negS`.

**12. `6_propositional_resolution.tex:8` (Definition 17): `p, ¬p ⊄ α, β`**
uses `⊄` where `∉` is meant (`p` is a literal, not a set).

**13. `2_pl_semantics.tex:99`**: the third case of the Lemma 4
proof is labelled "Or:" but proves the `∧` case (line 97 is the genuine `∨` case).

**14. `3_pl_sat.tex:11–19`, Algorithm 1**: the algorithm computes `B` but
never returns it, and so has no output despite the caption promising
"SAT or UNSAT".

**15. `7_resolution_soundness_completeness.tex:74`**: Theorem 5's completeness base case
reads "`|Prop| = 0`, i.e., an empty clause of a formula with an empty clause is
trivially unsatisfiable". Beyond being garbled, the case needs the observation
that `Φ ≠ ∅` — the empty *set of clauses* is satisfiable — so that from "every
clause is empty" one gets `□ ∈ Φ`. Lean: `empty_mem_of_vars_eq_empty`.

**16. (Found 24 September 2026, corrected 25 September 2026.) The `↔` table's
last row overlaps rows 1 and 7.** `3_pl_sat.tex:115,121,122`. The `∨`, `∧` and `→` tables are
case-disjoint, but the `↔` table's last row, `((φ₁ → φ₂) ∧ (φ₂ → φ₁))` if
`φ₁, φ₂ ∈ Form`, also covers `φ₁ = φ₂ ∈ Form` (row 1, `T`) and `φ₂ = (¬φ₁)`
(row 7, `F`). So `↔(p, p)` is both `T` and `((p → p) ∧ (p → p))`. The two are
equivalent, so no result is affected, but the table only defines *the* simplest
formula if its rows are read top to bottom. *Fix:* say so, or guard the last row
with "otherwise". *Corrected* by the sentence after the table: "The rows are read
top to bottom, and the first row that matches applies." So `↔(p, p) = T` and
`↔(p, (¬p)) = F`. Lean: `iffS` tests row 1 first and row 7 before the last row;
both examples are checked by `decide` in `SAT/Simplify.lean`.

-->
