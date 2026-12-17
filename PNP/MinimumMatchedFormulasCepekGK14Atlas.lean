/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CepekGK14ClauseMinimumMatchedTheorem

/-!
# Minimum Matched CNF Formulas Atlas (`Čepek–Gurský–Kučera 2014`)

Zero-Mathlib (`ml = 0`) unification and witness atlas for Ondřej Čepek, Štefan Gurský, and Petr
Kučera, *"On Minimum Representations of Matched Formulas"* (*JAIR* **51**, pp. 707–723, 2014,
`doi:10.1613/jair.4517`), uniting:

1. **Matched CNF Model & Tree-Like Resolution (`PNP.CepekGK14MatchedCNFModelCore`):**
   well-formed CNFs, subsumption and equivalence, prime implicates, irredundant and clause-minimum
   CNFs, bipartite variable-to-clause matchings, and `Lemma 2.1` regular tree-like derivations.
2. **Autarkies, Hall Criterion & Complexity (`PNP.CepekGK14AutarkyAndReductionsCore`):**
   exclusive sets (`Lemma 2.3`, `Theorem 2.4`, `Corollary 2.6`), closure of autarkies under
   resolution (`Lemma 2.8`, `Corollary 2.9`), semantic autarky exchange (`Lemma 2.10`), Hall's
   matched characterization (`Theorem 2.11`), and `coNP`/`Σ₂^P` completeness reductions
   (`Theorems 3.1–3.2`, `Remark 3.3`) together with counterexamples to unguarded hypotheses.
3. **Prime Irredundant & Clause-Minimum Matched Theorems
   (`PNP.CepekGK14ClauseMinimumMatchedTheorem`):**
   shared-leaf pivot avoidance (`Observation 4.1`), bipartite matching exchange (`Lemma 4.2`),
   derived-clause replacement (`Lemma 4.3`), interleaved prime-irredundant reduction
   (`Theorem 4.4`), maximal Hall violator decomposition (`exists_max_hall_violator`),
   unconditional clause-minimum matched theorem (`Theorem 5.1`), and exhaustive kernel verification
   of all `256` truth tables on `3` variables (`exhaustive_3var_matched_min_check`).

## Main Components

- **Section 1:** concrete cross-module witnesses exercising regular tree-like resolution replacement,
  Karp padding reductions, prime/irredundant clause-minimum closure, and `3`-variable truth-table
  classification.
- **Section 2:** typed `Prop` suites bundling the formalization and falsification theorems into the
  master theorem `cepekGK14_minimum_matched_formulas_atlas`.
-/

set_option autoImplicit false

namespace PNP.CepekGK14

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Concrete Cross-Module Integration & Classification Witnesses -/

/-- Two-clause matched `3`-variable CNF `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₂)` used for resolution replacement. -/
def atlasBaseCNF : CNF 3 :=
  [⟨[⟨0, by decide⟩, ⟨1, by decide⟩], []⟩, ⟨[⟨2, by decide⟩], [⟨0, by decide⟩]⟩]

/-- Resolvent `(x₁ ∨ x₂)` obtained from resolving `atlasBaseCNF` on pivot `x₀`. -/
def atlasResolventClause : HClause 3 :=
  ⟨[⟨1, by decide⟩, ⟨2, by decide⟩], []⟩

/-- Regular index-tree derivation witnessing `(x₁ ∨ x₂)` from `atlasBaseCNF`. -/
def atlasResTree : IdxResTree 2 3 :=
  .node ⟨0, by decide⟩ atlasResolventClause (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩)

/-- **Concrete Resolution-Replacement & Minimization Witness:**
exercises regular tree-like derivation validity, `lemma4_3_replace_cnf_matching` (preserving
matchedness under replacing clause `0` by `(x₁ ∨ x₂)`), `isMatchedCNF_sat`,
`theorem4_4_prime_irredundant_matched`, and `theorem5_1_clause_minimum_matched` on
`atlasBaseCNF`. -/
theorem atlas_res_replace_witness :
    atlasBaseCNF.WF ∧ IsMatchedCNF atlasBaseCNF ∧
    atlasResTree.Valid (fun i => atlasBaseCNF[i.val]) ∧
    atlasResTree.IsRegularFrom ([] : List (Fin 3)) ∧
    IsMatchedCNF (atlasBaseCNF.set 0 (atlasResTree.root (fun i => atlasBaseCNF[i.val]))) ∧
    (∃ v : BoolVec 3, atlasBaseCNF.eval v = true) ∧
    (∃ φ' : CNF 3, φ'.WF ∧ cnfEquiv φ' atlasBaseCNF ∧
      IsPrimeCNF (fun v => atlasBaseCNF.eval v) φ' ∧
      IsIrredundantCNF (fun v => atlasBaseCNF.eval v) φ' ∧
      IsMatchedCNF φ' ∧ φ'.length ≤ atlasBaseCNF.length) ∧
    (∀ ψ : CNF 3, IsClauseMinimumCNF (fun v => atlasBaseCNF.eval v) ψ → IsMatchedCNF ψ) := by
  have hwf : atlasBaseCNF.WF := cnfWFB_eq_true_iff.mp (by decide)
  have hm : IsMatchedCNF atlasBaseCNF :=
    ⟨fun i => match i.val with | 0 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩,
      fun i => by revert i; decide, fun i₁ i₂ h => Fin.ext (by revert i₁ i₂ h; decide)⟩
  have hval : atlasResTree.Valid (fun i => atlasBaseCNF[i.val]) := by
    refine ⟨hwf _ (List.getElem_mem _), hwf _ (List.getElem_mem _),
      clauseWFB_eq_true_iff.mp (by decide), Or.inl ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · exact hwf _ (List.getElem_mem _)
    · exact hwf _ (List.getElem_mem _)
    · decide
    · decide
    · decide
  have hreg : atlasResTree.IsRegularFrom ([] : List (Fin 3)) := ⟨by decide, trivial, trivial⟩
  have hrep : IsMatchedCNF (atlasBaseCNF.set 0 (atlasResTree.root (fun i => atlasBaseCNF[i.val]))) :=
    lemma4_3_replace_cnf_matching atlasBaseCNF atlasResTree [] hval hreg (idx₀ := ⟨0, by decide⟩)
      (by decide) hm
  exact ⟨hwf, hm, hval, hreg, hrep, isMatchedCNF_sat hwf hm,
    theorem4_4_prime_irredundant_matched atlasBaseCNF hwf hm,
    fun _ hmin => theorem5_1_clause_minimum_matched hwf hm hmin⟩

/-- Concrete satisfiable `2`-variable CNF `x₀ ∧ (¬x₀ ∨ x₁)` for Karp padding checks. -/
def atlasKarpSourceCNF : CNF 2 :=
  [⟨[⟨0, by decide⟩], []⟩, ⟨[⟨1, by decide⟩], [⟨0, by decide⟩]⟩]

/-- **Concrete Karp Padding Witness (`§3`):**
exercises `matchedPadCNF_WF`, `matchedPadCNF_matched`, `theorem3_1_karp_reduction` (refuting
equivalence with `[disjAllFresh 2 2]` from satisfiability), and `remark3_3_prime_preserves_size`
on `atlasKarpSourceCNF`. -/
theorem atlas_pad_karp_witness :
    atlasKarpSourceCNF.WF ∧ (matchedPadCNF atlasKarpSourceCNF).WF ∧
    IsMatchedCNF (matchedPadCNF atlasKarpSourceCNF) ∧
    (∃ v : BoolVec 2, atlasKarpSourceCNF.eval v = true) ∧
    ¬ cnfEquiv (matchedPadCNF atlasKarpSourceCNF) [disjAllFresh 2 atlasKarpSourceCNF.length] ∧
    (∃ β : CNF 2, β.WF ∧ β.length = (matchedPadCNF atlasKarpSourceCNF).length ∧
      cnfEquiv β atlasKarpSourceCNF) := by
  have hwf : atlasKarpSourceCNF.WF := cnfWFB_eq_true_iff.mp (by decide)
  have hsat : ∃ v : BoolVec 2, atlasKarpSourceCNF.eval v = true := ⟨fun _ => true, by decide⟩
  obtain ⟨hpad_wf, _, hpad_m, _, _, _, hkarp⟩ :=
    theorem3_1_karp_reduction atlasKarpSourceCNF hwf (by decide)
  obtain ⟨_, β, hβwf, hβlen, hβeq⟩ :=
    remark3_3_prime_preserves_size atlasKarpSourceCNF hpad_wf (cnfEquiv_refl _)
  exact ⟨hwf, hpad_wf, hpad_m, hsat, fun h => hkarp.mp h hsat, ⟨β, hβwf, hβlen, hβeq⟩⟩

/-- **Concrete `3`-Variable Truth-Table Classification Witness:**
applies `exhaustive_3var_matched_min_check` to show that the `min_size = 4` mask `22` has no
matched representation whereas satisfiable mask `14` has a matched CNF whose every clause-minimum
representation is matched. -/
theorem atlas_3var_tt_classification_witness :
    (¬ ∃ φ : CNF 3, cnfRep φ (funcOfMask3 ⟨22, by decide⟩) ∧ IsMatchedCNF φ) ∧
    (∃ φ : CNF 3, cnfRep φ (funcOfMask3 ⟨14, by decide⟩) ∧ IsMatchedCNF φ ∧
      ∀ ψ : CNF 3, IsClauseMinimumCNF (funcOfMask3 ⟨14, by decide⟩) ψ → IsMatchedCNF ψ) := by
  obtain ⟨_, _, _, hgood, hbad⟩ := exhaustive_3var_matched_min_check
  exact ⟨hbad ⟨22, by decide⟩ (Or.inr (by decide)), hgood ⟨14, by decide⟩ (by decide) (by decide)⟩

/-! ## Section 2: Unified Paper Suites & Master Atlas -/

/-- Unified suite of core `§2.1` definitions, regular tree-like resolution, and matchedness results
from `CepekGK14MatchedCNFModelCore`. -/
structure CepekGK14MatchedModelSuite : Prop where
  -- Regular tree-like resolution derives a subsuming implicate (Lemma 2.1).
  lem2_1_regTreeRes : type_of% @lemma2_1_regTreeRes_of_implicate
  -- Regular tree-like derivation of a prime implicate (Lemma 2.1).
  lem2_1_prime : type_of% @lemma2_1_prime_implicate
  -- Every well-formed indexed matched CNF is satisfiable.
  matchedICNF_sat : type_of% @isMatchedICNF_sat
  -- Every well-formed matched CNF is satisfiable.
  matchedCNF_sat : type_of% @isMatchedCNF_sat
  -- Sublists preserve IsMatchedCNF.
  matchedCNF_sublist : type_of% @isMatchedCNF_of_sublist
  -- Clause erasure preserves IsMatchedCNF.
  matchedCNF_eraseIdx : type_of% @isMatchedCNF_eraseIdx
  -- Filtering clauses preserves IsMatchedCNF.
  matchedCNF_filter : type_of% @isMatchedCNF_filter

/-- Unified suite of `§§2.2–3` exclusive sets, autarkies, Hall criterion, and hardness
reductions from `CepekGK14AutarkyAndReductionsCore`. -/
structure CepekGK14AutarkyReductionSuite : Prop where
  -- Unions preserve exclusive sets (Lemma 2.3).
  lem2_3_union : type_of% @lemma2_3_union_exclusive
  -- Intersections preserve exclusive sets (Lemma 2.3).
  lem2_3_inter : type_of% @lemma2_3_inter_exclusive
  -- Semantic invariance under exclusive-set substitution (Theorem 2.4).
  thm2_4_equiv_sem : type_of% @theorem2_4_exclusive_equiv_sem
  -- Syntactic CNF equivalence under exclusive-set substitution (Theorem 2.4).
  thm2_4_equiv : type_of% @theorem2_4_exclusive_equiv
  -- Swapping CNF subformulas within I(f) (Corollary 2.6).
  cor2_6_swap : type_of% @corollary2_6_exclusive_swap
  -- Autarky application acts by filtering out satisfied clauses.
  applyCNF_filter : type_of% @applyCNF_eq_filter_of_autarky
  -- Autarky reduction preserves IsMatchedCNF.
  applyCNF_matched : type_of% @isMatchedCNF_applyCNF_of_autarky
  -- Autarkies are closed under resolution (Lemma 2.8).
  lem2_8_autarky_closure : type_of% @lemma2_8_autarky_closure
  -- Autarky invariance transferred via I(f) (Corollary 2.9).
  cor2_9_autarky_rep : type_of% @corollary2_9_autarky_rep
  -- Semantic autarky exchange set is exclusive (Lemma 2.10).
  lem2_10_exclusive : type_of% @lemma2_10_exclusive_set
  -- Unconditional semantic autarky reduction equivalence (Lemma 2.10).
  lem2_10_semantic : type_of% @lemma2_10_autarky_semantic
  -- Equivalent CNFs remain equivalent after applying a shared autarky.
  applyCNF_equiv : type_of% @applyCNF_equiv_of_autarky
  -- Hall's marriage theorem on finite bipartite adjacency predicates (Theorem 2.11).
  thm2_11_hall : type_of% @theorem2_11_hall
  -- Matched ICNF iff Hall's neighborhood condition holds everywhere.
  matchedICNF_hall : type_of% @isMatchedICNF_iff_hall
  -- coNP verifier for non-equivalence of matched CNFs (Theorem 3.1).
  thm3_1_verifier : type_of% @theorem3_1_coNP_verifier
  -- Karp padding reduction for matched CNF inequivalence (Theorem 3.1).
  thm3_1_karp : type_of% @theorem3_1_karp_reduction
  -- Σ₂^P witness verifier for smaller equivalent matched CNFs (Theorem 3.2).
  thm3_2_verifier : type_of% @theorem3_2_sigma2p_verifier
  -- Karp padding reduction for matched CNF minimization (Theorem 3.2).
  thm3_2_karp : type_of% @theorem3_2_karp_reduction
  -- Positive fresh padding variable forced in padded implicates.
  implicate_pad_fresh : type_of% @implicate_matchedPadCNF_pos_fresh
  -- Prime representation preserves minimum size (Remark 3.3).
  rem3_3_prime_size : type_of% @remark3_3_prime_preserves_size

/-- Unified suite of `§4` prime and irredundant matched representation theorems from
`CepekGK14ClauseMinimumMatchedTheorem`. -/
structure CepekGK14PrimeIrredMatchedSuite : Prop where
  -- Shared leaves of a regular resolution node avoid the root pivot (Observation 4.1).
  obs4_1_shared_leaf : type_of% @observation4_1_shared_leaf_avoids_pivot
  -- Partial matching variable-exchange lemma (Lemma 4.2).
  lem4_2_exchange_partial : type_of% @lemma4_2_matching_exchange_partial
  -- Full matching variable-exchange lemma (Lemma 4.2).
  lem4_2_exchange : type_of% @lemma4_2_matching_exchange
  -- Partial leaf-clause replacement preserves matching (Lemma 4.3).
  lem4_3_replace_partial : type_of% @lemma4_3_replace_partial
  -- Full indexed matching preservation under leaf replacement (Lemma 4.3).
  lem4_3_replace_clause : type_of% @lemma4_3_replace_clause_matching
  -- List-CNF replacement preserves IsMatchedCNF (Lemma 4.3).
  lem4_3_replace_cnf : type_of% @lemma4_3_replace_cnf_matching
  -- Prime irredundant matched existence via interleaved elimination (Theorem 4.4).
  thm4_4_prime_irred : type_of% @theorem4_4_prime_irredundant_matched

/-- Unified suite of `§5` clause-minimum matched theorem and `3`-variable classification from
`CepekGK14ClauseMinimumMatchedTheorem`. -/
structure CepekGK14ClauseMinimumSuite : Prop where
  -- Maximal Hall violator yields complement matching into non-neighbors.
  max_hall_violator : type_of% @exists_max_hall_violator
  -- Every clause-minimum representation of a matched function is matched (Theorem 5.1).
  thm5_1_clause_min : type_of% @theorem5_1_clause_minimum_matched
  -- 8-bit truth-table completeness for 3-variable Boolean functions.
  mask3_equiv : type_of% @funcEquiv_funcOfMask3
  -- Exhaustive machine check over all 256 3-variable Boolean functions.
  exhaustive_3var : type_of% @exhaustive_3var_matched_min_check

/-- Unified suite of falsification counterexamples, boundary witnesses, and Section 1 integration
checks across M2–M4. -/
structure CepekGK14FalsificationWitnessSuite : Prop where
  -- Semantic autarky counterexample outside I(f) (Corollary 2.9 boundary).
  ce_cor2_9_non_If : type_of% @cor2_9_non_If_counterexample
  -- Literal equality vs inclusion counterexample (Lemma 2.10 repair witness).
  ce_lem2_10_lit_eq : type_of% @lemma2_10_literal_eq_refutation
  -- Partial assignment non-closure witness.
  witness_partial_nonclosed : type_of% @partial_assign_not_closed_witness
  -- Prime irredundant non-matched witness.
  witness_prime_irred_nonmatched : type_of% @prime_irred_nonmatched_witness
  -- Empty-clause CNF violates IsMatchedCNF (Theorem 3.1 padded basis).
  witness_empty_cnf : type_of% @thm3_1_empty_cnf_refutation
  -- Naive prime replacement redundancy trap (Theorem 4.4 repair witnesses).
  witness_thm4_4_trap : type_of% @theorem4_4_redundancy_trap_witness
  -- Clause-minimum matched CNF outside I(f) (Corollary 2.6 boundary for Theorem 5.1).
  ce_thm5_1_cor26 : type_of% @theorem5_1_cor26_non_If_witness
  -- Concrete resolution-replacement and minimization integration witness.
  witness_atlas_res : type_of% @atlas_res_replace_witness
  -- Concrete Karp padding witness.
  witness_atlas_karp : type_of% @atlas_pad_karp_witness
  -- Concrete 3-variable truth-table classification witness.
  witness_atlas_tt3 : type_of% @atlas_3var_tt_classification_witness

/-- Complete top-level atlas record covering all formalized components of
Čepek–Gurský–Kučera (2014). -/
structure CepekGK14MinimumMatchedAtlas : Prop where
  -- Matched CNF model and regular tree-like resolution (§2.1).
  matchedModel : CepekGK14MatchedModelSuite
  -- Exclusive sets, autarkies, Hall criterion, and hardness reductions (§§2.2–3).
  autarkyReductions : CepekGK14AutarkyReductionSuite
  -- Prime and irredundant matched CNF existence (§4).
  primeIrred : CepekGK14PrimeIrredMatchedSuite
  -- Clause-minimum matched CNF theorem and 3-variable classification (§5).
  clauseMinimum : CepekGK14ClauseMinimumSuite
  -- Falsification, boundary, and cross-module integration witnesses.
  falsificationWitnesses : CepekGK14FalsificationWitnessSuite

/-- **Master Atlas (`Čepek–Gurský–Kučera 2014`):** bundles all zero-Mathlib definitions, theorems,
repairs, and machine-checked finite witnesses across the matched CNF formalization into a single
kernel-checked theorem. -/
theorem cepekGK14_minimum_matched_formulas_atlas : CepekGK14MinimumMatchedAtlas where
  matchedModel :=
    { lem2_1_regTreeRes := @lemma2_1_regTreeRes_of_implicate
      lem2_1_prime := @lemma2_1_prime_implicate
      matchedICNF_sat := @isMatchedICNF_sat
      matchedCNF_sat := @isMatchedCNF_sat
      matchedCNF_sublist := @isMatchedCNF_of_sublist
      matchedCNF_eraseIdx := @isMatchedCNF_eraseIdx
      matchedCNF_filter := @isMatchedCNF_filter }
  autarkyReductions :=
    { lem2_3_union := @lemma2_3_union_exclusive
      lem2_3_inter := @lemma2_3_inter_exclusive
      thm2_4_equiv_sem := @theorem2_4_exclusive_equiv_sem
      thm2_4_equiv := @theorem2_4_exclusive_equiv
      cor2_6_swap := @corollary2_6_exclusive_swap
      applyCNF_filter := @applyCNF_eq_filter_of_autarky
      applyCNF_matched := @isMatchedCNF_applyCNF_of_autarky
      lem2_8_autarky_closure := @lemma2_8_autarky_closure
      cor2_9_autarky_rep := @corollary2_9_autarky_rep
      lem2_10_exclusive := @lemma2_10_exclusive_set
      lem2_10_semantic := @lemma2_10_autarky_semantic
      applyCNF_equiv := @applyCNF_equiv_of_autarky
      thm2_11_hall := @theorem2_11_hall
      matchedICNF_hall := @isMatchedICNF_iff_hall
      thm3_1_verifier := @theorem3_1_coNP_verifier
      thm3_1_karp := @theorem3_1_karp_reduction
      thm3_2_verifier := @theorem3_2_sigma2p_verifier
      thm3_2_karp := @theorem3_2_karp_reduction
      implicate_pad_fresh := @implicate_matchedPadCNF_pos_fresh
      rem3_3_prime_size := @remark3_3_prime_preserves_size }
  primeIrred :=
    { obs4_1_shared_leaf := @observation4_1_shared_leaf_avoids_pivot
      lem4_2_exchange_partial := @lemma4_2_matching_exchange_partial
      lem4_2_exchange := @lemma4_2_matching_exchange
      lem4_3_replace_partial := @lemma4_3_replace_partial
      lem4_3_replace_clause := @lemma4_3_replace_clause_matching
      lem4_3_replace_cnf := @lemma4_3_replace_cnf_matching
      thm4_4_prime_irred := @theorem4_4_prime_irredundant_matched }
  clauseMinimum :=
    { max_hall_violator := @exists_max_hall_violator
      thm5_1_clause_min := @theorem5_1_clause_minimum_matched
      mask3_equiv := @funcEquiv_funcOfMask3
      exhaustive_3var := @exhaustive_3var_matched_min_check }
  falsificationWitnesses :=
    { ce_cor2_9_non_If := @cor2_9_non_If_counterexample
      ce_lem2_10_lit_eq := @lemma2_10_literal_eq_refutation
      witness_partial_nonclosed := @partial_assign_not_closed_witness
      witness_prime_irred_nonmatched := @prime_irred_nonmatched_witness
      witness_empty_cnf := @thm3_1_empty_cnf_refutation
      witness_thm4_4_trap := @theorem4_4_redundancy_trap_witness
      ce_thm5_1_cor26 := @theorem5_1_cor26_non_If_witness
      witness_atlas_res := @atlas_res_replace_witness
      witness_atlas_karp := @atlas_pad_karp_witness
      witness_atlas_tt3 := @atlas_3var_tt_classification_witness }

end PNP.CepekGK14
