/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IK22UFAComplementTheorem
import PNP.RS59DecisionAndSeparationTheorem
import PNP.GrandBarrierSynthesis

/-!
# Grand Atlas: Indzhev–Kiefer (2022) Unambiguous Finite Automaton Complementation

Top-level synthesis module for Emil Indzhev and Stefan Kiefer, *"On Complementing Unambiguous
Automata and Graphs With Many Cliques and Cocliques"* (*Information Processing Letters* 177,
106270, 2022, `https://doi.org/10.1016/j.ipl.2022.106270`,
`https://arxiv.org/abs/2105.07470`), integrated cleanly without direct `Mathlib` imports against
`PNP.RS59FiniteAutomataCore`, `PNP.RS59DecisionAndSeparationTheorem`, and
`PNP.GrandBarrierSynthesis`.

## Core Modules United Here

1. **Automata Determinization and Graph Reduction (`PNP.IK22UFABackwardAndGraphCore`):**
   - Formalizes `AcceptingRun`, `IsUFA`, `forwardReachDFA` (`Q_f`), `reverseGenNFA`,
     `bwdComplementUFA` (`Q_b`), and `ik22_lemma4_min_fwd_bwd_complement` (`≤ min |Q_f| |Q_b|`).
   - Reduces `|Q_f|, |Q_b|` to cliques and cocliques of `reachGraph N` (`ik22_lemma5_ufa_to_graph`),
     with the exact `|V|`-state converse `converseUFA G` (`ik22_lemma6_graph_to_ufa`).
2. **Extremal Clique–Coclique Bounds (`PNP.IK22CliqueCocliqueProductBound`):**
   - Proves `ps_card_le` (`Lemma 7`: `|P_S| ≤ |S| + 1`), `rs_card_le` (`Lemma 8`:
     `|R_S| ≤ 2|S| + 1`), `cliques_mul_cocliques_le` (`Lemma 9`: `#cliques * #cocliques ≤
     (n + 1) * 2^n`, sharp on `K_n`), and `ik22_theorem10_graph_clique_coclique_bounds`
     (`Theorem 10`, with pure-`Nat` split-graph witness `splitGraph n k`).
3. **UFA Complementation Bounds and Tightness (`PNP.IK22UFAComplementTheorem`):**
   - Proves `ik22_theorem3_ufa_complement_bound` (`Theorem 3`: `m^2 ≤ (n + 1) * 2^n`),
     `ik22_strictly_below_two_pow_n` (`m < 2^n` for `n ≥ 2`),
     `ik22_sub_three_quarters_exp_from_six` (`m^4 < (2^n)^3` for `n ≥ 6`),
     `ik22_prop11_tightness_witness` (`Proposition 11`: `(n + 1) * 2^n ≤ 4 * |Q_f|^2, 4 * |Q_b|^2`),
     and `ik22_zero_state_edge_case` / `ik22_small_n_witnesses`.

## Live Cross-Module Bridges

1. **`PNP.RS59FiniteAutomataCore` & `PNP.RS59DecisionAndSeparationTheorem`:**
   Contrasts general `n`-state NFA-to-DFA `2^n` blowup (`rs59_nfa_to_dfa_exp_separation`,
   `subsetDFA_card`) and `2DFA = 1DFA = NFA` (`rs59_two_way_eq_one_way`) against the
   exponentially tighter `m^2 ≤ (n + 1) * 2^n` (`m < 2^n` for `n ≥ 2`) UFA complementation bound
   (`ik22_vs_rs59_nfa_complement_separation`), while verifying `RS59NFA.dfaToNFA` and
   `RS59NFA.reverseNFA` are automatically UFAs.
2. **`PNP.GrandBarrierSynthesis`:**
   Situates the unconditional UFA state-complexity upper and lower bounds alongside the constructive
   circuit lower-bound panorama and formal complexity barriers (`Relativization`, `Natural Proofs`,
   `Indirect Diagonalization`, and `Meta-Complexity`).
-/

namespace PNP.IK22UFAComplementationAtlas

open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.IK22UFABackwardAndGraphCore
open PNP.IK22CliqueCocliqueProductBound
open PNP.IK22UFAComplementTheorem
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Rabin–Scott Automata Bridge -/

/-- Every `RS59DFA Q α` embeds into an unambiguous `RS59NFA` via `RS59NFA.dfaToNFA` with exact
complement `RS59DFA.complementDFA A`, and `RS59NFA.reverseNFA A` is likewise a UFA recognizing
the reversed language. -/
theorem rs59_dfa_and_reverse_are_ufa {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α) :
    IsUFA (RS59NFA.dfaToNFA A) ∧
      IsUFA (RS59NFA.dfaToNFA (RS59DFA.complementDFA A)) ∧
      IsUFA (RS59NFA.reverseNFA A) ∧
      (∀ w, (RS59NFA.dfaToNFA (RS59DFA.complementDFA A)).accepts w ↔ ¬ A.accepts w) ∧
      (∀ w, (RS59NFA.reverseNFA A).accepts w ↔ A.accepts w.reverse) :=
  ⟨dfaToNFA_isUFA A,
   dfaToNFA_isUFA (RS59DFA.complementDFA A),
   reverseNFA_isUFA A,
   fun w => (RS59NFA.dfaToNFA_accepts (RS59DFA.complementDFA A) w).trans
     (RS59DFA.complementDFA_accepts A w),
   fun w => RS59NFA.reverseNFA_accepts A w⟩

/-- **UFA Complementation vs General `2^n` NFA Blowup (`ik22_vs_rs59_nfa_complement_separation`):**
Unites Rabin–Scott's `2DFA = 1DFA = NFA` equivalence and exact `2^n` NFA-vs-DFA state-complexity
separation (`nthFromEndNFA n`) with Indzhev–Kiefer's UFA complementation theorem:
every `n`-state UFA (`n ≥ 2`) admits an unambiguous complement with strictly fewer than `2^n`
states (`m^2 ≤ (n + 1) * 2^n` and `m < 2^n`, improving to `m^4 < (2^n)^3` for `n ≥ 6`). -/
theorem ik22_vs_rs59_nfa_complement_separation :
    (∀ {α : Type} (L : List α → Prop),
      (RecognizedBy2DFA L ↔ RecognizedBy1DFA L) ∧ (RecognizedBy1DFA L ↔ RecognizedByNFA L)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      Fintype.card (Fin (n + 1)) = n + 1 ∧
      (∀ w, (nthFromEndNFA n).accepts w ↔ nthFromEndLang n w) ∧
      Fintype.card (Finset (Fin (n + 1))) = 2 ^ (n + 1) ∧
      (∀ (Q : Type) [Fintype Q] (A : RS59DFA Q Bool),
        (∀ w, A.accepts w ↔ nthFromEndLang n w) → 2 ^ n ≤ Fintype.card Q)) ∧
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] {N : RS59NFA Q α},
      IsUFA N → 2 ≤ Fintype.card Q →
      ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (U : RS59NFA Q' α),
        IsUFA U ∧ (∀ w, U.accepts w ↔ ¬ N.accepts w) ∧
        (Fintype.card Q') ^ 2 ≤ (Fintype.card Q + 1) * 2 ^ Fintype.card Q ∧
        Fintype.card Q' < 2 ^ Fintype.card Q) := by
  refine ⟨fun L => ⟨(rs59_two_way_eq_one_way L).1, (rs59_two_way_eq_one_way L).2.1⟩,
    fun hn => ?_, fun hU hQ2 => ?_⟩
  · have hrs := rs59_nfa_to_dfa_exp_separation hn
    exact ⟨hrs.1, hrs.2.1, hrs.2.2.2.1, hrs.2.2.2.2⟩
  · obtain ⟨Q', hF', hD', U, hUU, hAcc, hsq⟩ := ik22_theorem3_ufa_complement_bound hU
    exact ⟨Q', hF', hD', U, hUU, hAcc, hsq, ik22_strictly_below_two_pow_n hQ2 hsq⟩

/-! ## Section 2: Master Atlas Package & Capstone Theorem -/

/-- Master theorem package uniting all Indzhev–Kiefer (2022) automata, graph, and
state-complexity results with Rabin–Scott (1959) and the repository's complexity-barrier
synthesis. -/
structure IK22UFAComplementationAtlasPackage : Prop where
  -- Automata reduction and minimum-determinization lemma (Lemmas 4–6).
  lemma4_min_complement : type_of% @ik22_lemma4_min_fwd_bwd_complement
  lemma5_ufa_to_graph : type_of% @ik22_lemma5_ufa_to_graph
  lemma6_graph_to_ufa : type_of% @ik22_lemma6_graph_to_ufa
  -- Graph clique-coclique extremal theory (Lemmas 7–9, Theorem 10).
  lemma7_ps_bound : type_of% @ps_card_le
  lemma8_rs_bound : type_of% @rs_card_le
  lemma9_product_bound : type_of% @cliques_mul_cocliques_le
  lemma9_complete_tightness : type_of% @completeGraph_cliques_mul_cocliques
  theorem10_graph_bounds : type_of% @ik22_theorem10_graph_clique_coclique_bounds
  -- Main UFA complementation theorem, separation thresholds, and Proposition 11 tightness.
  fwd_or_bwd_dichotomy : type_of% @ik22_fwd_or_bwd_bound
  theorem3_ufa_complement : type_of% @ik22_theorem3_ufa_complement_bound
  strict_sub_two_pow : type_of% @ik22_strictly_below_two_pow_n
  sub_three_quarters_from_six : type_of% @ik22_sub_three_quarters_exp_from_six
  prop11_tightness : type_of% @ik22_prop11_tightness_witness
  -- Boundary (`n = 0`) and small-`n` witnesses.
  zero_state_witness : type_of% @ik22_zero_state_edge_case
  small_n_witnesses : type_of% @ik22_small_n_witnesses
  -- Cross-module integrations (`RS59` and `GrandBarrierSynthesis`).
  rs59_dfa_ufa_bridge : type_of% @rs59_dfa_and_reverse_are_ufa
  rs59_nfa_vs_ufa_bridge : type_of% @ik22_vs_rs59_nfa_complement_separation
  barriers_constructive : type_of% @unconditional_constructive_separations_choice_free
  barriers_four_way : type_of% @four_barrier_and_escape_route_synthesis

/-- **Grand Atlas Capstone (`ik22_ufa_complementation_atlas`):**
Every component of `IK22UFAComplementationAtlasPackage` holds unconditionally. -/
theorem ik22_ufa_complementation_atlas : IK22UFAComplementationAtlasPackage where
  lemma4_min_complement := @ik22_lemma4_min_fwd_bwd_complement
  lemma5_ufa_to_graph := @ik22_lemma5_ufa_to_graph
  lemma6_graph_to_ufa := @ik22_lemma6_graph_to_ufa
  lemma7_ps_bound := @ps_card_le
  lemma8_rs_bound := @rs_card_le
  lemma9_product_bound := @cliques_mul_cocliques_le
  lemma9_complete_tightness := @completeGraph_cliques_mul_cocliques
  theorem10_graph_bounds := @ik22_theorem10_graph_clique_coclique_bounds
  fwd_or_bwd_dichotomy := @ik22_fwd_or_bwd_bound
  theorem3_ufa_complement := @ik22_theorem3_ufa_complement_bound
  strict_sub_two_pow := @ik22_strictly_below_two_pow_n
  sub_three_quarters_from_six := @ik22_sub_three_quarters_exp_from_six
  prop11_tightness := @ik22_prop11_tightness_witness
  zero_state_witness := @ik22_zero_state_edge_case
  small_n_witnesses := @ik22_small_n_witnesses
  rs59_dfa_ufa_bridge := @rs59_dfa_and_reverse_are_ufa
  rs59_nfa_vs_ufa_bridge := @ik22_vs_rs59_nfa_complement_separation
  barriers_constructive := @unconditional_constructive_separations_choice_free
  barriers_four_way := @four_barrier_and_escape_route_synthesis

end PNP.IK22UFAComplementationAtlas
