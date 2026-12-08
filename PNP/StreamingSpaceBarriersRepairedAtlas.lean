/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StreamingHypothesisRefutationCore
import PNP.StreamingMultiPassMNSWMatchCore
import PNP.StreamingLowerBoundsRepairedSpec
import PNP.GraphStreamingSpaceBarriersAtlas
import PNP.SublinearGraphMomentAndCliqueTheorem

/-!
# Repaired Graph-Streaming & Multi-Pass Space Barriers Synthesis Atlas

This zero-direct-Mathlib synthesis atlas cleanly replaces all five tainted downstream bridges in the
graph-streaming stack (`aksy20_vy11_multipass_bridge`, `multipass_hpc_hidden_perm_tradeoff_synthesis`,
`ack19_stoc_citation_and_pass_contrast`, `kk19_optimal_half_plus_eps_maxcut_lb`, and
`conditional_graph_streaming_tradeoffs_synthesis` / `bridge1_graph_streaming_space_barriers`), unites
the refutation, `MNSW '98` `Ω(k / p²)`, dense layered `DiGraph` `Ω(n²)`, and non-vacuous repaired
specifications from `StreamingHypothesisRefutationCore`, `StreamingMultiPassMNSWMatchCore`, and
`StreamingLowerBoundsRepairedSpec` with `GraphStreamingSpaceBarriersAtlas` and
`SublinearGraphMomentAndCliqueTheorem`, and connects Peano-free to all classical complexity barriers:

1. **Five Repaired Downstream Bridges (`Section 1`):**
   - `aksy20_vy11_multipass_repaired_bridge`: pairs unconditional `VY '11` `p = 1`, `aksy20_refuted_all`,
     `aksy20_k0_vacuous_ambiguous`, `aksy20_repaired_witnesses`, and `AKSY20MultiPassCycleCountingRepaired`.
   - `multipass_hpc_hidden_perm_repaired_synthesis`: pairs unconditional `MNSW '98` `2k ≤ 9*(2p)^2*S`,
     `1`-pass `Ω(n²)` dense layered `DiGraph` (`hiddenPC_onePass_omega_n_sq_lb`), all refutations/vacuities
     of broken hypotheses, and all repaired multi-pass/two-pass conditional specifications (`AKSY '20`,
     `AR '20`, `MultiPassHPC`, `Assadi '22`, `AS '23`).
   - `ack19_stoc_kapralov21_repaired_contrast`: pairs `matching_streaming_barrier_chain`,
     `rs_superlinear_space_scaling`, `kapralov21_vacuous_above_threshold`, `kapralov21_refuted_at_n16`,
     `kapralov21_repaired_witnesses`, and `Kapralov21EdgeArrivalLBRepaired`.
   - `kk19_optimal_half_plus_eps_repaired_bridge`: pairs `half_approx_maxcut_trivial_stream`,
     `kk19IHPStreamingLBHypothesis_iff_of_pos`, `kk19NonemptyHyp_vacuous_of_half_le`,
     `kk19NonemptyHyp_refuted_at_n2`, `kk19_repaired_witnesses`, and `KK19IHPStreamingLBRepaired`.
   - `conditional_graph_streaming_tradeoffs_repaired_synthesis` and
     `sublinear_query_vs_repaired_streaming_bridge`: replace `conditional_graph_streaming_tradeoffs_synthesis`
     and `bridge1_graph_streaming_space_barriers` across `KKS '15`, all seven repaired streaming specs,
     and the `Feige '06` / `Goldreich–Ron '08` / `ERS '20` sublinear query hierarchy.
2. **Unconditional Repaired Streaming Synthesis (`Section 2`, Zero Peano Consistency):**
   Packages every unconditional refutation, vacuity iff, `MNSW '98` `Ω(k / p²)`, `1`-pass `Ω(n²)`
   layered `DiGraph` wall, all seven repaired soundness/exclusion witnesses, `GraphStreamingSpaceBarriersAtlas`,
   and `SublinearGraphMomentAndCliqueTheorem` without any complexity-theory assumption.
3. **Peano-Free Classical Complexity Barriers (`Section 3`):**
   Bridges `unconditional_repaired_streaming_synthesis` cleanly (Peano-free) to:
   - Relativization, Natural Proofs, and Algebrization
     (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`);
   - Indirect Diagonalization Ceiling
     (`PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound`,
     `indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`);
   - Williams's CAPP / Active-Variable Frontier
     (`PNP.EasyWitnessWilliamsBridge.capp_decides_gap_circuitSAT`,
     `williams_faster_sat_implies_circuit_lower_bound`, `active_var_vs_input_arity_frontier`).
4. **Single Isolated Peano-Conditional Grand Capstone (`Section 4`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
   capstone `streaming_repaired_grand_barrier_capstone`. Unrelativized `P vs NP` remains open.

## Citations
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *Journal of Computer and System Sciences*
  **57**(1):37–49, `doi:10.1006/jcss.1998.1577`.
- Sepehr Assadi, Yu Chen, and Sanjeev Khanna (2019), *Polynomial Pass Lower Bounds for Graph
  Streaming Algorithms*, *STOC 2019*, pp. 265–276, `doi:10.1145/3313276.3316361`.
- Michael Kapralov and Dmitry Krachun (2019), *An Optimal Space Lower Bound for Approximating
  MAX-CUT*, *STOC 2019*, pp. 277–288, `doi:10.1145/3313276.3316364`.
- Sepehr Assadi, Gillat Kol, Raghuvansh R. Saxena, and Huacheng Yu (2020), *Multi-Pass Graph
  Streaming Lower Bounds for Cycle Counting, MAX-CUT, Matching Size, and Other Problems*,
  *FOCS 2020*, pp. 354–364, `doi:10.1109/FOCS46700.2020.00041`.
- Sepehr Assadi and Ran Raz (2020), *Near-Quadratic Lower Bounds for Two-Pass Graph Streaming
  Algorithms*, *FOCS 2020*, pp. 342–353, `doi:10.1109/FOCS46700.2020.00040`.
- Michael Kapralov (2021), *Space Lower Bounds for Approximating Maximum Matching in the Edge
  Arrival Model*, *SODA 2021*, pp. 1874–1893, `doi:10.1137/1.9781611976465.112`.
- Sepehr Assadi, S. Cliff Liu, and Robert E. Tarjan (2021), *An Auction Algorithm for Bipartite
  Matching in the Semi-Streaming Model*, *SODA 2021*, pp. 1624–1638,
  `doi:10.1137/1.9781611976496.18`.
- Sepehr Assadi (2022), *A Two-Pass (Conditional) Lower Bound for Semi-Streaming Maximum
  Matching*, *SODA 2022*, pp. 708–742, `doi:10.1137/1.9781611977073.32`.
- Sepehr Assadi and Janani Sundaresan (2023), *Hidden Permutations to the Rescue: Multi-Pass
  Semi-Streaming Lower Bounds for Approximate Matchings*, *FOCS 2023*,
  `doi:10.1109/FOCS57990.2023.00058`.
-/

set_option autoImplicit false

namespace PNP.StreamingSpaceBarriersRepairedAtlas

open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
open PNP.HiddenPointerChasingMultipassLBCore
open PNP.StreamingHypothesisRefutationCore
open PNP.StreamingMultiPassMNSWMatchCore
open PNP.StreamingLowerBoundsRepairedSpec
open PNP.GraphStreamingSpaceBarriersAtlas
open PNP.SublinearGraphMomentAndCliqueTheorem

/-! ## Section 1: Repaired Downstream Bridges Replacing All Five Tainted Anchors -/

/-- **Repaired Bridge 1 — Clean Replacement of `aksy20_vy11_multipass_bridge`:**
Pairs the unconditional `p = 1` `VY '11` `Gap-Cycle-Counting` lower bound, strict `passDoublingExp`
halving/collapse, formal refutation (`aksy20_refuted_all`) and `k = 0` ambiguity of the untouched
hypothesis, `aksy20_repaired_witnesses`, and the sound repaired `AKSY20MultiPassCycleCountingRepaired`. -/
theorem aksy20_vy11_multipass_repaired_bridge {c d α₀ : ℝ}
    (hAKSY : AKSY20MultiPassCycleCountingRepaired c d α₀) :
    (∀ (n t k S : ℕ) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    (∀ c' d' : ℝ, ¬ AKSY20MultiPassCycleCountingHypothesis c' d') ∧
    (type_of% aksy20_repaired_witnesses) ∧
    (∀ p : ℕ, 1 ≤ p → 2 * passDoublingExp (p + 1) < passDoublingExp p) ∧
    (∀ n p : ℕ, 2 ≤ n → Nat.clog 2 (Nat.clog 2 n + 1) ≤ p →
      (n : ℝ) ^ passDoublingExp p ≤ 2) ∧
    (0 < c ∧ 0 < d ∧ 0 < α₀ ∧ α₀ ≤ 1 ∧
      ∀ (p t k n S : ℕ), 1 ≤ p → ∀ (ht : 3 ≤ t), 0 < k → 2 ^ (2 * p) < t →
        128 * t * k ≤ n → α₀ * (n : ℝ) ≤ ((t * k : ℕ) : ℝ) →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (GCCVert n)) Bool S),
        (∀ (x : Fin n → Bool) (y : BHHInput n t k) (b : Bool) (es : List (Sym2 (GCCVert n))),
          BHHPromise x y b → es.Perm (gccAliceEdges x ++ gccBobEdges (by omega) y) →
          1 - (1 / 3 : ℝ) ≤ A.successProb p es b) →
        (n : ℝ) ^ (1 - 1 / (t : ℝ) ^ (c / (p : ℝ))) / (p : ℝ) ^ d ≤ (S : ℝ)) :=
  ⟨fun n t k S ht hk A hA => vy11_gap_cycle_counting_streaming_lb n t k S ht hk A hA,
   aksy20_refuted_all,
   aksy20_repaired_witnesses,
   fun _ hp => passDoublingExp_halving_lt hp,
   fun _ _ hn hp => passDoublingExp_loglog_collapse hn hp,
   hAKSY⟩

/-- **Repaired Bridge 2 — Clean Replacement of `multipass_hpc_hidden_perm_tradeoff_synthesis`:**
Unites:
1. Sparse `O(log((r+1)n))` `r`-pass reachability vs. `1`-pass `Ω(n)` index reachability vs.
   `1`-pass `Ω(n²)` dense layered `DiGraph` reachability (`hiddenPC_onePass_omega_n_sq_lb`, ruling
   out `O(p n log n)` space via `hiddenPC_onePass_beats_nlogn_impossible`);
2. Unconditional `MNSW '98` `2k ≤ 9 * (2p)^2 * S` pointer-chasing lower bound and dichotomy
   (`mnsw98_multipass_pointer_chasing_bob_first_lb`, `mnsw98_order_sensitive_vs_round_ub_separation`);
3. Refutations and vacuity equivalences of the broken multi-pass interfaces (`MultiPassHPC`,
   `TargetLiftedMultiPassHPCHyp`, `Assadi22`, `AssadiRaz20`, `AssadiSundaresan23` vs `ALT '21`);
4. All repaired multi-pass / two-pass conditional lower bounds (`AKSY '20`, `AR '20`, `MultiPassHPC`,
   `Assadi '22`, and `AS '23`) and their explicit soundness/exclusion witnesses. -/
theorem multipass_hpc_hidden_perm_repaired_synthesis {c d α₀ cH α₂ αAS βAS δ : ℝ}
    (hAKSY : AKSY20MultiPassCycleCountingRepaired c d α₀)
    (hAR : AssadiRaz20TwoPassReachabilityRepaired δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hHPC : MultiPassHPCSpaceExponentRepaired cH)
    (hA22 : Assadi22TwoPassMatchingLBRepaired α₂) (hα20 : 0 < α₂) (hα2lt : α₂ < Real.sqrt 2 - 1)
    (hAS23 : AssadiSundaresan23HiddenPermLBRepaired αAS βAS)
    (hαAS0 : 0 < αAS) (hαAS2 : αAS ≤ 1 / 2) (hβ0 : 0 < βAS) (hβ1 : βAS < 1) :
    (∀ (r n : ℕ) (hn : 0 < n) (target : Fin n) (P : PCInstance r n),
      ((pcStreamAlgo r n hn target).evalPasses r (pcEdgeStream P) = true ↔
        pcChase P r ⟨0, hn⟩ = target)) ∧
    (type_of% @onePass_reachability_omega_n_lb) ∧
    (type_of% @hiddenPC_onePass_omega_n_sq_lb) ∧
    (type_of% hiddenPC_onePass_beats_nlogn_impossible) ∧
    (type_of% @mnsw98_multipass_pointer_chasing_bob_first_lb) ∧
    (type_of% mnsw98_order_sensitive_vs_round_ub_separation) ∧
    ((∀ c' : ℝ, MultiPassHPCSpaceExponentHypothesis c' ↔ 0 < c') ∧
      (∀ c' : ℝ, ¬ TargetLiftedMultiPassHPCHyp c') ∧
      (∀ {α' : ℝ}, 1 / 2 ≤ α' → ¬ Assadi22TwoPassMatchingLBHypothesis α') ∧
      (∀ {δ' : ℝ}, 0 < δ' → δ' < 1 → ¬ AssadiRaz20TwoPassReachabilityHypothesis δ') ∧
      (∀ {δ' : ℝ}, 0 < δ' → δ' < 1 → ¬ AssadiRaz20DistinctSTUndirHyp δ')) ∧
    (0 < c ∧ 0 < d ∧ 0 < α₀ ∧ α₀ ≤ 1) ∧
    (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N S : ℕ) (s t : Fin N), N₀ ≤ N → s ≠ t →
      ∀ (A : RandMultiPassStreamAlgo (Fin N × Fin N) Bool S),
      (∀ (G : DiGraph (Fin N)) (es : List (Fin N × Fin N)), es.Perm G.edges.toList →
        ∀ (reach : Bool), (reach = true ↔ DiReachable G s t) →
          1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach) →
      (N : ℝ) ^ (2 - δ) ≤ (S : ℝ)) ∧
    (0 < cH ∧
      ∀ (p n S : ℕ) (hn : 16 ≤ n), 1 ≤ p → ∀ (target : Fin n),
        ∀ (A : RandMultiPassStreamAlgo (PCVert (p + 1) n × PCVert (p + 1) n) Bool S),
        (∀ (G : DiGraph (PCVert (p + 1) n)) (es : List (PCVert (p + 1) n × PCVert (p + 1) n)),
          IsLayeredDiGraph G → es.Perm G.edges.toList →
          ∀ (reach : Bool),
            (reach = true ↔ DiReachable G (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨p + 1, by omega⟩, target)) →
            1 - (1 / 3 : ℝ) ≤ A.successProb p es reach) →
        (n : ℝ) ^ (1 + cH * passDoublingExp (p + 1)) ≤ (S : ℝ)) ∧
    (∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ (n S : ℕ), n₀ ≤ n →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) (Finset (Sym2 (Fin (2 * n)))) S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        G.edges.Nonempty → es.Perm G.edges.toList →
        (∑ r, if (IsMatching ((A.algo r).evalPasses 2 es) ∧
            (A.algo r).evalPasses 2 es ⊆ G.edges ∧
            (1 - α₂) * (maxMatchingSize G : ℝ) ≤ (((A.algo r).evalPasses 2 es).card : ℝ))
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + α₂) ≤ (S : ℝ)) ∧
    (∃ c₀ ε₀ : ℝ, 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ < 1 / 4 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ (C k : ℕ), ∃ n₀ : ℕ, ∀ (n p S : ℕ), n₀ ≤ n → 1 ≤ p →
        (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k →
        HasRSFamily n αAS βAS →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
        (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
          G.edges.Nonempty → es.Perm G.edges.toList →
          (∑ r, if ((1 - ε) * (maxMatchingSize G : ℝ) ≤
              ((A.algo r).evalPasses p es : ℝ) ∧
              ((A.algo r).evalPasses p es : ℝ) ≤ maxMatchingSize G)
            then A.μ r else 0) ≥ 2 / 3) →
        c₀ * (Real.log (1 / ε) / Real.log (1 / (αAS * βAS))) ≤ (p : ℝ)) :=
  ⟨fun _ _ hn target P => (pcStreamAlgo_correct hn target P).1,
   @onePass_reachability_omega_n_lb,
   @hiddenPC_onePass_omega_n_sq_lb,
   hiddenPC_onePass_beats_nlogn_impossible,
   @mnsw98_multipass_pointer_chasing_bob_first_lb,
   mnsw98_order_sensitive_vs_round_ub_separation,
   ⟨multiPassHPCSpaceExponentHypothesis_iff, targetLiftedMultiPassHPC_refuted,
    fun h => assadi22_refuted_of_half_le h,
    fun h0 h1 => assadiRaz20_refuted_trivial_s_eq_t h0 h1,
    fun h0 h1 => assadiRaz20_distinct_st_undir_refuted h0 h1⟩,
   ⟨hAKSY.1, hAKSY.2.1, hAKSY.2.2.1, hAKSY.2.2.2.1⟩,
   hAR hδ0 hδ1,
   hHPC,
   hA22 hα20 hα2lt,
   hAS23 hαAS0 hαAS2 hβ0 hβ1⟩

/-- **Repaired Bridge 3 — Clean Replacement of `ack19_stoc_citation_and_pass_contrast`:**
Pairs the strict matching barrier chain (`1/2 < 1/(1 + ln 2) < 1 - 1/e < 2/3`),
`rs_superlinear_space_scaling`, the vacuity/bitmap refutations of untouched
`Kapralov21EdgeArrivalLBHypothesis`, `kapralov21_repaired_witnesses`, and the repaired
`Kapralov21EdgeArrivalLBRepaired ε` bound (`0 < ε < 1 - 1/(1 + ln 2)`, `∃ c n₀`). -/
theorem ack19_stoc_kapralov21_repaired_contrast {ε : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < 1 - 1 / (1 + Real.log 2))
    (hKap : Kapralov21EdgeArrivalLBRepaired ε) :
    (1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
    1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
    1 - Real.exp (-1) < 2 / 3 ∧
    (type_of% @rs_superlinear_space_scaling) ∧
    (∀ {ε' : ℝ}, 1 - 1 / (1 + Real.log 2) < ε' → ∀ c : ℝ,
      Kapralov21EdgeArrivalLBHypothesis ε' c ↔ 0 < c) ∧
    (∀ {ε' c' : ℝ}, 0 < ε' → ε' ≤ 1 - 1 / (1 + Real.log 2) → 2 ≤ c' →
      ¬ Kapralov21EdgeArrivalLBHypothesis ε' c') ∧
    (type_of% kapralov21_repaired_witnesses) ∧
    (∃ c : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 16 ≤ n₀ ∧
      ∀ (n S : ℕ), n₀ ≤ n → ∀ (A : RandOnePassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        G.IsBipartite → G.edges.Nonempty → es.Perm G.edges.toList →
        (∑ r, if ((1 / (1 + Real.log 2) + ε) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).eval es : ℝ) ∧ ((A.algo r).eval es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ (S : ℝ)) :=
  ⟨matching_streaming_barrier_chain.1, matching_streaming_barrier_chain.2.1,
   matching_streaming_barrier_chain.2.2,
   @rs_superlinear_space_scaling,
   fun h => kapralov21_vacuous_above_threshold h,
   fun h1 h2 h3 => kapralov21_refuted_at_n16 h1 h2 h3,
   kapralov21_repaired_witnesses,
   hKap hε0 hε_lt⟩

/-- **Repaired Bridge 4 — Clean Replacement of `kk19_optimal_half_plus_eps_maxcut_lb`:**
Pairs the `O(log m)` `1/2`-approximation `MAX-CUT` streaming algorithm
(`half_approx_maxcut_trivial_stream`), the vacuity equivalence of untouched
`KK19IHPStreamingLBHypothesis` (`G = ∅`), `K₂` vacuity (`ε ≥ 1/2`) and `n = 2` bitmap refutation
(`c₀ > 3`) of `KK19NonemptyHyp`, explicit YES/NO non-vacuity witnesses (`kk19_repaired_witnesses`),
and the sound repaired `KK19IHPStreamingLBRepaired ε` bound (`0 < ε < 1/2`, `∃ c₀ n₀`). -/
theorem kk19_optimal_half_plus_eps_repaired_bridge {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hKK : KK19IHPStreamingLBRepaired ε) :
    (∀ (n mBound : ℕ) (es : List (Sym2 (KKS2Vert n))), es.length ≤ mBound →
      ∀ (G : UndirGraph (KKS2Vert n)), G.edges.card = es.length →
      let out := (edgeCounterHalfCutAlgo (KKS2Vert n) mBound).eval es
      2 * out + 1 ≥ G.edges.card ∧ out ≤ G.maxCut) ∧
    (∀ {ε' : ℝ}, 0 < ε' → ∀ c₀ : ℝ, KK19IHPStreamingLBHypothesis ε' c₀ ↔ 0 < c₀) ∧
    (∀ {ε' : ℝ}, 1 / 2 ≤ ε' → ∀ c₀ : ℝ, KK19NonemptyHyp ε' c₀ ↔ 0 < c₀) ∧
    (∀ {ε' c₀ : ℝ}, 0 < ε' → ε' < 1 / 2 → 3 < c₀ → ¬ KK19NonemptyHyp ε' c₀) ∧
    ((∃ (G_yes : UndirGraph (KKS2Vert 1)), G_yes.edges.Nonempty ∧ G_yes.IsBipartite) ∧
      (∃ (m : ℕ) (G_no : UndirGraph (KKS2Vert m)), 1 ≤ m ∧ G_no.edges.Nonempty ∧
        (G_no.maxCut : ℝ) ≤ (1 / 2 + ε) * G_no.edges.card)) ∧
    (∃ c₀ : ℝ, ∃ n₀ : ℕ, 0 < c₀ ∧ 1 ≤ n₀ ∧
      ∀ (n S : ℕ) (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S),
      (∀ (G : UndirGraph (KKS2Vert n)) (es : List (Sym2 (KKS2Vert n))),
        G.edges.Nonempty → es.Perm G.edges.toList →
        (G.IsBipartite → 2 / 3 ≤ A.successProb es true) ∧
        ((G.maxCut : ℝ) ≤ (1 / 2 + ε) * G.edges.card → 2 / 3 ≤ A.successProb es false)) →
      c₀ * (n : ℝ) ≤ (S : ℝ)) :=
  ⟨fun _n mBound es hes G hG => half_approx_maxcut_trivial_stream mBound es hes G hG,
   fun h => kk19IHPStreamingLBHypothesis_iff_of_pos h,
   fun h => kk19NonemptyHyp_vacuous_of_half_le h,
   fun h1 h2 h3 => kk19NonemptyHyp_refuted_at_n2 h1 h2 h3,
   kk19_repaired_witnesses hε0 hε2,
   hKK hε0 hε2⟩

/-- **Repaired Bridge 5a — Clean Replacement of `conditional_graph_streaming_tradeoffs_synthesis`:**
Combines the unconditional `KKS '15` `Ω(√n)` `MAX-CUT` lower bound with ALL SEVEN repaired
conditional streaming lower-bound specifications (`KK '19`, `Kapralov '21` vs. `ACK '19`, `AKSY '20`,
`Assadi–Raz '20`, `MultiPassHPC`, `Assadi '22`, and `Assadi–Sundaresan '23`). -/
theorem conditional_graph_streaming_tradeoffs_repaired_synthesis
    {εKK εKap cA dA α₀ δ cH α₂ αAS βAS : ℝ}
    (hεKK0 : 0 < εKK) (hεKK2 : εKK < 1 / 2) (hKK : KK19IHPStreamingLBRepaired εKK)
    (hεKap0 : 0 < εKap) (hεKap_lt : εKap < 1 - 1 / (1 + Real.log 2))
    (hKap : Kapralov21EdgeArrivalLBRepaired εKap)
    (hAKSY : AKSY20MultiPassCycleCountingRepaired cA dA α₀)
    (hAR : AssadiRaz20TwoPassReachabilityRepaired δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hHPC : MultiPassHPCSpaceExponentRepaired cH)
    (hA22 : Assadi22TwoPassMatchingLBRepaired α₂) (hα20 : 0 < α₂) (hα2lt : α₂ < Real.sqrt 2 - 1)
    (hAS23 : AssadiSundaresan23HiddenPermLBRepaired αAS βAS)
    (hαAS0 : 0 < αAS) (hαAS2 : αAS ≤ 1 / 2) (hβ0 : 0 < βAS) (hβ1 : βAS < 1) :
    (∀ {n k S : ℕ}, 64 * k ≤ n →
      ∀ (expGraph : (Fin n → Bool) → UndirGraph (KKS2Vert n)),
      (∀ x, IsBipartiteCutExpander (expGraph x) (balancedCut x) 2) →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S)
        (streamA : (Fin n → Bool) → List (Sym2 (KKS2Vert n)))
        (streamB : BHMInput n k → List (Sym2 (KKS2Vert n))),
      A.SolvesTwoParty streamA streamB
        (fun x y b => b = false ∧
          (expGraph x).cutSize (balancedCut x) +
              (kksBobGraph ⟨Hypermatching.ofMatching y.M, y.w⟩).cutSize (balancedCut x) ≥
            (expGraph x).edges.card + 2 * k ∨
          b = true ∧ ∀ C,
            (expGraph x).cutSize C +
              (kksBobGraph ⟨Hypermatching.ofMatching y.M, y.w⟩).cutSize C ≤
                (expGraph x).edges.card) (1 / 3) →
      n < 128 * (S + 3) ^ 2 + 256) ∧
    (∃ c₀ : ℝ, ∃ n₀ : ℕ, 0 < c₀ ∧ 1 ≤ n₀ ∧
      ∀ (n S : ℕ) (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S),
      (∀ (G : UndirGraph (KKS2Vert n)) (es : List (Sym2 (KKS2Vert n))),
        G.edges.Nonempty → es.Perm G.edges.toList →
        (G.IsBipartite → 2 / 3 ≤ A.successProb es true) ∧
        ((G.maxCut : ℝ) ≤ (1 / 2 + εKK) * G.edges.card → 2 / 3 ≤ A.successProb es false)) →
      c₀ * (n : ℝ) ≤ (S : ℝ)) ∧
    (∃ cK : ℝ, ∃ n₀ : ℕ, 0 < cK ∧ 16 ≤ n₀ ∧
      ∀ (n S : ℕ), n₀ ≤ n → ∀ (A : RandOnePassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        G.IsBipartite → G.edges.Nonempty → es.Perm G.edges.toList →
        (∑ r, if ((1 / (1 + Real.log 2) + εKap) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).eval es : ℝ) ∧ ((A.algo r).eval es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + cK / Real.log (Real.log n)) ≤ (S : ℝ)) ∧
    (0 < cA ∧ 0 < dA ∧ 0 < α₀ ∧ α₀ ≤ 1 ∧
      ∀ (p t k n S : ℕ), 1 ≤ p → ∀ (ht : 3 ≤ t), 0 < k → 2 ^ (2 * p) < t →
        128 * t * k ≤ n → α₀ * (n : ℝ) ≤ ((t * k : ℕ) : ℝ) →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (GCCVert n)) Bool S),
        (∀ (x : Fin n → Bool) (y : BHHInput n t k) (b : Bool) (es : List (Sym2 (GCCVert n))),
          BHHPromise x y b → es.Perm (gccAliceEdges x ++ gccBobEdges (by omega) y) →
          1 - (1 / 3 : ℝ) ≤ A.successProb p es b) →
        (n : ℝ) ^ (1 - 1 / (t : ℝ) ^ (cA / (p : ℝ))) / (p : ℝ) ^ dA ≤ (S : ℝ)) ∧
    (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N S : ℕ) (s t : Fin N), N₀ ≤ N → s ≠ t →
      ∀ (A : RandMultiPassStreamAlgo (Fin N × Fin N) Bool S),
      (∀ (G : DiGraph (Fin N)) (es : List (Fin N × Fin N)), es.Perm G.edges.toList →
        ∀ (reach : Bool), (reach = true ↔ DiReachable G s t) →
          1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach) →
      (N : ℝ) ^ (2 - δ) ≤ (S : ℝ)) ∧
    (0 < cH ∧
      ∀ (p n S : ℕ) (hn : 16 ≤ n), 1 ≤ p → ∀ (target : Fin n),
        ∀ (A : RandMultiPassStreamAlgo (PCVert (p + 1) n × PCVert (p + 1) n) Bool S),
        (∀ (G : DiGraph (PCVert (p + 1) n)) (es : List (PCVert (p + 1) n × PCVert (p + 1) n)),
          IsLayeredDiGraph G → es.Perm G.edges.toList →
          ∀ (reach : Bool),
            (reach = true ↔ DiReachable G (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨p + 1, by omega⟩, target)) →
            1 - (1 / 3 : ℝ) ≤ A.successProb p es reach) →
        (n : ℝ) ^ (1 + cH * passDoublingExp (p + 1)) ≤ (S : ℝ)) ∧
    (∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ (n S : ℕ), n₀ ≤ n →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) (Finset (Sym2 (Fin (2 * n)))) S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        G.edges.Nonempty → es.Perm G.edges.toList →
        (∑ r, if (IsMatching ((A.algo r).evalPasses 2 es) ∧
            (A.algo r).evalPasses 2 es ⊆ G.edges ∧
            (1 - α₂) * (maxMatchingSize G : ℝ) ≤ (((A.algo r).evalPasses 2 es).card : ℝ))
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + α₂) ≤ (S : ℝ)) ∧
    (∃ c₀ ε₀ : ℝ, 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ < 1 / 4 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ (C k : ℕ), ∃ n₀ : ℕ, ∀ (n p S : ℕ), n₀ ≤ n → 1 ≤ p →
        (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k →
        HasRSFamily n αAS βAS →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
        (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
          G.edges.Nonempty → es.Perm G.edges.toList →
          (∑ r, if ((1 - ε) * (maxMatchingSize G : ℝ) ≤
              ((A.algo r).evalPasses p es : ℝ) ∧
              ((A.algo r).evalPasses p es : ℝ) ≤ maxMatchingSize G)
            then A.μ r else 0) ≥ 2 / 3) →
        c₀ * (Real.log (1 / ε) / Real.log (1 / (αAS * βAS))) ≤ (p : ℝ)) :=
  ⟨fun hk expGraph hexp A sA sB hsol =>
     kks15_maxcut_sqrt_streaming_lb hk expGraph hexp A sA sB hsol,
   hKK hεKK0 hεKK2,
   hKap hεKap0 hεKap_lt,
   hAKSY,
   hAR hδ0 hδ1,
   hHPC,
   hA22 hα20 hα2lt,
   hAS23 hαAS0 hαAS2 hβ0 hβ1⟩

/-! ## Section 2: Unconditional Repaired Streaming & Sublinear-Query Synthesis -/

/-- **Unconditional Repaired Streaming Space-Barriers Synthesis (Zero Peano Consistency):**
Unites unconditionally (with zero conditional hypotheses and zero Peano consistency):
1. All formal refutations and vacuity equivalences (`StreamingHypothesisRefutationCore`);
2. `MNSW '98` `2k ≤ 9 * (2p)^2 * S` and `1`-pass `Ω(n²)` dense layered `DiGraph` lower bounds
   (`StreamingMultiPassMNSWMatchCore`);
3. All seven soundness, disjointness, and refuter-exclusion witnesses (`StreamingLowerBoundsRepairedSpec`);
4. The full unconditional graph-streaming atlas, information-theoretic engines, `GkstMatchingCut`
   falsifier bridge, and choice-free `decide` witnesses (`GraphStreamingSpaceBarriersAtlas`);
5. The four-module sublinear graph average-degree, star-moment, and clique-counting synthesis
   (`SublinearGraphMomentAndCliqueTheorem`). -/
theorem unconditional_repaired_streaming_synthesis :
    (type_of% multiPassHPCSpaceExponentHypothesis_iff) ∧
    (type_of% targetLiftedMultiPassHPC_refuted) ∧
    (type_of% kk19IHPStreamingLBHypothesis_iff) ∧
    (type_of% @kk19NonemptyHyp_vacuous_of_half_le) ∧
    (type_of% @kk19NonemptyHyp_refuted_at_n2) ∧
    (type_of% @assadi22_refuted_of_half_le) ∧
    (type_of% @assadiRaz20_refuted_trivial_s_eq_t) ∧
    (type_of% @assadiRaz20_distinct_st_undir_refuted) ∧
    (type_of% aksy20_refuted_all) ∧
    (type_of% @kapralov21_vacuous_above_threshold) ∧
    (type_of% @kapralov21_refuted_at_n16) ∧
    (type_of% @assadiSundaresan23_alt21_divergence_witness) ∧
    (type_of% @mnsw98_multipass_pointer_chasing_bob_first_lb) ∧
    (type_of% mnsw98_order_sensitive_vs_round_ub_separation) ∧
    (type_of% @hiddenPC_onePass_omega_n_sq_lb) ∧
    (type_of% hiddenPC_onePass_beats_nlogn_impossible) ∧
    (type_of% aksy20_repaired_witnesses) ∧
    (type_of% assadiRaz20_repaired_witnesses) ∧
    (type_of% multiPassHPC_repaired_witnesses) ∧
    (type_of% assadiSundaresan23_repaired_witnesses) ∧
    (type_of% assadi22_repaired_witnesses) ∧
    (type_of% kapralov21_repaired_witnesses) ∧
    (type_of% @kk19_repaired_witnesses) ∧
    (type_of% unconditional_graph_streaming_space_barriers_atlas) ∧
    (type_of% streaming_info_theoretic_engines_atlas) ∧
    (type_of% gkst_f2_cut_falsifier_vs_rs_bridge) ∧
    (type_of% graph_streaming_choice_free_witness_atlas) ∧
    (type_of% sublinear_graph_moment_and_clique_theorem) :=
  ⟨multiPassHPCSpaceExponentHypothesis_iff,
   targetLiftedMultiPassHPC_refuted,
   kk19IHPStreamingLBHypothesis_iff,
   @kk19NonemptyHyp_vacuous_of_half_le,
   @kk19NonemptyHyp_refuted_at_n2,
   @assadi22_refuted_of_half_le,
   @assadiRaz20_refuted_trivial_s_eq_t,
   @assadiRaz20_distinct_st_undir_refuted,
   aksy20_refuted_all,
   @kapralov21_vacuous_above_threshold,
   @kapralov21_refuted_at_n16,
   @assadiSundaresan23_alt21_divergence_witness,
   @mnsw98_multipass_pointer_chasing_bob_first_lb,
   mnsw98_order_sensitive_vs_round_ub_separation,
   @hiddenPC_onePass_omega_n_sq_lb,
   hiddenPC_onePass_beats_nlogn_impossible,
   aksy20_repaired_witnesses,
   assadiRaz20_repaired_witnesses,
   multiPassHPC_repaired_witnesses,
   assadiSundaresan23_repaired_witnesses,
   assadi22_repaired_witnesses,
   kapralov21_repaired_witnesses,
   @kk19_repaired_witnesses,
   unconditional_graph_streaming_space_barriers_atlas,
   streaming_info_theoretic_engines_atlas,
   gkst_f2_cut_falsifier_vs_rs_bridge,
   graph_streaming_choice_free_witness_atlas,
   sublinear_graph_moment_and_clique_theorem⟩

/-- **Repaired Bridge 5b — Clean Replacement of `bridge1_graph_streaming_space_barriers`:**
Pairs the unconditional repaired streaming synthesis and repaired conditional streaming synthesis
with the `Feige '06` (`2 - o(1)`), `Goldreich–Ron '08` (`1 + ε`), and `ERS '20` sublinear query
thresholds from `PNP.SublinearGraphMomentAndCliqueTheorem`. -/
theorem sublinear_query_vs_repaired_streaming_bridge :
    (type_of% unconditional_repaired_streaming_synthesis) ∧
    (type_of% @conditional_graph_streaming_tradeoffs_repaired_synthesis) ∧
    (type_of% @PNP.Feige06GR08SublinearDegreeChasmCore.feige06_two_minus_o1_degree_only_lower_bound) ∧
    (type_of% @PNP.Feige06GR08SublinearDegreeChasmCore.gr08_one_plus_eps_collapse) ∧
    (type_of% @PNP.ELRS17ERS20SublinearCliqueCountCore.ers20_oriented_estimator_second_moment_bound) :=
  ⟨unconditional_repaired_streaming_synthesis,
   @conditional_graph_streaming_tradeoffs_repaired_synthesis,
   @PNP.Feige06GR08SublinearDegreeChasmCore.feige06_two_minus_o1_degree_only_lower_bound,
   @PNP.Feige06GR08SublinearDegreeChasmCore.gr08_one_plus_eps_collapse,
   @PNP.ELRS17ERS20SublinearCliqueCountCore.ers20_oriented_estimator_second_moment_bound⟩

/-! ## Section 3: Peano-Free Bridge to All Four Classical Complexity Barriers -/

/-- **Peano-Free Classical Complexity Barriers & Streaming Synthesis Bridge
(`peano_free_complexity_barriers_streaming_bridge`):**
Connects `unconditional_repaired_streaming_synthesis` cleanly—with ZERO
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` hypothesis—to all four classical
complexity barriers:
1. **Relativization, Natural Proofs, and Algebrization:**
   `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. **Indirect Diagonalization Ceiling:**
   `PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound`,
   `PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier`, and
   `PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model`;
3. **Williams's CAPP & Active-Variable Frontier:**
   `PNP.EasyWitnessWilliamsBridge.capp_decides_gap_circuitSAT`,
   `PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound`, and
   `PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier`. -/
theorem peano_free_complexity_barriers_streaming_bridge :
    (type_of% unconditional_repaired_streaming_synthesis) ∧
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound) ∧
    (type_of% PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (type_of% PNP.EasyWitnessWilliamsBridge.capp_decides_gap_circuitSAT) ∧
    (type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound) ∧
    (type_of% @PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier) :=
  ⟨unconditional_repaired_streaming_synthesis,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   PNP.EasyWitnessWilliamsBridge.capp_decides_gap_circuitSAT,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier⟩

/-! ## Section 4: Single Isolated Peano-Conditional Grand Capstone -/

/-- **Single Isolated Peano-Conditional Repaired Streaming & Four-Barrier Capstone
(`streaming_repaired_grand_barrier_capstone`):**
The SOLE declaration across the entire four-module repaired streaming suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. Combines:
1. `unconditional_repaired_streaming_synthesis` (refutations, vacuity audits, `MNSW '98`, dense
   layered `DiGraph` `Ω(n²)`, all 7 repaired soundness witnesses, and `SublinearGraphMomentAndCliqueTheorem`);
2. `peano_free_complexity_barriers_streaming_bridge` (Relativization, Natural Proofs, Algebrization,
   Indirect Diagonalization Ceiling, and Williams CAPP / Active-Variable Frontier);
3. `PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone`;
4. `PNP.SublinearGraphMomentAndCliqueTheorem.sublinear_graph_moment_clique_grand_barrier_capstone`.

Scope boundary: unrelativized `P vs NP` remains open and is not claimed. -/
theorem streaming_repaired_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% unconditional_repaired_streaming_synthesis) ∧
    (type_of% peano_free_complexity_barriers_streaming_bridge) ∧
    (type_of% PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone) ∧
    (type_of% PNP.SublinearGraphMomentAndCliqueTheorem.sublinear_graph_moment_clique_grand_barrier_capstone) :=
  ⟨unconditional_repaired_streaming_synthesis,
   peano_free_complexity_barriers_streaming_bridge,
   PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone,
   PNP.SublinearGraphMomentAndCliqueTheorem.sublinear_graph_moment_clique_grand_barrier_capstone⟩

end PNP.StreamingSpaceBarriersRepairedAtlas
