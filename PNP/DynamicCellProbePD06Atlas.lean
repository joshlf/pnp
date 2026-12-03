/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD06InformationTransferTreeCore
import PNP.PD06DynamicPartialSumsLBCore
import PNP.PD06LogCellProbeLowerBoundTheorem
import PNP.CommunicationLandscapeGPWAtlas
import PNP.SherstovDiscrepancyAndCommLB
import PNP.RegularResAndROBP
import PNP.NisanZuckermanExtractorCore

/-!
# Dynamic Cell-Probe Logarithmic Lower Bounds Atlas (Pǎtraşcu–Demaine 2006)

This capstone atlas unifies the four-module formalization of Mihai Pǎtraşcu and
Erik D. Demaine (*Logarithmic Lower Bounds in the Cell-Probe Model*, *SIAM J. Comput.*
35(4):932–963, 2006, `doi:10.1137/s0097539705447256`; preliminary *STOC 2004* /
*SODA 2004*) and bridges it to four live complexity-theoretic pillars in `PNP`:

1. **Pillar 1 (`PNP.PD06InformationTransferTreeCore`):**
   - Dynamic cell-probe data structure model `CellProbeDS Op Ans w` over unbounded
     `w`-bit memory `Mem w := ℕ → Fin (2 ^ w)` (100% space-independent), adaptive
     read/write decision trees `ProbeTree`, exact probe traces, and `totalReads` /
     `totalProbes`.
   - Complete binary information transfer tree `T_k` (`TreeNode k`), lowest common
     ancestor uniqueness (`treeNode_lca_unique`), level-disjointness of right subtrees,
     and the fundamental double-counting identity
     `∑ v, |IT(v)| ≤ totalReads ≤ totalProbes` (`pd06_info_transfer_sum_le_reads`,
     `pd06_info_transfer_sum_le_probes`).
   - Address-free read-index encoding (`readIndexEncoding`), exact decoder simulation
     (`simulateOps_readIndexEncoding_eq_answersInR`), and space-independent counting /
     entropy bound `log |S| ≤ q · (w · log 2 + log 4) + q · log (T / q)`
     (`pd06_node_info_transfer_lb`), paired with the elementary log-sum inequality
     (`pd06_log_sum_ineq`).
2. **Pillar 2 (`PNP.PD06DynamicPartialSumsLBCore`):**
   - Dynamic partial sums over `ZMod (2 ^ δ)` (`PartialSumOp`, `psArrayAt`, `psTrueAns`,
     `CorrectPartialSumDS`).
   - Recursive bit-reversal involution `bitRev k : Fin (2 ^ k) ≃ Fin (2 ^ k)` and exact
     interleaving at every internal node `v` of `T_k` (`bitRev_interleave_le_iff`).
   - Hard interleaved operation sequence `bitRevOps k δ Δ` of length `2 ^ (k + 1)` and
     exact invertibility (`pd06_interleaved_partial_sums_injective`,
     `pd06_forced_answers_card`), forcing `2 ^ (δ * v.half)` distinct `R`-answer tuples
     at every internal node simultaneously.
3. **Pillar 3 (`PNP.PD06LogCellProbeLowerBoundTheorem`):**
   - Master `η`-correctness average-case lower bound (`pd06_partial_sums_eta_correct_lb_raw`,
     `pd06_partial_sums_eta_correct_lb`).
   - Deterministic amortized and worst-case lower bounds (`pd06_dynamic_partial_sums_log_lb`,
     `pd06_dynamic_partial_sums_log_lb_word`, `pd06_dynamic_partial_sums_worst_case_lb`):
     `t ≥ (1 / 768) * (δ / w) * (k - 2)` amortized probes per operation for `k ≥ 3` and
     `k ≤ 2 ^ w` (hence `t = Ω(log₂ N)` when `δ = w ≥ log₂ N`).
   - Symmetric update/query trade-off (`pd06_update_query_tradeoff_sym`):
     `t_u + t_q ≥ (1 / 384) * (δ / w) * (k - 2)` and
     `max t_u t_q ≥ (1 / 768) * (δ / w) * (k - 2)`.
   - Randomized lower bounds via Yao's minimax principle: zero-error Las Vegas
     (`pd06_las_vegas_partial_sums_log_lb`, `≥ (1 / 384) * (δ / w) * (k - 2) * 2 ^ k`)
     and Monte Carlo with whole-sequence error `≤ 1 / 3` (`pd06_rand_partial_sums_log_lb`,
     `≥ (1 / 27648) * (δ / w) * (k - 4) * 2 ^ k` for `k ≥ 5`).
   - Matching explicit `O(log N)` binary segment-tree cell-probe upper bound
     (`segTreeDS`, `segment_tree_upper_bound`): exact `2 * k + 2` cell probes per
     `update` and at most `k + 1` cell probes per `query` for any `δ ≤ w`, proving
     `Θ(log N)` tightness up to constant factors when `δ = w ≥ log₂ N`.
4. **Pillar 4 (Cross-Module Bridges to Live `PNP` Infrastructure):**
   - Two-party communication complexity landscape (`PNP.CommunicationLandscapeGPWAtlas`),
   - Sherstov pattern-matrix randomized communication, sign-rank, and `PP^{cc}` bounds
     (`PNP.SherstovDiscrepancyAndCommLB`),
   - Read-once branching program / regular resolution duality (`PNP.RegularResAndROBP`),
   - Explicit two-universal Toeplitz hashing and the Leftover Hash Lemma
     (`PNP.NisanZuckermanExtractorCore`).

## Honest Scope Notes
- **Exact constants & word-size regime:** The explicit constants (`1 / 768` deterministic
  amortized, `1 / 384` worst-case / Las Vegas, `1 / 27648` Monte Carlo, `2 * k + 2` /
  `k + 1` segment tree) are proved without asymptotic `O(·)` hiding. The clean
  `(δ / w)` specialization uses `k ≤ 2 ^ w` (covering standard word size `w ≥ log₂ N = k`
  and down to `w ≥ ⌈log₂ log₂ N⌉`); `pd06_partial_sums_eta_correct_lb_raw` also retains
  the general `(w · log 2 + log 4 + log k + 1)` factor for arbitrary `w ≥ 1`.
- **Randomized error model:** `pd06_las_vegas_partial_sums_log_lb` covers zero-error
  Las Vegas algorithms, and `pd06_rand_partial_sums_log_lb` covers Monte Carlo algorithms
  with whole-sequence error `≤ 1 / 3` (all queries in the `2 ^ (k + 1)`-op sequence
  correct with probability `≥ 2 / 3`) over finite uniform coin tapes. Extending the
  Monte Carlo lower bound to per-query two-sided error `≤ 1 / 3` (without union-bound
  amplification) via Shannon-entropy direct-sum arguments is outside this four-module
  scope.
- **Update/query trade-off & downstream problems:** This package formalizes the
  symmetric binary-tree trade-off `max(t_u, t_q) = Ω((δ / w) log N)` and `PartialSums_N`
  matching `Θ(log N)` bounds; the asymmetric `B`-ary tree trade-off
  `t_q · log(t_u / t_q + 2) = Ω((δ / w) log N)` and PD06's reductions to dynamic
  connectivity, dynamic rank/select, and `2D` range counting remain future extensions.
-/

namespace PNP.DynamicCellProbePD06Atlas

open scoped BigOperators
open PNP.PD06InformationTransferTreeCore
open PNP.PD06DynamicPartialSumsLBCore
open PNP.PD06LogCellProbeLowerBoundTheorem

/-- **Unified Pǎtraşcu–Demaine (2006) Dynamic Cell-Probe Grand Atlas Package:**
Collects the information transfer tree engine, bit-reversal interleaved partial sums
invertibility, deterministic / Las Vegas / Monte Carlo `Ω((δ / w) log N)` lower bounds,
matching `O(log N)` segment-tree upper bound, and four live `PNP` complexity bridges. -/
structure DynamicCellProbePD06AtlasPkg : Prop where
  -- Fundamental disjointness: `∑ v, |IT(v)| ≤ totalReads ≤ totalProbes`.
  info_transfer_disjoint :
    ∀ {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op),
      ∑ v : TreeNode k, (infoTransferSet ds ops v).card ≤ totalReads ds ops ∧
      ∑ v : TreeNode k, (infoTransferSet ds ops v).card ≤ totalProbes ds ops
  -- Space-independent node-level read-index encoding lower bound.
  node_info_transfer_lb :
    ∀ {Op Ans ι : Type} [DecidableEq ι] {w k : ℕ} (ds : CellProbeDS Op Ans w)
      (v : TreeNode k) (opsOf : ι → (Fin (2 ^ k) → Op)) (S : Finset ι) (T q : ℕ),
      0 < S.card → 1 ≤ q → q ≤ T →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), i.val < v.leftStart → opsOf x i = opsOf y i) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), v.inRight i → opsOf x i = opsOf y i) →
      (∀ x ∈ S, ∀ y ∈ S, answersInR ds (opsOf x) v = answersInR ds (opsOf y) v → x = y) →
      (∀ x ∈ S, (infoTransferSet ds (opsOf x) v).card ≤ q) →
      (∀ x ∈ S, probesInR ds (opsOf x) v ≤ T) →
      Real.log (S.card : ℝ) ≤
        (q : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) +
          (q : ℝ) * Real.log ((T : ℝ) / (q : ℝ))
  -- Exact invertibility of bit-reversal interleaved partial sums at every node `v`.
  interleaved_partial_sums_injective :
    ∀ {k δ : ℕ} (v : TreeNode k) {Δ₁ Δ₂ : Fin (2 ^ k) → ZMod (2 ^ δ)},
      (∀ leaf : Fin (2 ^ k), ¬ v.inLeft leaf → Δ₁ leaf = Δ₂ leaf) →
      (∀ t : Fin (2 ^ k), v.inRight t →
        psTrueAns (bitRevOps k δ Δ₁) ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩ =
        psTrueAns (bitRevOps k δ Δ₂) ⟨2 * t.val + 1, by have := t.isLt; rw [pow_succ]; omega⟩) →
      Δ₁ = Δ₂
  -- Deterministic amortized `Ω((δ / w) log N)` lower bound and `δ = w` specialization.
  det_partial_sums_log_lb :
    ∀ {k δ w : ℕ} (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds → 3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤
        ((∑ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          (totalProbes ds (bitRevOps k δ Δ) : ℝ)) /
          (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ δ)) : ℝ)) /
          ((2 ^ (k + 1) : ℕ) : ℝ)
  -- Symmetric update/query probe trade-off `max(t_u, t_q) = Ω((δ / w) log N)`.
  update_query_tradeoff :
    ∀ {k δ w t_u t_q : ℕ} (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds → 3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      (∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) (m : Mem w),
        treeProbes (ds.prog (.update idx delta)) m ≤ t_u) →
      (∀ (idx : Fin (2 ^ k)) (m : Mem w),
        treeProbes (ds.prog (.query idx)) m ≤ t_q) →
      (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤ (t_u : ℝ) + (t_q : ℝ) ∧
      (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤ (max t_u t_q : ℝ)
  -- Zero-error Las Vegas randomized lower bound.
  las_vegas_log_lb :
    ∀ {k δ w : ℕ} (rds : RandCellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      (∀ r : Fin rds.numCoins, CorrectPartialSumDS (rds.inst r)) →
      3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      ∃ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (1 / 384 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤
          expectedTotalProbes rds (bitRevOps k δ Δ)
  -- Whole-sequence `≤ 1 / 3`-error Monte Carlo randomized lower bound via Yao's minimax.
  monte_carlo_log_lb :
    ∀ {k δ w : ℕ} (rds : RandCellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      5 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      ∀ {P_max : ℝ},
        (∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          (2 / 3 : ℝ) * (rds.numCoins : ℝ) ≤
            ((Finset.univ.filter fun r : Fin rds.numCoins =>
              CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ)) →
        (∀ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
          expectedTotalProbes rds (bitRevOps k δ Δ) ≤ P_max) →
        (1 / 27648 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 4 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ P_max
  -- Matching explicit `O(log N)` segment-tree cell-probe upper bound.
  segment_tree_ub :
    ∀ (k δ w : ℕ) (hδw : δ ≤ w),
      CorrectPartialSumDS (segTreeDS k δ w hδw) ∧
      (∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) (m : Mem w),
        treeProbes ((segTreeDS k δ w hδw).prog (.update idx delta)) m = 2 * k + 2) ∧
      (∀ (idx : Fin (2 ^ k)) (m : Mem w),
        treeProbes ((segTreeDS k δ w hδw).prog (.query idx)) m ≤ k + 1)
  -- Bridge 1 (LIVE): Communication complexity class landscape & GPW lifting separations.
  comm_landscape_bridge :
    (∀ F, PNP.CommunicationComplexityClassesCore.InPcc F ↔
      PNP.CommunicationComplexityClassesCore.InNPcc F ∧
      PNP.CommunicationComplexityClassesCore.InCoNPcc F) ∧
    (¬ PNP.CommunicationComplexityClassesCore.InMAcc
        PNP.GPWCommunicationSeparations.ipFamily ∧
     ¬ PNP.CommunicationComplexityClassesCore.InBPPcc
        PNP.GPWCommunicationSeparations.ipFamily)
  -- Bridge 2 (LIVE): Sherstov pattern-matrix randomized communication & sign-rank LB.
  sherstov_pattern_matrix_bridge :
    ∀ {n t : ℕ}, 1 ≤ n → 0 < t →
      ∀ P : PNP.SherstovDiscrepancyAndCommLB.PrivRandProtocol
        (PNP.SherstovPatternMatrixSpectrumCore.PMRow n t)
        (PNP.SherstovPatternMatrixSpectrumCore.PMCol n t) Bool,
        PNP.SherstovDiscrepancyAndCommLB.PrivComputesPP P
          (fun x vw =>
            PNP.SherstovApproxDegreeDualCore.parityBool
              (PNP.SherstovPatternMatrixSpectrumCore.pmExtract x vw)) →
        (t : ℝ) ^ n ≤ (4 : ℝ) ^ P.cost ∧ ((n : ℝ) / 2) * Real.logb 2 t ≤ (P.cost : ℝ)
  -- Bridge 3 (LIVE): Regular resolution ↔ Search ROBP duality & tree-to-DAG embeddings.
  robp_regular_res_bridge :
    ∀ {n : Nat} (cnf : PNP.PigeonholeTreeResolution.CNF n),
      (∀ π : PNP.RegularResAndROBP.RegularResProof cnf,
        ∃ B : PNP.RegularResAndROBP.SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : PNP.RegularResAndROBP.SearchROBP cnf,
        ∃ π : PNP.RegularResAndROBP.RegularResProof cnf, π.size = B.size)
  -- Bridge 4 (LIVE): General 2-universal Leftover Hash Lemma (dyadic min-entropy extraction).
  extractor_lhl_bridge :
    ∀ {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
      [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
      (H : σ → α → γ),
      PNP.NisanZuckermanExtractorCore.IsAlmostTwoUniversal H 0 →
      ∀ (D : PNP.NisanZuckermanExtractorCore.Dist α) {m k t : Nat},
        PNP.NisanZuckermanExtractorCore.HasMinEntropy D k →
        Fintype.card γ ≤ 2 ^ m → m + 2 * t ≤ k →
        PNP.NisanZuckermanExtractorCore.tvDist
          (PNP.NisanZuckermanExtractorCore.lhlJointDist H D)
          (PNP.NisanZuckermanExtractorCore.unifDist (σ × γ)) ≤
          (1 : ℚ) / (2 : ℚ) ^ (t + 1)

/-- **Unified Pǎtraşcu–Demaine (2006) Grand Atlas Witness (`dynamic_cell_probe_pd06_atlas`):**
Certifies every component of `DynamicCellProbePD06AtlasPkg` unconditionally. -/
theorem dynamic_cell_probe_pd06_atlas : DynamicCellProbePD06AtlasPkg := by
  refine
    { info_transfer_disjoint := fun ds ops =>
        ⟨pd06_info_transfer_sum_le_reads ds ops, pd06_info_transfer_sum_le_probes ds ops⟩
      node_info_transfer_lb := fun ds v opsOf S T q hS hq hqT hpre hR hinj hIT hT =>
        pd06_node_info_transfer_lb ds v opsOf S T q hS hq hqT hpre hR hinj hIT hT
      interleaved_partial_sums_injective := fun {_ _} v {_ _} hout hans =>
        pd06_interleaved_partial_sums_injective v hout hans
      det_partial_sums_log_lb := fun ds hcorr hk hδ hw hkw =>
        pd06_dynamic_partial_sums_log_lb ds hcorr hk hδ hw hkw
      update_query_tradeoff := fun ds hcorr hk hδ hw hkw hu hq =>
        pd06_update_query_tradeoff_sym ds hcorr hk hδ hw hkw hu hq
      las_vegas_log_lb := fun rds hcorr hk hδ hw hkw =>
        pd06_las_vegas_partial_sums_log_lb rds hcorr hk hδ hw hkw
      monte_carlo_log_lb := fun {_ _ _} rds hk hδ hw hkw {_} herr hprobes =>
        pd06_rand_partial_sums_log_lb rds hk hδ hw hkw herr hprobes
      segment_tree_ub := fun k δ w hδw =>
        segment_tree_upper_bound k δ w hδw
      comm_landscape_bridge := ?_
      sherstov_pattern_matrix_bridge := fun hn ht =>
        (PNP.SherstovDiscrepancyAndCommLB.parity_patternMatrix_unconditional_lb hn ht).2.2
      robp_regular_res_bridge := fun cnf =>
        PNP.RegularResAndROBP.regularRes_duality_and_embeddings.2.1 cnf
      extractor_lhl_bridge := @PNP.NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy }
  have h := PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas
  exact ⟨fun F => (h.bfs_hierarchy F).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨h.total_separation_lattice.2.2.2.2.2.2.2.2.1,
     h.total_separation_lattice.2.2.2.2.2.2.2.2.2.1⟩⟩

/-- **Tight `Θ(log N)` Dynamic Partial Sums Dichotomy (`dynamic_partial_sums_tight_theta_log_n`):**
For `k ≥ 3` and word size `w ≥ k` (`δ = w`, so `k ≤ 2 ^ w`), every deterministic cell-probe
data structure for `PartialSums_{2^k}` over `ZMod (2 ^ w)` requires at least
`(1 / 768) * (k - 2)` amortized cell probes per operation, while the explicit segment tree
`segTreeDS k w w (le_refl w)` achieves `2 * k + 2` probes per update and `≤ k + 1` probes
per query. -/
theorem dynamic_partial_sums_tight_theta_log_n {k w : ℕ} (hk : 3 ≤ k) (hw : 1 ≤ w)
    (hkw : k ≤ 2 ^ w) :
    (∀ ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ w)) (ZMod (2 ^ w)) w,
      CorrectPartialSumDS ds →
      (1 / 768 : ℝ) * ((k - 2 : ℕ) : ℝ) ≤
        ((∑ Δ : Fin (2 ^ k) → ZMod (2 ^ w),
          (totalProbes ds (bitRevOps k w Δ) : ℝ)) /
          (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ w)) : ℝ)) /
          ((2 ^ (k + 1) : ℕ) : ℝ)) ∧
    (CorrectPartialSumDS (segTreeDS k w w (le_refl w)) ∧
      (∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ w)) (m : Mem w),
        treeProbes ((segTreeDS k w w (le_refl w)).prog (.update idx delta)) m = 2 * k + 2) ∧
      (∀ (idx : Fin (2 ^ k)) (m : Mem w),
        treeProbes ((segTreeDS k w w (le_refl w)).prog (.query idx)) m ≤ k + 1)) :=
  ⟨fun ds hcorr => pd06_dynamic_partial_sums_log_lb_word ds hcorr hk hw hkw,
   segment_tree_upper_bound k w w (le_refl w)⟩

end PNP.DynamicCellProbePD06Atlas
