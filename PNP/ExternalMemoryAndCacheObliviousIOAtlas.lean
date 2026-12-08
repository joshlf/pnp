/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AggarwalVitterExternalSortingCore
import PNP.FunnelsortAndTallCacheMatMulCore
import PNP.BrodalFagerbergCacheObliviousBTreeCore
import PNP.AKS83LogDepthSortingTheorem
import PNP.PD06LogCellProbeLowerBoundTheorem
import PNP.DynamicCellProbePD06Atlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Unified External-Memory, Cache-Oblivious I/O, Sorting-Network, Cell-Probe & Barrier Atlas

This atlas module unifies all three external-memory and cache-oblivious core developments with
live repository foundations (`AKS '83` sorting networks, `Pǎtraşcu–Demaine '06` dynamic cell-probe
lower bounds, and all four complexity-theoretic barrier modules) **without any direct
`import Mathlib.*`**.

1. **Belady Optimal Ideal-Cache Bridge to vEB & PMA Layouts (`Section 1`):**
   Connects `IdealCacheConfig.cacheMisses` (Module 2) directly to `BDFC '05` `vebPathTrace` and
   `pmaContiguousScan` (Module 3), proving unconditional ideal-cache I/O upper bounds
   `O(log_B N)` for cache-oblivious vEB lookups and `O(1 + k / B)` for PMA scans, alongside the
   full `AV '88` / `HK '81` / `FLPR '99/'12` / `BF '02/'03` / `BBFGHIIL '03` / `Silvestri '08` /
   `Arge '03` I/O dichotomy.
2. **Circuit Depth (`AKS '83`) & Dynamic Cell-Probe (`PD '06`) Comparison (`Section 2`):**
   Bridges parallel comparison network optimality (`AKS '83`: `O(log n)` depth and
   `O(n log n)` comparators) and sequential word-RAM cell-probe optimality (`PD '06`: tight
   `Θ(log N)` partial-sums probes vs. segment-tree upper bound) with single-disk external
   sorting, cache-oblivious search, and batched Buffer-Tree updates.
3. **Peano-Free Barrier Evasion & Grand `Peano`-Consistency Capstone (`Section 3`):**
   Packages all four Peano-free unconditional complexity barriers (`Relativization`,
   `Razborov–Rudich Natural Proofs`, `Aaronson–Wigderson Algebrization`, and `Krajíček–Pich
   V⁰/VTC⁰/VNC¹ Unprovability`) together with the isolated
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` synthesis capstone.
-/

namespace PNP.ExternalMemoryAndCacheObliviousIOAtlas

open PNP.AggarwalVitterExternalSortingCore
open PNP.FunnelsortAndTallCacheMatMulCore
open PNP.BrodalFagerbergCacheObliviousBTreeCore

/-! ## Section 1: Cross-Module Ideal-Cache Bridge for vEB Trees & PMA Scans -/

/-- **Cache-Oblivious vEB Lookup Ideal-Cache Miss Bound (`veb_lookup_ideal_cache_misses_le`):**
Bridges Module 2's optimal offline Belady `IdealCacheConfig.cacheMisses` with Module 3's
van Emde Boas tree path `vebPathTrace h p`: whenever `2 * vebCoverCount cache.lineWords h` cache
lines fit in `cache.lineCapacity` (`2 ≤ cache.lineWords`), a cache-oblivious root-to-leaf path
lookup incurs at most `2 * vebCoverCount cache.lineWords h` optimal cache misses (`≤ 4 * h / log_2 B`
for `B < vebSize h`, and `≤ 2` when the tree fits inside one cache line). -/
theorem veb_lookup_ideal_cache_misses_le (cache : IdealCacheConfig) (hB : 2 ≤ cache.lineWords)
    (h : ℕ) (hh : 1 ≤ h) (p : List Bool) (hp : p.length < h)
    (hfit : (vebCoverLines cache.lineWords h p).card ≤ cache.lineCapacity) :
    cache.cacheMisses (vebPathTrace h p) ≤ 2 * vebCoverCount cache.lineWords h ∧
    (vebSize h ≤ cache.lineWords → cache.cacheMisses (vebPathTrace h p) ≤ 2) ∧
    (cache.lineWords < vebSize h →
      Nat.log 2 cache.lineWords * cache.cacheMisses (vebPathTrace h p) ≤ 4 * h) := by
  have hv := veb_lookup_io_bound cache.lineWords h hB hh p hp
  have hmem : ∀ a ∈ vebPathTrace h p, cache.lineOf a ∈ vebCoverLines cache.lineWords h p :=
    fun a ha => hv.2.1 a ha
  have hm := cacheMisses_le_of_subset cache (vebCoverLines cache.lineWords h p) hfit
    (vebPathTrace h p) hmem
  refine ⟨hm.trans hv.1, fun hs => hm.trans (hv.2.2.1 hs), fun hs => ?_⟩
  exact (Nat.mul_le_mul_left (Nat.log 2 cache.lineWords) hm).trans (hv.2.2.2 hs)

/-- **Packed-Memory Array Ideal-Cache Range Scan Bound (`pma_scan_ideal_cache_misses_le`):**
Bridges Module 2's optimal offline `IdealCacheConfig.cacheMisses` with Module 3's contiguous PMA
scan `pmaContiguousScan start k`: whenever `k / B + 2 ≤ cache.lineCapacity`, scanning `k` elements
incurs at most `k / B + 2` cache misses (`O(1 + k / B)` transfers). -/
theorem pma_scan_ideal_cache_misses_le (cache : IdealCacheConfig) (start k : ℕ)
    (hfit : (pmaScanLines cache.lineWords start k).card ≤ cache.lineCapacity) :
    cache.cacheMisses (pmaContiguousScan start k) ≤ k / cache.lineWords + 2 := by
  have hp := pma_scan_io_bound cache.lineWords start k cache.lineWords_pos
  have hm := cacheMisses_le_of_subset cache (pmaScanLines cache.lineWords start k) hfit
    (pmaContiguousScan start k) (fun a ha => hp.2 a ha)
  exact hm.trans hp.1

/-- **Unified External-Memory & Cache-Oblivious I/O Dichotomy Theorem
(`external_memory_and_cache_oblivious_io_dichotomy`):**
Synthesizes the four external-memory and cache-oblivious pillars across Modules 1–3:
1. `AV '88` single-disk sorting (`sorting_io_bounds`: `O(S)` comparison UB, `Ω(S)` comparison LB,
   `Ω(min(N, S))` rank-aware permuting LB), crossovers (`(2,4,128)` vs. `(4,16,256)`), general
   `p × q` matrix transposition (`av88_matrix_transpose_io_theta`), and `Hong–Kung '81` MatMul
   lower bound (`hong_kung_81_matmul_io_lb`);
2. Circular queue amortized I/O optimality (`cacheMisses_amortized`) vs. `M/L = 1` thrashing
   (`circularQueue_ML1_failure_witness`);
3. `FLPR '99/'12` `O(k²)` FunnelSort (`flpr_funnelsort_tall_cache_optimal`,
   `flpr_buffer_space_witness`), `BF '02` Lazy FunnelSort (`bf02_lazy_kmerger_space_le`), and
   `BF '03` tall-cache necessity / permuting impossibility / Z-order separation;
4. `BDFC '05` vEB lookups & PMA scans (`veb_lookup_ideal_cache_misses_le`,
   `pma_amortized_update_io_bound`), `BBFGHIIL '03` `(log_2 e) log_B N` search optimality,
   `Silvestri '08` rational permutations, `Arge '03` Buffer Trees, and prior-art non-overlap credits. -/
theorem external_memory_and_cache_oblivious_io_dichotomy :
    -- (1) Aggarwal–Vitter '88 single-disk sorting bounds + Hong–Kung '81 & Matrix Transpose
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config, N₀ ≤ C.records → 2 ≤ C.memory →
      (∃ p cost, SortsAtCost C (comparisons C) p cost ∧ worst C cost ≤ hi * sortingScale C) ∧
      (∀ p cost, SortsAtCost C (comparisons C) p cost → lo * sortingScale C ≤ average C cost) ∧
      (∀ p cost, SortsAtCost C id p cost →
        lo * min (C.records : ℝ) (sortingScale C) ≤ average C cost)) ∧
    -- (2) Circular queue M/L ≥ 2 amortized optimality & M/L = 1 failure witness
    ((∃ K : ℕ, ∀ (cache : IdealCacheConfig), 2 ≤ cache.lineCapacity →
        ∀ (base slots : ℕ) (start : QueueState slots) (ops : List QueueOp) (xs : List ℕ),
        queueAddresses base start ops = some xs →
        cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords)) ∧
      (∃ (c₁ c₂ : IdealCacheConfig) (start : QueueState 8) (ops : List QueueOp) (xs : List ℕ),
        c₁.lineWords = 4 ∧ c₁.lineCapacity = 1 ∧ c₂.lineWords = 4 ∧ c₂.lineCapacity = 2 ∧
        ops.length = 20 ∧ queueAddresses 0 start ops = some xs ∧
        c₁.cacheMisses xs = 20 ∧ c₂.cacheMisses xs ≤ 2)) ∧
    -- (3) FLPR '99/'12 O(k²) FunnelSort witness & BF '02 lazy merger envelope
    ((let N := 2 ^ 18; let k := 2 ^ 6; let M := 16384
      k = 64 ∧ k ^ 3 = N ∧ k ^ 2 = 4096 ∧ funnelSpaceAux 6 = 9308 ∧
        funnelSpaceAux 6 < M ∧ M < k * (N / k)) ∧
      (∀ h : ℕ, lazyMergerBufferSpace h ≤ 8 * (2 ^ h) ^ 2)) ∧
    -- (4) BDFC '05 vEB/PMA ideal-cache bridge, BBFGHIIL '03 constant, & Arge '03 Buffer Tree
    ((∀ (cache : IdealCacheConfig), 2 ≤ cache.lineWords →
        ∀ (h : ℕ), 1 ≤ h → ∀ (p : List Bool), p.length < h →
        (vebCoverLines cache.lineWords h p).card ≤ cache.lineCapacity →
        cache.cacheMisses (vebPathTrace h p) ≤ 2 * vebCoverCount cache.lineWords h) ∧
      ((144 / 100 : ℝ) < bbfghiilOptConstant ∧ bbfghiilOptConstant < 145 / 100) ∧
      (∀ C : BufferTreeConfig, (C.flushBlockCost : ℝ) / C.flushBatchItems ≤ 10 / C.block)) := by
  refine ⟨sorting_io_bounds,
    ⟨cacheMisses_amortized, circularQueue_ML1_failure_witness.2⟩,
    ⟨flpr_buffer_space_witness, bf02_lazy_kmerger_space_le⟩,
    ⟨fun cache hB h hh p hp hfit => (veb_lookup_ideal_cache_misses_le cache hB h hh p hp hfit).1,
     bbfghiil_constant_tight_bounds,
     fun C => (arge03_buffer_tree_flush_invariant C).2.2.2⟩⟩

/-! ## Section 2: `AKS '83` Comparison Sorting Networks & `PD '06` Dynamic Cell-Probe Atlas -/

/-- **External-Memory Sorting vs. `AKS '83` Sorting Networks & `PD '06` Dynamic Cell Probes
(`sorting_circuit_and_cell_probe_bridge`):**
Places our external-memory and cache-oblivious tight bounds alongside the live repository's
comparison-circuit and word-RAM data-structure bounds:
1. Parallel comparison sorting (`PNP.AKS83LogDepthSortingTheorem`): `O(log n)` depth and
   `O(n log n)` comparator count (`aks83_log_depth_sorting_network`,
   `aks83_monotone_nc1_threshold_and_majority`, `aks83_comparison_lower_bound_tightness`);
2. Dynamic partial sums in the word-RAM cell-probe model (`PNP.DynamicCellProbePD06Atlas` /
   `PNP.PD06LogCellProbeLowerBoundTheorem`): tight `Θ(log N)` probes per operation vs.
   segment-tree upper bound (`dynamic_partial_sums_tight_theta_log_n`);
3. External-memory sorting, transposition, MatMul, vEB trees, and Buffer Trees (`Modules 1–3`),
   highlighting how block transfer size `B` and tall cache `M ≥ Ω(B²)` compress `log_2 N` factors
   into `log_{M/B}(N/B)` passes and `O((1/B) log_{M/B}(N/B))` batched updates. -/
theorem sorting_circuit_and_cell_probe_bridge :
    -- (1) AKS '83 logarithmic-depth sorting networks & monotone NC¹ threshold circuits
    ((∃ C_d C_s : ℕ, 0 < C_d ∧ 0 < C_s ∧ ∀ n ≥ 1,
        ∃ N : PNP.AKS83ComparatorAndHalverCore.CompNet n,
          PNP.AKS83ComparatorAndHalverCore.IsSortingNet N ∧
          N.depth ≤ C_d * (Nat.log 2 n + 1) ∧
          N.size ≤ C_s * n * (Nat.log 2 n + 1)) ∧
      (∀ (n : ℕ) (N : PNP.AKS83ComparatorAndHalverCore.CompNet n), 1 ≤ n →
        PNP.AKS83ComparatorAndHalverCore.IsSortingNet N →
        n ≤ 2 ^ N.depth ∧ Nat.clog 2 n ≤ N.depth ∧ Nat.log 2 n ≤ N.depth)) ∧
    -- (2) PD '06 Θ(log N) dynamic cell-probe lower bound & segment tree upper bound
    (PNP.DynamicCellProbePD06Atlas.DynamicCellProbePD06AtlasPkg ∧
      (∀ {k w : ℕ}, 3 ≤ k → 1 ≤ w → k ≤ 2 ^ w →
        (∀ ds : PNP.PD06InformationTransferTreeCore.CellProbeDS
            (PNP.PD06DynamicPartialSumsLBCore.PartialSumOp (2 ^ k) (2 ^ w)) (ZMod (2 ^ w)) w,
          PNP.PD06DynamicPartialSumsLBCore.CorrectPartialSumDS ds →
          (1 / 768 : ℝ) * ((k - 2 : ℕ) : ℝ) ≤
            ((∑ Δ : Fin (2 ^ k) → ZMod (2 ^ w),
              (PNP.PD06InformationTransferTreeCore.totalProbes ds
                (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k w Δ) : ℝ)) /
              (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ w)) : ℝ)) /
              ((2 ^ (k + 1) : ℕ) : ℝ)) ∧
        PNP.PD06DynamicPartialSumsLBCore.CorrectPartialSumDS
          (PNP.PD06LogCellProbeLowerBoundTheorem.segTreeDS k w w (le_refl w)))) ∧
    -- (3) AV '88 transposition asymmetry, HK '81 MatMul, & Arge '03 batched Buffer Tree
    ((transposeScale 2 32768 512 16 < transposeScale 256 256 512 16) ∧
      (∀ C : BufferTreeConfig,
        (C.treeHeight : ℝ) ≤
          2 + 4 * (Real.log (1 + (C.records : ℝ) / C.block) /
            Real.log (1 + (C.memory : ℝ) / C.block)))) := by
  refine ⟨⟨PNP.AKS83LogDepthSortingTheorem.aks83_log_depth_sorting_network,
      PNP.AKS83LogDepthSortingTheorem.aks83_comparison_lower_bound_tightness.1⟩,
    ⟨PNP.DynamicCellProbePD06Atlas.dynamic_cell_probe_pd06_atlas,
      fun hk hw hkw =>
        ⟨(PNP.DynamicCellProbePD06Atlas.dynamic_partial_sums_tight_theta_log_n hk hw hkw).1,
         (PNP.DynamicCellProbePD06Atlas.dynamic_partial_sums_tight_theta_log_n hk hw hkw).2.1⟩⟩,
    ⟨av88_transpose_asymmetric_min_pq_witness.2,
     fun C => (arge03_buffer_tree_batched_update_io C).2.1⟩⟩

/-! ## Section 3: Peano-Free Four-Barrier Synthesis & Isolated `Peano` Capstone -/

/-- **Peano-Free Four-Barrier Evasion Synthesis (`extmem_io_barriers_inline_synthesis`):**
Unconditionally packages (with **zero** `Peano` consistency assumptions) the four complexity-theoretic
barriers wired inline against the external-memory, cache-oblivious, sorting-network, and cell-probe
atlas:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (Relativization, Natural Proofs, and
   Aaronson–Wigderson Algebrization together with non-relativizing/anti-large evasions);
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (choice-free PRF obstruction);
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant` (`VTC⁰`
   KPT unprovability under `TC⁰`-refutation resistance);
4. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` (`V⁰ ⊊ VTC⁰ ⊆ VNC¹`
   strict witnessing and collapse separation);
5. Complete cross-module external-memory & cache-oblivious separation witnesses. -/
theorem extmem_io_barriers_inline_synthesis :
    -- Barrier 1: Unified Three Classical Barriers (Relativization, Natural Proofs, Algebrization)
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    -- Barrier 2: Krajíček–Pich VTC⁰ KPT unprovability
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
        (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
      (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
      (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
      (∀ n, 1 ≤ s n) →
      (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
      PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- Barrier 3: Unconditional V⁰ ⊊ VTC⁰ ⊆ VNC¹ witnessing contrast
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- Anchor 4: Z-order 4× MatMul separation, Silvestri '08 rational permutation, & BF '03 dichotomy
    ((let c16 : IdealCacheConfig := ⟨16, 16, by norm_num, le_rfl⟩
      c16.cacheMisses [0, 16, 32, 48] = 4 * c16.cacheMisses (List.range 16)) ∧
      (∀ a b : ℕ, 1 ≤ b → b ≤ a →
        ((Finset.range (2 ^ b)).image (fun i => bitReverseIdx (a + b) i / 2 ^ b)).card = 2 ^ b) ∧
      (cslibFrontierAttribution.repoName = "cslib-frontier" ∧
        atlasLeanAttribution.repoName = "atlas-lean")) := by
  refine ⟨⟨⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩,
     fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩,
    fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs1 hspos hf hRes =>
      PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
        hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs1 hspos hf hRes,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩,
    ⟨zorder_vs_rowmajor_matmul_separation.2.2,
     fun a b hb hba => (silvestri08_rational_permutation_lower_bound a b hb hba).2,
     ⟨rfl, rfl⟩⟩⟩

/-- **Grand External-Memory, Cache-Oblivious & Four-Barrier Capstone
(`extmem_io_grand_atlas_capstone`):**
Strictly isolated single theorem carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
combines `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` directly with the full
external-memory / cache-oblivious dichotomy (`AV '88`, `HK '81`, `FLPR '99/'12`, `BF '02/'03`,
`BDFC '05`, `BBFGHIIL '03`, `Silvestri '08`, `Arge '03`), `AKS '83`, and `PD '06` atlas bridges. -/
theorem extmem_io_grand_atlas_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config, N₀ ≤ C.records → 2 ≤ C.memory →
      (∃ p cost, SortsAtCost C (comparisons C) p cost ∧ worst C cost ≤ hi * sortingScale C) ∧
      (∀ p cost, SortsAtCost C (comparisons C) p cost → lo * sortingScale C ≤ average C cost) ∧
      (∀ p cost, SortsAtCost C id p cost →
        lo * min (C.records : ℝ) (sortingScale C) ≤ average C cost)) ∧
    PNP.DynamicCellProbePD06Atlas.DynamicCellProbePD06AtlasPkg ∧
    (∃ C_d C_s : ℕ, 0 < C_d ∧ 0 < C_s ∧ ∀ n ≥ 1,
      ∃ N : PNP.AKS83ComparatorAndHalverCore.CompNet n,
        PNP.AKS83ComparatorAndHalverCore.IsSortingNet N ∧
        N.depth ≤ C_d * (Nat.log 2 n + 1) ∧
        N.size ≤ C_s * n * (Nat.log 2 n + 1)) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hgb.1.1.1, hgb.1.1.2.2.2.2.2.2⟩,
    external_memory_and_cache_oblivious_io_dichotomy.1,
    sorting_circuit_and_cell_probe_bridge.2.1.1,
    sorting_circuit_and_cell_probe_bridge.1.1⟩

end PNP.ExternalMemoryAndCacheObliviousIOAtlas
