/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HarelTarjan84SchieberVishkin88LCACore
import PNP.BenderFarachColton00PlusMinusRMQCore
import PNP.FischerHeun11SuccinctRMQTheorem
import PNP.TreeContractionAndRakeCompressCore
import PNP.CompressedIndexingAndSuccinctRankLBAtlas
import PNP.GM07SuccinctRedundancyLBTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Linear-Time Constant-Query LCA/RMQ & `2n + o(n)` Succinctness Synthesis Atlas

This bridge module unifies the full optimal LCA/RMQ algorithmic hierarchy proved across Modules 1–3
with the live tree-contraction, compressed-indexing, succinct data-structure lower-bound, and
complexity-barrier infrastructure in `PNP`:

1. **Exact Optimal LCA/RMQ Pipeline (`Section 1`):**
   - **Harel–Tarjan '84** (`doi:10.1137/0213024`): `<O(n), O(1)>` heavy-path LCA (`ht84_lca_correct`,
     `htPreprocess_space_and_time_linear`, `htQuery_ops_constant`, `heavyPath_lightDepth_le_log2`).
   - **Schieber–Vishkin '88** (`doi:10.1137/0217079`): in-order bit-mask LCA (`sv88_lca_correct`,
     `svPreprocess_space_and_query_ops`).
   - **Berkman–Vishkin '93** (`doi:10.1137/0222017`): **deterministic** `O(α(n))`-time, `O(n)`-work
     CRCW PRAM Euler-tour + prefix/suffix/four-Russians LCA/RMQ (`bv93_det_crcw_alpha_time_linear_work`,
     `bv93_euler_tour_lca_bridge`, `alphaAck_concrete_bounds`).
   - **Vuillemin '80 / Gabow–Bentley–Tarjan '84** (`doi:10.1145/358841.358852`,
     `doi:10.1145/800057.808675`): canonical `O(n)` stack-built Cartesian tree equivalence
     (`gbt84_stack_linear_work`, `gbt84_cartesian_equivalence`, `rmq_eq_cartesianTree_lca`).
   - **Bender–Farach-Colton '00** (`doi:10.1007/10719839_9`): `(2n - 1)` Euler-tour `±1`-RMQ
     with exact block size `b = ⌊(1/2) log₂ N⌋` yielding `≤ √N` normalized blocks (`0.0273 N`
     vs. invalid `b' = ⌈log₂ N⌉` `Θ(N log² N)` `68.0 N` blowup witness).
2. **Fischer–Heun '06/'11 Optimal `2n + o(n)`-Bit Array-Free RMQ & Cell-Probe Separation (`Section 2`):**
   - Connects `fh11_2n_plus_little_o_and_catalan_tightness`, `fhQuery_array_free_exact`, and
     `fh11_catalan_lower_bound` (`2n - (3/2) log₂ n - O(1)`) against live
     `GM07SuccinctRedundancyLBTheorem` (`PrefixParity` `r = 0, t = 1` vs. systematic `n ≤ 24(r + 1)`
     vs. `PolyEval` LB), `CompressedIndexingAndSuccinctRankLBAtlas` (`Pătrașcu–Viola '10` `r = Ω(n/w)`
     and `Golynski '07` word-packed systematic `rank₁` LB vs. `Pătrașcu '08` / `Clark '96` `o(n)` `rank₁`).
3. **Peano-Free Unconditional & Isolated Peano-Gated Barrier Capstones (`Section 3`):**
   - Packages the entire LCA/RMQ/Fischer–Heun + `TreeContraction` + `GM07` + `CompressedIndexing`
     atlas unconditionally alongside **all four Peano-free barriers** (Relativization, Natural Proofs,
     Algebrization, and Second-Order Bounded Arithmetic `V⁰`/`VTC⁰`/`VNC¹`), and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single capstone
     theorem `lca_rmq_succinct_and_four_barriers_peano_capstone`.

## External Formalization Credits & Deductions

- Discharges the open `facebookresearch/atlas-lean` specification in
  `WantedExt/ComputerScience/LowestCommonAncestorWanted.lean` (`L53-L68`,
  `lowest_common_ancestor_of_depth_minimum`) and complements `atlas-lean`'s `EulerTourTree/Depth.lean`,
  `SparseTable.lean` (`<O(n log n), O(1)>`), and `CartesianTree.lean` with full `<O(n), O(1)>`
  and `2n + o(n)`-bit array-free RMQ.
- Deducts `mahdi-jfri/MinCostFlowAlmostLinear` (`ProgLca.lean`, `AncestorQuery.lean`, `Lca.lean`), which
  provides `O(log n)`-query LCA, against `<O(n), O(1)>` sequential Word-RAM (`Harel–Tarjan '84`,
  `Schieber–Vishkin '88`, `Bender–Farach-Colton '00`, `Fischer–Heun '11`) and `<O(α(n)) time, O(n) work,
  O(1) query>` deterministic CRCW PRAM preprocessing (`Berkman–Vishkin '93`).
-/

set_option autoImplicit false

namespace PNP.LinearTimeConstantLCARMQAtlas

open PNP.HarelTarjan84SchieberVishkin88LCACore
open PNP.HarelTarjan84SchieberVishkin88LCACore.Tree
open PNP.BenderFarachColton00PlusMinusRMQCore
open PNP.FischerHeun11SuccinctRMQTheorem

/-! ## Section 1: Sequential, PRAM, and Rake–Compress Tree Contraction Bridges -/

/-- **Bridge 1 (`lca_rmq_and_rake_compress_parallel_bridge`):**
Unifies all sequential `<O(n), O(1)>` and parallel `<O(α(n)) time, O(n) work>` LCA/RMQ theorems across
Modules 1–2 (discharging `atlas-lean` `LowestCommonAncestorWanted.lean` and superseding `O(log n)`
binary-lifting LCA) with live `PNP.TreeContraction` parallel `RAKE`-and-`COMPRESS` and
`PNP.CompressedIndexingAndSuccinctRankLBAtlas.slp_heavy_path_and_rake_compress_log_depth_bridge`. -/
theorem lca_rmq_and_rake_compress_parallel_bridge :
    -- (1) Discharge of `atlas-lean` `LowestCommonAncestorWanted.lean` (`L53-L68`):
    (∀ {V : Type} [DecidableEq V] (t : HarelTarjan84SchieberVishkin88LCACore.Tree V), Valid t →
      ∀ u v : V, u ∈ vertices t → v ∈ vertices t →
        let E := depthTour 0 t
        let a := min ((tour t).idxOf u) ((tour t).idxOf v)
        let b := max ((tour t).idxOf u) ((tour t).idxOf v)
        let IsMinimum := fun i : Fin E.length =>
          a ≤ i.val ∧ i.val ≤ b ∧ ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b → (E.get i).2 ≤ (E.get j).2
        (tour t).idxOf u < E.length ∧ (tour t).idxOf v < E.length ∧
          ∃ w : V, IsLowestCommonAncestor t u v w ∧ (∃ i : Fin E.length, IsMinimum i) ∧
            ∀ i : Fin E.length, IsMinimum i → (E.get i).1 = w) ∧
    -- (2) Harel–Tarjan '84 & Schieber–Vishkin '88 `<O(n), O(1)>` Word-RAM LCA + `2^lightDepth ≤ n`:
    (∀ {V : Type} [DecidableEq V] (t : HarelTarjan84SchieberVishkin88LCACore.Tree V), Valid t →
      (∀ x ∈ vertices t, 2 ^ lightDepth t x ≤ t.size ∧ lightDepth t x ≤ Nat.log2 t.size) ∧
      (htPreprocess t).verts.size = t.size ∧ (htPreprocess t).wordSpace ≤ 6 * t.size ∧
      (htPreprocess t).prepSteps ≤ 12 * t.size ∧ htQueryOpCount ≤ 16 ∧
      (svPreprocess t).wordSpace ≤ 7 * t.size ∧ svQueryOpCount ≤ 16 ∧
      (∀ u v : V, u ∈ vertices t → v ∈ vertices t →
        IsLowestCommonAncestor t u v (htQuery (htPreprocess t) u v) ∧
        IsLowestCommonAncestor t u v (svQuery (svPreprocess t) u v))) ∧
    -- (3) Berkman–Vishkin '93 deterministic `<O(α(n)) time, O(n) work, O(1) query>` CRCW PRAM:
    (ack 3 2 = 29 ∧ alphaAck 29 ≤ 3 ∧ (∀ n ≤ 65536, alphaAck n ≤ 4) ∧
      ∀ {V : Type} [DecidableEq V] (t : HarelTarjan84SchieberVishkin88LCACore.Tree V), Valid t →
        let E := depthTour 0 t
        let S := bv93Schedule (fun i => if h : i < E.length then (E[i]).2 else 0) E.length
        S.parallelTime ≤ 3 * alphaAck E.length + 1 ∧ S.totalWork ≤ 5 * E.length + 6) ∧
    -- (4) GBT '84 Cartesian equivalence + BFC '00 `±1`-RMQ (`b = ⌊(1/2) log₂ N⌋`, `0.0273 N` vs `68.0 N`):
    ((∀ (A : Nat → Nat) (n : Nat),
        cartesianStackWork A n ≤ 2 * n ∧ buildCartesianStack A n = buildCartesianRec A 0 n) ∧
      (∀ {N : Nat}, 1 ≤ N →
        Nat.log2 N / 2 = Nat.floor ((1 / 2 : Real) * Real.logb 2 N) ∧
        fourRussiansEntries (bfcBlockSize N) ≤ N ∧ bfcMacroTableWords N ≤ 4 * N ∧
        (4 ≤ N → ((2 ^ bfcBlockSize N : Nat) : Real) ≤ Real.sqrt N)) ∧
      ((fourRussiansEntries (bfcBlockSize (2 ^ 17)) : Real) / ((2 ^ 17 : Nat) : Real) = 7 / 256 ∧
        (fourRussiansEntries (Nat.log2 (2 ^ 17)) : Real) / ((2 ^ 17 : Nat) : Real) = 68)) ∧
    -- (5) Live `PNP.TreeContraction` parallel `RAKE`-and-`COMPRESS` & SLP heavy-path contraction:
    ((∀ {α β : Type} (alg : PNP.TreeContraction.ContractionAlg α β) (T : PNP.TreeContraction.BinTree α β),
        (PNP.TreeContraction.rakeCompressIter alg
          (PNP.TreeContraction.rakeCompressRounds T.size) T).size = 1 ∧
        PNP.TreeContraction.rakeCompressTotalWork alg
          (PNP.TreeContraction.rakeCompressRounds T.size) T ≤ 7 * T.size + 3) ∧
      (∀ C M : Nat, ∃ k : Nat, M * (C * (k + 1)) <
        PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore.rytter03SizeBound (k + 1) (2 ^ k))) := by
  refine ⟨fun t hv u v hu hv' => lowest_common_ancestor_of_depth_minimum t hv u v hu hv',
    fun t hv => ?_, ?_, ?_, ?_⟩
  · have hht := htPreprocess_space_and_time_linear t
    have hsv := svPreprocess_space_and_query_ops t
    exact ⟨fun x hx => heavyPath_lightDepth_le_log2 t hv x hx,
      hht.1, hht.2.1, hht.2.2, htQuery_ops_constant.2, hsv.1, hsv.2,
      fun u v hu hv' => ⟨ht84_lca_correct t hv u v hu hv', sv88_lca_correct t hv u v hu hv'⟩⟩
  · exact ⟨alphaAck_concrete_bounds.1, alphaAck_concrete_bounds.2.1, alphaAck_concrete_bounds.2.2,
      fun t hv => ⟨(bv93_euler_tour_lca_bridge t hv).1, (bv93_euler_tour_lca_bridge t hv).2.1⟩⟩
  · refine ⟨fun A n => ⟨(gbt84_stack_linear_work A n).2, gbt84_cartesian_equivalence A n⟩,
      fun hN => ⟨(bfcBlockSize_eq_floor_half_log2 hN).1, (bfc_linear_preprocessing_bound hN).1,
        (bfc_linear_preprocessing_bound hN).2.1, (two_pow_bfcBlockSize_le_sqrt hN).2⟩,
      bfc_half_log_vs_full_log_blowup_witness.2.2.2.2.1,
      bfc_half_log_vs_full_log_blowup_witness.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨fun alg T =>
        ⟨PNP.TreeContraction.rakeCompress_terminates_log alg T le_rfl,
         PNP.TreeContraction.rakeCompressTotalWork_le alg T⟩,
      PNP.CompressedIndexingAndSuccinctRankLBAtlas.slp_heavy_path_and_rake_compress_log_depth_bridge.2.1⟩

/-! ## Section 2: Fischer–Heun '06/'11 Succinct RMQ vs. `GM07` & `Rank₁` Cell-Probe Bounds -/

/-- **Bridge 2 (`fischer_heun_vs_succinct_rank_gm07_pv10_bridge`):**
Connects Fischer–Heun '06/'11's array-free `2n + o(n)`-bit `O(1)` RMQ and matching
`2n - (3/2) log₂ n - O(1)` Catalan lower bound with live `PNP.GM07SuccinctRedundancyLBTheorem`
(non-systematic `PrefixParity` `r = 0, t = 1` vs. systematic `n ≤ 24(r + 1)` vs. `PolyEval`),
`Pătrașcu–Viola '10` non-systematic `Rank₁` (`r = Ω(n / w)`), `Golynski '07` word-packed systematic
`Rank₁`, and `Pătrașcu '08` / `Clark '96` `o(n)` `rank₁`/`select₁` directories. -/
theorem fischer_heun_vs_succinct_rank_gm07_pv10_bridge :
    -- (1) Array RMQ equivalence ↔ Cartesian tree bijection & Catalan `2n - (3/2) log₂ n - O(1)` LB:
    ((∀ (A B : Nat → Nat) (n : Nat),
        ArrayRMQEquiv A B n ↔ buildCartesianRec A 0 n = buildCartesianRec B 0 n) ∧
      (∀ {n S : Nat}, 1 ≤ n → RMQEncoder n S →
        catalan n ≤ 2 ^ S ∧ 2 ^ (4 * n) ≤ 2 ^ (2 * S + 5) * n ^ 3 ∧
        (2 : Real) * n - (3 / 2 : Real) * Real.logb 2 n - 5 / 2 ≤ (S : Real))) ∧
    -- (2) Array-free `O(1)` `fhQuery` on `(2n + 2)`-bit `bp` + `2n + o(n)` asymptotic upper bound:
    ((∀ (A : Nat → Nat) {n l r : Nat}, 1 ≤ n → l ≤ r → r < n →
        fhQuery (fhBuild A n).bp l r = rangeMinIdx A l r ∧ (fhBuild A n).bp.length = 2 * n + 2) ∧
      (∀ ε : Real, 0 < ε → ∃ n₀ : Nat, ∀ n ≥ n₀,
        (fhAuxBits n : Real) ≤ ε * (n : Real) ∧ (fhTotalBits n : Real) ≤ (2 + ε) * (n : Real))) ∧
    -- (3) Live `GM07` (`PrefixParity` `r = 0` vs. systematic LB) & `PV10` / `Golynski '07` `Rank₁` bounds:
    (∀ n : Nat,
      PNP.GM07SuccinctCellProbeCore.HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
      Nonempty (PNP.GM07SuccinctCellProbeCore.SuccinctDS
        (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1
        (PNP.GM07CodeRedundancyTradeoffCore.prefixParityTarget n))) ∧
    (∀ (n r : Nat), 8 ≤ n →
      PNP.GM07SuccinctCellProbeCore.SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1
        (PNP.GM07CodeRedundancyTradeoffCore.prefixParityTarget n) →
      n ≤ 24 * (r + 1)) ∧
    ((∀ n s w r : Nat, 1 ≤ w →
        PNP.GM07SuccinctCellProbeCore.SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1
          (PNP.GM07CodeRedundancyTradeoffCore.bitRankTarget n) →
        PNP.GM07SuccinctCellProbeCore.HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r →
        n ≤ 4 * (w + 33) * r + (w + 32)) ∧
      (∀ m w r t : Nat, 30 ≤ w → 1 ≤ t → 8 * t ≤ m →
        PNP.GM07SuccinctCellProbeCore.SystematicDS m (Fin (2 ^ w)) (Fin (m * w)) Nat
          (Fin (2 ^ r)) t (PNP.CompressedIndexingAndSuccinctRankLBAtlas.wordBitRankTarget m w) →
        (m * w) * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1))) ∧
    -- (4) Concrete witness uniting `fhQuery` on `A = [3, 1, 4, 2]` with `catalan 4 = 14`:
    (let A : Nat → Nat := fun i => match i with | 0 => 3 | 1 => 1 | 2 => 4 | _ => 2;
      (fhBuild A 4).bp.length = 10 ∧
      fhQuery (fhBuild A 4).bp 0 3 = 1 ∧ fhQuery (fhBuild A 4).bp 0 0 = 0 ∧
      fhQuery (fhBuild A 4).bp 2 3 = 3 ∧ catalan 4 = 14) := by
  refine ⟨⟨rmqEquiv_iff_cartesian_eq, fun hn ds => fh11_catalan_lower_bound hn ds⟩,
    ⟨fun A {_ _ _} hn hlr hrn => fhQuery_array_free_exact A hn hlr hrn,
     fh11_2n_plus_little_o_and_catalan_tightness.2.1⟩,
    PNP.GM07SuccinctRedundancyLBTheorem.gm07_systematic_vs_nonsystematic_separation.1,
    PNP.GM07SuccinctRedundancyLBTheorem.gm07_systematic_vs_nonsystematic_separation.2.2.1,
    ⟨PNP.CompressedIndexingAndSuccinctRankLBAtlas.gm07_vs_pv10_nonsystematic_parity_vs_rank_chasm.2.2.1,
     PNP.CompressedIndexingAndSuccinctRankLBAtlas.gm07_vs_pv10_nonsystematic_parity_vs_rank_chasm.2.2.2⟩,
    fh11_concrete_verification_witness⟩

/-! ## Section 3: Unconditional Peano-Free Atlas & Isolated `[Consistent Peano]` Capstone -/

/-- **Unconditional Peano-Free Synthesis (`lca_rmq_succinct_and_peano_free_barriers_atlas`):**
Master **Peano-consistency-free** theorem combining:
1. Full sequential/PRAM LCA/RMQ & parallel `RAKE`-and-`COMPRESS` (`Bridge 1`);
2. Array-free `2n + o(n)`-bit Fischer–Heun '06/'11 RMQ, Catalan LB, `GM07`, and `Rank₁` (`Bridge 2`);
3. Full `CompressedIndexingAndSuccinctRankLBAtlas.compressed_indexing_and_succinct_rank_unconditional_atlas`;
4. **All 4 Peano-free complexity barriers:** Relativization & Algebrization
   (`three_barriers_p_vs_np_synthesis`), Razborov–Rudich Natural Proofs + anti-large trigger
   (`switchedHardTable_collapses_iff`), Second-Order Bounded Arithmetic
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`), and Choice-Free Constructive Circuit Lower
   Bounds + 7-Way Equivalence (`unconditional_constructive_separations_choice_free` &
   `seven_way_not_inP_satWord_equivalence`). -/
theorem lca_rmq_succinct_and_peano_free_barriers_atlas :
    -- (1) Full LCA/RMQ/BFC/TreeContraction pipeline & Fischer–Heun/GM07/Rank₁ bridge:
    (∀ {V : Type} [DecidableEq V] (t : HarelTarjan84SchieberVishkin88LCACore.Tree V), Valid t →
      ∀ u v : V, u ∈ vertices t → v ∈ vertices t →
        IsLowestCommonAncestor t u v (htQuery (htPreprocess t) u v) ∧
        IsLowestCommonAncestor t u v (svQuery (svPreprocess t) u v) ∧
        (let E := depthTour 0 t
         bv93Schedule (fun i => if h : i < E.length then (E[i]).2 else 0) E.length).parallelTime ≤
          3 * alphaAck (depthTour 0 t).length + 1) ∧
    (∀ (A : Nat → Nat) {n l r : Nat}, 1 ≤ n → l ≤ r → r < n →
      fhQuery (fhBuild A n).bp l r = rangeMinIdx A l r ∧ (fhBuild A n).bp.length = 2 * n + 2) ∧
    (∀ ε : Real, 0 < ε → ∃ n₀ : Nat, ∀ n ≥ n₀,
      (fhAuxBits n : Real) ≤ ε * (n : Real) ∧ (fhTotalBits n : Real) ≤ (2 + ε) * (n : Real)) ∧
    -- (2) Live `TreeContraction`, `GM07`, and `CompressedIndexingAndSuccinctRankLBAtlas` (Peano-free):
    (∀ {α β : Type} (alg : PNP.TreeContraction.ContractionAlg α β) (T : PNP.TreeContraction.BinTree α β),
      (PNP.TreeContraction.rakeCompressIter alg
        (PNP.TreeContraction.rakeCompressRounds T.size) T).size = 1 ∧
      PNP.TreeContraction.rakeCompressTotalWork alg
        (PNP.TreeContraction.rakeCompressRounds T.size) T ≤ 7 * T.size + 3) ∧
    (∀ (n p s w r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      PNP.GM07SuccinctCellProbeCore.SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t
        (PNP.GM07SuccinctCellProbeCore.polyEvalTarget n p) →
      PNP.GM07SuccinctCellProbeCore.HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    -- (3) Barrier I & III — Relativization, Natural Proofs, and Algebrization (`three_barriers_p_vs_np_synthesis`):
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleCircuit.Sat A x)) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    -- (4) Barrier II — Razborov–Rudich Natural Proofs & explicit anti-large trigger equivalence:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ n : Nat, 4 ≤ n →
      (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
          n (2 ^ n - 1) ↔
        PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)) ∧
    -- (5) Barrier IV — `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing, `LZ78`/`Rank/Select`, & choice-free Kannan + 7-way `SAT`:
    ((∀ (lenTerm : ParisWilkieAC0FregeIndependence.NumTerm) fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤
            lenTerm.evalLen (fun _ => 0) (ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
      (∀ {α : Type} [DecidableEq α] (a : α) (k : Nat),
        (BHHILR21GrammarApproxLowerBoundCore.lz78Parse
          (List.replicate (k * (k + 1) / 2) a)).length = k) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔ ¬ SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  have hb1 := lca_rmq_and_rake_compress_parallel_bridge
  have hb2 := fischer_heun_vs_succinct_rank_gm07_pv10_bridge
  have hcomp :=
    PNP.CompressedIndexingAndSuccinctRankLBAtlas.compressed_indexing_and_succinct_rank_unconditional_atlas
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7w := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨fun t hv' u v hu hv2 =>
      ⟨(hb1.2.1 t hv').2.2.2.2.2.2.2 u v hu hv2 |>.1,
       (hb1.2.1 t hv').2.2.2.2.2.2.2 u v hu hv2 |>.2,
       (hb1.2.2.1.2.2.2 t hv').1⟩,
    hb2.2.1.1, hb2.2.1.2, hb1.2.2.2.2.1,
    PNP.GM07SuccinctRedundancyLBTheorem.gm07_nonsystematic_succinct_barrier.1,
    h3b.1.2.2, ⟨h3b.2.2.2.2.2.1, h3b.2.2.2.2.2.2⟩,
    fun F hSec P => h3b.2.1.1 F hSec P,
    fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn,
    ⟨hv.2.1, hcomp.2.2.2.2.1, hcf.2.1, h7w.1⟩⟩

section
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Consistency Capstone (`lca_rmq_succinct_and_four_barriers_peano_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
capstone theorem, uniting our complete optimal LCA/RMQ/Fischer–Heun/TreeContraction/Rank₁ atlas
with live `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem lca_rmq_succinct_and_four_barriers_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {V : Type} [DecidableEq V] (t : HarelTarjan84SchieberVishkin88LCACore.Tree V), Valid t →
      ∀ u v : V, u ∈ vertices t → v ∈ vertices t →
        IsLowestCommonAncestor t u v (htQuery (htPreprocess t) u v) ∧
        IsLowestCommonAncestor t u v (svQuery (svPreprocess t) u v)) ∧
    (∀ (A : Nat → Nat) {n l r : Nat}, 1 ≤ n → l ≤ r → r < n →
      fhQuery (fhBuild A n).bp l r = rangeMinIdx A l r ∧ (fhBuild A n).bp.length = 2 * n + 2) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hfree := lca_rmq_succinct_and_peano_free_barriers_atlas
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  exact ⟨fun t hv u v hu hv2 =>
      ⟨(hfree.1 t hv u v hu hv2).1, (hfree.1 t hv u v hu hv2).2.1⟩,
    hfree.2.1,
    ⟨h3p.2.1, h3p.2.2.1, h3p.2.2.2.1⟩,
    hgb.2.2.1.1,
    hgb.2.2.2.2.2.2⟩

end

end PNP.LinearTimeConstantLCARMQAtlas
