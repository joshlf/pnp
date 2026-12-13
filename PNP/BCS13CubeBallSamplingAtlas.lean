/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCS13SymmetricChainCore
import PNP.BCS13BiLipschitzCubeBallTheorem
import PNP.BCS13TC0UniformityAndSamplingCore
import PNP.WeightedVsMajorityThresholdGHR92Atlas
import PNP.FiniteMonoidsNC1BT88Atlas
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Grand Atlas: Bi-Lipschitz Cube-to-Ball Bijections, `TC⁰` Uniformity & Sampling (BCS13)

This zero-direct-Mathlib synthesis module integrates the complete three-module formalization of
Itai Benjamini, Gil Cohen, and Igor Shinkar, *Bi-Lipschitz Bijection between the Boolean Cube and
the Hamming Ball* (`https://arxiv.org/abs/1310.2017`, FOCS '14 `doi:10.1109/focs.2014.17`,
*Israel J. Math.* '16 `doi:10.1007/s11856-016-1302-0`) with the repository's `NC⁰`/`AC⁰`/`TC⁰`
lower-bound, threshold-invariance, aperiodic-monoid, and classical barrier infrastructure:

1. **DTK Symmetric Chain Partition & Explicit Dyck `TC⁰` (`PNP.BCS13SymmetricChainCore`):**
   - Confluence (`dtkStep_diamond`) and terminal uniqueness (`dtkReach_eq_dtkFinish`) of
     `10`-marking `dtkMark`, three-stage prefix–suffix commutation (`dtkMark_three_stage`),
     Dyck-interval equivalence (`dtkMark_isMarked_iff_dyck`, `dtkMark_isMarked_iff_one_sided`), and
     the explicit depth-3 unit-weight `TC0Circuit` `dtkMarkedBitTC0Circuit` (no external black box);
   - Monotone symmetric chain partition `dtkPartition` (`SymChainPartition`) with exact chain census
     (`claim4_1_chain_count`) and unmarked `(a, b)` / `a`-zero counts (`corollary4_2_part1`,
     `corollary4_2_part2`).
2. **Bi-Lipschitz Cube-to-Ball Bijections (`PNP.BCS13BiLipschitzCubeBallTheorem`):**
   - Bijection `ψ : {0,1}ⁿ → B_n` (`claim2_2_bcsPsi_bijective`), partial-marking locality
     (`Claim 2.3`), `maxStretch(ψ) ≤ 4` (`claim2_4_bcsPsi_lipschitz`), and the repaired inverse
     bound `maxStretch(ψ⁻¹) ≤ 5` (`claim2_5_bcsPsiInv_lipschitz`) valid for both `z_{n+1} ∈ {0, 1}`
     under `b + d + 2*z_{n+1} > a + c + 1` and all `a ≥ 0`, yielding `Theorem 1` (`(4, 5)`-bi-Lipschitz),
     `Corollary 1.2` (`[1/5, 4]`), and `Corollary 1.3` (`(1/20, 20)`-transitivity on `B_n`);
   - Strictly scoped `Theorem 2` (`φ`): bijection and proved `maxStretch(φ) ≤ 3`
     (`theorem2_bcsPhi_bijective`, `theorem2_bcsPhi_lipschitz`) with `n = 4` tightness witness
     `theorem2_bcsPhi_maxStretch_witness_n4` and `n = 6` inverse counterexample
     `theorem2_bcsPhiInv_counterexample_n6` (`maxStretch(φ⁻¹) ≥ 6 > 5`; `avgStretch(φ⁻¹) = 2 + o(1)`
     is omitted).
3. **Uniform `TC⁰` Circuits, Pure-`AC⁰` Separation & Sampling (`PNP.BCS13TC0UniformityAndSamplingCore`):**
   - Depth-`≤ 7`, size-`≤ 5 * (n + 2)³`, weight-`≤ 2` `TC0Circuit` realizations for `ψ` and `ψ⁻¹`,
     `InTC0 bcsPsiFirstBitLang` / `bcsPsiLastBitLang`, and clocked `Type 0` `BMPolyTimeFn` algorithms
     and uniform circuit compilers (`Prop 1.5`);
   - Polarity-repaired `Prop 3.1` and `Remark 3.2` (`rPaper_and_rFixedAt_spec`,
     `remark3_2_rPaper_polarity_n3`), projection reductions `MAJ ≤_proj ψ_j` (`IsProjRed`), and
     exponential pure-`AC⁰` lower bounds (`bcsPsiLastBitLang_not_pure_ac0`,
     `bcsPsiFirstBitLang_not_pure_ac0`, `bcsPsiCoordLang_not_pure_ac0`,
     `bcsPsiLastBitLang_pure_ac0_size_lb`);
   - Repaired `Prop 1.4` coordinate bias (`1 / 2ⁿ` normalization, `n = 2` refutation of `1 / 2^{n+1}`,
     and `Pr[ψ_i(x) ≠ x_i] ≤ 1 / √n ≤ 2 / √n`).
4. **Cross-Atlas Bridges & Isolated Peano Capstone:**
   - Bridges `BCS13` directly to `AAR98AC0AndNC0ReductionModelCore` (`IsNC0Red`, `IsAC0Red`),
     `Boppana97AC0AvgSensTheorem` / `AC0AverageSensitivityBoppana97Atlas`,
     `WeightedVsMajorityThresholdGHR92Atlas` (`InRealTC0 ↔ InHatTC0 ↔ InUnweightedMajTC0 ↔ InTC0`),
     `FiniteMonoidsNC1BT88Atlas` (`bcsPsiLastBitLang` / `bcsPsiFirstBitLang` / `bcsPsiCoordLang`
     incomputability by polynomial-length finite aperiodic monoid programs), and
     `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`, followed by the sole
     declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Scope Boundary

All complexity upper/lower bounds and bi-Lipschitz guarantees pertain strictly to explicit finite
Boolean cubes/balls, `TC0Circuit`, pure `AC0Circuit`, `NC0FnFamily`, `MonoidProgram`, and clocked
`BinaryMachine` models. Unrelativized `P` vs. `NP` and classical `PA`/`S¹₂` circuit-lower-bound
provability remain completely open and neutral.
-/

set_option autoImplicit false

namespace PNP.BCS13CubeBallSamplingAtlas

open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0AverageSensitivityBoppana97Atlas (majWord)
open PNP.AAR98AC0AndNC0ReductionModelCore
  (IsNC0Red IsAC0FixedRed IsAC0Red projRed_imp_nc0Red nc0Red_imp_ac0FixedRed nc0Red_imp_ac0Red)
open PNP.GHRThresholdDepthHierarchyTheorem (InRealTC0 InHatTC0 InUnweightedMajTC0)
open PNP.BCS13SymmetricChainCore
open PNP.BCS13BiLipschitzCubeBallTheorem
open PNP.BCS13TC0UniformityAndSamplingCore

/-! ## Section 1: Kernel `decide` Sanity Checks & Repair Witnesses (`[BCS13-E1..E5]`) -/

/-- Exact kernel `decide` sanity check for `Claim 2.2` and `Theorem 2` across all `16` strings of
`{0,1}⁴`: `ψ⁻¹(ψ(x)) = x`, `ψ(x) ∈ B₄`, `φ⁻¹(φ(x)) = x`, `φ(x) ∈ B₄`, and `dtkMark` agrees with
the inline Dyck `TC⁰` predicate `isDtkMarkedDyck` (`[BCS13-E3]`). -/
theorem bcs13_exhaustive_n4_cube_ball_witness :
    (wordsOfLen 4).all (fun x =>
      decide (bcsPsiInvList (bcsPsiList x) = x ∧ inHammingBallBool 4 (bcsPsiList x) = true ∧
        bcsPhiInvList (bcsPhiList x) = x ∧ inHammingBallBool 4 (bcsPhiList x) = true)) = true ∧
    (wordsOfLen 4).all (fun x =>
      decide ((dtkMark x).map MarkedBit.marked =
        List.ofFn (fun i : Fin 4 => isDtkMarkedDyck x i.1))) = true := by
  decide

/-- Exact kernel `decide` witness verifying `dtkMarkedBitTC0Circuit` and `bcsPsiCoordTC0Circuit`
at `n = 4` on Dyck-marked (`[1, 1, 0, 0]`) and unmarked (`[0, 0, 1, 1]`) inputs (`[BCS13-E3]`). -/
theorem bcs13_tc0_circuit_eval_n4_witness :
    (dtkMarkedBitTC0Circuit 4 1).eval [true, true, false, false] = true ∧
    (dtkMarkedBitTC0Circuit 4 1).eval [false, false, true, true] = false ∧
    (bcsPsiCoordTC0Circuit 4 2).eval [true, true, false, false] = false ∧
    (bcsPsiCoordTC0Circuit 4 1).eval [false, false, true, true] = true := by
  decide

/-- Exhaustive kernel `decide` verification of `[BCS13-E2]` polarity repair across all `8` inputs
of `{0,1}³`: `ψ_{3n+2}(rPaper x) = majWord x`, `ψ₀(rPaper x) = !majWord x` (polarity inversion),
and `ψ₀(rFixedAt 0 x) = majWord x`. -/
theorem bcs13_polarity_repair_n3_witness :
    (wordsOfLen 3).all (fun x =>
      decide (bcsPsiLastBitLang (rPaper x) = majWord x ∧
        bcsPsiFirstBitLang (rPaper x) = !majWord x ∧
        bcsPsiFirstBitLang (rFixedAt 0 x) = majWord x)) = true := by
  decide

/-- Exact kernel `decide` check for repaired `Prop 1.4` counts at `n = 2` (`badCount 2 0 = 1`,
`badCount 2 1 = 1`), matching `badProb 2 0 = 1/4 ≠ 1/8` (`[BCS13-E4]`). -/
theorem bcs13_prop14_badCount_n2_witness :
    badCount 2 0 = 1 ∧ badCount 2 1 = 1 := by
  decide

/-- Repaired `[BCS13-E1a/E1b]` and strictly scoped `[BCS13-E5]` boundary controls:
1. `claim2_5_boundary_refutation`: `(0,0,0,1,false)` satisfies `b + d ≥ a + c` yet `010 ∉ B₂`;
2. `claim2_5_a_zero_witness`: `a = 0` inverse distance `2 ≤ 5` at `n = 4`;
3. `claim2_5_witness_dist_five`: tight `maxStretch(ψ⁻¹) = 5` at `n = 8, z_{n+1} = false`;
4. `theorem2_bcsPhi_maxStretch_witness_n4` & `theorem2_bcsPhiInv_counterexample_n6`:
   tight `maxStretch(φ) = 3` at `n = 4` vs. `maxStretch(φ⁻¹) ≥ 6 > 5` at `n = 6` (explaining why
   `Theorem 2` is strictly scoped to `maxStretch(φ) ≤ 3`). -/
theorem bcs13_repair_and_scope_controls :
    (type_of% @claim2_5_boundary_refutation) ∧
    (type_of% @claim2_5_a_zero_witness) ∧
    (type_of% @claim2_5_witness_dist_five) ∧
    (type_of% @claim2_4_witness_dist_four) ∧
    (type_of% @remark3_2_rPaper_polarity_n3) ∧
    (type_of% @badProb_n2_refutes_one_over_pow_two_succ) ∧
    (type_of% @theorem2_bcsPhi_maxStretch_witness_n4) ∧
    (type_of% @theorem2_bcsPhiInv_counterexample_n6) :=
  ⟨claim2_5_boundary_refutation,
   claim2_5_a_zero_witness,
   claim2_5_witness_dist_five,
   claim2_4_witness_dist_four,
   remark3_2_rPaper_polarity_n3,
   badProb_n2_refutes_one_over_pow_two_succ,
   theorem2_bcsPhi_maxStretch_witness_n4,
   theorem2_bcsPhiInv_counterexample_n6⟩

/-! ## Section 2: Cross-Atlas Bridges (`AAR98`, `Boppana97`, `GHR92`, `BT88`, & Four Barriers) -/

/-- **Bridge 1 (`AAR98` + `Boppana97` + `ThresholdAndNaturalProofsFrontier`):**
Lifts `Prop 3.1` projection reductions `majWord ≤_proj ψ_j` through `AAR98AC0AndNC0ReductionModelCore`
(`IsNC0Red`, `IsAC0FixedRed`, `IsAC0Red`), pairing `bcsPsiFirstBitLang` / `bcsPsiLastBitLang ∈ TC⁰`
and `bcsPsi* ∉ InPureAC0` with `AC0AverageSensitivityBoppana97Atlas.boppana97_maj_tc0_vs_pure_ac0`
and `Boppana97AC0AvgSensTheorem.boppana97_majority_ac0_exp_size_lb`. -/
theorem bcs13_aar98_boppana_pure_ac0_bridge :
    (IsNC0Red majWord bcsPsiLastBitLang ∧ IsAC0FixedRed majWord bcsPsiLastBitLang ∧
      IsAC0Red majWord bcsPsiLastBitLang) ∧
    (IsNC0Red majWord bcsPsiFirstBitLang ∧ IsAC0Red majWord bcsPsiFirstBitLang) ∧
    (∀ j : Nat, IsNC0Red majWord (bcsPsiCoordLang j) ∧ IsAC0Red majWord (bcsPsiCoordLang j)) ∧
    (PNP.ThresholdAndNaturalProofsFrontier.InTC0 bcsPsiFirstBitLang ∧
      PNP.ThresholdAndNaturalProofsFrontier.InTC0 bcsPsiLastBitLang ∧
      ¬ InPureAC0 bcsPsiFirstBitLang ∧ ¬ InPureAC0 bcsPsiLastBitLang ∧
      ∀ j : Nat, ¬ InPureAC0 (bcsPsiCoordLang j)) ∧
    (type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_maj_tc0_vs_pure_ac0) ∧
    (type_of% @PNP.Boppana97AC0AvgSensTheorem.boppana97_majority_ac0_exp_size_lb) :=
  ⟨⟨projRed_imp_nc0Red majWord_projRed_bcsPsiLastBitLang,
    nc0Red_imp_ac0FixedRed (projRed_imp_nc0Red majWord_projRed_bcsPsiLastBitLang),
    nc0Red_imp_ac0Red (projRed_imp_nc0Red majWord_projRed_bcsPsiLastBitLang)⟩,
   ⟨projRed_imp_nc0Red majWord_projRed_bcsPsiFirstBitLang,
    nc0Red_imp_ac0Red (projRed_imp_nc0Red majWord_projRed_bcsPsiFirstBitLang)⟩,
   fun j =>
     ⟨projRed_imp_nc0Red (majWord_projRed_bcsPsiCoordLang j),
      nc0Red_imp_ac0Red (projRed_imp_nc0Red (majWord_projRed_bcsPsiCoordLang j))⟩,
   ⟨bcsPsiFirstBitLang_in_TC0, bcsPsiLastBitLang_in_TC0,
    bcsPsiFirstBitLang_not_pure_ac0, bcsPsiLastBitLang_not_pure_ac0, bcsPsiCoordLang_not_pure_ac0⟩,
   PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_maj_tc0_vs_pure_ac0,
   @PNP.Boppana97AC0AvgSensTheorem.boppana97_majority_ac0_exp_size_lb⟩

/-- **Bridge 2 (`WeightedVsMajorityThresholdGHR92Atlas` Weight-Invariance):**
Applies GHR '92 `tc0_weight_invariance_iff` to place both `bcsPsiFirstBitLang` and
`bcsPsiLastBitLang` simultaneously in `InRealTC0`, `InHatTC0`, `InUnweightedMajTC0`, and `InTC0`
(separating all four threshold classes from `InPureAC0`), paired with GHR's `parityWord` and
`ip2Word` benchmarks. -/
theorem bcs13_ghr92_tc0_weight_invariance_bridge :
    (InRealTC0 bcsPsiFirstBitLang ∧ InHatTC0 bcsPsiFirstBitLang ∧
      InUnweightedMajTC0 bcsPsiFirstBitLang ∧
      PNP.ThresholdAndNaturalProofsFrontier.InTC0 bcsPsiFirstBitLang ∧
      ¬ InPureAC0 bcsPsiFirstBitLang) ∧
    (InRealTC0 bcsPsiLastBitLang ∧ InHatTC0 bcsPsiLastBitLang ∧
      InUnweightedMajTC0 bcsPsiLastBitLang ∧
      PNP.ThresholdAndNaturalProofsFrontier.InTC0 bcsPsiLastBitLang ∧
      ¬ InPureAC0 bcsPsiLastBitLang) ∧
    (type_of% @PNP.WeightedVsMajorityThresholdGHR92Atlas.tc0_weight_invariance_benchmarks) ∧
    (type_of% @PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas) := by
  have htw :=
    PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas.tc0_weight_invariance.2
  have h1_hat : InHatTC0 bcsPsiFirstBitLang :=
    (htw bcsPsiFirstBitLang).2.2.mpr bcsPsiFirstBitLang_in_TC0
  have h1_real : InRealTC0 bcsPsiFirstBitLang := (htw bcsPsiFirstBitLang).1.mpr h1_hat
  have h1_maj : InUnweightedMajTC0 bcsPsiFirstBitLang := (htw bcsPsiFirstBitLang).2.1.mp h1_hat
  have h2_hat : InHatTC0 bcsPsiLastBitLang :=
    (htw bcsPsiLastBitLang).2.2.mpr bcsPsiLastBitLang_in_TC0
  have h2_real : InRealTC0 bcsPsiLastBitLang := (htw bcsPsiLastBitLang).1.mpr h2_hat
  have h2_maj : InUnweightedMajTC0 bcsPsiLastBitLang := (htw bcsPsiLastBitLang).2.1.mp h2_hat
  exact ⟨⟨h1_real, h1_hat, h1_maj, bcsPsiFirstBitLang_in_TC0, bcsPsiFirstBitLang_not_pure_ac0⟩,
    ⟨h2_real, h2_hat, h2_maj, bcsPsiLastBitLang_in_TC0, bcsPsiLastBitLang_not_pure_ac0⟩,
    PNP.WeightedVsMajorityThresholdGHR92Atlas.tc0_weight_invariance_benchmarks,
    PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas⟩

/-- Any language in `BT88AperiodicMonoidAC0Equiv.InPureAC0` lies in
`BCS13TC0UniformityAndSamplingCore.InPureAC0` via `acc0CircuitToAC0_spec`. -/
theorem bt88_inPureAC0_implies_bcs_inPureAC0 {L : List Bool → Bool}
    (hL : PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 L) : InPureAC0 L := by
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hpure, hev⟩ := hL
  refine ⟨d, A, k, fun n => PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0 (C n),
    fun n => (PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0_spec (C n) (hpure rfl n)).1 (hwf n),
    fun n =>
      (PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.1.trans (hvc n),
    fun n => by
      rw [PNP.AC0AverageSensitivityBoppana97Atlas.IsPureAC0, List.all_eq_true]
      intro g hg
      have hnomod :=
        (PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.2.2.2 g hg
      cases g <;> simp [PNP.AC0AverageSensitivityBoppana97Atlas.ac0GateIsPure] at hnomod ⊢,
    fun n =>
      (PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.1 ▸ hdep n,
    fun n =>
      (PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.2.1 ▸ hsz n,
    fun n x hx =>
      (PNP.BT88AperiodicMonoidAC0Equiv.acc0CircuitToAC0_spec (C n) (hpure rfl n)).2.2.2.2.1 x ▸
        hev n x hx⟩

/-- **Bridge 3 (`FiniteMonoidsNC1BT88Atlas` Algebraic Impossibility):**
Via `bt88_inPureAC0_implies_bcs_inPureAC0` and `finite_monoids_nc1_bt88_atlas`, neither
`bcsPsiFirstBitLang`, `bcsPsiLastBitLang`, nor any `bcsPsiCoordLang j` belongs to
`BT88AperiodicMonoidAC0Equiv.InPureAC0`, hence **no finite aperiodic monoid** computes any of them
in polynomial branching-program length (`PolyMonoidComputes`). -/
theorem bcs13_bt88_aperiodic_monoid_impossibility_bridge :
    (¬ PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 bcsPsiFirstBitLang) ∧
    (¬ PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 bcsPsiLastBitLang) ∧
    (∀ j : Nat, ¬ PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 (bcsPsiCoordLang j)) ∧
    (¬ ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
      PNP.BT88AperiodicMonoidAC0Equiv.AperiodicMonoid M ∧
        PNP.BT88MonoidProgramCore.PolyMonoidComputes M bcsPsiFirstBitLang) ∧
    (¬ ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
      PNP.BT88AperiodicMonoidAC0Equiv.AperiodicMonoid M ∧
        PNP.BT88MonoidProgramCore.PolyMonoidComputes M bcsPsiLastBitLang) ∧
    (∀ j : Nat, ¬ ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
      PNP.BT88AperiodicMonoidAC0Equiv.AperiodicMonoid M ∧
        PNP.BT88MonoidProgramCore.PolyMonoidComputes M (bcsPsiCoordLang j)) ∧
    (type_of% @PNP.FiniteMonoidsNC1BT88Atlas.finite_monoids_nc1_bt88_atlas) := by
  have hbt := PNP.FiniteMonoidsNC1BT88Atlas.finite_monoids_nc1_bt88_atlas.1
  have h1 : ¬ PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 bcsPsiFirstBitLang :=
    fun h => bcsPsiFirstBitLang_not_pure_ac0 (bt88_inPureAC0_implies_bcs_inPureAC0 h)
  have h2 : ¬ PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 bcsPsiLastBitLang :=
    fun h => bcsPsiLastBitLang_not_pure_ac0 (bt88_inPureAC0_implies_bcs_inPureAC0 h)
  have hj : ∀ j : Nat, ¬ PNP.BT88AperiodicMonoidAC0Equiv.InPureAC0 (bcsPsiCoordLang j) :=
    fun j h => bcsPsiCoordLang_not_pure_ac0 j (bt88_inPureAC0_implies_bcs_inPureAC0 h)
  exact ⟨h1, h2, hj, fun hm => h1 ((hbt bcsPsiFirstBitLang).mpr hm),
    fun hm => h2 ((hbt bcsPsiLastBitLang).mpr hm),
    fun j hm => hj j ((hbt (bcsPsiCoordLang j)).mpr hm),
    PNP.FiniteMonoidsNC1BT88Atlas.finite_monoids_nc1_bt88_atlas⟩

/-! ## Section 3: Unified Peano-Free BCS13 Master Package (`BCS13CubeBallSamplingPackage`) -/

/-- **Unified Peano-Free BCS13 Package (`BCS13CubeBallSamplingPackage`):**
Bundles M1 (DTK confluence, Dyck `TC⁰`, `SymChainPartition`, `Claim 4.1`, `Corollary 4.2`), M2
(`Claim 2.2` bijection, `Claim 2.3`, `Claim 2.4`, repaired `Claim 2.5`, `Theorem 1`, `Cor 1.2–1.3`,
strictly scoped `Theorem 2` with `maxStretch(φ) ≤ 3` omitting `avgStretch(φ⁻¹)`), M3 (`Prop 1.5`
`TC⁰` & clocked `BMPolyTimeFn`, `Prop 3.1`/`Remark 3.2` `NC⁰` hardness, repaired `Prop 1.4`),
all cross-atlas bridges (`AAR98`, `Boppana97`, `GHR92`, `BT88`), and the Peano-free four-barrier
fence (`UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`). -/
structure BCS13CubeBallSamplingPackage : Prop where
  -- M1: DTK confluence, Dyck equivalence + depth-3 unit-weight TC⁰, SymChainPartition, Claim 4.1 & Cor 4.2.
  m1_dtk_diamond : type_of% @dtkStep_diamond
  m1_dtk_unique_terminal : type_of% @dtkReach_eq_dtkFinish
  m1_dtk_three_stage : type_of% @dtkMark_three_stage
  m1_dtk_dyck_iff : type_of% @dtkMark_isMarked_iff_dyck
  m1_dtk_one_sided_iff : type_of% @dtkMark_isMarked_iff_one_sided
  m1_dtk_tc0_wellFormed : type_of% @dtkMarkedBitTC0Circuit_wellFormed
  m1_dtk_tc0_depth : type_of% @dtkMarkedBitTC0Circuit_depth_le
  m1_dtk_tc0_weight : type_of% @dtkMarkedBitTC0Circuit_maxAbsWeight_le
  m1_dtk_tc0_spec : type_of% @dtkMarkedBitTC0Circuit_spec
  m1_dtk_partition_perm : ∀ n : Nat, ((dtkPartition n).chains.flatMap SymChain.elems).Perm (wordsOfLen n)
  m1_claim4_1 : type_of% @claim4_1_chain_count
  m1_corollary4_2_part1 : type_of% @corollary4_2_part1
  m1_corollary4_2_part2 : type_of% @corollary4_2_part2
  -- M2: Bi-Lipschitz bijection ψ / ψ⁻¹, Claims 2.2–2.5, Theorem 1, Cor 1.2–1.3, scoped Theorem 2 (φ).
  m2_claim2_2_bijective : type_of% @claim2_2_bcsPsi_bijective
  m2_claim2_3_psi : type_of% @bcsPsi_dist_partial_reduction
  m2_claim2_3_psi_inv : type_of% @bcsPsiInv_dist_partial_reduction
  m2_claim2_3_phi : type_of% @bcsPhi_dist_partial_reduction
  m2_claim2_4_adj : type_of% @claim2_4_bcsPsi_adj_le_four
  m2_claim2_4_lipschitz : type_of% @claim2_4_bcsPsi_lipschitz
  m2_claim2_5_reduced_ball : type_of% @claim2_5_reduced_ball_iff
  m2_claim2_5_adj : type_of% @claim2_5_bcsPsiInv_adj_le_five
  m2_claim2_5_lipschitz : type_of% @claim2_5_bcsPsiInv_lipschitz
  m2_theorem1 : type_of% @theorem1_bcsPsi_biLipschitz
  m2_corollary1_2 : type_of% @corollary1_2_bcsPsi_ratio
  m2_corollary1_3 : type_of% @corollary1_3_ball_transitive
  m2_theorem2_phi_lipschitz : type_of% @theorem2_bcsPhi_lipschitz
  m2_theorem2_phi_bijective : type_of% @theorem2_bcsPhi_bijective
  -- M3: Depth-≤7 TC⁰ circuits, clocked BMPolyTimeFn, Prop 3.1 / Remark 3.2 NC⁰ LB, repaired Prop 1.4.
  m3_psi_tc0_props : type_of% @bcsPsiCoordTC0Circuit_props
  m3_psi_tc0_eval : type_of% @bcsPsiCoordTC0Circuit_eval
  m3_psi_inv_tc0_props : type_of% @bcsPsiInvCoordTC0Circuit_props
  m3_psi_inv_tc0_eval : type_of% @bcsPsiInvCoordTC0Circuit_eval
  m3_first_in_tc0 : type_of% @bcsPsiFirstBitLang_in_TC0
  m3_last_in_tc0 : type_of% @bcsPsiLastBitLang_in_TC0
  m3_bm_dyck : type_of% @bmPolyTimeFn_isDtkMarkedDyck
  m3_bm_psi : type_of% @bmPolyTimeFn_bcsPsiList
  m3_bm_psi_inv : type_of% @bmPolyTimeFn_bcsPsiInvList
  m3_bm_phi : type_of% @bmPolyTimeFn_bcsPhiList
  m3_bm_psi_compiler : type_of% @bmPolyTimeFn_bcsPsiCircuitCompiler
  m3_bm_psi_inv_compiler : type_of% @bmPolyTimeFn_bcsPsiInvCircuitCompiler
  m3_rPaper_rFixedAt_spec : type_of% @rPaper_and_rFixedAt_spec
  m3_maj_proj_last : type_of% @majWord_projRed_bcsPsiLastBitLang
  m3_maj_proj_first : type_of% @majWord_projRed_bcsPsiFirstBitLang
  m3_maj_proj_coord : type_of% @majWord_projRed_bcsPsiCoordLang
  m3_subst_proj_ac0 : type_of% @substProjAC0_spec
  m3_not_pure_ac0_of_proj : type_of% @not_inPureAC0_of_projRed_maj
  m3_last_not_pure_ac0 : type_of% @bcsPsiLastBitLang_not_pure_ac0
  m3_first_not_pure_ac0 : type_of% @bcsPsiFirstBitLang_not_pure_ac0
  m3_coord_not_pure_ac0 : type_of% @bcsPsiCoordLang_not_pure_ac0
  m3_last_pure_ac0_lb : type_of% @bcsPsiLastBitLang_pure_ac0_size_lb
  m3_coord_ne_iff : type_of% @bcsPsi_coord_ne_iff
  m3_badCount_formula : type_of% @badCount_eq_sum_choose
  m3_badProb_tail_bound : type_of% @badProb_le_two_div_sqrt
  -- Repairs, controls, cross-atlas bridges, and Peano-free classical four-barrier fence.
  repair_controls : type_of% @bcs13_repair_and_scope_controls
  aar98_boppana_bridge : type_of% @bcs13_aar98_boppana_pure_ac0_bridge
  ghr92_bridge : type_of% @bcs13_ghr92_tc0_weight_invariance_bridge
  bt88_bridge : type_of% @bcs13_bt88_aperiodic_monoid_impossibility_bridge
  classical_four_barriers :
    type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence

/-- **Master Peano-Free BCS13 Atlas (`bcs13_peano_free_master_atlas`):**
Instantiates `BCS13CubeBallSamplingPackage` unconditionally with zero direct `Mathlib` imports and
zero `Peano` consistency assumptions. -/
theorem bcs13_peano_free_master_atlas : BCS13CubeBallSamplingPackage where
  m1_dtk_diamond := @dtkStep_diamond
  m1_dtk_unique_terminal := @dtkReach_eq_dtkFinish
  m1_dtk_three_stage := @dtkMark_three_stage
  m1_dtk_dyck_iff := @dtkMark_isMarked_iff_dyck
  m1_dtk_one_sided_iff := @dtkMark_isMarked_iff_one_sided
  m1_dtk_tc0_wellFormed := @dtkMarkedBitTC0Circuit_wellFormed
  m1_dtk_tc0_depth := @dtkMarkedBitTC0Circuit_depth_le
  m1_dtk_tc0_weight := @dtkMarkedBitTC0Circuit_maxAbsWeight_le
  m1_dtk_tc0_spec := @dtkMarkedBitTC0Circuit_spec
  m1_dtk_partition_perm := fun n => (dtkPartition n).perm
  m1_claim4_1 := @claim4_1_chain_count
  m1_corollary4_2_part1 := @corollary4_2_part1
  m1_corollary4_2_part2 := @corollary4_2_part2
  m2_claim2_2_bijective := @claim2_2_bcsPsi_bijective
  m2_claim2_3_psi := @bcsPsi_dist_partial_reduction
  m2_claim2_3_psi_inv := @bcsPsiInv_dist_partial_reduction
  m2_claim2_3_phi := @bcsPhi_dist_partial_reduction
  m2_claim2_4_adj := @claim2_4_bcsPsi_adj_le_four
  m2_claim2_4_lipschitz := @claim2_4_bcsPsi_lipschitz
  m2_claim2_5_reduced_ball := @claim2_5_reduced_ball_iff
  m2_claim2_5_adj := @claim2_5_bcsPsiInv_adj_le_five
  m2_claim2_5_lipschitz := @claim2_5_bcsPsiInv_lipschitz
  m2_theorem1 := @theorem1_bcsPsi_biLipschitz
  m2_corollary1_2 := @corollary1_2_bcsPsi_ratio
  m2_corollary1_3 := @corollary1_3_ball_transitive
  m2_theorem2_phi_lipschitz := @theorem2_bcsPhi_lipschitz
  m2_theorem2_phi_bijective := @theorem2_bcsPhi_bijective
  m3_psi_tc0_props := @bcsPsiCoordTC0Circuit_props
  m3_psi_tc0_eval := @bcsPsiCoordTC0Circuit_eval
  m3_psi_inv_tc0_props := @bcsPsiInvCoordTC0Circuit_props
  m3_psi_inv_tc0_eval := @bcsPsiInvCoordTC0Circuit_eval
  m3_first_in_tc0 := bcsPsiFirstBitLang_in_TC0
  m3_last_in_tc0 := bcsPsiLastBitLang_in_TC0
  m3_bm_dyck := bmPolyTimeFn_isDtkMarkedDyck
  m3_bm_psi := bmPolyTimeFn_bcsPsiList
  m3_bm_psi_inv := bmPolyTimeFn_bcsPsiInvList
  m3_bm_phi := bmPolyTimeFn_bcsPhiList
  m3_bm_psi_compiler := bmPolyTimeFn_bcsPsiCircuitCompiler
  m3_bm_psi_inv_compiler := bmPolyTimeFn_bcsPsiInvCircuitCompiler
  m3_rPaper_rFixedAt_spec := @rPaper_and_rFixedAt_spec
  m3_maj_proj_last := majWord_projRed_bcsPsiLastBitLang
  m3_maj_proj_first := majWord_projRed_bcsPsiFirstBitLang
  m3_maj_proj_coord := @majWord_projRed_bcsPsiCoordLang
  m3_subst_proj_ac0 := @substProjAC0_spec
  m3_not_pure_ac0_of_proj := @not_inPureAC0_of_projRed_maj
  m3_last_not_pure_ac0 := bcsPsiLastBitLang_not_pure_ac0
  m3_first_not_pure_ac0 := bcsPsiFirstBitLang_not_pure_ac0
  m3_coord_not_pure_ac0 := @bcsPsiCoordLang_not_pure_ac0
  m3_last_pure_ac0_lb := @bcsPsiLastBitLang_pure_ac0_size_lb
  m3_coord_ne_iff := @bcsPsi_coord_ne_iff
  m3_badCount_formula := @badCount_eq_sum_choose
  m3_badProb_tail_bound := @badProb_le_two_div_sqrt
  repair_controls := bcs13_repair_and_scope_controls
  aar98_boppana_bridge := bcs13_aar98_boppana_pure_ac0_bridge
  ghr92_bridge := bcs13_ghr92_tc0_weight_invariance_bridge
  bt88_bridge := bcs13_bt88_aperiodic_monoid_impossibility_bridge
  classical_four_barriers := PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
The **sole** declaration across all four BCS13 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`bcs13_peano_free_master_atlas`, the `AAR98`/`Boppana97`, `GHR92`, and `BT88` cross-atlas
bridges, `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability neutral. -/
theorem bcs13_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @bcs13_peano_free_master_atlas) ∧
    (type_of% @bcs13_aar98_boppana_pure_ac0_bridge) ∧
    (type_of% @bcs13_ghr92_tc0_weight_invariance_bridge) ∧
    (type_of% @bcs13_bt88_aperiodic_monoid_impossibility_bridge) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨bcs13_peano_free_master_atlas,
   bcs13_aar98_boppana_pure_ac0_bridge,
   bcs13_ghr92_tc0_weight_invariance_bridge,
   bcs13_bt88_aperiodic_monoid_impossibility_bridge,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BCS13CubeBallSamplingAtlas
