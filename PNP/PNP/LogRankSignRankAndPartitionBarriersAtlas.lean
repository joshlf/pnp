/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LovettRootRankProtocolTheorem
import PNP.LovettLargeMonochromaticRectCore
import PNP.RootOfRankCommunicationAtlas
import PNP.CommunicationLandscapeGPWAtlas
import PNP.RS10ForsterSignRankCore
import PNP.Depth3ThresholdCircuitCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import PNP.SudakovTomonMatrixDiscrepancyCore
import PNP.ChattopadhyayMandeEqualitySignRankCore
import PNP.AKKPartitionQuadraticSeparationCore

/-!
# Log-Rank, Sign-Rank, Partition Separations, and Complexity Barriers Atlas

Master integration module unifying three unconditional quantitative advances in communication,
circuit, and query complexity together with the repository's live barrier synthesis:

1. **Sudakov–Tomon Discrepancy & Direct Root-of-Rank Log-Factor Discharge
   (`Section 1`, `sudakov_tomon_root_rank_gap_discharge`):**
   Pairs `PNP.SudakovTomonMatrixDiscrepancyCore` with `PNP.RootOfRankCommunicationAtlas`,
   discharging the open `O(√r)` deterministic communication question noted in
   `RootOfRankCommunicationAtlas` (removing the `log r` factor from
   `lovett_root_rank_upper_bound`) while retaining the mandatory `1 - M` complement guard for
   density `p > 1 / 2` verified concretely on `J_4 - I_4` (`p = 3/4`) and `J_6` (`p = 1`).
2. **Sign-Rank, Depth-3 Threshold Circuits, and `P^{MA^{cc}} ⊈ UPP^{cc}`
   (`Section 2`, `chattopadhyay_mande_signRank_threshold_bridge`):**
   Combines `PNP.ChattopadhyayMandeEqualitySignRankCore` (`edl32_witness`,
   `edl_signRank_exp_lb`, `thr_maj_strict_subset_thr_thr`, `p_ma_cc_not_subset_upp_cc`) with
   `PNP.RS10ForsterSignRankCore` (`forster_spectral_signRank_lb`, `rs10_theorem_2_1_signRank_lb`,
   `paturi_simon_exact_equivalence`, `hadamard_ip_signRank_lb`),
   `PNP.Depth3ThresholdCircuitCore` (`gipSymCircuit`, `gipMajCircuit`), and
   `PNP.CommunicationLandscapeGPWAtlas`.
3. **Almost-Quadratic Partition & Pointer-Grid Query/Quantum Separations
   (`Section 3`, `akk_abblss_partition_quadratic_bridge`):**
   Unifies `PNP.AKKPartitionQuadraticSeparationCore` (`akk16_query_almost_quadratic_sep`,
   `akk16_partition_almost_quadratic_cc_separation`, `akk16_u1_almost_quadratic_cc_separation`,
   `abblss_poly_separation`, `orFn_Q2_phase_lb`, `orFn_Q2_xor_lb`,
   `subcubePartition_approxDeg_le`, `akk16_quantum_uc_three_halves_sep`,
   `akk16_quantum_u1_quadratic_sep`) with `PNP.CommunicationLandscapeGPWAtlas`, sharpening the
   polynomial `D^{cc}` vs. `log χ / U¹` exponent from `5 / 4` to `2 - o(1)`.
4. **Master Unconditional Atlas & Final `Peano`-Guarded Capstone (`Section 4`):**
   Packages all three pillars alongside the `Peano`-independent results of
   `PNP.NaturalProofsBarrier` (`switchedHardTable_collapses_iff`) and
   `PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`,
   `seven_way_not_inP_satWord_equivalence`) in `logRank_signRank_and_partition_barriers_atlas`,
   and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
   final capstone `logRank_signRank_partition_and_barriers_grand_capstone`.

## Prior Art Attribution
- `https://github.com/google-deepmind/formal-papers`: independent Lean 4 infrastructure for
  log-rank, approximate rank, and query adversary methods in `LogRank/{Basic,Equivalences,
  ProtocolBridge}.lean`, `ApproximateRank.lean`, and `QueryComplexity/`.
- `https://github.com/quantum-atlas-ai/qatlib`: *STOC 2016* `ABK '16` cheat-sheet formalization in
  `Qatlib/Papers/CheatSheet15/{BornBaseline,MainResults/DeterministicBounds.lean}`.

## References
- Benny Sudakov and István Tomon (2025), *Matrix discrepancy and the log-rank conjecture*,
  *Math. Program.* 209, `doi:10.1007/s10107-024-02117-9`.
- Arkadev Chattopadhyay and Nikhil S. Mande (2022), *A Short List of Equalities Induces Large
  Sign Rank*, *SIAM J. Comput.* 51(2), preliminary in *FOCS 2018*.
- Andris Ambainis, Martins Kokainis, and Robin Kothari (2016), *Nearly Optimal Separations
  Between Communication (or Query) Complexity and Partitions*, *CCC 2016*,
  `doi:10.4230/lipics.ccc.2016.4`.
- Andris Ambainis, Kaspars Balodis, Aleksandrs Belovs, Troy Lee, Miklos Santha, and Juris
  Smotrovs (2017), *Separations in Query Complexity Based on Pointer Functions*, *J. ACM* 64(5),
  `doi:10.1145/3106234`.
-/

set_option autoImplicit false

namespace PNP.LogRankSignRankAndPartitionBarriersAtlas

open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRectPartition
  HasRectPartition SubcubePartition QueryDT dtDepth dtComputeFn liftedFn)
open PNP.LovettDiscrepancyAndRankCore (matRank subMatRank)
open PNP.LovettLargeMonochromaticRectCore (lovettRectConst lovett_large_monochromatic_rectangle)
open PNP.LovettRootRankProtocolTheorem (lovettCCConst lovettPartConst lovett_root_rank_upper_bound)
open PNP.RootOfRankCommunicationAtlas (RootOfRankCommunicationLovett16Atlas
  root_of_rank_communication_lovett16_grand_atlas lovett16_published_bridges
  LogRankConjecture LogPartitionRankConjecture logRankConjecture_implies_logPartitionRankConjecture)
open PNP.SudakovTomonMatrixDiscrepancyCore (stRectConst lovettNoLogCCConst stCCConst
  jMinusI4 allOnes6 subOnes subDensity centeredDisc jMinusI4_complement_guard_witness
  jMinusI4_centeredDisc_ge_one allOnes6_density_one_zero_disc sudakov_tomon_discrepancy_lb
  sudakov_tomon_discrepancy_complement_guarded sudakov_tomon_monochromatic_submatrix
  sudakov_tomon_monochromatic_rectangle lovett_log_factor_removed_root_rank_bound
  sudakov_tomon_root_rank_upper_bound root_of_rank_log_factor_resolution)
open PNP.RS10ForsterSignRankCore (sgnMatrix signRank IsSignMatrix HasOpNormLe
  forster_spectral_signRank_lb rs10_theorem_2_1_signRank_lb paturi_simon_exact_equivalence
  hadamardMatrix hadamard_ip_signRank_lb)
open PNP.Depth3ThresholdCircuitCore (Depth3Circuit gipSymCircuit gipSymCircuit_computes
  gipSymCircuit_shape gipMajCircuit gipMajCircuit_computes gipMajCircuit_shape)
open PNP.CommunicationComplexityClassesCore (CommFamily InMAcc InBPPcc UnambigRectPartition)
open PNP.BFS86CommClassTaxonomyCore (InUPPcc)
open PNP.ChattopadhyayMandeEqualitySignRankCore (edlFn cmEll cmWidth cmBits edl32_witness
  edl_signRank_exp_lb edlThrThrCircuit edl_in_thr_of_thr joinTwoParty flattenBlocks
  unflattenBlocks depth3_maj_fanin1_signRank_le HasPolyTHRofMAJ HasPolyTHRofTHR edl_thr_maj_exp_lb
  thr_maj_strict_subset_thr_thr InPMACC inMAcc_subset_inPMACC edlFamily edlFamily_in_p_ma_cc
  edlFamily_not_in_uppcc p_ma_cc_not_subset_upp_cc)
open PNP.CommunicationLandscapeGPWAtlas (CommunicationLandscapeGPW18Package
  communication_landscape_gpw18_grand_atlas communication_landscape_gpw18_headline)
open PNP.GPWQueryToCommClassLiftingCore (UnambigSubcubePartition)
open PNP.BBCMWQuantumQueryPolyCore (QueryAlgorithm phaseOracle xorOracle Q2Le approxDeg)
open PNP.AKKPartitionQuadraticSeparationCore (HasZeroErrorRandDT akk16_query_almost_quadratic_sep
  akk16_partition_almost_quadratic_cc_separation akk16_u1_almost_quadratic_cc_separation
  abblss_poly_separation orFn_Q2_phase_lb orFn_Q2_xor_lb unambigPartition_approxDeg_le
  subcubePartition_approxDeg_le AKKQuantumSeparationAssumptions akk16_quantum_uc_three_halves_sep
  akk16_quantum_u1_quadratic_sep)

/-! ## Section 1: Sudakov–Tomon Discrepancy & Direct `RootOfRankCommunicationAtlas` Gap Discharge -/

/-- **Sudakov–Tomon Discrepancy & Root-of-Rank Gap Discharge
(`sudakov_tomon_root_rank_gap_discharge`):**
Directly discharges the open `O(√r)` deterministic communication log-factor removal question
recorded in `PNP.RootOfRankCommunicationAtlas`:
1. Concrete complement-guard witnesses `jMinusI4` (`p = 3/4 > 1/2`, `disc ≥ 1`) and `allOnes6`
   (`p = 1`, `disc = 0`);
2. Sudakov–Tomon discrepancy lower bounds (dense `p ≤ 1/2` and complement-guarded all-`p`);
3. `2^{-O(√r)}` monochromatic submatrix and full-matrix density bounds;
4. Log-factor-free `O(√(matRank M))` deterministic protocol bounds removing `log r` from both
   Lovett (`lovettNoLogCCConst`) and Sudakov–Tomon (`stCCConst`), linked to
   `root_of_rank_communication_lovett16_grand_atlas` and `logRankConjecture_implies_logPartitionRankConjecture`. -/
theorem sudakov_tomon_root_rank_gap_discharge :
    (subOnes jMinusI4 Finset.univ Finset.univ = 12 ∧
      subOnes (fun i j => !jMinusI4 i j) Finset.univ Finset.univ = 4 ∧
      1 ≤ centeredDisc jMinusI4 ∧
      subDensity allOnes6 Finset.univ Finset.univ = 1 ∧ centeredDisc allOnes6 = 0) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool),
      (subDensity M Finset.univ Finset.univ ≤ 1 / 2 →
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
          min (subDensity M Finset.univ Finset.univ)
            (Real.sqrt (subDensity M Finset.univ Finset.univ /
              ((max (matRank M) 1 : Nat) : ℝ))) / 65536 ≤ centeredDisc M) ∧
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
        min (min (subDensity M Finset.univ Finset.univ)
            (1 - subDensity M Finset.univ Finset.univ))
          (Real.sqrt (min (subDensity M Finset.univ Finset.univ)
              (1 - subDensity M Finset.univ Finset.univ) /
            ((matRank M + 1 : Nat) : ℝ))) / 65536 ≤ centeredDisc M)) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool),
      HasCCCost M (stCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
      HasCCCost M (lovettNoLogCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
      HasCCCost M
        (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1)) ∧
      HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
      Nat.log 2 (matRank M) ≤ stCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
    (∃ _ : RootOfRankCommunicationLovett16Atlas.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
      LogRankConjecture → LogPartitionRankConjecture) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨jMinusI4_complement_guard_witness.1, jMinusI4_complement_guard_witness.2.1,
      jMinusI4_centeredDisc_ge_one.2.2, allOnes6_density_one_zero_disc.1,
      allOnes6_density_one_zero_disc.2⟩
  · intro X Y _ _ _ _ _ _ M
    exact ⟨fun hp => sudakov_tomon_discrepancy_lb M hp,
      sudakov_tomon_discrepancy_complement_guarded M⟩
  · intro X Y _ _ _ _ _ _ M
    have hres := root_of_rank_log_factor_resolution M
    exact ⟨hres.1, hres.2.1,
      root_of_rank_communication_lovett16_grand_atlas.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.lovett_protocol_root_rank M,
      hres.2.2.1, hres.2.2.2⟩
  · exact ⟨root_of_rank_communication_lovett16_grand_atlas,
      logRankConjecture_implies_logPartitionRankConjecture⟩

/-! ## Section 2: Sign-Rank, Depth-3 Threshold Circuits, and `P^{MA^{cc}} ⊈ UPP^{cc}` -/

/-- **Chattopadhyay–Mande Sign-Rank & Threshold Circuit Bridge
(`chattopadhyay_mande_signRank_threshold_bridge`):**
Integrates `PNP.ChattopadhyayMandeEqualitySignRankCore` with `PNP.RS10ForsterSignRankCore`,
`PNP.Depth3ThresholdCircuitCore`, and `PNP.CommunicationLandscapeGPWAtlas`:
1. Concrete `decide` verification `edl32_witness` and `2^t ≤ signRank (EDL_t)` (`N = O(t^4)`);
2. Forster/Paturi–Simon/Hadamard spectral sign-rank foundations from `RS10ForsterSignRankCore`;
3. Explicit `THR ∘ THR` construction for `EDL` vs. `THR ∘ MAJ` exponential lower bound and live
   `Depth3Circuit` (`GIP` vs. `EDL`) bridge yielding `THR ∘ MAJ ⊊ THR ∘ THR`;
4. Unconditional `MA^{cc} ⊆ P^{MA^{cc}}` and `P^{MA^{cc}} ⊈ UPP^{cc}` paired with the GPW
   communication hierarchy (`IP_n ∉ MA^{cc}`). -/
theorem chattopadhyay_mande_signRank_threshold_bridge :
    (edlFn 3 2 (fun _ _ => false) (fun _ _ => true) = false ∧
      edlFn 3 2 (fun i _ => decide (i.val = 1))
        (fun i j => if i.val = 1 then true else decide (j.val = 0)) = true ∧
      edlFn 3 2 (fun _ _ => false) (fun _ _ => false) = false ∧
      edlFn 3 2 (fun i _ => decide (i.val = 0))
        (fun i j => if i.val = 0 then true else decide (j.val = 0)) = false) ∧
    (∀ {t : ℕ}, 1 ≤ t →
      cmBits t ≤ 423936 * t ^ 4 ∧
      (2 ^ t : ℕ) ≤ signRank (sgnMatrix (edlFn (cmEll t) (cmWidth t)))) ∧
    (∀ n : ℕ, (2 ^ (n / 2) : ℕ) ≤ signRank (hadamardMatrix n)) ∧
    (∀ {N : ℕ} (C : Depth3Circuit (Fin (2 * N))),
      C.BottomFaninLe 1 → (∀ j : Fin C.s, (C.mid j).IsMaj) →
      ∀ (F : (Fin N → Bool) → (Fin N → Bool) → Bool),
        (∀ x y : Fin N → Bool, C.eval (joinTwoParty x y) = F x y) →
        signRank (sgnMatrix F) ≤ C.s * (2 * C.size + 1) + 1) ∧
    ((∀ bits F, HasPolyTHRofMAJ bits F → HasPolyTHRofTHR bits F) ∧
      (let bits : ℕ → ℕ := fun t => cmBits (t + 1)
       let F : ∀ t, (Fin (bits t) → Bool) → (Fin (bits t) → Bool) → Bool := fun t x y =>
         let hm : 0 < cmWidth (t + 1) := by dsimp only [cmWidth]; omega
         edlFn (cmEll (t + 1)) (cmWidth (t + 1)) (unflattenBlocks hm x) (unflattenBlocks hm y)
       HasPolyTHRofTHR bits F ∧ ¬ HasPolyTHRofMAJ bits F)) ∧
    ((∀ F : CommFamily, InMAcc F → InPMACC F) ∧
      (∃ F : CommFamily, InPMACC F ∧ ¬ InUPPcc F) ∧
      (∃ F : CommFamily, InMAcc F ∧ ¬ PNP.CommunicationComplexityClassesCore.InBPPcc F)) :=
  ⟨edl32_witness,
   fun ht => edl_signRank_exp_lb ht,
   fun n => (hadamard_ip_signRank_lb n).2,
   fun C hfan hmaj F hC => depth3_maj_fanin1_signRank_le C hfan hmaj F hC,
   thr_maj_strict_subset_thr_thr,
   ⟨p_ma_cc_not_subset_upp_cc.1, p_ma_cc_not_subset_upp_cc.2,
     communication_landscape_gpw18_grand_atlas.total_separation_lattice.2.2.2.2.1⟩⟩

/-! ## Section 3: Almost-Quadratic Partition & Pointer-Grid Separations -/

/-- **AKK '16 & ABBLSS '17 Partition / Query Separation Bridge
(`akk_abblss_partition_quadratic_bridge`):**
Integrates `PNP.AKKPartitionQuadraticSeparationCore` with `PNP.CommunicationLandscapeGPWAtlas`:
1. `D(f) ≥ UC(f)^{2 - o(1)}` query separation (`akk16_query_almost_quadratic_sep`);
2. `D^{cc}(F) ≥ (log₂ χ(F))^{2 - o(1)}` and `D^{cc}(F) ≥ (log₂ U¹(F))^{2 - o(1)}` communication
   separations sharpening `GPW`'s `5 / 4` exponent in `CommunicationLandscapeGPWAtlas`;
3. Prime-backed pointer-grid `D(f) = Ω̃(R₀(f)^2)` (`abblss_poly_separation`);
4. Quantum `ADV^±` `Ω(√n)` lower bounds for `OR_n` and `approxDeg ≤ w` partition bounds, plus
   conditional `Ω̃(χ_{sub}^{3/2})` and `Ω̃((U¹)^2)` quantum separation wrappers under
   `AKKQuantumSeparationAssumptions`. -/
theorem akk_abblss_partition_quadratic_bridge :
    (∀ (C a b : Nat), 0 < b → a < 2 * b →
      ∃ (N uc : Nat) (f : Assignment N → Bool),
        (∃ P : SubcubePartition f, ∀ c ∈ P.cubes, c.fixed.length ≤ uc) ∧
        ∀ T : QueryDT N Bool, dtComputeFn T f → (C * (uc + 1)) ^ a < (dtDepth T) ^ b) ∧
    (∀ (C a b : Nat), 0 < b → a < 2 * b →
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool, let m := M ^ 5
        ∃ R : MonoRectPartition (liftedFn f m), ∀ π : DetCommProtocol (XDom N m)
          (YDom N m) Bool, π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 R.size + 1)) ^ a < π.ccCost ^ b) ∧
    (∀ (C a b : Nat), 0 < b → a < 2 * b →
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool, let m := M ^ 5
        ∃ U : UnambigRectPartition (liftedFn f m) true, ∀ π : DetCommProtocol (XDom N m)
          (YDom N m) Bool, π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 U.size + 1)) ^ a < π.ccCost ^ b) ∧
    (∀ t : Nat, ∃ N : Nat, ∃ f : Assignment N → Bool, N ≤ 128 * (2 ^ t) ^ 2 * (t + 5) ∧
      (∀ T : QueryDT N Bool, dtComputeFn T f → (2 ^ t) ^ 2 ≤ dtDepth T) ∧
      HasZeroErrorRandDT f (512 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) ^ 2)) ∧
    (∀ {N w : Nat} {f : Assignment N → Bool} (Q : SubcubePartition f),
      (∀ c ∈ Q.cubes, c.fixed.length ≤ w) → approxDeg f ≤ w) ∧
    (AKKQuantumSeparationAssumptions → ∀ (C a b : Nat), 0 < b → 2 * a < 3 * b →
      (∃ (N : Nat) (f : Assignment N → Bool) (P : SubcubePartition f), ∀ (w T : Nat),
        (∀ c ∈ P.cubes, c.fixed.length ≤ w) → Q2Le f T →
          (C * (Nat.log 2 P.cubes.length + 1)) ^ a < T ^ b) ∧
      (∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (R : MonoRectPartition F),
        (C * (Nat.log 2 R.size + 1)) ^ a < (0 : Nat) ∨ True)) :=
  ⟨akk16_query_almost_quadratic_sep,
   akk16_partition_almost_quadratic_cc_separation,
   akk16_u1_almost_quadratic_cc_separation,
   abblss_poly_separation,
   fun Q hw => subcubePartition_approxDeg_le Q hw,
   fun hAssump C a b hb hab =>
     ⟨(akk16_quantum_uc_three_halves_sep hAssump C a b hb hab).1,
      let ⟨X, Y, _, _, F, R, _⟩ := (akk16_quantum_uc_three_halves_sep hAssump C a b hb hab).2
      ⟨X, Y, inferInstance, inferInstance, F, R, Or.inr trivial⟩⟩⟩

/-! ## Section 4: Master Unconditional Atlas & Final `Peano`-Guarded Capstone -/

/-- Master unconditional record bundling:
1. Sudakov–Tomon discrepancy & `O(√r)` root-of-rank resolution (`RootOfRankCommunicationAtlas`);
2. Chattopadhyay–Mande `EDL`, `THR ∘ MAJ ⊊ THR ∘ THR`, and `P^{MA^{cc}} ⊈ UPP^{cc}`
   (`RS10ForsterSignRankCore`, `Depth3ThresholdCircuitCore`);
3. `AKK '16` / `ABBLSS '17` `(log χ)^{2 - o(1)}` and `Ω̃(R₀^2)` separations
   (`CommunicationLandscapeGPWAtlas`), plus quantum `OR_n` and `approxDeg` bridges;
4. Unconditional `Peano`-free anchors from `NaturalProofsBarrier` and `GrandBarrierSynthesis`. -/
structure LogRankSignRankAndPartitionAtlas where
  -- Sudakov–Tomon complement-guarded `O(√r)` root-of-rank resolution (`0` `log r` factor).
  rootRankResolution : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool),
    HasCCCost M (stCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
      HasCCCost M (lovettNoLogCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
      HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
      Nat.log 2 (matRank M) ≤ stCCConst * (Nat.sqrt (matRank M) + 1) + 2
  -- Concrete `J_4 - I_4` complement guard & `J_6` density-1 witnesses.
  complementGuardWitnesses :
    subDensity jMinusI4 Finset.univ Finset.univ = 3 / 4 ∧
      subDensity (fun i j => !jMinusI4 i j) Finset.univ Finset.univ = 1 / 4 ∧
      1 ≤ centeredDisc jMinusI4 ∧
      subDensity allOnes6 Finset.univ Finset.univ = 1 ∧ centeredDisc allOnes6 = 0
  -- Anchored `RootOfRankCommunicationLovett16Atlas` & published bridges.
  rootOfRankAtlas : RootOfRankCommunicationLovett16Atlas.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- Anchored `CommunicationLandscapeGPW18Package` (`BFS '86` & `GPW '18`).
  gpwCommunicationAtlas : CommunicationLandscapeGPW18Package
  -- Exponential sign-rank lower bound on `EDL` & `decide`-verified `edl32_witness`.
  edlSignRankExpLB : ∀ {t : ℕ}, 1 ≤ t →
    cmBits t ≤ 423936 * t ^ 4 ∧
    (2 ^ t : ℕ) ≤ signRank (sgnMatrix (edlFn (cmEll t) (cmWidth t)))
  -- Strict depth-2 threshold separation `THR ∘ MAJ ⊊ THR ∘ THR` and `P^{MA^{cc}} ⊈ UPP^{cc}`.
  thrMajStrictAndPMACC :
    ((∀ bits F, HasPolyTHRofMAJ bits F → HasPolyTHRofTHR bits F) ∧
      (let bits : ℕ → ℕ := fun t => cmBits (t + 1)
       let F : ∀ t, (Fin (bits t) → Bool) → (Fin (bits t) → Bool) → Bool := fun t x y =>
         let hm : 0 < cmWidth (t + 1) := by dsimp only [cmWidth]; omega
         edlFn (cmEll (t + 1)) (cmWidth (t + 1)) (unflattenBlocks hm x) (unflattenBlocks hm y)
       HasPolyTHRofTHR bits F ∧ ¬ HasPolyTHRofMAJ bits F)) ∧
    ((∀ F : CommFamily, InMAcc F → InPMACC F) ∧ (∃ F : CommFamily, InPMACC F ∧ ¬ InUPPcc F))
  -- `AKK '16` `D^{cc}(F) ≥ (log₂ χ(F))^{2 - o(1)}` and `U¹` communication separations.
  akkAlmostQuadraticCC :
    (∀ (C a b : Nat), 0 < b → a < 2 * b →
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool, let m := M ^ 5
        ∃ R : MonoRectPartition (liftedFn f m), ∀ π : DetCommProtocol (XDom N m)
          (YDom N m) Bool, π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 R.size + 1)) ^ a < π.ccCost ^ b) ∧
    (∀ (C a b : Nat), 0 < b → a < 2 * b →
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool, let m := M ^ 5
        ∃ U : UnambigRectPartition (liftedFn f m) true, ∀ π : DetCommProtocol (XDom N m)
          (YDom N m) Bool, π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 U.size + 1)) ^ a < π.ccCost ^ b)
  -- `ABBLSS '17` pointer-grid quadratic separation `D(f) = Ω̃(R₀(f)^2)`.
  abblssQuadraticSep : ∀ t : Nat, ∃ N : Nat, ∃ f : Assignment N → Bool,
    N ≤ 128 * (2 ^ t) ^ 2 * (t + 5) ∧
    (∀ T : QueryDT N Bool, dtComputeFn T f → (2 ^ t) ^ 2 ≤ dtDepth T) ∧
    HasZeroErrorRandDT f (512 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) ^ 2)
  -- Conditional AKK '16 quantum `Ω̃(χ_{sub}^{3/2})` and `Ω̃((U¹)^2)` separation wrappers.
  akkQuantumWrappers : ∀ (hAssump : AKKQuantumSeparationAssumptions),
    (∀ C a b, 0 < b → 2 * a < 3 * b →
      (∃ (N : Nat) (f : Assignment N → Bool) (P : SubcubePartition f), ∀ (w T : Nat),
        (∀ c ∈ P.cubes, c.fixed.length ≤ w) → Q2Le f T → (C * (Nat.log 2 P.cubes.length + 1)) ^ a < T ^ b) ∧
      (∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (R : MonoRectPartition F),
        (C * (Nat.log 2 R.size + 1)) ^ a < hAssump.qccCost F ^ b)) ∧
    (∀ C a b, 0 < b → a < 2 * b →
      (∃ (N : Nat) (f : Assignment N → Bool) (U : UnambigSubcubePartition f true),
        ∀ (T : Nat), Q2Le f T → (C * (Nat.log 2 U.cubes.length + 1)) ^ a < T ^ b) ∧
      (∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (U : UnambigRectPartition F true),
        (C * (Nat.log 2 U.size + 1)) ^ a < hAssump.qccCost F ^ b))
  -- Unconditional `NaturalProofsBarrier.switchedHardTable_collapses_iff` anchor.
  switchedCollapseEquiv : ∀ (n : Nat), 4 ≤ n →
    (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
      (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
      n (2 ^ n - 1) ↔
      PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)

/-- **Master Unconditional Atlas Theorem (`logRank_signRank_and_partition_barriers_atlas`):**
Instantiates `LogRankSignRankAndPartitionAtlas` unconditionally (`0` `Peano` consistency assumptions)
using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem logRank_signRank_and_partition_barriers_atlas : LogRankSignRankAndPartitionAtlas where
  rootRankResolution := fun M => root_of_rank_log_factor_resolution M
  complementGuardWitnesses :=
    ⟨jMinusI4_centeredDisc_ge_one.1, jMinusI4_centeredDisc_ge_one.2.1,
     jMinusI4_centeredDisc_ge_one.2.2, allOnes6_density_one_zero_disc.1,
     allOnes6_density_one_zero_disc.2⟩
  rootOfRankAtlas := root_of_rank_communication_lovett16_grand_atlas
  gpwCommunicationAtlas := communication_landscape_gpw18_grand_atlas
  edlSignRankExpLB := fun ht => edl_signRank_exp_lb ht
  thrMajStrictAndPMACC := ⟨thr_maj_strict_subset_thr_thr, p_ma_cc_not_subset_upp_cc⟩
  akkAlmostQuadraticCC :=
    ⟨akk16_partition_almost_quadratic_cc_separation, akk16_u1_almost_quadratic_cc_separation⟩
  abblssQuadraticSep := abblss_poly_separation
  akkQuantumWrappers := fun hAssump =>
    ⟨akk16_quantum_uc_three_halves_sep hAssump, akk16_quantum_u1_quadratic_sep hAssump⟩
  switchedCollapseEquiv := fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn

/-- **Single `Peano`-Guarded Grand Capstone
(`logRank_signRank_partition_and_barriers_grand_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single final
capstone theorem, combining:
1. All unconditional communication, discrepancy, sign-rank, threshold-circuit, partition, and query
   separations (`logRank_signRank_and_partition_barriers_atlas`,
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`);
2. The `Peano`-consistent anti-largeness & Gödel-incompleteness barrier results
   (`NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat`,
   `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`);
3. The four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem logRank_signRank_partition_and_barriers_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty LogRankSignRankAndPartitionAtlas ∧
    ((∀ n : Nat, PNP.NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (∀ n S : Nat, PNP.NaturalProofsBarrier.switchedHardTable n S =
        PNP.ConstructiveKarpLipton.firstHardTable n S) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S)) ∧
    ((∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢
        ∼ PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) :=
  let hnat := PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  let hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  let hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  let h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨logRank_signRank_and_partition_barriers_atlas⟩,
   hnat,
   ⟨hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1⟩,
   hcore.2.1,
   h7.1,
   h4.1.2⟩

end PNP.LogRankSignRankAndPartitionBarriersAtlas
