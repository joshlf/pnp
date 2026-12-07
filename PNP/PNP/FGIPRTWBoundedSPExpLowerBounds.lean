/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGIPRTWStabbingToCuttingPlanesSim
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.TreeCPVsDAGCP
import PNP.DisjunctiveCuttingPlanesCore

/-!
# Unconditional Exponential Lower Bounds for Bounded-Coefficient Stabbing Planes & Separations

This module derives unconditional exponential refutation-size lower bounds for bounded-coefficient
Stabbing Planes (`SP*` / `SP_W`), unary-weight Stabbing Planes (`Unary-SP`), and bounded-coefficient
Branch-and-Cut (`BC*`), together with a strict separation atlas for semi-algebraic proof systems
and an explicit characterization of the unbounded- vs. bounded-coefficient `SP` frontier, following
Noah Fleming, Mika Göös, Russell Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, and
Avi Wigderson (*On the Power and Limitations of Branch and Cut*, *CCC 2021*, LIPIcs vol. 200,
pp. 6:1–6:30, `doi:10.4230/LIPIcs.CCC.2021.6`):

1. **General Quasipolynomial Inversion & `CP → SP* / Unary-SP / BC*` Exponential Transfer
   (`Section 1`):**
   - Translates any Cutting Planes lower bound `∀ π_cp : CPProof cnf, 2 ^ E ≤ π_cp.size + 1`
     through `spStar_to_cp_exact` and `branchAndCut_to_cp_exact` into:
     - `cp_exp_lb_to_spStar_l1_lb` & `cp_exp_lb_to_spStar_coeff_lb`:
       `2 ^ (E / (Nat.log 2 (20 * (W * n + n + 2)) + 2) - 1) ≤ spProofSize π + 2`, plus the sharp
       depth-sensitive tradeoff
       `2 ^ (E - (Nat.log 2 (20 * (M + n + 2)) + 1) * (spDepth π + 1) - 1) ≤ spProofSize π + 2`;
     - `cp_exp_lb_to_unarySP_lb`: unconditional `2 ^ (Nat.sqrt E - 2) ≤ 20 * (spUnarySize π + n + 2)`
       with no external coefficient hypothesis;
     - `cp_exp_lb_to_bcStar_l1_lb` & `cp_exp_lb_to_bcStar_coeff_lb`: identical exponential lower-bound
       transfers for `BranchAndCutProof cnf`.
2. **Unconditional Exponential Lower Bounds for `SP*`, `Unary-SP`, & `BC*` (`Section 2`):**
   - Composes Section 1 with published Cutting Planes lower bounds from
     `PNP.CuttingPlanesRealInterpolationAtlas` to obtain unconditional exponential (`2 ^ Ω(n^δ)`)
     refutation-size lower bounds on:
     - **Clique–Coloring** (`cliqueColoringSplitCNF n (t ^ 2 + 1)`):
       `spStar_clique_coloring_exp_lb`, `unarySP_clique_coloring_exp_lb`,
       `bcStar_clique_coloring_exp_lb`, and superpolynomial `unarySP_clique_coloring_superpoly`;
     - **Haken–Cook Broken Mosquito Screen (`BMS_m`)** (`bmsSplitCNF m`):
       `spStar_bms_exp_lb`, `unarySP_bms_exp_lb`, and `bcStar_bms_exp_lb`;
     - **Hrubeš–Pudlák Random `Θ(log n)`-CNFs**: `spStar_and_unarySP_random_kcnf_exp_lb` on a
       `≥ 1 - 2 ^ (-hpParamL n₀)` fraction of `KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)`.
3. **Strict Separation Atlas for Semi-Algebraic Proof Systems (`Section 3`):**
   - `DAGRes ⊊_{qp} CP` (`dagRes_strictly_qp_dominated_by_cp`): `DAGRes ≤_p CP` (`≤_{qp}`) and
     `¬ QPSimulates dagResSystem cuttingPlanesSystem` (and `¬ QPSimulates dagResSystem unarySPSystem`),
     witnessed simultaneously by `gridTseitinCNF` (`2 ^ O(log^4 m)` `CP` vs. `2 ^ Ω(m^2)` `DAGRes`)
     and `phpCNF n` (`O(n^3)` `CP` vs. `2 ^ Ω(n^(1/125))` `DAGRes`).
   - `TreeRes ⊊_p Unary-SP ≤_{qp} CP` (`treeRes_lt_p_spStar_le_qp_cp`): constructive compilations
     `unarySP_p_simulates_treeRes` (via `DPLLTree → StabbingPlanesTree`) and
     `unarySP_p_simulates_unaryCPWeight` (via `cpProofToSP`), `¬ QPSimulates treeResSystem unarySPSystem`,
     and `TreeCP ⊊_p DAG-CP ≤_p SP`.
4. **Unbounded vs. Bounded Coefficient `SP` Boundary (`Section 4`):**
   - Bundles all settled relations with honest conditional transfer theorems for the two open
     problems of Fleming et al. (2021): whether `CP` quasipolynomially simulates arbitrary-coefficient
     `SP` (`open_unbounded_sp_qp_sim_implies_exp_lb`) and whether `CP` polynomially simulates
     `Unary-SP` (`open_poly_sim_unarySP_implies_cp_grid_tseitin_log2`).

## References

- Noah Fleming, Mika Göös, Russell Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, and
  Avi Wigderson, *On the Power and Limitations of Branch and Cut*, *CCC 2021*, LIPIcs vol. 200,
  Art. 6, pp. 6:1–6:30, 2021 (`doi:10.4230/LIPIcs.CCC.2021.6`).
- Daniel Dadush and Samarth Tiwari, *On the Complexity of Branching Proofs*, *IPCO 2020*, LNCS
  vol. 12125, pp. 135–149, 2020.
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  *J. Symbolic Logic* 62(3):981–998, 1997.
- Armin Haken and Stephen A. Cook, *An exponential lower bound for the size of monotone real
  circuits*, *J. Comput. System Sci.* 58(2):326–335, 1999.
- Pavel Hrubeš and Pavel Pudlák, *Random formulas, monotone circuits, and interpolation*,
  *FOCS 2017* / ECCC `TR17-042`, 2017.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGIPRTWBoundedSPExpLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.PudlakRealMonotoneCore (cp_p_simulates_dagRes)
open PNP.PudlakCuttingPlanesLowerBound
  (cutting_planes_proves_php_poly_size cutting_planes_exponentially_separates_from_treeRes)
open PNP.BrokenMosquitoScreenRealLB
  (bmsVertices bmsSplitCNF cp_bms_exp_lb cp_clique_coloring_tight_exp_lb)
open PNP.HrubesPudlakRandomCNFCPLB
  (KCNF HrubesPudlakGoodKCNF hpParamL hpParamK hpParamM hpParamT
   hrubes_pudlak_random_kcnf_cp_exp_lb)
open PNP.TC0Frege (tc0PKFregeSystem lineqLits coeffLits lineqShift shiftSum coeffShift)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.ThresholdAndNaturalProofsFrontier (intSum_nil intSum_cons)
open PNP.StabbingPlanes
open PNP.TreeCPCommunicationCore
  (TreeCPProof treeCPSystem dagCP_p_simulates_treeCP dagRes_php_exp_lower_bound
   dagRes_php_superpoly_lower_bound php_treeCP_poly_refutation dagRes_cannot_p_simulate_treeCP)
open PNP.TreeCPVsDAGCP
  (treeCP_strictly_p_dominated_by_dagCP treeCP_incomparable_dagRes
   treeCP_cannot_p_simulate_dagCP treeCP_cannot_p_simulate_dagRes)
open PNP.DisjunctiveCuttingPlanes
  (cplineqUnaryWeight cpStepUnarySize cpStepsUnarySizeAux cpProofUnaryWeightSize
   unaryCPWeightSystem bitCuttingPlanesSystem)
open PNP.BranchAndCutSlabGeometryCore
open PNP.FGIPRTWStabbingToCuttingPlanesSim

/-! ## Section 1: Quasipolynomial Inversion & General `CP → SP* / Unary-SP / BC*` Transfer -/

private theorem nat_le_two_pow_log_succ_m3 (x : Nat) : x ≤ 2 ^ (Nat.log 2 x + 1) := by
  by_cases hx : x = 0
  · subst hx; exact Nat.zero_le _
  · exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)

private theorem two_pow_log_le_of_pos_m3 {x : Nat} (hx : 0 < x) : 2 ^ Nat.log 2 x ≤ x :=
  Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)

private theorem exp_le_from_pow_bound_m3 {E S B d : Nat}
    (_hB : 1 ≤ B) (hE : 2 ^ E ≤ (S + 2) * B ^ (d + 1)) :
    E ≤ (Nat.log 2 (S + 2) + 1) + (Nat.log 2 B + 1) * (d + 1) := by
  have hS : S + 2 ≤ 2 ^ (Nat.log 2 (S + 2) + 1) := nat_le_two_pow_log_succ_m3 (S + 2)
  have hBpow : B ^ (d + 1) ≤ 2 ^ ((Nat.log 2 B + 1) * (d + 1)) := by
    calc B ^ (d + 1) ≤ (2 ^ (Nat.log 2 B + 1)) ^ (d + 1) :=
          Nat.pow_le_pow_left (nat_le_two_pow_log_succ_m3 B) (d + 1)
      _ = 2 ^ ((Nat.log 2 B + 1) * (d + 1)) := (Nat.pow_mul 2 _ _).symm
  have htot : 2 ^ E ≤ 2 ^ ((Nat.log 2 (S + 2) + 1) + (Nat.log 2 B + 1) * (d + 1)) := by
    calc 2 ^ E ≤ (S + 2) * B ^ (d + 1) := hE
      _ ≤ 2 ^ (Nat.log 2 (S + 2) + 1) * 2 ^ ((Nat.log 2 B + 1) * (d + 1)) :=
          Nat.mul_le_mul hS hBpow
      _ = 2 ^ ((Nat.log 2 (S + 2) + 1) + (Nat.log 2 B + 1) * (d + 1)) := (Nat.pow_add 2 _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp htot

private theorem prod_bound_from_potential_m3 {n M S pot lv d sz : Nat}
    (hpot : pot ≤ 20 * (M + n + 2) * S)
    (_hd : d ≤ lv)
    (hsz : sz ≤ pot * (3 * (M + 1)) ^ d + 1) :
    sz + 1 ≤ (S + 2) * (20 * (M + n + 2)) ^ (d + 1) := by
  let B := 20 * (M + n + 2)
  have hB3 : 3 * (M + 1) ≤ B := by dsimp only [B]; omega
  have hBpos : 1 ≤ B := by dsimp only [B]; omega
  have hBpow_pos : 1 ≤ B ^ (d + 1) := Nat.pow_pos hBpos
  have hstep1 : pot * (3 * (M + 1)) ^ d ≤ (B * S) * B ^ d :=
    Nat.mul_le_mul hpot (Nat.pow_le_pow_left hB3 d)
  have heq : (B * S) * B ^ d = S * B ^ (d + 1) := by
    rw [Nat.pow_succ]; ring
  have htwo : 2 ≤ 2 * B ^ (d + 1) := by omega
  have hsum : S * B ^ (d + 1) + 2 ≤ (S + 2) * B ^ (d + 1) := by
    rw [Nat.add_mul]; omega
  dsimp only [B] at hsum hstep1 heq
  omega

private theorem inv_div_exp_bound_m3 {E S B d : Nat}
    (hd : d ≤ Nat.log 2 (S + 2))
    (hlin : E ≤ (Nat.log 2 (S + 2) + 1) + (Nat.log 2 B + 1) * (d + 1)) :
    2 ^ (E / (Nat.log 2 B + 2) - 1) ≤ S + 2 := by
  have hd1 : d + 1 ≤ Nat.log 2 (S + 2) + 1 := by omega
  have hmul : (Nat.log 2 B + 1) * (d + 1) ≤ (Nat.log 2 B + 1) * (Nat.log 2 (S + 2) + 1) :=
    Nat.mul_le_mul_left _ hd1
  have hprod : E ≤ (Nat.log 2 B + 2) * (Nat.log 2 (S + 2) + 1) := by
    have : (Nat.log 2 (S + 2) + 1) + (Nat.log 2 B + 1) * (Nat.log 2 (S + 2) + 1) =
        (Nat.log 2 B + 2) * (Nat.log 2 (S + 2) + 1) := by ring
    omega
  have hdiv : E / (Nat.log 2 B + 2) ≤ Nat.log 2 (S + 2) + 1 := by
    have hpos : 0 < Nat.log 2 B + 2 := by omega
    calc E / (Nat.log 2 B + 2)
        ≤ ((Nat.log 2 B + 2) * (Nat.log 2 (S + 2) + 1)) / (Nat.log 2 B + 2) :=
          Nat.div_le_div_right hprod
      _ = Nat.log 2 (S + 2) + 1 := Nat.mul_div_right _ hpos
  have hexp : E / (Nat.log 2 B + 2) - 1 ≤ Nat.log 2 (S + 2) := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)
    (two_pow_log_le_of_pos_m3 (by omega : 0 < S + 2))

private theorem inv_depth_exp_bound_m3 {E S B D : Nat}
    (hlin : E ≤ (Nat.log 2 (S + 2) + 1) + (Nat.log 2 B + 1) * (D + 1)) :
    2 ^ (E - (Nat.log 2 B + 1) * (D + 1) - 1) ≤ S + 2 := by
  have hexp : E - (Nat.log 2 B + 1) * (D + 1) - 1 ≤ Nat.log 2 (S + 2) := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)
    (two_pow_log_le_of_pos_m3 (by omega : 0 < S + 2))

private theorem inv_sqrt_exp_bound_m3 {E S U n : Nat}
    (hS : S ≤ U)
    (hlin : E ≤ (Nat.log 2 (S + 2) + 1) +
      (Nat.log 2 (20 * (U + n + 2)) + 1) * (Nat.log 2 (S + 2) + 1)) :
    2 ^ (Nat.sqrt E - 2) ≤ 20 * (U + n + 2) := by
  let X := 20 * (U + n + 2)
  let L := Nat.log 2 X + 2
  have hS_le_X : S + 2 ≤ X := by dsimp only [X]; omega
  have hlogS : Nat.log 2 (S + 2) + 1 ≤ L := by
    have := Nat.log_mono_right (b := 2) hS_le_X
    dsimp only [L]; omega
  have hE_le_sq : E ≤ L * L := by
    have h1 : (Nat.log 2 (S + 2) + 1) + (Nat.log 2 X + 1) * (Nat.log 2 (S + 2) + 1) =
        L * (Nat.log 2 (S + 2) + 1) := by dsimp only [L]; ring
    have h2 : L * (Nat.log 2 (S + 2) + 1) ≤ L * L := Nat.mul_le_mul_left L hlogS
    dsimp only [X] at h1
    omega
  have hsq : Nat.sqrt E ≤ L := by
    calc Nat.sqrt E ≤ Nat.sqrt (L * L) := Nat.sqrt_le_sqrt hE_le_sq
      _ = L := Nat.sqrt_eq L
  have hexp : Nat.sqrt E - 2 ≤ Nat.log 2 X := by dsimp only [L] at hsq; omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp)
    (two_pow_log_le_of_pos_m3 (by dsimp only [X]; omega))

/-- **General `CP → SP*` Exponential Transfer (by `L_1` Slab Bound `M`):**
Given any `CNF n` on which every `CPProof cnf` satisfies `2 ^ E ≤ π_cp.size + 1`, every
`StabbingPlanesProof cnf` with query `L_1` norm `spQueryL1Max π ≤ M` obeys BOTH:
1. the balanced exponential size lower bound
   `2 ^ (E / (Nat.log 2 (20 * (M + n + 2)) + 2) - 1) ≤ spProofSize π + 2`, and
2. the depth-sensitive size–depth tradeoff
   `E ≤ (Nat.log 2 (spProofSize π + 2) + 1) + (Nat.log 2 (20 * (M + n + 2)) + 1) * (spDepth π + 1)`
   (yielding `2 ^ (E - (Nat.log 2 (20 * (M + n + 2)) + 1) * (spDepth π + 1) - 1) ≤ spProofSize π + 2`). -/
theorem cp_exp_lb_to_spStar_l1_lb {n E M : Nat} {cnf : CNF n}
    (hcp : ∀ π_cp : CPProof cnf, 2 ^ E ≤ π_cp.size + 1)
    (π : StabbingPlanesProof cnf) (hM : spQueryL1Max π ≤ M) :
    2 ^ (E / (Nat.log 2 (20 * (M + n + 2)) + 2) - 1) ≤ spProofSize π + 2 ∧
    E ≤ (Nat.log 2 (spProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (M + n + 2)) + 1) * (spDepth π + 1) ∧
    2 ^ (E - (Nat.log 2 (20 * (M + n + 2)) + 1) * (spDepth π + 1) - 1) ≤ spProofSize π + 2 := by
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π hM
  have hE_cp := hcp π_cp
  have htf_le : π.tree.totalFarkasTerms ≤ spProofSize π := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize]; omega
  have hlv_le : spLeaves π ≤ spProofSize π := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves]; omega
  have hpot : 3 * π.tree.totalFarkasTerms + (17 * (M + 1) + 3 * n + 13) * spLeaves π ≤
      20 * (M + n + 2) * spProofSize π := by
    have h1 := Nat.mul_le_mul_left (17 * (M + 1) + 3 * n + 13) hlv_le
    have h2 : (17 * (M + 1) + 3 * n + 16) * spProofSize π ≤
        20 * (M + n + 2) * spProofSize π :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * spProofSize π + (17 * (M + 1) + 3 * n + 13) * spProofSize π =
        (17 * (M + 1) + 3 * n + 16) * spProofSize π := by ring
    omega
  let d := min (spDepth π) (Nat.log 2 (spLeaves π))
  have hprod : π_cp.size + 1 ≤ (spProofSize π + 2) * (20 * (M + n + 2)) ^ (d + 1) :=
    prod_bound_from_potential_m3 hpot (Nat.le_refl d) hsz
  have hlin : E ≤ (Nat.log 2 (spProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (M + n + 2)) + 1) * (d + 1) :=
    exp_le_from_pow_bound_m3 (by omega) (Nat.le_trans hE_cp hprod)
  have hd_log : d ≤ Nat.log 2 (spProofSize π + 2) :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.log_mono_right (b := 2) (by omega))
  have hd_dep : d ≤ spDepth π := Nat.min_le_left _ _
  have hlin_dep : E ≤ (Nat.log 2 (spProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (M + n + 2)) + 1) * (spDepth π + 1) := by
    have hm := Nat.mul_le_mul_left (Nat.log 2 (20 * (M + n + 2)) + 1) (show d + 1 ≤ spDepth π + 1 by omega)
    omega
  exact ⟨inv_div_exp_bound_m3 hd_log hlin, hlin_dep, inv_depth_exp_bound_m3 hlin_dep⟩

/-- **General `CP → SP_W` Exponential Transfer (by Max Query Coefficient `W`):**
Whenever `spQueryMaxCoeff π ≤ W`, `spQueryL1Max π ≤ W * n`, so any `2 ^ E` Cutting Planes lower
bound transfers to `2 ^ (E / (Nat.log 2 (20 * (W * n + n + 2)) + 2) - 1) ≤ spProofSize π + 2`
(`2 ^ Ω(E / log(W · n))`). -/
theorem cp_exp_lb_to_spStar_coeff_lb {n E W : Nat} {cnf : CNF n}
    (hcp : ∀ π_cp : CPProof cnf, 2 ^ E ≤ π_cp.size + 1)
    (π : StabbingPlanesProof cnf) (hW : spQueryMaxCoeff π ≤ W) :
    2 ^ (E / (Nat.log 2 (20 * (W * n + n + 2)) + 2) - 1) ≤ spProofSize π + 2 ∧
    2 ^ (E - (Nat.log 2 (20 * (W * n + n + 2)) + 1) * (spDepth π + 1) - 1) ≤ spProofSize π + 2 := by
  have hM : spQueryL1Max π ≤ W * n := by
    have h1 := spQueryL1Max_le_mul_queryMaxCoeff π
    have h2 := Nat.mul_le_mul_left n hW
    rw [Nat.mul_comm n W] at h2
    exact Nat.le_trans h1 h2
  have hres := cp_exp_lb_to_spStar_l1_lb hcp π hM
  exact ⟨hres.1, hres.2.2⟩

/-- **Unconditional `CP → Unary-SP` Exponential Transfer (`cp_exp_lb_to_unarySP_lb`):**
For ANY `StabbingPlanesProof cnf` (with no external coefficient bound), a Cutting Planes lower bound
`2 ^ E ≤ π_cp.size + 1` forces `2 ^ (Nat.sqrt E - 2) ≤ 20 * (spUnarySize π + n + 2)`. -/
theorem cp_exp_lb_to_unarySP_lb {n E : Nat} {cnf : CNF n}
    (hcp : ∀ π_cp : CPProof cnf, 2 ^ E ≤ π_cp.size + 1)
    (π : StabbingPlanesProof cnf) :
    2 ^ (Nat.sqrt E - 2) ≤ 20 * (spUnarySize π + n + 2) := by
  have hM : spQueryL1Max π ≤ spUnarySize π := spQueryL1Max_le_unarySize π
  have hS : spProofSize π ≤ spUnarySize π := spProofSize_le_spUnarySize π
  obtain ⟨π_cp, hsz⟩ := spStar_to_cp_exact π hM
  have hE_cp := hcp π_cp
  have htf_le : π.tree.totalFarkasTerms ≤ spProofSize π := by
    dsimp only [spProofSize, StabbingPlanesTree.proofSize]; omega
  have hlv_le : spLeaves π ≤ spProofSize π := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    dsimp only [spProofSize, StabbingPlanesTree.proofSize, spLeaves]; omega
  have hpot : 3 * π.tree.totalFarkasTerms + (17 * (spUnarySize π + 1) + 3 * n + 13) * spLeaves π ≤
      20 * (spUnarySize π + n + 2) * spProofSize π := by
    have h1 := Nat.mul_le_mul_left (17 * (spUnarySize π + 1) + 3 * n + 13) hlv_le
    have h2 : (17 * (spUnarySize π + 1) + 3 * n + 16) * spProofSize π ≤
        20 * (spUnarySize π + n + 2) * spProofSize π :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * spProofSize π + (17 * (spUnarySize π + 1) + 3 * n + 13) * spProofSize π =
        (17 * (spUnarySize π + 1) + 3 * n + 16) * spProofSize π := by ring
    omega
  let d := min (spDepth π) (Nat.log 2 (spLeaves π))
  have hprod : π_cp.size + 1 ≤ (spProofSize π + 2) * (20 * (spUnarySize π + n + 2)) ^ (d + 1) :=
    prod_bound_from_potential_m3 hpot (Nat.le_refl d) hsz
  have hlin0 : E ≤ (Nat.log 2 (spProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (spUnarySize π + n + 2)) + 1) * (d + 1) :=
    exp_le_from_pow_bound_m3 (by omega) (Nat.le_trans hE_cp hprod)
  have hd_log : d ≤ Nat.log 2 (spProofSize π + 2) :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.log_mono_right (b := 2) (by omega))
  have hlin : E ≤ (Nat.log 2 (spProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (spUnarySize π + n + 2)) + 1) * (Nat.log 2 (spProofSize π + 2) + 1) := by
    have hm := Nat.mul_le_mul_left (Nat.log 2 (20 * (spUnarySize π + n + 2)) + 1)
      (show d + 1 ≤ Nat.log 2 (spProofSize π + 2) + 1 by omega)
    omega
  exact inv_sqrt_exp_bound_m3 hS hlin

private theorem bcTree_counts_le_nodeCount_m3 {n : Nat} :
    ∀ t : BranchAndCutTree n, t.leaves ≤ t.nodeCount ∧ t.cutCount ≤ t.nodeCount
  | .leaf _ => ⟨Nat.le_refl 1, Nat.zero_le 1⟩
  | .cut _ sub => by
      obtain ⟨hl, hc⟩ := bcTree_counts_le_nodeCount_m3 sub
      dsimp only [BranchAndCutTree.leaves, BranchAndCutTree.cutCount, BranchAndCutTree.nodeCount]
      omega
  | .branch _ l r => by
      obtain ⟨hl1, hc1⟩ := bcTree_counts_le_nodeCount_m3 l
      obtain ⟨hl2, hc2⟩ := bcTree_counts_le_nodeCount_m3 r
      dsimp only [BranchAndCutTree.leaves, BranchAndCutTree.cutCount, BranchAndCutTree.nodeCount]
      omega

/-- **General `CP → Branch-and-Cut` Exponential Transfer (by `L_1` Bound `M`):**
Every `BranchAndCutProof cnf` with query `L_1` norm `bcQueryL1Max π ≤ M` inherits any Cutting
Planes exponential lower bound `2 ^ E ≤ π_cp.size + 1` as
`2 ^ (E / (Nat.log 2 (20 * (M + n + 2)) + 2) - 1) ≤ bcProofSize π + 2` and the depth-sensitive
bound `2 ^ (E - (Nat.log 2 (20 * (M + n + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤ bcProofSize π + 2`. -/
theorem cp_exp_lb_to_bcStar_l1_lb {n E M : Nat} {cnf : CNF n}
    (hcp : ∀ π_cp : CPProof cnf, 2 ^ E ≤ π_cp.size + 1)
    (π : BranchAndCutProof cnf) (hM : bcQueryL1Max π ≤ M) :
    2 ^ (E / (Nat.log 2 (20 * (M + n + 2)) + 2) - 1) ≤ bcProofSize π + 2 ∧
    2 ^ (E - (Nat.log 2 (20 * (M + n + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤ bcProofSize π + 2 := by
  obtain ⟨π_cp, hsz⟩ := branchAndCut_to_cp_exact π hM
  have hE_cp := hcp π_cp
  obtain ⟨hlv_nc, hcut_nc⟩ := bcTree_counts_le_nodeCount_m3 π.tree
  have htf_le : π.tree.totalFarkasTerms ≤ bcProofSize π := by
    dsimp only [bcProofSize, BranchAndCutTree.proofSize]; omega
  have hlv_le : bcLeaves π ≤ bcProofSize π := by
    dsimp only [bcLeaves, bcProofSize, BranchAndCutTree.proofSize]; omega
  have hcut_le : π.tree.cutCount ≤ bcProofSize π := by
    dsimp only [bcProofSize, BranchAndCutTree.proofSize]; omega
  have hpot : bcSimPotential n M π.tree ≤ 20 * (M + n + 2) * bcProofSize π := by
    dsimp only [bcSimPotential, bcSimOffset]
    dsimp only [bcLeaves] at hlv_le
    have h1 := Nat.mul_le_mul_left (17 * (M + 1) + 3 * n + 10 + 3) hlv_le
    have h2 : (17 * (M + 1) + 3 * n + 17) * bcProofSize π ≤
        20 * (M + n + 2) * bcProofSize π :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * bcProofSize π + (17 * (M + 1) + 3 * n + 10 + 3) * bcProofSize π +
        bcProofSize π = (17 * (M + 1) + 3 * n + 17) * bcProofSize π := by ring
    omega
  let d := min (bcBranchDepth π) (Nat.log 2 (bcLeaves π))
  have hprod : π_cp.size + 1 ≤ (bcProofSize π + 2) * (20 * (M + n + 2)) ^ (d + 1) :=
    prod_bound_from_potential_m3 hpot (Nat.le_refl d) hsz
  have hlin : E ≤ (Nat.log 2 (bcProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (M + n + 2)) + 1) * (d + 1) :=
    exp_le_from_pow_bound_m3 (by omega) (Nat.le_trans hE_cp hprod)
  have hd_log : d ≤ Nat.log 2 (bcProofSize π + 2) :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.log_mono_right (b := 2) (by omega))
  have hlin_dep : E ≤ (Nat.log 2 (bcProofSize π + 2) + 1) +
      (Nat.log 2 (20 * (M + n + 2)) + 1) * (bcBranchDepth π + 1) := by
    have hm := Nat.mul_le_mul_left (Nat.log 2 (20 * (M + n + 2)) + 1)
      (show d + 1 ≤ bcBranchDepth π + 1 by have := Nat.min_le_left (bcBranchDepth π) (Nat.log 2 (bcLeaves π)); omega)
    omega
  exact ⟨inv_div_exp_bound_m3 hd_log hlin, inv_depth_exp_bound_m3 hlin_dep⟩

private theorem bcQueryL1Max_le_mul_queryMaxCoeff_m3 {n : Nat} {cnf : CNF n}
    (π : BranchAndCutProof cnf) :
    bcQueryL1Max π ≤ n * bcQueryMaxCoeff π := by
  dsimp only [bcQueryL1Max, bcQueryMaxCoeff]
  induction π.tree with
  | leaf _ => exact Nat.zero_le _
  | cut _ sub ih => exact ih
  | branch q l r ihl ihr =>
      dsimp only [BranchAndCutTree.queryL1Max, BranchAndCutTree.queryMaxCoeff]
      refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩
      · exact Nat.le_trans (lineqL1Norm_le_mul_maxCoeff q)
          (Nat.mul_le_mul_left n (Nat.le_max_left _ _))
      · exact Nat.le_trans ihl (Nat.mul_le_mul_left n
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      · exact Nat.le_trans ihr (Nat.mul_le_mul_left n
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- **General `CP → Branch-and-Cut` Exponential Transfer (by Max Query Coefficient `W`):**
Whenever `bcQueryMaxCoeff π ≤ W`, any `2 ^ E` Cutting Planes lower bound yields
`2 ^ (E / (Nat.log 2 (20 * (W * n + n + 2)) + 2) - 1) ≤ bcProofSize π + 2`. -/
theorem cp_exp_lb_to_bcStar_coeff_lb {n E W : Nat} {cnf : CNF n}
    (hcp : ∀ π_cp : CPProof cnf, 2 ^ E ≤ π_cp.size + 1)
    (π : BranchAndCutProof cnf) (hW : bcQueryMaxCoeff π ≤ W) :
    2 ^ (E / (Nat.log 2 (20 * (W * n + n + 2)) + 2) - 1) ≤ bcProofSize π + 2 ∧
    2 ^ (E - (Nat.log 2 (20 * (W * n + n + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤ bcProofSize π + 2 := by
  have hM : bcQueryL1Max π ≤ W * n := by
    have h1 := bcQueryL1Max_le_mul_queryMaxCoeff_m3 π
    have h2 := Nat.mul_le_mul_left n hW
    rw [Nat.mul_comm n W] at h2
    exact Nat.le_trans h1 h2
  exact cp_exp_lb_to_bcStar_l1_lb hcp π hM

/-! ## Section 2: Unconditional Exponential Lower Bounds for `SP*`, `Unary-SP`, & `BC*` -/

/-- Variable count of `(cliqueColoringSplitCNF n k).toCNF`. -/
abbrev ccVarCount (n k : Nat) : Nat := k * n + n * (k - 1) + n * n

/-- Variable count of `(bmsSplitCNF m).toCNF`. -/
abbrev bmsVarCount (m : Nat) : Nat :=
  bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m + bmsVertices m * bmsVertices m

/-- **FGIPRTW Unconditional Exponential Lower Bound for Bounded-Coefficient `SP` on
Clique–Coloring (`spStar_clique_coloring_exp_lb`):**
For `2 ≤ t` and `1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n`, every Stabbing Planes refutation `π` of
`(cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF` with query coefficients bounded by `W` satisfies
`2 ^ (t / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ spProofSize π + 2`
(`2 ^ Ω((n / log² n) ^ (1 / 6) / log(W · n))`). -/
theorem spStar_clique_coloring_exp_lb {t n W : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hW : spQueryMaxCoeff π ≤ W) :
    let N := ccVarCount n (t ^ 2 + 1)
    2 ^ (t / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ spProofSize π + 2 ∧
    2 ^ (t - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (spDepth π + 1) - 1) ≤ spProofSize π + 2 :=
  cp_exp_lb_to_spStar_coeff_lb (fun π_cp => (cp_clique_coloring_tight_exp_lb ht hn π_cp).1) π hW

/-- **FGIPRTW Unconditional Exponential Lower Bound for `Unary-SP` on Clique–Coloring
(`unarySP_clique_coloring_exp_lb`):**
For `2 ≤ t` and `1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n`, every Stabbing Planes refutation `π` of
`(cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF` unconditionally satisfies
`2 ^ (Nat.sqrt t - 2) ≤ 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2)`
(`2 ^ Ω((n / log² n) ^ (1 / 12))` with no auxiliary restriction on coefficients). -/
theorem unarySP_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ (Nat.sqrt t - 2) ≤ 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2) :=
  cp_exp_lb_to_unarySP_lb (fun π_cp => (cp_clique_coloring_tight_exp_lb ht hn π_cp).1) π

/-- **FGIPRTW Unconditional Exponential Lower Bound for Bounded-Coefficient Branch-and-Cut on
Clique–Coloring (`bcStar_clique_coloring_exp_lb`):**
Every `BranchAndCutProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF` with `bcQueryMaxCoeff π ≤ W`
satisfies `2 ^ (t / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ bcProofSize π + 2`. -/
theorem bcStar_clique_coloring_exp_lb {t n W : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (π : BranchAndCutProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hW : bcQueryMaxCoeff π ≤ W) :
    let N := ccVarCount n (t ^ 2 + 1)
    2 ^ (t / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ bcProofSize π + 2 ∧
    2 ^ (t - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤ bcProofSize π + 2 :=
  cp_exp_lb_to_bcStar_coeff_lb (fun π_cp => (cp_clique_coloring_tight_exp_lb ht hn π_cp).1) π hW

/-- **Unconditional Superpolynomial `Unary-SP` Lower Bound on Clique–Coloring
(`unarySP_clique_coloring_superpoly`):**
For every polynomial `A * n ^ d`, there exist `n` and `k ≤ n` such that every Stabbing Planes
refutation `π` of `(cliqueColoringSplitCNF n k).toCNF` satisfies `A * n ^ d < spUnarySize π`. -/
theorem unarySP_clique_coloring_superpoly (A d : Nat) :
    ∃ n k : Nat, k ≤ n ∧
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n k).toCNF,
        A * n ^ d < spUnarySize π := by
  -- Choose `s` via `exp_dominates_poly 1 (18 * (d + 3) + A + 100)` so `2 ^ s` beats linear in `s`.
  let C := 18 * (d + 3) + Nat.log 2 (A + 2) + 100
  obtain ⟨s, hs2, hbeat⟩ := exp_dominates_poly 1 C
  have hbeat1 : C * (s + 2) < 2 ^ s := by simpa only [Nat.pow_one] using hbeat
  let t := 2 ^ (2 * s)
  have ht2 : 2 ≤ t := by
    dsimp only [t]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  let n := 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2
  have hk_le_n : t ^ 2 + 1 ≤ n := by
    dsimp only [n]
    have ht_pow : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlog_pos : 16 ≤ (Nat.log2 t + 4) ^ 2 := by
      calc 16 = 4 ^ 2 := rfl
        _ ≤ (Nat.log2 t + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1024 * t ^ 2 * 16 ≤ 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 1024 ht_pow) hlog_pos
    have ht2_pos : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
    omega
  refine ⟨n, t ^ 2 + 1, hk_le_n, fun π => ?_⟩
  have hlb := unarySP_clique_coloring_exp_lb ht2 (Nat.le_refl n) π
  have hsqrt : Nat.sqrt t = 2 ^ s := by
    have hmul : t = 2 ^ s * 2 ^ s := by
      dsimp only [t]; rw [← Nat.pow_add]; congr 1; omega
    rw [hmul, Nat.sqrt_eq]
  rw [hsqrt] at hlb
  have hlogt : Nat.log2 t ≤ 2 * s := by
    dsimp only [t]; rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  have hn_le_pow : n ≤ 2 ^ (14 * s + 16) := by
    have h1024 : 1024 = 2 ^ 10 := by decide
    have ht6 : t ^ 6 = 2 ^ (12 * s) := by
      dsimp only [t]; rw [← Nat.pow_mul]; congr 1; omega
    have hlog_pow : Nat.log2 t + 4 ≤ 2 ^ (s + 3) := by
      have hs_pow : s + 2 < 2 ^ s := by
        have : s + 2 ≤ C * (s + 2) := Nat.le_mul_of_pos_left _ (by dsimp only [C]; omega)
        omega
      have h8 : 2 ^ (s + 3) = 8 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
      omega
    have hsq_pow : (Nat.log2 t + 4) ^ 2 ≤ 2 ^ (2 * s + 6) := by
      calc (Nat.log2 t + 4) ^ 2 ≤ (2 ^ (s + 3)) ^ 2 := Nat.pow_le_pow_left hlog_pow 2
        _ = 2 ^ ((s + 3) * 2) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (2 * s + 6) := by congr 1; omega
    calc n = 2 ^ 10 * 2 ^ (12 * s) * (Nat.log2 t + 4) ^ 2 := by dsimp only [n]; rw [h1024, ht6]
      _ ≤ 2 ^ 10 * 2 ^ (12 * s) * 2 ^ (2 * s + 6) := Nat.mul_le_mul_left _ hsq_pow
      _ = 2 ^ (14 * s + 16) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hcc_le : ccVarCount n (t ^ 2 + 1) ≤ 3 * n ^ 2 := by
    dsimp only [ccVarCount]
    have h1 : (t ^ 2 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk_le_n
    have h2 : n * (t ^ 2 + 1 - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
    have hsq : n ^ 2 = n * n := Nat.pow_two n
    rw [hsq]; omega
  by_contra hle
  have hU_le : spUnarySize π ≤ A * n ^ d := by omega
  have hn_pos : 1 ≤ n := by omega
  have hnd_ge : 1 ≤ n ^ d := Nat.pow_pos hn_pos
  have hn2_le : n ^ 2 ≤ n ^ (d + 2) := Nat.pow_le_pow_right hn_pos (by omega)
  have hnd_le : n ^ d ≤ n ^ (d + 2) := Nat.pow_le_pow_right hn_pos (by omega)
  have hA_pow : 20 * (A + 6) ≤ 2 ^ (Nat.log 2 (A + 2) + 8) := by
    have hA2 := nat_le_two_pow_log_succ_m3 (A + 2)
    have hmul : 20 * (A + 6) ≤ 120 * (A + 2) := by omega
    have h128 : 2 ^ (Nat.log 2 (A + 2) + 8) = 128 * 2 ^ (Nat.log 2 (A + 2) + 1) := by
      have : Nat.log 2 (A + 2) + 8 = (Nat.log 2 (A + 2) + 1) + 7 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    omega
  have hrhs_le : 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2) ≤
      20 * (A + 6) * n ^ (d + 2) := by
    have h1 : spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2 ≤ (A + 6) * n ^ (d + 2) := by
      have hAn : A * n ^ d ≤ A * n ^ (d + 2) := Nat.mul_le_mul_left A hnd_le
      have h2 : 2 ≤ 3 * n ^ (d + 2) := by
        have := Nat.pow_pos (a := n) (n := d + 2) hn_pos; omega
      have h3 : (A + 6) * n ^ (d + 2) = A * n ^ (d + 2) + 3 * n ^ (d + 2) + 3 * n ^ (d + 2) := by
        ring
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left 20 h1)
      (Nat.le_of_eq (Nat.mul_assoc 20 (A + 6) (n ^ (d + 2))).symm)
  have hnd2_pow : n ^ (d + 2) ≤ 2 ^ ((14 * s + 16) * (d + 2)) := by
    calc n ^ (d + 2) ≤ (2 ^ (14 * s + 16)) ^ (d + 2) := Nat.pow_le_pow_left hn_le_pow (d + 2)
      _ = 2 ^ ((14 * s + 16) * (d + 2)) := (Nat.pow_mul 2 _ _).symm
  have hrhs_pow : 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2) ≤
      2 ^ (Nat.log 2 (A + 2) + 8 + (14 * s + 16) * (d + 2)) := by
    calc 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2)
        ≤ 20 * (A + 6) * n ^ (d + 2) := hrhs_le
      _ ≤ 2 ^ (Nat.log 2 (A + 2) + 8) * 2 ^ ((14 * s + 16) * (d + 2)) :=
          Nat.mul_le_mul hA_pow hnd2_pow
      _ = 2 ^ (Nat.log 2 (A + 2) + 8 + (14 * s + 16) * (d + 2)) := (Nat.pow_add 2 _ _).symm
  have hexp_lt : Nat.log 2 (A + 2) + 8 + (14 * s + 16) * (d + 2) < 2 ^ s - 2 := by
    have h1 : (14 * s + 16) * (d + 2) ≤ 18 * (d + 3) * (s + 2) := by nlinarith
    have h2 : Nat.log 2 (A + 2) + 12 ≤ (Nat.log 2 (A + 2) + 100) * (s + 2) := by nlinarith
    have h3 : 18 * (d + 3) * (s + 2) + (Nat.log 2 (A + 2) + 100) * (s + 2) = C * (s + 2) := by
      dsimp only [C]; ring
    omega
  have hlt := Nat.lt_of_le_of_lt hrhs_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt)
  omega

/-- **FGIPRTW Unconditional Exponential Lower Bound for Bounded-Coefficient `SP` on Broken
Mosquito Screen (`spStar_bms_exp_lb`):**
For `2 ≤ r` and `128 * r ^ 6 + 2 ≤ m`, every `StabbingPlanesProof (bmsSplitCNF m).toCNF` with
query coefficients bounded by `W` satisfies
`2 ^ (r / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ spProofSize π + 2`
(`2 ^ Ω(m ^ (1 / 6) / log(W · m))`). -/
theorem spStar_bms_exp_lb {m r W : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (π : StabbingPlanesProof (bmsSplitCNF m).toCNF) (hW : spQueryMaxCoeff π ≤ W) :
    let N := bmsVarCount m
    2 ^ (r / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ spProofSize π + 2 ∧
    2 ^ (r - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (spDepth π + 1) - 1) ≤ spProofSize π + 2 :=
  cp_exp_lb_to_spStar_coeff_lb (fun π_cp => (cp_bms_exp_lb hr hm π_cp).1) π hW

/-- **FGIPRTW Unconditional Exponential Lower Bound for `Unary-SP` on Broken Mosquito Screen
(`unarySP_bms_exp_lb`):**
For `2 ≤ r` and `128 * r ^ 6 + 2 ≤ m`, every `StabbingPlanesProof (bmsSplitCNF m).toCNF`
unconditionally satisfies `2 ^ (Nat.sqrt r - 2) ≤ 20 * (spUnarySize π + bmsVarCount m + 2)`
(`2 ^ Ω(m ^ (1 / 12))`). -/
theorem unarySP_bms_exp_lb {m r : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (π : StabbingPlanesProof (bmsSplitCNF m).toCNF) :
    2 ^ (Nat.sqrt r - 2) ≤ 20 * (spUnarySize π + bmsVarCount m + 2) :=
  cp_exp_lb_to_unarySP_lb (fun π_cp => (cp_bms_exp_lb hr hm π_cp).1) π

/-- **FGIPRTW Unconditional Exponential Lower Bound for Bounded-Coefficient Branch-and-Cut on
Broken Mosquito Screen (`bcStar_bms_exp_lb`):**
Every `BranchAndCutProof (bmsSplitCNF m).toCNF` with `bcQueryMaxCoeff π ≤ W` satisfies
`2 ^ (r / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ bcProofSize π + 2`. -/
theorem bcStar_bms_exp_lb {m r W : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (π : BranchAndCutProof (bmsSplitCNF m).toCNF) (hW : bcQueryMaxCoeff π ≤ W) :
    let N := bmsVarCount m
    2 ^ (r / (Nat.log 2 (20 * (W * N + N + 2)) + 2) - 1) ≤ bcProofSize π + 2 ∧
    2 ^ (r - (Nat.log 2 (20 * (W * N + N + 2)) + 1) * (bcBranchDepth π + 1) - 1) ≤ bcProofSize π + 2 :=
  cp_exp_lb_to_bcStar_coeff_lb (fun π_cp => (cp_bms_exp_lb hr hm π_cp).1) π hW

/-- **FGIPRTW High-Probability Exponential Lower Bounds for `SP*`, `Unary-SP`, & `BC*` on Random
`Θ(log n)`-CNFs (`spStar_and_unarySP_random_kcnf_exp_lb`):**
For every `n₀` with `112 ≤ Nat.log2 n₀`, at least a `1 - 2 ^ (-hpParamL n₀)` fraction of random
`hpParamM n₀`-clause `hpParamK n₀`-CNFs over `2 * n₀` variables are simultaneously unsatisfiable and
exponentially hard (`2 ^ Ω(n ^ (1 / 8) / log(W · n))` for `SP_W` and `BC_W`, and
`2 ^ Ω(n ^ (1 / 16))` unconditionally for `Unary-SP`). -/
theorem spStar_and_unarySP_random_kcnf_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    let badAndSat := @Finset.filter _
      (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
        ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ
    2 ^ hpParamL n₀ * badAndSat.card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F ∉ badAndSat →
      F.toCNF.Unsatisfiable ∧
      (∀ (W : Nat) (π : StabbingPlanesProof F.toCNF), spQueryMaxCoeff π ≤ W →
        2 ^ ((hpParamT n₀ - 1) / (Nat.log 2 (20 * (W * (n₀ + n₀) + (n₀ + n₀) + 2)) + 2) - 1) ≤
          spProofSize π + 2) ∧
      (∀ π : StabbingPlanesProof F.toCNF,
        2 ^ (Nat.sqrt (hpParamT n₀ - 1) - 2) ≤ 20 * (spUnarySize π + (n₀ + n₀) + 2)) ∧
      (∀ (W : Nat) (π : BranchAndCutProof F.toCNF), bcQueryMaxCoeff π ≤ W →
        2 ^ ((hpParamT n₀ - 1) / (Nat.log 2 (20 * (W * (n₀ + n₀) + (n₀ + n₀) + 2)) + 2) - 1) ≤
          bcProofSize π + 2) := by
  intro badAndSat
  obtain ⟨hcard, hgood⟩ := hrubes_pudlak_random_kcnf_cp_exp_lb hln
  refine ⟨hcard, fun F hF => ?_⟩
  obtain ⟨hunsat, hcp⟩ := hgood F hF
  have hcp1 : ∀ π_cp : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π_cp.size + 1 := fun π_cp =>
    Nat.le_trans (hcp π_cp) (Nat.le_succ _)
  exact ⟨hunsat,
    fun W π hW => (cp_exp_lb_to_spStar_coeff_lb hcp1 π hW).1,
    fun π => cp_exp_lb_to_unarySP_lb hcp1 π,
    fun W π hW => (cp_exp_lb_to_bcStar_coeff_lb hcp1 π hW).1⟩

/-! ## Section 3: Strict Separation Atlas for Semi-Algebraic Proof Systems -/

/-- Cutting Planes polynomially simulates general DAG Resolution (`DAGRes ≤_p CP`). -/
theorem cp_p_simulates_dagRes_sys : PSimulates cuttingPlanesSystem dagResSystem := by
  refine ⟨6, 2, fun {n cnf} π => ?_⟩
  obtain ⟨ρ, hρ⟩ := cp_p_simulates_dagRes π
  refine ⟨ρ, ?_⟩
  show ρ.size ≤ 6 * (π.size + cnfSize cnf + n + 2) ^ 2
  have h1 : 6 * n + 2 ≤ 6 * (π.size + cnfSize cnf + n + 2) := by omega
  have h2 : π.size + 1 ≤ π.size + cnfSize cnf + n + 2 := by omega
  calc ρ.size ≤ (6 * n + 2) * π.size + 3 := hρ
    _ ≤ (6 * (π.size + cnfSize cnf + n + 2)) * (π.size + 1) := by
        have hmul := Nat.mul_le_mul h1 (Nat.le_refl π.size)
        have h3 : 3 ≤ 6 * (π.size + cnfSize cnf + n + 2) := by omega
        linarith
    _ ≤ (6 * (π.size + cnfSize cnf + n + 2)) * (π.size + cnfSize cnf + n + 2) :=
        Nat.mul_le_mul_left _ h2
    _ = 6 * (π.size + cnfSize cnf + n + 2) ^ 2 := by ring

/-- Cutting Planes quasipolynomially simulates general DAG Resolution (`DAGRes ≤_{qp} CP`). -/
theorem cp_qp_simulates_dagRes : QPSimulates cuttingPlanesSystem dagResSystem :=
  psimulates_to_qpSimulates cp_p_simulates_dagRes_sys

private theorem qpBound_le_two_pow_of_le_two_pow_m3 {c S E : Nat} (hSE : S + 2 ≤ 2 ^ E) :
    qpBound c S ≤ 2 ^ ((E + 1) ^ (c + 1)) := by
  dsimp only [qpBound]
  have hlog : Nat.log 2 (S + 2) ≤ E := by
    have := Nat.log_mono_right (b := 2) hSE
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have hlog1 : Nat.log 2 (S + 2) + 1 ≤ E + 1 := by omega
  have hpow_le : (Nat.log 2 (S + 2) + 1) ^ c ≤ (E + 1) ^ c := Nat.pow_le_pow_left hlog1 c
  calc (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)
      ≤ (2 ^ E) ^ ((Nat.log 2 (S + 2) + 1) ^ c) := Nat.pow_le_pow_left hSE _
    _ = 2 ^ (E * (Nat.log 2 (S + 2) + 1) ^ c) := (Nat.pow_mul 2 _ _).symm
    _ ≤ 2 ^ ((E + 1) ^ (c + 1)) := by
        refine Nat.pow_le_pow_right (by decide : 1 ≤ 2) ?_
        rw [Nat.pow_succ, Nat.mul_comm ((E + 1) ^ c) (E + 1)]
        exact Nat.mul_le_mul (by omega) hpow_le

private theorem grid_dagRes_beats_qp_arith_m3 {c A K t : Nat}
    (hbeat : (A + 1) ^ (c + 1) * (t + 2) ^ (K * (c + 1)) < 2 ^ t)
    {m : Nat} (hm_eq : m = 64 * 2 ^ t)
    {S sz : Nat} (hS : S + 2 ≤ 2 ^ (A * (t + 1) ^ K))
    (hsz_qp : sz ≤ qpBound c S) (hlb : 2 ^ (m ^ 2 / 4096) ≤ sz) : False := by
  have hqp := qpBound_le_two_pow_of_le_two_pow_m3 (c := c) hS
  have h1 : A * (t + 1) ^ K + 1 ≤ (A + 1) * (t + 2) ^ K := by
    have hp : (t + 1) ^ K ≤ (t + 2) ^ K := Nat.pow_le_pow_left (by omega) K
    have hp1 : 1 ≤ (t + 2) ^ K := Nat.pow_pos (by omega)
    have hmul : A * (t + 1) ^ K ≤ A * (t + 2) ^ K := Nat.mul_le_mul_left A hp
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hexp : (A * (t + 1) ^ K + 1) ^ (c + 1) ≤ (A + 1) ^ (c + 1) * (t + 2) ^ (K * (c + 1)) := by
    calc (A * (t + 1) ^ K + 1) ^ (c + 1)
        ≤ ((A + 1) * (t + 2) ^ K) ^ (c + 1) := Nat.pow_le_pow_left h1 (c + 1)
      _ = (A + 1) ^ (c + 1) * ((t + 2) ^ K) ^ (c + 1) := Nat.mul_pow _ _ _
      _ = (A + 1) ^ (c + 1) * (t + 2) ^ (K * (c + 1)) := by rw [← Nat.pow_mul]
  have hdiv : m ^ 2 / 4096 = 2 ^ t * 2 ^ t := by
    have hsq : m ^ 2 = 2 ^ t * 2 ^ t * 4096 := by
      rw [hm_eq, Nat.pow_two]; ring
    rw [hsq, Nat.mul_div_cancel _ (by decide : 0 < 4096)]
  have ht_le : 2 ^ t ≤ m ^ 2 / 4096 := by
    rw [hdiv]; exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hlt : sz < 2 ^ (m ^ 2 / 4096) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsz_qp hqp)
      (Nat.pow_lt_pow_right (by decide : 1 < 2)
        (Nat.lt_of_le_of_lt hexp (Nat.lt_of_lt_of_le hbeat ht_le)))
  omega

/-- **Unconditional Quasipolynomial Separation `DAGRes ≰_{qp} CP`
(`dagRes_cannot_qp_simulate_cp`):**
General DAG Resolution cannot even *quasipolynomially* simulate Cutting Planes, witnessed by 4D grid
Tseitin (`cp_gridTseitin_quasipoly_ub` `2 ^ O(log^4 m)` vs. `gridTseitin_dag_resolution_lower_bound`
`2 ^ Ω(m ^ 2)`). -/
theorem dagRes_cannot_qp_simulate_cp : ¬ QPSimulates dagResSystem cuttingPlanesSystem := by
  rintro ⟨c, hsim⟩
  obtain ⟨t, ht2, hbeat⟩ := exp_dominates_poly (4 * (c + 1)) (6000001 ^ (c + 1))
  let m := 64 * 2 ^ t
  have hm : 2 ≤ m := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
  obtain ⟨π_cp, hcp⟩ := cp_gridTseitin_quasipoly_ub t (by omega)
  obtain ⟨π_dag, hdag⟩ := hsim (cnf := gridTseitinCNF m hm) π_cp
  exact grid_dagRes_beats_qp_arith_m3 hbeat rfl hcp hdag
    (gridTseitin_dag_resolution_lower_bound m hm π_dag)

/-- **Unconditional Quasipolynomial Separation `DAGRes ≰_{qp} Unary-SP`
(`dagRes_cannot_qp_simulate_unarySP`):**
General DAG Resolution cannot quasipolynomially simulate unary-weight Stabbing Planes, witnessed by
4D grid Tseitin (`2 ^ O(log^2 m)` `Unary-SP` vs. `2 ^ Ω(m ^ 2)` `DAGRes`). -/
theorem dagRes_cannot_qp_simulate_unarySP : ¬ QPSimulates dagResSystem unarySPSystem := by
  rintro ⟨c, hsim⟩
  obtain ⟨t, ht2, hbeat⟩ := exp_dominates_poly (2 * (c + 1)) (1301 ^ (c + 1))
  let m := 64 * 2 ^ t
  have hm : 2 ≤ m := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
  obtain ⟨π_sp, hsp⟩ := gridTseitin_sp_quasipoly t (by omega)
  obtain ⟨π_dag, hdag⟩ := hsim (cnf := gridTseitinCNF m hm) π_sp
  exact grid_dagRes_beats_qp_arith_m3 hbeat rfl hsp hdag
    (gridTseitin_dag_resolution_lower_bound m hm π_dag)

/-- **Unconditional Quasipolynomial Separation `DAGRes ≰_{qp} SP`
(`dagRes_cannot_qp_simulate_sp`):**
General DAG Resolution cannot quasipolynomially simulate arbitrary-weight Stabbing Planes. -/
theorem dagRes_cannot_qp_simulate_sp : ¬ QPSimulates dagResSystem spSystem := by
  rintro ⟨c, hsim⟩
  apply dagRes_cannot_qp_simulate_unarySP
  refine ⟨c, fun {n cnf} π => ?_⟩
  obtain ⟨π_dag, hdag⟩ := hsim π
  refine ⟨π_dag, Nat.le_trans hdag ?_⟩
  have hle : spProofSize π + cnfSize cnf + n + 2 ≤ spUnarySize π + cnfSize cnf + n + 2 := by
    have := spProofSize_le_spUnarySize π; omega
  dsimp only [qpBound]
  exact Nat.le_trans (Nat.pow_le_pow_left hle _)
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hle) 1) c))

/-- **Strict Quasipolynomial Separation `DAGRes ⊊_{qp} CP` (`dagRes_strictly_qp_dominated_by_cp`):**
Unites `DAGRes ≤_p CP` (`≤_{qp}`) with `DAGRes ≰_{qp} CP` and BOTH explicit separation witnesses:
1. 4D Grid Tseitin (`2 ^ O(log^4 m)` `CP` vs. `2 ^ Ω(m ^ 2)` `DAGRes`), and
2. Pigeonhole Principle `phpCNF n` (`O(n ^ 3)` `CP` vs. `2 ^ Ω(n ^ (1 / 125))` `DAGRes`). -/
theorem dagRes_strictly_qp_dominated_by_cp :
    PSimulates cuttingPlanesSystem dagResSystem ∧
    QPSimulates cuttingPlanesSystem dagResSystem ∧
    ¬ QPSimulates dagResSystem cuttingPlanesSystem ∧
    (∀ (t : Nat) (_ht : 1 ≤ t),
      let m := 64 * 2 ^ t
      have hm : 2 ≤ m := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
      (∃ π_cp : CPProof (gridTseitinCNF m hm),
        π_cp.size + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2 ≤
          2 ^ (6000000 * (t + 1) ^ 4)) ∧
      (∀ π_dag : DAGResProof (gridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ π_dag.size)) ∧
    (∀ n : Nat,
      (∃ π_cp : CPProof (phpCNF n), π_cp.size ≤ 3 * (n + 1) ^ 3) ∧
      (4 ^ 125 ≤ n → ∀ π_dag : DAGResProof (phpCNF n),
        2 ^ (natRoot 125 n) ≤
          (π_dag.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1)) := by
  refine ⟨cp_p_simulates_dagRes_sys, cp_qp_simulates_dagRes, dagRes_cannot_qp_simulate_cp,
    fun t ht => ?_, fun n => ⟨cutting_planes_proves_php_poly_size n,
      fun hn π_dag => (dagRes_php_exp_lower_bound n hn π_dag).2⟩⟩
  exact ⟨cp_gridTseitin_quasipoly_ub t ht,
    fun π_dag => gridTseitin_dag_resolution_lower_bound _ _ π_dag⟩

/-! ### Part 3B: Constructive Unary Simulations (`Unary-CP ≤_p Unary-SP`, `TreeRes ⊊_p Unary-SP`) -/

private theorem lineqLits_len_eq_l1Norm_m3 {n : Nat} (l : CPLineq n) :
    (lineqLits l).length = lineqL1Norm l := by
  dsimp only [lineqLits, lineqL1Norm]
  suffices ∀ (vs : List (Fin n)) (init : Nat),
      init + (vs.flatMap fun v => coeffLits v (l.coeffs v)).length =
        vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init by
    have h := this (List.finRange n) 0
    simpa only [Nat.zero_add] using h
  intro vs
  induction vs with
  | nil => intro init; simp
  | cons v vs ih =>
      intro init
      rw [List.flatMap_cons, List.length_append, List.foldl_cons]
      have hlen : (coeffLits v (l.coeffs v)).length = (l.coeffs v).natAbs := by
        dsimp only [coeffLits]; split <;> simp only [List.length_replicate] <;> omega
      rw [hlen, ← Nat.add_assoc, ih (init + (l.coeffs v).natAbs)]

private theorem lineqShift_le_l1Norm_m3 {n : Nat} (l : CPLineq n) :
    lineqShift l ≤ lineqL1Norm l := by
  dsimp only [lineqShift, lineqL1Norm]
  suffices ∀ (vs : List (Fin n)) (init : Nat),
      init + shiftSum l.coeffs vs ≤ vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init by
    have h := this (List.finRange n) 0
    simpa only [Nat.zero_add] using h
  intro vs
  induction vs with
  | nil => intro init; simp [shiftSum]
  | cons v vs ih =>
      intro init
      rw [shiftSum, List.foldl_cons]
      have hcs : coeffShift (l.coeffs v) ≤ (l.coeffs v).natAbs := by
        dsimp only [coeffShift]; split <;> omega
      have hrec := ih (init + (l.coeffs v).natAbs)
      omega

private theorem cplineqUnaryWeight_eq_l1_add_m3 {n : Nat} (l : CPLineq n) :
    cplineqUnaryWeight l = lineqL1Norm l + l.rhs.natAbs + 1 := by
  dsimp only [cplineqUnaryWeight, lineqL1Norm]
  suffices ∀ (vs : List (Fin n)) (init : Nat),
      vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init =
        init + vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) 0 by
    rw [this (List.finRange n) (l.rhs.natAbs + 1)]; omega
  intro vs
  induction vs with
  | nil => intro init; simp
  | cons v vs ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + (l.coeffs v).natAbs), ih (l.coeffs v).natAbs]
      omega

private theorem lineqUnaryWeight_le_two_cpUnaryWeight_m3 {n : Nat} (l : CPLineq n) :
    lineqUnaryWeight l ≤ 2 * cplineqUnaryWeight l := by
  have h1 := lineqLits_len_eq_l1Norm_m3 l
  have h2 := lineqShift_le_l1Norm_m3 l
  have h3 := cplineqUnaryWeight_eq_l1_add_m3 l
  dsimp only [lineqUnaryWeight]
  omega

private theorem lineqUnaryWeight_negSlab_le_two_cpUnaryWeight_m3 {n : Nat} (l : CPLineq n) :
    lineqUnaryWeight (negSlab l) ≤ 2 * cplineqUnaryWeight l + 1 := by
  have h1 := lineqLits_len_eq_l1Norm_m3 (negSlab l)
  have h2 := lineqShift_le_l1Norm_m3 (negSlab l)
  have h3 := cplineqUnaryWeight_eq_l1_add_m3 l
  have hl1 : lineqL1Norm (negSlab l) = lineqL1Norm l := by
    dsimp only [lineqL1Norm, negSlab]
    congr 1; funext acc v; simp only [Int.natAbs_neg]
  have hrhs : (negSlab l).rhs.natAbs ≤ l.rhs.natAbs + 1 := by
    dsimp only [negSlab]; omega
  dsimp only [lineqUnaryWeight]
  omega

private theorem cpStep_ineq_unaryWeight_lt_m3 {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    cplineqUnaryWeight (s.ineq prev) + 1 ≤ cpStepUnarySize prev s := by
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepUnarySize, CPStep.ineq, spBoxNonneg]; omega
  | axiomUpper v =>
      dsimp only [cpStepUnarySize, CPStep.ineq, spBoxUpper]; omega
  | axiomClause c =>
      dsimp only [cpStepUnarySize, CPStep.ineq]; omega
  | add i j =>
      dsimp only [cpStepUnarySize, CPStep.ineq]; omega
  | scale k i =>
      dsimp only [cpStepUnarySize, CPStep.ineq]; omega
  | div d i =>
      dsimp only [cpStepUnarySize, CPStep.ineq]; omega

private theorem cpRun_unaryWeight_le_m3 {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (M : Nat),
      (∀ l ∈ prev, cplineqUnaryWeight l ≤ M) →
      ∀ l ∈ cpRun prev ss, cplineqUnaryWeight l ≤ M + cpStepsUnarySizeAux prev ss
  | prev, [], M, hprev, l, hl => by
      dsimp only [cpRun, cpStepsUnarySizeAux] at hl ⊢
      have := hprev l hl; omega
  | prev, s :: ss, M, hprev, l, hl => by
      dsimp only [cpRun, cpStepsUnarySizeAux] at hl ⊢
      have hs := cpStep_ineq_unaryWeight_lt_m3 prev s
      have hnext : ∀ x ∈ prev ++ [s.ineq prev], cplineqUnaryWeight x ≤ M + cpStepUnarySize prev s := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · have := hprev x h1; omega
        · rw [List.mem_singleton.mp h2]; omega
      have hrec := cpRun_unaryWeight_le_m3 (prev ++ [s.ineq prev]) ss (M + cpStepUnarySize prev s)
        hnext l hl
      omega

private theorem getD_append_self_m3 {n : Nat} (prev : List (CPLineq n)) (q : CPLineq n) :
    (prev ++ [q]).getD prev.length (.zero n) = q := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_append_lt_m3 {n : Nat} (prev : List (CPLineq n)) (q : CPLineq n)
    {i : Nat} (hi : i < prev.length) :
    (prev ++ [q]).getD i (.zero n) = prev.getD i (.zero n) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem cpStepClose_unary_le_m3 {n : Nat} {cnf : CNF n} (prev : List (CPLineq n))
    (s : CPStep n) (hs : s.isValid cnf prev = true) :
    let q := s.ineq prev
    lineqUnaryWeight q + lineqUnaryWeight (negSlab q) +
      (cpStepCloseCert prev s).unaryWeight (prev ++ [negSlab q]) + 2 ≤
      32 * (cpStepUnarySize prev s) ^ 2 := by
  intro q
  have hq := lineqUnaryWeight_le_two_cpUnaryWeight_m3 q
  have hnq := lineqUnaryWeight_negSlab_le_two_cpUnaryWeight_m3 q
  have hu_ge : 1 ≤ cpStepUnarySize prev s := by
    have := cpStep_ineq_unaryWeight_lt_m3 prev s; omega
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepCloseCert, FarkasCert.unaryWeight, List.foldr_cons, List.foldr_nil,
        SPBaseSource.ineq]
      rw [getD_append_self_m3]
      have hw : cplineqUnaryWeight (spBoxNonneg v) + 1 ≤ cpStepUnarySize prev (.axiomNonneg v) :=
        cpStep_ineq_unaryWeight_lt_m3 prev (.axiomNonneg v)
      have hqeq : q = spBoxNonneg v := rfl
      rw [hqeq] at hq hnq ⊢
      have hsq : cpStepUnarySize prev (.axiomNonneg v) ≤ (cpStepUnarySize prev (.axiomNonneg v)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
  | axiomUpper v =>
      dsimp only [cpStepCloseCert, FarkasCert.unaryWeight, List.foldr_cons, List.foldr_nil,
        SPBaseSource.ineq]
      rw [getD_append_self_m3]
      have hw : cplineqUnaryWeight (spBoxUpper v) + 1 ≤ cpStepUnarySize prev (.axiomUpper v) :=
        cpStep_ineq_unaryWeight_lt_m3 prev (.axiomUpper v)
      have hqeq : q = spBoxUpper v := rfl
      rw [hqeq] at hq hnq ⊢
      have hsq : cpStepUnarySize prev (.axiomUpper v) ≤ (cpStepUnarySize prev (.axiomUpper v)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
  | axiomClause c =>
      dsimp only [cpStepCloseCert, FarkasCert.unaryWeight, List.foldr_cons, List.foldr_nil,
        SPBaseSource.ineq]
      rw [getD_append_self_m3]
      have hw : cplineqUnaryWeight (clauseToCPLineq c) + 1 ≤ cpStepUnarySize prev (.axiomClause c) :=
        cpStep_ineq_unaryWeight_lt_m3 prev (.axiomClause c)
      have hqeq : q = clauseToCPLineq c := rfl
      rw [hqeq] at hq hnq ⊢
      have hsq : cpStepUnarySize prev (.axiomClause c) ≤ (cpStepUnarySize prev (.axiomClause c)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [cpStepCloseCert, FarkasCert.unaryWeight, List.foldr_cons, List.foldr_nil,
        SPBaseSource.ineq]
      rw [getD_append_self_m3, getD_append_lt_m3 _ _ hs.1, getD_append_lt_m3 _ _ hs.2]
      have hi := lineqUnaryWeight_le_two_cpUnaryWeight_m3 (prev.getD i (.zero n))
      have hj := lineqUnaryWeight_le_two_cpUnaryWeight_m3 (prev.getD j (.zero n))
      have hu : cpStepUnarySize prev (.add i j) =
          1 + cplineqUnaryWeight (prev.getD i (.zero n)) +
          cplineqUnaryWeight (prev.getD j (.zero n)) + cplineqUnaryWeight q := rfl
      have hsq : cpStepUnarySize prev (.add i j) ≤ (cpStepUnarySize prev (.add i j)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
  | scale k i =>
      simp only [CPStep.isValid, decide_eq_true_eq] at hs
      dsimp only [cpStepCloseCert, FarkasCert.unaryWeight, List.foldr_cons, List.foldr_nil,
        SPBaseSource.ineq]
      rw [getD_append_self_m3, getD_append_lt_m3 _ _ hs]
      have hi := lineqUnaryWeight_le_two_cpUnaryWeight_m3 (prev.getD i (.zero n))
      have hu : cpStepUnarySize prev (.scale k i) =
          1 + k + cplineqUnaryWeight (prev.getD i (.zero n)) + cplineqUnaryWeight q := rfl
      have hmul : (k + 1) * (lineqUnaryWeight (prev.getD i (.zero n)) + 1) ≤
          4 * (cpStepUnarySize prev (.scale k i)) ^ 2 := by
        have h1 : k + 1 ≤ cpStepUnarySize prev (.scale k i) := by omega
        have h2 : lineqUnaryWeight (prev.getD i (.zero n)) + 1 ≤
            4 * cpStepUnarySize prev (.scale k i) := by omega
        calc (k + 1) * (lineqUnaryWeight (prev.getD i (.zero n)) + 1)
            ≤ cpStepUnarySize prev (.scale k i) * (4 * cpStepUnarySize prev (.scale k i)) :=
              Nat.mul_le_mul h1 h2
          _ = 4 * (cpStepUnarySize prev (.scale k i)) ^ 2 := by rw [Nat.pow_two]; ring
      have hsq : cpStepUnarySize prev (.scale k i) ≤ (cpStepUnarySize prev (.scale k i)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [cpStepCloseCert, FarkasCert.unaryWeight, List.foldr_cons, List.foldr_nil,
        SPBaseSource.ineq]
      rw [getD_append_self_m3, getD_append_lt_m3 _ _ hs.1.1]
      have hi := lineqUnaryWeight_le_two_cpUnaryWeight_m3 (prev.getD i (.zero n))
      have hu : cpStepUnarySize prev (.div d i) =
          1 + d + cplineqUnaryWeight (prev.getD i (.zero n)) + cplineqUnaryWeight q := rfl
      have hmul : (d + 1) * (lineqUnaryWeight (negSlab q) + 1) ≤
          4 * (cpStepUnarySize prev (.div d i)) ^ 2 := by
        have h1 : d + 1 ≤ cpStepUnarySize prev (.div d i) := by omega
        have h2 : lineqUnaryWeight (negSlab q) + 1 ≤ 4 * cpStepUnarySize prev (.div d i) := by omega
        calc (d + 1) * (lineqUnaryWeight (negSlab q) + 1)
            ≤ cpStepUnarySize prev (.div d i) * (4 * cpStepUnarySize prev (.div d i)) :=
              Nat.mul_le_mul h1 h2
          _ = 4 * (cpStepUnarySize prev (.div d i)) ^ 2 := by rw [Nat.pow_two]; ring
      have hsq : cpStepUnarySize prev (.div d i) ≤ (cpStepUnarySize prev (.div d i)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega

private theorem cpStepsToSP_unarySize_le_m3 {n : Nat} {cnf : CNF n} (targetIdx : Nat) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      cpStepsValid cnf prev ss = true →
      (cpStepsToSP targetIdx prev ss).unarySize prev ≤
        32 * (cpStepsUnarySizeAux prev ss) ^ 2 +
          2 * lineqUnaryWeight ((cpRun prev ss).getD targetIdx (.zero n)) + 5
  | prev, [], _ => by
      dsimp only [cpStepsToSP, StabbingPlanesTree.unarySize, FarkasCert.unaryWeight,
        List.foldr_cons, List.foldr_nil, SPBaseSource.ineq, cpStepsUnarySizeAux, cpRun]
      omega
  | prev, s :: ss, hv => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      have ih := cpStepsToSP_unarySize_le_m3 targetIdx (prev ++ [s.ineq prev]) ss hv.2
      have hstep := cpStepClose_unary_le_m3 prev s hv.1
      dsimp only [cpStepsToSP, StabbingPlanesTree.unarySize, cpStepsUnarySizeAux, cpRun] at ih ⊢
      have hsq_add : (cpStepUnarySize prev s) ^ 2 + (cpStepsUnarySizeAux (prev ++ [s.ineq prev]) ss) ^ 2 ≤
          (cpStepUnarySize prev s + cpStepsUnarySizeAux (prev ++ [s.ineq prev]) ss) ^ 2 := by
        have h : (cpStepUnarySize prev s + cpStepsUnarySizeAux (prev ++ [s.ineq prev]) ss) ^ 2 =
            (cpStepUnarySize prev s) ^ 2 +
            2 * cpStepUnarySize prev s * cpStepsUnarySizeAux (prev ++ [s.ineq prev]) ss +
            (cpStepsUnarySizeAux (prev ++ [s.ineq prev]) ss) ^ 2 := by ring
        omega
      omega

/-- **Constructive Quadratic Unary-Weight Compilation `Unary-CP ≤_p Unary-SP`
(`unarySP_p_simulates_unaryCPWeight`):**
The linear-spine Cutting Planes → Stabbing Planes compilation `cpProofToSP` satisfies
`spUnarySize (cpProofToSP π) ≤ 38 * (cpProofUnaryWeightSize π + 1) ^ 2`, establishing
`PSimulates unarySPSystem unaryCPWeightSystem`. -/
theorem unarySP_p_simulates_unaryCPWeight : PSimulates unarySPSystem unaryCPWeightSystem := by
  refine ⟨38, 2, fun {n cnf} π => ⟨cpProofToSP π, ?_⟩⟩
  show spUnarySize (cpProofToSP π) ≤ 38 * (cpProofUnaryWeightSize π + cnfSize cnf + n + 2) ^ 2
  have h1 := cpStepsToSP_unarySize_le_m3 (π.steps.length - 1) [] π.steps π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hmem : (cpRun [] π.steps).getD (π.steps.length - 1) (.zero n) ∈ cpRun [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hlast_w : cplineqUnaryWeight ((cpRun [] π.steps).getD (π.steps.length - 1) (.zero n)) ≤
      cpProofUnaryWeightSize π := by
    have := cpRun_unaryWeight_le_m3 [] π.steps 0 (fun _ h => by cases h) _ hmem
    dsimp only [cpProofUnaryWeightSize]
    simpa only [Nat.zero_add] using this
  have hlast_l := lineqUnaryWeight_le_two_cpUnaryWeight_m3
    ((cpRun [] π.steps).getD (π.steps.length - 1) (.zero n))
  have hZ : cpProofUnaryWeightSize π + 1 ≤ cpProofUnaryWeightSize π + cnfSize cnf + n + 2 := by omega
  have hsq := Nat.pow_le_pow_left hZ 2
  dsimp only [spUnarySize, cpProofToSP, cpProofUnaryWeightSize] at h1 hlast_w hsq ⊢
  nlinarith

private def unitAssignIneq {n : Nat} (v : Fin n) (b : Bool) : CPLineq n :=
  if b then ⟨fun w => if w == v then 1 else 0, 1⟩
  else ⟨fun w => if w == v then -1 else 0, 0⟩

private theorem unitAssignIneq_false_eq_negSlab {n : Nat} (v : Fin n) :
    unitAssignIneq v false = negSlab (unitAssignIneq v true) := by
  apply cplineq_ext
  · intro w; dsimp only [unitAssignIneq, negSlab]; simp only [↓reduceIte, Bool.false_eq_true]
    split <;> rfl
  · rfl

private theorem lineqUnaryWeight_unitAssign_le_m3 {n : Nat} (v : Fin n) (b : Bool) :
    lineqUnaryWeight (unitAssignIneq v b) ≤ 6 := by
  have h1 := lineqUnaryWeight_le_two_cpUnaryWeight_m3 (unitAssignIneq v b)
  have h2 := cplineqUnaryWeight_eq_l1_add_m3 (unitAssignIneq v b)
  have hl1 : lineqL1Norm (unitAssignIneq v b) ≤ 1 := by
    dsimp only [lineqL1Norm]
    suffices ∀ ws : List (Fin n), ws.Nodup →
        ws.foldl (fun acc w => acc + ((unitAssignIneq v b).coeffs w).natAbs) 0 ≤ 1 from
      this (List.finRange n) (List.nodup_finRange n)
    intro ws
    induction ws with
    | nil => intro _; exact Nat.zero_le 1
    | cons w ws ih =>
        intro hnd
        obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
        have hsh : ∀ (xs : List (Fin n)) (init : Nat),
            xs.foldl (fun acc u => acc + ((unitAssignIneq v b).coeffs u).natAbs) init =
              init + xs.foldl (fun acc u => acc + ((unitAssignIneq v b).coeffs u).natAbs) 0 := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons x xs ihx =>
              intro init; simp only [List.foldl_cons, Nat.zero_add]
              rw [ihx (init + ((unitAssignIneq v b).coeffs x).natAbs),
                ihx ((unitAssignIneq v b).coeffs x).natAbs]
              omega
        rw [List.foldl_cons, Nat.zero_add, hsh]
        by_cases hwv : w = v
        · subst hwv
          have h0 : ∀ xs : List (Fin n), (∀ u ∈ xs, u ≠ w) →
              xs.foldl (fun acc u => acc + ((unitAssignIneq w b).coeffs u).natAbs) 0 = 0 := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x xs ihx =>
                intro hne
                have hxf : (x == w) = false := beq_eq_false_iff_ne.mpr (hne x List.mem_cons_self)
                have hcx : ((unitAssignIneq w b).coeffs x).natAbs = 0 := by
                  cases b <;> dsimp only [unitAssignIneq] <;>
                    simp only [hxf, Bool.false_eq_true, ↓reduceIte] <;> rfl
                rw [List.foldl_cons, Nat.zero_add, hcx]
                exact ihx (fun u hu => hne u (List.mem_cons_of_mem _ hu))
          rw [h0 ws (fun u hu heq => hw_not (heq ▸ hu)), Nat.add_zero]
          cases b <;> dsimp only [unitAssignIneq] <;> simp
        · have hwf : (w == v) = false := beq_eq_false_iff_ne.mpr hwv
          have hcw : ((unitAssignIneq v b).coeffs w).natAbs = 0 := by
            cases b <;> dsimp only [unitAssignIneq] <;>
              simp only [hwf, Bool.false_eq_true, ↓reduceIte] <;> rfl
          rw [hcw, Nat.zero_add]
          exact ih hnd'
  have hr : (unitAssignIneq v b).rhs.natAbs ≤ 1 := by
    cases b <;> dsimp only [unitAssignIneq] <;> simp
  omega

private theorem closeDPLLClause_m3 {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) :
    ∀ (ls : List (Lit n)),
      (∀ l ∈ ls, ∃ idx < ctx.length, ctx.getD idx (.zero n) = unitAssignIneq l.var (!l.sign)) →
      ∃ d : FarkasDeriv cnf ctx
          ⟨fun v => -(clauseToCPLineq ls).coeffs v, -((clauseToCPLineq ls).rhs - 1)⟩,
        (⟨d.terms⟩ : FarkasCert n).unaryWeight ctx ≤ 15 * ls.length + 1 := by
  intro ls
  induction ls with
  | nil =>
      intro _
      refine ⟨(FarkasDeriv.zero cnf ctx).cast ?_, ?_⟩
      · apply cplineq_ext
        · intro v; dsimp only [CPLineq.zero, clauseToCPLineq]; rw [intSum_nil]; rfl
        · dsimp only [CPLineq.zero, clauseToCPLineq]; rw [intSum_nil]; omega
      · dsimp only [FarkasDeriv.cast, FarkasDeriv.zero, FarkasCert.unaryWeight, List.foldr_nil]
        exact Nat.le_refl 1
  | cons l ls ih =>
      intro hls
      obtain ⟨idx, hidx, heq⟩ := hls l List.mem_cons_self
      obtain ⟨dRest, hwRest⟩ := ih (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl'))
      let dL : FarkasDeriv cnf ctx
          ⟨fun v => if l.var == v then (if l.sign then -1 else 1) else 0,
           if l.sign then 0 else 1⟩ :=
        (FarkasDeriv.path cnf ctx hidx).cast (by
          rw [heq]; dsimp only [unitAssignIneq]
          cases l.sign
          · apply cplineq_ext
            · intro v
              by_cases hv : v = l.var
              · subst hv; simp
              · have h1 : (v == l.var) = false := beq_eq_false_iff_ne.mpr hv
                have h2 : (l.var == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
                simp only [h1, h2, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · rfl
          · apply cplineq_ext
            · intro v
              by_cases hv : v = l.var
              · subst hv; simp
              · have h1 : (v == l.var) = false := beq_eq_false_iff_ne.mpr hv
                have h2 : (l.var == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
                simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            · rfl)
      refine ⟨(dL.add dRest).cast ?_, ?_⟩
      · apply cplineq_ext
        · intro v
          dsimp only [CPLineq.add, clauseToCPLineq]
          rw [intSum_cons]
          by_cases hv : v = l.var
          · subst hv; cases l.sign <;> simp <;> omega
          · have h1 : (v == l.var) = false := beq_eq_false_iff_ne.mpr hv
            have h2 : (l.var == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
            cases l.sign <;> simp [h1, h2]
        · dsimp only [CPLineq.add, clauseToCPLineq]
          rw [intSum_cons]
          cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · dsimp only [FarkasDeriv.cast, FarkasDeriv.add, dL, FarkasDeriv.path,
          FarkasCert.unaryWeight, List.singleton_append, List.foldr_cons]
        rw [show SPBaseSource.ineq ctx (.path idx) = ctx.getD idx (.zero n) from rfl, heq]
        have hu := lineqUnaryWeight_unitAssign_le_m3 l.var (!l.sign)
        dsimp only [FarkasCert.unaryWeight] at hwRest
        simp only [List.length_cons]
        omega

private theorem clause_len_le_cnfSize_m3 {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    c.length ≤ cnfSize cnf := by
  induction cnf with
  | nil => cases hc
  | cons c' cs ih =>
      dsimp only [cnfSize]
      rcases List.mem_cons.mp hc with rfl | hcs
      · omega
      · have := ih hcs; omega

private theorem dpllToSP_unary_m3 {n : Nat} {cnf : CNF n} :
    ∀ (t : DPLLTree n) (ρ : PartialAssign n) (ctx : List (CPLineq n)),
      t.isValid cnf ρ = true →
      (∀ v b, ρ v = some b → ∃ idx < ctx.length, ctx.getD idx (.zero n) = unitAssignIneq v b) →
      ∃ sp : StabbingPlanesTree n,
        sp.isValid cnf ctx = true ∧
        sp.unarySize ctx ≤ (4 * n * cnfSize cnf + 17 * cnfSize cnf + 30) * t.size := by
  intro t
  induction t with
  | falsified c =>
      intro ρ ctx hv hctx
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hls : ∀ l ∈ c, ∃ idx < ctx.length, ctx.getD idx (.zero n) = unitAssignIneq l.var (!l.sign) :=
        fun l hl => hctx l.var (!l.sign) ((Clause.falsifiedBy_iff ρ c).mp hv.2 l hl)
      obtain ⟨dRest, hwRest⟩ := closeDPLLClause_m3 cnf ctx c hls
      let dClose := (FarkasDeriv.clause ctx hv.1).add dRest
      have hcon : ((clauseToCPLineq c).add
          ⟨fun v => -(clauseToCPLineq c).coeffs v, -((clauseToCPLineq c).rhs - 1)⟩).isContradiction =
          true := by
        dsimp only [CPLineq.isContradiction, CPLineq.add]
        rw [Bool.and_eq_true]
        exact ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr (by omega), decide_eq_true (by omega)⟩
      refine ⟨dClose.toLeaf, dClose.toLeaf_valid hcon, ?_⟩
      dsimp only [FarkasDeriv.toLeaf, dClose, FarkasDeriv.add, FarkasDeriv.clause,
        StabbingPlanesTree.unarySize, FarkasCert.unaryWeight, List.singleton_append,
        List.foldr_cons, DPLLTree.size]
      rw [show SPBaseSource.ineq ctx (.clause c) = clauseToCPLineq c from rfl]
      have hcl := lineqUnaryWeight_clause_le c
      have hlen := clause_len_le_cnfSize_m3 hv.1
      have hmul : n * c.length ≤ n * cnfSize cnf := Nat.mul_le_mul_left n hlen
      have hassoc : 4 * n * cnfSize cnf = 4 * (n * cnfSize cnf) := Nat.mul_assoc 4 n (cnfSize cnf)
      dsimp only [FarkasCert.unaryWeight] at hwRest
      omega
  | branch v onF onT ihF ihT =>
      intro ρ ctx hv hctx
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      let q := unitAssignIneq v true
      have hctxT : ∀ u b, assignSet ρ v true u = some b →
          ∃ idx < (ctx ++ [q]).length, (ctx ++ [q]).getD idx (.zero n) = unitAssignIneq u b := by
        intro u b hu
        by_cases huv : u = v
        · subst huv
          simp only [assignSet_self, Option.some.injEq] at hu
          subst hu
          refine ⟨ctx.length, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          exact getD_append_self_m3 ctx q
        · rw [assignSet_ne ρ huv] at hu
          obtain ⟨idx, hidx, heq⟩ := hctx u b hu
          refine ⟨idx, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          rw [getD_append_lt_m3 _ _ hidx, heq]
      have hctxF : ∀ u b, assignSet ρ v false u = some b →
          ∃ idx < (ctx ++ [negSlab q]).length,
            (ctx ++ [negSlab q]).getD idx (.zero n) = unitAssignIneq u b := by
        intro u b hu
        by_cases huv : u = v
        · subst huv
          simp only [assignSet_self, Option.some.injEq] at hu
          subst hu
          refine ⟨ctx.length, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          rw [getD_append_self_m3 ctx (negSlab q)]
          exact (unitAssignIneq_false_eq_negSlab u).symm
        · rw [assignSet_ne ρ huv] at hu
          obtain ⟨idx, hidx, heq⟩ := hctx u b hu
          refine ⟨idx, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          rw [getD_append_lt_m3 _ _ hidx, heq]
      obtain ⟨spT, hvT, huT⟩ := ihT (assignSet ρ v true) (ctx ++ [q]) hv.2 hctxT
      obtain ⟨spF, hvF, huF⟩ := ihF (assignSet ρ v false) (ctx ++ [negSlab q]) hv.1.2 hctxF
      refine ⟨.branch q spT spF, ?_, ?_⟩
      · simp only [StabbingPlanesTree.isValid, hvT, hvF, Bool.and_self]
      · dsimp only [StabbingPlanesTree.unarySize, DPLLTree.size]
        have hq1 : lineqUnaryWeight q ≤ 6 := lineqUnaryWeight_unitAssign_le_m3 v true
        have hq2 : lineqUnaryWeight (negSlab q) ≤ 6 := by
          rw [show negSlab q = unitAssignIneq v false from (unitAssignIneq_false_eq_negSlab v).symm]
          exact lineqUnaryWeight_unitAssign_le_m3 v false
        let W := 4 * n * cnfSize cnf + 17 * cnfSize cnf + 30
        have hmul : W * (1 + onF.size + onT.size) = W + W * onF.size + W * onT.size := by ring
        dsimp only [W] at hmul
        omega

private theorem dpllTree_size_eq_two_leaves_sub_one_m3 {n : Nat} (t : DPLLTree n) :
    t.size + 1 = 2 * t.leaves := by
  induction t with
  | falsified _ => rfl
  | branch _ l r ihl ihr =>
      dsimp only [DPLLTree.size, DPLLTree.leaves]; omega

/-- **Constructive Polynomial Simulation `TreeRes ≤_p Unary-SP`
(`unarySP_p_simulates_treeRes`):**
Every `TreeResProof cnf` compiles via `TreeResProof.toDPLL` into a unit-query Stabbing Planes
refutation of unary weight `≤ 60 * (t.tree.size + cnfSize cnf + n + 2) ^ 3`. -/
theorem unarySP_p_simulates_treeRes : PSimulates unarySPSystem treeResSystem := by
  refine ⟨60, 3, fun {n cnf} p => ?_⟩
  let dpll := p.toDPLL
  obtain ⟨sp, hv, hu⟩ := dpllToSP_unary_m3 dpll.tree (emptyAssign n) [] dpll.valid
    (fun _ _ h => by cases h)
  refine ⟨⟨sp, hv⟩, ?_⟩
  show spUnarySize ⟨sp, hv⟩ ≤ 60 * (p.tree.size + cnfSize cnf + n + 2) ^ 3
  have hleaves : dpll.tree.leaves ≤ p.tree.leaves := treeResToDPLL_leaves_le p.tree (emptyAssign n)
  have hl_sz : p.tree.leaves ≤ p.tree.size := by
    induction p.tree with
    | leaf _ => exact Nat.le_refl 1
    | resolve _ _ l r ihl ihr => dsimp only [TreeResTree.leaves, TreeResTree.size]; omega
  have hdsz : dpll.tree.size ≤ 2 * p.tree.size := by
    have := dpllTree_size_eq_two_leaves_sub_one_m3 dpll.tree; omega
  let Z := p.tree.size + cnfSize cnf + n + 2
  have hW_le : 4 * n * cnfSize cnf + 17 * cnfSize cnf + 30 ≤ 30 * Z ^ 2 := by
    have h1 : n * cnfSize cnf ≤ Z * Z := Nat.mul_le_mul (by dsimp only [Z]; omega) (by dsimp only [Z]; omega)
    have h2 : cnfSize cnf ≤ Z * Z := by
      have : cnfSize cnf ≤ Z := by dsimp only [Z]; omega
      have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
      exact Nat.le_trans this (Nat.le_mul_of_pos_right Z hZ1)
    have h3 : 4 ≤ Z * Z := by
      have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
      exact Nat.mul_le_mul hZ2 hZ2
    have hassoc : 4 * n * cnfSize cnf = 4 * (n * cnfSize cnf) := Nat.mul_assoc 4 n (cnfSize cnf)
    rw [Nat.pow_two]; omega
  have hmul : (4 * n * cnfSize cnf + 17 * cnfSize cnf + 30) * dpll.tree.size ≤
      (30 * Z ^ 2) * (2 * Z) :=
    Nat.mul_le_mul hW_le (by dsimp only [Z]; omega)
  have heq : (30 * Z ^ 2) * (2 * Z) = 60 * Z ^ 3 := by rw [Nat.pow_succ]; ring
  dsimp only [spUnarySize, Z] at hmul heq ⊢
  omega

/-- **Tree-Like Resolution cannot quasipolynomially simulate `Unary-SP`
(`treeRes_cannot_qp_simulate_unarySP`):**
Immediate from `dagRes_cannot_qp_simulate_unarySP` via `treeRes_embeds_in_dagRes`. -/
theorem treeRes_cannot_qp_simulate_unarySP : ¬ QPSimulates treeResSystem unarySPSystem := by
  rintro ⟨c, hsim⟩
  apply dagRes_cannot_qp_simulate_unarySP
  refine ⟨c, fun π => ?_⟩
  obtain ⟨t, ht⟩ := hsim π
  obtain ⟨ρ, hρ, _⟩ := treeRes_embeds_in_dagRes t
  exact ⟨ρ, Nat.le_trans hρ ht⟩

/-- **Tree-Like Resolution cannot `p`-simulate `Unary-SP` (`treeRes_cannot_p_simulate_unarySP`).** -/
theorem treeRes_cannot_p_simulate_unarySP : ¬ PSimulates treeResSystem unarySPSystem :=
  fun h => treeRes_cannot_qp_simulate_unarySP (psimulates_to_qpSimulates h)

/-- **Stabbing Planes polynomially simulates Tree-Like Cutting Planes (`TreeCP ≤_p SP`):**
direct composition of `DAG-CP ≤_p SP` and `TreeCP ≤_p DAG-CP`. -/
theorem sp_p_simulates_treeCP : PSimulates spSystem treeCPSystem :=
  PNP.TC0Frege.PSimulates.trans sp_p_simulates_dagCP dagCP_p_simulates_treeCP

/-- **Tree-Like Cutting Planes cannot `p`-simulate Stabbing Planes (`TreeCP ≰_p SP`).** -/
theorem treeCP_cannot_p_simulate_sp : ¬ PSimulates treeCPSystem spSystem :=
  fun h => treeCP_cannot_p_simulate_dagCP (PNP.TC0Frege.PSimulates.trans h sp_p_simulates_dagCP)

/-- **Strict Separation Chain `TreeRes ⊊_p Unary-SP ≤_{qp} CP` & Semi-Algebraic Contrast
(`treeRes_lt_p_spStar_le_qp_cp`):**
Unites:
1. `TreeRes ⊊_p Unary-SP` (in fact `TreeRes ≰_{qp} Unary-SP`);
2. `Unary-CP ≤_p Unary-SP ≤_{qp} CP`;
3. `TreeCP ⊊_p DAG-CP ≤_p SP` (and `TreeCP ⊊_p SP`);
4. Polynomial `SP` refutations of `phpCNF n` and `cycleGraph` Tseitin formulas contrasted against
   unconditional exponential `Unary-SP` lower bounds on `Clique–Coloring`, `BMS_m`, and random
   `Θ(log n)`-CNFs. -/
theorem treeRes_lt_p_spStar_le_qp_cp :
    (PSimulates unarySPSystem treeResSystem ∧ ¬ QPSimulates treeResSystem unarySPSystem ∧
      ¬ PSimulates treeResSystem unarySPSystem) ∧
    (PSimulates unarySPSystem unaryCPWeightSystem ∧ QPSimulates cuttingPlanesSystem unarySPSystem) ∧
    (PSimulates spSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem spSystem) ∧
    (∀ n : Nat, ∃ π : StabbingPlanesProof (phpCNF n),
      spSize π ≤ 2 * (n + 1) ^ 3 ∧ spProofSize π ≤ 16 * (n + 1) ^ 4 ∧
      spDepth π ≤ 3 * Nat.log 2 (n + 1) + 5) ∧
    (∀ (n : Nat) (hn : 3 ≤ n),
      ∃ π : StabbingPlanesProof (tseitinCNF (cycleGraph n hn) (cycleOddCharge n hn)),
        spDepth π ≤ 4 * Nat.log 2 (n + 1) + 6 ∧ spSize π ≤ 128 * (n + 1) ^ 4) ∧
    (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
      ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (Nat.sqrt t - 2) ≤ 20 * (spUnarySize π + ccVarCount n (t ^ 2 + 1) + 2)) ∧
    (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
      ∀ π : StabbingPlanesProof (bmsSplitCNF m).toCNF,
        2 ^ (Nat.sqrt r - 2) ≤ 20 * (spUnarySize π + bmsVarCount m + 2)) :=
  ⟨⟨unarySP_p_simulates_treeRes, treeRes_cannot_qp_simulate_unarySP,
    treeRes_cannot_p_simulate_unarySP⟩,
   ⟨unarySP_p_simulates_unaryCPWeight, cp_quasipoly_simulates_unarySP⟩,
   ⟨sp_p_simulates_treeCP, treeCP_cannot_p_simulate_sp⟩,
   sp_refutes_php_poly, sp_refutes_cycle_tseitin_poly,
   fun ht hn π => unarySP_clique_coloring_exp_lb ht hn π,
   fun hr hm π => unarySP_bms_exp_lb hr hm π⟩

/-! ## Section 4: Unbounded vs. Bounded Coefficient `SP` Boundary & Open Frontier -/

private theorem qp_sim_inv_lb_m3 {E c S : Nat}
    (hE : 2 ^ E ≤ qpBound c S + 1) :
    E ≤ (Nat.log 2 (S + 2) + 2) ^ (c + 1) := by
  have hS : S + 2 ≤ 2 ^ (Nat.log 2 (S + 2) + 1) := nat_le_two_pow_log_succ_m3 (S + 2)
  let L := Nat.log 2 (S + 2) + 1
  have hqp_le : qpBound c S ≤ 2 ^ (L ^ (c + 1)) := by
    dsimp only [qpBound, L]
    calc (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)
        ≤ (2 ^ (Nat.log 2 (S + 2) + 1)) ^ ((Nat.log 2 (S + 2) + 1) ^ c) :=
          Nat.pow_le_pow_left hS _
      _ = 2 ^ ((Nat.log 2 (S + 2) + 1) * (Nat.log 2 (S + 2) + 1) ^ c) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ ((Nat.log 2 (S + 2) + 1) ^ (c + 1)) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (L ^ (c + 1)) := Nat.one_le_two_pow
  have h1 : qpBound c S + 1 ≤ 2 ^ (L ^ (c + 1) + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]; omega
  have hE_le : E ≤ L ^ (c + 1) + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans hE h1)
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hstep : L ^ (c + 1) + 1 ≤ (L + 1) ^ (c + 1) := by
    have hlt : L ^ (c + 1) < (L + 1) ^ (c + 1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  exact Nat.le_trans hE_le hstep

/-- **Conditional Open-Frontier Transfer I (Unbounded-Coefficient `SP` vs. `CP`):**
Whether Cutting Planes quasipolynomially simulates *unrestricted* arbitrary-coefficient Stabbing
Planes (`QPSimulates cuttingPlanesSystem spSystem`) remains open (Fleming et al. 2021). This theorem
records the exact conditional consequence: any positive resolution with exponent `c` would
immediately transfer unconditional `2 ^ Ω(t ^ (1 / (c + 1)))` lower bounds to unrestricted `SP` on
both `Clique–Coloring` and `BMS_m`. -/
theorem open_unbounded_sp_qp_sim_implies_exp_lb
    (hopen : QPSimulates cuttingPlanesSystem spSystem) :
    ∃ c : Nat,
      (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
        ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          t ≤ (Nat.log 2 (spProofSize π +
            cnfSize (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF +
            ccVarCount n (t ^ 2 + 1) + 2) + 2) ^ (c + 1)) ∧
      (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
        ∀ π : StabbingPlanesProof (bmsSplitCNF m).toCNF,
          r ≤ (Nat.log 2 (spProofSize π +
            cnfSize (bmsSplitCNF m).toCNF + bmsVarCount m + 2) + 2) ^ (c + 1)) := by
  obtain ⟨c, hsim⟩ := hopen
  refine ⟨c, fun {t n} ht hn π => ?_, fun {m r} hr hm π => ?_⟩
  · obtain ⟨π_cp, hcp⟩ := hsim π
    have hlb := (cp_clique_coloring_tight_exp_lb ht hn π_cp).1
    exact qp_sim_inv_lb_m3 (Nat.le_trans hlb (Nat.add_le_add_right hcp 1))
  · obtain ⟨π_cp, hcp⟩ := hsim π
    have hlb := (cp_bms_exp_lb hr hm π_cp).1
    exact qp_sim_inv_lb_m3 (Nat.le_trans hlb (Nat.add_le_add_right hcp 1))

/-- **Conditional Open-Frontier Transfer II (Polynomial `SP*` vs. `CP`):**
Whether Cutting Planes *polynomially* (rather than quasipolynomially) simulates `Unary-SP`
(`PSimulates cuttingPlanesSystem unarySPSystem`) also remains open. Any positive resolution with
constants `(c, k)` would tighten `CP` refutations of 4D grid Tseitin from `2 ^ O(log^4 m)` down to
`c * 2 ^ (1300 * k * (t + 1) ^ 2)` (`2 ^ O(log^2 m)`). -/
theorem open_poly_sim_unarySP_implies_cp_grid_tseitin_log2
    (hopen : PSimulates cuttingPlanesSystem unarySPSystem) :
    ∃ c k : Nat, ∀ (t : Nat) (_ht : 1 ≤ t),
      let m := 64 * 2 ^ t
      have hm : 2 ≤ m := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
      ∃ π_cp : CPProof (gridTseitinCNF m hm),
        π_cp.size ≤ c * 2 ^ (1300 * k * (t + 1) ^ 2) := by
  obtain ⟨c, k, hsim⟩ := hopen
  refine ⟨c, k, fun t ht => ?_⟩
  intro m hm
  obtain ⟨π_sp, hsp⟩ := gridTseitin_sp_quasipoly t ht
  obtain ⟨π_cp, hcp⟩ := hsim (cnf := gridTseitinCNF m hm) π_sp
  refine ⟨π_cp, ?_⟩
  have hpow : (spUnarySize π_sp + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2) ^ k ≤
      2 ^ (1300 * k * (t + 1) ^ 2) := by
    calc (spUnarySize π_sp + cnfSize (gridTseitinCNF m hm) + (grid4Graph m hm).numE + 2) ^ k
        ≤ (2 ^ (1300 * (t + 1) ^ 2)) ^ k := Nat.pow_le_pow_left hsp k
      _ = 2 ^ (1300 * (t + 1) ^ 2 * k) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (1300 * k * (t + 1) ^ 2) := by congr 1; ring
  exact Nat.le_trans hcp (Nat.mul_le_mul_left c hpow)

/-- **Settled vs. Open Boundary Package for Stabbing Planes & Branch-and-Cut (`SPBoundaryPackage`):**
Records the exact verified simulation hierarchy alongside honest conditional transfers for the two
open problems separating bounded- from unbounded-coefficient Stabbing Planes and polynomial from
quasipolynomial `CP` simulation. -/
structure SPBoundaryPackage : Prop where
  -- Settled: `DAG-CP ≤_p SP ≡_p Tree-R(CP) ≡_p Branch-and-Cut`.
  sp_equiv_treeRCP_and_bc :
    PSimulates spSystem cuttingPlanesSystem ∧
    (PSimulates spSystem treeRCPSystem ∧ PSimulates treeRCPSystem spSystem) ∧
    (PSimulates branchAndCutSystem spSystem ∧ PSimulates spSystem branchAndCutSystem ∧
      PSimulates branchAndCutSystem cuttingPlanesSystem)
  -- Settled: `TreeCP ⊊_p DAG-CP ≤_p SP` and `TreeCP ⋈_p DAGRes`.
  treeCP_hierarchy :
    (PSimulates cuttingPlanesSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem cuttingPlanesSystem) ∧
    (PSimulates spSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem spSystem) ∧
    (¬ PSimulates treeCPSystem dagResSystem ∧ ¬ PSimulates dagResSystem treeCPSystem)
  -- Settled: `TreeRes ⊊_p Unary-SP ≤_{qp} CP ≤_p SP` and `Unary-CP ≤_p Unary-SP ≤_p TC⁰-Frege ≤_p Frege`.
  bounded_coeff_lattice :
    PSimulates unarySPSystem treeResSystem ∧
    ¬ QPSimulates treeResSystem unarySPSystem ∧
    PSimulates unarySPSystem unaryCPWeightSystem ∧
    QPSimulates cuttingPlanesSystem unarySPSystem ∧
    PSimulates spSystem unarySPSystem ∧
    (∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unarySPSystem) ∧
    PSimulates pkFregeSystem unarySPSystem
  -- Settled: `DAGRes ⊊_{qp} CP` and `DAGRes ≰_{qp} Unary-SP`.
  dagRes_strict_below :
    PSimulates cuttingPlanesSystem dagResSystem ∧
    QPSimulates cuttingPlanesSystem dagResSystem ∧
    ¬ QPSimulates dagResSystem cuttingPlanesSystem ∧
    ¬ QPSimulates dagResSystem unarySPSystem ∧
    ¬ QPSimulates dagResSystem spSystem
  -- Open Problem 1 (conditional): `CP ≥_{qp} SP` implies `2 ^ Ω(t ^ (1 / (c + 1)))` unrestricted `SP` LBs.
  open_unbounded_sp_transfer :
    QPSimulates cuttingPlanesSystem spSystem →
    ∃ c : Nat,
      (∀ {t n : Nat}, 2 ≤ t → 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n →
        ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          t ≤ (Nat.log 2 (spProofSize π +
            cnfSize (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF +
            ccVarCount n (t ^ 2 + 1) + 2) + 2) ^ (c + 1)) ∧
      (∀ {m r : Nat}, 2 ≤ r → 128 * r ^ 6 + 2 ≤ m →
        ∀ π : StabbingPlanesProof (bmsSplitCNF m).toCNF,
          r ≤ (Nat.log 2 (spProofSize π +
            cnfSize (bmsSplitCNF m).toCNF + bmsVarCount m + 2) + 2) ^ (c + 1))
  -- Open Problem 2 (conditional): `CP ≥_p Unary-SP` implies `2 ^ O(log^2 m)` `CP` for 4D grid Tseitin.
  open_poly_sim_transfer :
    PSimulates cuttingPlanesSystem unarySPSystem →
    ∃ c k : Nat, ∀ (t : Nat) (_ht : 1 ≤ t),
      let m := 64 * 2 ^ t
      have hm : 2 ≤ m := by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; dsimp only [m]; omega
      ∃ π_cp : CPProof (gridTseitinCNF m hm),
        π_cp.size ≤ c * 2 ^ (1300 * k * (t + 1) ^ 2)

/-- Constructive instantiation of `SPBoundaryPackage`. -/
theorem sp_boundary_package : SPBoundaryPackage where
  sp_equiv_treeRCP_and_bc :=
    ⟨sp_p_simulates_dagCP, sp_equiv_treeRCP, branchAndCut_equiv_sp_and_sim_cp⟩
  treeCP_hierarchy :=
    ⟨treeCP_strictly_p_dominated_by_dagCP,
     ⟨sp_p_simulates_treeCP, treeCP_cannot_p_simulate_sp⟩,
     treeCP_incomparable_dagRes⟩
  bounded_coeff_lattice :=
    ⟨unarySP_p_simulates_treeRes, treeRes_cannot_qp_simulate_unarySP,
     unarySP_p_simulates_unaryCPWeight, cp_quasipoly_simulates_unarySP,
     sp_p_simulates_unarySP, fun _ hd => tc0Frege_p_simulates_unarySP hd,
     frege_p_simulates_unarySP⟩
  dagRes_strict_below :=
    ⟨cp_p_simulates_dagRes_sys, cp_qp_simulates_dagRes, dagRes_cannot_qp_simulate_cp,
     dagRes_cannot_qp_simulate_unarySP, dagRes_cannot_qp_simulate_sp⟩
  open_unbounded_sp_transfer := open_unbounded_sp_qp_sim_implies_exp_lb
  open_poly_sim_transfer := open_poly_sim_unarySP_implies_cp_grid_tseitin_log2

end PNP.FGIPRTWBoundedSPExpLowerBounds
