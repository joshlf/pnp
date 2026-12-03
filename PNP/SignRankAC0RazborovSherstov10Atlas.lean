/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic.NormNum
import PNP.AC0ParityLowerBound
import PNP.Depth3ThresholdCircuitCore
import PNP.PatternMatrixMethodSherstovAtlas
import PNP.RS10AC0SignRankLowerBoundTheorem
import PNP.RS10ForsterSignRankCore
import PNP.RS10SmoothDualMPPolyCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.SherstovPatternMatrixSpectrumCore
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Grand Atlas: Razborov–Sherstov (2010) *The Sign-Rank of `AC⁰`*

This atlas unites the complete four-pillar formalization of Alexander A. Razborov and
Alexander A. Sherstov, *"The Sign-Rank of `AC⁰`"* (*SIAM J. Comput.* 39(5):1833–1855, 2010;
preliminary *FOCS* 2008) with the published pattern-matrix, threshold-circuit, and `AC⁰`
lower-bound modules in `PNP`:

1. **Forster Radial Isotropic Position & Sign-Rank Foundations (`PNP.RS10ForsterSignRankCore`):**
   - Exact `signRank` definition, monotonicity, `THR ∘ Rect_s` upper bound (`signRank ≤ s + 1`),
     and exact Paturi–Simon equivalence with unbounded-error communication `UPP^{cc}`.
   - Unconditional Forster radial isotropic position theorem and Vandermonde general-position
     perturbation.
   - Razborov–Sherstov generalized smooth-dual sign-rank lower bound (`RS10 Theorem 2.1`),
     Forster's spectral lower bound, and `2^(n/2)` sign-rank for Walsh–Hadamard `IP_n`.
2. **Smooth Minsky–Papert Dual Polynomial & Pattern-Matrix Lifting (`PNP.RS10SmoothDualMPPolyCore`):**
   - Depth-2 `AC⁰` Minsky–Papert function `mpBool m` (`AND_m ∘ OR_{4m²}`) and depth-3 linear-size
     `mod3`-free `AC⁰` circuit `rs10LiftedAC0Circuit m b` for its pattern-matrix lift.
   - Explicit `2 m (16/27)^(m²)` tail bound on `mpBadInputs m`.
   - Explicit `m/2 - 1`-orthogonal threshold dual `mpBaseDual`, block-embedding `mpEmbed`,
     slice-uniformization `mpPointwiseDual`, and globally smooth dual `rs10SmoothDual` achieving
     `|rs10SmoothDual m z| ≥ (1/144)^(m/2) / 2^(4m³)` everywhere on `mpGoodInputs m`.
   - Pattern-matrix lifted smooth dual package (`rs10_lifted_smooth_dual_package`).
3. **Razborov–Sherstov Main Theorem & Corollaries (`PNP.RS10AC0SignRankLowerBoundTheorem`):**
   - Explicit depth-3 linear-size `AC⁰` family `rs10AC0Fn m` on `N = 262212 · m³` bits with
     unconditional `signRank (rs10AC0Matrix m) ≥ (1 / 2) · (16 / 9)^(m / 2)` (`m ≥ 2`) and
     `≥ 2^(m / 4) = 2^{Ω(N^{1/3})}` (`m ≥ 8`).
   - Resolution of the Babai–Frankl–Simon (1986) problem (`AC⁰ ⊄ UPP^{cc}`): every private-coin
     unbounded-error protocol requires `≥ m / 4` bits, ruling out any `polylog(N)` protocol.
   - Unconditional `2^{Ω(N^{1/3})}` lower bounds for unbounded-weight `THR ∘ Rect_s`,
     unbounded-weight `THR ∘ AND`, and bounded-weight depth-2 `MAJ ∘ LTF` circuits.
   - Honest `IP_n` vs. `MP_m` regime contrast (`ip2Word ∉ AC⁰` via reduction to `parity_not_in_AC0`,
     whereas `rs10AC0Fn m ∈ AC⁰_3` with linear size and `2^{Ω(N^{1/3})}` sign-rank).
4. **Published Cross-Module Bridges:**
   Connects cleanly to `PNP.SherstovApproxDegreeDualCore`, `PNP.SherstovPatternMatrixSpectrumCore`,
   `PNP.SherstovDiscrepancyAndCommLB`, `PNP.PatternMatrixMethodSherstovAtlas`,
   `PNP.Depth3ThresholdCircuitCore`, `PNP.ThresholdAndNaturalProofsFrontier`, and
   `PNP.AC0ParityLowerBound`.
-/

set_option linter.style.longLine false

namespace PNP.SignRankAC0RazborovSherstov10Atlas

open PNP.AC0ParityLowerBound
open PNP.Depth3ThresholdCircuitCore
open PNP.PatternMatrixMethodSherstovAtlas
open PNP.RS10AC0SignRankLowerBoundTheorem
open PNP.RS10ForsterSignRankCore
open PNP.RS10SmoothDualMPPolyCore
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.ThresholdAndNaturalProofsFrontier

/-- Master theorem bundle uniting all four pillars of the Razborov–Sherstov (2010) formalization
(*The Sign-Rank of `AC⁰`*) together with its published cross-module bridges. -/
structure SignRankAC0RazborovSherstov10AtlasPackage : Prop where
  -- Pillar 1: Forster radial isotropic position, sign-rank, and Paturi–Simon foundations.
  signRank_characterization : type_of% @signRank_le_iff
  signRank_submatrix_mono : type_of% @signRank_submatrix_le
  signRank_transpose_eq : type_of% @signRank_transpose
  thr_of_rects_upper_bound : type_of% @thrOfRects_signRank_le
  paturi_simon_upp_equiv : type_of% @paturi_simon_exact_equivalence
  forster_isotropic_position : type_of% @forster_radial_isotropic_position
  vandermonde_perturbation : type_of% @vandermonde_general_position_perturbation
  rs10_thm_2_1_general : type_of% @rs10_theorem_2_1_signRank_lb
  forster_spectral_lb : type_of% @forster_spectral_signRank_lb
  hadamard_ip_signRank : type_of% @hadamard_ip_signRank_lb
  -- Pillar 2: Smooth Minsky–Papert dual polynomial and pattern-matrix spectral lifting.
  mp_ac0_depth2 : type_of% @mpAC0Circuit_spec
  lifted_mp_ac0_depth3 : type_of% @rs10LiftedAC0Circuit_spec
  mp_bad_inputs_tail : type_of% @mpBadInputs_card_le
  mp_base_dual_threshold : type_of% @mpBaseDual_isThresholdDual
  mp_smooth_dual : type_of% @rs10SmoothDual_spec
  lifted_smooth_dual_pkg : type_of% @rs10_lifted_smooth_dual_package
  -- Pillar 3: Razborov–Sherstov Theorem 1.1, `AC⁰ ⊄ UPP^{cc}`, circuit corollaries, and contrast.
  rs10_ac0_circuit_witness : type_of% @rs10AC0Circuit_depth3_linear_size
  rs10_thm_1_1_exp_lb : type_of% @rs10_theorem_1_1_ac0_signRank_lb
  rs10_thm_1_1_pow2 : type_of% @rs10_theorem_1_1_pow2_lb
  rs10_sherstov_pm_bridge : type_of% @rs10_sherstov_patternMatrix_bridge
  rs10_upp_lb : type_of% @rs10_ac0_upp_lower_bound
  rs10_upp_linear_m : type_of% @rs10_ac0_upp_linear_in_m
  ac0_not_in_polylog_upp : type_of% @rs10_ac0_not_in_polylog_upp
  rs10_thr_of_rects_lb : type_of% @rs10_thr_of_rects_exp_lb
  rs10_thr_of_ands_lb : type_of% @rs10_thr_of_ands_exp_lb
  rs10_depth2_maj_ltf_lb : type_of% @rs10_depth2_maj_ltf_exp_lb
  ip2_not_in_ac0 : type_of% @ip2Word_not_in_AC0
  ip_vs_mp_contrast : type_of% @rs10_ip_vs_mp_regime_contrast
  -- Pillar 4: Published cross-module bridges across `PNP`.
  sherstov_grand_atlas : type_of% @pattern_matrix_method_sherstov_grand_atlas
  sherstov_approx_deg_duality : type_of% @approxDeg_gt_iff_exists_dual
  sherstov_threshold_deg_duality : type_of% @thresholdDeg_gt_iff_exists_dual
  sherstov_mp_threshold_deg : type_of% @minskyPapert_thresholdDeg_lb
  sherstov_pm_dual_spectrum : type_of% @patternMatrix_dual_spectral_bound
  sherstov_pm_smooth_signRank : type_of% @sherstov_patternMatrix_smooth_signRank_and_pp_lb
  depth3_andGate_eval : type_of% @AndGate.eval_eq_true_iff
  ip2_depth2_tc0_lb : type_of% @ip2_depth2_tc0_exp_lower_bound
  ip2_depth3_tc0_ub : type_of% @ip2_in_TC0_depth3
  parity_separates_tc0_ac0_3 : type_of% @parity_separates_TC0_from_AC0_3
  parity_not_ac0 : type_of% @parity_not_in_AC0

/-- **Grand Atlas Capstone (`sign_rank_ac0_razborov_sherstov10_atlas`):**
Every field of `SignRankAC0RazborovSherstov10AtlasPackage` holds unconditionally. -/
theorem sign_rank_ac0_razborov_sherstov10_atlas : SignRankAC0RazborovSherstov10AtlasPackage where
  signRank_characterization := @signRank_le_iff
  signRank_submatrix_mono := @signRank_submatrix_le
  signRank_transpose_eq := @signRank_transpose
  thr_of_rects_upper_bound := @thrOfRects_signRank_le
  paturi_simon_upp_equiv := @paturi_simon_exact_equivalence
  forster_isotropic_position := @forster_radial_isotropic_position
  vandermonde_perturbation := @vandermonde_general_position_perturbation
  rs10_thm_2_1_general := @rs10_theorem_2_1_signRank_lb
  forster_spectral_lb := @forster_spectral_signRank_lb
  hadamard_ip_signRank := @hadamard_ip_signRank_lb
  mp_ac0_depth2 := @mpAC0Circuit_spec
  lifted_mp_ac0_depth3 := @rs10LiftedAC0Circuit_spec
  mp_bad_inputs_tail := @mpBadInputs_card_le
  mp_base_dual_threshold := @mpBaseDual_isThresholdDual
  mp_smooth_dual := @rs10SmoothDual_spec
  lifted_smooth_dual_pkg := @rs10_lifted_smooth_dual_package
  rs10_ac0_circuit_witness := @rs10AC0Circuit_depth3_linear_size
  rs10_thm_1_1_exp_lb := @rs10_theorem_1_1_ac0_signRank_lb
  rs10_thm_1_1_pow2 := @rs10_theorem_1_1_pow2_lb
  rs10_sherstov_pm_bridge := @rs10_sherstov_patternMatrix_bridge
  rs10_upp_lb := @rs10_ac0_upp_lower_bound
  rs10_upp_linear_m := @rs10_ac0_upp_linear_in_m
  ac0_not_in_polylog_upp := @rs10_ac0_not_in_polylog_upp
  rs10_thr_of_rects_lb := @rs10_thr_of_rects_exp_lb
  rs10_thr_of_ands_lb := @rs10_thr_of_ands_exp_lb
  rs10_depth2_maj_ltf_lb := @rs10_depth2_maj_ltf_exp_lb
  ip2_not_in_ac0 := @ip2Word_not_in_AC0
  ip_vs_mp_contrast := @rs10_ip_vs_mp_regime_contrast
  sherstov_grand_atlas := @pattern_matrix_method_sherstov_grand_atlas
  sherstov_approx_deg_duality := @approxDeg_gt_iff_exists_dual
  sherstov_threshold_deg_duality := @thresholdDeg_gt_iff_exists_dual
  sherstov_mp_threshold_deg := @minskyPapert_thresholdDeg_lb
  sherstov_pm_dual_spectrum := @patternMatrix_dual_spectral_bound
  sherstov_pm_smooth_signRank := @sherstov_patternMatrix_smooth_signRank_and_pp_lb
  depth3_andGate_eval := @AndGate.eval_eq_true_iff
  ip2_depth2_tc0_lb := @ip2_depth2_tc0_exp_lower_bound
  ip2_depth3_tc0_ub := @ip2_in_TC0_depth3
  parity_separates_tc0_ac0_3 := @parity_separates_TC0_from_AC0_3
  parity_not_ac0 := @parity_not_in_AC0

/-- **Published Cross-Module Bridge Bundle (`rs10_published_cross_module_bridges`):**
Collects the direct interoperability witnesses between the Razborov–Sherstov `AC⁰` sign-rank
suite and the published Sherstov pattern-matrix, `TC⁰`, and `AC⁰` lower-bound modules. -/
theorem rs10_published_cross_module_bridges :
    type_of% @pattern_matrix_method_sherstov_grand_atlas ∧
    type_of% @rs10_sherstov_patternMatrix_bridge ∧
    type_of% @rs10_ip_vs_mp_regime_contrast ∧
    type_of% @parity_separates_TC0_from_AC0_3 :=
  ⟨@pattern_matrix_method_sherstov_grand_atlas,
    @rs10_sherstov_patternMatrix_bridge,
    @rs10_ip_vs_mp_regime_contrast,
    @parity_separates_TC0_from_AC0_3⟩

/-! ## Concrete Numeric Instantiations -/

/-- Concrete instantiation at `m = 2`: encoded input length `2097696`, explicit depth-3 `mod3`-free
`AC⁰` circuit, and sign-rank lower bound `8 / 9 ≤ signRank (rs10AC0Matrix 2)` (hence `1 ≤ signRank`). -/
theorem rs10_concrete_m2 :
    rs10InputBits 2 = 2097696 ∧
    (rs10AC0Circuit 2).WellFormed ∧
    (rs10AC0Circuit 2).depth ≤ 3 ∧
    (8 / 9 : ℝ) ≤ (signRank (rs10AC0Matrix 2) : ℝ) ∧
    1 ≤ signRank (rs10AC0Matrix 2) := by
  have hc := rs10AC0Circuit_depth3_linear_size 2
  have hsr := rs10_theorem_1_1_ac0_signRank_lb (m := 2) (by decide)
  have h89 : (8 / 9 : ℝ) ≤ (signRank (rs10AC0Matrix 2) : ℝ) := by
    have heq : (1 / 2 : ℝ) * (16 / 9 : ℝ) ^ (2 / 2) = 8 / 9 := by norm_num
    rw [heq] at hsr
    exact hsr
  have : Nonempty (RS10Col 2) := ⟨(fun _ => ⟨0, by decide⟩, fun _ => false)⟩
  have h1 : 1 ≤ signRank (rs10AC0Matrix 2) := signRank_pos (isSignMatrix_sgnMatrix (rs10AC0Fn 2))
  exact ⟨by rw [rs10InputBits_eq]; norm_num, hc.1, hc.2.1, h89, h1⟩

/-- Concrete instantiation at `m = 8`: encoded input length `134252544`, depth-3 `AC⁰` circuit,
`4 ≤ signRank (rs10AC0Matrix 8)`, `2 ≤ P.cost` for every `UPP^{cc}` protocol, `4 ≤ s + 1` for
every unbounded-weight `THR ∘ AND` perceptron, and `4 ≤ C.gates.length * (2 * W + 1) + 1` for
every bounded-weight depth-2 `MAJ ∘ LTF` circuit. -/
theorem rs10_concrete_m8 :
    rs10InputBits 8 = 134252544 ∧
    (rs10AC0Circuit 8).depth ≤ 3 ∧
    4 ≤ signRank (rs10AC0Matrix 8) ∧
    (∀ P : PrivRandProtocol (RS10Row 8) (RS10Col 8) Bool,
      PrivComputesPP P (rs10AC0Fn 8) → 2 ≤ P.cost) ∧
    (∀ s : ℕ, ∀ C : ThrOfAnds (Fin (rs10InputBits 8)) s,
      (∀ x vw, C.eval (pmEncodeVec 8 rs10BlockBits x vw) = rs10AC0Fn 8 x vw) →
      4 ≤ s + 1) ∧
    (∀ W : ℕ, ∀ C : Depth2MAJLTFCircuit (rs10InputBits 8),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x vw, C.eval (pmEncodeWord 8 rs10BlockBits x vw) = rs10AC0Fn 8 x vw) →
      4 ≤ C.gates.length * (2 * W + 1) + 1) := by
  have hc := rs10AC0Circuit_depth3_linear_size 8
  have hsr : 4 ≤ signRank (rs10AC0Matrix 8) := rs10_theorem_1_1_pow2_lb (m := 8) (by decide)
  exact ⟨by rw [rs10InputBits_eq]; norm_num, hc.2.1, hsr,
    fun P hP => rs10_ac0_upp_linear_in_m (m := 8) (by decide) P hP,
    fun _ C hC => (rs10_thr_of_ands_exp_lb (m := 8) (by decide) C hC).2 (by decide),
    fun _ C hW hC => (rs10_depth2_maj_ltf_exp_lb (m := 8) (by decide) C hW hC).2 (by decide)⟩

/-- Concrete instantiation at `m = 16`: `16 ≤ signRank (rs10AC0Matrix 16)` and `4 ≤ P.cost` for
every `UPP^{cc}` protocol computing `rs10AC0Fn 16`. -/
theorem rs10_concrete_m16 :
    16 ≤ signRank (rs10AC0Matrix 16) ∧
    (∀ P : PrivRandProtocol (RS10Row 16) (RS10Col 16) Bool,
      PrivComputesPP P (rs10AC0Fn 16) → 4 ≤ P.cost) :=
  ⟨rs10_theorem_1_1_pow2_lb (m := 16) (by decide),
    fun P hP => rs10_ac0_upp_linear_in_m (m := 16) (by decide) P hP⟩

/-- Concrete instantiation at `m = 40`: `1024 ≤ signRank (rs10AC0Matrix 40)`, `10 ≤ P.cost` for
every `UPP^{cc}` protocol, and `1024 ≤ s + 1` for every unbounded-weight `THR ∘ Rect_s` or
`THR ∘ AND` circuit computing `rs10AC0Fn 40`. -/
theorem rs10_concrete_m40 :
    1024 ≤ signRank (rs10AC0Matrix 40) ∧
    (∀ P : PrivRandProtocol (RS10Row 40) (RS10Col 40) Bool,
      PrivComputesPP P (rs10AC0Fn 40) → 10 ≤ P.cost) ∧
    (∀ s : ℕ, ∀ C : ThrOfRects (RS10Row 40) (RS10Col 40) s,
      C.Computes (rs10AC0Fn 40) → 1024 ≤ s + 1) ∧
    (∀ s : ℕ, ∀ C : ThrOfAnds (Fin (rs10InputBits 40)) s,
      (∀ x vw, C.eval (pmEncodeVec 40 rs10BlockBits x vw) = rs10AC0Fn 40 x vw) →
      1024 ≤ s + 1) :=
  ⟨rs10_theorem_1_1_pow2_lb (m := 40) (by decide),
    fun P hP => rs10_ac0_upp_linear_in_m (m := 40) (by decide) P hP,
    fun _ C hC => (rs10_thr_of_rects_exp_lb (m := 40) (by decide) C hC).2 (by decide),
    fun _ C hC => (rs10_thr_of_ands_exp_lb (m := 40) (by decide) C hC).2 (by decide)⟩

end PNP.SignRankAC0RazborovSherstov10Atlas
