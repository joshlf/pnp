/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACHS24HalfplaneHardDistCore
import PNP.ACHS24ZpConvFourierCore
import PNP.ACHS24HalfplaneDiscrepancyTheorem
import PNP.HHL20SignRankThreeHardDistCore
import PNP.HHL20ZpExponentialSumCore
import PNP.HHL20SignRankVsDiscrepancyTheorem
import PNP.HHL20SignRankVsDiscrepancyAtlas
import PNP.BFS86CommClassTaxonomyCore
import PNP.BFS86CommClassSeparationsTheorem
import PNP.RS10ForsterSignRankCore
import PNP.RS10AC0SignRankLowerBoundTheorem
import PNP.PatternMatrixMethodSherstovAtlas
import PNP.SudakovTomonMatrixDiscrepancyCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: `n^{-1/6} log^{3/2} n` Halfplane Discrepancy, Sign-Rank `3`, & `R_{1/3}(PH) = Θ(log n)` (`ACHS24`)

This atlas synthesizes the four-module formalization of Section 1, Section 1.2, and Section 3 of
Manasseh Ahmed, Tsun-Ming Cheung, Hamed Hatami, and Kusha Sareen,
*"Communication Complexity and Discrepancy of Halfplanes"*, *40th International Symposium on
Computational Geometry (SoCG 2024)*, LIPIcs Vol. 293, Art. 5, pp. 5:1–5:17
(`https://doi.org/10.4230/LIPIcs.SoCG.2024.5`; ECCC `TR23-050`,
`https://eccc.weizmann.ac.il/report/2023/050/`), verified in Lean 4 using only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero direct `Mathlib` imports in this
synthesis layer.

## Architecture

1. `PNP.ACHS24HalfplaneHardDistCore`: defines `phBool m` on `PHDom m × PHDom m` (`[m] × [m²]`),
   proves `phBool_signRank_le_three`, `phBool_hasUPPCost_four`, `phFamily_in_uppcc`, and the
   matching deterministic `3 · ⌈log₂ m⌉ + 1` protocol (`phBool_hasCCCost`, `phBool_hasBPPCost`),
   establishes exact `[ACHS24-E1]` domain bounds (`m ≥ 16384 = 2^{14}`, plus the `m = 8192`
   counterexample), selects a Bertrand prime `p ∈ [4m² + 1, 8m²]` (`[ACHS24-E2]`), and builds
   the `t`-shift distribution `phNuDist`, conditioned distribution `phMuDist` (`Pr[S] ≥ 1 / 17`,
   `1 / 16` when `4 ∣ m`), wrap-around-free `ℤ → ZMod p` shift identity, and shift-TV reduction.
2. `PNP.ACHS24ZpConvFourierCore`: proves the restored `[ACHS24-E4]` `Lemma 11` factored Fourier
   coefficient formula (`achs24_lemma11_nuXB_fourierCoeff`), Parseval shift-TV bound (`Eq. (10)`),
   tightened high-frequency tail `p / 2^{2t}` (`Eq. (11)`), repaired `[ACHS24-E3]` `Lemma 12`
   interval sum (`9 p² m² H_m / (|B|² L)` without the broken intermediate swap), and
   `achs24_nu_rectDisc_bound` (`1681 · t · √(H_m) / √m`).
3. `PNP.ACHS24HalfplaneDiscrepancyTheorem`: establishes `Theorem 2` (`28577 · t · √(H_m) / √m`,
   `26896` for `4 ∣ m`, `571540 · (1 + log n)^{3/2} · n^{-1/6}`, and dyadic
   `89654 · b^{3/2} · 2^{-b / 6}`), exact sign-rank `3` (`phBool_signRank_eq_three` for
   `m ≥ 2 ^ 200`, `phFamily_signRank_eq_three` for `k ≥ 186`), tight `R_{1/3}(PH) = Θ(log n)`
   (`achs24_bpp_tight_theta_log_n`), unconditional `PP^{cc} ⊊ UPP^{cc}`
   (`achs24_ppcc_strict_subset_uppcc`), and exponential `rk_α` separation `Ω(2^{b / 6} / (α b^{3/2}))`.
4. `PNP.ACHS24SignRankDiscrepancyAtlas` (this module): verifies concrete kernel `decide` witnesses,
   bundles `ACHS24SignRankDiscrepancyPackage` (`achs24_signRank_discrepancy_grand_atlas`), places
   `ACHS24` (`n^{-1/6} log^{3/2} n`) alongside `HHL20` (`n^{-1/8} log n`) and the full
   communication/sign-rank lineage, provides a constructive `Type 0` clocked `CorePolyTimeFn` /
   `BMPolyTimeFn` evaluator for `phBool 2`, connects Peano-freely to all four complexity barriers,
   and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single final
   capstone `achs24_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.ACHS24SignRankDiscrepancyAtlas

open PNP.ACHS24HalfplaneHardDistCore
open PNP.ACHS24ZpConvFourierCore
open PNP.ACHS24HalfplaneDiscrepancyTheorem

/-! ## Section 1: Concrete Kernel Witnesses & Master ACHS24 Theorem Package -/

/-- **Concrete Kernel-Checked Witnesses (`concrete_achs24_witnesses`):**
Verifies small `phBool 2` evaluations, the `[ACHS24-E1]` domain-validity failure at `m = 8192` vs.
success at `m = 16384`, and the exact arithmetic constants `17 * 1681 = 28577`, `16 * 1681 = 26896`,
`28577 * 20 = 571540`, `576 * 571540 = 329207040`, and `576 * 89654 = 51640704`. -/
theorem concrete_achs24_witnesses :
    phBool 2 ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ = true ∧
    phBool 2 ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ = false ∧
    phBool 2 ⟨⟨1, by decide⟩, ⟨3, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ = true ∧
    achsT 8192 = 130 ∧
    20 * 8192 * achsT 8192 = 21299200 ∧
    ¬ (20 * 8192 * achsT 8192 < 8192 ^ 2 / 4) ∧
    achsT 16384 = 140 ∧
    20 * 16384 * achsT 16384 < 16384 ^ 2 / 4 ∧
    17 * 1681 = 28577 ∧
    16 * 1681 = 26896 ∧
    28577 * 20 = 571540 ∧
    576 * 571540 = 329207040 ∧
    576 * 89654 = 51640704 := by
  refine ⟨by decide, by decide, by decide, achs_e1_threshold_8192_counterexample.1, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering all definitions and theorems across the three `ACHS24` core,
Fourier, and main-theorem modules (`https://doi.org/10.4230/LIPIcs.SoCG.2024.5`). -/
structure ACHS24SignRankDiscrepancyPackage : Prop where
  -- Explicit sign-rank upper bound `signRank (sgnMatrix (phBool m)) ≤ 3`.
  sign_rank_le_three : type_of% @phBool_signRank_le_three
  -- Constant `4`-bit private-coin `UPP` protocol via Paturi–Simon.
  upp_cost_four : type_of% @phBool_hasUPPCost_four
  -- Dyadic halfplane family membership `phFamily ∈ UPP^{cc}`.
  family_in_uppcc : type_of% @phFamily_in_uppcc
  -- Deterministic `3 · ⌈log₂ m⌉ + 1` protocol upper bound `D(phBool m) = O(log n)`.
  det_cost_log : type_of% @phBool_hasCCCost
  -- Public-coin `BPP` upper bound `R_{1/3}(phBool m) ≤ 3 · ⌈log₂ m⌉ + 1`.
  bpp_cost_log : type_of% @phBool_hasBPPCost
  -- Dyadic family deterministic and `BPP` cost `inputBits k + 1`.
  family_det_and_bpp_cost : type_of% @phFamily_hasCCCost_and_hasBPPCost
  -- Exact `[ACHS24-E1]` domain-validity bounds for all `m ≥ 16384`.
  domain_bounds_e1 : type_of% @achs_domain_bounds
  -- Explicit `[ACHS24-E1]` failure counterexample at `m = 8192`.
  threshold_8192_counterexample : type_of% @achs_e1_threshold_8192_counterexample
  -- Bertrand prime `[ACHS24-E2]` `p ∈ [4m² + 1, 8m²]`.
  bertrand_achs_prime : type_of% @exists_achs_prime
  -- Conditioning event probability floor `phProbS m ≥ 1 / 17`.
  probS_ge_inv17 : type_of% @phProbS_ge_inv17
  -- Exact conditioning event probability `phProbS m = 1 / 16` when `4 ∣ m`.
  probS_eq_inv16 : type_of% @phProbS_eq_inv16
  -- Conditioning reduction `Disc_μ ≤ 17 · Disc_ν`.
  mu_rect_disc_le_17_nu : type_of% @phMuDist_rectDisc_le_17_nu
  -- Conditioning reduction `Disc_μ ≤ 16 · Disc_ν` when `4 ∣ m`.
  mu_rect_disc_le_16_nu : type_of% @phMuDist_rectDisc_le_16_nu
  -- Exact wrap-around-free `ℤ → ZMod p` shift identity.
  wrap_around_free : type_of% @ph_wrap_around_free
  -- Shift total-variation reduction `Disc_ν ≤ (|B| · p / (2m²)) · ∑ |nuXB - Unif|`.
  nu_rect_disc_shift_tv : type_of% @phNuDist_rectDisc_le_shift_tv
  -- Restored `[ACHS24-E4]` `Lemma 11`: factored Fourier coefficient of `nuXB_achs`.
  lemma11_fourier_coeff : type_of% @achs24_lemma11_nuXB_fourierCoeff
  -- `Eq. (10)`: Parseval shift total-variation bound.
  eq10_shift_tv_parseval : type_of% @achs24_eq10_shift_tv_parseval
  -- Tightened `[ACHS24-E4]` high-frequency bound `p / 2^{2t}` for `‖a‖_p ≥ m`.
  high_freq_bound : type_of% @achs24_high_freq_sum_bound
  -- `Eq. (11)`: low-frequency (`‖a‖_p < m`) / high-frequency (`‖a‖_p ≥ m`) Parseval split.
  eq11_freq_split : type_of% @achs24_eq11_freq_split
  -- Repaired `[ACHS24-E3]` `Lemma 12`: `∑_{a ∈ [L, U]} EaB_achs ≤ 9 p² m² H_m / (|B|² L)`.
  lemma12_repaired : type_of% @achs24_lemma12_EaB_interval_sum
  -- Dyadic frequency sum bound `≤ 72 p² m³ H_m / |B|²`.
  dyadic_EaB_sum : type_of% @achs24_dyadic_EaB_sum_bound
  -- Extended hard-distribution discrepancy `Disc_ν ≤ 1681 · t · √(H_m) / √m`.
  nu_rect_disc_bound : type_of% @achs24_nu_rectDisc_bound
  -- `Theorem 2` (`Disc_μ ≤ 28577 · t · √(H_m) / √m`).
  theorem2_hard_dist_disc : type_of% @achs24_theorem2_hardDist_rectDisc
  -- `Theorem 2` (`4 ∣ m` sharpened constant `26896`).
  theorem2_hard_dist_disc_div4 : type_of% @achs24_theorem2_hardDist_rectDisc_div4
  -- `Theorem 2` analytic `(1 + log m)^{3/2} / √m` and `(1 + log n)^{3/2} · n^{-1/6}` forms.
  theorem2_log_form : type_of% @achs24_theorem2_log_form
  -- `Theorem 2` dyadic sign-rank `≤ 3` vs. `89654 · b^{3/2} · 2^{-b / 6}` bound.
  theorem2_dyadic_disc : type_of% @achs24_theorem2_dyadic_discrepancy
  -- Exact sign-rank `3` floor `signRank (sgnMatrix (phBool m)) = 3` for `m ≥ max 16384 (2 ^ 200)`.
  exact_sign_rank_three : type_of% @phBool_signRank_eq_three
  -- Exact sign-rank `3` on `phFamily` for all `k ≥ 186`.
  family_exact_sign_rank_three : type_of% @phFamily_signRank_eq_three
  -- Exponential `PP` communication lower bound on `phFamily.fn k`.
  pp_cost_exp_lb : type_of% @achs24_pp_cost_exp_lb
  -- Linear `Ω(k)` `PP` lower bound (`k ≤ 8 * c` for `k ≥ 83`).
  pp_cost_omega_n : type_of% @achs24_pp_cost_omega_n
  -- Linear `Ω(k)` `BPP` lower bound (`k ≤ 4 * c` for `k ≥ 90`).
  bpp_cost_omega_n : type_of% @achs24_bpp_cost_omega_n
  -- General `Ω(log m)` `BPP` lower bound (`Nat.log 2 m ≤ 4 * c + 90` for `m ≥ 16384`).
  bpp_cost_omega_log_m : type_of% @achs24_bpp_cost_omega_log_m
  -- Tight `R_{1/3}(PH) = Θ(log n)` upper-and-lower bound characterization.
  bpp_tight_theta_log_n : type_of% @achs24_bpp_tight_theta_log_n
  -- Non-membership `phFamily ∉ PP^{cc}`.
  family_not_in_ppcc : type_of% @phFamily_not_in_ppcc
  -- Non-membership `phFamily ∉ BPP^{cc}`.
  family_not_in_bppcc : type_of% @phFamily_not_in_bppcc
  -- Unconditional strict separation `PP^{cc} ⊊ UPP^{cc}` via `phFamily`.
  ppcc_strict_subset_uppcc : type_of% @achs24_ppcc_strict_subset_uppcc
  -- Exponential `α`-approximate rank lower bound `Ω(m^{1/2} / (α log^{3/2} m))` & `2^{b / 6}`.
  alpha_approx_exponential_lb : type_of% @achs24_alphaApproxRank_exponential_lb

/-- **Grand Atlas (`achs24_signRank_discrepancy_grand_atlas`):**
Every theorem in `ACHS24SignRankDiscrepancyPackage` holds unconditionally from
`{propext, Classical.choice, Quot.sound}`. -/
theorem achs24_signRank_discrepancy_grand_atlas : ACHS24SignRankDiscrepancyPackage where
  sign_rank_le_three := @phBool_signRank_le_three
  upp_cost_four := @phBool_hasUPPCost_four
  family_in_uppcc := @phFamily_in_uppcc
  det_cost_log := @phBool_hasCCCost
  bpp_cost_log := @phBool_hasBPPCost
  family_det_and_bpp_cost := @phFamily_hasCCCost_and_hasBPPCost
  domain_bounds_e1 := @achs_domain_bounds
  threshold_8192_counterexample := @achs_e1_threshold_8192_counterexample
  bertrand_achs_prime := @exists_achs_prime
  probS_ge_inv17 := @phProbS_ge_inv17
  probS_eq_inv16 := @phProbS_eq_inv16
  mu_rect_disc_le_17_nu := @phMuDist_rectDisc_le_17_nu
  mu_rect_disc_le_16_nu := @phMuDist_rectDisc_le_16_nu
  wrap_around_free := @ph_wrap_around_free
  nu_rect_disc_shift_tv := @phNuDist_rectDisc_le_shift_tv
  lemma11_fourier_coeff := @achs24_lemma11_nuXB_fourierCoeff
  eq10_shift_tv_parseval := @achs24_eq10_shift_tv_parseval
  high_freq_bound := @achs24_high_freq_sum_bound
  eq11_freq_split := @achs24_eq11_freq_split
  lemma12_repaired := @achs24_lemma12_EaB_interval_sum
  dyadic_EaB_sum := @achs24_dyadic_EaB_sum_bound
  nu_rect_disc_bound := @achs24_nu_rectDisc_bound
  theorem2_hard_dist_disc := @achs24_theorem2_hardDist_rectDisc
  theorem2_hard_dist_disc_div4 := @achs24_theorem2_hardDist_rectDisc_div4
  theorem2_log_form := @achs24_theorem2_log_form
  theorem2_dyadic_disc := @achs24_theorem2_dyadic_discrepancy
  exact_sign_rank_three := @phBool_signRank_eq_three
  family_exact_sign_rank_three := @phFamily_signRank_eq_three
  pp_cost_exp_lb := @achs24_pp_cost_exp_lb
  pp_cost_omega_n := @achs24_pp_cost_omega_n
  bpp_cost_omega_n := @achs24_bpp_cost_omega_n
  bpp_cost_omega_log_m := @achs24_bpp_cost_omega_log_m
  bpp_tight_theta_log_n := @achs24_bpp_tight_theta_log_n
  family_not_in_ppcc := @phFamily_not_in_ppcc
  family_not_in_bppcc := @phFamily_not_in_bppcc
  ppcc_strict_subset_uppcc := @achs24_ppcc_strict_subset_uppcc
  alpha_approx_exponential_lb := @achs24_alphaApproxRank_exponential_lb


/-! ## Section 2: Comparative Sign-Rank vs. Discrepancy Landscape (`ACHS24` vs. `HHL20`) -/

/-- **Unconditional Comparative Sign-Rank vs. Discrepancy Synthesis (`ACHS24` & `HHL20`):**
Pairs our `ACHS24` halfplane formalization (`2^{-b / 6} · b^{3/2}` discrepancy vs. sign-rank `3`,
plus tight `R_{1/3}(PH) = Θ(log n)`) alongside `HHL20` (`2^{-b / 8} · b` discrepancy,
`hhl20_complete_communication_and_signRank_landscape`), Babai–Frankl–Simon `BFS86`,
Razborov–Sherstov `RS10`, Sherstov's Pattern Matrix Method, and Sudakov–Tomon `576`. -/
theorem achs24_vs_hhl20_comparative_bridge :
    ACHS24SignRankDiscrepancyPackage ∧
    PNP.HHL20SignRankVsDiscrepancyAtlas.HHL20SignRankVsDiscrepancyAtlasPackage ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_complete_communication_and_signRank_landscape ∧
    (∀ F, PNP.BFS86CommClassTaxonomyCore.InPPcc F → PNP.BFS86CommClassTaxonomyCore.InUPPcc F) ∧
    (PNP.BFS86CommClassTaxonomyCore.InUPPcc phFamily ∧
      ¬ PNP.BFS86CommClassTaxonomyCore.InPPcc phFamily ∧
      ¬ PNP.CommunicationComplexityClassesCore.InBPPcc phFamily) :=
  ⟨achs24_signRank_discrepancy_grand_atlas,
   PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_signRank_vs_discrepancy_grand_atlas,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_complete_communication_and_signRank_landscape,
   fun _ h => PNP.BFS86CommClassTaxonomyCore.ppcc_subset_uppcc h,
   phFamily_in_uppcc, phFamily_not_in_ppcc, phFamily_not_in_bppcc⟩


/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Barriers -/

-- Extract the `i`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

-- Decode a 6-bit index `acc ∈ [0, 63]` into `(x, y) : PHDom 2 × PHDom 2` and evaluate `phBool 2`.
private def phBool2Code (acc : Nat) : Bool :=
  let x1 : Fin 2 := ⟨(acc / 32) % 2, Nat.mod_lt _ (by decide)⟩
  let x2 : Fin (2 ^ 2) := ⟨(acc / 8) % 4, Nat.mod_lt _ (by decide)⟩
  let y1 : Fin 2 := ⟨(acc / 4) % 2, Nat.mod_lt _ (by decide)⟩
  let y2 : Fin (2 ^ 2) := ⟨acc % 4, Nat.mod_lt _ (by decide)⟩
  phBool 2 (x1, x2) (y1, y2)

-- Bounded 6-bit decision tree compiled via pure `CorePolyTimeFn` combinators (`core_iteBool`).
private def phBool2Tree (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => phBool2Code acc
  | r + 1 =>
      if wordBitBool idx w then phBool2Tree (idx + 1) r (2 * acc + 1) w
      else phBool2Tree (idx + 1) r (2 * acc) w

private theorem core_phBool2Tree (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [phBool2Tree idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [phBool2Code acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [phBool2Tree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating `phBool 2` on 6-bit binary words
`[b₀, b₁, b₂, b₃, b₄, b₅]` encoding `((x₁, x₂), (y₁, y₂)) : PHDom 2 × PHDom 2`. -/
def phBool2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  phBool2Tree 0 6 0 w

/-- Exact semantic agreement between `phBool2Word` on 6-bit words and `phBool 2 x y` across all
`64` matrix entries of `PHDom 2 × PHDom 2`. -/
theorem phBool2Word_eq_phBool (x y : PHDom 2) :
    phBool2Word [decide (x.1.val = 1), decide (x.2.val ≥ 2), decide (x.2.val % 2 = 1),
      decide (y.1.val = 1), decide (y.2.val ≥ 2), decide (y.2.val % 2 = 1)] = phBool 2 x y := by
  revert x y
  decide

/-- `phBool2Word` lies in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` without hand-compiled
opcodes. -/
theorem phBool2Word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [phBool2Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [phBool2Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [phBool2Word w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [phBool2Word w]) :=
    core_phBool2Tree 0 6 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [phBool2Word w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-- **Unconditional `ACHS24` + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `ACHS24SignRankDiscrepancyPackage`, concrete `phBool 2` clocked `Type 0` witnesses,
`HeytingFPBinaryBridge` search-ideal synthesis, `hhl20_peano_free_four_barriers_and_bounded_arith_bridge`,
and choice-free constructive separations (`unconditional_constructive_separations_choice_free`)
without requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem achs24_type0_and_peano_free_barriers_bridge :
    ACHS24SignRankDiscrepancyPackage ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [phBool2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [phBool2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [phBool2Word w]) ∧
      (∀ x y : PHDom 2,
        phBool2Word [decide (x.1.val = 1), decide (x.2.val ≥ 2), decide (x.2.val % 2 = 1),
          decide (y.1.val = 1), decide (y.2.val ≥ 2), decide (y.2.val % 2 = 1)] = phBool 2 x y)) ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨achs24_signRank_discrepancy_grand_atlas,
   ⟨phBool2Word_clocked_polytime.1, phBool2Word_clocked_polytime.2.1,
    phBool2Word_clocked_polytime.2.2, phBool2Word_eq_phBool⟩,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩


/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`achs24_grand_barrier_and_escape_capstone`):**
Combines the unconditional `ACHS24` `n^{-1/6} log^{3/2} n` halfplane discrepancy and sign-rank `3`
grand atlas, `R_{1/3}(PH) = Θ(log n)`, unconditional `PP^{cc} ⊊ UPP^{cc}`, and exponential `rk_α`
lower bound with `HHL20` (`hhl20_grand_barrier_and_escape_capstone`) and the repository's
four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem achs24_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ACHS24SignRankDiscrepancyPackage ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨achs24_signRank_discrepancy_grand_atlas,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ACHS24SignRankDiscrepancyAtlas
