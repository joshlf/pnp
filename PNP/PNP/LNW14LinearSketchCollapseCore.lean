/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TurnstileFourierSubgroupCore

/-!
# Fourier Subgroup Extraction (`JLY '26` §§4.2–4.3) & Linear Sketch Collapse (`LNW '14`)

This module formalizes the convolution-symmetrization, subgroup-promotion, and large-spectrum
extraction theorems of Jiang–Liu–Yu (*FOCS 2026*, `arXiv:2604.22052v2`, §§4.2–4.3: Theorem 4.2.1,
Corollary 4.2.4, Corollary 4.3.3), together with the Li–Nguyen–Woodruff arbitrary-length
transition-semigroup collapse to finite abelian `ℤ`-module and modular integer sketches (`LNW '14`,
*STOC 2014*, `doi:10.1145/2591796.2591812`) and strict separations excluding insertion-only history
predicates and non-turnstile edge-arrival streams (e.g., `BHM`, `Kapralov '21`).

## Prior-Art Credit

This formalization builds on `PNP.TurnstileFourierSubgroupCore` and complements without duplicating:
- `cslib-frontier` (`Computability/Streaming/{AMS,Basic,Communication,CountSketch,
  DistinctElements,Distinctness,FkEstimator,Frequency}.lean` and
  `Computability/BranchingProgram/ReadOnce.lean`);
- `facebookresearch/atlas-lean` (`CSLibExt/Logics/Propositional/BDD/*.lean` and
  `ReadOnceBranchingProgram.lean`);
- `eshelyaron/lean4-bdd` (verified ROBDD reduction and `#SAT` counting);
- existing `PNP.*` modules (`PNP.RegularResAndROBP`, `PNP.INW94ROBPAndNetworkFoolingTheorem`,
  `PNP.Ajtai05BooleanBPCore`).

## Main Components

1. **Convolution Symmetrization & Subgroup Promotion (`JLY '26` §§4.2–4.3):**
   `FinDist.avgSymmetrize`, `jly26_convolution_symmetrization`, `gridSubgroup`,
   `subgroup_vol_bound`, `PromotedSubgroup`, `jly26_promotion_volume_and_dist`,
   `jly26_fourier_subgroup_extraction` (Theorem 4.2.1), `jly26_near_origin_subspace_extraction`
   (Corollary 4.2.4), and `jly26_convolution_spectrum_structure` (Corollary 4.3.3).
2. **`LNW '14` Transition-Semigroup Collapse & Streaming-Model Separations:**
   `LNWQuot`, `lnw14_transition_semigroup_collapse`, `lnw14_turnstile_to_modular_sketch`,
   `lnw14_zmodule_to_modular_matrix`, `lnw14_uniform_vs_nonuniform_robp_gap`,
   `insertionOnly_vs_turnstile_gap`, and `lnw14_excludes_non_turnstile_edge_arrival`.
-/

set_option autoImplicit false

namespace PNP.LNW14LinearSketchCollapseCore

open scoped BigOperators
open PNP.TurnstileFourierSubgroupCore

private theorem one_le_three : (1 : ℝ) ≤ 3 := by norm_num
private theorem one_le_four : (1 : ℝ) ≤ 4 := by norm_num
private theorem zero_lt_half : (0 : ℝ) < 1 / 2 := by norm_num
private theorem floor_half : (⌊(1 : ℝ) / 2⌋ : ℤ) = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
private theorem torusFract_zero {n : Nat} : torusFract (fun _ : Fin n => (0 : ℝ)) = fun _ => 0 :=
  funext fun _ => Int.fract_zero

private theorem torusDist_torusFract_right {n : Nat} (x y : Fin n → ℝ) :
    torusDist x (torusFract y) = torusNorm (fun i => x i - y i) := by
  unfold torusDist
  have hk : (fun i => x i - torusFract y i) = fun i => (x i - y i) + ((⌊y i⌋ : ℤ) : ℝ) :=
    funext fun i => by simp only [torusFract, Int.fract]; ring
  rw [hk, torusNorm_add_int]

private theorem torusFract_add_torusFract {n : Nat} (x y : Fin n → ℝ) :
    torusFract (fun i => torusFract x i + torusFract y i) = torusFract (fun i => x i + y i) :=
  (torusFract_eq_iff _ _).mpr fun i =>
    ⟨-⌊x i⌋ - ⌊y i⌋, by simp only [torusFract, Int.fract]; push_cast; ring⟩

/-! ## Section 2: Convolution Symmetrization & Kernel Translation Invariance (`JLY '26` §4.3 & §5.2) -/

/-- Average of symmetrized measures `|I|⁻¹ ∑_{i ∈ I} μ_i * \tilde{μ}_i`. -/
noncomputable def FinDist.avgSymmetrize {n M : Nat} (μs : Fin M → FinDist (Fin n → ℤ))
    (I : Finset (Fin M)) (hI : I.Nonempty) : FinDist (Fin n → ℤ) where
  supp := I.biUnion (fun i => (μs i).symmetrize.supp)
  prob := fun x => (I.card : ℝ)⁻¹ * ∑ i ∈ I, (μs i).symmetrize.prob x
  nonneg := fun x => by
    have hpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (Finset.sum_nonneg fun i _ => (μs i).symmetrize.nonneg x)
  zero_of_not_mem := fun x hx => by
    have hall : ∀ i ∈ I, (μs i).symmetrize.prob x = 0 := by
      intro i hi
      apply (μs i).symmetrize.zero_of_not_mem
      intro hmem
      exact hx (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    rw [Finset.sum_eq_zero hall, mul_zero]
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i ∈ I, ∑ x ∈ I.biUnion (fun j => (μs j).symmetrize.supp),
        (μs i).symmetrize.prob x = 1 := by
      intro i hi
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hi)]
      · exact (μs i).symmetrize.sum_one
      · intro x _ hx
        exact (μs i).symmetrize.zero_of_not_mem x hx
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpos : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_pos.ne'
    exact inv_mul_cancel₀ hpos

/-- Fourier transform of `FinDist.avgSymmetrize μs I` equals `|I|⁻¹ ∑_{i ∈ I} ‖μ̂_i(ζ)‖²`. -/
theorem fourierHat_avgSymmetrize {n M : Nat} (μs : Fin M → FinDist (Fin n → ℤ))
    (I : Finset (Fin M)) (hI : I.Nonempty) (ζ : Fin n → ℝ) :
    fourierHat (FinDist.avgSymmetrize μs I hI) ζ =
      (((I.card : ℝ)⁻¹ * ∑ i ∈ I, ‖fourierHat (μs i) ζ‖ ^ 2 : ℝ) : ℂ) := by
  unfold fourierHat FinDist.expectC FinDist.avgSymmetrize
  dsimp only
  push_cast
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ I,
      ∑ x ∈ I.biUnion (fun j => (μs j).symmetrize.supp),
        ((μs i).symmetrize.prob x : ℂ) * fourierChar (-∑ k : Fin n, ζ k * (x k : ℝ)) =
      ((‖fourierHat (μs i) ζ‖ ^ 2 : ℝ) : ℂ) := by
    intro i hi
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hi)]
    · exact fourierHat_symmetrize (μs i) ζ
    · intro x _ hx
      simp [(μs i).symmetrize.zero_of_not_mem x hx]
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fourierHat FinDist.expectC
  push_cast
  rfl

/-- **JLY '26 Lemma 4.3.2 (`jly26_convolution_symmetrization`):**
From an `M`-fold convolution `ν = μ₁ * ... * μ_M` of `α_i`-dense pieces of a symmetric measure `γ`
(`∏ α_i ≥ α^M` and `γ * γ ≤ 4 γ_wide`), extract an index set `I` of size `≥ M / 2` such that
`μ_sym = |I|⁻¹ ∑_{i ∈ I} μ_i * \tilde{μ}_i` is an `(α^4 / 4)`-dense piece of `γ_wide` and satisfies
`|ν̂(ζ)| ≥ exp(-M / K) → (μ̂_sym(ζ)).re ≥ 1 - 4 / K`. -/
theorem jly26_convolution_symmetrization {n M : Nat} (hM : 0 < M)
    (μs : Fin M → FinDist (Fin n → ℤ)) (γ γ_wide : FinDist (Fin n → ℤ))
    (hsym : ∀ x, γ.prob (-x) = γ.prob x)
    (hdbl : (γ.conv γ).IsDensePiece γ_wide (1 / 4))
    (αs : Fin M → ℝ) (α : ℝ) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hdense : ∀ i, (μs i).IsDensePiece γ (αs i))
    (hprod : α ^ M ≤ ∏ i : Fin M, αs i) :
    ∃ (I : Finset (Fin M)) (hI : I.Nonempty),
      (M : ℝ) / 2 ≤ (I.card : ℝ) ∧
      (FinDist.avgSymmetrize μs I hI).IsDensePiece γ_wide (α ^ 4 / 4) ∧
      ∀ (K : ℝ) (ζ : Fin n → ℝ), 0 < K →
        Real.exp (-(M : ℝ) / K) ≤ ‖fourierHat (FinDist.convFin M μs) ζ‖ →
        1 - 4 / K ≤ (fourierHat (FinDist.avgSymmetrize μs I hI) ζ).re := by
  let I : Finset (Fin M) := Finset.univ.filter (fun i => α ^ 2 ≤ αs i)
  have hαs_le_one : ∀ i : Fin M, αs i ≤ 1 := by
    intro i
    have h1 := (μs i).expect_le_inv_mul (hdense i) (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    have hμ1 : (μs i).expect (fun _ => (1 : ℝ)) = 1 := by
      simp only [FinDist.expect, mul_one, (μs i).sum_one]
    have hγ1 : γ.expect (fun _ => (1 : ℝ)) = 1 := by
      simp only [FinDist.expect, mul_one, γ.sum_one]
    rw [hμ1, hγ1, mul_one] at h1
    have ha_pos := (hdense i).1
    have hmul := mul_le_mul_of_nonneg_right h1 ha_pos.le
    rw [inv_mul_cancel₀ ha_pos.ne', one_mul] at hmul
    exact hmul
  have hIc_bound : 2 * (Iᶜ.card : Nat) ≤ M := by
    by_cases hα1 : α = 1
    · have hall : ∀ i : Fin M, α ^ 2 ≤ αs i := by
        intro i
        by_contra hlt
        push Not at hlt
        rw [hα1, one_pow] at hlt
        have hp_lt : ∏ j : Fin M, αs j < 1 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hp_le : ∏ j ∈ Finset.univ.erase i, αs j ≤ 1 :=
            Finset.prod_le_one₀ (fun j _ => (hdense j).1.le) fun j _ => hαs_le_one j
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp_le (hdense i).1.le) (by simpa only [mul_one] using hlt)
        rw [hα1, one_pow] at hprod
        exact not_le_of_gt hp_lt hprod
      have hIc0 : Iᶜ = ∅ := Finset.ext fun i => by
        simp only [Finset.mem_compl, Finset.notMem_empty, iff_false, not_not]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i⟩
      simp only [hIc0, Finset.card_empty, mul_zero, Nat.zero_le]
    · have hα_lt : α < 1 := lt_of_le_of_ne hα_le hα1
      have hpow_le : α ^ M ≤ α ^ (2 * Iᶜ.card) := by
        calc α ^ M ≤ ∏ i : Fin M, αs i := hprod
          _ = (∏ i ∈ I, αs i) * (∏ i ∈ Iᶜ, αs i) := by
              rw [← Finset.prod_union (disjoint_compl_right : Disjoint I Iᶜ), Finset.union_compl]
          _ ≤ 1 * (∏ _i ∈ Iᶜ, α ^ 2) := by
              refine mul_le_mul
                (Finset.prod_le_one₀ (fun i _ => (hdense i).1.le) fun i _ => hαs_le_one i)
                (Finset.prod_le_prod₀ (fun i _ => (hdense i).1.le) fun i hi => ?_)
                (Finset.prod_nonneg fun i _ => (hdense i).1.le) zero_le_one
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, I] at hi
              exact (not_le.mp hi).le
          _ = α ^ (2 * Iᶜ.card) := by
              rw [one_mul, Finset.prod_const, ← pow_mul, mul_comm]
      by_contra hgt
      push Not at hgt
      exact not_le_of_gt (pow_lt_pow_right_of_lt_one₀ hα_pos hα_lt hgt) hpow_le
  have hI_card_ge : (M : ℝ) / 2 ≤ (I.card : ℝ) := by
    have hsum : I.card + Iᶜ.card = M := by simpa only [Fintype.card_fin] using Finset.card_add_card_compl I
    have hreal : (M : ℝ) ≤ (I.card : ℝ) * 2 := by exact_mod_cast (by omega : M ≤ I.card * 2)
    exact (div_le_iff₀ zero_lt_two).mpr hreal
  have hI_ne : I.Nonempty := by
    have hsum : I.card + Iᶜ.card = M := by simpa only [Fintype.card_fin] using Finset.card_add_card_compl I
    exact Finset.card_pos.mp (by omega)
  refine ⟨I, hI_ne, hI_card_ge, ?_, ?_⟩
  · refine ⟨div_pos (pow_pos hα_pos 4) zero_lt_four,
      le_trans (div_le_self (pow_nonneg hα_pos.le 4) one_le_four) (pow_le_one₀ hα_pos.le hα_le), ?_⟩
    intro x
    unfold FinDist.avgSymmetrize
    dsimp only
    have hpiece : ∀ i ∈ I, (μs i).symmetrize.prob x ≤ (α ^ 4 / 4)⁻¹ * γ_wide.prob x := by
      intro i hi
      have hi_le : α ^ 2 ≤ αs i := (Finset.mem_filter.mp hi).2
      have hai_pos : 0 < αs i := (hdense i).1
      have hconv_le : (μs i).symmetrize.prob x ≤ (αs i)⁻¹ * (αs i)⁻¹ * (γ.conv γ).prob x := by
        unfold FinDist.symmetrize FinDist.conv FinDist.reflect
        dsimp only
        calc ∑ y ∈ (μs i).supp, (μs i).prob y * (μs i).prob (-(x - y))
            ≤ ∑ y ∈ (μs i).supp, ((αs i)⁻¹ * γ.prob y) * ((αs i)⁻¹ * γ.prob (-(x - y))) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul ((hdense i).2.2 y) ((hdense i).2.2 (-(x - y)))
                  ((μs i).nonneg _) (mul_nonneg (inv_nonneg.mpr hai_pos.le) (γ.nonneg _))
          _ = (αs i)⁻¹ * (αs i)⁻¹ * ∑ y ∈ (μs i).supp, γ.prob y * γ.prob (x - y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hsym (x - y), mul_mul_mul_comm]
          _ ≤ (αs i)⁻¹ * (αs i)⁻¹ * ∑ y ∈ γ.supp, γ.prob y * γ.prob (x - y) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr hai_pos.le) (inv_nonneg.mpr hai_pos.le))
              let U := (μs i).supp ∪ γ.supp
              have h1 : ∑ y ∈ (μs i).supp, γ.prob y * γ.prob (x - y) ≤
                  ∑ y ∈ U, γ.prob y * γ.prob (x - y) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ =>
                  mul_nonneg (γ.nonneg y) (γ.nonneg (x - y))
              have h2 : ∑ y ∈ γ.supp, γ.prob y * γ.prob (x - y) =
                  ∑ y ∈ U, γ.prob y * γ.prob (x - y) := by
                refine Finset.sum_subset Finset.subset_union_right fun y _ hy => ?_
                simp only [γ.zero_of_not_mem y hy, zero_mul]
              exact le_trans h1 h2.symm.le
      have hconv_eq : (γ.conv γ).prob x = ∑ y ∈ γ.supp, γ.prob y * γ.prob (x - y) := rfl
      have hinv_le : (αs i)⁻¹ ≤ (α ^ 2)⁻¹ := (inv_le_inv₀ hai_pos (pow_pos hα_pos 2)).mpr hi_le
      have hinv2 : (αs i)⁻¹ * (αs i)⁻¹ ≤ (α ^ 2)⁻¹ * (α ^ 2)⁻¹ :=
        mul_le_mul hinv_le hinv_le (inv_nonneg.mpr hai_pos.le) (inv_nonneg.mpr (pow_nonneg hα_pos.le 2))
      have hwide := hdbl.2.2 x
      rw [one_div, inv_inv] at hwide
      have hstep1 : (μs i).symmetrize.prob x ≤ ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) * (γ.conv γ).prob x :=
        le_trans hconv_le (mul_le_mul_of_nonneg_right hinv2
          (by rw [hconv_eq]; exact Finset.sum_nonneg fun y _ => mul_nonneg (γ.nonneg _) (γ.nonneg _)))
      have hstep2 : ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) * (γ.conv γ).prob x ≤
          ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) * (4 * γ_wide.prob x) :=
        mul_le_mul_of_nonneg_left hwide
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg hα_pos.le 2)) (inv_nonneg.mpr (pow_nonneg hα_pos.le 2)))
      have hring : ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) * (4 * γ_wide.prob x) =
          (α ^ 4 / 4)⁻¹ * γ_wide.prob x := by
        rw [← mul_inv, ← pow_add, show (2 + 2 : Nat) = 4 by rfl, inv_div]; ring
      exact le_trans hstep1 (hring ▸ hstep2)
    have hsum_le : ∑ i ∈ I, (μs i).symmetrize.prob x ≤ (I.card : ℝ) * ((α ^ 4 / 4)⁻¹ * γ_wide.prob x) :=
      (Finset.sum_le_sum hpiece).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
    exact le_trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le))
      (by rw [inv_mul_cancel_left₀ hcard_pos.ne'])
  · intro K ζ hK hnu
    rw [fourierHat_avgSymmetrize, Complex.ofReal_re]
    rw [fourierHat_convFin, norm_prod] at hnu
    have hfactor_pos : ∀ i : Fin M, 0 < ‖fourierHat (μs i) ζ‖ := by
      intro i
      by_contra h0
      have hle0 : ‖fourierHat (μs i) ζ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      have hprod0 : ∏ j : Fin M, ‖fourierHat (μs j) ζ‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hle0
      rw [hprod0] at hnu
      exact not_le_of_gt (Real.exp_pos (-(M : ℝ) / K)) hnu
    have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
    let w : (Fin M) → ℝ := fun _ => (I.card : ℝ)⁻¹
    have hw_nn : ∀ i ∈ I, 0 ≤ w i := fun _ _ => inv_nonneg.mpr hcard_pos.le
    have hw_sum : ∑ i ∈ I, w i = 1 := by
      simp only [w, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard_pos.ne'
    have hjensen := convexOn_exp.map_sum_le hw_nn hw_sum
      (fun (i : Fin M) _ => Set.mem_univ (Real.log (‖fourierHat (μs i) ζ‖ ^ 2)))
    have hrhs_eq : ∑ i ∈ I, w i • Real.exp (Real.log (‖fourierHat (μs i) ζ‖ ^ 2)) =
        (I.card : ℝ)⁻¹ * ∑ i ∈ I, ‖fourierHat (μs i) ζ‖ ^ 2 := by
      simp only [smul_eq_mul, w, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Real.exp_log (pow_pos (hfactor_pos i) 2)
    have hlog_sum : -4 / K ≤ ∑ i ∈ I, w i • Real.log (‖fourierHat (μs i) ζ‖ ^ 2) := by
      have hlog_le0 : ∀ i : Fin M, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) ≤ 0 := fun i =>
        Real.log_nonpos (pow_nonneg (norm_nonneg _) 2)
          (pow_le_one₀ (norm_nonneg _) (norm_fourierHat_le_one _ _))
      have hsub : ∑ i ∈ Finset.univ, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) ≤
          ∑ i ∈ I, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) := by
        have hsplit := Finset.sum_sdiff (Finset.subset_univ I) (f := fun i => Real.log (‖fourierHat (μs i) ζ‖ ^ 2))
        have hsdiff : ∑ i ∈ Finset.univ \ I, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) ≤ 0 :=
          Finset.sum_nonpos fun i _ => hlog_le0 i
        linarith only [hsplit, hsdiff]
      have hprod_log : ∑ i ∈ Finset.univ, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) =
          2 * Real.log (∏ i : Fin M, ‖fourierHat (μs i) ζ‖) := by
        rw [Real.log_prod (fun i _ => (hfactor_pos i).ne'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_pow, Nat.cast_ofNat]
      have hlower : -(M : ℝ) / K ≤ Real.log (∏ i : Fin M, ‖fourierHat (μs i) ζ‖) := by
        have h := Real.log_le_log (Real.exp_pos _) hnu
        rwa [Real.log_exp] at h
      have hsum_ge : -2 * (M : ℝ) / K ≤ ∑ i ∈ I, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) := by
        have hmul2 : -2 * (M : ℝ) / K = 2 * (-(M : ℝ) / K) := by ring
        linarith only [hsub, hprod_log, hlower, hmul2]
      have hdiv_ge : (I.card : ℝ)⁻¹ * (-2 * (M : ℝ) / K) ≤
          (I.card : ℝ)⁻¹ * ∑ i ∈ I, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
      have hconst_ge : -4 / K ≤ (I.card : ℝ)⁻¹ * (-2 * (M : ℝ) / K) := by
        have hm_le : (M : ℝ) ≤ 2 * (I.card : ℝ) := by linarith only [hI_card_ge]
        have hdiv : (M : ℝ) / (I.card : ℝ) ≤ 2 := (div_le_iff₀ hcard_pos).mpr hm_le
        have hrewrite : (I.card : ℝ)⁻¹ * (-2 * (M : ℝ) / K) = -2 * ((M : ℝ) / (I.card : ℝ)) / K := by ring
        rw [hrewrite, show (-4 / K : ℝ) = -2 * 2 / K by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hdiv]) hK.le
      have hsmul_eq : ∑ i ∈ I, w i • Real.log (‖fourierHat (μs i) ζ‖ ^ 2) =
          (I.card : ℝ)⁻¹ * ∑ i ∈ I, Real.log (‖fourierHat (μs i) ζ‖ ^ 2) := by
        simp only [smul_eq_mul, w, ← Finset.mul_sum]
      linarith only [hconst_ge, hdiv_ge, hsmul_eq]
    have hexp_chain : 1 - 4 / K ≤ Real.exp (-4 / K) := by
      have hadd := Real.add_one_le_exp (-4 / K)
      have hneg : -4 / K + 1 = 1 - 4 / K := by ring
      linarith only [hadd, hneg]
    have hexp_mono := Real.exp_le_exp.mpr hlog_sum
    linarith only [hjensen, hrhs_eq, hexp_chain, hexp_mono]

/-- Regular `q`-grid subgroup `(q⁻¹ ℤ / ℤ)^n`. -/
noncomputable def gridSubgroup (n q : Nat) (hq : 1 ≤ q) : FiniteTorusSubgroup n where
  elems := (Fintype.piFinset fun _ : Fin n => Finset.range q).image
    fun c i => (c i : ℝ) / (q : ℝ)
  in_unit := fun x hx i => by
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    have hci : c i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le,
      (div_lt_one hq_pos).mpr (by exact_mod_cast hci)⟩
  zero_mem := Finset.mem_image.mpr ⟨fun _ => 0,
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr hq,
    funext fun _ => by simp only [Nat.cast_zero, zero_div]⟩
  add_mem := fun a ha b hb => by
    rcases Finset.mem_image.mp ha with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨c₂, hc₂, rfl⟩
    have hq_pos : 0 < q := hq
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    refine Finset.mem_image.mpr ⟨fun i => (c₁ i + c₂ i) % q,
      Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ?_⟩
    funext i
    have h1lt : c₁ i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc₁ i)
    have h2lt : c₂ i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc₂ i)
    have hdiv : ((c₁ i : ℝ) / (q : ℝ) + (c₂ i : ℝ) / (q : ℝ)) =
        (((c₁ i + c₂ i) % q : Nat) : ℝ) / (q : ℝ) +
          ((((c₁ i + c₂ i) / q : Nat) : ℤ) : ℝ) := by
      have hnat := Nat.div_add_mod (c₁ i + c₂ i) q
      have hr : (c₁ i : ℝ) + (c₂ i : ℝ) =
          (q : ℝ) * (((c₁ i + c₂ i) / q : Nat) : ℝ) + (((c₁ i + c₂ i) % q : Nat) : ℝ) := by
        exact_mod_cast hnat.symm
      rw [← add_div, hr, add_div, mul_div_cancel_left₀ _ hq_r.ne', Int.cast_natCast, add_comm]
    have hfr := Int.fract_add_intCast ((((c₁ i + c₂ i) % q : Nat) : ℝ) / (q : ℝ))
      (((c₁ i + c₂ i) / q : Nat) : ℤ)
    have hself : Int.fract ((((c₁ i + c₂ i) % q : Nat) : ℝ) / (q : ℝ)) =
        (((c₁ i + c₂ i) % q : Nat) : ℝ) / (q : ℝ) :=
      Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hq_r.le,
        (div_lt_one hq_r).mpr (by exact_mod_cast Nat.mod_lt (c₁ i + c₂ i) hq_pos)⟩
    symm
    change Int.fract ((c₁ i : ℝ) / (q : ℝ) + (c₂ i : ℝ) / (q : ℝ)) =
        (((c₁ i + c₂ i) % q : Nat) : ℝ) / (q : ℝ)
    rw [hdiv, hfr, hself]
  neg_mem := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    have hq_pos : 0 < q := hq
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    refine Finset.mem_image.mpr ⟨fun i => (q - c i) % q,
      Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ?_⟩
    funext i
    have hclt : c i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i)
    by_cases hc0 : c i = 0
    · simp only [hc0, Nat.cast_zero, zero_div, neg_zero, Nat.sub_zero, Nat.mod_self, torusFract,
        Int.fract_zero]
    · have hmod : (q - c i) % q = q - c i := Nat.mod_eq_of_lt (by omega)
      have hdiv : -((c i : ℝ) / (q : ℝ)) =
          (((q - c i : Nat) : ℝ) / (q : ℝ)) + ((-1 : ℤ) : ℝ) := by
        have hnat : ((q - c i : Nat) : ℝ) = (q : ℝ) - (c i : ℝ) := by
          have hr : ((q - c i : Nat) : ℝ) + (c i : ℝ) = (q : ℝ) := by
            exact_mod_cast (by omega : q - c i + c i = q)
          exact eq_sub_of_add_eq hr
        rw [hnat, sub_div, div_self hq_r.ne', Int.cast_neg, Int.cast_one]; ring
      have hfr := Int.fract_add_intCast (((q - c i : Nat) : ℝ) / (q : ℝ)) (-1)
      have hself : Int.fract (((q - c i : Nat) : ℝ) / (q : ℝ)) =
          ((q - c i : Nat) : ℝ) / (q : ℝ) :=
        Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hq_r.le,
          (div_lt_one hq_r).mpr (by exact_mod_cast (by omega : q - c i < q))⟩
      symm
      change Int.fract (-((c i : ℝ) / (q : ℝ))) = (((q - c i) % q : Nat) : ℝ) / (q : ℝ)
      rw [hdiv, hfr, hself, hmod]

/-- Cardinality of `(q⁻¹ ℤ / ℤ)^n` is at most `q^n`. -/
theorem gridSubgroup_card_le (n q : Nat) (hq : 1 ≤ q) :
    (gridSubgroup n q hq).elems.card ≤ q ^ n := by
  refine le_trans Finset.card_image_le ?_
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, le_refl]

/-- Rounding `ξ ∈ ℝ^n` to the nearest point of `q⁻¹ ℤ^n`. -/
noncomputable def gridRound {n : Nat} (q : Nat) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (⌊(q : ℝ) * ξ i + 1 / 2⌋ : ℝ) / (q : ℝ)

/-- Every grid-rounded point has order dividing `q` modulo any subgroup `H`. -/
theorem gridRound_order_mem {n : Nat} (H : FiniteTorusSubgroup n) (q : Nat) (hq : 1 ≤ q)
    (ξ : Fin n → ℝ) :
    torusFract (fun i => (q : ℝ) * gridRound q ξ i) ∈ H.elems := by
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h0 : torusFract (fun i => (q : ℝ) * gridRound q ξ i) = fun _ => 0 := by
    funext i
    simp only [gridRound, torusFract]
    rw [mul_div_cancel₀ _ hq_ne]
    exact Int.fract_intCast _
  rw [h0]
  exact H.zero_mem

/-- Euclidean approximation error of `gridRound`: `‖ξ - gridRound q ξ‖₂ ≤ √n / (2 q)`. -/
theorem l2Norm_sub_gridRound_le {n : Nat} (q : Nat) (hq : 1 ≤ q) (ξ : Fin n → ℝ) :
    l2Norm (fun i => ξ i - gridRound q ξ i) ≤ Real.sqrt (n : ℝ) / (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcoord : ∀ i : Fin n, |ξ i - gridRound q ξ i| ≤ 1 / (2 * (q : ℝ)) := fun i => by
    have h1 : (⌊(q : ℝ) * ξ i + 1 / 2⌋ : ℝ) ≤ (q : ℝ) * ξ i + 1 / 2 := Int.floor_le _
    have h2 : (q : ℝ) * ξ i + 1 / 2 < (⌊(q : ℝ) * ξ i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have habs : |(q : ℝ) * ξ i - (⌊(q : ℝ) * ξ i + 1 / 2⌋ : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
    have heq : ξ i - gridRound q ξ i =
        ((q : ℝ) * ξ i - (⌊(q : ℝ) * ξ i + 1 / 2⌋ : ℝ)) / (q : ℝ) := by
      unfold gridRound; rw [sub_div, mul_div_cancel_left₀ _ hq_pos.ne']
    rw [heq, abs_div, abs_of_pos hq_pos, ← div_div, div_le_div_iff_of_pos_right hq_pos]
    exact habs
  have h2q_nn : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) := div_nonneg zero_le_one (mul_nonneg zero_le_two hq_pos.le)
  have hsq : l2NormSq (fun i => ξ i - gridRound q ξ i) ≤ (n : ℝ) * (1 / (2 * (q : ℝ))) ^ 2 := by
    unfold l2NormSq dotR
    calc ∑ i : Fin n, (ξ i - gridRound q ξ i) * (ξ i - gridRound q ξ i)
        ≤ ∑ _i : Fin n, (1 / (2 * (q : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq, ← sq_abs (ξ i - gridRound q ξ i)]
          exact sq_le_sq' (le_trans (neg_nonpos.mpr h2q_nn) (abs_nonneg _)) (hcoord i)
      _ = (n : ℝ) * (1 / (2 * (q : ℝ))) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq h2q_nn, mul_one_div] at hsqrt
  exact hsqrt

/-- Torus distance from `ξ` to `torusFract (gridRound q ξ)` is at most `√n / (2 q)`. -/
theorem torusDist_gridRound_le {n : Nat} (q : Nat) (hq : 1 ≤ q) (ξ : Fin n → ℝ) :
    torusDist ξ (torusFract (gridRound q ξ)) ≤ Real.sqrt (n : ℝ) / (2 * (q : ℝ)) := by
  rw [torusDist_torusFract_right]
  exact le_trans (torusNorm_le_l2Norm _) (l2Norm_sub_gridRound_le q hq ξ)

/-- Every point `ξ ∈ ℝ^n` is within `√n / (2 q)` of `(q⁻¹ ℤ / ℤ)^n`. -/
theorem exists_gridSubgroup_near {n : Nat} (q : Nat) (hq : 1 ≤ q) (ξ : Fin n → ℝ) :
    ∃ g ∈ (gridSubgroup n q hq).elems, torusDist ξ g ≤ Real.sqrt (n : ℝ) / (2 * (q : ℝ)) := by
  have hq_pos : 0 < q := hq
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let k : Fin n → ℤ := fun i => ⌊(q : ℝ) * ξ i + 1 / 2⌋
  have hmem : torusFract (gridRound q ξ) ∈ (gridSubgroup n q hq).elems := by
    refine Finset.mem_image.mpr ⟨fun i => (k i).emod q |>.toNat,
      Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
    · have h0 : 0 ≤ (k i).emod q := Int.emod_nonneg (k i) (by exact_mod_cast hq_pos.ne')
      have hlt : (k i).emod q < (q : ℤ) := Int.emod_lt_of_pos (k i) (by exact_mod_cast hq_pos)
      omega
    · funext i
      have h0 : 0 ≤ (k i).emod q := Int.emod_nonneg (k i) (by exact_mod_cast hq_pos.ne')
      have hlt : (k i).emod q < (q : ℤ) := Int.emod_lt_of_pos (k i) (by exact_mod_cast hq_pos)
      have hnat : ((k i).emod q).toNat = (k i).emod q := Int.toNat_of_nonneg h0
      have hdiv : gridRound q ξ i =
          ((((((k i).emod q).toNat : Nat) : ℝ) / (q : ℝ))) + (((k i / q : ℤ) : ℝ)) := by
        unfold gridRound
        have hr : (k i : ℝ) = (q : ℝ) * ((k i / q : ℤ) : ℝ) + ((((k i).emod q).toNat : Nat) : ℝ) := by
          have hdm2 : (q : ℤ) * (k i / q) + (k i).emod q = k i := Int.mul_ediv_add_emod (k i) q
          have hdmr : (k i : ℝ) = (q : ℝ) * ((k i / q : ℤ) : ℝ) + ((k i).emod q : ℝ) := by
            exact_mod_cast hdm2.symm
          have hnatr : ((((k i).emod q).toNat : Nat) : ℝ) = ((k i).emod q : ℝ) := by
            exact_mod_cast hnat
          rw [hnatr]; exact hdmr
        change (k i : ℝ) / (q : ℝ) = _
        rw [hr, add_div, mul_div_cancel_left₀ _ hq_r.ne', add_comm]
      have hfr := Int.fract_add_intCast (((((k i).emod q).toNat : Nat) : ℝ) / (q : ℝ)) (k i / q)
      have hself : Int.fract (((((k i).emod q).toNat : Nat) : ℝ) / (q : ℝ)) =
          ((((k i).emod q).toNat : Nat) : ℝ) / (q : ℝ) :=
        Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hq_r.le,
          (div_lt_one hq_r).mpr (by exact_mod_cast (by omega : ((k i).emod q).toNat < q))⟩
      exact (Eq.trans (congrArg Int.fract hdiv) (hfr.trans hself)).symm
  exact ⟨torusFract (gridRound q ξ), hmem, torusDist_gridRound_le q hq ξ⟩

private theorem gsVec_extend_lt {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) :
    ∀ (i : Nat) (hi : i < d),
      gsVec (fun j : Fin (d + 1) => if hj : j.1 < d then v ⟨j.1, hj⟩ else x)
        i (Nat.lt_succ_of_lt hi) = gsVec v i hi := by
  let v' : Fin (d + 1) → Fin n → ℝ := fun j => if hj : j.1 < d then v ⟨j.1, hj⟩ else x
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      funext k
      conv_lhs => unfold gsVec
      conv_rhs => unfold gsVec
      simp only [dite_eq_left_of_eq_true (eq_true hi)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := ih j.1 j.2 (Nat.lt_trans j.2 hi)
      rw [hj]

private theorem gsVec_extend_last {n d : Nat} (v : Fin d → Fin n → ℝ) (x : Fin n → ℝ) :
    gsVec (fun j : Fin (d + 1) => if hj : j.1 < d then v ⟨j.1, hj⟩ else x)
      d (Nat.lt_succ_self d) = perpGS v x := by
  funext k
  conv_lhs => unfold gsVec
  unfold perpGS projGS
  simp only [Nat.lt_irrefl, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := gsVec_extend_lt v x j.1 j.2
  rw [hj]

private theorem finset_prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- **Subgroup Volume Lower Bound:**
If `H ≤ 𝕋^n` contains `d` torus elements whose short lifts `w₀, ..., w_{d-1}` satisfy
`‖w_i‖₂ ≤ ρ` and positive Gram–Schmidt residuals, then `1 ≤ |H| · ρ^d`. -/
theorem subgroup_vol_bound {n d : Nat} (H : FiniteTorusSubgroup n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (w : Fin d → Fin n → ℝ)
    (hw_mem : ∀ i : Fin d, torusFract (w i) ∈ H.elems)
    (hw_norm : ∀ i : Fin d, l2Norm (w i) ≤ ρ)
    (hw_gs : ∀ i : Fin d, 0 < l2NormSq (gsVec w i.1 i.2)) :
    (1 : ℝ) ≤ (H.elems.card : ℝ) * ρ ^ d := by
  have hrec : ∀ k : Nat, ∀ hkd : k ≤ d,
      ∃ (G : FiniteTorusSubgroup n) (s : Fin k → Nat) (c : ∀ i : Fin k, Fin i.1 → ℤ),
        G.elems ⊆ H.elems ∧
        G.elems.card = ∏ i : Fin k, s i ∧
        (∀ i : Fin k, 1 ≤ s i) ∧
        (∀ x ∈ G.elems, ∃ a : Fin k → ℤ,
          x = torusFract (fun m => ∑ i : Fin k, (a i : ℝ) * w ⟨i.1, by omega⟩ m)) ∧
        (∀ i : Fin k,
          torusFract (fun m => (s i : ℝ) * w ⟨i.1, by omega⟩ m) =
            torusFract (fun m => ∑ j : Fin i.1, (c i j : ℝ) * w ⟨j.1, by omega⟩ m)) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨trivialSubgroup n, Fin.elim0, fun i => i.elim0, ?_, ?_,
          fun i => i.elim0, ?_, fun i => i.elim0⟩
        · intro x hx
          simp only [trivialSubgroup, Finset.mem_singleton] at hx
          subst hx; exact H.zero_mem
        · simp [trivialSubgroup]
        · intro x hx
          simp only [trivialSubgroup, Finset.mem_singleton] at hx
          subst hx; refine ⟨Fin.elim0, ?_⟩
          exact torusFract_zero.symm
    | succ k ih =>
        intro hkd
        rcases ih (Nat.le_of_succ_le hkd) with ⟨G, s, c, hGH, hcardG, hs1, hrepG, hrelG⟩
        let wk := w ⟨k, hkd⟩
        let f : Fin (H.elems.card + 1) → H.elems := fun j =>
          ⟨torusFract (fun m => (j.1 : ℝ) * torusFract wk m), by
            have hz := H.zsmul_mem (j.1 : ℤ) (hw_mem ⟨k, hkd⟩)
            simpa only [Int.cast_natCast, torusFract_int_mul] using hz⟩
        have hf_lt : Fintype.card H.elems < Fintype.card (Fin (H.elems.card + 1)) := by
          simp only [Fintype.card_coe, Fintype.card_fin, Nat.lt_succ_self]
        rcases Fintype.exists_ne_map_eq_of_card_lt f hf_lt with ⟨j₁, j₂, hj_ne, hj_eq⟩
        have hj_val : j₁.1 ≠ j₂.1 := fun h => hj_ne (Fin.ext h)
        have hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * torusFract wk i) ∈ G.elems := by
          have heq_t : ∀ a b : Nat, a < b →
              torusFract (fun m => (a : ℝ) * torusFract wk m) =
              torusFract (fun m => (b : ℝ) * torusFract wk m) →
              1 ≤ b - a ∧ torusFract (fun i => ((b - a : Nat) : ℝ) * torusFract wk i) ∈ G.elems := by
            intro a b hab heq
            refine ⟨Nat.sub_pos_of_lt hab, ?_⟩
            have h0 : torusFract (fun i => ((b - a : Nat) : ℝ) * torusFract wk i) = fun _ => 0 := by
              rw [← torusFract_zero (n := n)]
              apply (torusFract_eq_iff _ _).mpr
              intro i
              rcases (torusFract_eq_iff _ _).mp heq.symm i with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have hr : ((b - a : Nat) : ℝ) + (a : ℝ) = (b : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hab.le
              rw [eq_sub_of_add_eq hr]; linarith only [hq]
            rw [h0]; exact G.zero_mem
          rcases lt_or_gt_of_ne hj_val with h12 | h21
          · exact ⟨j₂.1 - j₁.1, heq_t j₁.1 j₂.1 h12 (congrArg Subtype.val hj_eq)⟩
          · exact ⟨j₁.1 - j₂.1, heq_t j₂.1 j₁.1 h21 (congrArg Subtype.val hj_eq).symm⟩
        let sk := modOrder G (torusFract wk) hfin
        let G' := insertFiniteOrder G (torusFract wk) hfin
        have hsk_mem' : torusFract (fun m => (sk : ℝ) * wk m) ∈ G.elems := by
          have hm := modOrder_mem G (torusFract wk) hfin
          have hz : torusFract (fun i => (sk : ℝ) * torusFract wk i) =
              torusFract (fun i => (sk : ℝ) * wk i) := by
            simpa only [Int.cast_natCast] using torusFract_int_mul (sk : ℤ) wk
          rwa [← hz]
        rcases hrepG _ hsk_mem' with ⟨ck, hck⟩
        let s' : Fin (k + 1) → Nat := Fin.snoc s sk
        let c' : ∀ i : Fin (k + 1), Fin i.1 → ℤ := fun i =>
          if hi : i.1 < k then c ⟨i.1, hi⟩
          else fun j => ck ⟨j.1, by have := i.2; have := j.2; omega⟩
        refine ⟨G', s', c', ?_, ?_, ?_, ?_, ?_⟩
        · have hwk_mem : torusFract (torusFract wk) ∈ H.elems := by
            rw [torusFract_eq_self (torusFract_mem_Ico wk)]
            exact hw_mem ⟨k, hkd⟩
          exact insertFiniteOrder_subset_of_mem G H (torusFract wk) hfin hGH hwk_mem
        · rw [insertFiniteOrder_card, hcardG, Fin.prod_univ_castSucc]
          have hs_eq : (∏ i : Fin k, s' i.castSucc) = ∏ i : Fin k, s i :=
            Finset.prod_congr rfl fun i _ => Fin.snoc_castSucc _ _ i
          rw [hs_eq, show s' (Fin.last k) = sk from Fin.snoc_last _ _, mul_comm]
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · dsimp [s']; rw [Fin.snoc_last]; exact modOrder_pos _ _ _
          · intro j; dsimp [s']; rw [Fin.snoc_castSucc]; exact hs1 j
        · intro x hx
          rcases Finset.mem_biUnion.mp (show x ∈ (Finset.range sk).biUnion _ from hx) with
            ⟨r, hr, hrx⟩
          rcases Finset.mem_image.mp hrx with ⟨g, hg, rfl⟩
          rcases hrepG g hg with ⟨ag, rfl⟩
          refine ⟨Fin.snoc ag (r : ℤ), ?_⟩
          have heq1 : torusFract (fun i =>
              torusFract (fun m => ∑ j : Fin k, (ag j : ℝ) * w ⟨j.1, by omega⟩ m) i +
                (r : ℝ) * torusFract wk i) =
              torusFract (fun m =>
                (∑ j : Fin k, (ag j : ℝ) * w ⟨j.1, by omega⟩ m) + (r : ℝ) * wk m) :=
            (torusFract_eq_iff _ _).mpr fun m =>
              ⟨-(⌊∑ j : Fin k, (ag j : ℝ) * w ⟨j.1, by omega⟩ m⌋ + (r : ℤ) * ⌊wk m⌋), by
                simp only [torusFract, Int.fract]; push_cast; ring⟩
          rw [heq1]
          congr 1; funext m
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Int.cast_natCast]
          rfl
        · intro i
          by_cases hi : i.1 < k
          · have heq := hrelG ⟨i.1, hi⟩
            have hs_i : s' i = s ⟨i.1, hi⟩ :=
              (congrArg s' (Fin.ext rfl : i = Fin.castSucc ⟨i.1, hi⟩)).trans
                (Fin.snoc_castSucc _ _ _)
            rw [hs_i]
            refine Eq.trans heq (congrArg torusFract (funext fun m =>
              Finset.sum_congr rfl fun j _ => ?_))
            simp only [c', dite_eq_left_of_eq_true (eq_true hi)]
          · have hik : i.1 = k := by have := i.2; omega
            have hi_eq : i = Fin.last k := Fin.ext hik
            rw [hi_eq]
            have hs_last : s' (Fin.last k) = sk := by dsimp [s']; rw [Fin.snoc_last]
            simp only [hs_last, Fin.val_last, wk] at hck ⊢
            rw [hck]
            refine congrArg torusFract (funext fun m => Finset.sum_congr rfl fun j _ => ?_)
            simp only [c', Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
  rcases hrec d le_rfl with ⟨G, s, c, hGH, hcardG, hs1, _, hrelG⟩
  let zR : Fin d → Fin n → ℝ := fun i m =>
    (s i : ℝ) * w i m - ∑ j : Fin i.1, (c i j : ℝ) * w ⟨j.1, lt_trans j.2 i.2⟩ m
  have hz_int : ∀ i : Fin d, ∀ m : Fin n, zR i m = (⌊zR i m⌋ : ℝ) := by
    intro i m
    have htf : torusFract (zR i) = fun _ => 0 := by
      have heq := hrelG i
      rw [← torusFract_zero (n := n)]
      apply (torusFract_eq_iff _ _).mpr
      intro k
      rcases (torusFract_eq_iff _ _).mp heq k with ⟨q, hq⟩
      exact ⟨q, by simpa only [zR, sub_eq_add_neg, neg_zero, add_zero] using hq⟩
    have h0 := congrFun htf m
    simp only [torusFract, Int.fract] at h0
    exact eq_of_sub_eq_zero h0
  let zInt : Fin d → Fin n → ℤ := fun i m => ⌊zR i m⌋
  let W : Matrix (Fin d) (Fin n) ℝ := Matrix.of w
  let Z : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i m => (zInt i m : ℝ)
  let T : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
    if hj : j.1 < i.1 then -(c i ⟨j.1, hj⟩ : ℝ)
    else if j = i then (s i : ℝ) else 0
  have hTW : Z = T * W := by
    ext i m
    have hzi : (zInt i m : ℝ) = (s i : ℝ) * w i m -
        ∑ j : Fin i.1, (c i j : ℝ) * w ⟨j.1, lt_trans j.2 i.2⟩ m := (hz_int i m).symm
    simp only [Z, T, W, Matrix.of_apply, Matrix.mul_apply, hzi]
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin d)).erase i \
        Finset.univ.filter (fun j : Fin d => j.1 < i.1),
        (if hj : j.1 < i.1 then -(c i ⟨j.1, hj⟩ : ℝ) else if j = i then (s i : ℝ) else 0) * w j m = 0 := by
      intro j hj
      have hj1 := Finset.mem_sdiff.mp hj
      have hnlt : ¬ j.1 < i.1 := fun h => hj1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : j ≠ i := (Finset.mem_erase.mp hj1.1).1
      simp only [hnlt, ↓reduceDIte, hne, ↓reduceIte, zero_mul]
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i)]
    have hsub : Finset.univ.filter (fun j : Fin d => j.1 < i.1) ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => Nat.lt_irrefl i.1
        (by simpa only [h] using (Finset.mem_filter.mp hj).2), Finset.mem_univ _⟩
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero, zero_add]
    simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rw [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    let emb : Fin i.1 ↪ Fin d := ⟨Fin.castLE i.2.le, Fin.castLE_injective i.2.le⟩
    have hfilt : Finset.univ.filter (fun j : Fin d => j.1 < i.1) =
        (Finset.univ : Finset (Fin i.1)).image emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [emb, Function.Embedding.coeFn_mk]
    have hlt : (Fin.castLE i.2.le j).1 < i.1 := j.2
    rw [dite_eq_left_of_eq_true (eq_true hlt), neg_mul]
    rfl
  have hTdet : T.det = ∏ i : Fin d, (s i : ℝ) := by
    rw [det_lowerTriangular T (fun i j hij => by
      have hnlt : ¬ j.1 < i.1 := Nat.not_lt.mpr hij.le
      have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hij
      dsimp only [T, Matrix.of_apply]
      rw [dite_eq_right_of_eq_false (eq_false hnlt),
        ite_eq_right_iff.mpr (fun h => False.elim (hne h))])]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [T, Matrix.of_apply, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have hgramZ_eq : gramMat (fun i m => (zInt i m : ℝ)) = T * gramMat w * T.transpose := by
    have h1 : gramMat (fun i m => (zInt i m : ℝ)) = Z * Z.transpose := by
      ext i j; simp only [gramMat, Z, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotR]
    have h2 : gramMat w = W * W.transpose := by
      ext i j; simp only [gramMat, W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotR]
    rw [h1, hTW, Matrix.transpose_mul, h2]
    simp only [Matrix.mul_assoc]
  have hdetZ_eq : (gramMat (fun i m => (zInt i m : ℝ))).det = T.det ^ 2 * (gramMat w).det := by
    rw [hgramZ_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq, mul_right_comm]
  have hdetZ_pos : 0 < (gramMat (fun i m => (zInt i m : ℝ))).det := by
    rw [hdetZ_eq]
    have hTpos : 0 < T.det := by
      rw [hTdet]
      exact Finset.prod_pos fun i _ => by exact_mod_cast hs1 i
    have hWpos : 0 < (gramMat w).det := by
      rw [gramDet_eq_prod_gsVec]
      exact Finset.prod_pos fun i _ => hw_gs i
    exact mul_pos (pow_pos hTpos 2) hWpos
  let GInt : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => ∑ m : Fin n, zInt i m * zInt j m
  have hGInt_eq : gramMat (fun i m => (zInt i m : ℝ)) =
      (Int.castRingHom ℝ).mapMatrix GInt := by
    ext i j; simp only [GInt, gramMat, dotR, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
  have hdetZ_ge1 : (1 : ℝ) ≤ (gramMat (fun i m => (zInt i m : ℝ))).det := by
    rw [hGInt_eq, ← RingHom.map_det] at hdetZ_pos ⊢
    change 0 < (GInt.det : ℝ) at hdetZ_pos
    have hpos_int : (0 : ℤ) < GInt.det := by exact_mod_cast hdetZ_pos
    simpa only [eq_intCast, Int.cast_one] using
      (by exact_mod_cast (by omega : (1 : ℤ) ≤ GInt.det) : (1 : ℝ) ≤ (GInt.det : ℝ))
  have hWdet_le : (gramMat w).det ≤ (ρ ^ d) ^ 2 := by
    rw [gramDet_eq_prod_gsVec]
    calc ∏ i : Fin d, l2NormSq (gsVec w i.1 i.2)
        ≤ ∏ i : Fin d, l2NormSq (w i) :=
          finset_prod_le_prod_nn Finset.univ _ _ (fun i _ => l2NormSq_nonneg _)
            (fun i _ => l2NormSq_gsVec_le w i.1 i.2)
      _ ≤ ∏ _i : Fin d, ρ ^ 2 := by
          refine finset_prod_le_prod_nn Finset.univ _ _ (fun i _ => l2NormSq_nonneg _) fun i _ => ?_
          rw [← l2Norm_sq (w i)]
          exact sq_le_sq' (le_trans (neg_nonpos.mpr hρ) (l2Norm_nonneg _)) (hw_norm i)
      _ = (ρ ^ d) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 d, pow_mul]
  have hT_le : T.det ≤ (H.elems.card : ℝ) := by
    rw [hTdet]
    have hcast : (∏ i : Fin d, (s i : ℝ)) = ((G.elems.card : Nat) : ℝ) := by
      rw [hcardG]; push_cast; rfl
    rw [hcast]
    exact_mod_cast Finset.card_le_card hGH
  have hT_nn : 0 ≤ T.det := by
    rw [hTdet]; exact Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hsq_le : (1 : ℝ) ^ 2 ≤ ((H.elems.card : ℝ) * ρ ^ d) ^ 2 := by
    calc (1 : ℝ) ^ 2
        ≤ (gramMat (fun i m => (zInt i m : ℝ))).det := by rw [one_pow]; exact hdetZ_ge1
      _ = T.det ^ 2 * (gramMat w).det := hdetZ_eq
      _ ≤ (H.elems.card : ℝ) ^ 2 * (ρ ^ d) ^ 2 :=
          mul_le_mul (sq_le_sq' (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) hT_nn) hT_le) hWdet_le
            (by rw [gramDet_eq_prod_gsVec]; exact Finset.prod_nonneg fun i _ => l2NormSq_nonneg _)
            (sq_nonneg _)
      _ = ((H.elems.card : ℝ) * ρ ^ d) ^ 2 := (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ zero_le_one (mul_nonneg (Nat.cast_nonneg H.elems.card) (pow_nonneg hρ d))).mp hsq_le

/-- Inductive invariant state maintained across finite-order insertions and short-lift
promotions in **JLY '26 Lemma 4.2.3**. -/
structure PromotedSubgroup (n : Nat) (ρ : ℝ) (N : Nat) where
  -- Current finite subgroup `H ≤ 𝕋^n`.
  H : FiniteTorusSubgroup n
  -- Number of promoted linearly independent short lifts.
  d : Nat
  -- Promoted short lifts `w₀, ..., w_{d-1} ∈ ℝ^n`.
  w : Fin d → (Fin n → ℝ)
  -- Non-promotion index product `B`.
  B : Nat
  -- Positivity `1 ≤ B`.
  B_pos : 1 ≤ B
  -- Subgroup cardinality bound `|H| ≤ B · N^d`.
  card_le : H.elems.card ≤ B * N ^ d
  -- Each promoted lift projects into `H`.
  w_mem : ∀ i : Fin d, torusFract (w i) ∈ H.elems
  -- Each `N`-th root `w_i / N` lies in `H`.
  w_div_mem : ∀ i : Fin d, torusFract (fun m => w i m / (N : ℝ)) ∈ H.elems
  -- Shortness invariant `‖w_i‖₂ ≤ ρ`.
  w_norm : ∀ i : Fin d, l2Norm (w i) ≤ ρ
  -- Gram–Schmidt orthogonal components stay strictly nonzero.
  w_gs_pos : ∀ i : Fin d, 0 < l2NormSq (gsVec w i.1 i.2)
  -- Completion invariant: every short lift `‖x‖₂ ≤ ρ` of `H` lies in `span(w)`.
  complete : ∀ x : Fin n → ℝ, torusFract x ∈ H.elems → l2Norm x ≤ ρ → l2NormSq (perpGS w x) = 0

/-- Initial promoted state `({0}, d = 0, B = 1)`. -/
def PromotedSubgroup.init (n : Nat) (ρ : ℝ) (hρ : ρ < 1 / 100) (N : Nat) :
    PromotedSubgroup n ρ N where
  H := trivialSubgroup n
  d := 0
  w := Fin.elim0
  B := 1
  B_pos := le_rfl
  card_le := by simp [trivialSubgroup]
  w_mem := fun i => i.elim0
  w_div_mem := fun i => i.elim0
  w_norm := fun i => i.elim0
  w_gs_pos := fun i => i.elim0
  complete := fun x hx hnorm => by
    have h0 : torusFract x = torusFract (fun _ => 0) := by
      simp only [trivialSubgroup, Finset.mem_singleton] at hx
      rw [hx, torusFract_zero]
    have hx0 : x = torusLift (fun _ => 0) :=
      eq_torusLift_of_l2Norm_lt_half h0 (lt_of_le_of_lt hnorm (by linarith only [hρ]))
    have hzero : x = fun _ => 0 := by
      rw [hx0]; funext i; simp only [torusLift, zero_add, floor_half, Int.cast_zero, sub_zero]
    rw [hzero]
    unfold perpGS projGS l2NormSq dotR
    simp only [Finset.sum_const_zero, zero_div, zero_mul, sub_zero, mul_zero]

private noncomputable def promoteLoop {n : Nat} {ρ : ℝ} {N : Nat} (hN : 2 ≤ N)
    (H : FiniteTorusSubgroup n) (d : Nat) (w : Fin d → (Fin n → ℝ)) (B : Nat)
    (hB : 1 ≤ B) (hcard : H.elems.card ≤ B * N ^ d)
    (hw_mem : ∀ i : Fin d, torusFract (w i) ∈ H.elems)
    (hw_div : ∀ i : Fin d, torusFract (fun m => w i m / (N : ℝ)) ∈ H.elems)
    (hw_norm : ∀ i : Fin d, l2Norm (w i) ≤ ρ)
    (hw_gs : ∀ i : Fin d, 0 < l2NormSq (gsVec w i.1 i.2)) :
    PromotedSubgroup n ρ N := by
  classical
  have hd_le : d ≤ n := gsVec_bessel_dim_le w hw_gs
  by_cases hdone : ∀ x : Fin n → ℝ, torusFract x ∈ H.elems → l2Norm x ≤ ρ →
      l2NormSq (perpGS w x) = 0
  · exact {
      H := H
      d := d
      w := w
      B := B
      B_pos := hB
      card_le := hcard
      w_mem := hw_mem
      w_div_mem := hw_div
      w_norm := hw_norm
      w_gs_pos := hw_gs
      complete := hdone
    }
  · push Not at hdone
    let w₀ : Fin n → ℝ := Classical.choose hdone
    have hw₀_spec := Classical.choose_spec hdone
    have hw₀_mem : torusFract w₀ ∈ H.elems := hw₀_spec.1
    have hw₀_norm : l2Norm w₀ ≤ ρ := hw₀_spec.2.1
    have hw₀_pos : 0 < l2NormSq (perpGS w w₀) :=
      lt_of_le_of_ne (l2NormSq_nonneg _) (Ne.symm hw₀_spec.2.2)
    let p : Fin n → ℝ := fun m => w₀ m / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems := by
      refine ⟨N, by omega, ?_⟩
      have heq : (fun i => (N : ℝ) * p i) = w₀ := funext fun i => mul_div_cancel₀ _ hN_pos.ne'
      rw [heq]; exact hw₀_mem
    let H' := insertFiniteOrder H p hfin
    let w' : Fin (d + 1) → (Fin n → ℝ) := fun j => if hj : j.1 < d then w ⟨j.1, hj⟩ else w₀
    have hw'_gs : ∀ i : Fin (d + 1), 0 < l2NormSq (gsVec w' i.1 i.2) := fun i => by
      refine Fin.lastCases ?_ ?_ i
      · change 0 < l2NormSq (gsVec w' d _)
        rw [gsVec_extend_last w w₀]; exact hw₀_pos
      · intro j
        change 0 < l2NormSq (gsVec w' j.1 _)
        rw [gsVec_extend_lt w w₀ j.1 j.2]; exact hw_gs j
    have hd'_le : d + 1 ≤ n := gsVec_bessel_dim_le w' hw'_gs
    have hcard' : H'.elems.card ≤ B * N ^ (d + 1) := by
      rw [insertFiniteOrder_card]
      have hm_le : modOrder H p hfin ≤ N := by
        refine modOrder_le H p hfin (by omega) ?_
        have heq : (fun i => (N : ℝ) * p i) = w₀ := funext fun i => mul_div_cancel₀ _ hN_pos.ne'
        rw [heq]; exact hw₀_mem
      calc modOrder H p hfin * H.elems.card
          ≤ N * (B * N ^ d) := Nat.mul_le_mul hm_le hcard
        _ = B * N ^ (d + 1) := by rw [pow_succ', mul_left_comm]
    have hw'_mem : ∀ i : Fin (d + 1), torusFract (w' i) ∈ H'.elems := fun i => by
      dsimp [w']; split_ifs with hi
      · exact insertFiniteOrder_subset H p hfin (hw_mem ⟨i.1, hi⟩)
      · exact insertFiniteOrder_subset H p hfin hw₀_mem
    have hw'_div : ∀ i : Fin (d + 1), torusFract (fun m => w' i m / (N : ℝ)) ∈ H'.elems := fun i => by
      dsimp [w']; split_ifs with hi
      · exact insertFiniteOrder_subset H p hfin (hw_div ⟨i.1, hi⟩)
      · exact mem_insertFiniteOrder H p hfin
    have hw'_norm : ∀ i : Fin (d + 1), l2Norm (w' i) ≤ ρ := fun i => by
      dsimp [w']; split_ifs with hi
      · exact hw_norm ⟨i.1, hi⟩
      · exact hw₀_norm
    exact promoteLoop hN H' (d + 1) w' B hB hcard' hw'_mem hw'_div hw'_norm hw'_gs
termination_by n - d

/-- **JLY '26 Lemma 4.2.3 (Insertion + Promotion Step & Invariants, `jly26_promotion_volume_and_dist`):**
Adjoining a point `p` of finite order modulo `S.H` and saturating short-lift promotion:
1. grows the non-promotion index product `B` by `modOrder S.H p` and keeps `|S'.H| ≤ B'^4`
   whenever `0 < ρ < 1 / 100` and `2 ≤ N` satisfies `(N : ℝ)^4 · ρ^3 ≤ 1`;
2. enforces the linear-growth distance bound
   `dist_{𝕋^n}(m • p', S'.H) ≥ |m| · (dist_{𝕋^n}(p', S'.H) - n ρ / (2 N))`
   whenever `|m| · dist_{𝕋^n}(p', S'.H) ≤ ρ / 2`. -/
noncomputable def PromotedSubgroup.insertPoint {n : Nat} {ρ : ℝ} {N : Nat} (hN : 2 ≤ N)
    (S : PromotedSubgroup n ρ N) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ S.H.elems) :
    PromotedSubgroup n ρ N :=
  let H₁ := insertFiniteOrder S.H p hfin
  let B₁ := S.B * modOrder S.H p hfin
  have hsub : S.H.elems ⊆ H₁.elems := insertFiniteOrder_subset S.H p hfin
  have hB₁ : 1 ≤ B₁ := Nat.mul_pos S.B_pos (modOrder_pos S.H p hfin)
  have hcard₁ : H₁.elems.card ≤ B₁ * N ^ S.d := by
    rw [insertFiniteOrder_card]
    calc modOrder S.H p hfin * S.H.elems.card
        ≤ modOrder S.H p hfin * (S.B * N ^ S.d) :=
          Nat.mul_le_mul_left _ S.card_le
      _ = B₁ * N ^ S.d := by dsimp [B₁]; rw [← mul_assoc, mul_comm (modOrder S.H p hfin) S.B]
  promoteLoop hN H₁ S.d S.w B₁ hB₁ hcard₁
    (fun i => hsub (S.w_mem i)) (fun i => hsub (S.w_div_mem i)) S.w_norm S.w_gs_pos

/-- Cardinality bound `|S.H| ≤ S.B^4` for any promoted subgroup `S` when `N^4 · ρ^3 ≤ 1`. -/
theorem PromotedSubgroup.card_le_pow4 {n : Nat} {ρ : ℝ} {N : Nat}
    (hρ : 0 < ρ) (hNρ : (N : ℝ) ^ 4 * ρ ^ 3 ≤ 1) (S : PromotedSubgroup n ρ N) :
    S.H.elems.card ≤ S.B ^ 4 := by
  have hvol : (1 : ℝ) ≤ (S.H.elems.card : ℝ) * ρ ^ S.d :=
    subgroup_vol_bound S.H ρ hρ.le S.w S.w_mem S.w_norm S.w_gs_pos
  have hpowN : (N : ℝ) ^ (4 * S.d) * (ρ ^ S.d) ^ 3 ≤ 1 := by
    rw [pow_mul (N : ℝ) 4 S.d, ← pow_mul ρ S.d 3, mul_comm S.d 3, pow_mul ρ 3 S.d, ← mul_pow]
    exact (pow_le_one₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) 4) (pow_nonneg hρ.le 3)) hNρ)
  have hρ_pos_d : 0 < (ρ ^ S.d) ^ 3 := pow_pos (pow_pos hρ S.d) 3
  have hN4_le : ((N : ℝ) ^ S.d) ^ 4 ≤ (S.H.elems.card : ℝ) ^ 3 := by
    have hmul : ((N : ℝ) ^ S.d) ^ 4 * (ρ ^ S.d) ^ 3 ≤ (S.H.elems.card : ℝ) ^ 3 * (ρ ^ S.d) ^ 3 := by
      rw [← pow_mul, mul_comm S.d 4]
      refine le_trans hpowN ?_
      rw [← one_pow 3, ← mul_pow]
      exact pow_le_pow_left₀ zero_le_one hvol 3
    exact le_of_mul_le_mul_right hmul hρ_pos_d
  have hcard_r : (S.H.elems.card : ℝ) ≤ (S.B : ℝ) * (N : ℝ) ^ S.d := by
    exact_mod_cast S.card_le
  have h4 : (S.H.elems.card : ℝ) ^ 4 ≤ (S.B : ℝ) ^ 4 * (S.H.elems.card : ℝ) ^ 3 := by
    calc (S.H.elems.card : ℝ) ^ 4
        ≤ ((S.B : ℝ) * (N : ℝ) ^ S.d) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r 4
      _ = (S.B : ℝ) ^ 4 * ((N : ℝ) ^ S.d) ^ 4 := mul_pow _ _ 4
      _ ≤ (S.B : ℝ) ^ 4 * (S.H.elems.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hN4_le (pow_nonneg (Nat.cast_nonneg _) 4)
  have hpos3 : (0 : ℝ) < (S.H.elems.card : ℝ) ^ 3 := by
    have h1 : 1 ≤ S.H.elems.card := Finset.Nonempty.card_pos ⟨_, S.H.zero_mem⟩
    exact_mod_cast pow_pos h1 3
  have hle_r : (S.H.elems.card : ℝ) ≤ (S.B : ℝ) ^ 4 :=
    le_of_mul_le_mul_right (by rw [← pow_succ']; exact h4) hpos3
  exact_mod_cast hle_r

/-- Distance comparison `(4.4)` between `dist_{𝕋^n}(x, S.H)` and `dist(torusLift x, span(S.w))`. -/
theorem PromotedSubgroup.dist_near_origin_iff {n : Nat} {ρ : ℝ} {N : Nat}
    (hρ : 0 < ρ) (_hρ_lt : ρ < 1 / 100) (hN : 2 ≤ N)
    (S : PromotedSubgroup n ρ N) {x : Fin n → ℝ} (hx : torusNorm x ≤ ρ / 2) :
    (∀ h ∈ S.H.elems, l2Norm (perpGS S.w (torusLift x)) ≤ torusDist x h) ∧
    (∃ h ∈ S.H.elems, torusDist x h ≤
      l2Norm (perpGS S.w (torusLift x)) + (n : ℝ) * ρ / (2 * (N : ℝ))) := by
  have hd_le : S.d ≤ n := gsVec_bessel_dim_le S.w S.w_gs_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  constructor
  · intro h hh
    by_cases hbest : torusDist x h ≤ ρ / 2
    · let e := torusLift (fun m => torusLift x m - h m)
      have he_norm : l2Norm e = torusDist x h := by
        rw [l2Norm_torusLift]
        unfold torusDist
        have hk : (fun m => torusLift x m - h m) =
            fun m => (x m - h m) + ((-⌊x m + 1 / 2⌋ : ℤ) : ℝ) := funext fun m => by
          simp only [torusLift, Int.cast_neg]; ring
        rw [hk, torusNorm_add_int]
      have htf : torusFract (fun m => torusLift x m - e m) = h := by
        have hk : (fun m => torusLift x m - e m) =
            fun m => h m + ((⌊torusLift x m - h m + 1 / 2⌋ : ℤ) : ℝ) := funext fun m => by
          simp only [e, torusLift]; ring
        rw [hk, torusFract_add_int]
        exact torusFract_eq_self (S.H.in_unit h hh)
      let w₀ : Fin n → ℝ := fun m => torusLift x m - e m
      have hw₀_norm : l2Norm w₀ ≤ ρ := by
        have htri := l2Norm_add_le (torusLift x) (fun m => -e m)
        have hneg : l2Norm (fun m => -e m) = l2Norm e := by
          simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using l2Norm_smul (-1) e
        have heq : w₀ = fun m => torusLift x m + (-e m) := funext fun m => sub_eq_add_neg _ _
        rw [heq]
        linarith only [l2Norm_torusLift x, htri, hneg, he_norm, hx, hbest]
      have hw₀_perp0 : l2NormSq (perpGS S.w w₀) = 0 :=
        S.complete w₀ (by rw [htf]; exact hh) hw₀_norm
      have hw₀_vec0 : ∀ m, perpGS S.w w₀ m = 0 := fun m => by
        have hle := abs_le_l2Norm (perpGS S.w w₀) m
        have hln : l2Norm (perpGS S.w w₀) = 0 := by simp only [l2Norm, hw₀_perp0, Real.sqrt_zero]
        rw [hln] at hle; exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      have hw₀_span : w₀ = projGS S.w w₀ := funext fun m => by
        have := hw₀_vec0 m; unfold perpGS at this; exact eq_of_sub_eq_zero this
      rcases exists_projGS_coeffs S.w w₀ with ⟨t, ht⟩
      have he_eq : (fun m => torusLift x m - ∑ i : Fin S.d, t i * S.w i m) = e := funext fun m => by
        rw [← ht m, ← congrFun hw₀_span m]; simp only [w₀, sub_sub_cancel]
      have hperp_le := l2Norm_perpGS_le S.w (torusLift x) t
      rw [he_eq, he_norm] at hperp_le
      exact hperp_le
    · push Not at hbest
      have h0 : l2Norm (perpGS S.w (torusLift x)) ≤ l2Norm (torusLift x) := by
        have hle := l2Norm_perpGS_le S.w (torusLift x) 0
        simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] using hle
      rw [l2Norm_torusLift] at h0
      exact le_trans h0 (le_trans hx hbest.le)
  · rcases exists_projGS_coeffs S.w (torusLift x) with ⟨t, ht⟩
    let k : Fin S.d → ℤ := fun i => ⌊(N : ℝ) * t i + 1 / 2⌋
    let hraw : Fin n → ℝ := fun m => ∑ i : Fin S.d, (k i : ℝ) * (S.w i m / (N : ℝ))
    let h := torusFract hraw
    have hh : h ∈ S.H.elems := by
      have hsum : ∀ (s : Finset (Fin S.d)),
          torusFract (fun m => ∑ i ∈ s, (k i : ℝ) * (S.w i m / (N : ℝ))) ∈ S.H.elems := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
            simpa only [Finset.sum_empty, torusFract_zero] using S.H.zero_mem
        | insert a s ha ih =>
            have hmem_a : torusFract (fun m => (k a : ℝ) * (S.w a m / (N : ℝ))) ∈ S.H.elems := by
              have hz := S.H.zsmul_mem (k a) (S.w_div_mem a)
              rwa [torusFract_int_mul] at hz
            have heq : torusFract (fun m => ∑ i ∈ insert a s, (k i : ℝ) * (S.w i m / (N : ℝ))) =
                torusFract (fun m =>
                  torusFract (fun l => (k a : ℝ) * (S.w a l / (N : ℝ))) m +
                  torusFract (fun l => ∑ i ∈ s, (k i : ℝ) * (S.w i l / (N : ℝ))) m) := by
              rw [torusFract_add_torusFract]
              exact congrArg torusFract (funext fun m => Finset.sum_insert ha)
            rw [heq]
            exact S.H.add_mem _ hmem_a _ ih
      exact hsum Finset.univ
    refine ⟨h, hh, ?_⟩
    have hdist_le : torusDist x h ≤ l2Norm (fun m => torusLift x m - hraw m) := by
      unfold torusDist
      have hk : (fun m => x m - h m) =
          fun m => (torusLift x m - hraw m) +
            ((⌊x m + 1 / 2⌋ + ⌊hraw m⌋ : ℤ) : ℝ) := funext fun m => by
        simp only [h, torusFract, torusLift, Int.fract]; push_cast; ring
      rw [hk, torusNorm_add_int]
      exact torusNorm_le_l2Norm _
    have hdiff_eq : (fun m => torusLift x m - hraw m) =
        fun m => perpGS S.w (torusLift x) m +
          ∑ i : Fin S.d, (t i - (k i : ℝ) / (N : ℝ)) * S.w i m := funext fun m => by
      unfold perpGS; rw [ht m]
      have hsplit : ∑ i : Fin S.d, (t i - (k i : ℝ) / (N : ℝ)) * S.w i m =
          (∑ i : Fin S.d, t i * S.w i m) -
            ∑ i : Fin S.d, (k i : ℝ) * (S.w i m / (N : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]; simp only [hraw]; ring
    have hsum_err : l2Norm (fun m => ∑ i : Fin S.d, (t i - (k i : ℝ) / (N : ℝ)) * S.w i m) ≤
        (n : ℝ) * ρ / (2 * (N : ℝ)) := by
      have htri : ∀ (s : Finset (Fin S.d)) (f : Fin S.d → Fin n → ℝ),
          l2Norm (fun m => ∑ i ∈ s, f i m) ≤ ∑ i ∈ s, l2Norm (f i) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, l2Norm, l2NormSq, dotR, mul_zero,
            Finset.sum_const_zero, Real.sqrt_zero, le_refl]
        | insert a s ha ih =>
            have heq : (fun m => ∑ i ∈ insert a s, f i m) =
                fun m => f a m + ∑ i ∈ s, f i m := funext fun m => Finset.sum_insert ha
            rw [heq, Finset.sum_insert ha]
            exact le_trans (l2Norm_add_le (f a) (fun m => ∑ i ∈ s, f i m)) (add_le_add le_rfl ih)
      have h2N_nn : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := div_nonneg zero_le_one (mul_nonneg zero_le_two hN_pos.le)
      calc l2Norm (fun m => ∑ i : Fin S.d, (t i - (k i : ℝ) / (N : ℝ)) * S.w i m)
          ≤ ∑ i : Fin S.d, l2Norm (fun m => (t i - (k i : ℝ) / (N : ℝ)) * S.w i m) :=
            htri Finset.univ _
        _ = ∑ i : Fin S.d, |t i - (k i : ℝ) / (N : ℝ)| * l2Norm (S.w i) := by
            refine Finset.sum_congr rfl fun i _ => l2Norm_smul _ _
        _ ≤ ∑ _i : Fin S.d, (1 / (2 * (N : ℝ))) * ρ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : (k i : ℝ) ≤ (N : ℝ) * t i + 1 / 2 := Int.floor_le _
            have h2 : (N : ℝ) * t i + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
            have hkt : |(N : ℝ) * t i - (k i : ℝ)| ≤ 1 / 2 :=
              abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
            have habs : |t i - (k i : ℝ) / (N : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
              rw [show t i - (k i : ℝ) / (N : ℝ) = ((N : ℝ) * t i - (k i : ℝ)) / (N : ℝ) by
                rw [sub_div, mul_div_cancel_left₀ _ hN_pos.ne'],
                abs_div, abs_of_pos hN_pos, ← div_div, div_le_div_iff_of_pos_right hN_pos]
              exact hkt
            exact mul_le_mul habs (S.w_norm i) (l2Norm_nonneg _) h2N_nn
        _ = (S.d : ℝ) * ρ / (2 * (N : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (n : ℝ) * ρ / (2 * (N : ℝ)) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) hρ.le) (mul_nonneg zero_le_two hN_pos.le)
    rw [hdiff_eq] at hdist_le
    exact le_trans hdist_le (le_trans (l2Norm_add_le (perpGS S.w (torusLift x)) _)
      (add_le_add le_rfl hsum_err))

/-- Distance amplification inequality `(4.2)` of **JLY '26 Lemma 4.2.3 (`jly26_promotion_volume_and_dist`)**. -/
theorem jly26_promotion_volume_and_dist {n : Nat} {ρ : ℝ} {N : Nat}
    (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 100) (hN : 2 ≤ N)
    (S : PromotedSubgroup n ρ N) (p : Fin n → ℝ) (m : ℤ) (hm : m ≠ 0)
    (h_small : ∀ h ∈ S.H.elems, ∃ h₀ ∈ S.H.elems,
      torusDist p h₀ ≤ torusDist p h ∧ |(m : ℝ)| * torusDist p h₀ ≤ ρ / 2)
    (h₀ : Fin n → ℝ) (hh₀ : h₀ ∈ S.H.elems)
    (hmin : ∀ h' ∈ S.H.elems, torusDist p h₀ ≤ torusDist p h')
    (hm_bd : |(m : ℝ)| * torusDist p h₀ ≤ ρ / 2) :
    ∀ hm_pt ∈ S.H.elems,
      |(m : ℝ)| * (torusDist p h₀ - (n : ℝ) * ρ / (2 * (N : ℝ))) ≤
        torusDist (fun i => (m : ℝ) * p i) hm_pt := by
  let _ := h_small
  intro hm_pt hhm_pt
  let e := torusLift (fun i => p i - h₀ i)
  have he_norm : l2Norm e = torusDist p h₀ := l2Norm_torusLift _
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have he_half : l2Norm e ≤ ρ / 2 :=
    le_trans (by rw [he_norm]; exact le_mul_of_one_le_left (torusDist_nonneg _ _) hm_ge1) hm_bd
  have hme_norm : l2Norm (fun i => (m : ℝ) * e i) ≤ ρ / 2 := by
    rw [l2Norm_smul, he_norm]; exact hm_bd
  have he_self : torusLift e = e :=
    (eq_torusLift_of_l2Norm_lt_half (w := e) (h := e) rfl (by linarith only [he_half, hρ_lt])).symm
  have hme_self : torusLift (fun i => (m : ℝ) * e i) = fun i => (m : ℝ) * e i :=
    (eq_torusLift_of_l2Norm_lt_half (w := fun i => (m : ℝ) * e i)
      (h := fun i => (m : ℝ) * e i) rfl (by linarith only [hme_norm, hρ_lt])).symm
  have he_tn : torusNorm e ≤ ρ / 2 := le_trans (torusNorm_le_l2Norm _) he_half
  have hme_tn : torusNorm (fun i => (m : ℝ) * e i) ≤ ρ / 2 := le_trans (torusNorm_le_l2Norm _) hme_norm
  have hupp := (S.dist_near_origin_iff hρ hρ_lt hN he_tn).2
  rcases hupp with ⟨h₁, hh₁, hdist₁⟩
  have h_pe : ∃ h' ∈ S.H.elems, torusDist p h' = torusDist e h₁ := by
    have hinv := torusDist_subgroup_add e S.H hh₀ hh₁
    refine ⟨torusFract (fun i => h₀ i + h₁ i), S.H.add_mem h₀ hh₀ h₁ hh₁, ?_⟩
    unfold torusDist
    have hk : (fun i => p i - torusFract (fun j => h₀ j + h₁ j) i) =
        fun i => (e i - h₁ i) + ((⌊p i - h₀ i + 1 / 2⌋ + ⌊h₀ i + h₁ i⌋ : ℤ) : ℝ) := funext fun i => by
      simp only [e, torusLift, torusFract, Int.fract]; push_cast; ring
    rw [hk, torusNorm_add_int]
  rcases h_pe with ⟨h₁', hh₁', hpe_eq⟩
  have hδ_le : torusDist p h₀ ≤ l2Norm (perpGS S.w e) + (n : ℝ) * ρ / (2 * (N : ℝ)) :=
    le_trans (hmin h₁' hh₁') (hpe_eq ▸ le_trans hdist₁ (by rw [he_self]))
  have hlow := (S.dist_near_origin_iff hρ hρ_lt hN hme_tn).1
  let mh₀ := torusFract (fun i => (m : ℝ) * h₀ i)
  have hmh₀ : mh₀ ∈ S.H.elems := S.H.zsmul_mem m hh₀
  let h₂ := torusFract (fun i => hm_pt i - mh₀ i)
  have hh₂ : h₂ ∈ S.H.elems := S.H.sub_mem hhm_pt hmh₀
  have hlow_h₂ := hlow h₂ hh₂
  have hdist_eq : torusDist (fun i => (m : ℝ) * e i) h₂ = torusDist (fun i => (m : ℝ) * p i) hm_pt := by
    unfold torusDist
    have hk : (fun i => (m : ℝ) * e i - h₂ i) =
        fun i => ((m : ℝ) * p i - hm_pt i) +
          (((-m * ⌊p i - h₀ i + 1 / 2⌋ - ⌊(m : ℝ) * h₀ i⌋ +
            ⌊hm_pt i - mh₀ i⌋ : ℤ) : ℝ)) := funext fun i => by
      simp only [e, torusLift, h₂, mh₀, torusFract, Int.fract]; push_cast; ring
    rw [hk, torusNorm_add_int]
  rw [hme_self, perpGS_int_smul, l2Norm_smul, hdist_eq] at hlow_h₂
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hδ_le) (abs_nonneg _)) hlow_h₂

private theorem torusFract_sum_int_smul_mem {n : Nat} {ι : Type*} (H : FiniteTorusSubgroup n)
    (s : Finset ι) (c : ι → ℤ) (x : ι → Fin n → ℝ)
    (hx : ∀ i ∈ s, torusFract (x i) ∈ H.elems) :
    torusFract (fun m => ∑ i ∈ s, (c i : ℝ) * x i m) ∈ H.elems := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty, torusFract_zero] using H.zero_mem
  | insert a s ha ih =>
      have hmem_a : torusFract (fun m => (c a : ℝ) * x a m) ∈ H.elems := by
        have hz := H.zsmul_mem (c a) (hx a (Finset.mem_insert_self a s))
        rwa [torusFract_int_mul] at hz
      have hmem_s := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      have heq : torusFract (fun m => ∑ i ∈ insert a s, (c i : ℝ) * x i m) =
          torusFract (fun m =>
            torusFract (fun l => (c a : ℝ) * x a l) m +
              torusFract (fun l => ∑ i ∈ s, (c i : ℝ) * x i l) m) := by
        rw [torusFract_add_torusFract]
        exact congrArg torusFract (funext fun m => Finset.sum_insert ha)
      rw [heq]; exact H.add_mem _ hmem_a _ hmem_s

private theorem rpow_gap_le {R a b ε C : ℝ} (hR : 1 ≤ R)
    (hCR : C ≤ R ^ ε) (hexp : a + ε ≤ b) :
    C * R ^ a ≤ R ^ b := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  calc C * R ^ a ≤ R ^ ε * R ^ a :=
        mul_le_mul_of_nonneg_right hCR (Real.rpow_nonneg hRp.le a)
    _ = R ^ (a + ε) := by rw [← Real.rpow_add hRp, add_comm]
    _ ≤ R ^ b := Real.rpow_le_rpow_of_exponent_le hR hexp

private theorem rpow_log_div_le {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) :
    Real.log R ≤ R ^ δ / δ := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hRp δ)
  rw [Real.log_rpow hRp] at hl
  exact (le_div_iff₀ hδ).mpr (by linarith only [hl])

private theorem balanced_ternary_nonzero :
    ∀ (t : Nat) (ε : Nat → ℤ),
      (∀ ℓ < t, ε ℓ = -1 ∨ ε ℓ = 0 ∨ ε ℓ = 1) →
      (∃ ℓ < t, ε ℓ ≠ 0) →
      1 ≤ Int.natAbs (∑ ℓ ∈ Finset.range t, ε ℓ * (3 : ℤ) ^ ℓ) ∧
        (∑ ℓ ∈ Finset.range t, ε ℓ * (3 : ℤ) ^ ℓ).natAbs < 3 ^ t
  | 0, _, _, ⟨ℓ, hℓ, _⟩ => False.elim (Nat.not_lt_zero _ hℓ)
  | t + 1, ε, hε, hne => by
      have hgeom : ∀ k : Nat, (2 : ℤ) * ∑ ℓ ∈ Finset.range k, (3 : ℤ) ^ ℓ = (3 : ℤ) ^ k - 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      have hbd : ∀ k : Nat, (∀ ℓ < k, ε ℓ = -1 ∨ ε ℓ = 0 ∨ ε ℓ = 1) →
          |∑ ℓ ∈ Finset.range k, ε ℓ * (3 : ℤ) ^ ℓ| ≤ ((3 : ℤ) ^ k - 1) / 2 := fun k hk => by
        have htri : |∑ ℓ ∈ Finset.range k, ε ℓ * (3 : ℤ) ^ ℓ| ≤ ∑ ℓ ∈ Finset.range k, (3 : ℤ) ^ ℓ := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ hℓ => ?_)
          have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ ℓ := pow_nonneg (by decide) ℓ
          rw [abs_mul, abs_of_nonneg h3nn]
          have h1 : |ε ℓ| ≤ 1 := by rcases hk ℓ (Finset.mem_range.mp hℓ) with h | h | h <;> simp [h]
          exact mul_le_of_le_one_left h3nn h1
        have hg := hgeom k; omega
      have htop := hbd (t + 1) hε
      have hp3t : (1 : ℤ) ≤ (3 : ℤ) ^ t := one_le_pow₀ (by decide)
      have hpow_succ : (3 : ℤ) ^ (t + 1) = 3 * (3 : ℤ) ^ t := by rw [pow_succ']
      have hdiv_lt : |∑ ℓ ∈ Finset.range (t + 1), ε ℓ * (3 : ℤ) ^ ℓ| < ((3 ^ (t + 1) : Nat) : ℤ) := by
        push_cast; omega
      refine ⟨?_, by rw [← Int.ofNat_lt, Int.natCast_natAbs]; exact hdiv_lt⟩
      by_cases ht0 : ε t = 0
      · have hne' : ∃ ℓ < t, ε ℓ ≠ 0 := by
          rcases hne with ⟨ℓ, hℓ, hnz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
          · exact ⟨ℓ, hlt, hnz⟩
          · exact False.elim (hnz ht0)
        rw [Finset.sum_range_succ, ht0, zero_mul, add_zero]
        exact (balanced_ternary_nonzero t ε (fun ℓ hℓ => hε ℓ (Nat.lt_succ_of_lt hℓ)) hne').1
      · have he1 : |ε t| = 1 := by
          rcases hε t (Nat.lt_succ_self t) with h | h | h <;> [simp [h]; exact False.elim (ht0 h); simp [h]]
        have hsub := hbd t (fun ℓ hℓ => hε ℓ (Nat.lt_succ_of_lt hℓ))
        rw [Finset.sum_range_succ]
        have hrev := abs_sub_abs_le_abs_sub (ε t * (3 : ℤ) ^ t) (-(∑ ℓ ∈ Finset.range t, ε ℓ * (3 : ℤ) ^ ℓ))
        rw [sub_neg_eq_add, abs_neg, add_comm] at hrev
        have hm : |ε t * (3 : ℤ) ^ t| = (3 : ℤ) ^ t := by
          rw [abs_mul, he1, one_mul, abs_of_nonneg (pow_nonneg (by decide) t)]
        have hsum_ne : ∑ ℓ ∈ Finset.range t, ε ℓ * (3 : ℤ) ^ ℓ + ε t * (3 : ℤ) ^ t ≠ 0 := by
          intro h0; simp only [h0, abs_zero] at hrev; omega
        exact Int.natAbs_pos.mpr hsum_ne

private theorem gridRound_order_mem_self {n : Nat} (H : FiniteTorusSubgroup n)
    (q : Nat) (hq : 1 ≤ q) (ξ : Fin n → ℝ) :
    ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * torusFract (gridRound q ξ) i) ∈ H.elems := by
  refine ⟨q, hq, ?_⟩
  have h1 : torusFract (fun i => (q : ℝ) * torusFract (gridRound q ξ) i) =
      torusFract (fun i => (q : ℝ) * gridRound q ξ i) := by
    have ht := torusFract_int_mul (q : ℤ) (gridRound q ξ)
    simpa only [Int.cast_natCast] using ht
  rw [h1]; exact gridRound_order_mem H q hq ξ

private structure ChainState (n J : Nat) (μ : FinDist (Fin n → ℤ))
    (a : Fin J → (Fin n → ℝ)) (r : Fin J → Nat) (ρ κ errQ : ℝ) (N Q t : Nat) (k : Nat) (hk : k ≤ J) where
  S : PromotedSubgroup n ρ N
  b : Fin k → (Fin n → ℝ)
  W : Finset (Fin n → ℝ)
  nFull : Nat
  nLong : Nat
  nShort : Nat
  b_mem : ∀ i : Fin k, torusFract (b i) ∈ S.H.elems
  b_app : ∀ (i : Fin k) (ℓ : Nat), ℓ < r ⟨i.1, by omega⟩ →
    torusNorm (fun m => (3 : ℝ) ^ ℓ * (a ⟨i.1, by omega⟩ m - b i m)) ≤ 3 * κ
  W_dissoc : IsKappaDissociated κ W
  W_spec : ∀ x ∈ W, x ∈ largeSpectrum μ 2
  W_near : ∀ x ∈ W, ∃ h ∈ S.H.elems, torusDist x h ≤ errQ
  W_card : W.card = nShort * t
  logB_le : Real.log (S.B : ℝ) ≤ 3 * ∑ i : Fin k, (r ⟨i.1, by omega⟩ : ℝ) +
    ((nFull + nLong + nShort : Nat) : ℝ) * Real.log (Q : ℝ)
  cnt_le : ((nFull * 4 + nLong : Nat) : ℝ) * (t : ℝ) ≤ ∑ i : Fin k, (r ⟨i.1, by omega⟩ : ℝ)

private theorem promoteLoop_B_subset {n : Nat} {ρ : ℝ} {N : Nat} (hN : 2 ≤ N) :
    ∀ (m d : Nat) (H : FiniteTorusSubgroup n) (w : Fin d → (Fin n → ℝ)) (B : Nat)
      (hB : 1 ≤ B) (hcard : H.elems.card ≤ B * N ^ d)
      (hw_mem : ∀ i : Fin d, torusFract (w i) ∈ H.elems)
      (hw_div : ∀ i : Fin d, torusFract (fun m => w i m / (N : ℝ)) ∈ H.elems)
      (hw_norm : ∀ i : Fin d, l2Norm (w i) ≤ ρ)
      (hw_gs : ∀ i : Fin d, 0 < l2NormSq (gsVec w i.1 i.2)),
      n - d = m →
      (promoteLoop hN H d w B hB hcard hw_mem hw_div hw_norm hw_gs).B = B ∧
        H.elems ⊆ (promoteLoop hN H d w B hB hcard hw_mem hw_div hw_norm hw_gs).H.elems := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro d H w B hB hcard hw_mem hw_div hw_norm hw_gs hm
      have hd_le : d ≤ n := gsVec_bessel_dim_le w hw_gs
      unfold promoteLoop
      split_ifs with hdone
      · exact ⟨rfl, Finset.Subset.rfl⟩
      · push Not at hdone
        let w₀ : Fin n → ℝ := Classical.choose hdone
        have hw₀_spec := Classical.choose_spec hdone
        have hw₀_mem : torusFract w₀ ∈ H.elems := hw₀_spec.1
        have hw₀_norm : l2Norm w₀ ≤ ρ := hw₀_spec.2.1
        have hw₀_pos : 0 < l2NormSq (perpGS w w₀) :=
          lt_of_le_of_ne (l2NormSq_nonneg _) (Ne.symm hw₀_spec.2.2)
        let p : Fin n → ℝ := fun m => w₀ m / (N : ℝ)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ H.elems := by
          refine ⟨N, by omega, ?_⟩
          have heq : (fun i => (N : ℝ) * p i) = w₀ := funext fun i => mul_div_cancel₀ _ hN_pos.ne'
          rw [heq]; exact hw₀_mem
        let H' := insertFiniteOrder H p hfin
        let w' : Fin (d + 1) → (Fin n → ℝ) := fun j => if hj : j.1 < d then w ⟨j.1, hj⟩ else w₀
        have hw'_gs : ∀ i : Fin (d + 1), 0 < l2NormSq (gsVec w' i.1 i.2) := fun i =>
          Fin.lastCases
            (by change 0 < l2NormSq (gsVec w' d _); rw [gsVec_extend_last w w₀]; exact hw₀_pos)
            (fun j => by change 0 < l2NormSq (gsVec w' j.1 _); rw [gsVec_extend_lt w w₀ j.1 j.2]; exact hw_gs j) i
        have hd'_le : d + 1 ≤ n := gsVec_bessel_dim_le w' hw'_gs
        have hcard' : H'.elems.card ≤ B * N ^ (d + 1) := by
          rw [insertFiniteOrder_card]
          have hm_le : modOrder H p hfin ≤ N := by
            refine modOrder_le H p hfin (by omega) ?_
            have heq : (fun i => (N : ℝ) * p i) = w₀ := funext fun i => mul_div_cancel₀ _ hN_pos.ne'
            rw [heq]; exact hw₀_mem
          calc modOrder H p hfin * H.elems.card ≤ N * (B * N ^ d) := Nat.mul_le_mul hm_le hcard
            _ = B * N ^ (d + 1) := by rw [pow_succ', mul_left_comm]
        have hw'_mem : ∀ i : Fin (d + 1), torusFract (w' i) ∈ H'.elems := fun i => by
          dsimp [w']; split_ifs with hi
          · exact insertFiniteOrder_subset H p hfin (hw_mem ⟨i.1, hi⟩)
          · exact insertFiniteOrder_subset H p hfin hw₀_mem
        have hw'_div : ∀ i : Fin (d + 1), torusFract (fun m => w' i m / (N : ℝ)) ∈ H'.elems := fun i => by
          dsimp [w']; split_ifs with hi
          · exact insertFiniteOrder_subset H p hfin (hw_div ⟨i.1, hi⟩)
          · exact mem_insertFiniteOrder H p hfin
        have hw'_norm : ∀ i : Fin (d + 1), l2Norm (w' i) ≤ ρ := fun i => by
          dsimp [w']; split_ifs with hi
          · exact hw_norm ⟨i.1, hi⟩
          · exact hw₀_norm
        have ih' := ih (n - (d + 1)) (by omega) (d + 1) H' w' B hB hcard' hw'_mem hw'_div hw'_norm hw'_gs rfl
        exact ⟨ih'.1, Finset.Subset.trans (insertFiniteOrder_subset H p hfin) ih'.2⟩

private theorem insertPoint_B_subset {n : Nat} {ρ : ℝ} {N : Nat} (hN : 2 ≤ N)
    (S : PromotedSubgroup n ρ N) (p : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ torusFract (fun i => (m : ℝ) * p i) ∈ S.H.elems) :
    (S.insertPoint hN p hfin).B = S.B * modOrder S.H p hfin ∧
      S.H.elems ⊆ (S.insertPoint hN p hfin).H.elems ∧
      (insertFiniteOrder S.H p hfin).elems ⊆ (S.insertPoint hN p hfin).H.elems := by
  let H₁ := insertFiniteOrder S.H p hfin
  let B₁ := S.B * modOrder S.H p hfin
  have hsub : S.H.elems ⊆ H₁.elems := insertFiniteOrder_subset S.H p hfin
  have hB₁ : 1 ≤ B₁ := Nat.mul_pos S.B_pos (modOrder_pos S.H p hfin)
  have hcard₁ : H₁.elems.card ≤ B₁ * N ^ S.d := by
    rw [insertFiniteOrder_card]
    calc modOrder S.H p hfin * S.H.elems.card
        ≤ modOrder S.H p hfin * (S.B * N ^ S.d) := Nat.mul_le_mul_left _ S.card_le
      _ = B₁ * N ^ S.d := by dsimp [B₁]; rw [← mul_assoc, mul_comm (modOrder S.H p hfin) S.B]
  have h := promoteLoop_B_subset hN (n - S.d) S.d H₁ S.w B₁ hB₁ hcard₁
    (fun i => hsub (S.w_mem i)) (fun i => hsub (S.w_div_mem i)) S.w_norm S.w_gs_pos rfl
  exact ⟨h.1, Finset.Subset.trans hsub h.2, h.2⟩

private noncomputable def approxRoot {n : Nat} (a q : Fin n → ℝ) (k : ℤ) : Fin n → ℝ :=
  fun m => ((k : ℝ) * a m - torusLift (fun i => (k : ℝ) * a i - q i) m) / (k : ℝ)

private theorem approxRoot_mul_mem {n : Nat} (H : FiniteTorusSubgroup n) (a q : Fin n → ℝ)
    (hq : q ∈ H.elems) (k : ℤ) (hk : 1 ≤ k) :
    torusFract (fun i => (k.natAbs : ℝ) * torusFract (approxRoot a q k) i) ∈ H.elems := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hm := torusFract_int_mul (k.natAbs : ℤ) (approxRoot a q k)
  simp only [Int.cast_natCast] at hm
  rw [hm]
  have hk_eq : (k.natAbs : ℝ) = (k : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  have heq : (fun i => (k.natAbs : ℝ) * approxRoot a q k i) =
      fun i => q i + ((⌊(k : ℝ) * a i - q i + 1 / 2⌋ : ℤ) : ℝ) := funext fun i => by
    rw [hk_eq, approxRoot, mul_div_cancel₀ _ hk0]; simp only [torusLift]; ring
  rw [heq, torusFract_add_int, torusFract_eq_self (H.in_unit q hq)]
  exact hq

private theorem approxRoot_fin {n : Nat} (H : FiniteTorusSubgroup n) (a q : Fin n → ℝ)
    (hq : q ∈ H.elems) (k : ℤ) (hk : 1 ≤ k) :
    ∃ m : Nat, 1 ≤ m ∧
      torusFract (fun i => (m : ℝ) * torusFract (approxRoot a q k) i) ∈ H.elems :=
  ⟨k.natAbs, by omega, approxRoot_mul_mem H a q hq k hk⟩

private theorem approxRoot_order_le {n : Nat} (H : FiniteTorusSubgroup n) (a q : Fin n → ℝ)
    (hq : q ∈ H.elems) (k : ℤ) (hk : 1 ≤ k)
    (hfin : ∃ m : Nat, 1 ≤ m ∧
      torusFract (fun i => (m : ℝ) * torusFract (approxRoot a q k) i) ∈ H.elems) :
    modOrder H (torusFract (approxRoot a q k)) hfin ≤ k.natAbs :=
  modOrder_le H _ hfin (by omega) (approxRoot_mul_mem H a q hq k hk)

private theorem approxRoot_chain_dist {n : Nat} (a q : Fin n → ℝ) (k : ℤ) (hk : 1 ≤ k)
    {r ℓ : Nat} (hℓ : ℓ < r) (hk_lb : (3 : ℤ) ^ r + 1 ≤ 2 * k) :
    torusNorm (fun m => (3 : ℝ) ^ ℓ * (a m - approxRoot a q k m)) ≤
      torusDist (fun m => (k : ℝ) * a m) q := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiff : (fun m => (3 : ℝ) ^ ℓ * (a m - approxRoot a q k m)) =
      fun m => ((3 : ℝ) ^ ℓ / (k : ℝ)) * torusLift (fun i => (k : ℝ) * a i - q i) m := by
    funext m
    rw [approxRoot, sub_div, mul_div_cancel_left₀ _ hk_pos.ne', sub_sub_cancel]; ring
  have h3_le : (3 : ℤ) ^ ℓ ≤ k := by
    have hpow : (3 : ℤ) ^ (ℓ + 1) ≤ (3 : ℤ) ^ r := pow_le_pow_right₀ (by decide) hℓ
    have h3 : (3 : ℤ) ^ (ℓ + 1) = 3 * (3 : ℤ) ^ ℓ := by rw [pow_succ']
    omega
  have hfrac_le : (3 : ℝ) ^ ℓ / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast h3_le)
  have hfrac_nn : 0 ≤ (3 : ℝ) ^ ℓ / (k : ℝ) := div_nonneg (pow_nonneg zero_le_three ℓ) hk_pos.le
  calc torusNorm (fun m => (3 : ℝ) ^ ℓ * (a m - approxRoot a q k m))
      ≤ l2Norm (fun m => (3 : ℝ) ^ ℓ * (a m - approxRoot a q k m)) := torusNorm_le_l2Norm _
    _ = ((3 : ℝ) ^ ℓ / (k : ℝ)) * l2Norm (torusLift (fun i => (k : ℝ) * a i - q i)) := by
        rw [hdiff, l2Norm_smul, abs_of_nonneg hfrac_nn]
    _ ≤ 1 * l2Norm (torusLift (fun i => (k : ℝ) * a i - q i)) :=
        mul_le_mul_of_nonneg_right hfrac_le (l2Norm_nonneg _)
    _ = torusDist (fun m => (k : ℝ) * a m) q := by rw [one_mul, l2Norm_torusLift]; rfl

private theorem log_k_le_three_r {r : Nat} (hr : 1 ≤ r) {k : ℤ} (hk1 : 1 ≤ k)
    (hk2 : 2 * k ≤ (3 : ℤ) ^ (r + 1) - 1) :
    Real.log (k.natAbs : ℝ) ≤ 3 * (r : ℝ) := by
  have hk_eq : (k.natAbs : ℝ) = (k : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ub : (k : ℝ) ≤ (3 : ℝ) / 2 * (3 : ℝ) ^ r := by
    have hrZ : (2 : ℝ) * (k : ℝ) ≤ (3 : ℝ) ^ (r + 1) - 1 := by exact_mod_cast hk2
    rw [pow_succ'] at hrZ; linarith only [hrZ]
  have he1 : (3 : ℝ) / 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hexp : (k : ℝ) ≤ Real.exp (3 * (r : ℝ)) := by
    calc (k : ℝ) ≤ Real.exp 1 * (Real.exp 2) ^ r :=
          le_trans hk_ub (mul_le_mul he1 (pow_le_pow_left₀ zero_le_three he2 r)
            (pow_nonneg zero_le_three r) (Real.exp_pos 1).le)
      _ = Real.exp (1 + 2 * (r : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add, mul_comm (r : ℝ) 2]
      _ ≤ Real.exp (3 * (r : ℝ)) := Real.exp_le_exp.mpr (by
          have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith only [hrR])
  rw [hk_eq, ← Real.log_exp (3 * (r : ℝ))]
  exact Real.log_le_log hk_pos hexp

private theorem torusNorm_zero (n : Nat) : torusNorm (fun _ : Fin n => (0 : ℝ)) = 0 := by
  simp only [torusNorm, torusNormSq, torusDistOne, zero_add, floor_half, Int.cast_zero, sub_zero,
    abs_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]

private theorem torusNorm_sum_le {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    torusNorm (fun m => ∑ i ∈ s, f i m) ≤ ∑ i ∈ s, torusNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, torusNorm_zero, le_refl]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_trans (torusNorm_add_le _ _) (add_le_add le_rfl ih)

private theorem l2Norm_zero (n : Nat) : l2Norm (fun _ : Fin n => (0 : ℝ)) = 0 := by
  simp only [l2Norm, l2NormSq, dotR, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]

private theorem l2Norm_sum_le {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    l2Norm (fun m => ∑ i ∈ s, f i m) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, l2Norm_zero, le_refl]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_trans (l2Norm_add_le _ _) (add_le_add le_rfl ih)

private theorem torusFract_chainSum_mem {n k : Nat} (H : FiniteTorusSubgroup n)
    (b : Fin k → Fin n → ℝ) (r : Fin k → Nat) (ε : Fin k → Nat → ℤ)
    (hb : ∀ i : Fin k, torusFract (b i) ∈ H.elems) :
    torusFract (fun m => ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i),
      (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b i m)) ∈ H.elems := by
  induction k with
  | zero =>
      simpa only [Fin.sum_univ_zero, torusFract_zero] using H.zero_mem
  | succ k ih =>
      have hpref := ih (fun i => b i.castSucc) (fun i => r i.castSucc) (fun i => ε i.castSucc)
        (fun i => hb i.castSucc)
      have hlast : torusFract (fun m => ∑ ℓ ∈ Finset.range (r (Fin.last k)),
          (ε (Fin.last k) ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b (Fin.last k) m)) ∈ H.elems := by
        refine torusFract_sum_int_smul_mem H (Finset.range (r (Fin.last k))) (ε (Fin.last k))
          (fun ℓ m => (3 : ℝ) ^ ℓ * b (Fin.last k) m) fun ℓ _ => ?_
        have hm := H.zsmul_mem ((3 ^ ℓ : Nat) : ℤ) (hb (Fin.last k))
        have ht := torusFract_int_mul ((3 ^ ℓ : Nat) : ℤ) (b (Fin.last k))
        push_cast at hm ht
        rw [ht] at hm
        exact hm
      have heq : torusFract (fun m => ∑ i : Fin (k + 1), ∑ ℓ ∈ Finset.range (r i),
          (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b i m)) =
          torusFract (fun m =>
            torusFract (fun t => ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i.castSucc),
              (ε i.castSucc ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b i.castSucc t)) m +
            torusFract (fun t => ∑ ℓ ∈ Finset.range (r (Fin.last k)),
              (ε (Fin.last k) ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b (Fin.last k) t)) m) := by
        rw [torusFract_add_torusFract]
        exact congrArg torusFract (funext fun m => Fin.sum_univ_castSucc _)
      rw [heq]; exact H.add_mem _ hpref _ hlast

private theorem chain_signedSum_shift_le {n k : Nat} (a b : Fin k → Fin n → ℝ)
    (r : Fin k → Nat) (ε : Fin k → Nat → ℤ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hε : ∀ i ℓ, ε i ℓ = -1 ∨ ε i ℓ = 0 ∨ ε i ℓ = 1)
    (hb : ∀ (i : Fin k) (ℓ : Nat), ℓ < r i → torusNorm (fun m => (3 : ℝ) ^ ℓ * (a i m - b i m)) ≤ 3 * κ) :
    torusNorm (fun m =>
      (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i), (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a i m)) -
      (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i), (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b i m))) ≤
      (∑ i : Fin k, (r i : ℝ)) * (3 * κ) := by
  have hrew : (fun m =>
      (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i), (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a i m)) -
      (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i), (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b i m))) =
      fun m => ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r i),
        (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (a i m - b i m)) := by
    funext m; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hrew, Finset.sum_mul]
  refine le_trans (torusNorm_sum_le Finset.univ _) (Finset.sum_le_sum fun i _ => ?_)
  calc torusNorm (fun m => ∑ ℓ ∈ Finset.range (r i), (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (a i m - b i m)))
      ≤ ∑ ℓ ∈ Finset.range (r i),
          torusNorm (fun m => (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (a i m - b i m))) := torusNorm_sum_le _ _
    _ ≤ ∑ _ℓ ∈ Finset.range (r i), 3 * κ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rcases hε i ℓ with h | h | h
        · have hn := torusNorm_neg (fun m => (3 : ℝ) ^ ℓ * (a i m - b i m))
          have hfn : (fun m => (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (a i m - b i m))) =
              -(fun m => (3 : ℝ) ^ ℓ * (a i m - b i m)) :=
            funext fun m => by rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]; rfl
          rw [hfn, hn]; exact hb i ℓ (Finset.mem_range.mp hℓ)
        · have hfn : (fun m => (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (a i m - b i m))) = fun _ => 0 :=
            funext fun m => by rw [h, Int.cast_zero, zero_mul]
          rw [hfn, torusNorm_zero]; exact mul_nonneg zero_le_three hκ
        · have hfn : (fun m => (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (a i m - b i m))) =
              fun m => (3 : ℝ) ^ ℓ * (a i m - b i m) :=
            funext fun m => by rw [h, Int.cast_one, one_mul]
          rw [hfn]; exact hb i ℓ (Finset.mem_range.mp hℓ)
    _ = (r i : ℝ) * (3 * κ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem early_chain_near_H {n J : Nat} (μ : FinDist (Fin n → ℤ))
    (a : Fin J → (Fin n → ℝ)) (r : Fin J → Nat) (ρ κ errQ S : ℝ) (hκ : 0 ≤ κ) (hS1 : 1 ≤ S)
    (N Q t k : Nat) (hk : k < J) (st : ChainState n J μ a r ρ κ errQ N Q t k (by omega))
    (hsum_r : ((∑ j : Fin J, r j : Nat) : ℝ) < 14 * S)
    (k_j : ℤ) (ε : Fin k → Nat → ℤ)
    (hε : ∀ i ℓ, ε i ℓ = -1 ∨ ε i ℓ = 0 ∨ ε i ℓ = 1)
    (hrel : torusNorm (fun m => (k_j : ℝ) * a ⟨k, hk⟩ m -
      ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
        (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, by omega⟩ m)) < κ) :
    ∃ h ∈ st.S.H.elems, torusDist (fun m => (k_j : ℝ) * a ⟨k, hk⟩ m) h ≤ 43 * S * κ := by
  let v' : Fin n → ℝ := torusFract (fun m => ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
    (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * st.b i m))
  have hv'_mem : v' ∈ st.S.H.elems :=
    torusFract_chainSum_mem st.S.H st.b (fun i => r ⟨i.1, by omega⟩) ε st.b_mem
  have hsum_err := chain_signedSum_shift_le (fun i => a ⟨i.1, by omega⟩) st.b
    (fun i => r ⟨i.1, by omega⟩) ε κ hκ hε st.b_app
  have hr_part : ∑ i : Fin k, (r ⟨i.1, by omega⟩ : ℝ) ≤ 14 * S := by
    have hnat : ∑ i : Fin k, r ⟨i.1, by omega⟩ ≤ ∑ j : Fin J, r j := by
      let emb : Fin k ↪ Fin J := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
      calc ∑ i : Fin k, r ⟨i.1, by omega⟩
          = ∑ j ∈ Finset.univ.map emb, r j := (Finset.sum_map Finset.univ emb r).symm
        _ ≤ ∑ j : Fin J, r j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact le_trans (by exact_mod_cast hnat) hsum_r.le
  refine ⟨v', hv'_mem, ?_⟩
  rw [torusDist_torusFract_right]
  have htri := torusNorm_add_le
    (fun m => (k_j : ℝ) * a ⟨k, hk⟩ m -
      ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
        (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, by omega⟩ m))
    (fun m => (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
        (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, by omega⟩ m)) -
      (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
        (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * st.b i m)))
  have heq : (fun m =>
      ((k_j : ℝ) * a ⟨k, hk⟩ m -
        ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
          (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, by omega⟩ m)) +
      ((∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
        (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, by omega⟩ m)) -
        (∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
          (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * st.b i m)))) =
      fun m => (k_j : ℝ) * a ⟨k, hk⟩ m -
        ∑ i : Fin k, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
          (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * st.b i m) := funext fun m => sub_add_sub_cancel _ _ _
  rw [heq] at htri
  have hS1' : κ ≤ S * κ := le_mul_of_one_le_left hκ hS1
  have h3r : (∑ i : Fin k, (r ⟨i.1, by omega⟩ : ℝ)) * (3 * κ) ≤ 42 * S * κ :=
    le_trans (mul_le_mul_of_nonneg_right hr_part (mul_nonneg zero_le_three hκ)) (by ring_nf; rfl)
  linarith only [htri, hrel, hsum_err, h3r, hS1']

private theorem short_reset_block_step {n : Nat} {μ γ : FinDist (Fin n → ℤ)} {R K α : ℝ}
    (hd : μ.IsDensePiece γ α) (S κ errQ ρ : ℝ) (hS_def : S = Real.log (2 / α) / Real.log 2)
    (hκ_def : κ = 5 * Real.sqrt S / R) (hR : 0 < R) (hκ : 0 < κ)
    (hgauss : ∀ ζ : Fin n → ℝ,
      κ ≤ torusNorm ζ → ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5))
    (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 100) {N Q t : Nat} (hN : 2 ≤ N) (hQ : 1 ≤ Q) (ht : 1 ≤ t)
    (S₀ : PromotedSubgroup n ρ N) (W : Finset (Fin n → ℝ))
    (hW_dissoc : IsKappaDissociated κ W) (hW_spec : ∀ x ∈ W, x ∈ largeSpectrum μ 2)
    (hW_near : ∀ x ∈ W, ∃ h ∈ S₀.H.elems, torusDist x h ≤ errQ)
    (herrQ_small : 14 * S * errQ < κ)
    (hnρ_κ : (n : ℝ) * ρ / (2 * (N : ℝ)) ≤ κ / 5)
    (h3t_err : (3 : ℝ) ^ t * (43 * S * κ) ≤ ρ / 2)
    (hmax_err : ∀ ℓ : Nat, ℓ < t → (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ errQ)
    (a₀ : Fin n → ℝ) (ha₀ : a₀ ∈ largeSpectrum μ K) {rk : Nat} (hrk : rk < t)
    {k_j : ℤ} (hk1 : (3 : ℤ) ^ rk + 1 ≤ 2 * k_j) (hk2 : 2 * k_j ≤ (3 : ℤ) ^ (rk + 1) - 1)
    (ht_pow : (2 : ℝ) * ((3 : ℝ) ^ (2 * t)) ^ 2 ≤ K)
    (hfar : ∀ h ∈ S₀.H.elems, 3 * κ < torusDist (fun m => (k_j : ℝ) * a₀ m) h)
    (hclose : ∃ h ∈ S₀.H.elems, torusDist (fun m => (k_j : ℝ) * a₀ m) h ≤ 43 * S * κ) :
    let p : Fin n → ℝ := fun m => (k_j : ℝ) * a₀ m
    let B : Finset (Fin n → ℝ) := (Finset.range t).image (fun ℓ => torusFract (fun m => (3 : ℝ) ^ ℓ * p m))
    Disjoint W B ∧ B.card = t ∧ (∀ x ∈ B, x ∈ largeSpectrum μ 2) ∧
      IsKappaDissociated κ (W ∪ B) ∧
      ∀ x ∈ B, ∃ h ∈ (insertFiniteOrder S₀.H (torusFract (gridRound Q p))
        (gridRound_order_mem_self S₀.H Q hQ p)).elems, torusDist x h ≤ errQ := by
  classical
  dsimp only
  let p : Fin n → ℝ := fun m => (k_j : ℝ) * a₀ m
  let f : Nat → Fin n → ℝ := fun ℓ => torusFract (fun m => (3 : ℝ) ^ ℓ * p m)
  let B : Finset (Fin n → ℝ) := (Finset.range t).image f
  have hmult : ∀ m : ℤ, 0 < |m| → |m| < (3 : ℤ) ^ t → ∀ h ∈ S₀.H.elems,
      2 * κ < torusDist (fun i => (m : ℝ) * p i) h := by
    intro m hm0 hmlt h hh
    rcases Finset.exists_min_image S₀.H.elems (fun h' => torusDist p h') ⟨0, S₀.H.zero_mem⟩ with
      ⟨h₀, hh₀, hmin⟩
    have hδ_gt : 3 * κ < torusDist p h₀ := hfar h₀ hh₀
    rcases hclose with ⟨hc, hhc, hcle⟩
    have hδ_le : torusDist p h₀ ≤ 43 * S * κ := le_trans (hmin hc hhc) hcle
    have hm_le : |(m : ℝ)| ≤ (3 : ℝ) ^ t := by exact_mod_cast hmlt.le
    have hm_bd : |(m : ℝ)| * torusDist p h₀ ≤ ρ / 2 :=
      le_trans (mul_le_mul hm_le hδ_le (torusDist_nonneg _ _) (pow_nonneg zero_le_three t)) h3t_err
    have hsmall : ∀ h' ∈ S₀.H.elems, ∃ h₀' ∈ S₀.H.elems,
        torusDist p h₀' ≤ torusDist p h' ∧ |(m : ℝ)| * torusDist p h₀' ≤ ρ / 2 :=
      fun h' hh' => ⟨h₀, hh₀, hmin h' hh', hm_bd⟩
    have hlow := jly26_promotion_volume_and_dist hρ hρ_lt hN S₀ p m
      (abs_pos.mp hm0) hsmall h₀ hh₀ hmin hm_bd h hh
    have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
    have hdiff : 2 * κ < torusDist p h₀ - (n : ℝ) * ρ / (2 * (N : ℝ)) := by
      linarith only [hδ_gt, hnρ_κ, hκ]
    have hpos : 0 < torusDist p h₀ - (n : ℝ) * ρ / (2 * (N : ℝ)) := by linarith only [hdiff, hκ]
    exact lt_of_lt_of_le hdiff
      (le_trans (le_mul_of_one_le_left hpos.le hm_ge1) hlow)
  have hinj : Set.InjOn f (Finset.range t) := by
    intro a ha b hb hab
    by_contra hne
    have ha' : a < t := Finset.mem_range.mp ha
    have hb' : b < t := Finset.mem_range.mp hb
    let m : ℤ := (3 : ℤ) ^ a - (3 : ℤ) ^ b
    have hpow_ne : (3 : ℤ) ^ a ≠ (3 : ℤ) ^ b := fun h =>
      hne ((Nat.pow_right_injective (by decide : 2 ≤ 3)) (by exact_mod_cast h))
    have hm0 : 0 < |m| := abs_pos.mpr (by dsimp [m]; omega)
    have hmlt : |m| < (3 : ℤ) ^ t := by
      have ha3 : (3 : ℤ) ^ a ≤ (3 : ℤ) ^ (t - 1) := pow_le_pow_right₀ (by decide) (by omega)
      have hb3 : (3 : ℤ) ^ b ≤ (3 : ℤ) ^ (t - 1) := pow_le_pow_right₀ (by decide) (by omega)
      have h3t : (3 : ℤ) ^ t = 3 * (3 : ℤ) ^ (t - 1) := by
        calc (3 : ℤ) ^ t = (3 : ℤ) ^ (t - 1 + 1) := by congr 1; omega
          _ = 3 * (3 : ℤ) ^ (t - 1) := by rw [pow_succ']
      have ha_pos : (0 : ℤ) ≤ (3 : ℤ) ^ a := pow_nonneg (by decide) a
      have hb_pos : (0 : ℤ) ≤ (3 : ℤ) ^ b := pow_nonneg (by decide) b
      rcases le_total ((3 : ℤ) ^ b) ((3 : ℤ) ^ a) with hle | hlt
      · rw [show m = (3 : ℤ) ^ a - (3 : ℤ) ^ b from rfl, abs_of_nonneg (by omega)]; omega
      · rw [show m = (3 : ℤ) ^ a - (3 : ℤ) ^ b from rfl, abs_of_neg (by omega)]; omega
    have h0 : torusDist (fun i => (m : ℝ) * p i) 0 = 0 := by
      unfold torusDist torusNorm torusNormSq
      have hz : ∀ i, torusDistOne ((m : ℝ) * p i) = 0 := fun i => by
        rcases (torusFract_eq_iff _ _).mp hab i with ⟨q, hq⟩
        have hq' : (m : ℝ) * p i = ((q : ℤ) : ℝ) := by dsimp [m]; push_cast; linarith only [hq]
        rw [hq', ← zero_add ((q : ℤ) : ℝ), torusDistOne_add_int]
        simp only [torusDistOne, zero_add, floor_half, Int.cast_zero, sub_zero, abs_zero]
      simp only [Pi.zero_apply, sub_zero, hz, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
        Real.sqrt_zero]
    linarith only [hmult m hm0 hmlt 0 S₀.H.zero_mem, h0, hκ]
  have hdisj : Disjoint W B := by
    rw [Finset.disjoint_left]
    intro x hxW hxB
    rcases Finset.mem_image.mp hxB with ⟨ℓ, hℓ, rfl⟩
    rcases hW_near (f ℓ) hxW with ⟨h, hh, hdh⟩
    have hℓ' : ℓ < t := Finset.mem_range.mp hℓ
    have h3ℓ_pos : (0 : ℤ) < (3 : ℤ) ^ ℓ := pow_pos (by decide) ℓ
    have hmlt : |(3 : ℤ) ^ ℓ| < (3 : ℤ) ^ t := by
      rw [abs_of_pos h3ℓ_pos]; exact pow_lt_pow_right₀ (by decide) hℓ'
    have hbig := hmult ((3 : ℤ) ^ ℓ) (abs_pos.mpr h3ℓ_pos.ne') hmlt h hh
    have hdeq : torusDist (f ℓ) h = torusDist (fun i => (((3 : ℤ) ^ ℓ : ℤ) : ℝ) * p i) h := by
      unfold torusDist
      have hk_int : (fun i => f ℓ i - h i) = fun i => (((3 : ℤ) ^ ℓ : ℤ) : ℝ) * p i - h i +
          ((-⌊(3 : ℝ) ^ ℓ * p i⌋ : ℤ) : ℝ) := funext fun i => by
        simp only [f, torusFract, Int.fract]; push_cast; ring
      rw [hk_int, torusNorm_add_int]
    have herr_κ : errQ < κ := by
      by_cases hW0 : errQ ≤ 0
      · exact lt_of_le_of_lt hW0 hκ
      · push Not at hW0
        have hS1 : 1 ≤ S := by
          rw [hS_def, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
          exact Real.log_le_log zero_lt_two
            ((le_div_iff₀ hd.1).mpr (by linarith only [hd.2.1, hd.1]))
        have h1 : errQ ≤ 14 * S * errQ := le_mul_of_one_le_left hW0.le (by linarith only [hS1])
        exact lt_of_le_of_lt h1 herrQ_small
    linarith only [hbig, hdeq, hdh, herr_κ, hκ]
  have hB_card : B.card = t := by
    rw [Finset.card_image_of_injOn (fun x hx y hy => hinj hx hy), Finset.card_range]
  have hB_spec : ∀ x ∈ B, x ∈ largeSpectrum μ 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨ℓ, hℓ, rfl⟩
    have hℓ' : ℓ < t := Finset.mem_range.mp hℓ
    let m : ℤ := (3 : ℤ) ^ ℓ * k_j
    have h3rk : (0 : ℤ) ≤ (3 : ℤ) ^ rk := pow_nonneg (by decide) rk
    have hk_nn : (0 : ℤ) ≤ k_j := by omega
    have hm_nn : (0 : ℤ) ≤ m := mul_nonneg (pow_nonneg (by decide) ℓ) hk_nn
    have hm_le : (m : ℝ) ≤ (3 : ℝ) ^ (2 * t) := by
      have hk_r : (k_j : ℝ) ≤ (3 : ℝ) ^ rk * (3 / 2 : ℝ) := by
        have h2k : (2 : ℝ) * (k_j : ℝ) ≤ (3 : ℝ) ^ (rk + 1) := by
          exact_mod_cast (by omega : 2 * k_j ≤ (3 : ℤ) ^ (rk + 1))
        rw [pow_succ'] at h2k; linarith only [h2k]
      have hpow1 : (3 : ℝ) ^ ℓ ≤ (3 : ℝ) ^ t := pow_le_pow_right₀ one_le_three hℓ'.le
      have hpow2 : (k_j : ℝ) ≤ (3 : ℝ) ^ t := by
        have h1 : (3 : ℝ) ^ (rk + 1) ≤ (3 : ℝ) ^ t := pow_le_pow_right₀ one_le_three (by omega)
        rw [pow_succ'] at h1; linarith only [hk_r, h1, show (0 : ℝ) ≤ (3 : ℝ) ^ rk by exact_mod_cast h3rk]
      calc (m : ℝ) = (3 : ℝ) ^ ℓ * (k_j : ℝ) := by dsimp [m]; push_cast; rfl
        _ ≤ (3 : ℝ) ^ t * (3 : ℝ) ^ t := mul_le_mul hpow1 hpow2 (by exact_mod_cast hk_nn) (pow_nonneg zero_le_three t)
        _ = (3 : ℝ) ^ (2 * t) := by rw [← pow_add, two_mul]
    have hm2_le : ((m : ℝ) ^ 2) * (1 / K) ≤ 1 / 2 := by
      have h0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nn
      have hsq : (m : ℝ) ^ 2 ≤ ((3 : ℝ) ^ (2 * t)) ^ 2 :=
        sq_le_sq' (le_trans (neg_nonpos.mpr (pow_nonneg zero_le_three (2 * t))) h0) hm_le
      have hK_pos : 0 < K := lt_of_lt_of_le (mul_pos zero_lt_two (sq_pos_of_pos (pow_pos zero_lt_three (2 * t)))) ht_pow
      rw [mul_one_div, div_le_iff₀ hK_pos]; linarith only [hsq, ht_pow]
    have hmul := largeSpectrum_mul_int μ a₀ m
    have heq_f : f ℓ = fun i => (m : ℝ) * a₀ i + ((-⌊(3 : ℝ) ^ ℓ * p i⌋ : ℤ) : ℝ) := funext fun i => by
      simp only [f, p, m, torusFract, Int.fract]; push_cast; ring
    have hf_hat : fourierHat μ (f ℓ) = fourierHat μ (fun i => (m : ℝ) * a₀ i) := by
      unfold fourierHat FinDist.expectC
      refine Finset.sum_congr rfl fun x _ => congrArg ((μ.prob x : ℂ) * ·) ?_
      have hexp_i : ∀ i : Fin n, -(f ℓ i * (x i : ℝ)) =
          -(((m : ℝ) * a₀ i) * (x i : ℝ)) + ((⌊(3 : ℝ) ^ ℓ * p i⌋ * x i : ℤ) : ℝ) := fun i => by
        rw [heq_f]; push_cast; ring
      have hexp : (-∑ i : Fin n, f ℓ i * (x i : ℝ)) =
          (-∑ i : Fin n, ((m : ℝ) * a₀ i) * (x i : ℝ)) +
            ((∑ i : Fin n, ⌊(3 : ℝ) ^ ℓ * p i⌋ * x i : ℤ) : ℝ) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        simp_rw [hexp_i, Finset.sum_add_distrib, Int.cast_sum]
      dsimp only
      rw [hexp, fourierChar_add, fourierChar_int, mul_one]
    change 1 - 1 / 2 ≤ ‖fourierHat μ (f ℓ)‖
    rw [hf_hat]
    change 1 - 1 / K ≤ ‖fourierHat μ a₀‖ at ha₀
    have h1 : ((m : ℝ) ^ 2) * (1 - ‖fourierHat μ a₀‖) ≤ ((m : ℝ) ^ 2) * (1 / K) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by linarith only [ha₀])) (sq_nonneg _)
    linarith only [hmul, h1, hm2_le]
  have hdiss : IsKappaDissociated κ (W ∪ B) := by
    intro ε hε ⟨x₀, hx₀, hx₀_ne⟩
    by_cases hBne : ∃ x ∈ B, ε x ≠ 0
    · rcases hBne with ⟨xb, hxb, hxb_ne⟩
      let ε' : Nat → ℤ := fun ℓ => ε (f ℓ)
      have hε'_rng : ∀ ℓ < t, ε' ℓ = -1 ∨ ε' ℓ = 0 ∨ ε' ℓ = 1 := fun ℓ hℓ =>
        hε (f ℓ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hℓ)))
      have hε'_ne : ∃ ℓ < t, ε' ℓ ≠ 0 := by
        rcases Finset.mem_image.mp hxb with ⟨ℓ, hℓ, rfl⟩
        exact ⟨ℓ, Finset.mem_range.mp hℓ, hxb_ne⟩
      rcases balanced_ternary_nonzero t ε' hε'_rng hε'_ne with ⟨hm_ne, hm_lt⟩
      let m : ℤ := ∑ ℓ ∈ Finset.range t, ε' ℓ * (3 : ℤ) ^ ℓ
      have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
      have hW_card : (W.card : ℝ) < 14 * S :=
        jly26_dissociated_large_spectrum_card_le hd S hS_def κ hκ_def hR hgauss W hW_spec hW_dissoc
      let hw : (Fin n → ℝ) → (Fin n → ℝ) := fun w =>
        if h : w ∈ W then Classical.choose (hW_near w h) else 0
      have hhw_mem : ∀ w ∈ W, hw w ∈ S₀.H.elems := fun w h => by
        dsimp [hw]; rw [dite_eq_left_of_eq_true (eq_true h)]
        exact (Classical.choose_spec (hW_near w h)).1
      have hhw_dist : ∀ w ∈ W, torusDist w (hw w) ≤ errQ := fun w h => by
        dsimp [hw]; rw [dite_eq_left_of_eq_true (eq_true h)]
        exact (Classical.choose_spec (hW_near w h)).2
      let hW_sum : Fin n → ℝ := torusFract (fun i => ∑ w ∈ W, (ε w : ℝ) * hw w i)
      have hhW_mem : hW_sum ∈ S₀.H.elems :=
        torusFract_sum_int_smul_mem S₀.H W ε hw fun w hw' => by
          rw [torusFract_eq_self (S₀.H.in_unit _ (hhw_mem w hw'))]
          exact hhw_mem w hw'
      let hneg : Fin n → ℝ := torusFract (fun i => -hW_sum i)
      have hhneg_mem : hneg ∈ S₀.H.elems := S₀.H.neg_mem hW_sum hhW_mem
      have hmlt' : |m| < (3 : ℤ) ^ t := by
        have h1 : (m.natAbs : ℤ) < (3 : ℤ) ^ t := by exact_mod_cast hm_lt
        rwa [Int.natCast_natAbs] at h1
      have hbig := hmult m (abs_pos.mpr hm0) hmlt' hneg hhneg_mem
      have hsumB : ∀ i, ∑ x ∈ B, (ε x : ℝ) * x i = ∑ ℓ ∈ Finset.range t, (ε' ℓ : ℝ) * f ℓ i := fun i =>
        Finset.sum_image (fun a ha b hb h => hinj ha hb h)
      have herrW : torusNorm (fun i => ∑ w ∈ W, (ε w : ℝ) * (w i - hw w i)) ≤
          (W.card : ℝ) * errQ := by
        calc torusNorm (fun i => ∑ w ∈ W, (ε w : ℝ) * (w i - hw w i))
            ≤ ∑ w ∈ W, torusNorm (fun i => (ε w : ℝ) * (w i - hw w i)) := torusNorm_sum_le W _
          _ ≤ ∑ _w ∈ W, errQ := by
              refine Finset.sum_le_sum fun w hw' => ?_
              rcases hε w (Finset.mem_union_left _ hw') with h | h | h
              · have hfn : (fun i => (ε w : ℝ) * (w i - hw w i)) = -(fun i => w i - hw w i) :=
                  funext fun i => by rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]; rfl
                rw [hfn, torusNorm_neg]; exact hhw_dist w hw'
              · have herr_nn : 0 ≤ errQ := by
                  rcases hW_near w hw' with ⟨_, _, hdw⟩
                  exact le_trans (torusDist_nonneg _ _) hdw
                simp only [h, Int.cast_zero, zero_mul, torusNorm_zero, herr_nn]
              · rw [h]; simpa only [Int.cast_one, one_mul, torusDist] using hhw_dist w hw'
          _ = (W.card : ℝ) * errQ := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hWerr_lt : (W.card : ℝ) * errQ < κ := by
        by_cases herr0 : errQ ≤ 0
        · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) herr0) hκ
        · push Not at herr0
          exact lt_trans (mul_lt_mul_of_pos_right hW_card herr0) herrQ_small
      have htd_eq : torusDist (fun i => (m : ℝ) * p i) hneg =
          torusNorm (fun i => (∑ x ∈ W ∪ B, (ε x : ℝ) * x i) -
            (∑ w ∈ W, (ε w : ℝ) * (w i - hw w i))) := by
        unfold torusDist
        have hk_int : (fun i => (m : ℝ) * p i - hneg i) = fun i =>
            ((∑ x ∈ W ∪ B, (ε x : ℝ) * x i) - (∑ w ∈ W, (ε w : ℝ) * (w i - hw w i))) +
              (((∑ ℓ ∈ Finset.range t, ε' ℓ * ⌊(3 : ℝ) ^ ℓ * p i⌋) -
                ⌊∑ w ∈ W, (ε w : ℝ) * hw w i⌋ +
                ⌊-(torusFract (fun j => ∑ w ∈ W, (ε w : ℝ) * hw w j) i)⌋ : ℤ) : ℝ) := by
          funext i
          rw [Finset.sum_union hdisj, hsumB i]
          have hm_cast : (m : ℝ) * p i = ∑ ℓ ∈ Finset.range t, (ε' ℓ : ℝ) * ((3 : ℝ) ^ ℓ * p i) := by
            dsimp [m]; push_cast; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ℓ _ => mul_assoc _ _ _
          have hf_eq : ∀ ℓ, (ε' ℓ : ℝ) * f ℓ i =
              (ε' ℓ : ℝ) * ((3 : ℝ) ^ ℓ * p i) - (ε' ℓ : ℝ) * (⌊(3 : ℝ) ^ ℓ * p i⌋ : ℝ) := fun ℓ => by
            simp only [f, torusFract, Int.fract]; ring
          have hw_eq : ∑ w ∈ W, (ε w : ℝ) * (w i - hw w i) =
              ∑ w ∈ W, (ε w : ℝ) * w i - ∑ w ∈ W, (ε w : ℝ) * hw w i := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          simp_rw [hf_eq, Finset.sum_sub_distrib]
          rw [hw_eq, ← hm_cast]
          simp only [hneg, hW_sum, torusFract, Int.fract]
          push_cast; ring
        rw [hk_int, torusNorm_add_int]
      have htri := torusNorm_add_le
        (fun i => ∑ x ∈ W ∪ B, (ε x : ℝ) * x i)
        (fun i => -(∑ w ∈ W, (ε w : ℝ) * (w i - hw w i)))
      have heq_sub : (fun i => (∑ x ∈ W ∪ B, (ε x : ℝ) * x i) +
          -(∑ w ∈ W, (ε w : ℝ) * (w i - hw w i))) =
          fun i => (∑ x ∈ W ∪ B, (ε x : ℝ) * x i) - (∑ w ∈ W, (ε w : ℝ) * (w i - hw w i)) :=
        funext fun i => (sub_eq_add_neg _ _).symm
      rw [heq_sub, ← htd_eq] at htri
      have hneg_norm : torusNorm (fun i => -(∑ w ∈ W, (ε w : ℝ) * (w i - hw w i))) =
          torusNorm (fun i => ∑ w ∈ W, (ε w : ℝ) * (w i - hw w i)) := torusNorm_neg _
      linarith only [hbig, htri, hneg_norm, herrW, hWerr_lt]
    · push Not at hBne
      have hx₀_W : x₀ ∈ W := by
        rcases Finset.mem_union.mp hx₀ with h | h
        · exact h
        · exact False.elim (hx₀_ne (hBne x₀ h))
      have hsum_eq : (fun m => ∑ x ∈ W ∪ B, (ε x : ℝ) * x m) =
          fun m => ∑ x ∈ W, (ε x : ℝ) * x m := funext fun m => by
        have hB0 : ∑ x ∈ B, (ε x : ℝ) * x m = 0 := Finset.sum_eq_zero fun x hx => by
          rw [hBne x hx, Int.cast_zero, zero_mul]
        rw [Finset.sum_union hdisj, hB0, add_zero]
      rw [hsum_eq]
      exact hW_dissoc ε (fun x hx => hε x (Finset.mem_union_left _ hx)) ⟨x₀, hx₀_W, hx₀_ne⟩
  refine ⟨hdisj, hB_card, hB_spec, hdiss, ?_⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨ℓ, hℓ, rfl⟩
  let q := torusFract (gridRound Q p)
  let H1 := insertFiniteOrder S₀.H q (gridRound_order_mem_self S₀.H Q hQ p)
  refine ⟨torusFract (fun m => (3 : ℝ) ^ ℓ * q m), ?_, ?_⟩
  · have hq_mem : torusFract q ∈ H1.elems := mem_insertFiniteOrder S₀.H q _
    rw [torusFract_eq_self (torusFract_mem_Ico (gridRound Q p))] at hq_mem
    have hm := H1.zsmul_mem ((3 ^ ℓ : Nat) : ℤ) hq_mem
    push_cast at hm
    exact hm
  · rw [torusDist_torusFract_right]
    have htf : torusNorm (fun m => f ℓ m - (3 : ℝ) ^ ℓ * q m) =
        torusNorm (fun m => (3 : ℝ) ^ ℓ * (p m - gridRound Q p m)) := by
      have hk_int : (fun m => f ℓ m - (3 : ℝ) ^ ℓ * q m) =
          fun m => (3 : ℝ) ^ ℓ * (p m - gridRound Q p m) +
            (((-⌊(3 : ℝ) ^ ℓ * p m⌋ + (3 : ℤ) ^ ℓ * ⌊gridRound Q p m⌋ : ℤ) : ℝ)) :=
        funext fun m => by simp only [f, q, torusFract, Int.fract]; push_cast; ring
      rw [hk_int, torusNorm_add_int]
    rw [htf]
    have h1 := torusNorm_int_mul_le ((3 ^ ℓ : Nat) : ℤ) (fun m => p m - gridRound Q p m)
    have h2 : torusNorm (fun m => p m - gridRound Q p m) ≤ Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) :=
      le_trans (torusNorm_le_l2Norm _) (l2Norm_sub_gridRound_le Q hQ p)
    have h3 : (3 : ℝ) ^ ℓ * torusNorm (fun m => p m - gridRound Q p m) ≤
        (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) := by
      rw [← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left h2 (pow_nonneg zero_le_three ℓ)
    have h1' : torusNorm (fun m => (3 : ℝ) ^ ℓ * (p m - gridRound Q p m)) ≤
        (3 : ℝ) ^ ℓ * torusNorm (fun m => p m - gridRound Q p m) := by
      push_cast at h1
      rwa [abs_of_nonneg (pow_nonneg zero_le_three ℓ)] at h1
    exact le_trans h1' (le_trans h3 (hmax_err ℓ (Finset.mem_range.mp hℓ)))

private theorem modOrder_pos_real {n : Nat} (H : FiniteTorusSubgroup n) (x : Fin n → ℝ)
    (hfin : ∃ m : Nat, 1 ≤ m ∧ (torusFract fun i => (m : ℝ) * x i) ∈ H.elems) :
    (0 : ℝ) < (modOrder H x hfin : ℝ) :=
  Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (modOrder_pos H x hfin))

private theorem fourier_chain_loop {n J : Nat} {μ γ : FinDist (Fin n → ℤ)}
    {R K_c α : ℝ} (hd : μ.IsDensePiece γ α) (S κ errQ ρ : ℝ)
    (hS_def : S = Real.log (2 / α) / Real.log 2) (hκ_def : κ = 5 * Real.sqrt S / R)
    (hR_pos : 0 < R) (hκ_pos : 0 < κ) (hS_ge1 : 1 ≤ S)
    (hgauss : ∀ ζ : Fin n → ℝ,
      κ ≤ torusNorm ζ → ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5))
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1 / 100) {N Q t r_star : Nat}
    (hN2 : 2 ≤ N) (hQ1 : 1 ≤ Q) (ht1 : 1 ≤ t) (h4t_le : 4 * t ≤ r_star - 1)
    (herrQ_small : 14 * S * errQ < κ) (hnρ_κ : (n : ℝ) * ρ / (2 * (N : ℝ)) ≤ κ / 5)
    (h3t_43Sκ : (3 : ℝ) ^ t * (43 * S * κ) ≤ ρ / 2)
    (hK_err : ∀ ℓ : Nat, ℓ < r_star → (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ errQ)
    (hK_full : ∀ ℓ : Nat, ℓ < r_star → (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ 3 * κ)
    (hqn_κ : Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) < κ)
    (ht_pow : (2 : ℝ) * ((3 : ℝ) ^ (2 * t)) ^ 2 ≤ K_c)
    (a : Fin J → (Fin n → ℝ)) (r : Fin J → Nat)
    (ha_spec : ∀ j : Fin J, a j ∈ largeSpectrum μ K_c ∧ 1 ≤ r j ∧ r j ≤ r_star)
    (hsum_r : ((∑ j : Fin J, r j : Nat) : ℝ) < 14 * S)
    (hrel : ∀ j : Fin J, r j < r_star →
      ∃ (k_j : ℤ), ((3 : ℤ) ^ (r j) + 1 ≤ 2 * k_j ∧ 2 * k_j ≤ (3 : ℤ) ^ (r j + 1) - 1) ∧
        ∃ (ε : Fin j.1 → Nat → ℤ), (∀ i ℓ, ε i ℓ = -1 ∨ ε i ℓ = 0 ∨ ε i ℓ = 1) ∧
          torusNorm (fun m => (k_j : ℝ) * a j m -
            ∑ i : Fin j.1, ∑ ℓ ∈ Finset.range (r ⟨i.1, by omega⟩),
              (ε i ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a ⟨i.1, by omega⟩ m)) < κ) :
    ∀ (k : Nat) (hk : k ≤ J), Nonempty (ChainState n J μ a r ρ κ errQ N Q t k hk) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact ⟨{
        S := PromotedSubgroup.init n ρ hρ_lt N
        b := Fin.elim0
        W := ∅
        nFull := 0
        nLong := 0
        nShort := 0
        b_mem := fun i => i.elim0
        b_app := fun i => i.elim0
        W_dissoc := fun _ _ ⟨_, h, _⟩ => by simp only [Finset.notMem_empty] at h
        W_spec := fun _ h => by simp only [Finset.notMem_empty] at h
        W_near := fun _ h => by simp only [Finset.notMem_empty] at h
        W_card := by simp only [Finset.card_empty, zero_mul]
        logB_le := by
          simp only [PromotedSubgroup.init, Nat.cast_one, Real.log_one, Fin.sum_univ_zero, mul_zero,
            CharP.cast_eq_zero, add_zero, zero_mul, le_refl]
        cnt_le := by simp only [add_zero, Nat.cast_zero, zero_mul, Fin.sum_univ_zero, le_refl]
      }⟩
  | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨st⟩
      let ak := a ⟨k, hk⟩
      let rk := r ⟨k, hk⟩
      have hrk_pos : 1 ≤ rk := (ha_spec ⟨k, hk⟩).2.1
      have hrk_le : rk ≤ r_star := (ha_spec ⟨k, hk⟩).2.2
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQ1)
      have hsum_r_succ : ∑ i : Fin (k + 1), (r ⟨i.1, by omega⟩ : ℝ) =
          (∑ i : Fin k, (r ⟨i.1, by omega⟩ : ℝ)) + (rk : ℝ) := Fin.sum_univ_castSucc _
      by_cases hfull : rk = r_star
      · let bk := gridRound Q ak
        have hbk_fin := gridRound_order_mem_self st.S.H Q hQ1 ak
        let S' := st.S.insertPoint hN2 (torusFract bk) hbk_fin
        have hBsub := insertPoint_B_subset hN2 st.S (torusFract bk) hbk_fin
        have hsub : st.S.H.elems ⊆ S'.H.elems := hBsub.2.1
        have hS'B_log : Real.log (S'.B : ℝ) ≤ Real.log (st.S.B : ℝ) + Real.log (Q : ℝ) := by
          rw [hBsub.1, Nat.cast_mul,
            Real.log_mul (Nat.cast_ne_zero.mpr (by have := st.S.B_pos; omega))
              (modOrder_pos_real st.S.H (torusFract bk) hbk_fin).ne']
          have hm : modOrder st.S.H (torusFract bk) hbk_fin ≤ Q := by
            refine modOrder_le st.S.H (torusFract bk) hbk_fin hQ1 ?_
            have h1 : torusFract (fun i => (Q : ℝ) * torusFract bk i) = torusFract (fun i => (Q : ℝ) * bk i) := by
              simpa only [Int.cast_natCast] using torusFract_int_mul (Q : ℤ) bk
            rw [h1]; exact gridRound_order_mem st.S.H Q hQ1 ak
          exact add_le_add le_rfl
            (Real.log_le_log (modOrder_pos_real st.S.H (torusFract bk) hbk_fin) (Nat.cast_le.mpr hm))
        let b' : Fin (k + 1) → (Fin n → ℝ) := Fin.snoc st.b bk
        refine ⟨{
          S := S'
          b := b'
          W := st.W
          nFull := st.nFull + 1
          nLong := st.nLong
          nShort := st.nShort
          b_mem := fun i => Fin.lastCases
            (by
              dsimp [b']; rw [Fin.snoc_last, ← torusFract_eq_self (torusFract_mem_Ico bk)]
              exact hBsub.2.2 (mem_insertFiniteOrder _ _ _))
            (fun j => by dsimp [b']; rw [Fin.snoc_castSucc]; exact hsub (st.b_mem j)) i
          b_app := fun i => Fin.lastCases (fun ℓ hℓ => by
            dsimp [b']; rw [Fin.snoc_last]
            have h1 := torusNorm_int_mul_le ((3 ^ ℓ : Nat) : ℤ) (fun m => ak m - bk m)
            have htn : torusNorm (fun m => ak m - bk m) ≤ Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) :=
              le_trans (torusNorm_le_l2Norm _) (l2Norm_sub_gridRound_le Q hQ1 ak)
            calc torusNorm (fun m => (3 : ℝ) ^ ℓ * (ak m - bk m))
                ≤ (3 : ℝ) ^ ℓ * torusNorm (fun m => ak m - bk m) := by
                  push_cast at h1; rwa [abs_of_nonneg (pow_nonneg zero_le_three ℓ)] at h1
              _ ≤ (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) := by
                  rw [← mul_div_assoc']; exact mul_le_mul_of_nonneg_left htn (pow_nonneg zero_le_three ℓ)
              _ ≤ 3 * κ := hK_full ℓ (lt_of_lt_of_le hℓ hrk_le))
            (fun j ℓ hℓ => by dsimp [b']; rw [Fin.snoc_castSucc]; exact st.b_app j ℓ hℓ) i
          W_dissoc := st.W_dissoc
          W_spec := st.W_spec
          W_near := fun x hx => by rcases st.W_near x hx with ⟨h, hh, hd⟩; exact ⟨h, hsub hh, hd⟩
          W_card := st.W_card
          logB_le := by
            rw [hsum_r_succ]
            have hr_nn : (0 : ℝ) ≤ (rk : ℝ) := Nat.cast_nonneg _
            have hlogB := st.logB_le
            have hcast : ((st.nFull + 1 + st.nLong + st.nShort : Nat) : ℝ) =
                ((st.nFull + st.nLong + st.nShort : Nat) : ℝ) + 1 := by push_cast; ring
            rw [hcast]; linarith only [hS'B_log, hlogB, hr_nn]
          cnt_le := by
            rw [hsum_r_succ]
            have h4 : (4 * t : ℝ) ≤ (rk : ℝ) := by exact_mod_cast (by omega : 4 * t ≤ rk)
            have hcnt := st.cnt_le
            have hcast : (((st.nFull + 1) * 4 + st.nLong : Nat) : ℝ) * (t : ℝ) =
                ((st.nFull * 4 + st.nLong : Nat) : ℝ) * (t : ℝ) + (4 * t : ℝ) := by push_cast; ring
            rw [hcast]; linarith only [hcnt, h4]
        }⟩
      · have hrk_lt : rk < r_star := lt_of_le_of_ne hrk_le hfull
        rcases hrel ⟨k, hk⟩ hrk_lt with ⟨k_j, ⟨hk1, hk2⟩, ε, hε, hk_rel⟩
        have hk_j1 : (1 : ℤ) ≤ k_j := by
          have : (1 : ℤ) ≤ (3 : ℤ) ^ rk := one_le_pow₀ (by decide)
          omega
        let p : Fin n → ℝ := fun m => (k_j : ℝ) * ak m
        by_cases hnear : ∃ h ∈ st.S.H.elems, torusDist p h ≤ 3 * κ
        · rcases hnear with ⟨qh, hqh_mem, hqh_dist⟩
          let bk := approxRoot ak qh k_j
          have hfin := approxRoot_fin st.S.H ak qh hqh_mem k_j hk_j1
          let S' := st.S.insertPoint hN2 (torusFract bk) hfin
          have hBsub := insertPoint_B_subset hN2 st.S (torusFract bk) hfin
          have hS'B_log : Real.log (S'.B : ℝ) ≤ Real.log (st.S.B : ℝ) + 3 * (rk : ℝ) := by
            rw [hBsub.1, Nat.cast_mul,
              Real.log_mul (Nat.cast_ne_zero.mpr (by have := st.S.B_pos; omega))
                (modOrder_pos_real st.S.H (torusFract bk) hfin).ne']
            have hm := approxRoot_order_le st.S.H ak qh hqh_mem k_j hk_j1 hfin
            have hlog := Real.log_le_log
              (modOrder_pos_real st.S.H (torusFract bk) hfin) (Nat.cast_le.mpr hm)
            exact add_le_add le_rfl (le_trans hlog (log_k_le_three_r hrk_pos hk_j1 hk2))
          let b' : Fin (k + 1) → (Fin n → ℝ) := Fin.snoc st.b bk
          refine ⟨{
            S := S'
            b := b'
            W := st.W
            nFull := st.nFull
            nLong := st.nLong
            nShort := st.nShort
            b_mem := fun i => Fin.lastCases
              (by
                dsimp [b']; rw [Fin.snoc_last, ← torusFract_eq_self (torusFract_mem_Ico bk)]
                exact hBsub.2.2 (mem_insertFiniteOrder _ _ _))
              (fun j => by dsimp [b']; rw [Fin.snoc_castSucc]; exact hBsub.2.1 (st.b_mem j)) i
            b_app := fun i => Fin.lastCases
              (fun ℓ hℓ => by
                dsimp [b']; rw [Fin.snoc_last]
                exact le_trans (approxRoot_chain_dist ak qh k_j hk_j1 hℓ hk1) hqh_dist)
              (fun j ℓ hℓ => by dsimp [b']; rw [Fin.snoc_castSucc]; exact st.b_app j ℓ hℓ) i
            W_dissoc := st.W_dissoc
            W_spec := st.W_spec
            W_near := fun x hx => by rcases st.W_near x hx with ⟨h, hh, hd'⟩; exact ⟨h, hBsub.2.1 hh, hd'⟩
            W_card := st.W_card
            logB_le := by
              rw [hsum_r_succ]
              have hlogB := st.logB_le
              have hr_nn : (0 : ℝ) ≤ (rk : ℝ) := Nat.cast_nonneg _
              linarith only [hS'B_log, hlogB, hr_nn]
            cnt_le := by
              rw [hsum_r_succ]
              have hcnt := st.cnt_le
              have hr_nn : (0 : ℝ) ≤ (rk : ℝ) := Nat.cast_nonneg _
              linarith only [hcnt, hr_nn]
          }⟩
        · push Not at hnear
          let q_raw := gridRound Q p
          let q := torusFract q_raw
          have hq_dist : torusDist p q ≤ 3 * κ := by
            have hκ3 : Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ 3 * κ := by linarith only [hqn_κ, hκ_pos]
            exact le_trans (torusDist_gridRound_le Q hQ1 p) hκ3
          let hq_fin := gridRound_order_mem_self st.S.H Q hQ1 p
          let S1 := st.S.insertPoint hN2 q hq_fin
          have hBsub1 := insertPoint_B_subset hN2 st.S q hq_fin
          have hq_mem1 : q ∈ S1.H.elems := by
            have hqf : torusFract q = q := torusFract_eq_self (torusFract_mem_Ico q_raw)
            rw [← hqf]
            exact hBsub1.2.2 (mem_insertFiniteOrder _ _ _)
          let bk := approxRoot ak q k_j
          have hfin2 := approxRoot_fin S1.H ak q hq_mem1 k_j hk_j1
          let S' := S1.insertPoint hN2 (torusFract bk) hfin2
          have hBsub2 := insertPoint_B_subset hN2 S1 (torusFract bk) hfin2
          have hsub_all : st.S.H.elems ⊆ S'.H.elems := fun _ h => hBsub2.2.1 (hBsub1.2.1 h)
          have hS1B_log : Real.log (S1.B : ℝ) ≤ Real.log (st.S.B : ℝ) + Real.log (Q : ℝ) := by
            rw [hBsub1.1, Nat.cast_mul,
              Real.log_mul (Nat.cast_ne_zero.mpr (by have := st.S.B_pos; omega))
                (modOrder_pos_real st.S.H q hq_fin).ne']
            have hm : modOrder st.S.H q hq_fin ≤ Q := by
              refine modOrder_le st.S.H q hq_fin hQ1 ?_
              have h1 : torusFract (fun i => (Q : ℝ) * q i) = torusFract (fun i => (Q : ℝ) * q_raw i) := by
                simpa only [q, Int.cast_natCast] using torusFract_int_mul (Q : ℤ) q_raw
              rw [h1]; exact gridRound_order_mem st.S.H Q hQ1 p
            exact add_le_add le_rfl
              (Real.log_le_log (modOrder_pos_real st.S.H q hq_fin) (Nat.cast_le.mpr hm))
          have hS'B_log : Real.log (S'.B : ℝ) ≤ Real.log (st.S.B : ℝ) + Real.log (Q : ℝ) + 3 * (rk : ℝ) := by
            have hS'B_eq : Real.log (S'.B : ℝ) = Real.log (S1.B : ℝ) +
                Real.log (modOrder S1.H (torusFract bk) hfin2 : ℝ) := by
              rw [hBsub2.1, Nat.cast_mul,
                Real.log_mul (Nat.cast_ne_zero.mpr (by have := S1.B_pos; omega))
                  (modOrder_pos_real S1.H (torusFract bk) hfin2).ne']
            have hm := approxRoot_order_le S1.H ak q hq_mem1 k_j hk_j1 hfin2
            have hlog := Real.log_le_log
              (modOrder_pos_real S1.H (torusFract bk) hfin2) (Nat.cast_le.mpr hm)
            have h3r := log_k_le_three_r hrk_pos hk_j1 hk2
            linarith only [hS'B_eq, hS1B_log, hlog, h3r]
          let b' : Fin (k + 1) → (Fin n → ℝ) := Fin.snoc st.b bk
          have hb'_mem : ∀ i : Fin (k + 1), torusFract (b' i) ∈ S'.H.elems := fun i => Fin.lastCases
            (by
              dsimp [b']; rw [Fin.snoc_last, ← torusFract_eq_self (torusFract_mem_Ico bk)]
              exact hBsub2.2.2 (mem_insertFiniteOrder _ _ _))
            (fun j => by dsimp [b']; rw [Fin.snoc_castSucc]; exact hsub_all (st.b_mem j)) i
          have hb'_app : ∀ (i : Fin (k + 1)) (ℓ : Nat), ℓ < r ⟨i.1, by omega⟩ →
              torusNorm (fun m => (3 : ℝ) ^ ℓ * (a ⟨i.1, by omega⟩ m - b' i m)) ≤ 3 * κ := fun i =>
            Fin.lastCases
              (fun ℓ hℓ => by
                dsimp [b']; rw [Fin.snoc_last]
                exact le_trans (approxRoot_chain_dist ak q k_j hk_j1 hℓ hk1) hq_dist)
              (fun j ℓ hℓ => by dsimp [b']; rw [Fin.snoc_castSucc]; exact st.b_app j ℓ hℓ) i
          by_cases hlong : t ≤ rk
          · refine ⟨{
              S := S'
              b := b'
              W := st.W
              nFull := st.nFull
              nLong := st.nLong + 1
              nShort := st.nShort
              b_mem := hb'_mem
              b_app := hb'_app
              W_dissoc := st.W_dissoc
              W_spec := st.W_spec
              W_near := fun x hx => by rcases st.W_near x hx with ⟨h, hh, hd'⟩; exact ⟨h, hsub_all hh, hd'⟩
              W_card := st.W_card
              logB_le := by
                rw [hsum_r_succ]
                have hlogB := st.logB_le
                have hcast : ((st.nFull + (st.nLong + 1) + st.nShort : Nat) : ℝ) =
                    ((st.nFull + st.nLong + st.nShort : Nat) : ℝ) + 1 := by push_cast; ring
                rw [hcast]; linarith only [hS'B_log, hlogB]
              cnt_le := by
                rw [hsum_r_succ]
                have ht_le : (t : ℝ) ≤ (rk : ℝ) := Nat.cast_le.mpr hlong
                have hcnt := st.cnt_le
                have hcast : ((st.nFull * 4 + (st.nLong + 1) : Nat) : ℝ) * (t : ℝ) =
                    ((st.nFull * 4 + st.nLong : Nat) : ℝ) * (t : ℝ) + (t : ℝ) := by push_cast; ring
                rw [hcast]; linarith only [hcnt, ht_le]
            }⟩
          · push Not at hlong
            have hclose := early_chain_near_H μ a r ρ κ errQ S hκ_pos.le hS_ge1 N Q t k hk st
              hsum_r k_j ε hε hk_rel
            have hstep := short_reset_block_step hd S κ errQ ρ hS_def hκ_def hR_pos hκ_pos hgauss hρ_pos
              hρ_lt hN2 hQ1 ht1 st.S st.W st.W_dissoc st.W_spec st.W_near herrQ_small hnρ_κ h3t_43Sκ
              (fun ℓ hℓ => hK_err ℓ (by omega)) ak (ha_spec ⟨k, hk⟩).1 hlong hk1 hk2 ht_pow
              hnear hclose
            rcases hstep with ⟨hdisj, hB_card, hB_spec, hdiss, hB_near⟩
            let Bnew := (Finset.range t).image (fun ℓ => torusFract (fun m => (3 : ℝ) ^ ℓ * p m))
            refine ⟨{
              S := S'
              b := b'
              W := st.W ∪ Bnew
              nFull := st.nFull
              nLong := st.nLong
              nShort := st.nShort + 1
              b_mem := hb'_mem
              b_app := hb'_app
              W_dissoc := hdiss
              W_spec := fun x hx => Finset.mem_union.mp hx |>.elim (st.W_spec x) (hB_spec x)
              W_near := fun x hx => by
                rcases Finset.mem_union.mp hx with hxW | hxB
                · rcases st.W_near x hxW with ⟨h, hh, hdist⟩; exact ⟨h, hsub_all hh, hdist⟩
                · rcases hB_near x hxB with ⟨h, hh, hdist⟩
                  exact ⟨h, hBsub2.2.1 (hBsub1.2.2 hh), hdist⟩
              W_card := by
                rw [Finset.card_union_of_disjoint hdisj, st.W_card, hB_card]; ring
              logB_le := by
                rw [hsum_r_succ]
                have hlogB := st.logB_le
                have hcast : ((st.nFull + st.nLong + (st.nShort + 1) : Nat) : ℝ) =
                    ((st.nFull + st.nLong + st.nShort : Nat) : ℝ) + 1 := by push_cast; ring
                rw [hcast]; linarith only [hS'B_log, hlogB]
              cnt_le := by
                rw [hsum_r_succ]
                have hcnt := st.cnt_le
                have hr_nn : (0 : ℝ) ≤ (rk : ℝ) := Nat.cast_nonneg _
                linarith only [hcnt, hr_nn]
            }⟩

private theorem fourier_chain_conclude {n J : Nat} {μ : FinDist (Fin n → ℤ)}
    (H : FiniteTorusSubgroup n) (b : Fin J → Fin n → ℝ) (B : Nat)
    (a : Fin J → Fin n → ℝ) (r : Fin J → Nat) {S κ C_θ θ R K : ℝ}
    (hB_pos : (0 : ℝ) < (B : ℝ)) (hcard : H.elems.card ≤ B ^ 4)
    (hb_mem : ∀ i : Fin J, torusFract (b i) ∈ H.elems)
    (hb_app : ∀ (i : Fin J) (ℓ : Nat), ℓ < r i →
      torusNorm (fun m => (3 : ℝ) ^ ℓ * (a i m - b i m)) ≤ 3 * κ)
    (hR_pos : 0 < R) (hK_lb : R ^ θ ≤ K) (hS_ge1 : 1 ≤ S)
    (hκ_pos : 0 < κ) (h43Sκ : 43 * S * κ ≤ R ^ (-1 + θ))
    (hC_le : 4 * (42 + 7168 / θ) ≤ C_θ)
    (hlogB_ub : Real.log (B : ℝ) ≤ (42 + 7168 / θ) * S)
    (hsum_r : ((∑ j : Fin J, r j : Nat) : ℝ) < 14 * S)
    (hcov : ∀ ξ ∈ largeSpectrum μ (R ^ θ),
      ∃ (ε : Fin J → Nat → ℤ),
        (∀ j ℓ, ε j ℓ = -1 ∨ ε j ℓ = 0 ∨ ε j ℓ = 1) ∧
        torusNorm (fun m => ξ m -
          ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j),
            (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) ≤ κ) :
    ∃ H' : FiniteTorusSubgroup n,
      (H'.elems.card : ℝ) ≤ Real.exp (C_θ * S) ∧
      ∀ ξ ∈ largeSpectrum μ K, ∃ h ∈ H'.elems, torusDist ξ h ≤ R ^ (-1 + θ) := by
  refine ⟨H, ?_, ?_⟩
  · have hS_nn : 0 ≤ S := le_trans zero_le_one hS_ge1
    calc (H.elems.card : ℝ) ≤ (B : ℝ) ^ 4 := by exact_mod_cast hcard
      _ = Real.exp (4 * Real.log (B : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm (Real.log _), Nat.cast_ofNat]
      _ ≤ Real.exp (C_θ * S) := Real.exp_le_exp.mpr (by
          calc 4 * Real.log (B : ℝ) ≤ 4 * ((42 + 7168 / θ) * S) :=
                mul_le_mul_of_nonneg_left hlogB_ub zero_le_four
            _ = (4 * (42 + 7168 / θ)) * S := (mul_assoc _ _ _).symm
            _ ≤ C_θ * S := mul_le_mul_of_nonneg_right hC_le hS_nn)
  · intro ξ hξ
    have hξ' : ξ ∈ largeSpectrum μ (R ^ θ) := by
      change 1 - 1 / K ≤ ‖fourierHat μ ξ‖ at hξ
      change 1 - 1 / R ^ θ ≤ ‖fourierHat μ ξ‖
      linarith only [hξ, one_div_le_one_div_of_le (Real.rpow_pos_of_pos hR_pos θ) hK_lb]
    rcases hcov ξ hξ' with ⟨ε, hε, hcov_le⟩
    let v' : Fin n → ℝ := torusFract (fun m => ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j),
      (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b j m))
    have hv'_mem : v' ∈ H.elems := torusFract_chainSum_mem H b r ε hb_mem
    have hsum_err : torusNorm (fun m =>
        (∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) -
        (∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b j m))) ≤
        42 * S * κ := by
      have h1 := chain_signedSum_shift_le a b r ε κ hκ_pos.le hε hb_app
      have hsr : ∑ j : Fin J, (r j : ℝ) < 14 * S := by simpa only [Nat.cast_sum] using hsum_r
      have h3κ : 0 ≤ 3 * κ := mul_nonneg zero_le_three hκ_pos.le
      have hm := mul_le_mul_of_nonneg_right hsr.le h3κ
      linarith only [h1, hm]
    refine ⟨v', hv'_mem, ?_⟩
    rw [torusDist_torusFract_right]
    have htri := torusNorm_add_le
      (fun m => ξ m - ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m))
      (fun m => (∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) -
        (∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b j m)))
    have heq : (fun m =>
        (ξ m - ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) +
        ((∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * a j m)) -
          (∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j), (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b j m)))) =
        fun m => ξ m - ∑ j : Fin J, ∑ ℓ ∈ Finset.range (r j),
          (ε j ℓ : ℝ) * ((3 : ℝ) ^ ℓ * b j m) := funext fun m => sub_add_sub_cancel _ _ _
    rw [heq] at htri
    have hκ_le : κ ≤ S * κ := le_mul_of_one_le_left hκ_pos.le hS_ge1
    linarith only [htri, hcov_le, hsum_err, hκ_le, h43Sκ]

/-- **JLY '26 Theorem 4.2.1 (`jly26_fourier_subgroup_extraction`):**
Fix `0 < θ ≤ 1 / 3`. There exist constants `C_θ > 0` and `R₀ ≥ 1` depending only on `θ` such that
whenever `R ≥ R₀`, `n ≤ R^{θ/2}`, `K ≥ R^θ`, and `μ` is an `α`-dense piece of `γ` with Gaussian
Fourier decay at scale `κ = 5 √S / R` (`S = log₂(2 / α)`), there exists a finite subgroup
`H ≤ 𝕋^n` of order `|H| ≤ exp (C_θ · S)` such that every `ξ ∈ Λ_K(μ)` lies within `R^{-1 + θ}`
of `H`. -/
theorem jly26_fourier_subgroup_extraction (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 3) :
    ∃ (C_θ R₀ : ℝ), 0 < C_θ ∧ 1 ≤ R₀ ∧
      ∀ {n : Nat} {μ γ : FinDist (Fin n → ℤ)} {R K α : ℝ},
        R₀ ≤ R → (n : ℝ) ≤ R ^ (θ / 2) → μ.IsDensePiece γ α → R ^ θ ≤ K →
        (∀ ζ : Fin n → ℝ, 5 * Real.sqrt (Real.log (2 / α) / Real.log 2) / R ≤ torusNorm ζ →
          ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5)) →
        ∃ H : FiniteTorusSubgroup n,
          (H.elems.card : ℝ) ≤ Real.exp (C_θ * (Real.log (2 / α) / Real.log 2)) ∧
          ∀ ξ ∈ largeSpectrum μ K, ∃ h ∈ H.elems, torusDist ξ h ≤ R ^ (-1 + θ) := by
  let δ : ℝ := θ / 40
  have hδ : 0 < δ := div_pos hθ0 (by norm_num)
  let base₀ : ℝ := max 2000 (10 ^ 6 / θ ^ 2)
  let R₀ : ℝ := max 2 (base₀ ^ (40 / θ))
  let C_θ : ℝ := 200 + 30000 / θ
  have hb0_nn : 0 ≤ base₀ := le_trans (by norm_num) (le_max_left _ _)
  have hC_pos : 0 < C_θ := add_pos (by norm_num) (div_pos (by norm_num) hθ0)
  refine ⟨C_θ, R₀, hC_pos, le_trans one_le_two (le_max_left _ _), ?_⟩
  intro n μ γ R K α hR_big hn_bd hd hK_lb hgauss
  let S : ℝ := Real.log (2 / α) / Real.log 2
  let κ : ℝ := 5 * Real.sqrt S / R
  have hR_ge2 : 2 ≤ R := le_trans (le_max_left _ _) hR_big
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_two hR_ge2
  have hR_ge1 : 1 ≤ R := le_trans one_le_two hR_ge2
  have hRδ : base₀ ≤ R ^ δ := by
    have hb : base₀ ^ (40 / θ) ≤ R := le_trans (le_max_right _ _) hR_big
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hb0_nn _) hb hδ.le
    rw [← Real.rpow_mul hb0_nn, show (40 / θ) * δ = 1 by dsimp [δ]; field_simp [hθ0.ne'],
      Real.rpow_one] at hp
    exact hp
  have hR2000 : (2000 : ℝ) ≤ R ^ δ := le_trans (le_max_left _ _) hRδ
  have hR_ge_2000 : (2000 : ℝ) ≤ R := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hR_ge1 (show δ ≤ 1 by dsimp [δ]; linarith only [hθ1])
    rw [Real.rpow_one] at hpow; exact le_trans hR2000 hpow
  have hα_pos : 0 < α := hd.1
  have hα_le : α ≤ 1 := hd.2.1
  have hS_ge1 : 1 ≤ S := by
    dsimp [S]; rw [le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
    exact Real.log_le_log zero_lt_two ((le_div_iff₀ hα_pos).mpr (by linarith only [hα_le, hα_pos]))
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hκ_pos : 0 < κ := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hS_pos)) hR_pos
  have hlogR_pos : 0 < Real.log R := Real.log_pos (lt_of_lt_of_le one_lt_two hR_ge2)
  by_cases hS_big : (n : ℝ) * Real.log R ≤ S
  · let q : Nat := Nat.ceil R
    have hq1 : 1 ≤ q := Nat.one_le_cast.mp (le_trans hR_ge1 (Nat.le_ceil R))
    have hq_le : (q : ℝ) ≤ 2 * R := by linarith only [Nat.ceil_lt_add_one hR_pos.le, hR_ge2]
    refine ⟨gridSubgroup n q hq1, ?_, ?_⟩
    · have hlogq : Real.log (q : ℝ) ≤ 2 * Real.log R := by
        calc Real.log (q : ℝ) ≤ Real.log (2 * R) := Real.log_le_log (by exact_mod_cast hq1) hq_le
          _ = Real.log 2 + Real.log R := Real.log_mul zero_lt_two.ne' hR_pos.ne'
          _ ≤ 2 * Real.log R := by linarith only [Real.log_le_log zero_lt_two hR_ge2]
      calc ((gridSubgroup n q hq1).elems.card : ℝ)
          ≤ (q : ℝ) ^ n := by exact_mod_cast gridSubgroup_card_le n q hq1
        _ = Real.exp ((n : ℝ) * Real.log (q : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by exact_mod_cast hq1), mul_comm]
        _ ≤ Real.exp ((n : ℝ) * (2 * Real.log R)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg n))
        _ ≤ Real.exp (C_θ * S) := Real.exp_le_exp.mpr (by
            have hC : 2 ≤ C_θ := by dsimp [C_θ]; linarith only [div_pos (by norm_num : (0 : ℝ) < 30000) hθ0]
            have hm := mul_le_mul hC hS_big (mul_nonneg (Nat.cast_nonneg n) hlogR_pos.le) (le_trans zero_le_two hC)
            linarith only [hm])
    · intro ξ _; rcases exists_gridSubgroup_near q hq1 ξ with ⟨g, hg, hdist⟩
      refine ⟨g, hg, le_trans hdist ?_⟩
      have hsq : Real.sqrt (n : ℝ) ≤ R ^ (θ / 4) := by
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (R ^ (θ / 2)) := Real.sqrt_le_sqrt hn_bd
          _ = (R ^ (θ / 2)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          _ = R ^ (θ / 4) := by rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
      have hRθ4_nn : 0 ≤ R ^ (θ / 4) := Real.rpow_nonneg hR_pos.le _
      calc Real.sqrt (n : ℝ) / (2 * (q : ℝ)) ≤ R ^ (θ / 4) / (2 * R) :=
            div_le_div₀ hRθ4_nn hsq (mul_pos zero_lt_two hR_pos) (by linarith only [Nat.le_ceil R])
        _ ≤ R ^ (θ / 4) / R := div_le_div_of_nonneg_left hRθ4_nn hR_pos (by linarith only [hR_pos])
        _ = R ^ (-1 + θ / 4) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; congr 1; ring
        _ ≤ R ^ (-1 + θ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hθ0])
  · push Not at hS_big
    have h1θ_le : 1 / θ ≤ R ^ (δ / 2) := by
      have hsq : (1 / θ) ^ 2 ≤ R ^ δ := by
        have h := le_trans (le_max_right (2000 : ℝ) _) hRδ
        have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ0
        rw [div_le_iff₀ hθ2] at h
        rw [div_pow, one_pow, div_le_iff₀ hθ2]
        exact le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 6) h
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (div_nonneg zero_le_one hθ0.le), Real.sqrt_eq_rpow, ← Real.rpow_mul hR_pos.le] at hs
      rwa [show δ * (1 / 2 : ℝ) = δ / 2 by ring] at hs
    have hlogR_2δ : Real.log R ≤ R ^ (2 * δ) := by
      have hl := rpow_log_div_le hR_ge1 hδ
      have h40 : (40 : ℝ) ≤ R ^ (δ / 2) := by
        have hs := Real.sqrt_le_sqrt (show (40 : ℝ) ^ 2 ≤ R ^ δ by linarith only [hR2000])
        rw [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hR_pos.le] at hs
        rwa [show δ * (1 / 2 : ℝ) = δ / 2 by ring] at hs
      have hinv : 1 / δ ≤ R ^ δ := by
        rw [show (1 / δ : ℝ) = 40 * (1 / θ) by dsimp [δ]; field_simp [hθ0.ne']]
        calc 40 * (1 / θ) ≤ R ^ (δ / 2) * R ^ (δ / 2) :=
              mul_le_mul h40 h1θ_le (div_nonneg zero_le_one hθ0.le) (Real.rpow_nonneg hR_pos.le _)
          _ = R ^ δ := by rw [← Real.rpow_add hR_pos, add_halves]
      calc Real.log R ≤ R ^ δ * (1 / δ) := by rw [one_div, ← div_eq_mul_inv]; exact hl
        _ ≤ R ^ δ * R ^ δ := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hR_pos.le _)
        _ = R ^ (2 * δ) := by rw [← Real.rpow_add hR_pos, two_mul]
    have hS_ub : S ≤ R ^ (θ / 2 + 2 * δ) := by
      calc S ≤ (n : ℝ) * Real.log R := hS_big.le
        _ ≤ R ^ (θ / 2) * R ^ (2 * δ) := mul_le_mul hn_bd hlogR_2δ hlogR_pos.le (Real.rpow_nonneg hR_pos.le _)
        _ = R ^ (θ / 2 + 2 * δ) := (Real.rpow_add hR_pos _ _).symm
    have hS32_ub : S * Real.sqrt S ≤ R ^ (27 * θ / 32) := by
      have h1 : S * Real.sqrt S = S ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one S]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hS_pos, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring]
      have h2 : S ^ (3 / 2 : ℝ) ≤ (R ^ (θ / 2 + 2 * δ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hS_pos.le hS_ub (by norm_num)
      rw [h1]; rw [← Real.rpow_mul hR_pos.le] at h2
      exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hR_ge1 (by dsimp [δ]; linarith only [hθ0]))
    let ρ : ℝ := R ^ (-1 + θ)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hR_pos _
    have hρ_lt : ρ < 1 / 100 := by
      have h2 : ρ ≤ R ^ (-2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hθ1])
      have hc2 : (100 : ℝ) < R ^ (2 / 3 : ℝ) := by
        have ha : (100 : ℝ) < (2000 : ℝ) ^ (2 / 3 : ℝ) := (Real.rpow_lt_rpow_iff (by norm_num)
          (Real.rpow_nonneg (by norm_num) _) (zero_lt_three)).mp
          (by rw [← Real.rpow_mul (by norm_num), show (2 / 3 : ℝ) * 3 = 2 by ring]; norm_num)
        exact lt_of_lt_of_le ha (Real.rpow_le_rpow (by norm_num) hR_ge_2000 (by norm_num))
      have hinv_eq : R ^ (-2 / 3 : ℝ) = (R ^ (2 / 3 : ℝ))⁻¹ := by
        rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by ring, Real.rpow_neg hR_pos.le]
      rw [hinv_eq] at h2
      exact lt_of_le_of_lt h2 ((inv_lt_comm₀ (Real.rpow_pos_of_pos hR_pos (2 / 3 : ℝ))
        (by norm_num : (0 : ℝ) < 1 / 100)).mpr (by rw [one_div, inv_inv]; exact hc2))
    let N : Nat := Nat.floor (R ^ (3 * θ / 2))
    have hN2 : 2 ≤ N := Nat.le_floor (le_trans (by norm_num)
      (le_trans hR2000 (Real.rpow_le_rpow_of_exponent_le hR_ge1 (by dsimp [δ]; linarith only [hθ0]))))
    have hNρ : (N : ℝ) ^ 4 * ρ ^ 3 ≤ 1 := by
      have h4 : (N : ℝ) ^ 4 ≤ R ^ (6 * θ) := by
        calc (N : ℝ) ^ 4 ≤ (R ^ (3 * θ / 2)) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hR_pos.le _)) 4
          _ = R ^ (6 * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
      have h3 : ρ ^ 3 = R ^ (-3 + 3 * θ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
      calc (N : ℝ) ^ 4 * ρ ^ 3 ≤ R ^ (6 * θ) * R ^ (-3 + 3 * θ) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hρ_pos.le 3)
        _ = R ^ (9 * θ - 3) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
        _ ≤ R ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hθ1])
        _ = 1 := Real.rpow_zero R
    let Q : Nat := Nat.ceil (R ^ 3)
    have hQ1 : 1 ≤ Q := Nat.one_le_cast.mp (le_trans (one_le_pow₀ hR_ge1) (Nat.le_ceil (R ^ 3)))
    have hRθ_big : (2 : ℝ) * 9 ^ 4 ≤ R ^ θ := by
      have h := pow_le_pow_left₀ (by norm_num) hR2000 40
      rw [← Real.rpow_natCast (R ^ δ) 40, ← Real.rpow_mul hR_pos.le,
        show (δ * ((40 : Nat) : ℝ)) = θ by dsimp [δ]; ring] at h
      exact le_trans (by norm_num : (2 : ℝ) * 9 ^ 4 ≤ (2000 : ℝ) ^ 40) h
    have hRθ2_ge2 : (2 : ℝ) ≤ R ^ (θ / 2) := by
      have h := pow_le_pow_left₀ (by norm_num) hR2000 20
      rw [← Real.rpow_natCast (R ^ δ) 20, ← Real.rpow_mul hR_pos.le,
        show (δ * ((20 : Nat) : ℝ)) = θ / 2 by dsimp [δ]; ring] at h
      exact le_trans (by norm_num : (2 : ℝ) ≤ (2000 : ℝ) ^ 20) h
    let r_star : Nat := Nat.floor (Real.log (R ^ θ / 2) / Real.log 9) + 1
    have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    have hr4 : 5 ≤ r_star := by
      have hl : (4 : ℝ) ≤ Real.log (R ^ θ / 2) / Real.log 9 := by
        rw [le_div_iff₀ hlog9, ← Real.log_rpow (by norm_num : (0 : ℝ) < 9) 4]
        have h9_4 : (9 : ℝ) ^ (4 : ℝ) = (9 : ℝ) ^ (4 : Nat) := Real.rpow_natCast 9 4
        exact Real.log_le_log (by norm_num) (by rw [h9_4]; linarith only [hRθ_big])
      have h4fl : 4 ≤ Nat.floor (Real.log (R ^ θ / 2) / Real.log 9) := Nat.le_floor (by exact_mod_cast hl)
      omega
    have hK_chain : (2 : ℝ) * (9 : ℝ) ^ (r_star - 1) ≤ R ^ θ := by
      have hl : ((r_star - 1 : Nat) : ℝ) * Real.log 9 ≤ Real.log (R ^ θ / 2) :=
        (le_div_iff₀ hlog9).mp (by simpa only [r_star, Nat.add_sub_cancel] using Nat.floor_le (div_nonneg
          (Real.log_nonneg (by linarith only [hRθ_big] : (1 : ℝ) ≤ R ^ θ / 2)) hlog9.le))
      have hp : (9 : ℝ) ^ (r_star - 1) ≤ R ^ θ / 2 := by
        calc (9 : ℝ) ^ (r_star - 1) = Real.exp (((r_star - 1 : Nat) : ℝ) * Real.log 9) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
          _ ≤ Real.exp (Real.log (R ^ θ / 2)) := Real.exp_le_exp.mpr hl
          _ = R ^ θ / 2 := Real.exp_log (div_pos (Real.rpow_pos_of_pos hR_pos θ) zero_lt_two)
      linarith only [hp]
    rcases jly26_greedy_chains_cover hd S κ rfl rfl hR_pos hgauss r_star (by omega) hK_chain with
      ⟨J, a, r, ha_spec, hsum_r, hcov, hrel⟩
    let t : Nat := (r_star - 1) / 4
    have ht1 : 1 ≤ t := by dsimp [t]; omega
    have h4t_le : 4 * t ≤ r_star - 1 := by dsimp [t]; omega
    have hr_star_le8t : r_star ≤ 8 * t := by dsimp [t]; omega
    have h32t : (3 : ℝ) ^ (2 * t) ≤ R ^ (θ / 4) := by
      have h9 : (9 : ℝ) ^ (r_star - 1) ≤ R ^ θ / 2 := by linarith only [hK_chain]
      have h4 : ((3 : ℝ) ^ (2 * t)) ^ 4 ≤ R ^ θ := by
        calc ((3 : ℝ) ^ (2 * t)) ^ 4 = (9 : ℝ) ^ (4 * t) := by
              rw [← pow_mul, show 2 * t * 4 = 2 * (4 * t) by ring, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
          _ ≤ (9 : ℝ) ^ (r_star - 1) := pow_le_pow_right₀ (by norm_num) h4t_le
          _ ≤ R ^ θ / 2 := h9
          _ ≤ R ^ θ := half_le_self (Real.rpow_nonneg hR_pos.le θ)
      calc (3 : ℝ) ^ (2 * t) = (((3 : ℝ) ^ (2 * t)) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_three,
              ← Real.rpow_mul zero_le_three, Nat.cast_ofNat, mul_assoc,
              mul_one_div_cancel zero_lt_four.ne', mul_one]
        _ ≤ (R ^ θ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (pow_nonneg (pow_nonneg zero_le_three _) _) h4 (by norm_num)
        _ = R ^ (θ / 4) := by rw [← Real.rpow_mul hR_pos.le, mul_one_div]
    have ht_pow : (2 : ℝ) * ((3 : ℝ) ^ (2 * t)) ^ 2 ≤ R ^ θ := by
      have h9 : (9 : ℝ) ^ (r_star - 1) ≤ R ^ θ / 2 := by linarith only [hK_chain]
      have hsq : ((3 : ℝ) ^ (2 * t)) ^ 2 ≤ (9 : ℝ) ^ (r_star - 1) := by
        rw [← pow_mul, show 2 * t * 2 = 2 * (2 * t) by ring, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) (by omega : 2 * t ≤ r_star - 1)
      linarith only [h9, hsq]
    have h3t_ub : (3 : ℝ) ^ t ≤ R ^ (θ / 8) := by
      have hsq : ((3 : ℝ) ^ t) ^ 2 ≤ R ^ (θ / 4) := by rw [← pow_mul, mul_comm t 2]; exact h32t
      calc (3 : ℝ) ^ t = (((3 : ℝ) ^ t) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_three,
              ← Real.rpow_mul zero_le_three, Nat.cast_ofNat, mul_assoc,
              mul_one_div_cancel zero_lt_two.ne', mul_one]
        _ ≤ (R ^ (θ / 4)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq zero_lt_half.le
        _ = R ^ (θ / 8) := by rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
    have h43Sκ : 43 * S * κ ≤ R ^ (-1 + θ) := by
      have hle := @rpow_gap_le R (27 * θ / 32) θ δ 215 hR_ge1
        (le_trans (by norm_num) hR2000) (by dsimp [δ]; linarith only [hθ0])
      have hmul := mul_le_mul_of_nonneg_left hS32_ub (by norm_num : (0 : ℝ) ≤ 215)
      calc 43 * S * κ = 215 * (S * Real.sqrt S) / R := by dsimp [κ]; ring
        _ ≤ R ^ θ / R := div_le_div_of_nonneg_right (le_trans hmul hle) hR_pos.le
        _ = R ^ (-1 + θ) := by rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hR_pos, add_comm]
    have h3t_43Sκ : (3 : ℝ) ^ t * (43 * S * κ) ≤ ρ / 2 := by
      have hgap := @rpow_gap_le R (θ / 8 + 27 * θ / 32) θ δ 430 hR_ge1
        (le_trans (by norm_num) hR2000) (by dsimp [δ]; linarith only [hθ0])
      have hrw : R ^ (θ / 8 + 27 * θ / 32) = R ^ (θ / 8) * R ^ (27 * θ / 32) :=
        Real.rpow_add hR_pos _ _
      have hm : (3 : ℝ) ^ t * (215 * (S * Real.sqrt S)) ≤ R ^ θ / 2 := by
        calc (3 : ℝ) ^ t * (215 * (S * Real.sqrt S))
            ≤ R ^ (θ / 8) * (215 * R ^ (27 * θ / 32)) :=
              mul_le_mul h3t_ub (mul_le_mul_of_nonneg_left hS32_ub (by norm_num))
                (mul_nonneg (by norm_num) (mul_nonneg hS_pos.le (Real.sqrt_nonneg _)))
                (Real.rpow_nonneg hR_pos.le _)
          _ = 215 * R ^ (θ / 8 + 27 * θ / 32) := by rw [hrw]; ring
          _ ≤ R ^ θ / 2 := by linarith only [hgap]
      calc (3 : ℝ) ^ t * (43 * S * κ) = (3 : ℝ) ^ t * (215 * (S * Real.sqrt S)) / R := by dsimp [κ]; ring
        _ ≤ (R ^ θ / 2) / R := div_le_div_of_nonneg_right hm hR_pos.le
        _ = ρ / 2 := by
            dsimp [ρ]
            rw [div_right_comm, div_eq_mul_inv (R ^ θ) R, ← Real.rpow_neg_one,
              ← Real.rpow_add hR_pos, add_comm θ (-1)]
    let errQ : ℝ := Real.sqrt (R ^ θ * (n : ℝ)) / (2 * (Q : ℝ))
    have herrQ_le : errQ ≤ 1 / (2 * R ^ 2) := by
      have hn2 : R ^ θ * (n : ℝ) ≤ R ^ 2 := by
        calc R ^ θ * (n : ℝ) ≤ R ^ θ * R ^ (θ / 2) := mul_le_mul_of_nonneg_left hn_bd (Real.rpow_nonneg hR_pos.le _)
          _ = R ^ (3 * θ / 2) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
          _ ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hθ1])
          _ = R ^ 2 := Real.rpow_natCast R 2
      have hs := le_trans (Real.sqrt_le_sqrt hn2) (by rw [Real.sqrt_sq hR_pos.le])
      calc errQ ≤ R / (2 * R ^ 3) :=
            div_le_div₀ hR_pos.le hs (mul_pos zero_lt_two (pow_pos hR_pos 3)) (by linarith only [Nat.le_ceil (R ^ 3)])
        _ = 1 / (2 * R ^ 2) := by
            rw [pow_succ' R 2, ← mul_assoc, mul_comm 2 R, mul_assoc, div_mul_cancel_left₀ hR_pos.ne', one_div]
    have herrQ_small : 14 * S * errQ < κ := by
      have h14S : 14 * S / (2 * R ^ 2) < 5 / R := by
        have hgap := @rpow_gap_le R (θ / 2 + 2 * δ) 1 δ 7 hR_ge1
          (le_trans (by norm_num) hR2000) (by dsimp [δ]; linarith only [hθ1])
        have h7S : 7 * S ≤ R := by
          have := mul_le_mul_of_nonneg_left hS_ub (by norm_num : (0 : ℝ) ≤ 7)
          rw [Real.rpow_one] at hgap; exact le_trans this hgap
        rw [div_lt_div_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos hR_pos)) hR_pos]
        have hmul : 14 * S * R ≤ 2 * R ^ 2 := by
          calc 14 * S * R = 2 * (7 * S) * R := by ring
            _ ≤ 2 * R * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7S zero_le_two) hR_pos.le
            _ = 2 * R ^ 2 := by rw [mul_assoc, ← sq]
        have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
        linarith only [hmul, hR2_pos]
      have hκ5 : 5 / R ≤ κ := by
        dsimp [κ]
        have hsqrt1 : 1 ≤ Real.sqrt S := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS_ge1
        exact div_le_div_of_nonneg_right (by linarith only [hsqrt1]) hR_pos.le
      have h14S_nn : 0 ≤ 14 * S := mul_nonneg (by norm_num) hS_pos.le
      calc 14 * S * errQ ≤ 14 * S * (1 / (2 * R ^ 2)) := mul_le_mul_of_nonneg_left herrQ_le h14S_nn
        _ = 14 * S / (2 * R ^ 2) := mul_one_div _ _
        _ < κ := lt_of_lt_of_le h14S hκ5
    have hnρ_κ : (n : ℝ) * ρ / (2 * (N : ℝ)) ≤ κ / 5 := by
      have hNh : R ^ (3 * θ / 2) / 2 ≤ (N : ℝ) := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith only [Nat.lt_floor_add_one (R ^ (3 * θ / 2)), this]
      have h1 : (n : ℝ) * ρ / (R ^ (3 * θ / 2)) ≤ 1 / R := by
        have hm := mul_le_mul_of_nonneg_right hn_bd hρ_pos.le
        rw [show ρ = R ^ (-1 + θ) from rfl, ← Real.rpow_add hR_pos,
          show θ / 2 + (-1 + θ) = 3 * θ / 2 - 1 by ring] at hm
        calc (n : ℝ) * ρ / R ^ (3 * θ / 2) ≤ R ^ (3 * θ / 2 - 1) / R ^ (3 * θ / 2) :=
              div_le_div_of_nonneg_right hm (Real.rpow_nonneg hR_pos.le _)
          _ = 1 / R := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos,
                show 3 * θ / 2 - 1 + -(3 * θ / 2) = -1 by ring, Real.rpow_neg_one, one_div]
      have hκ5 : 1 / R ≤ κ / 5 := by
        have hrw : κ / 5 = Real.sqrt S / R := by dsimp [κ]; ring
        rw [hrw]
        exact div_le_div_of_nonneg_right
          (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS_ge1 : 1 ≤ Real.sqrt S) hR_pos.le
      calc (n : ℝ) * ρ / (2 * (N : ℝ)) ≤ (n : ℝ) * ρ / R ^ (3 * θ / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) hρ_pos.le)
              (Real.rpow_pos_of_pos hR_pos _) (by linarith only [hNh])
        _ ≤ κ / 5 := le_trans h1 hκ5
    have hK_err : ∀ ℓ : Nat, ℓ < r_star → (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ errQ := by
      intro ℓ hℓ
      have h9 : (3 : ℝ) ^ ℓ ≤ Real.sqrt (R ^ θ) := by
        have hsq : ((3 : ℝ) ^ ℓ) ^ 2 ≤ R ^ θ := by
          rw [← pow_mul, mul_comm ℓ 2, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
          exact le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) (by omega : ℓ ≤ r_star - 1))
            (by linarith only [hK_chain, Real.rpow_pos_of_pos hR_pos θ])
        calc (3 : ℝ) ^ ℓ = Real.sqrt (((3 : ℝ) ^ ℓ) ^ 2) := (Real.sqrt_sq (pow_nonneg zero_le_three ℓ)).symm
          _ ≤ Real.sqrt (R ^ θ) := Real.sqrt_le_sqrt hsq
      have hmul : (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) ≤ Real.sqrt (R ^ θ * (n : ℝ)) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hR_pos.le θ)]
        exact mul_le_mul_of_nonneg_right h9 (Real.sqrt_nonneg _)
      exact div_le_div_of_nonneg_right hmul (mul_nonneg zero_le_two (Nat.cast_nonneg Q))
    have hK_full : ∀ ℓ : Nat, ℓ < r_star → (3 : ℝ) ^ ℓ * Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ 3 * κ := fun ℓ hℓ => by
      have herr := hK_err ℓ hℓ
      have herr_nn : 0 ≤ errQ := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg Q))
      have h1 : errQ ≤ 14 * S * errQ := le_mul_of_one_le_left herr_nn (by linarith only [hS_ge1])
      linarith only [herr, h1, herrQ_small, hκ_pos]
    have hqn_κ : Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) < κ := by
      have h0 := hK_err 0 (by omega); simp only [pow_zero, one_mul] at h0
      have herr_nn : 0 ≤ errQ := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg Q))
      have h1 : errQ ≤ 14 * S * errQ := le_mul_of_one_le_left herr_nn (by linarith only [hS_ge1])
      linarith only [h0, h1, herrQ_small]
    refine (fourier_chain_loop hd S κ errQ ρ rfl rfl hR_pos hκ_pos hS_ge1 hgauss hρ_pos hρ_lt
      hN2 hQ1 ht1 h4t_le herrQ_small hnρ_κ h3t_43Sκ (fun ℓ hℓ => hK_err ℓ hℓ) hK_full hqn_κ
      ht_pow a r ha_spec hsum_r hrel J le_rfl).elim fun stJ => ?_
    have hlog9_lt4 : Real.log 9 < 4 := by
      have he : (9 : ℝ) < Real.exp 4 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h1 4
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4
        linarith only [h4]
      have hlt := Real.log_lt_log (by norm_num) he
      rwa [Real.log_exp] at hlt
    have hlogR_lt : θ * Real.log R < 8 * (r_star : ℝ) := by
      have h1 : R ^ (θ / 2) ≤ R ^ θ / 2 := by
        have := mul_le_mul_of_nonneg_left hRθ2_ge2 (Real.rpow_pos_of_pos hR_pos (θ / 2)).le
        rw [← Real.rpow_add hR_pos, add_halves] at this
        linarith only [this]
      have h2 : (θ / 2) * Real.log R ≤ Real.log (R ^ θ / 2) := by
        calc (θ / 2) * Real.log R = Real.log (R ^ (θ / 2)) := (Real.log_rpow hR_pos (θ / 2)).symm
          _ ≤ Real.log (R ^ θ / 2) := Real.log_le_log (Real.rpow_pos_of_pos hR_pos _) h1
      have h3 : Real.log (R ^ θ / 2) / Real.log 9 < (r_star : ℝ) := by
        dsimp [r_star]; push_cast; exact Nat.lt_floor_add_one _
      have h4 : Real.log (R ^ θ / 2) < (r_star : ℝ) * Real.log 9 := (div_lt_iff₀ hlog9).mp h3
      have h5 : (r_star : ℝ) * Real.log 9 < 4 * (r_star : ℝ) := by
        simpa only [mul_comm] using mul_lt_mul_of_pos_right hlog9_lt4 (Nat.cast_pos.mpr (by omega : 0 < r_star))
      linarith only [h2, h4, h5]
    have hlogQ_ub : Real.log (Q : ℝ) ≤ 256 * (t : ℝ) / θ := by
      have hQ_ub : (Q : ℝ) ≤ R ^ 4 := by
        have hc : (Q : ℝ) < R ^ 3 + 1 := Nat.ceil_lt_add_one (pow_nonneg hR_pos.le 3)
        have h1R : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR_ge1
        have h2R : 2 * R ^ 3 ≤ R ^ 4 := by
          calc 2 * R ^ 3 ≤ R * R ^ 3 := mul_le_mul_of_nonneg_right hR_ge2 (pow_nonneg hR_pos.le 3)
            _ = R ^ 4 := by ring
        linarith only [hc, h1R, h2R]
      have hlogQ4 : Real.log (Q : ℝ) ≤ 4 * Real.log R := by
        calc Real.log (Q : ℝ) ≤ Real.log (R ^ 4) := Real.log_le_log (Nat.cast_pos.mpr hQ1) hQ_ub
          _ = 4 * Real.log R := by rw [Real.log_pow, Nat.cast_ofNat]
      have hr8t : (r_star : ℝ) ≤ 8 * (t : ℝ) := by
        rw [show (8 : ℝ) * (t : ℝ) = ((8 * t : Nat) : ℝ) by push_cast; rfl]
        exact Nat.cast_le.mpr hr_star_le8t
      have hlogR_t : Real.log R ≤ 64 * (t : ℝ) / θ := by
        rw [le_div_iff₀ hθ0]; linarith only [hlogR_lt, hr8t]
      calc Real.log (Q : ℝ) ≤ 4 * Real.log R := hlogQ4
        _ ≤ 4 * (64 * (t : ℝ) / θ) := mul_le_mul_of_nonneg_left hlogR_t zero_le_four
        _ = 256 * (t : ℝ) / θ := by ring
    have hW_card : (stJ.W.card : ℝ) < 14 * S :=
      jly26_dissociated_large_spectrum_card_le hd S rfl κ rfl hR_pos hgauss stJ.W stJ.W_spec stJ.W_dissoc
    have hnShort_t : (stJ.nShort : ℝ) * (t : ℝ) ≤ 14 * S := by
      have hwc : stJ.W.card = stJ.nShort * t := stJ.W_card
      have hr : (stJ.W.card : ℝ) = (stJ.nShort : ℝ) * (t : ℝ) := by rw [hwc, Nat.cast_mul]
      linarith only [hW_card, hr]
    have hcnt_all : ((stJ.nFull + stJ.nLong + stJ.nShort : Nat) : ℝ) * (t : ℝ) ≤ 28 * S := by
      have hfl : ((stJ.nFull + stJ.nLong : Nat) : ℝ) * (t : ℝ) ≤
          ((stJ.nFull * 4 + stJ.nLong : Nat) : ℝ) * (t : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact Nat.cast_le.mpr (by omega : stJ.nFull + stJ.nLong ≤ stJ.nFull * 4 + stJ.nLong)
      have hsr : ∑ i : Fin J, (r ⟨i.1, by omega⟩ : ℝ) < 14 * S := by
        simpa only [Nat.cast_sum] using hsum_r
      have hcast : ((stJ.nFull + stJ.nLong + stJ.nShort : Nat) : ℝ) * (t : ℝ) =
          ((stJ.nFull + stJ.nLong : Nat) : ℝ) * (t : ℝ) + (stJ.nShort : ℝ) * (t : ℝ) := by
        push_cast; ring
      have hcnt := stJ.cnt_le
      linarith only [hcnt, hfl, hnShort_t, hsr, hcast]
    have hlogB_ub : Real.log (stJ.S.B : ℝ) ≤ (42 + 7168 / θ) * S := by
      have hsr : ∑ i : Fin J, (r ⟨i.1, by omega⟩ : ℝ) < 14 * S := by
        simpa only [Nat.cast_sum] using hsum_r
      have hQterm : ((stJ.nFull + stJ.nLong + stJ.nShort : Nat) : ℝ) * Real.log (Q : ℝ) ≤
          (7168 / θ) * S := by
        calc ((stJ.nFull + stJ.nLong + stJ.nShort : Nat) : ℝ) * Real.log (Q : ℝ)
            ≤ ((stJ.nFull + stJ.nLong + stJ.nShort : Nat) : ℝ) * (256 * (t : ℝ) / θ) :=
              mul_le_mul_of_nonneg_left hlogQ_ub (Nat.cast_nonneg _)
          _ = (((stJ.nFull + stJ.nLong + stJ.nShort : Nat) : ℝ) * (t : ℝ)) * (256 / θ) := by ring
          _ ≤ (28 * S) * (256 / θ) := mul_le_mul_of_nonneg_right hcnt_all (div_nonneg (by norm_num) hθ0.le)
          _ = (7168 / θ) * S := by ring
      have hlogB := stJ.logB_le
      linarith only [hlogB, hsr, hQterm]
    have hC_le : 4 * (42 + 7168 / θ) ≤ C_θ := by
      dsimp [C_θ]
      have hdiv : 4 * (7168 / θ) ≤ 30000 / θ := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hθ0.le
      linarith only [hdiv]
    exact fourier_chain_conclude stJ.S.H stJ.b stJ.S.B a r
      (Nat.cast_pos.mpr (by have := stJ.S.B_pos; omega : 0 < stJ.S.B))
      (stJ.S.card_le_pow4 hρ_pos hNρ) stJ.b_mem stJ.b_app
      hR_pos hK_lb hS_ge1 hκ_pos h43Sκ hC_le hlogB_ub hsum_r hcov

private structure ShortSubspace (n : Nat) where
  d : Nat
  w : Fin d → Fin n → ℝ
  w_gs : ∀ i : Fin d, 0 < l2NormSq (gsVec w i.1 i.2)

private noncomputable def extractShortBasisLoop {n : Nat} (H : FiniteTorusSubgroup n) (B : ℝ)
    (d : Nat) (w : Fin d → Fin n → ℝ)
    (hw_mem : ∀ i : Fin d, torusFract (w i) ∈ H.elems)
    (hw_norm : ∀ i : Fin d, l2Norm (w i) ≤ B)
    (hw_gs : ∀ i : Fin d, 0 < l2NormSq (gsVec w i.1 i.2)) :
    { sb : ShortSubspace n //
      (∀ i : Fin sb.d, torusFract (sb.w i) ∈ H.elems ∧ l2Norm (sb.w i) ≤ B) ∧
      (∀ x : Fin n → ℝ, torusFract x ∈ H.elems → l2Norm x ≤ B → l2NormSq (perpGS sb.w x) = 0) } := by
  classical
  have hd_le : d ≤ n := gsVec_bessel_dim_le w hw_gs
  by_cases hdone : ∀ x : Fin n → ℝ, torusFract x ∈ H.elems → l2Norm x ≤ B → l2NormSq (perpGS w x) = 0
  · exact ⟨⟨d, w, hw_gs⟩, fun i => ⟨hw_mem i, hw_norm i⟩, hdone⟩
  · push Not at hdone
    let w₀ := Classical.choose hdone
    have hsp := Classical.choose_spec hdone
    let w' : Fin (d + 1) → Fin n → ℝ := fun j => if hj : j.1 < d then w ⟨j.1, hj⟩ else w₀
    have hw'_gs : ∀ i : Fin (d + 1), 0 < l2NormSq (gsVec w' i.1 i.2) := fun i => Fin.lastCases
      (by change 0 < l2NormSq (gsVec w' d _); rw [gsVec_extend_last w w₀]
          exact lt_of_le_of_ne (l2NormSq_nonneg _) (Ne.symm hsp.2.2))
      (fun j => by change 0 < l2NormSq (gsVec w' j.1 _); rw [gsVec_extend_lt w w₀ j.1 j.2]; exact hw_gs j) i
    have hd'_le : d + 1 ≤ n := gsVec_bessel_dim_le w' hw'_gs
    exact extractShortBasisLoop H B (d + 1) w'
      (fun i => by dsimp [w']; split_ifs with hi; exact hw_mem ⟨i.1, hi⟩; exact hsp.1)
      (fun i => by dsimp [w']; split_ifs with hi; exact hw_norm ⟨i.1, hi⟩; exact hsp.2.1) hw'_gs
termination_by n - d

private theorem l2NormSq_proj_add_perp {n d : Nat} (w : Fin d → Fin n → ℝ) (v : Fin n → ℝ) :
    l2NormSq (projGS w v) + l2NormSq (perpGS w v) = l2NormSq v := by
  have hdot : dotR (projGS w v) (perpGS w v) = 0 := by
    unfold projGS dotR
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := dotR_perpGS_gsVec w v i
    unfold dotR at h0
    have heq : ∑ k : Fin n,
        ((∑ j : Fin n, v j * gsVec w i.1 i.2 j) / l2NormSq (gsVec w i.1 i.2) * gsVec w i.1 i.2 k) *
          perpGS w v k =
        ((∑ j : Fin n, v j * gsVec w i.1 i.2 j) / l2NormSq (gsVec w i.1 i.2)) *
          ∑ k : Fin n, perpGS w v k * gsVec w i.1 i.2 k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq, h0, mul_zero]
  have heq : v = fun m => projGS w v m + perpGS w v m := funext fun m => by unfold perpGS; ring
  conv_rhs => rw [heq]
  unfold l2NormSq dotR at hdot ⊢
  calc ∑ i : Fin n, projGS w v i * projGS w v i + ∑ i : Fin n, perpGS w v i * perpGS w v i
      = ∑ i : Fin n, (projGS w v i * projGS w v i + perpGS w v i * perpGS w v i) +
          2 * ∑ i : Fin n, projGS w v i * perpGS w v i := by rw [Finset.sum_add_distrib, hdot]; ring
    _ = ∑ i : Fin n, (projGS w v i + perpGS w v i) * (projGS w v i + perpGS w v i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **JLY '26 Corollary 4.2.4 (`jly26_near_origin_subspace_extraction`):**
Fix `0 < θ ≤ 1 / 4`. There exist constants `C_θ > 0` and `R₀ ≥ 2` depending only on `θ` such that
whenever `R ≥ R₀`, `n ≤ R^{θ/2}`, `R^θ ≤ K ≤ R^{2 - 2θ}`, `Q ≥ R / 2` is an integer, and `μ`
is an `α`-dense piece of `γ` with Gaussian Fourier decay, there exist `d ≤ C_θ · S / log R`
grid-aligned basis vectors `η_i ∈ Q^{-1} ℤ^n ∩ [-1/2, 1/2)^n` whose real span approximates the
shortest lift `ζ~` of every near-origin large frequency `ζ ∈ Λ_K(μ)` (`‖ζ‖_{𝕋^n} ≤ 2 R^{-1+θ}`)
within Euclidean distance `10 R^{3θ/2} / (R √K)`. -/
theorem jly26_near_origin_subspace_extraction (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 4) :
    ∃ (C_θ R₀ : ℝ), 0 < C_θ ∧ 2 ≤ R₀ ∧
      ∀ {n : Nat} {μ γ : FinDist (Fin n → ℤ)} {R K α : ℝ} {Q : Nat},
        R₀ ≤ R → (n : ℝ) ≤ R ^ (θ / 2) → R ^ θ ≤ K → K ≤ R ^ (2 - 2 * θ) →
        R / 2 ≤ (Q : ℝ) → μ.IsDensePiece γ α →
        (∀ ζ : Fin n → ℝ, 5 * Real.sqrt (Real.log (2 / α) / Real.log 2) / R ≤ torusNorm ζ →
          ‖fourierHat γ ζ‖ ≤ Real.exp (-R ^ 2 * torusNorm ζ ^ 2 / 5)) →
        ∃ (d : Nat) (η : Fin d → Fin n → ℝ),
          (d : ℝ) ≤ C_θ * (Real.log (2 / α) / Real.log 2) / Real.log R ∧
          (∀ i : Fin d, ∀ m : Fin n,
            η i m ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ ∃ z : ℤ, η i m = (z : ℝ) / (Q : ℝ)) ∧
          ∀ ζ : Fin n → ℝ, ζ ∈ largeSpectrum μ K → torusNorm ζ ≤ 2 * R ^ (-1 + θ) →
            ∃ c : Fin d → ℝ,
              l2Norm (fun m => torusLift ζ m - ∑ i : Fin d, c i * η i m) ≤
                10 * R ^ (3 * θ / 2) / (R * Real.sqrt K) := by
  rcases jly26_fourier_subgroup_extraction θ hθ0 (by linarith only [hθ1]) with ⟨C1, R1, hC1, hR1, hextr⟩
  let R₀ : ℝ := max (max R1 10) (3 ^ (4 / θ))
  let C_θ : ℝ := 4 * C1 / θ
  refine ⟨C_θ, R₀, div_pos (mul_pos zero_lt_four hC1) hθ0,
    le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro n μ γ R K α Q hR_big hn_bd hK_lb hK_ub hQ_lb hd hgauss
  have hR_ge10 : 10 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_big
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_ge10
  have hR_ge1 : 1 ≤ R := le_trans (by norm_num : (1 : ℝ) ≤ 10) hR_ge10
  have hRθ4 : 3 ≤ R ^ (θ / 4) := by
    have hb : (3 : ℝ) ^ (4 / θ) ≤ R := le_trans (le_max_right _ _) hR_big
    have hp := Real.rpow_le_rpow (Real.rpow_pos_of_pos zero_lt_three (4 / θ)).le hb
      (div_nonneg hθ0.le zero_le_four)
    rw [← Real.rpow_mul zero_le_three, show (4 / θ) * (θ / 4) = 1 by field_simp [hθ0.ne'],
      Real.rpow_one] at hp
    exact hp
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hR_pos _) hK_lb
  have hlogR_pos : 0 < Real.log R := Real.log_pos (lt_of_lt_of_le (by norm_num) hR_ge10)
  rcases hextr (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR_big)
      hn_bd hd le_rfl hgauss with ⟨H, hH_card, hH_cov⟩
  let B : ℝ := 3 * R ^ (-θ / 2)
  have hB_pos : 0 < B := mul_pos zero_lt_three (Real.rpow_pos_of_pos hR_pos _)
  let res := extractShortBasisLoop H B 0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  let d := res.1.d
  let w := res.1.w
  have hw_gs := res.1.w_gs
  have hw_mem : ∀ i : Fin d, torusFract (w i) ∈ H.elems := fun i => (res.2.1 i).1
  have hw_norm : ∀ i : Fin d, l2Norm (w i) ≤ B := fun i => (res.2.1 i).2
  have hcomp := res.2.2
  have hd_le_n : d ≤ n := gsVec_bessel_dim_le w hw_gs
  have hd_bd : (d : ℝ) ≤ C_θ * (Real.log (2 / α) / Real.log 2) / Real.log R := by
    have hvol := subgroup_vol_bound H B hB_pos.le w hw_mem hw_norm hw_gs
    have hB_le : B ≤ R ^ (-θ / 4) := by
      have hm := mul_le_mul_of_nonneg_right hRθ4 (Real.rpow_nonneg hR_pos.le (-θ / 2))
      rw [← Real.rpow_add hR_pos, show θ / 4 + -θ / 2 = -θ / 4 by ring] at hm
      exact hm
    have h1 : (1 : ℝ) ≤ (H.elems.card : ℝ) * (R ^ (-θ / 4)) ^ d :=
      le_trans hvol (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB_pos.le hB_le d) (Nat.cast_nonneg _))
    have h2 : (R ^ (θ / 4)) ^ d ≤ (H.elems.card : ℝ) := by
      have hpos : 0 < (R ^ (θ / 4)) ^ d := pow_pos (Real.rpow_pos_of_pos hR_pos _) d
      have hinv : (R ^ (-θ / 4)) ^ d = ((R ^ (θ / 4)) ^ d)⁻¹ := by
        rw [← inv_pow]; congr 1; rw [show -θ / 4 = -(θ / 4) by ring, Real.rpow_neg hR_pos.le]
      rw [hinv, ← div_eq_mul_inv, one_le_div hpos] at h1
      exact h1
    have hpow : (R ^ (θ / 4)) ^ d ≤ Real.exp (C1 * (Real.log (2 / α) / Real.log 2)) :=
      le_trans h2 hH_card
    have hlog := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hR_pos _) d) hpow
    rw [Real.log_pow, Real.log_rpow hR_pos, Real.log_exp] at hlog
    rw [le_div_iff₀ hlogR_pos]
    have hmul : (d : ℝ) * (θ / 4) * Real.log R ≤ C1 * (Real.log (2 / α) / Real.log 2) := by
      linarith only [hlog]
    dsimp [C_θ]
    calc (d : ℝ) * Real.log R = (4 / θ) * ((d : ℝ) * (θ / 4) * Real.log R) := by
          field_simp [hθ0.ne']
      _ ≤ (4 / θ) * (C1 * (Real.log (2 / α) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_four hθ0.le)
      _ = 4 * C1 / θ * (Real.log (2 / α) / Real.log 2) := by ring
  let u : Fin d → Fin n → ℝ := fun i m => gsVec w i.1 i.2 m / l2Norm (gsVec w i.1 i.2)
  let η : Fin d → Fin n → ℝ := fun i => gridRound Q (fun m => u i m / 4)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le (div_pos hR_pos zero_lt_two) hQ_lb
  have hQ1 : 1 ≤ Q := Nat.one_le_cast.mp (le_trans (by linarith only [hR_ge10] : (1 : ℝ) ≤ R / 2) hQ_lb)
  have hu_norm : ∀ i : Fin d, l2Norm (u i) = 1 := fun i => by
    have hpos : 0 < l2Norm (gsVec w i.1 i.2) := Real.sqrt_pos.mpr (hw_gs i)
    have h1 : u i = fun m => (l2Norm (gsVec w i.1 i.2))⁻¹ * gsVec w i.1 i.2 m := funext fun m => by
      dsimp [u]; exact div_eq_inv_mul _ _
    rw [h1, l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  refine ⟨d, η, hd_bd, ?_, ?_⟩
  · intro i m
    refine ⟨?_, ⟨⌊(Q : ℝ) * (u i m / 4) + 1 / 2⌋, rfl⟩⟩
    have hum : |u i m| ≤ 1 := by simpa only [hu_norm i] using abs_le_l2Norm (u i) m
    have hum4 : -1 / 4 ≤ u i m / 4 ∧ u i m / 4 ≤ 1 / 4 := by
      have h := abs_le.mp hum; constructor <;> linarith only [h.1, h.2]
    have hfl1 : (⌊(Q : ℝ) * (u i m / 4) + 1 / 2⌋ : ℝ) ≤ (Q : ℝ) * (u i m / 4) + 1 / 2 := Int.floor_le _
    have hfl2 : (Q : ℝ) * (u i m / 4) + 1 / 2 < (⌊(Q : ℝ) * (u i m / 4) + 1 / 2⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hdiff : |η i m - u i m / 4| ≤ 1 / (2 * (Q : ℝ)) := by
      have hqfl : |(⌊(Q : ℝ) * (u i m / 4) + 1 / 2⌋ : ℝ) - (Q : ℝ) * (u i m / 4)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith only [hfl2], by linarith only [hfl1]⟩
      have heq : η i m - u i m / 4 = ((⌊(Q : ℝ) * (u i m / 4) + 1 / 2⌋ : ℝ) - (Q : ℝ) * (u i m / 4)) / (Q : ℝ) := by
        dsimp [η, gridRound]; rw [sub_div, mul_div_cancel_left₀ _ hQ_pos.ne']
      rw [heq, abs_div, abs_of_pos hQ_pos, ← div_div, div_le_div_iff_of_pos_right hQ_pos]
      exact hqfl
    have hQ10 : 1 / (2 * (Q : ℝ)) < 1 / 4 := by
      have : (5 : ℝ) ≤ (Q : ℝ) := by linarith only [hR_ge10, hQ_lb]
      rw [div_lt_div_iff₀ (mul_pos zero_lt_two hQ_pos) zero_lt_four]; linarith only [this]
    have hd := abs_le.mp hdiff
    exact ⟨by linarith only [hum4.1, hd.1, hQ10], by linarith only [hum4.2, hd.2, hQ10]⟩
  · intro ζ hζ_spec hζ_norm
    let m : Nat := Nat.floor (Real.sqrt (K / R ^ θ))
    have hm_ge1 : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ K / R ^ θ :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hR_pos θ)).mpr (by simpa only [one_mul] using hK_lb)
      exact Nat.le_floor (by push_cast; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ Real.sqrt (K / R ^ θ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hm_half : Real.sqrt (K / R ^ θ) / 2 ≤ (m : ℝ) := by
      have hlt : Real.sqrt (K / R ^ θ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith only [hlt, hm1]
    have hm_ub : (m : ℝ) ≤ R ^ (1 - 3 * θ / 2) := by
      have hdiv : K / R ^ θ ≤ R ^ (2 - 3 * θ) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos θ), ← Real.rpow_add hR_pos,
          show 2 - 3 * θ + θ = 2 - 2 * θ by ring]
        exact hK_ub
      have hsq := Real.sqrt_le_sqrt hdiv
      simp only [Real.sqrt_eq_rpow] at hsq
      rw [← Real.rpow_mul hR_pos.le, show (2 - 3 * θ) * (1 / 2 : ℝ) = 1 - 3 * θ / 2 by ring] at hsq
      exact le_trans hm_le (by simpa only [Real.sqrt_eq_rpow] using hsq)
    have hm_spec : (fun i => (m : ℝ) * ζ i) ∈ largeSpectrum μ (R ^ θ) := by
      have hm2 : ((m : ℝ) ^ 2) * (1 - ‖fourierHat μ ζ‖) ≤ R ^ (-θ) := by
        change 1 - 1 / K ≤ ‖fourierHat μ ζ‖ at hζ_spec
        have h1 : 1 - ‖fourierHat μ ζ‖ ≤ 1 / K := by linarith only [hζ_spec]
        have h2 : (m : ℝ) ^ 2 ≤ K / R ^ θ := by
          have := pow_le_pow_left₀ hm_pos.le hm_le 2
          rwa [Real.sq_sqrt (div_nonneg hK_pos.le (Real.rpow_pos_of_pos hR_pos θ).le)] at this
        have h3 : (m : ℝ) ^ 2 * (1 - ‖fourierHat μ ζ‖) ≤ (K / R ^ θ) * (1 / K) :=
          mul_le_mul h2 h1 (sub_nonneg.mpr (norm_fourierHat_le_one μ ζ))
            (div_nonneg hK_pos.le (Real.rpow_nonneg hR_pos.le θ))
        have h4 : (K / R ^ θ) * (1 / K) = R ^ (-θ) := by
          rw [Real.rpow_neg hR_pos.le, one_div, div_mul_eq_mul_div, mul_inv_cancel₀ hK_pos.ne', one_div]
        exact le_trans h3 h4.le
      have hmul := largeSpectrum_mul_int μ ζ (m : ℤ)
      have hm_cast : (fun i => ((m : ℤ) : ℝ) * ζ i) = fun i => (m : ℝ) * ζ i := by simp only [Int.cast_natCast]
      rw [hm_cast] at hmul
      push_cast at hmul
      change 1 - 1 / R ^ θ ≤ ‖fourierHat μ (fun i => (m : ℝ) * ζ i)‖
      rw [one_div, ← Real.rpow_neg hR_pos.le]; linarith only [hmul, hm2]
    rcases hH_cov _ hm_spec with ⟨h, hh, hdist_mh⟩
    let z : Fin n → ℝ := torusLift ζ
    have hz_norm : l2Norm z ≤ 2 * R ^ (-1 + θ) := by rwa [l2Norm_torusLift]
    have hdist_mz : torusDist (fun i => (m : ℝ) * z i) h ≤ R ^ (-1 + θ) := by
      have heq : torusDist (fun i => (m : ℝ) * z i) h = torusDist (fun i => (m : ℝ) * ζ i) h := by
        unfold torusDist
        have hk : (fun i => (m : ℝ) * z i - h i) = fun i => ((m : ℝ) * ζ i - h i) +
            ((-(m : ℤ) * ⌊ζ i + 1 / 2⌋ : ℤ) : ℝ) := funext fun i => by
          simp only [z, torusLift]; push_cast; ring
        rw [hk, torusNorm_add_int]
      rw [heq]; exact hdist_mh
    let h' : Fin n → ℝ := fun i => (m : ℝ) * z i - torusLift (fun j => (m : ℝ) * z j - h j) i
    have hh'_mem : torusFract h' ∈ H.elems := by
      have hk : h' = fun i => h i + ((⌊(m : ℝ) * z i - h i + 1 / 2⌋ : ℤ) : ℝ) := funext fun i => by
        simp only [h', torusLift]; ring
      rw [hk, torusFract_add_int, torusFract_eq_self (H.in_unit h hh)]; exact hh
    have hh'_err : l2Norm (fun i => (m : ℝ) * z i - h' i) ≤ R ^ (-1 + θ) := by
      have heq : (fun i => (m : ℝ) * z i - h' i) = torusLift (fun j => (m : ℝ) * z j - h j) :=
        funext fun i => sub_sub_cancel _ _
      rw [heq, l2Norm_torusLift]; exact hdist_mz
    have hh'_norm : l2Norm h' ≤ B := by
      have hm_z : l2Norm (fun i => (m : ℝ) * z i) ≤ 2 * R ^ (-θ / 2) := by
        rw [l2Norm_smul, abs_of_pos hm_pos]
        calc (m : ℝ) * l2Norm z ≤ R ^ (1 - 3 * θ / 2) * (2 * R ^ (-1 + θ)) :=
              mul_le_mul hm_ub hz_norm (l2Norm_nonneg _) (Real.rpow_nonneg hR_pos.le _)
          _ = 2 * (R ^ (1 - 3 * θ / 2) * R ^ (-1 + θ)) := mul_left_comm _ 2 _
          _ = 2 * R ^ (-θ / 2) := by rw [← Real.rpow_add hR_pos]; congr 2; ring
      have h1θ : R ^ (-1 + θ) ≤ R ^ (-θ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hθ1])
      have heq : h' = fun i => (m : ℝ) * z i + -(fun j => (m : ℝ) * z j - h' j) i :=
        funext fun i => by ring
      have htri := l2Norm_add_le (fun i => (m : ℝ) * z i) (fun i => -((m : ℝ) * z i - h' i))
      have hneg : l2Norm (fun i => -((m : ℝ) * z i - h' i)) = l2Norm (fun i => (m : ℝ) * z i - h' i) := by
        simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using
          l2Norm_smul (-1) (fun i => (m : ℝ) * z i - h' i)
      rw [← heq] at htri; linarith only [htri, hneg, hm_z, hh'_err, h1θ]
    have hh'_perp : l2NormSq (perpGS w h') = 0 := hcomp h' hh'_mem hh'_norm
    have hh'_proj : h' = projGS w h' := funext fun k => by
      have h0 : perpGS w h' k = 0 := by
        have hle := abs_le_l2Norm (perpGS w h') k
        have hln : l2Norm (perpGS w h') = 0 := by simp only [l2Norm, hh'_perp, Real.sqrt_zero]
        rw [hln] at hle; exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      unfold perpGS at h0; exact eq_of_sub_eq_zero h0
    have hperp_z : l2Norm (perpGS w z) ≤ R ^ (-1 + θ) / (m : ℝ) := by
      let y : Fin n → ℝ := fun k => (m : ℝ)⁻¹ * h' k
      let q_err : Fin n → ℝ := fun k => projGS w z k - y k
      have hy_span : y = fun k => ∑ i : Fin d,
          ((m : ℝ)⁻¹ * (dotR h' (gsVec w i.1 i.2) / l2NormSq (gsVec w i.1 i.2))) *
            gsVec w i.1 i.2 k := funext fun k => by
        dsimp [y]; conv_lhs => rw [hh'_proj]
        unfold projGS; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      have hdot0 : dotR (perpGS w z) q_err = 0 := by
        have hp1 := dotR_perpGS_gsVec w z
        have hq1 : dotR (perpGS w z) (projGS w z) = 0 := by
          unfold projGS dotR; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h0 := hp1 i; unfold dotR at h0
          have heq : ∑ k : Fin n, perpGS w z k *
              ((∑ j : Fin n, z j * gsVec w i.1 i.2 j) / l2NormSq (gsVec w i.1 i.2) * gsVec w i.1 i.2 k) =
              ((∑ j : Fin n, z j * gsVec w i.1 i.2 j) / l2NormSq (gsVec w i.1 i.2)) *
                ∑ k : Fin n, perpGS w z k * gsVec w i.1 i.2 k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
          rw [heq, h0, mul_zero]
        have hq2 : dotR (perpGS w z) y = 0 := by
          rw [hy_span]; unfold dotR; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          have h0 := hp1 i; unfold dotR at h0
          have heq : ∑ k : Fin n, perpGS w z k *
              ((m : ℝ)⁻¹ * ((∑ j : Fin n, h' j * gsVec w i.1 i.2 j) / l2NormSq (gsVec w i.1 i.2)) *
                gsVec w i.1 i.2 k) =
              ((m : ℝ)⁻¹ * ((∑ j : Fin n, h' j * gsVec w i.1 i.2 j) / l2NormSq (gsVec w i.1 i.2))) *
                ∑ k : Fin n, perpGS w z k * gsVec w i.1 i.2 k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
          rw [heq, h0, mul_zero]
        unfold dotR at hq1 hq2 ⊢
        simp_rw [q_err, mul_sub, Finset.sum_sub_distrib, hq1, hq2, sub_zero]
      have hsq_pyth : l2NormSq (fun k => z k - y k) = l2NormSq (perpGS w z) + l2NormSq q_err := by
        have hdiff : (fun k => z k - y k) = fun k => perpGS w z k + q_err k := funext fun k => by
          unfold perpGS; dsimp [q_err]; ring
        rw [hdiff]
        unfold l2NormSq dotR at hdot0 ⊢
        calc ∑ i : Fin n, (perpGS w z i + q_err i) * (perpGS w z i + q_err i)
            = ∑ i : Fin n, (perpGS w z i * perpGS w z i + q_err i * q_err i) +
                2 * ∑ i : Fin n, perpGS w z i * q_err i := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = l2NormSq (perpGS w z) + l2NormSq q_err := by
              rw [hdot0, mul_zero, add_zero, Finset.sum_add_distrib]; rfl
      have hle_sq : l2NormSq (perpGS w z) ≤ l2NormSq (fun k => z k - y k) := by
        linarith only [hsq_pyth, l2NormSq_nonneg q_err]
      have hnorm_y : l2Norm (fun k => z k - y k) ≤ R ^ (-1 + θ) / (m : ℝ) := by
        have hsm : (fun k => z k - y k) = fun k => (m : ℝ)⁻¹ * ((m : ℝ) * z k - h' k) :=
          funext fun k => by dsimp [y]; conv_rhs => rw [mul_sub, inv_mul_cancel_left₀ hm_pos.ne']
        rw [hsm, l2Norm_smul, abs_of_pos (inv_pos.mpr hm_pos)]
        calc (m : ℝ)⁻¹ * l2Norm (fun i => (m : ℝ) * z i - h' i) ≤ (m : ℝ)⁻¹ * R ^ (-1 + θ) :=
              mul_le_mul_of_nonneg_left hh'_err (inv_pos.mpr hm_pos).le
          _ = R ^ (-1 + θ) / (m : ℝ) := inv_mul_eq_div _ _
      exact le_trans (Real.sqrt_le_sqrt hle_sq) hnorm_y
    have hperp_bd : l2Norm (perpGS w z) ≤ 2 * R ^ (3 * θ / 2) / (R * Real.sqrt K) := by
      have h1 : R ^ (-1 + θ) / (m : ℝ) ≤ R ^ (-1 + θ) / (Real.sqrt (K / R ^ θ) / 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hR_pos.le _)
          (div_pos (Real.sqrt_pos.mpr (div_pos hK_pos (Real.rpow_pos_of_pos hR_pos θ))) zero_lt_two) hm_half
      have h2 : R ^ (-1 + θ) / (Real.sqrt (K / R ^ θ) / 2) =
          2 * R ^ (3 * θ / 2) / (R * Real.sqrt K) := by
        have hsR : Real.sqrt (R ^ θ) = R ^ (θ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR_pos.le, mul_one_div]
        rw [Real.sqrt_div hK_pos.le, hsR]
        rw [show R ^ (-1 + θ) = R ^ θ / R by
          rw [div_eq_mul_inv (R ^ θ) R, ← Real.rpow_neg_one R, ← Real.rpow_add hR_pos, add_comm]]
        have heq_p : R ^ θ * R ^ (θ / 2) = R ^ (3 * θ / 2) := by
          rw [← Real.rpow_add hR_pos]; congr 1; ring
        field_simp [hR_pos.ne', (Real.sqrt_pos.mpr hK_pos).ne']
        rw [show θ * 3 / 2 = 3 * θ / 2 by ring, heq_p]
      exact le_trans hperp_z (le_trans h1 h2.le)
    let coeff : Fin d → ℝ := fun i => dotR z (u i)
    refine ⟨fun i => 4 * coeff i, ?_⟩
    have hproj_u : projGS w z = fun m => ∑ i : Fin d, coeff i * u i m := by
      funext k; unfold projGS
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnp : 0 < l2Norm (gsVec w i.1 i.2) := Real.sqrt_pos.mpr (hw_gs i)
      have hsq : l2NormSq (gsVec w i.1 i.2) = l2Norm (gsVec w i.1 i.2) ^ 2 :=
        (l2Norm_sq _).symm
      have hd_eq : dotR z (u i) = dotR z (gsVec w i.1 i.2) / l2Norm (gsVec w i.1 i.2) := by
        unfold dotR; dsimp [u]; simp_rw [← mul_div_assoc, ← Finset.sum_div]
      dsimp [coeff, u]; rw [hd_eq, hsq]; field_simp [hnp.ne']
    have hcoeff_sq : ∑ i : Fin d, coeff i ^ 2 = l2NormSq (projGS w z) := by
      rw [hproj_u]; unfold l2NormSq dotR
      have hdot_u : ∀ i j : Fin d, i ≠ j → dotR (u i) (u j) = 0 := fun i j hij => by
        unfold dotR; dsimp [u]
        have h0 := gsVec_orth w i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h))
        unfold dotR at h0
        have heq : ∑ k : Fin n, (gsVec w i.1 i.2 k / l2Norm (gsVec w i.1 i.2)) *
            (gsVec w j.1 j.2 k / l2Norm (gsVec w j.1 j.2)) =
            (∑ k : Fin n, gsVec w i.1 i.2 k * gsVec w j.1 j.2 k) /
              (l2Norm (gsVec w i.1 i.2) * l2Norm (gsVec w j.1 j.2)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => div_mul_div_comm _ _ _ _
        rw [heq, h0, zero_div]
      have h1 : ∀ i : Fin d, dotR (u i) (u i) = 1 := fun i => by
        have hsq := l2Norm_sq (u i)
        rw [hu_norm i, one_pow] at hsq
        exact hsq.symm
      symm
      calc ∑ k : Fin n, (∑ i : Fin d, coeff i * u i k) * (∑ j : Fin d, coeff j * u j k)
          = ∑ i : Fin d, ∑ j : Fin d, (coeff i * coeff j) * dotR (u i) (u j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold dotR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => mul_mul_mul_comm _ _ _ _
        _ = ∑ i : Fin d, (coeff i * coeff i) * 1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), h1 i]
            have htail : ∑ j ∈ Finset.univ.erase i, (coeff i * coeff j) * dotR (u i) (u j) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [hdot_u i j (Finset.ne_of_mem_erase hj).symm, mul_zero]
            rw [htail, add_zero]
        _ = ∑ i : Fin d, coeff i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [mul_one, sq]
    have hcoeff_l1 : ∑ i : Fin d, |coeff i| ≤ Real.sqrt (d : ℝ) * (2 * R ^ (-1 + θ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ => (1 : ℝ)) (fun i => |coeff i|)
      have hsq : (∑ i : Fin d, |coeff i|) ^ 2 ≤ (d : ℝ) * (2 * R ^ (-1 + θ)) ^ 2 := by
        have hproj_le : l2NormSq (projGS w z) ≤ l2NormSq z := by
          linarith only [l2NormSq_proj_add_perp w z, l2NormSq_nonneg (perpGS w z)]
        have hz_sq : l2NormSq z ≤ (2 * R ^ (-1 + θ)) ^ 2 := by
          rw [← l2Norm_sq z]
          exact sq_le_sq' (le_trans (neg_nonpos.mpr (mul_nonneg zero_le_two (Real.rpow_nonneg hR_pos.le _)))
            (l2Norm_nonneg z)) hz_norm
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at hcs
        rw [hcoeff_sq] at hcs
        exact le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hproj_le hz_sq) (Nat.cast_nonneg d))
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (mul_nonneg zero_le_two (Real.rpow_nonneg hR_pos.le _))] at hs
    have hη_err : ∀ i : Fin d, l2Norm (fun k => u i k / 4 - η i k) ≤ Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) :=
      fun i => l2Norm_sub_gridRound_le Q hQ1 (fun k => u i k / 4)
    have hsum_err : l2Norm (fun k => projGS w z k - ∑ i : Fin d, (4 * coeff i) * η i k) ≤
        8 * R ^ (3 * θ / 2) / (R * Real.sqrt K) := by
      have hdiff : (fun k => projGS w z k - ∑ i : Fin d, (4 * coeff i) * η i k) =
          fun k => ∑ i : Fin d, (4 * coeff i) * (u i k / 4 - η i k) := funext fun k => by
        rw [hproj_u, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have htri := l2Norm_sum_le Finset.univ (fun i k => (4 * coeff i) * (u i k / 4 - η i k))
      rw [hdiff]
      have hterm : ∑ i : Fin d, l2Norm (fun k => (4 * coeff i) * (u i k / 4 - η i k)) ≤
          (4 * (∑ i : Fin d, |coeff i|)) * (Real.sqrt (n : ℝ) / (2 * (Q : ℝ))) := by
        calc ∑ i : Fin d, l2Norm (fun k => (4 * coeff i) * (u i k / 4 - η i k))
            = ∑ i : Fin d, (4 * |coeff i|) * l2Norm (fun k => u i k / 4 - η i k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [l2Norm_smul, abs_mul, abs_of_pos zero_lt_four]
          _ ≤ ∑ i : Fin d, (4 * |coeff i|) * (Real.sqrt (n : ℝ) / (2 * (Q : ℝ))) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hη_err i) (mul_nonneg zero_le_four (abs_nonneg _))
          _ = (4 * (∑ i : Fin d, |coeff i|)) * (Real.sqrt (n : ℝ) / (2 * (Q : ℝ))) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hdn : Real.sqrt (d : ℝ) * Real.sqrt (n : ℝ) ≤ R ^ (θ / 2) := by
        have hd_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
        have h1 : Real.sqrt (d : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hd_n
        calc Real.sqrt (d : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          _ ≤ R ^ (θ / 2) := hn_bd
      have hK_le_R2 : Real.sqrt K ≤ R := by
        have h1 : K ≤ R ^ 2 := le_trans hK_ub
          (le_trans (Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hθ0] : 2 - 2 * θ ≤ 2))
            (by rw [Real.rpow_two]))
        calc Real.sqrt K ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h1
          _ = R := Real.sqrt_sq hR_pos.le
      have h8_step : (4 * (Real.sqrt (d : ℝ) * (2 * R ^ (-1 + θ)))) * (Real.sqrt (n : ℝ) / R) ≤
          8 * R ^ (3 * θ / 2) / (R * Real.sqrt K) := by
        have hnum : (4 * (Real.sqrt (d : ℝ) * (2 * R ^ (-1 + θ)))) * (Real.sqrt (n : ℝ) / R) =
            8 * (Real.sqrt (d : ℝ) * Real.sqrt (n : ℝ)) * R ^ (-1 + θ) / R := by ring
        rw [hnum]
        have hm1 : 8 * (Real.sqrt (d : ℝ) * Real.sqrt (n : ℝ)) * R ^ (-1 + θ) / R ≤
            8 * R ^ (θ / 2) * R ^ (-1 + θ) / R :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn (by norm_num))
              (Real.rpow_nonneg hR_pos.le _)) hR_pos.le
        have hm2 : 8 * R ^ (θ / 2) * R ^ (-1 + θ) / R = 8 * R ^ (3 * θ / 2) / (R * R) := by
          have hrw : R ^ (θ / 2) * R ^ (-1 + θ) = R ^ (3 * θ / 2) / R := by
            rw [← Real.rpow_add hR_pos, div_eq_mul_inv (R ^ (3 * θ / 2)) R, ← Real.rpow_neg_one R,
              ← Real.rpow_add hR_pos]
            congr 1; ring
          rw [mul_assoc, hrw]; ring
        have hm3 : 8 * R ^ (3 * θ / 2) / (R * R) ≤ 8 * R ^ (3 * θ / 2) / (R * Real.sqrt K) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _))
            (mul_pos hR_pos (Real.sqrt_pos.mpr hK_pos)) (mul_le_mul_of_nonneg_left hK_le_R2 hR_pos.le)
        exact le_trans hm1 (le_trans hm2.le hm3)
      have hQ_r : R ≤ 2 * (Q : ℝ) := by linarith only [hQ_lb]
      have hdiv_Q : Real.sqrt (n : ℝ) / (2 * (Q : ℝ)) ≤ Real.sqrt (n : ℝ) / R :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hR_pos hQ_r
      have h2 := mul_le_mul hcoeff_l1 hdiv_Q
        (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg Q)))
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (Real.rpow_nonneg hR_pos.le _)))
      have h3 : (4 * (∑ i : Fin d, |coeff i|)) * (Real.sqrt (n : ℝ) / (2 * (Q : ℝ))) ≤
          (4 * (Real.sqrt (d : ℝ) * (2 * R ^ (-1 + θ)))) * (Real.sqrt (n : ℝ) / R) := by
        rw [mul_assoc 4, mul_assoc 4]
        exact mul_le_mul_of_nonneg_left h2 zero_le_four
      exact le_trans htri (le_trans hterm (le_trans h3 h8_step))
    have hfin_tri := l2Norm_add_le (perpGS w z) (fun k => projGS w z k - ∑ i : Fin d, (4 * coeff i) * η i k)
    have hsum_eq : (fun k => perpGS w z k + (projGS w z k - ∑ i : Fin d, (4 * coeff i) * η i k)) =
        fun k => z k - ∑ i : Fin d, (4 * coeff i) * η i k := funext fun k => by
      unfold perpGS; ring
    rw [hsum_eq] at hfin_tri
    have h10 : 2 * R ^ (3 * θ / 2) / (R * Real.sqrt K) + 8 * R ^ (3 * θ / 2) / (R * Real.sqrt K) =
        10 * R ^ (3 * θ / 2) / (R * Real.sqrt K) := by ring
    change (l2Norm fun m => torusLift ζ m - ∑ i : Fin d, (4 * coeff i) * η i m) ≤
        l2Norm (perpGS w z) + l2Norm fun k => projGS w z k - ∑ i : Fin d, (4 * coeff i) * η i k at hfin_tri
    exact le_trans hfin_tri (le_trans (add_le_add hperp_bd hsum_err) h10.le)

/-- **JLY '26 Corollary 4.3.3 (`jly26_convolution_spectrum_structure`):**
For an `M`-fold convolution `ν = μ₁ * ... * μ_M` of `α_i`-dense pieces of `γ` with `∏ α_i ≥ α^M`,
if `γ` is symmetric and `γ * γ ≤ 4 γ_wide` (`γ_wide` having Gaussian Fourier decay at scale `√2 R`),
then:
1. every frequency with `|ν̂(ζ)| ≥ exp(-M / K)` lies within `R^{-1+θ}` of a finite subgroup
   `H ≤ 𝕋^n` of order `|H| ≤ exp(C_θ · log₂(2 / α))`;
2. when `K ≤ R^{2 - 2θ}`, near-origin large frequencies (`‖ζ‖_{𝕋^n} ≤ R^{-1+θ}`) lie within
   `20 R^{3θ/2} / (R √K)` of the span of `d ≤ C_θ · S / log R` vectors in `R^{-1} ℤ^n ∩ [-1/2, 1/2)^n`. -/
theorem jly26_convolution_spectrum_structure (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 4) :
    ∃ (C_θ : ℝ) (R₀ : Nat), 0 < C_θ ∧ 10 ≤ R₀ ∧
      ∀ {n M : Nat} (_hM : 0 < M) {R : Nat} {K α : ℝ}
        {μs : Fin M → FinDist (Fin n → ℤ)} {γ γ_wide : FinDist (Fin n → ℤ)} {αs : Fin M → ℝ},
        R₀ ≤ R → (n : ℝ) ≤ (R : ℝ) ^ (θ / 2) → 8 * (R : ℝ) ^ θ ≤ K →
        0 < α → α ≤ 1 → (∀ i, (μs i).IsDensePiece γ (αs i)) → α ^ M ≤ ∏ i : Fin M, αs i →
        (∀ x, γ.prob (-x) = γ.prob x) → (γ.conv γ).IsDensePiece γ_wide (1 / 4) →
        (∀ ζ : Fin n → ℝ,
          5 * Real.sqrt (Real.log (2 / (α ^ 4 / 4)) / Real.log 2) / (Real.sqrt 2 * (R : ℝ)) ≤ torusNorm ζ →
          ‖fourierHat γ_wide ζ‖ ≤ Real.exp (-(Real.sqrt 2 * (R : ℝ)) ^ 2 * torusNorm ζ ^ 2 / 5)) →
        (∃ H : FiniteTorusSubgroup n,
          (H.elems.card : ℝ) ≤ Real.exp (C_θ * (Real.log (2 / α) / Real.log 2)) ∧
          ∀ ζ : Fin n → ℝ, Real.exp (-(M : ℝ) / K) ≤ ‖fourierHat (FinDist.convFin M μs) ζ‖ →
            ∃ h ∈ H.elems, torusDist ζ h ≤ (R : ℝ) ^ (-1 + θ)) ∧
        (K ≤ (R : ℝ) ^ (2 - 2 * θ) →
          ∃ (d : Nat) (η : Fin d → Fin n → ℝ),
            (d : ℝ) ≤ C_θ * (Real.log (2 / α) / Real.log 2) / Real.log (R : ℝ) ∧
            (∀ i : Fin d, ∀ m : Fin n,
              η i m ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ ∃ z : ℤ, η i m = (z : ℝ) / (R : ℝ)) ∧
            ∀ ζ : Fin n → ℝ,
              Real.exp (-(M : ℝ) / K) ≤ ‖fourierHat (FinDist.convFin M μs) ζ‖ →
              torusNorm ζ ≤ (R : ℝ) ^ (-1 + θ) →
              ∃ c : Fin d → ℝ,
                l2Norm (fun m => torusLift ζ m - ∑ i : Fin d, c i * η i m) ≤
                  20 * (R : ℝ) ^ (3 * θ / 2) / ((R : ℝ) * Real.sqrt K)) := by
  rcases jly26_fourier_subgroup_extraction θ hθ0 (by linarith only [hθ1]) with ⟨C1, R1, hC1, hR1, hextr⟩
  rcases jly26_near_origin_subspace_extraction θ hθ0 hθ1 with ⟨C2, R2, hC2, hR2, hsub⟩
  let R₀ : Nat := Nat.ceil (max (max R1 R2) 10)
  let C_θ : ℝ := 4 * max C1 C2
  refine ⟨C_θ, R₀, mul_pos zero_lt_four (lt_max_of_lt_left hC1), ?_, ?_⟩
  · exact_mod_cast (le_trans (le_max_right _ _) (Nat.le_ceil _) : (10 : ℝ) ≤ (R₀ : ℝ))
  intro n M hM R K α μs γ γ_wide αs hR_big hn_bd hK_lb hα0 hα1 hdense hprod hsym hdbl hgauss
  rcases jly26_convolution_symmetrization hM μs γ γ_wide hsym hdbl αs α hα0 hα1 hdense hprod with
    ⟨I, hI, _, hsym_dense, hspec_sym⟩
  let μ_sym := FinDist.avgSymmetrize μs I hI
  let R' : ℝ := Real.sqrt 2 * (R : ℝ)
  have hR_ge10 : (10 : ℝ) ≤ (R : ℝ) := by
    have h1 : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_big
    have h2 : (10 : ℝ) ≤ (R₀ : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    exact le_trans h2 h1
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR_ge10
  have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two, one_pow]; exact one_le_two
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hR_le_R' : (R : ℝ) ≤ R' := le_mul_of_one_le_left hR_pos.le h1_le_sq2
  have hR'_ge1 : R1 ≤ R' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_trans (Nat.le_ceil _) (by exact_mod_cast hR_big)) hR_le_R')
  have hR'_ge2 : R2 ≤ R' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_trans (Nat.le_ceil _) (by exact_mod_cast hR_big)) hR_le_R')
  have hn_R' : (n : ℝ) ≤ R' ^ (θ / 2) := le_trans hn_bd
    (Real.rpow_le_rpow hR_pos.le hR_le_R' (div_nonneg hθ0.le zero_le_two))
  have hK_pos : 0 < K := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR_pos θ)) hK_lb
  have h2Rθ : (R' : ℝ) ^ θ ≤ K / 4 := by
    have hsq2 : Real.sqrt 2 ^ θ ≤ 2 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le h1_le_sq2 (by linarith only [hθ1] : θ ≤ 1))
        (by rw [Real.rpow_one]; exact hsq2_le2)
    rw [show R' ^ θ = Real.sqrt 2 ^ θ * (R : ℝ) ^ θ by
      dsimp [R']; exact Real.mul_rpow (Real.sqrt_nonneg 2) hR_pos.le]
    have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hR_pos.le θ)
    linarith only [hm, hK_lb]
  have hS_cmp : Real.log (2 / (α ^ 4 / 4)) / Real.log 2 ≤ 4 * (Real.log (2 / α) / Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [show 4 * (Real.log (2 / α) / Real.log 2) = Real.log ((2 / α) ^ 4) / Real.log 2 by
      rw [Real.log_pow, Nat.cast_ofNat, mul_div_assoc]]
    refine div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos zero_lt_two (div_pos (pow_pos hα0 4) zero_lt_four)) ?_) hlog2.le
    rw [show (2 / α) ^ 4 = 16 / α ^ 4 by ring, show 2 / (α ^ 4 / 4) = 8 / α ^ 4 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hα0.le 4)
  have hS_nn : 0 ≤ Real.log (2 / α) / Real.log 2 := by
    refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos one_lt_two).le
    rw [le_div_iff₀ hα0]; linarith only [hα1, hα0]
  have hmem_spec : ∀ ζ, Real.exp (-(M : ℝ) / K) ≤ ‖fourierHat (FinDist.convFin M μs) ζ‖ →
      ζ ∈ largeSpectrum μ_sym (K / 4) := fun ζ hζ => by
    have hre := hspec_sym K ζ hK_pos hζ
    have hnorm := le_trans hre (Complex.re_le_norm _)
    change 1 - 1 / (K / 4) ≤ ‖fourierHat μ_sym ζ‖
    linarith only [hnorm, show (1 : ℝ) / (K / 4) = 4 / K by ring]
  constructor
  · rcases hextr hR'_ge1 hn_R' hsym_dense h2Rθ hgauss with ⟨H, hH_card, hH_cov⟩
    refine ⟨H, le_trans hH_card (Real.exp_le_exp.mpr ?_), fun ζ hζ => ?_⟩
    · have h1 : C1 * (Real.log (2 / (α ^ 4 / 4)) / Real.log 2) ≤ C1 * (4 * (Real.log (2 / α) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hS_cmp hC1.le
      have h2 : 4 * C1 ≤ C_θ := mul_le_mul_of_nonneg_left (le_max_left C1 C2) zero_le_four
      have h3 := mul_le_mul_of_nonneg_right h2 hS_nn
      linarith only [h1, h3]
    · rcases hH_cov ζ (hmem_spec ζ hζ) with ⟨h, hh, hdist⟩
      exact ⟨h, hh, le_trans hdist (Real.rpow_le_rpow_of_nonpos hR_pos hR_le_R' (by linarith only [hθ1]))⟩
  · intro hK_ub
    have hKR' : K / 4 ≤ R' ^ (2 - 2 * θ) := by
      have h1 : (R : ℝ) ^ (2 - 2 * θ) ≤ R' ^ (2 - 2 * θ) :=
        Real.rpow_le_rpow hR_pos.le hR_le_R' (by linarith only [hθ1])
      linarith only [hK_ub, h1, Real.rpow_pos_of_pos hR_pos (2 - 2 * θ)]
    have hQR' : R' / 2 ≤ (R : ℝ) := by
      dsimp [R']
      exact (div_le_iff₀ zero_lt_two).mpr
        (by rw [mul_comm (Real.sqrt 2)]; exact mul_le_mul_of_nonneg_left hsq2_le2 hR_pos.le)
    rcases hsub hR'_ge2 hn_R' h2Rθ hKR' hQR' hsym_dense hgauss with ⟨d, η, hd_bd, hη_grid, hη_dist⟩
    refine ⟨d, η, ?_, hη_grid, fun ζ hζ hζ_norm => ?_⟩
    · have hlog_le : Real.log (R : ℝ) ≤ Real.log R' := Real.log_le_log hR_pos hR_le_R'
      have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (lt_of_lt_of_le (by norm_num) hR_ge10)
      have h1 : C2 * (Real.log (2 / (α ^ 4 / 4)) / Real.log 2) / Real.log R' ≤
          (4 * C2) * (Real.log (2 / α) / Real.log 2) / Real.log (R : ℝ) := by
        rw [show (4 * C2) * (Real.log (2 / α) / Real.log 2) =
            C2 * (4 * (Real.log (2 / α) / Real.log 2)) by ring]
        exact div_le_div₀ (mul_nonneg hC2.le (mul_nonneg zero_le_four hS_nn))
          (mul_le_mul_of_nonneg_left hS_cmp hC2.le) hlogR hlog_le
      have h2 : 4 * C2 ≤ C_θ := mul_le_mul_of_nonneg_left (le_max_right C1 C2) zero_le_four
      have h3 : (4 * C2) * (Real.log (2 / α) / Real.log 2) / Real.log (R : ℝ) ≤
          C_θ * (Real.log (2 / α) / Real.log 2) / Real.log (R : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hS_nn) hlogR.le
      exact le_trans hd_bd (le_trans h1 h3)
    · have hnorm' : torusNorm ζ ≤ 2 * R' ^ (-1 + θ) := by
        have h1 : (R : ℝ) ^ (-1 + θ) ≤ 2 * R' ^ (-1 + θ) := by
          have hsq : Real.sqrt 2 ^ (1 - θ) ≤ 2 :=
            le_trans (Real.rpow_le_rpow_of_exponent_le h1_le_sq2 (by linarith only [hθ0] : 1 - θ ≤ 1))
              (by rw [Real.rpow_one]; exact hsq2_le2)
          have hrw : (R : ℝ) ^ (-1 + θ) = Real.sqrt 2 ^ (1 - θ) * R' ^ (-1 + θ) := by
            dsimp [R']
            rw [Real.mul_rpow (Real.sqrt_nonneg 2) hR_pos.le, ← mul_assoc,
              ← Real.rpow_add hsq2_pos, show 1 - θ + (-1 + θ) = 0 by ring, Real.rpow_zero, one_mul]
          rw [hrw]
          exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (mul_nonneg hsq2_pos.le hR_pos.le) _)
        exact le_trans hζ_norm h1
      rcases hη_dist ζ (hmem_spec ζ hζ) hnorm' with ⟨c, hc⟩
      refine ⟨c, le_trans hc ?_⟩
      have heq : 10 * R' ^ (3 * θ / 2) / (R' * Real.sqrt (K / 4)) =
          Real.sqrt 2 ^ (3 * θ / 2 - 1) * (20 * (R : ℝ) ^ (3 * θ / 2) / ((R : ℝ) * Real.sqrt K)) := by
        dsimp [R']
        rw [Real.mul_rpow (Real.sqrt_nonneg 2) hR_pos.le, Real.sqrt_div hK_pos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have hs2_pow : Real.sqrt 2 ^ (3 * θ / 2) / Real.sqrt 2 = Real.sqrt 2 ^ (3 * θ / 2 - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.sqrt 2), ← Real.rpow_add hsq2_pos]; rfl
        rw [← hs2_pow]
        field_simp [hR_pos.ne', (Real.sqrt_pos.mpr hK_pos).ne', hsq2_pos.ne']
        ring
      have hfac : Real.sqrt 2 ^ (3 * θ / 2 - 1) ≤ 1 :=
        le_trans (Real.rpow_le_rpow_of_exponent_le h1_le_sq2 (by linarith only [hθ1])) (Real.rpow_zero _).le
      rw [heq]
      exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _))
        (mul_nonneg hR_pos.le (Real.sqrt_nonneg _))) hfac

/-! ## Section 4: `LNW '14` Transition-Semigroup Collapse & Streaming-Model Separations -/

/-- Myhill–Nerode additive congruence on `ℤ^n` induced by `f : (Fin n → Int) → Out`. -/
def lnwSetoid {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) : Setoid (Fin n → Int) where
  r x y := ∀ z : Fin n → Int, f (x + z) = f (y + z)
  iseqv := ⟨fun _ _ => rfl, fun h z => (h z).symm, fun h₁ h₂ z => (h₁ z).trans (h₂ z)⟩

/-- Syntactic quotient abelian group `ℤ^n / ker(f)` for the `LNW '14` collapse. -/
def LNWQuot {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) : Type := Quotient (lnwSetoid f)

private def lnwNsmul {α : Type} (z : α) (a : α → α → α) : Nat → α → α
  | 0, _ => z | k + 1, x => a (lnwNsmul z a k x) x
private def lnwZsmul {α : Type} (z : α) (a : α → α → α) (ng : α → α) : Int → α → α
  | .ofNat k, x => lnwNsmul z a k x | .negSucc k, x => ng (lnwNsmul z a (k + 1) x)

private def lnwAdd {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) :
    LNWQuot f → LNWQuot f → LNWQuot f :=
  Quotient.lift₂ (fun x y => Quotient.mk (lnwSetoid f) (x + y)) fun x₁ y₁ x₂ y₂ hx hy =>
    Quotient.sound fun z => by
      have h1 := hx (y₁ + z); have h2 := hy (x₂ + z)
      simpa only [add_assoc, add_comm, add_left_comm] using
        h1.trans (by simpa only [add_assoc, add_comm, add_left_comm] using h2)

private def lnwNeg {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) : LNWQuot f → LNWQuot f :=
  Quotient.lift (fun x => Quotient.mk (lnwSetoid f) (-x)) fun x₁ x₂ hx =>
    Quotient.sound fun z => by
      have h := hx (-x₁ + (-x₂ + z))
      rw [show x₁ + (-x₁ + (-x₂ + z)) = -x₂ + z by abel,
          show x₂ + (-x₁ + (-x₂ + z)) = -x₁ + z by abel] at h
      exact h.symm

/-- Canonical `AddCommGroup` structure on `LNWQuot f`. -/
instance instAddCommGroupLNWQuot {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) :
    AddCommGroup (LNWQuot f) where
  zero := Quotient.mk (lnwSetoid f) 0
  add := lnwAdd f; neg := lnwNeg f
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    Quotient.sound fun _ => by simp only [add_assoc]
  zero_add a := Quotient.inductionOn a fun _ => Quotient.sound fun _ => by simp only [zero_add]
  add_zero a := Quotient.inductionOn a fun _ => Quotient.sound fun _ => by simp only [add_zero]
  add_comm a b := Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound fun _ => by simp only [add_comm x y]
  neg_add_cancel a := Quotient.inductionOn a fun _ => Quotient.sound fun _ => by simp only [neg_add_cancel]
  nsmul := lnwNsmul (Quotient.mk (lnwSetoid f) 0) (lnwAdd f)
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul := lnwZsmul (Quotient.mk (lnwSetoid f) 0) (lnwAdd f) (lnwNeg f)
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl

/-- **`LNW '14` Transition-Semigroup Collapse (`doi:10.1145/2591796.2591812`):**
Any uniform finite-state turnstile algorithm `A` computing `f : (Fin n → Int) → Out` on all
arbitrary-length unit-update streams embeds `LNWQuot f` injectively into `Fin A.numStates`. -/
theorem lnw14_transition_semigroup_collapse {n : Nat} {Out : Type}
    (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out)
    (hcorr : ∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) :
    ∃ e : LNWQuot f → Fin A.numStates, Function.Injective e := by
  classical
  let ψ : (Fin n → Int) → Fin A.numStates := fun x => A.runFrom A.init (canStream x)
  refine ⟨fun q => ψ q.out, fun q₁ q₂ heq => ?_⟩
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  refine Quotient.sound fun z => ?_
  have hf : ∀ x : Fin n → Int, f (x + z) = A.eval (canStream x ++ canStream z) := fun x => by
    rw [hcorr, show freqVec (canStream x ++ canStream z) = x + z from by
      funext i; rw [freqVec_append, freqVec_canStream, freqVec_canStream]; rfl]
  rw [hf q₁.out, hf q₂.out]; simp only [TurnstileAlgo.eval, TurnstileAlgo.runFrom_append]
  dsimp only [ψ] at heq; rw [heq]

/-- **`LNW '14` Algorithm-to-Linear-Sketch Reduction (`doi:10.1145/2591796.2591812`):**
Every arbitrary-length uniform turnstile algorithm `A` computing `f : (Fin n → Int) → Out` collapses
to an exact finite abelian group linear sketch `L : LinearSketch n (LNWQuot f) Out` of size
`≤ A.numStates`. -/
theorem lnw14_turnstile_to_modular_sketch {n : Nat} {Out : Type}
    (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out)
    (hcorr : ∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) :
    ∃ (inst : Fintype (LNWQuot f)) (L : LinearSketch n (LNWQuot f) Out),
      @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, L.eval x = f x := by
  classical
  rcases lnw14_transition_semigroup_collapse f A hcorr with ⟨e, hinj⟩
  have hfin : Finite (LNWQuot f) := Finite.of_injective e hinj
  let inst : Fintype (LNWQuot f) := @Fintype.ofFinite _ hfin
  refine ⟨inst,
    ⟨⟨⟨Quotient.mk (lnwSetoid f), rfl⟩, fun _ _ => rfl⟩,
      Quotient.lift f fun _ _ hxy => by simpa only [add_zero] using hxy 0⟩,
    by simpa only [Fintype.card_fin] using @Fintype.card_le_of_injective _ (Fin A.numStates) inst _ e hinj,
    fun _ => rfl⟩

private theorem fintype_card_nsmul_zero {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (g : Γ) :
    Fintype.card Γ • g = 0 := by
  have h : ∑ y : Γ, (y + g) = ∑ y : Γ, y := Fintype.sum_equiv (Equiv.addRight g) _ _ fun _ => rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h
  exact add_left_cancel (by simpa only [add_zero] using h)

private theorem addHom_vec_decomp {n : Nat} {Γ : Type*} [AddCommGroup Γ]
    (φ : (Fin n → Int) →+ Γ) (x : Fin n → Int) :
    φ x = ∑ i : Fin n, x i • φ (Pi.single i 1) := by
  have hx : x = ∑ i : Fin n, x i • (Pi.single i (1 : Int) : Fin n → Int) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hx]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_zsmul φ _ _

/-- **`LNW '14` `ℤ`-Module to Modular Integer Sketch Factoring:**
Every linear sketch `L` into a finite abelian group `Γ` (`q = |Γ| > 0`) decomposes via its `n` basis
images and factors modulo `q`. -/
theorem lnw14_zmodule_to_modular_matrix {n : Nat} {Γ : Type} [AddCommGroup Γ] [Fintype Γ]
    {Out : Type} (L : LinearSketch n Γ Out) :
    let q := Fintype.card Γ
    0 < q ∧
    (∀ x : Fin n → Int, L.sketch x = ∑ i : Fin n, x i • L.sketch (Pi.single i 1)) ∧
    (∀ x y : Fin n → Int, (∀ i : Fin n, (x i : ZMod q) = (y i : ZMod q)) →
      L.eval x = L.eval y) := by
  intro q
  refine ⟨Fintype.card_pos_iff.mpr ⟨0⟩, addHom_vec_decomp L.sketch, fun x y hmod => ?_⟩
  have heq : L.sketch x = L.sketch y := by
    rw [addHom_vec_decomp L.sketch x, addHom_vec_decomp L.sketch y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : ((x i - y i : Int) : ZMod q) = 0 := by rw [Int.cast_sub, hmod i, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) q).mp hz with ⟨k, hk⟩
    have hdiff : (x i - y i) • L.sketch (Pi.single i 1) = 0 := by
      rw [hk, mul_comm, mul_zsmul, natCast_zsmul, fintype_card_nsmul_zero, zsmul_zero]
    rw [sub_zsmul] at hdiff; exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hdiff)
  simp only [LinearSketch.eval, heq]

/-- **Linear-Sketch Basis Compression vs. Non-Uniform `ROBP` Order Sensitivity:**
A `ℤ`-linear sketch into `Γ` is uniquely determined by its `n` basis images, whereas a width-2
length-2 non-uniform `TurnstileROBP` separates permuted streams with identical frequency vector `0`. -/
theorem lnw14_uniform_vs_nonuniform_robp_gap {n : Nat} {Γ : Type} [AddCommGroup Γ] {Out : Type} :
    (∀ (L₁ L₂ : LinearSketch n Γ Out),
      (∀ i : Fin n, L₁.sketch (Pi.single i 1) = L₂.sketch (Pi.single i 1)) →
      L₁.sketch = L₂.sketch) ∧
    (∃ (P : TurnstileROBP 1 2 Bool) (σ₁ σ₂ : TurnstileStream 1),
      P.width = 2 ∧ σ₁.length = 2 ∧ σ₂.length = 2 ∧
      freqVec σ₁ = freqVec σ₂ ∧ P.eval σ₁ ≠ P.eval σ₂) := by
  refine ⟨fun L₁ L₂ h => by ext x; exact h x, ?_⟩
  let P : TurnstileROBP 1 2 Bool :=
    { width := 2, width_pos := by decide, start := ⟨0, by decide⟩
      layer := fun t q u =>
        if t.1 = 0 then (if u.isAdd then ⟨1, by decide⟩ else ⟨0, by decide⟩) else q
      decode := fun q => q.1 = 1 }
  refine ⟨P, [⟨0, true⟩, ⟨0, false⟩], [⟨0, false⟩, ⟨0, true⟩], rfl, rfl, rfl, ?_, by decide⟩
  funext i; fin_cases i; decide

/-- Two-state uniform streaming algorithm recording whether a stream ever contained `+e_0`. -/
def seenPosAlgo : TurnstileAlgo 1 Bool :=
  ⟨2, by decide, ⟨0, by decide⟩, fun q u => if u.isAdd then ⟨1, by decide⟩ else q, fun q => q.1 = 1⟩

/-- **Insertion-Only / History vs. Turnstile Linear-Sketch Gap:**
The 2-state uniform algorithm `seenPosAlgo` separates `[+e_0, -e_0]` from `[]` despite identical
final frequency vector `0`, so no `LinearSketch` over any abelian group `Γ` computes it. -/
theorem insertionOnly_vs_turnstile_gap :
    seenPosAlgo.numStates = 2 ∧
    ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
      ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ seenPosAlgo.eval σ := by
  refine ⟨rfl, fun Γ _ L => ?_⟩
  let σ₁ : TurnstileStream 1 := [⟨0, true⟩, ⟨0, false⟩]
  have hf : freqVec σ₁ = freqVec ([] : TurnstileStream 1) := by funext i; fin_cases i; decide
  by_cases h : L.eval (freqVec ([] : TurnstileStream 1)) = seenPosAlgo.eval []
  · exact ⟨σ₁, by rw [hf, h]; decide⟩
  · exact ⟨[], h⟩

/-- **`W9-B3` Exclusion of Non-Turnstile Order-Sensitive Edge-Arrival Streams:**
Any 1-pass edge-arrival predicate sensitive to arrival permutation (contrasting dynamic turnstile
streaming with non-cancellative edge-arrival `BHM`, Kapralov '21) fails to factor through any
abelian `LinearSketch` over `freqVec`. -/
theorem lnw14_excludes_non_turnstile_edge_arrival :
    ∃ (edgePred : TurnstileStream 1 → Bool) (σ₁ σ₂ : TurnstileStream 1),
      σ₁.Perm σ₂ ∧ freqVec σ₁ = freqVec σ₂ ∧ edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ edgePred σ := by
  let edgePred : TurnstileStream 1 → Bool | [] => false | u :: _ => u.isAdd
  let σ₁ : TurnstileStream 1 := [⟨0, true⟩, ⟨0, false⟩]
  let σ₂ : TurnstileStream 1 := [⟨0, false⟩, ⟨0, true⟩]
  have hf : freqVec σ₁ = freqVec σ₂ := by funext i; fin_cases i; decide
  refine ⟨edgePred, σ₁, σ₂, List.Perm.swap _ _ [], hf, by decide, fun Γ _ L => ?_⟩
  by_cases h : L.eval (freqVec σ₂) = edgePred σ₂
  · exact ⟨σ₁, by rw [hf, h]; decide⟩
  · exact ⟨σ₂, h⟩

end PNP.LNW14LinearSketchCollapseCore

