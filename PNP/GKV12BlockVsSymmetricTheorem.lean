/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AH94UniformCircuitAndPolyCore
import PNP.GKV12SpectralCorrelationCore

/-!
# Exponential Block-Symmetric vs. Symmetric Separation & Complementary Thresholds (GKV12)

Zero-black-box Lean 4 mechanization of Sections 3 and 4 of Frederic Green, Daniel Kreymer, and
Emanuele Viola, *"Block-Symmetric Polynomials Correlate with Parity Better Than Symmetric"*,
*ECCC TR12-160* (2012) and *Computational Complexity* 26 (2017) (`doi:10.1007/s00037-017-0153-3`):

1. **Section 1 — Lemma 3.5 Perturbation & Repaired Trigonometric Ratio (`[GKV12-E1]`):**
   - Exact root-of-unity chord bound `norm_zetaPow_sub_le` and Lemma 3.5
     (`gkv12_lem3_5_perturbation`): degree `d = D - 1 - ℓ` symmetric polynomials achieve
     `|β| ≥ |β*| - 2 |ζ_p^{(p-1)/2} - 1| ℓ ≥ |β*| - 4ℓ`.
   - Exact refutation of TR12-160 L693's false inequality `α_3 / α_1 ≤ 1 - π² / D²`
     (`gkv12_erratum_E1_refutation`, strictly false for every `D ≥ 3`), paired with the repaired
     bounds `α_3 / α_1 ≤ 1 - 4 / D²` (`gkv12_erratum_E1_repaired_alg`) and
     `α_3 / α_1 ≤ 1 - π² / (3 D²)` (`gkv12_erratum_E1_repaired_pi`), preserving `b = Θ(d² lg d)`.
2. **Section 2 — Block-Symmetric Polynomials & Theorem 1.2 (Exponential Separation):**
   - Concrete `BlockSymPoly n d` with exact block-product correlation `corrComplex_blockSymPoly`,
     single-block boosting (`gkv12_single_block_boost_D_ge_5` and repaired even-block `p = D = 3`
     boosting), and **Theorem 1.2** (`gkv12_thm1_2_block_beats_sym` and `gkv12_thm1_2_ratio`):
     exponential separation `|γ_b| / |γ_s| ≥ 1.01^{⌊n/(c d² lg d)⌋} / (p d)` for every odd prime
     `p ≥ 3` and `p^t > d ≥ 0.995 p^t - 1`.
3. **Section 3 — Lemma 4.1 & Theorem 1.3 (`d = p^t` Lucas-Sharp Threshold):**
   - Lemma 4.1 (`gkv12_lem4_1_deg_p_pow`) anchored directly onto
     `PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow`: exact Eq. (15) collapse and
     uniform spectral gap `0 < M_max < D` independent of `n`.
   - **Theorem 1.3** (`gkv12_thm1_3_sym_beats_block_prime_pow`): for every odd prime `p` and
     `d = p^t` (`t ≥ 1`), symmetric polynomials beat large-block block-symmetric polynomials.
4. **Section 4 — Theorem 4.2 & Theorem 1.4 (`p = 2` vs. `Mod_3`):**
   - Theorem 4.2 (`gkv12_thm4_2_mod2_vs_mod3`): unique unpaired leading mode `ℓ₀ ∈ {1, 3D - 1}`
     with strict spectral gap `0 < M_max < 3D` for all `d ≥ 2`.
   - **Theorem 1.4** (`gkv12_thm1_4_sym_mod2_beats_block_mod3`): for every fixed `d ≥ 2`,
     symmetric polynomials mod `2` beat large-block block-symmetric polynomials against `Mod_3`.
-/

set_option autoImplicit false

namespace PNP.GKV12BlockVsSymmetricTheorem

open scoped BigOperators
open Complex Real Finset
open PNP.GKV12SpectralCorrelationCore

/-! ## Section 1: Lemma 3.5 Perturbation & Repaired Trigonometric Ratio (`[GKV12-E1]`) -/

/-- For every odd `p ≥ 3` and arbitrary integers `a, b`, the chord length between `ζ_p^a` and
`ζ_p^b` is bounded above by the maximal diameter chord `‖ζ_p^((p - 1)/2) - 1‖ ≤ 2`. -/
theorem norm_zetaPow_sub_le {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (a b : ℤ) :
    ‖zetaPow p a - zetaPow p b‖ ≤ ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ ∧
    ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ ≤ 2 := by
  have hp_pos : 0 < p := by omega
  have hp_ne : p ≠ 0 := by omega
  have hc_le : (p - 1) / 2 ≤ p := by omega
  have hmax : ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ =
      2 * Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) := by
    rw [norm_sub_rev]
    exact norm_one_sub_zetaPow hp_pos hc_le
  constructor
  · -- Reduce `a - b` modulo `p` to `r ∈ {0, ..., p - 1}`.
    let rZ : ℤ := (a - b) % (p : ℤ)
    have hr_nn : 0 ≤ rZ := Int.emod_nonneg (a - b) (Int.natCast_ne_zero.mpr hp_ne)
    have hr_lt : rZ < (p : ℤ) := Int.emod_lt_of_pos (a - b) (Int.natCast_pos.mpr hp_pos)
    let r : ℕ := rZ.toNat
    have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hr_nn
    have hr_lt_nat : r < p := by omega
    have hmod : zetaPow p (a - b) = zetaPow p (r : ℤ) := by
      apply zetaPow_eq_of_modEq hp_ne
      rw [hr_cast]
      exact (Int.mod_modEq (a - b) (p : ℤ)).symm
    have hnorm_ab : ‖zetaPow p a - zetaPow p b‖ = 2 * Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) := by
      have hfac : zetaPow p a - zetaPow p b = zetaPow p b * (zetaPow p (a - b) - 1) := by
        rw [mul_sub, mul_one, ← zetaPow_add]
        congr 1; congr 1; ring
      rw [hfac, norm_mul, zetaPow_norm, one_mul, hmod, norm_sub_rev]
      exact norm_one_sub_zetaPow hp_pos (le_of_lt hr_lt_nat)
    rw [hnorm_ab, hmax]
    -- Use symmetry `sin(π (p - r) / p) = sin(π r / p)` to reduce to `r' ≤ (p - 1) / 2`.
    let r' : ℕ := min r (p - r)
    have h2c : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
    have hr'_le : r' ≤ (p - 1) / 2 := by dsimp [r']; omega
    have hsin_eq : Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) =
        Real.sin (Real.pi * (r' : ℝ) / (p : ℝ)) := by
      dsimp only [r']
      by_cases hle : r ≤ p - r
      · rw [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle)]
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
        have harg : Real.pi * (r : ℝ) / (p : ℝ) =
            Real.pi - Real.pi * ((p - r : ℕ) : ℝ) / (p : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hr_lt_nat)]; field_simp [hpR]; ring
        rw [harg, Real.sin_pi_sub]
    rw [hsin_eq]
    have hle_pi2 : Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp_pos) (by norm_num)]
      have h1 : 2 * (((p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * ((p - 1) / 2) ≤ p)
      nlinarith [Real.pi_pos]
    have harg_le : Real.pi * (r' : ℝ) / (p : ℝ) ≤ Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr'_le) Real.pi_pos.le
    have hsin_mono : Real.sin (Real.pi * (r' : ℝ) / (p : ℝ)) ≤
        Real.sin (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ)) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · exact ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * (r' : ℝ) / (p : ℝ) by positivity],
          le_trans harg_le hle_pi2⟩
      · exact ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ) by positivity],
          hle_pi2⟩
      · exact harg_le
    linarith
  · rw [hmax]
    linarith [Real.sin_le_one (Real.pi * (((p - 1) / 2 : ℕ) : ℝ) / (p : ℝ))]

/-- **Lemma 3.5 (`gkv12_lem3_5_perturbation`):** For every odd prime `p ≥ 3`, `t ≥ 1`, `D = p ^ t`,
`ℓ < D`, `d = D - 1 - ℓ`, and every `n : ℕ`, there exists a degree-`≤ d` symmetric polynomial
`c : Fin (d + 1) → ℤ` with
`|β(c)| ≥ |β*| - 2 |ζ_p^{(p - 1)/2} - 1| ℓ ≥ |β*| - 4ℓ`. -/
theorem gkv12_lem3_5_perturbation {p t ℓ : ℕ} (hp_prime : p.Prime) (hp_odd : Odd p)
    (ht : 1 ≤ t) (hℓ : ℓ < p ^ t) (n : ℕ) :
    let D := p ^ t
    let d := D - 1 - ℓ
    ∃ c : Fin (d + 1) → ℤ,
      ‖betaStar n p ((p - 1) / 2) D‖ - 2 * ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ * (ℓ : ℝ) ≤
        ‖betaSpec p D n 1 (elemSymVal d c)‖ ∧
      ‖betaStar n p ((p - 1) / 2) D‖ - 4 * (ℓ : ℝ) ≤
        ‖betaSpec p D n 1 (elemSymVal d c)‖ := by
  intro D d
  have hp3 : 3 ≤ p := by
    have h2 := hp_prime.two_le
    obtain ⟨k, hk⟩ := hp_odd; omega
  have hD_odd : Odd D := hp_odd.pow
  have hD3 : 3 ≤ D := by
    have h1 : p ≤ p ^ t := by simpa using Nat.pow_le_pow_right hp_prime.pos ht
    exact le_trans hp3 h1
  let rStar : ℕ → ℤ := betaStarFn n ((p - 1) / 2) D
  obtain ⟨c, hc⟩ := gkv12_lem3_4_sym_interpolation d (fun k => rStar k.1)
  refine ⟨c, ?_, ?_⟩
  · have hstar_eq : betaSpec p D n 1 rStar = betaStar n p ((p - 1) / 2) D :=
      gkv12_thm3_1_betaStar hD_odd hD3 n p ((p - 1) / 2)
    have hdiff : ‖betaSpec p D n 1 rStar - betaSpec p D n 1 (elemSymVal d c)‖ ≤
        2 * ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ * (ℓ : ℝ) := by
      unfold betaSpec
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      -- Split `range D = range (d + 1) ∪ Ico (d + 1) D`; terms `< d + 1` vanish identically.
      have hd1_le : d + 1 ≤ D := by dsimp [d]; omega
      have hsplit : Finset.range D = Finset.range (d + 1) ∪ Finset.Ico (d + 1) D := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) D) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.range (d + 1),
          ((-1 : ℂ) ^ k * zetaPow p (rStar k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
           (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hc ⟨k, hk⟩, sub_self]
      rw [hzero, zero_add]
      have htail : ‖∑ k ∈ Finset.Ico (d + 1) D,
          ((-1 : ℂ) ^ k * zetaPow p (rStar k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
           (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ))‖ ≤
          ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ * (ℓ : ℝ) := by
        calc ‖∑ k ∈ Finset.Ico (d + 1) D,
              ((-1 : ℂ) ^ k * zetaPow p (rStar k) *
                (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
               (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
                (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ))‖
            ≤ ∑ k ∈ Finset.Ico (d + 1) D,
              ‖(-1 : ℂ) ^ k * zetaPow p (rStar k) *
                (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
               (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
                (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Ico (d + 1) D, ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hfac : (-1 : ℂ) ^ k * zetaPow p (rStar k) *
                    (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
                  (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
                    (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
                  (-1 : ℂ) ^ k * (zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)) *
                    (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) := by
                  ring
                rw [hfac, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                  Complex.norm_real, Real.norm_eq_abs]
                have hcos1 : |Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))| ≤ 1 :=
                  Real.abs_cos_le_one _
                have hch := (norm_zetaPow_sub_le hp_odd hp3 (rStar k) (elemSymVal d c k)).1
                calc ‖zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)‖ *
                      |Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))|
                    ≤ ‖zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)‖ * 1 :=
                      mul_le_mul_of_nonneg_left hcos1 (norm_nonneg _)
                  _ = ‖zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)‖ := mul_one _
                  _ ≤ ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ := hch
          _ = ((Finset.Ico (d + 1) D).card : ℝ) * ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ‖zetaPow p (((p - 1) / 2 : ℕ) : ℤ) - 1‖ * (ℓ : ℝ) := by
                rw [Nat.card_Ico, show D - (d + 1) = ℓ by dsimp [d]; omega, mul_comm]
      linarith
    have htri := norm_sub_norm_le (betaSpec p D n 1 rStar) (betaSpec p D n 1 (elemSymVal d c))
    rw [hstar_eq] at htri hdiff
    linarith
  · have hstar_eq : betaSpec p D n 1 rStar = betaStar n p ((p - 1) / 2) D :=
      gkv12_thm3_1_betaStar hD_odd hD3 n p ((p - 1) / 2)
    have hle2 := (norm_zetaPow_sub_le hp_odd hp3 0 0).2
    have hdiff : ‖betaSpec p D n 1 rStar - betaSpec p D n 1 (elemSymVal d c)‖ ≤ 4 * (ℓ : ℝ) := by
      unfold betaSpec
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have hd1_le : d + 1 ≤ D := by dsimp [d]; omega
      have hsplit : Finset.range D = Finset.range (d + 1) ∪ Finset.Ico (d + 1) D := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) D) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.range (d + 1),
          ((-1 : ℂ) ^ k * zetaPow p (rStar k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
           (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hc ⟨k, hk⟩, sub_self]
      rw [hzero, zero_add]
      have htail : ‖∑ k ∈ Finset.Ico (d + 1) D,
          ((-1 : ℂ) ^ k * zetaPow p (rStar k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
           (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ))‖ ≤
          2 * (ℓ : ℝ) := by
        calc _ ≤ ∑ k ∈ Finset.Ico (d + 1) D,
              ‖(-1 : ℂ) ^ k * zetaPow p (rStar k) *
                (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
               (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
                (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Ico (d + 1) D, (2 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hfac : (-1 : ℂ) ^ k * zetaPow p (rStar k) *
                    (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) -
                  (-1 : ℂ) ^ k * zetaPow p (elemSymVal d c k) *
                    (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) =
                  (-1 : ℂ) ^ k * (zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)) *
                    (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ))) : ℂ) := by
                  ring
                rw [hfac, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                  Complex.norm_real, Real.norm_eq_abs]
                have hcos1 : |Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * (k : ℝ)) / (2 * (D : ℝ)))| ≤ 1 :=
                  Real.abs_cos_le_one _
                have h2b : ‖zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)‖ ≤ 2 :=
                  le_trans (norm_zetaPow_sub_le hp_odd hp3 _ _).1 hle2
                calc _ ≤ ‖zetaPow p (rStar k) - zetaPow p (elemSymVal d c k)‖ * 1 :=
                      mul_le_mul_of_nonneg_left hcos1 (norm_nonneg _)
                  _ ≤ 2 := by linarith
          _ = 2 * (ℓ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
                  show D - (d + 1) = ℓ by dsimp [d]; omega, mul_comm]
      linarith
    have htri := norm_sub_norm_le (betaSpec p D n 1 rStar) (betaSpec p D n 1 (elemSymVal d c))
    rw [hstar_eq] at htri hdiff
    linarith

/-- Exact triple-angle spectral ratio identity: for every `D ≥ 3`,
`α_3 / α_1 = 4 cos²(π / (2D)) - 3 = 1 - 4 sin²(π / (2D))`. -/
theorem alpha3_div_alpha1_eq {D : ℕ} (hD3 : 3 ≤ D) :
    alphaSpec D 3 / alphaSpec D 1 = 4 * (Real.cos (Real.pi / (2 * (D : ℝ)))) ^ 2 - 3 ∧
    alphaSpec D 3 / alphaSpec D 1 = 1 - 4 * (Real.sin (Real.pi / (2 * (D : ℝ)))) ^ 2 := by
  have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
  have h1 : alphaSpec D 1 = Real.cos (Real.pi / (2 * (D : ℝ))) := by
    unfold alphaSpec; simp [mul_one]
  have h3 : alphaSpec D 3 = Real.cos (3 * (Real.pi / (2 * (D : ℝ)))) := by
    unfold alphaSpec; congr 1; push_cast; ring
  have hcos3 : Real.cos (3 * (Real.pi / (2 * (D : ℝ)))) =
      4 * (Real.cos (Real.pi / (2 * (D : ℝ)))) ^ 3 - 3 * Real.cos (Real.pi / (2 * (D : ℝ))) :=
    Real.cos_three_mul _
  have hpart1 : alphaSpec D 3 / alphaSpec D 1 = 4 * (Real.cos (Real.pi / (2 * (D : ℝ)))) ^ 2 - 3 := by
    rw [h3, hcos3, h1]
    have hne : Real.cos (Real.pi / (2 * (D : ℝ))) ≠ 0 := by rw [← h1]; exact ha1_pos.ne'
    field_simp [hne]
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / (2 * (D : ℝ)))
  linarith

/-- **Refutation of TR12-160 L693 (`[GKV12-E1]`):** The paper's claimed inequality
`α_3 / α_1 ≤ 1 - π² / D²` is strictly **FALSE** for every `D ≥ 3`, because `sin(θ) < θ` implies
`4 sin²(π / (2D)) < π² / D²`, hence `α_3 / α_1 > 1 - π² / D²`. -/
theorem gkv12_erratum_E1_refutation {D : ℕ} (hD3 : 3 ≤ D) :
    1 - Real.pi ^ 2 / (D : ℝ) ^ 2 < alphaSpec D 3 / alphaSpec D 1 := by
  rw [(alpha3_div_alpha1_eq hD3).2]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < Real.pi / (2 * (D : ℝ)) := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (D : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi hθ_pos
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < 2 * (D : ℝ) := by exact_mod_cast (by omega : 1 < 2 * D)
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (Real.pi / (2 * (D : ℝ))) < Real.pi / (2 * (D : ℝ)) :=
    Real.sin_lt hθ_pos
  have hsq : (Real.sin (Real.pi / (2 * (D : ℝ)))) ^ 2 < (Real.pi / (2 * (D : ℝ))) ^ 2 := by
    nlinarith
  have h4 : 4 * (Real.pi / (2 * (D : ℝ))) ^ 2 = Real.pi ^ 2 / (D : ℝ) ^ 2 := by
    field_simp [hD_pos.ne']; ring
  linarith

/-- **Repaired `[GKV12-E1]` Algebraic & Trigonometric Bounds:** For every `D ≥ 3`,
`α_3 / α_1 ≤ 1 - 4 / D² ≤ 1 - π² / (3 D²)` (and `0 ≤ α_3 / α_1`). -/
theorem gkv12_erratum_E1_repaired {D : ℕ} (hD3 : 3 ≤ D) :
    0 ≤ alphaSpec D 3 / alphaSpec D 1 ∧
    alphaSpec D 3 / alphaSpec D 1 ≤ 1 - 4 / (D : ℝ) ^ 2 ∧
    1 - 4 / (D : ℝ) ^ 2 ≤ 1 - Real.pi ^ 2 / (3 * (D : ℝ) ^ 2) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
  have ha3_nn : 0 ≤ alphaSpec D 3 := by
    unfold alphaSpec
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * (3 : ℝ) / (2 * (D : ℝ)) by positivity]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hD3R : (3 : ℝ) ≤ D := by exact_mod_cast hD3
      push_cast
      nlinarith [Real.pi_pos]
  refine ⟨div_nonneg ha3_nn ha1_pos.le, ?_, ?_⟩
  · rw [(alpha3_div_alpha1_eq hD3).2]
    have hθ_nn : 0 ≤ Real.pi / (2 * (D : ℝ)) := by positivity
    have hθ_le : Real.pi / (2 * (D : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
      nlinarith [Real.pi_pos]
    -- Jordan's inequality: `(2 / π) * θ ≤ sin θ` on `[0, π / 2]`.
    have hjordan : 2 / Real.pi * (Real.pi / (2 * (D : ℝ))) ≤
        Real.sin (Real.pi / (2 * (D : ℝ))) :=
      Real.mul_le_sin hθ_nn hθ_le
    have h1D : (1 : ℝ) / (D : ℝ) ≤ Real.sin (Real.pi / (2 * (D : ℝ))) := by
      have heq : 2 / Real.pi * (Real.pi / (2 * (D : ℝ))) = 1 / (D : ℝ) := by
        field_simp [Real.pi_ne_zero, hD_pos.ne']
      linarith
    have hsq : (1 / (D : ℝ)) ^ 2 ≤ (Real.sin (Real.pi / (2 * (D : ℝ)))) ^ 2 := by
      nlinarith [show (0 : ℝ) < 1 / (D : ℝ) by positivity]
    have h4 : 4 * (1 / (D : ℝ)) ^ 2 = 4 / (D : ℝ) ^ 2 := by ring
    linarith
  · have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_pos]
    have hdiv : Real.pi ^ 2 / (3 * (D : ℝ) ^ 2) ≤ 4 / (D : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (D : ℝ) ^ 2 by positivity]
    linarith

/-! ## Section 2: Block-Symmetric Polynomials & Theorem 1.2 (Exponential Separation) -/

/-- Recursive evaluation of a list of disjoint symmetric polynomial blocks `(b_i, c_i)` on
`Fin (∑ b_i) → Bool`. -/
def evalBlocks {d : ℕ} :
    ∀ (bs : List (ℕ × (Fin (d + 1) → ℤ))), (Fin (bs.map Prod.fst).sum → Bool) → ℤ
  | [], _ => 0
  | (b, c) :: rest, x =>
      symPolyEval b d c (fun i => x (Fin.castAdd (rest.map Prod.fst).sum i)) +
      evalBlocks rest (fun j => x (Fin.natAdd b j))

/-- Concrete degree-`≤ d` block-symmetric polynomial in `n` Boolean variables: a partition of `n`
into disjoint blocks `(b_i, c_i)` whose sizes sum to `n`, each carrying a degree-`≤ d` symmetric
polynomial `c_i`. -/
structure BlockSymPoly (n d : ℕ) where
  -- List of `(blockSize, symCoeffs)` blocks.
  blocks : List (ℕ × (Fin (d + 1) → ℤ))
  -- The block sizes sum to the ambient variable count `n`.
  sum_sizes : (blocks.map Prod.fst).sum = n

/-- Evaluation of a `BlockSymPoly n d` on `x : Fin n → Bool`. -/
def BlockSymPoly.eval {n d : ℕ} (B : BlockSymPoly n d) (x : Fin n → Bool) : ℤ :=
  evalBlocks B.blocks (fun i => x (Fin.cast B.sum_sizes i))

/-- Every degree-`≤ d` symmetric polynomial is a 1-block `BlockSymPoly n d`. -/
def BlockSymPoly.ofSym (n d : ℕ) (c : Fin (d + 1) → ℤ) : BlockSymPoly n d where
  blocks := [(n, c)]
  sum_sizes := by simp

/-- Evaluating `BlockSymPoly.ofSym n d c` equals `symPolyEval n d c`. -/
theorem BlockSymPoly.eval_ofSym (n d : ℕ) (c : Fin (d + 1) → ℤ) (x : Fin n → Bool) :
    (BlockSymPoly.ofSym n d c).eval x = symPolyEval n d c x := by
  unfold BlockSymPoly.eval BlockSymPoly.ofSym evalBlocks
  simp only [evalBlocks, add_zero]
  unfold symPolyEval
  congr 1

-- Helper: `corrComplex` is invariant under casting the variable count along `m = n`.
private theorem corrComplex_cast {m n p q : ℕ} (h : m = n) (f : (Fin m → Bool) → ℤ) :
    corrComplex n p q (fun x => f (fun i => x (Fin.cast h i))) = corrComplex m p q f := by
  subst h
  rfl

/-- Exact block-product formula for `corrComplex`: the correlation of any `BlockSymPoly n d`
factors as the product of the symmetric correlations of its blocks. -/
theorem corrComplex_blockSymPoly {n d p q : ℕ} (B : BlockSymPoly n d) :
    corrComplex n p q B.eval =
      (B.blocks.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p q)).prod := by
  have hblocks : ∀ (bs : List (ℕ × (Fin (d + 1) → ℤ))),
      corrComplex (bs.map Prod.fst).sum p q (evalBlocks bs) =
        (bs.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p q)).prod := by
    intro bs
    induction bs with
    | nil =>
        simp [evalBlocks, corrComplex, hammingWeight]
    | cons hd rest ih =>
        rcases hd with ⟨b, c⟩
        have hstep : corrComplex (b + (rest.map Prod.fst).sum) p q
            (fun x => symPolyEval b d c (fun i => x (Fin.castAdd (rest.map Prod.fst).sum i)) +
              evalBlocks rest (fun j => x (Fin.natAdd b j))) =
            corrComplex b p q (symPolyEval b d c) *
              corrComplex (rest.map Prod.fst).sum p q (evalBlocks rest) :=
          corrComplex_sum_blocks b (rest.map Prod.fst).sum p q (symPolyEval b d c) (evalBlocks rest)
        change corrComplex (b + (rest.map Prod.fst).sum) p q
            (fun x => symPolyEval b d c (fun i => x (Fin.castAdd (rest.map Prod.fst).sum i)) +
              evalBlocks rest (fun j => x (Fin.natAdd b j))) = _
        rw [hstep, ih]
        simp only [List.map_cons, List.prod_cons]
        congr 1
        exact corrComplex_sym b p q (elemSymVal d c)
  unfold BlockSymPoly.eval
  rw [corrComplex_cast B.sum_sizes (evalBlocks B.blocks), hblocks B.blocks]

/-- Single-block spectral boosting for `D = p ^ t ≥ 5`: for odd prime `p ≥ 3`, `t ≥ 1`,
`D = p ^ t ≥ 5`, `d < D` with `995 * D ≤ 1000 * (d + 1)`, and any block size
`b ≥ 2 * D^2 * (Nat.log 2 D + 6)`, there exists a degree-`≤ d` symmetric polynomial `c` achieving
`‖corrSym (elemSymVal d c) b p 2‖ ≥ (101 / 100) * (alphaSpec D 1) ^ b`. -/
theorem gkv12_single_block_boost_D_ge_5 {p t d b : ℕ} (hp_prime : p.Prime) (hp_odd : Odd p)
    (ht : 1 ≤ t) (hD5 : 5 ≤ p ^ t) (hd_lt : d < p ^ t)
    (hd_lb : 995 * p ^ t ≤ 1000 * (d + 1)) (hb : 2 * (p ^ t) ^ 2 * (Nat.log 2 (p ^ t) + 6) ≤ b) :
    ∃ c : Fin (d + 1) → ℤ,
      (101 / 100 : ℝ) * (alphaSpec (p ^ t) 1) ^ b ≤
        ‖corrSym (elemSymVal d c) b p 2‖ := by
  set D := p ^ t
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp_prime.two_le; omega
  have hD_odd : Odd D := hp_odd.pow
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hb1 : 1 ≤ b := by
    have : 2 * 5 ^ 2 * (0 + 6) ≤ 2 * D ^ 2 * (Nat.log 2 D + 6) := by nlinarith
    omega
  let ℓ := D - 1 - d
  have hℓ_lt : ℓ < D := by dsimp [ℓ]; omega
  have hd_eq : D - 1 - ℓ = d := by dsimp [ℓ]; omega
  obtain ⟨c0, _, hc0_bound⟩ := gkv12_lem3_5_perturbation hp_prime hp_odd ht hℓ_lt b
  let c : Fin (d + 1) → ℤ := fun i => c0 (Fin.cast (by rw [hd_eq]) i)
  have heval_eq : elemSymVal d c = elemSymVal (D - 1 - ℓ) c0 := by
    funext k
    unfold elemSymVal
    refine Finset.sum_bij (fun j _ => Fin.cast (by rw [hd_eq]) j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro i _ j _ hij; exact Fin.ext (by simpa using congrArg Fin.val hij)
    · intro j _; exact ⟨Fin.cast (by rw [hd_eq]) j, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [c]
  refine ⟨c, ?_⟩
  rw [heval_eq]
  have hper : ∀ k, elemSymVal (D - 1 - ℓ) c0 (k + D) ≡ elemSymVal (D - 1 - ℓ) c0 k [ZMOD (p : ℤ)] :=
    symPoly_prime_pow_periodic hp_prime (by omega : D - 1 - ℓ < D) c0
  -- Apply Lemma 2.1 and isolate the `ℓ = 1` leading term from the `ℓ ≥ 3` tail.
  rw [gkv12_lem2_1_spectral_parity hp_prime.ne_zero hD_odd hb1 _ hper]
  have h1_mem : 1 ∈ oddLt D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
  let tail := (oddLt D).erase 1
  have hsum_split :
      ∑ j ∈ oddLt D, (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0) =
      (alphaSpec D 1 : ℂ) ^ b * betaSpec p D b 1 (elemSymVal (D - 1 - ℓ) c0) +
      ∑ j ∈ tail, (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0) := by
    rw [← Finset.add_sum_erase _ _ h1_mem]
  rw [hsum_split, mul_add]
  have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
  -- Lower bound the leading term: `‖D⁻¹ * α₁^b * β₁‖ ≥ 1.02 * α₁^b`.
  have hlead_ge : (102 / 100 : ℝ) * (alphaSpec D 1) ^ b ≤
      ‖((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ b * betaSpec p D b 1 (elemSymVal (D - 1 - ℓ) c0))‖ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha1_pos.le]
    have hbeta_star := gkv12_lem3_3_D_ge_5 hp_odd hp3 hD_odd hD5 b
    have h4l : 4 * (ℓ : ℝ) / (D : ℝ) ≤ 2 / 100 := by
      rw [div_le_iff₀ hD_pos]
      have hℓ_nat : 1000 * ℓ ≤ 5 * D := by dsimp [ℓ]; omega
      have hℓ_R : (1000 : ℝ) * (ℓ : ℝ) ≤ 5 * (D : ℝ) := by exact_mod_cast hℓ_nat
      linarith
    have hbeta_div : (102 / 100 : ℝ) ≤ ‖betaSpec p D b 1 (elemSymVal (D - 1 - ℓ) c0)‖ / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos]
      have h1 : (104 / 100 : ℝ) * (D : ℝ) < ‖betaStar b p ((p - 1) / 2) D‖ :=
        (lt_div_iff₀ hD_pos).mp hbeta_star
      have h2 : 4 * (ℓ : ℝ) ≤ (2 / 100 : ℝ) * (D : ℝ) := (div_le_iff₀ hD_pos).mp h4l
      linarith
    have hrw : ((D : ℝ))⁻¹ * ((alphaSpec D 1) ^ b * ‖betaSpec p D b 1 (elemSymVal (D - 1 - ℓ) c0)‖) =
        (‖betaSpec p D b 1 (elemSymVal (D - 1 - ℓ) c0)‖ / (D : ℝ)) * (alphaSpec D 1) ^ b := by
      field_simp [hD_pos.ne']
    rw [hrw]
    exact mul_le_mul_of_nonneg_right hbeta_div (pow_nonneg ha1_pos.le b)
  -- Upper bound the tail: `‖D⁻¹ * ∑_{j ∈ tail} α_j^b β_j‖ ≤ D * (α_3 / α_1)^b * α_1^b ≤ 0.01 * α_1^b`.
  have htail_le :
      ‖((D : ℂ))⁻¹ * ∑ j ∈ tail,
          (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0)‖ ≤
        (1 / 100 : ℝ) * (alphaSpec D 1) ^ b := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hcard : tail.card ≤ D / 2 := by
      have hsub : oddLt D ⊆ (Finset.range (D / 2)).image (fun j => 2 * j + 1) := by
        intro j hj
        simp only [oddLt, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj ⊢
        exact ⟨j / 2, by omega, by omega⟩
      exact le_trans (Finset.card_erase_le) (le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (by simp)))
    have ha3_pos : 0 < alphaSpec D 3 := (alphaSpec_pos_of_lt (by omega : 3 < D)).1
    have hsum_le : ‖∑ j ∈ tail,
        (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0)‖ ≤
        (D : ℝ) ^ 2 * (alphaSpec D 3) ^ b := by
      calc _ ≤ ∑ j ∈ tail, ‖(alphaSpec D j : ℂ) ^ b *
              betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ tail, (alphaSpec D 3) ^ b * (2 * (D : ℝ)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_ne : j ≠ 1 := (Finset.mem_erase.mp hj).1
              have hj_mem := (Finset.mem_erase.mp hj).2
              have hj_lt : j < D := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
              have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj_mem).2
              have hj_pos := (alphaSpec_pos_of_lt hj_lt).1
              have hj_le3 : alphaSpec D j ≤ alphaSpec D 3 := by
                by_cases h3 : j = 3
                · rw [h3]
                · exact (alphaSpec_strictAnti (by omega) hj_lt).le
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hj_pos.le]
              exact mul_le_mul (pow_le_pow_left₀ hj_pos.le hj_le3 b) (betaSpec_norm_le _ _ _ _ _)
                (norm_nonneg _) (pow_nonneg ha3_pos.le b)
        _ = (tail.card : ℝ) * ((alphaSpec D 3) ^ b * (2 * (D : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((D / 2 : ℕ) : ℝ) * ((alphaSpec D 3) ^ b * (2 * (D : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (2 * ((D / 2 : ℕ) : ℝ)) * (D : ℝ) * (alphaSpec D 3) ^ b := by ring
        _ ≤ (D : ℝ) * (D : ℝ) * (alphaSpec D 3) ^ b := by
              have h2div : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by
                exact_mod_cast Nat.mul_div_le D 2
              have hnn : 0 ≤ (D : ℝ) * (alphaSpec D 3) ^ b := by positivity
              nlinarith
        _ = (D : ℝ) ^ 2 * (alphaSpec D 3) ^ b := by ring
    -- Apply repaired `[GKV12-E1]` algebraic bound `α_3 / α_1 ≤ 1 - 4 / D^2 ≤ exp(-4 / D^2)`.
    have hE1 := gkv12_erratum_E1_repaired (by omega : 3 ≤ D)
    have hratio_exp : (alphaSpec D 3 / alphaSpec D 1) ^ b ≤
        Real.exp (-(4 * (b : ℝ) / (D : ℝ) ^ 2)) := by
      have h1 : alphaSpec D 3 / alphaSpec D 1 ≤ Real.exp (-(4 / (D : ℝ) ^ 2)) :=
        le_trans hE1.2.1 (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(4 / (D : ℝ) ^ 2)))
      calc (alphaSpec D 3 / alphaSpec D 1) ^ b
          ≤ (Real.exp (-(4 / (D : ℝ) ^ 2))) ^ b := pow_le_pow_left₀ hE1.1 h1 b
        _ = Real.exp ((b : ℝ) * (-(4 / (D : ℝ) ^ 2))) := (Real.exp_nat_mul _ b).symm
        _ = Real.exp (-(4 * (b : ℝ) / (D : ℝ) ^ 2)) := by congr 1; ring
    have hsmall : (D : ℝ) * Real.exp (-(4 * (b : ℝ) / (D : ℝ) ^ 2)) ≤ 1 / 100 := by
      have hD_pow2 : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by omega) D
      have h100D : (100 : ℝ) * (D : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 D + 8) := by
        have hnat : 100 * D ≤ 2 ^ (Nat.log 2 D + 8) := by
          calc 100 * D ≤ 128 * 2 ^ (Nat.log 2 D + 1) := by nlinarith
            _ = 2 ^ 7 * 2 ^ (Nat.log 2 D + 1) := by norm_num
            _ = 2 ^ (Nat.log 2 D + 8) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast hnat
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow_le_exp : (2 : ℝ) ^ (Nat.log 2 D + 8) ≤ Real.exp ((Nat.log 2 D + 8 : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ (Nat.log 2 D + 8)
            ≤ (Real.exp 1) ^ (Nat.log 2 D + 8) := pow_le_pow_left₀ (by norm_num) h2_le_e _
          _ = Real.exp (((Nat.log 2 D + 8 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
          _ = Real.exp ((Nat.log 2 D + 8 : ℕ) : ℝ) := by rw [mul_one]
      have hexp_le : ((Nat.log 2 D + 8 : ℕ) : ℝ) ≤ 4 * (b : ℝ) / (D : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hbR : 2 * (D : ℝ) ^ 2 * ((Nat.log 2 D : ℝ) + 6) ≤ (b : ℝ) := by exact_mod_cast hb
        push_cast
        nlinarith [show (0 : ℝ) < (D : ℝ) ^ 2 by positivity]
      have h100D_exp : (100 : ℝ) * (D : ℝ) ≤ Real.exp (4 * (b : ℝ) / (D : ℝ) ^ 2) :=
        le_trans h100D (le_trans hpow_le_exp (Real.exp_le_exp.mpr hexp_le))
      have hmul := mul_le_mul_of_nonneg_right h100D_exp (Real.exp_pos (-(4 * (b : ℝ) / (D : ℝ) ^ 2))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    calc ((D : ℝ))⁻¹ * ‖∑ j ∈ tail,
            (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0)‖
        ≤ ((D : ℝ))⁻¹ * ((D : ℝ) ^ 2 * (alphaSpec D 3) ^ b) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hD_pos.le)
      _ = (D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ b * (alphaSpec D 1) ^ b := by
          rw [div_pow]; field_simp [hD_pos.ne', ha1_pos.ne']
      _ ≤ (D : ℝ) * Real.exp (-(4 * (b : ℝ) / (D : ℝ) ^ 2)) * (alphaSpec D 1) ^ b := by
          gcongr
      _ ≤ (1 / 100 : ℝ) * (alphaSpec D 1) ^ b :=
          mul_le_mul_of_nonneg_right hsmall (pow_nonneg ha1_pos.le b)
  -- Reverse triangle inequality `‖lead + tail‖ ≥ ‖lead‖ - ‖tail‖ ≥ 1.01 * α₁^b`.
  have hrev := norm_sub_norm_le
    (((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ b * betaSpec p D b 1 (elemSymVal (D - 1 - ℓ) c0)))
    (-(((D : ℂ))⁻¹ * ∑ j ∈ tail,
      (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal (D - 1 - ℓ) c0)))
  rw [sub_neg_eq_add, norm_neg] at hrev
  linarith

/-- Repaired `p = D = 3, d = 2` single-block boosting (fixing TR12-160 L671's "take `b` odd"):
for every **even** `b ≥ 2`, there exists a degree-`≤ 2` symmetric polynomial mod `3` with exact
correlation `(2 √3 / 3) * α₁^b ≥ (101 / 100) * α₁^b`, and for `b = 1` correlation `α₁^1`. -/
theorem gkv12_single_block_boost_p3_d2 :
    (∀ b : ℕ, 2 ≤ b → b % 2 = 0 →
      ∃ c : Fin 3 → ℤ, (101 / 100 : ℝ) * (alphaSpec 3 1) ^ b ≤ ‖corrSym (elemSymVal 2 c) b 3 2‖) ∧
    (∃ c : Fin 3 → ℤ, (alphaSpec 3 1) ^ 1 ≤ ‖corrSym (elemSymVal 2 c) 1 3 2‖) := by
  constructor
  · intro b hb hev
    obtain ⟨c, hc⟩ := gkv12_lem3_4_sym_interpolation 2 (fun k => betaStarFn b 1 3 k.1)
    refine ⟨c, ?_⟩
    have hper := symPoly_prime_pow_periodic Nat.prime_three (t := 1) (by omega : 2 < 3 ^ 1) c
    rw [gkv12_lem2_1_spectral_parity (by decide) (by decide : Odd 3) (by omega) _ hper]
    have hodd3 : oddLt 3 = {1} := by decide
    rw [hodd3, Finset.sum_singleton]
    have hbeta : betaSpec 3 3 b 1 (elemSymVal 2 c) = betaStar b 3 1 3 := by
      rw [← gkv12_thm3_1_betaStar (by decide : Odd 3) le_rfl b 3 1]
      unfold betaSpec
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hc ⟨k, hk⟩]
    rw [hbeta, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real]
    have ha1_pos : 0 < alphaSpec 3 1 := (alphaSpec_pos_of_lt (by omega : 1 < 3)).1
    rw [Real.norm_of_nonneg ha1_pos.le, (gkv12_lem3_3_p3_D3_repaired b).1 hev |>.2]
    have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hfac : (101 / 100 : ℝ) ≤ ((3 : ℝ))⁻¹ * (2 * Real.sqrt 3) := by linarith
    have hrw : (((3 : ℕ) : ℝ))⁻¹ * ((alphaSpec 3 1) ^ b * (2 * Real.sqrt 3)) =
        (((3 : ℝ))⁻¹ * (2 * Real.sqrt 3)) * (alphaSpec 3 1) ^ b := by push_cast; ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg ha1_pos.le b)
  · obtain ⟨c, hc⟩ := gkv12_lem3_4_sym_interpolation 2 (fun k => betaStarFn 1 1 3 k.1)
    refine ⟨c, ?_⟩
    have hper := symPoly_prime_pow_periodic Nat.prime_three (t := 1) (by omega : 2 < 3 ^ 1) c
    rw [gkv12_lem2_1_spectral_parity (by decide) (by decide : Odd 3) le_rfl _ hper]
    have hodd3 : oddLt 3 = {1} := by decide
    rw [hodd3, Finset.sum_singleton]
    have hbeta : betaSpec 3 3 1 1 (elemSymVal 2 c) = betaStar 1 3 1 3 := by
      rw [← gkv12_thm3_1_betaStar (by decide : Odd 3) le_rfl 1 3 1]
      unfold betaSpec
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hc ⟨k, hk⟩]
    rw [hbeta, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real]
    have ha1_pos : 0 < alphaSpec 3 1 := (alphaSpec_pos_of_lt (by omega : 1 < 3)).1
    rw [Real.norm_of_nonneg ha1_pos.le, (gkv12_lem3_3_p3_D3_repaired 1).2 rfl |>.2]
    have hrw : (((3 : ℕ) : ℝ))⁻¹ * ((alphaSpec 3 1) ^ 1 * 3) = (alphaSpec 3 1) ^ 1 := by push_cast; ring
    rw [hrw]

-- Helper: build a list of `k ≥ 1` blocks of size `b₀` (last block absorbs remainder `rem`) summing to `k * b₀ + rem`.
private theorem exists_partition_boost {d p D b₀ : ℕ} (hD3 : 3 ≤ D) (hb₀ : 1 ≤ b₀)
    (hboost : ∀ b, b₀ ≤ b → ∃ c : Fin (d + 1) → ℤ,
      (101 / 100 : ℝ) * (alphaSpec D 1) ^ b ≤ ‖corrSym (elemSymVal d c) b p 2‖) :
    ∀ (k rem : ℕ), 1 ≤ k →
      ∃ B : BlockSymPoly (k * b₀ + rem) d,
        (101 / 100 : ℝ) ^ k * (alphaSpec D 1) ^ (k * b₀ + rem) ≤ ‖corrComplex (k * b₀ + rem) p 2 B.eval‖
  | 0, _, hk => by omega
  | 1, rem, _ => by
      obtain ⟨c, hc⟩ := hboost (b₀ + rem) (by omega)
      refine ⟨BlockSymPoly.ofSym (1 * b₀ + rem) d c, ?_⟩
      rw [corrComplex_blockSymPoly]
      simp only [BlockSymPoly.ofSym, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, pow_one, one_mul]
      exact hc
  | k + 2, rem, _ => by
      obtain ⟨c1, hc1⟩ := hboost b₀ le_rfl
      obtain ⟨Brest, hrest⟩ := exists_partition_boost hD3 hb₀ hboost (k + 1) rem (by omega)
      have hsum : b₀ + ((k + 1) * b₀ + rem) = (k + 2) * b₀ + rem := by ring
      let B : BlockSymPoly ((k + 2) * b₀ + rem) d :=
        { blocks := (b₀, c1) :: Brest.blocks
          sum_sizes := by simp [Brest.sum_sizes, hsum] }
      refine ⟨B, ?_⟩
      rw [corrComplex_blockSymPoly]
      simp only [B, List.map_cons, List.prod_cons, norm_mul]
      have hrest' : (101 / 100 : ℝ) ^ (k + 1) * (alphaSpec D 1) ^ ((k + 1) * b₀ + rem) ≤
          ‖(Brest.blocks.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p 2)).prod‖ := by
        rw [← corrComplex_blockSymPoly Brest]
        exact hrest
      have ha_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
      have hnn2 : 0 ≤ (101 / 100 : ℝ) ^ (k + 1) * (alphaSpec D 1) ^ ((k + 1) * b₀ + rem) := by
        positivity
      have hmul := mul_le_mul hc1 hrest' hnn2 (norm_nonneg _)
      calc (101 / 100 : ℝ) ^ (k + 2) * (alphaSpec D 1) ^ ((k + 2) * b₀ + rem)
          = ((101 / 100 : ℝ) * (alphaSpec D 1) ^ b₀) *
            ((101 / 100 : ℝ) ^ (k + 1) * (alphaSpec D 1) ^ ((k + 1) * b₀ + rem)) := by
              rw [← hsum, pow_add, pow_succ']; ring
        _ ≤ ‖corrSym (elemSymVal d c1) b₀ p 2‖ *
            ‖(Brest.blocks.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p 2)).prod‖ := hmul

/-- **Theorem 1.2 (`gkv12_thm1_2_block_beats_sym`):** For every odd prime `p ≥ 3`, with explicit
constant `C = 40`, for every `t ≥ 1`, every `d` with `p^t > d ≥ 0.995 p^t - 1`
(`995 * p^t ≤ 1000 * (d + 1)`), and every `n : ℕ`, there exists a degree-`≤ d` block-symmetric
polynomial `B : BlockSymPoly n d` such that for EVERY degree-`≤ d` symmetric polynomial
`S : Fin (d + 1) → ℤ`:
`1.01 ^ ⌊n / (C * d² * max 1 (log₂ d))⌋ * ‖γ(S)‖ ≤ (p * d) * ‖γ(B)‖`. -/
theorem gkv12_thm1_2_block_beats_sym {p t d : ℕ} (hp_prime : p.Prime) (hp_odd : Odd p)
    (ht : 1 ≤ t) (hd_lt : d < p ^ t) (hd_lb : 995 * p ^ t ≤ 1000 * (d + 1)) (n : ℕ) :
    let b₀ := 40 * d ^ 2 * max 1 (Nat.log 2 d)
    ∃ B : BlockSymPoly n d, ∀ S : Fin (d + 1) → ℤ,
      (101 / 100 : ℝ) ^ (n / b₀) * ‖corrComplex n p 2 (symPolyEval n d S)‖ ≤
        ((p * d : ℕ) : ℝ) * ‖corrComplex n p 2 B.eval‖ := by
  intro b₀
  set D := p ^ t
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp_prime.two_le; omega
  have hD_odd : Odd D := hp_odd.pow
  have hD3 : 3 ≤ D := le_trans hp3 (by simpa [D] using Nat.pow_le_pow_right hp_prime.pos ht)
  have hd2 : 2 ≤ d := by omega
  have hD_le_pd : D ≤ p * d := by
    by_cases ht1 : t = 1
    · subst ht1; dsimp [D]; rw [pow_one]; nlinarith
    · have h1 : D ≤ 2 * d := by
        have hD5 : 5 ≤ D := by
          have : 3 ^ 2 ≤ p ^ t :=
            le_trans (Nat.pow_le_pow_left hp3 2) (Nat.pow_le_pow_right hp_prime.pos (by omega))
          dsimp [D]; omega
        omega
      nlinarith
  have hb₀_pos : 1 ≤ b₀ := by
    have : 1 ≤ max 1 (Nat.log 2 d) := le_max_left _ _
    have : 4 ≤ d ^ 2 := by nlinarith
    dsimp [b₀]; nlinarith
  -- Case 1: `n < b₀` (`n / b₀ = 0`). Pick any optimal/arbitrary block-symmetric = symmetric!
  by_cases hn_small : n < b₀
  · have hdiv0 : n / b₀ = 0 := Nat.div_eq_of_lt hn_small
    simp only [hdiv0, pow_zero, one_mul]
    -- Choose `S*` maximizing `‖corrComplex n p 2 (symPolyEval n d S)‖` over `Fin (d + 1) → ZMod p`.
    have hex_max : ∃ Smax : Fin (d + 1) → ℤ, ∀ S : Fin (d + 1) → ℤ,
        ‖corrComplex n p 2 (symPolyEval n d S)‖ ≤ ‖corrComplex n p 2 (symPolyEval n d Smax)‖ := by
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      let embed : (Fin (d + 1) → ZMod p) → (Fin (d + 1) → ℤ) := fun f j => ((f j).val : ℤ)
      have hfin_ne : (Finset.univ : Finset (Fin (d + 1) → ZMod p)).Nonempty := Finset.univ_nonempty
      obtain ⟨fmax, _, hfmax⟩ := Finset.exists_max_image Finset.univ
        (fun f => ‖corrComplex n p 2 (symPolyEval n d (embed f))‖) hfin_ne
      refine ⟨embed fmax, fun S => ?_⟩
      let fS : Fin (d + 1) → ZMod p := fun j => (S j : ZMod p)
      have heq : corrComplex n p 2 (symPolyEval n d S) =
          corrComplex n p 2 (symPolyEval n d (embed fS)) := by
        unfold corrComplex
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        apply zetaPow_eq_of_modEq hp_prime.ne_zero
        unfold symPolyEval elemSymVal
        have hsum_mod : ∀ s : Finset (Fin (d + 1)),
            ∑ j ∈ s, S j * (Nat.choose (hammingWeight x) j.1 : ℤ) ≡
            ∑ j ∈ s, embed fS j * (Nat.choose (hammingWeight x) j.1 : ℤ) [ZMOD (p : ℤ)] := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [Int.ModEq.refl]
          | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              refine Int.ModEq.add (Int.ModEq.mul_right _ ?_) ih
              dsimp only [embed, fS]
              exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
        exact hsum_mod Finset.univ
      rw [heq]
      exact hfmax fS (Finset.mem_univ fS)
    obtain ⟨Smax, hSmax⟩ := hex_max
    refine ⟨BlockSymPoly.ofSym n d Smax, fun S => ?_⟩
    have hev : (BlockSymPoly.ofSym n d Smax).eval = symPolyEval n d Smax :=
      funext (BlockSymPoly.eval_ofSym n d Smax)
    rw [hev]
    have hpd1 : (1 : ℝ) ≤ ((p * d : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ p * d)
    calc ‖corrComplex n p 2 (symPolyEval n d S)‖
        ≤ ‖corrComplex n p 2 (symPolyEval n d Smax)‖ := hSmax S
      _ = 1 * ‖corrComplex n p 2 (symPolyEval n d Smax)‖ := (one_mul _).symm
      _ ≤ ((p * d : ℕ) : ℝ) * ‖corrComplex n p 2 (symPolyEval n d Smax)‖ :=
          mul_le_mul_of_nonneg_right hpd1 (norm_nonneg _)
  -- Case 2: `b₀ ≤ n` (`1 ≤ n / b₀` and `1 ≤ n`).
  have hn_ge : b₀ ≤ n := le_of_not_gt hn_small
  have hn1 : 1 ≤ n := le_trans hb₀_pos hn_ge
  have hk1 : 1 ≤ n / b₀ := Nat.div_pos hn_ge hb₀_pos
  -- Upper bound any symmetric polynomial by `D * α₁^n ≤ (p * d) * α₁^n` via Eq. (9).
  have hsym_ub : ∀ S : Fin (d + 1) → ℤ,
      ‖corrComplex n p 2 (symPolyEval n d S)‖ ≤ ((p * d : ℕ) : ℝ) * (alphaSpec D 1) ^ n := by
    intro S
    rw [show symPolyEval n d S = fun x => elemSymVal d S (hammingWeight x) from rfl,
      corrComplex_sym]
    have hper := symPoly_prime_pow_periodic hp_prime hd_lt S
    have h9 := gkv12_eq9_sym_corr_le hp_prime.ne_zero hD_odd hD3 hn1 _ hper
    have ha_nn : 0 ≤ (alphaSpec D 1) ^ n := pow_nonneg (alphaSpec_pos_of_lt (by omega : 1 < D)).1.le n
    exact le_trans h9 (mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le_pd) ha_nn)
  -- Construct `B` achieving `‖corr(B)‖ ≥ 1.01^(n / b₀) * α₁^n`.
  have hB_ex : ∃ B : BlockSymPoly n d,
      (101 / 100 : ℝ) ^ (n / b₀) * (alphaSpec D 1) ^ n ≤ ‖corrComplex n p 2 B.eval‖ := by
    by_cases hD5 : 5 ≤ D
    · -- General regime `D ≥ 5`: verify `2 * D^2 * (log₂ D + 6) ≤ b₀`.
      have hd4 : 4 ≤ d := by omega
      have hD_le_2d : D ≤ 2 * d := by omega
      have hlog_d : 2 ≤ Nat.log 2 d := by
        have h2 : 2 ^ 2 ≤ d := by omega
        exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h2
      have hlog_D : Nat.log 2 D ≤ Nat.log 2 d + 1 := by
        calc Nat.log 2 D ≤ Nat.log 2 (2 * d) := Nat.log_mono_right hD_le_2d
          _ = Nat.log 2 d + 1 := by rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
      have hb₀_ge : 2 * D ^ 2 * (Nat.log 2 D + 6) ≤ b₀ := by
        have hmax : max 1 (Nat.log 2 d) = Nat.log 2 d := max_eq_right (by omega)
        dsimp only [b₀]
        rw [hmax]
        have hsq : D ^ 2 ≤ 4 * d ^ 2 := by nlinarith
        have hlin : Nat.log 2 D + 6 ≤ 5 * Nat.log 2 d := by omega
        nlinarith
      have hboost : ∀ b, b₀ ≤ b → ∃ c : Fin (d + 1) → ℤ,
          (101 / 100 : ℝ) * (alphaSpec D 1) ^ b ≤ ‖corrSym (elemSymVal d c) b p 2‖ := fun b hb =>
        gkv12_single_block_boost_D_ge_5 hp_prime hp_odd ht hD5 hd_lt hd_lb (le_trans hb₀_ge hb)
      obtain ⟨B0, hB0⟩ := exists_partition_boost hD3 hb₀_pos hboost (n / b₀) (n % b₀) hk1
      have hdiv : n / b₀ * b₀ + n % b₀ = n := Nat.div_add_mod' n b₀
      refine ⟨{ blocks := B0.blocks, sum_sizes := B0.sum_sizes.trans hdiv }, ?_⟩
      rw [corrComplex_blockSymPoly]
      have hB0' : (101 / 100 : ℝ) ^ (n / b₀) * (alphaSpec D 1) ^ (n / b₀ * b₀ + n % b₀) ≤
          ‖(B0.blocks.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p 2)).prod‖ := by
        simpa [corrComplex_blockSymPoly] using hB0
      simpa [hdiv] using hB0'
    · -- Special case `D = 3` (`p = 3, t = 1, d = 2`): split into `n / 2` blocks of size `2` (+ optional size `1`).
      have hD_eq3 : D = 3 := by obtain ⟨k, hk⟩ := hD_odd; omega
      have hp_eq3 : p = 3 := by
        have hpt : p ≤ p ^ t := by simpa using Nat.pow_le_pow_right hp_prime.pos ht
        dsimp [D] at hD_eq3; omega
      have hd_eq2 : d = 2 := by omega
      subst hp_eq3; subst hd_eq2
      have h2_le_b₀ : 2 ≤ b₀ := by dsimp [b₀]; omega
      obtain ⟨c2, hc2⟩ := gkv12_single_block_boost_p3_d2.1 2 le_rfl rfl
      obtain ⟨c1, hc1⟩ := gkv12_single_block_boost_p3_d2.2
      -- Build `m = n / 2` blocks of size `2` plus `n % 2` block of size `1`.
      let rep2 : ℕ → List (ℕ × (Fin 3 → ℤ)) := fun m => List.replicate m (2, c2)
      have hrep2_sum : ∀ m, (rep2 m |>.map Prod.fst).sum = 2 * m := by
        intro m
        simp only [rep2, List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]
      have hrep2_norm : ∀ m,
          (101 / 100 : ℝ) ^ m * (alphaSpec 3 1) ^ (2 * m) ≤
            ‖((rep2 m).map (fun blk => corrSym (elemSymVal 2 blk.2) blk.1 3 2)).prod‖ := by
        intro m
        have ha1_pos : 0 < alphaSpec 3 1 := (alphaSpec_pos_of_lt (by omega : 1 < 3)).1
        simp only [rep2, List.map_replicate, List.prod_replicate, norm_pow]
        calc (101 / 100 : ℝ) ^ m * (alphaSpec 3 1) ^ (2 * m)
            = ((101 / 100 : ℝ) * (alphaSpec 3 1) ^ 2) ^ m := by
                rw [mul_pow, ← pow_mul]
          _ ≤ ‖corrSym (elemSymVal 2 c2) 2 3 2‖ ^ m :=
                pow_le_pow_left₀ (by positivity) hc2 m
      have ha1_pos : 0 < alphaSpec 3 1 := (alphaSpec_pos_of_lt (by omega : 1 < 3)).1
      have hdiv_le : n / b₀ ≤ n / 2 := Nat.div_le_div_left h2_le_b₀ (by omega)
      have hpow_mono : (101 / 100 : ℝ) ^ (n / b₀) ≤ (101 / 100 : ℝ) ^ (n / 2) :=
        pow_le_pow_right₀ (by norm_num) hdiv_le
      by_cases hev : n % 2 = 0
      · have hn_eq : 2 * (n / 2) = n := by omega
        refine ⟨{ blocks := rep2 (n / 2), sum_sizes := (hrep2_sum (n / 2)).trans hn_eq }, ?_⟩
        rw [corrComplex_blockSymPoly, hD_eq3]
        calc (101 / 100 : ℝ) ^ (n / b₀) * (alphaSpec 3 1) ^ n
            ≤ (101 / 100 : ℝ) ^ (n / 2) * (alphaSpec 3 1) ^ (2 * (n / 2)) := by
              rw [hn_eq]; exact mul_le_mul_of_nonneg_right hpow_mono (pow_nonneg ha1_pos.le n)
          _ ≤ _ := hrep2_norm (n / 2)
      · have hn_eq : 1 + 2 * (n / 2) = n := by omega
        refine ⟨{ blocks := (1, c1) :: rep2 (n / 2),
                  sum_sizes := by simp [hrep2_sum, hn_eq] }, ?_⟩
        rw [corrComplex_blockSymPoly, hD_eq3]
        simp only [List.map_cons, List.prod_cons, norm_mul]
        calc (101 / 100 : ℝ) ^ (n / b₀) * (alphaSpec 3 1) ^ n
            ≤ (101 / 100 : ℝ) ^ (n / 2) * (alphaSpec 3 1) ^ (1 + 2 * (n / 2)) := by
              rw [hn_eq]; exact mul_le_mul_of_nonneg_right hpow_mono (pow_nonneg ha1_pos.le n)
          _ = (alphaSpec 3 1) ^ 1 * ((101 / 100 : ℝ) ^ (n / 2) * (alphaSpec 3 1) ^ (2 * (n / 2))) := by
              rw [pow_add]; ring
          _ ≤ ‖corrSym (elemSymVal 2 c1) 1 3 2‖ *
              ‖((rep2 (n / 2)).map (fun blk => corrSym (elemSymVal 2 blk.2) blk.1 3 2)).prod‖ :=
              mul_le_mul hc1 (hrep2_norm (n / 2)) (by positivity) (norm_nonneg _)
  obtain ⟨B, hB⟩ := hB_ex
  refine ⟨B, fun S => ?_⟩
  have hpd_nn : (0 : ℝ) ≤ ((p * d : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (101 / 100 : ℝ) ^ (n / b₀) * ‖corrComplex n p 2 (symPolyEval n d S)‖
      ≤ (101 / 100 : ℝ) ^ (n / b₀) * (((p * d : ℕ) : ℝ) * (alphaSpec D 1) ^ n) :=
        mul_le_mul_of_nonneg_left (hsym_ub S) (by positivity)
    _ = ((p * d : ℕ) : ℝ) * ((101 / 100 : ℝ) ^ (n / b₀) * (alphaSpec D 1) ^ n) := by ring
    _ ≤ ((p * d : ℕ) : ℝ) * ‖corrComplex n p 2 B.eval‖ := mul_le_mul_of_nonneg_left hB hpd_nn

/-- Ratio formulation of **Theorem 1.2**: whenever a symmetric polynomial `S` has nonzero parity
correlation, `‖γ(B)‖ / ‖γ(S)‖ ≥ 1.01 ^ ⌊n / (40 d² max 1 (log₂ d))⌋ / (p d)`. -/
theorem gkv12_thm1_2_ratio {p t d : ℕ} (hp_prime : p.Prime) (hp_odd : Odd p)
    (ht : 1 ≤ t) (hd_lt : d < p ^ t) (hd_lb : 995 * p ^ t ≤ 1000 * (d + 1)) (n : ℕ) :
    let b₀ := 40 * d ^ 2 * max 1 (Nat.log 2 d)
    ∃ B : BlockSymPoly n d, ∀ S : Fin (d + 1) → ℤ,
      0 < ‖corrComplex n p 2 (symPolyEval n d S)‖ →
      (101 / 100 : ℝ) ^ (n / b₀) / ((p * d : ℕ) : ℝ) ≤
        ‖corrComplex n p 2 B.eval‖ / ‖corrComplex n p 2 (symPolyEval n d S)‖ := by
  intro b₀
  obtain ⟨B, hB⟩ := gkv12_thm1_2_block_beats_sym hp_prime hp_odd ht hd_lt hd_lb n
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp_prime.two_le; omega
  have hd2 : 2 ≤ d := by
    have hD3 : 3 ≤ p ^ t := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp_prime.pos ht)
    omega
  have hpd_pos : (0 : ℝ) < ((p * d : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < p * d)
  refine ⟨B, fun S hS => ?_⟩
  rw [div_le_div_iff₀ hpd_pos hS]
  linarith [hB S]

/-! ## Section 3: Lemma 4.1 & Theorem 1.3 (`d = p^t` Lucas-Sharp Threshold) -/

-- Helper: if `z₀ ≠ z₁` both have norm `1`, then `‖z₀ + z₁‖ < 2`.
private theorem norm_add_lt_two_of_unit_ne {z₀ z₁ : ℂ}
    (h0 : ‖z₀‖ = 1) (h1 : ‖z₁‖ = 1) (hne : z₀ ≠ z₁) : ‖z₀ + z₁‖ < 2 := by
  have hsq : ‖z₀ + z₁‖ ^ 2 + ‖z₀ - z₁‖ ^ 2 = 2 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [h0, h1] at hsq
  have hdiff_pos : 0 < ‖z₀ - z₁‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hlt4 : ‖z₀ + z₁‖ ^ 2 < 4 := by linarith
  nlinarith [norm_nonneg (z₀ + z₁)]

-- Helper: a sum of `m ≥ 2` unit-norm complex numbers with first two terms distinct has norm `< m`.
private theorem norm_sum_lt_of_unit_first_two_ne {m : ℕ} (hm : 2 ≤ m) (z : ℕ → ℂ)
    (hunit : ∀ j < m, ‖z j‖ = 1) (hne : z 0 ≠ z 1) :
    ‖∑ j ∈ Finset.range m, z j‖ < (m : ℝ) := by
  have hsplit : Finset.range m = {0, 1} ∪ Finset.Ico 2 m := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Ico]; omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 m) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rw [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hhead : ‖z 0 + z 1‖ < 2 :=
    norm_add_lt_two_of_unit_ne (hunit 0 (by omega)) (hunit 1 (by omega)) hne
  have htail : ‖∑ j ∈ Finset.Ico 2 m, z j‖ ≤ ((m - 2 : ℕ) : ℝ) := by
    calc ‖∑ j ∈ Finset.Ico 2 m, z j‖
        ≤ ∑ j ∈ Finset.Ico 2 m, ‖z j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.Ico 2 m, (1 : ℝ) := Finset.sum_congr rfl fun j hj =>
            hunit j (Finset.mem_Ico.mp hj).2
      _ = ((m - 2 : ℕ) : ℝ) := by simp
  have htri := norm_add_le (z 0 + z 1) (∑ j ∈ Finset.Ico 2 m, z j)
  have hmR : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by rw [Nat.cast_sub hm]; push_cast; ring
  linarith

/-- **Lemma 4.1 (`gkv12_lem4_1_deg_p_pow`):** For every odd prime `p`, `t ≥ 2`, `D = p ^ t`,
`d = p ^ (t - 1) = D / p`, anchored directly on
`PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow`:
1. Every degree-`≤ d` symmetric polynomial `c` has `‖β(c, n)‖` strictly `< D` and independent of `n`;
2. There exists a uniform maximum `M_max ∈ (0, D)` attained by some degree-`≤ d` symmetric
   polynomial `c*` across all `n : ℕ`. -/
theorem gkv12_lem4_1_deg_p_pow {p t : ℕ} (hp_prime : p.Prime) (hp_odd : Odd p) (ht : 2 ≤ t) :
    let D := p ^ t
    let d := p ^ (t - 1)
    ∃ M_max : ℝ, 0 < M_max ∧ M_max < (D : ℝ) ∧
      (∀ (n : ℕ) (c : Fin (d + 1) → ℤ), ‖betaSpec p D n 1 (elemSymVal d c)‖ ≤ M_max) ∧
      (∃ cStar : Fin (d + 1) → ℤ, ∀ n : ℕ, ‖betaSpec p D n 1 (elemSymVal d cStar)‖ = M_max) := by
  intro D d
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp_prime.two_le; omega
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have hd_odd : Odd d := hp_odd.pow
  have hd_ge3 : 3 ≤ d := by
    have h1 : p ≤ p ^ (t - 1) := by simpa using Nat.pow_le_pow_right hp_pos (by omega : 1 ≤ t - 1)
    exact le_trans hp3 h1
  have hD_eq : D = p * d := by
    dsimp [D, d]
    rw [mul_comm, ← pow_succ]
    congr 1; omega
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hDR_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  -- Step 1: Compute `betaSpec` in closed form for any `c : Fin (d + 1) → ℤ` (Eq. 15).
  -- Let `r' k := ∑ j : Fin d, c j.castSucc * C(k, j)` (degree `< d`, period `d`!).
  let rLower : (Fin (d + 1) → ℤ) → ℕ → ℤ := fun c k =>
    ∑ j : Fin d, c j.castSucc * (Nat.choose k j.1 : ℤ)
  have hbeta_eq15 : ∀ (n : ℕ) (c : Fin (d + 1) → ℤ),
      let cd : ℤ := c (Fin.last d)
      betaSpec p D n 1 (elemSymVal d c) =
        if (p : ℤ) ∣ (cd + ((p + 1) / 2 : ℕ)) then
          (p : ℂ) * ∑ j ∈ Finset.range d,
            (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
              Complex.exp ((Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I)
        else if (p : ℤ) ∣ (cd + ((p - 1) / 2 : ℕ)) then
          (p : ℂ) * ∑ j ∈ Finset.range d,
            (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
              Complex.exp ((-(Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I)
        else 0 := by
    intro n c cd
    -- First, decompose `elemSymVal d c (j + ℓ * d) ≡ rLower c j + cd * ℓ [ZMOD p]` via AH94 Lucas!
    have hsplit_r : ∀ (ℓ j : ℕ), j < d →
        elemSymVal d c (j + ℓ * d) ≡ rLower c j + cd * (ℓ : ℤ) [ZMOD (p : ℤ)] := by
      intro ℓ j hj
      unfold elemSymVal
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      -- Lower terms have period `d = p ^ (t - 1)` by `choose_add_prime_pow_modEq`.
      have hlow : ∑ i : Fin d, c i.castSucc * (Nat.choose (j + ℓ * d) i.castSucc.1 : ℤ) ≡
          rLower c j [ZMOD (p : ℤ)] := by
        unfold rLower
        have hper_mul : ∀ (i : Fin d) (m : ℕ),
            Nat.choose (j + m * d) i.1 % p = Nat.choose j i.1 % p := by
          intro i m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [show j + (m + 1) * d = (j + m * d) + d by ring]
              exact (choose_add_prime_pow_modEq hp_prime (t - 1) i.1 (j + m * d) i.2).trans ih
        have hsum : ∀ s : Finset (Fin d),
            ∑ i ∈ s, c i.castSucc * (Nat.choose (j + ℓ * d) i.1 : ℤ) ≡
            ∑ i ∈ s, c i.castSucc * (Nat.choose j i.1 : ℤ) [ZMOD (p : ℤ)] := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [Int.ModEq.refl]
          | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              refine Int.ModEq.add (Int.ModEq.mul_left _ ?_) ih
              exact_mod_cast hper_mul a ℓ
        simpa [Fin.val_castSucc] using hsum Finset.univ
      -- Top term `C(j + ℓ * d, d) % p = ℓ % p` directly by `AH94.lucas_choose_prime_pow`!
      have htop : cd * (Nat.choose (j + ℓ * d) d : ℤ) ≡ cd * (ℓ : ℤ) [ZMOD (p : ℤ)] := by
        apply Int.ModEq.mul_left
        have hluc := PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow hp_prime (j + ℓ * d) (t - 1)
        have hdiv : (j + ℓ * d) / d = ℓ := by
          rw [Nat.add_mul_div_right _ _ (by omega : 0 < d), Nat.div_eq_of_lt hj, zero_add]
        dsimp [d] at hdiv ⊢
        rw [hdiv] at hluc
        exact_mod_cast hluc
      exact hlow.add htop
    -- Rewrite `betaSpec` by splitting `range D = range (p * d)` into `ℓ < p` and `j < d`.
    unfold betaSpec
    rw [hD_eq]
    have hmul_sum : ∀ (M : ℕ) (g : ℕ → ℂ),
        ∑ k ∈ Finset.range (M * d), g k =
          ∑ ℓ ∈ Finset.range M, ∑ j ∈ Finset.range d, g (j + ℓ * d) := by
      intro M g
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
    rw [hmul_sum p, Finset.sum_comm, Finset.mul_sum]
    -- Evaluate the inner sum over `ℓ ∈ range p` for each fixed `j < d`.
    have hinner : ∀ j ∈ Finset.range d,
        2 * ∑ ℓ ∈ Finset.range p,
          (-1 : ℂ) ^ (j + ℓ * d) * zetaPow p (elemSymVal d c (j + ℓ * d)) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * ((j + ℓ * d : ℕ) : ℝ)) /
              (2 * ((p * d : ℕ) : ℝ))) : ℂ) =
        (if (p : ℤ) ∣ (cd + ((p + 1) / 2 : ℕ)) then
          (p : ℂ) * ((-1 : ℂ) ^ j * zetaPow p (rLower c j) *
            Complex.exp ((Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I))
         else if (p : ℤ) ∣ (cd + ((p - 1) / 2 : ℕ)) then
          (p : ℂ) * ((-1 : ℂ) ^ j * zetaPow p (rLower c j) *
            Complex.exp ((-(Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I))
         else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      set θ : ℝ := Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ))
      have hterm : ∀ ℓ ∈ Finset.range p,
          (-1 : ℂ) ^ (j + ℓ * d) * zetaPow p (elemSymVal d c (j + ℓ * d)) *
            (Real.cos (Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * ((j + ℓ * d : ℕ) : ℝ)) /
              (2 * ((p * d : ℕ) : ℝ))) : ℂ) =
          ((-1 : ℂ) ^ j * zetaPow p (rLower c j) / 2) *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              zetaPow p ((cd + ((p + 1) / 2 : ℕ)) * (ℓ : ℤ)) +
             Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) *
              zetaPow p ((cd + ((p - 1) / 2 : ℕ)) * (ℓ : ℤ))) := by
        intro ℓ _
        rw [zetaPow_eq_of_modEq hp_ne (hsplit_r ℓ j hj), zetaPow_add]
        have hpow : (-1 : ℂ) ^ (j + ℓ * d) = (-1 : ℂ) ^ j * (-1 : ℂ) ^ ℓ := by
          rw [pow_add, pow_mul', hd_odd.neg_one_pow]
        have hcos_arg : Real.pi * (1 : ℕ) * ((n : ℝ) - 2 * ((j + ℓ * d : ℕ) : ℝ)) /
            (2 * ((p * d : ℕ) : ℝ)) = -(θ + (ℓ : ℝ) * Real.pi / (p : ℝ)) := by
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
          dsimp [θ]; rw [hD_eq]; push_cast; field_simp [hdR, hpR]; ring
        rw [hpow, hcos_arg, Real.cos_neg, Complex.ofReal_cos, Complex.cos]
        -- Convert `(-1)^ℓ * exp(± i ℓ π / p)` to `zetaPow p (((p ± 1)/2) * ℓ)`.
        have hplus : (-1 : ℂ) ^ ℓ * Complex.exp (((θ + (ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) * zetaPow p ((((p + 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ)) := by
          have h1 : (((θ + (ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
              (θ : ℂ) * Complex.I + (((ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, Complex.exp_add]
          have h2 : (-1 : ℂ) ^ ℓ = Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) := by
            rw [← zetaPow_two_nat]
            unfold zetaPow; congr 1; push_cast; ring
          rw [h2]
          have h3 : Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) *
              Complex.exp ((((ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
              zetaPow p ((((p + 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ)) := by
            rw [← Complex.exp_add]
            unfold zetaPow
            rw [← add_mul, ← Complex.ofReal_add]
            congr 1
            have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
            have h2p1 : 2 * (((p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) + 1 := by
              have hnat : 2 * ((p + 1) / 2) = p + 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
              exact_mod_cast hnat
            have hreal : (ℓ : ℝ) * Real.pi + (ℓ : ℝ) * Real.pi / (p : ℝ) =
                2 * Real.pi * (((((p + 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
              rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
              field_simp [hpR]
              nlinarith
            have hC : (((ℓ : ℝ) * Real.pi + (ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) =
                ((2 * Real.pi * (((((p + 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℝ) : ℂ) :=
              congrArg Complex.ofReal hreal
            rw [hC]
          calc Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) *
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  Complex.exp ((((ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I))
              = Complex.exp ((θ : ℂ) * Complex.I) *
                (Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) *
                  Complex.exp ((((ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [h3]
        have hminus : (-1 : ℂ) ^ ℓ * Complex.exp (-(((θ + (ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
            Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) * zetaPow p ((((p - 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ)) := by
          have h1 : -(((θ + (ℓ : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((-(θ : ℝ) : ℂ) * Complex.I) + (((-((ℓ : ℝ) * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, Complex.exp_add]
          have h2 : (-1 : ℂ) ^ ℓ = Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) := by
            rw [← zetaPow_two_nat]; unfold zetaPow; congr 1; push_cast; ring
          rw [h2]
          have h3 : Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) *
              Complex.exp (((-((ℓ : ℝ) * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
              zetaPow p ((((p - 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ)) := by
            rw [← Complex.exp_add]
            unfold zetaPow
            rw [← add_mul, ← Complex.ofReal_add]
            congr 1
            have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
            have h2p1 : 2 * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              have hnat : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
              have hcast : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := congrArg Nat.cast hnat
              rw [Nat.cast_sub (by omega : 1 ≤ p)] at hcast; push_cast at hcast; exact hcast
            have hreal : (ℓ : ℝ) * Real.pi + -((ℓ : ℝ) * Real.pi / (p : ℝ)) =
                2 * Real.pi * (((((p - 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
              rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
              field_simp [hpR]
              nlinarith
            have hC : (((ℓ : ℝ) * Real.pi + -((ℓ : ℝ) * Real.pi / (p : ℝ)) : ℝ) : ℂ) =
                ((2 * Real.pi * (((((p - 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ) : ℤ) : ℝ) / (p : ℝ) : ℝ) : ℂ) :=
              congrArg Complex.ofReal hreal
            rw [hC]
          calc Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) *
                (Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((-((ℓ : ℝ) * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I))
              = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((ℓ : ℝ) * Real.pi : ℝ) * Complex.I) *
                  Complex.exp (((-((ℓ : ℝ) * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [h3]
        have hz_plus : zetaPow p (cd * (ℓ : ℤ)) * zetaPow p ((((p + 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ)) =
            zetaPow p ((cd + ((p + 1) / 2 : ℕ)) * (ℓ : ℤ)) := by
          rw [← zetaPow_add]; congr 1; ring
        have hz_minus : zetaPow p (cd * (ℓ : ℤ)) * zetaPow p ((((p - 1) / 2 : ℕ) : ℤ) * (ℓ : ℤ)) =
            zetaPow p ((cd + ((p - 1) / 2 : ℕ)) * (ℓ : ℤ)) := by
          rw [← zetaPow_add]; congr 1; ring
        have hneg_I : -(↑(θ + ↑ℓ * π / ↑p) : ℂ) * I = -(↑(θ + ↑ℓ * π / ↑p) * I) := by ring
        rw [hneg_I]
        calc (-1 : ℂ) ^ j * (-1 : ℂ) ^ ℓ * (zetaPow p (rLower c j) * zetaPow p (cd * ↑ℓ)) *
              ((Complex.exp (↑(θ + ↑ℓ * π / ↑p) * I) + Complex.exp (-(↑(θ + ↑ℓ * π / ↑p) * I))) / 2)
            = ((-1 : ℂ) ^ j * zetaPow p (rLower c j) / 2) *
              (zetaPow p (cd * ↑ℓ) * ((-1 : ℂ) ^ ℓ * Complex.exp (↑(θ + ↑ℓ * π / ↑p) * I)) +
               zetaPow p (cd * ↑ℓ) * ((-1 : ℂ) ^ ℓ * Complex.exp (-(↑(θ + ↑ℓ * π / ↑p) * I)))) := by
                ring
          _ = ((-1 : ℂ) ^ j * zetaPow p (rLower c j) / 2) *
              (Complex.exp (↑θ * I) * (zetaPow p (cd * ↑ℓ) * zetaPow p (↑((p + 1) / 2) * ↑ℓ)) +
               Complex.exp ((-(θ : ℝ) : ℂ) * I) * (zetaPow p (cd * ↑ℓ) * zetaPow p (↑((p - 1) / 2) * ↑ℓ))) := by
                rw [hplus, hminus]; ring
          _ = _ := by rw [hz_plus, hz_minus]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        sum_zetaPow_orthog hp_pos (cd + ((p + 1) / 2 : ℕ)),
        sum_zetaPow_orthog hp_pos (cd + ((p - 1) / 2 : ℕ))]
      -- The two divisibility conditions are mutually exclusive since `(p+1)/2 - (p-1)/2 = 1` and `p ≥ 3`!
      have hdiff1 : (cd + ((p + 1) / 2 : ℕ)) - (cd + ((p - 1) / 2 : ℕ)) = 1 := by
        have hnat : (p + 1) / 2 = (p - 1) / 2 + 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega
        have hcast : (((p + 1) / 2 : ℕ) : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hnat
        linarith
      by_cases h1 : (p : ℤ) ∣ (cd + ((p + 1) / 2 : ℕ))
      · have hnot2 : ¬ ((p : ℤ) ∣ (cd + ((p - 1) / 2 : ℕ))) := by
          intro h2
          have hd1 : (p : ℤ) ∣ (1 : ℤ) := by rw [← hdiff1]; exact dvd_sub h1 h2
          have hp1 : p ∣ 1 := Int.ofNat_dvd.mp hd1
          have := Nat.le_of_dvd (by omega) hp1
          omega
        simp only [h1, hnot2, ↓reduceIte, mul_zero, add_zero]
        ring
      · simp only [h1, ↓reduceIte, mul_zero, zero_add]
        by_cases h2 : (p : ℤ) ∣ (cd + ((p - 1) / 2 : ℕ))
        · simp only [h2, ↓reduceIte, Complex.ofReal_neg]; ring
        · simp only [h2, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases h1 : (p : ℤ) ∣ (cd + ((p + 1) / 2 : ℕ))
    · simp only [h1, ↓reduceIte, ← Finset.mul_sum, ← hD_eq]
    · by_cases h2 : (p : ℤ) ∣ (cd + ((p - 1) / 2 : ℕ))
      · simp only [h1, h2, ↓reduceIte, ← Finset.mul_sum, ← hD_eq]
      · simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero]
  -- Step 2: Notice `‖betaSpec p D n 1 (elemSymVal d c)‖` is independent of `n` and `< D`!
  let baseNorm : (Fin (d + 1) → ℤ) → ℝ := fun c =>
    let cd : ℤ := c (Fin.last d)
    if (p : ℤ) ∣ (cd + ((p + 1) / 2 : ℕ)) then
      (p : ℝ) * ‖∑ j ∈ Finset.range d,
        (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
          Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I)‖
    else if (p : ℤ) ∣ (cd + ((p - 1) / 2 : ℕ)) then
      (p : ℝ) * ‖∑ j ∈ Finset.range d,
        (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
          Complex.exp ((-(Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I)‖
    else 0
  have hnorm_indep : ∀ (n : ℕ) (c : Fin (d + 1) → ℤ),
      ‖betaSpec p D n 1 (elemSymVal d c)‖ = baseNorm c := by
    intro n c
    rw [hbeta_eq15 n c]
    dsimp only [baseNorm]
    split_ifs with h1 h2
    · -- Factor out `exp(-i π n / (2D))` of unit norm!
      have hfac : ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
            Complex.exp ((Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I) =
          Complex.exp ((-(Real.pi * (n : ℝ) / (2 * (D : ℝ))) : ℝ) * Complex.I) *
          ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
            Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : Complex.exp ((Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I) =
            Complex.exp ((-(Real.pi * (n : ℝ) / (2 * (D : ℝ))) : ℝ) * Complex.I) *
            Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he]; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, one_mul]
    · have hfac : ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
            Complex.exp ((-(Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I) =
          Complex.exp ((Real.pi * (n : ℝ) / (2 * (D : ℝ)) : ℝ) * Complex.I) *
          ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * zetaPow p (rLower c j) *
            Complex.exp ((-(Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : Complex.exp ((-(Real.pi * (2 * (j : ℝ) - (n : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I) =
            Complex.exp ((Real.pi * (n : ℝ) / (2 * (D : ℝ)) : ℝ) * Complex.I) *
            Complex.exp ((-(Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ))) : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he]; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp
  -- Step 3: Strict upper bound `baseNorm c < D` for every `c` (comparing `j = 0` and `j = 1`!).
  have hlt_D : ∀ c : Fin (d + 1) → ℤ, baseNorm c < (D : ℝ) := by
    intro c
    dsimp only [baseNorm]
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    have hDR : (D : ℝ) = (p : ℝ) * (d : ℝ) := by exact_mod_cast hD_eq
    split_ifs with h1 h2
    · rw [hDR]
      refine mul_lt_mul_of_pos_left ?_ hpR
      refine norm_sum_lt_of_unit_first_two_ne (by omega : 2 ≤ d) _ ?_ ?_
      · intro j _
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          zetaPow_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
      · intro heq
        -- Raise both sides to the `p`-th power: `1 = -exp(i π p / D)`, impossible since `0 < p / D < 1`!
        have hp_eq := congrArg (fun z : ℂ => z ^ p) heq
        simp only [Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, pow_zero, one_mul, mul_one, Nat.cast_one, pow_one, mul_pow,
          hp_odd.neg_one_pow, ← Complex.exp_nat_mul] at hp_eq
        have hz1 : ∀ k : ℤ, (zetaPow p k) ^ p = 1 := fun k => by
          rw [zetaPow_pow, zetaPow_eq_one_iff hp_pos]; exact ⟨k, by ring⟩
        rw [hz1, hz1] at hp_eq
        have harg : (p : ℂ) * ((Real.pi * 2 / (2 * ((p : ℝ) * (d : ℝ))) : ℝ) * Complex.I) =
            ((Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpR' : (p : ℝ) ≠ 0 := hpR.ne'
          push_cast; field_simp [hdR, hpR']
        rw [harg] at hp_eq
        simp only [neg_mul, one_mul, mul_one] at hp_eq
        have him := congrArg Complex.im hp_eq
        simp only [Complex.one_im, Complex.neg_im, Complex.exp_ofReal_mul_I_im] at him
        have hsin_pos : 0 < Real.sin (Real.pi / (d : ℝ)) := by
          apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
          have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
          nlinarith [Real.pi_pos]
        linarith
    · rw [hDR]
      refine mul_lt_mul_of_pos_left ?_ hpR
      refine norm_sum_lt_of_unit_first_two_ne (by omega : 2 ≤ d) _ ?_ ?_
      · intro j _
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          zetaPow_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
      · intro heq
        have hp_eq := congrArg (fun z : ℂ => z ^ p) heq
        simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, pow_zero, one_mul, mul_one, Nat.cast_one, pow_one, mul_pow,
          hp_odd.neg_one_pow, ← Complex.exp_nat_mul] at hp_eq
        have hz1 : ∀ k : ℤ, (zetaPow p k) ^ p = 1 := fun k => by
          rw [zetaPow_pow, zetaPow_eq_one_iff hp_pos]; exact ⟨k, by ring⟩
        rw [hz1, hz1] at hp_eq
        have harg : (p : ℂ) * ((-(Real.pi * 2 / (2 * ((p : ℝ) * (d : ℝ)))) : ℝ) * Complex.I) =
            ((-(Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpR' : (p : ℝ) ≠ 0 := hpR.ne'
          push_cast; field_simp [hdR, hpR']
        rw [harg] at hp_eq
        simp only [neg_mul, one_mul, mul_one] at hp_eq
        have him := congrArg Complex.im hp_eq
        simp only [Complex.one_im, Complex.neg_im, Complex.exp_ofReal_mul_I_im,
          Real.sin_neg, neg_neg] at him
        have hsin_pos : 0 < Real.sin (Real.pi / (d : ℝ)) := by
          apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
          have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
          nlinarith [Real.pi_pos]
        linarith
    · exact hDR_pos
  -- Step 4: Existence of a degree-`≤ d` polynomial with `baseNorm c > 0` (flip `r'(0)` by `1`!).
  have hex_pos : ∃ c₀ : Fin (d + 1) → ℤ, 0 < baseNorm c₀ := by
    let cA : Fin (d + 1) → ℤ := fun j => if j = Fin.last d then ((p - 1) / 2 : ℕ) else 0
    let cB : Fin (d + 1) → ℤ := fun j =>
      if j = Fin.last d then ((p - 1) / 2 : ℕ) else if j.1 = 0 then 1 else 0
    have hdvd_p : (p : ℤ) ∣ ((((p - 1) / 2 : ℕ) : ℤ) + (((p + 1) / 2 : ℕ) : ℤ)) := by
      have hsum : (p - 1) / 2 + (p + 1) / 2 = p := by obtain ⟨k, rfl⟩ := hp_odd; omega
      have hcast : (((p - 1) / 2 : ℕ) : ℤ) + (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hsum
      rw [hcast]
    -- Compute `rLower cA j = 0` and `rLower cB j = 1`? Wait: `cB 0 = 1` shifts ALL `rLower cB j` by `1`!
    -- Better: use Lemma 3.4 on `Fin d` to flip ONLY `j = 0` (`aA ≡ 0`, `aB = [1, 0, ..., 0]`)!
    obtain ⟨cLowB, hcLowB⟩ := gkv12_lem3_4_sym_interpolation (d - 1)
      (fun k => if k.1 = 0 then 1 else 0)
    let cB' : Fin (d + 1) → ℤ := fun j =>
      if h : j.1 < d then cLowB ⟨j.1, by omega⟩ else ((p - 1) / 2 : ℕ)
    have hrA : ∀ j < d, rLower cA j = 0 := by
      intro j _
      unfold rLower
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i
      simp [cA, hne]
    have hrB : ∀ j < d, rLower cB' j = if j = 0 then 1 else 0 := by
      intro j hj
      have heq : rLower cB' j = elemSymVal (d - 1) cLowB j := by
        unfold rLower elemSymVal
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _; exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _
          have hlt : i.1 < d := i.2
          dsimp only [cB']
          simp only [Fin.val_castSucc, hlt, ↓reduceDIte]
      rw [heq]
      exact hcLowB ⟨j, by omega⟩
    let SA : ℂ := ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * zetaPow p (rLower cA j) *
      Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I)
    let SB : ℂ := ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * zetaPow p (rLower cB' j) *
      Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I)
    have hdiff : SB - SA = zetaPow p 1 - 1 := by
      dsimp only [SA, SB]
      rw [← Finset.sum_sub_distrib]
      have h0mem : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hrest : ∑ j ∈ (Finset.range d).erase 0,
          ((-1 : ℂ) ^ j * zetaPow p (rLower cB' j) *
            Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I) -
           (-1 : ℂ) ^ j * zetaPow p (rLower cA j) *
            Complex.exp ((Real.pi * (2 * (j : ℝ)) / (2 * (D : ℝ)) : ℝ) * Complex.I)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hjd : j < d := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        rw [hrA j hjd, hrB j hjd]
        simp only [hj0, ↓reduceIte, sub_self]
      rw [hrest, add_zero, hrA 0 (by omega), hrB 0 (by omega)]
      simp
    have hne : SB ≠ SA := by
      intro h
      have hz : zetaPow p 1 = 1 := sub_eq_zero.mp (by rw [← hdiff, h, sub_self])
      have hd1 : (p : ℤ) ∣ 1 := (zetaPow_eq_one_iff hp_pos 1).mp hz
      have hp1 : p ∣ 1 := Int.ofNat_dvd.mp hd1
      have := Nat.le_of_dvd (by omega) hp1
      omega
    have hbaseA : baseNorm cA = (p : ℝ) * ‖SA‖ := by
      dsimp only [baseNorm, cA]
      simp only [hdvd_p, ↓reduceIte]
      rfl
    have hbaseB : baseNorm cB' = (p : ℝ) * ‖SB‖ := by
      dsimp only [baseNorm, cB']
      have hnot : ¬ ((Fin.last d).1 < d) := by simp
      simp only [hnot, ↓reduceDIte, hdvd_p, ↓reduceIte]
      rfl
    by_cases hSA : SA = 0
    · refine ⟨cB', ?_⟩
      rw [hbaseB]
      exact mul_pos (Nat.cast_pos.mpr hp_pos) (norm_pos_iff.mpr (by rwa [hSA] at hne))
    · refine ⟨cA, ?_⟩
      rw [hbaseA]
      exact mul_pos (Nat.cast_pos.mpr hp_pos) (norm_pos_iff.mpr hSA)
  -- Step 5: `baseNorm c` depends only on `c mod p` (`Fin (d + 1) → ZMod p`), so it attains a finite max!
  have : NeZero p := ⟨hp_ne⟩
  let embed : (Fin (d + 1) → ZMod p) → (Fin (d + 1) → ℤ) := fun f j => ((f j).val : ℤ)
  have hmod_inv : ∀ c : Fin (d + 1) → ℤ,
      baseNorm c = baseNorm (embed (fun j => (c j : ZMod p))) := by
    intro c
    rw [← hnorm_indep 0 c, ← hnorm_indep 0 (embed (fun j => (c j : ZMod p)))]
    congr 1
    unfold betaSpec
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; congr 1
    apply zetaPow_eq_of_modEq hp_ne
    unfold elemSymVal
    have hsum_mod : ∀ s : Finset (Fin (d + 1)),
        ∑ j ∈ s, c j * (Nat.choose k j.1 : ℤ) ≡
        ∑ j ∈ s, embed (fun i => (c i : ZMod p)) j * (Nat.choose k j.1 : ℤ) [ZMOD (p : ℤ)] := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Int.ModEq.refl]
      | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          refine Int.ModEq.add (Int.ModEq.mul_right _ ?_) ih
          dsimp only [embed]
          exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simp)
    exact hsum_mod Finset.univ
  obtain ⟨fmax, _, hfmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1) → ZMod p))
    (fun f => baseNorm (embed f)) Finset.univ_nonempty
  obtain ⟨c₀, hc₀⟩ := hex_pos
  refine ⟨baseNorm (embed fmax), ?_, hlt_D (embed fmax), ?_, ⟨embed fmax, fun n => hnorm_indep n _⟩⟩
  · calc 0 < baseNorm c₀ := hc₀
      _ = baseNorm (embed (fun j => (c₀ j : ZMod p))) := hmod_inv c₀
      _ ≤ baseNorm (embed fmax) := hfmax (fun j => (c₀ j : ZMod p)) (Finset.mem_univ _)
  · intro n c
    rw [hnorm_indep n c, hmod_inv c]
    exact hfmax (fun j => (c j : ZMod p)) (Finset.mem_univ _)

/-- **Theorem 1.3 (`gkv12_thm1_3_sym_beats_block_prime_pow`):** Fix any odd prime `p` and degree
`d = p ^ t` (`t ≥ 1`). There exists a constant `c₀ ≥ 1` such that for every `n ≥ 2 * c₀` and
every degree-`≤ d` block-symmetric polynomial `B : BlockSymPoly n d` with at least `2` blocks
all of size `≥ c₀`, there exists a degree-`≤ d` symmetric polynomial `S` strictly (and
exponentially in block count) outperforming `B` against parity. -/
theorem gkv12_thm1_3_sym_beats_block_prime_pow {p t : ℕ} (hp_prime : p.Prime) (hp_odd : Odd p)
    (ht : 1 ≤ t) :
    let d := p ^ t
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧
      ∀ (n : ℕ) (B : BlockSymPoly n d),
        2 ≤ B.blocks.length →
        (∀ blk ∈ B.blocks, c₀ ≤ blk.1) →
        ∃ S : Fin (d + 1) → ℤ,
          ‖corrComplex n p 2 B.eval‖ < ‖corrComplex n p 2 (symPolyEval n d S)‖ := by
  intro d
  set D := p ^ (t + 1)
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp_prime.two_le; omega
  have hD_odd : Odd D := hp_odd.pow
  have hD5 : 5 ≤ D := by
    have : 3 ^ 2 ≤ p ^ (t + 1) :=
      le_trans (Nat.pow_le_pow_left hp3 2) (Nat.pow_le_pow_right hp_prime.pos (by omega))
    dsimp [D]; omega
  have hd_lt : d < D := Nat.pow_lt_pow_right hp_prime.one_lt (Nat.lt_succ_self t)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  obtain ⟨M_max, hM_pos, hM_lt, hM_ub, ⟨cStar, hcStar⟩⟩ :=
    gkv12_lem4_1_deg_p_pow hp_prime hp_odd (t := t + 1) (by omega)
  -- Define `η = M_max / D ∈ (0, 1)` and `δ = η * (1 - η) / 4 > 0`.
  let η : ℝ := M_max / (D : ℝ)
  have hη_pos : 0 < η := div_pos hM_pos hD_pos
  have hη_lt1 : η < 1 := (div_lt_one hD_pos).mpr hM_lt
  let δ : ℝ := η * (1 - η) / 4
  have hδ_pos : 0 < δ := by positivity
  have hηδ_lt1 : η + δ < 1 := by dsimp [δ]; nlinarith
  have hsq_lt : (η + δ) ^ 2 < η - δ := by
    have hδ_le : δ ≤ 1 / 16 := by dsimp [δ]; nlinarith [sq_nonneg (η - 1 / 2)]
    have h4δ : 4 * δ = η * (1 - η) := by dsimp [δ]; ring
    nlinarith
  -- Choose `c₀ ≥ 1` so `D * (α_3 / α_1)^c₀ ≤ δ`.
  have hE1 := gkv12_erratum_E1_repaired (D := D) (by omega)
  have hr_lt1 : alphaSpec D 3 / alphaSpec D 1 < 1 := by
    have : (0 : ℝ) < 4 / (D : ℝ) ^ 2 := by positivity
    linarith [hE1.2.1]
  have htend : Filter.Tendsto (fun b : ℕ => (D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ b)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hE1.1 hr_lt1
    simpa using h0.const_mul (D : ℝ)
  have hev := (tendsto_order.mp htend).2 δ hδ_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  let c₀ : ℕ := max 1 N0
  refine ⟨c₀, le_max_left _ _, fun n B hm hblk_ge => ?_⟩
  have htail_bound : ∀ b : ℕ, c₀ ≤ b →
      ∀ c : Fin (d + 1) → ℤ,
        ‖corrSym (elemSymVal d c) b p 2‖ ≤ (η + δ) * (alphaSpec D 1) ^ b := by
    intro b hb c
    have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
    have hper := symPoly_prime_pow_periodic hp_prime hd_lt c
    rw [gkv12_lem2_1_spectral_parity hp_prime.ne_zero hD_odd hb1 _ hper]
    have h1_mem : 1 ∈ oddLt D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    let tail := (oddLt D).erase 1
    rw [← Finset.add_sum_erase _ _ h1_mem, mul_add]
    have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
    have ha3_pos : 0 < alphaSpec D 3 := (alphaSpec_pos_of_lt (by omega : 3 < D)).1
    have hlead : ‖((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ b * betaSpec p D b 1 (elemSymVal d c))‖ ≤
        η * (alphaSpec D 1) ^ b := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ha1_pos.le]
      have h1 := hM_ub b c
      dsimp [η]
      rw [div_eq_inv_mul]
      have hrw : ((D : ℝ))⁻¹ * ((alphaSpec D 1) ^ b * ‖betaSpec p D b 1 (elemSymVal d c)‖) =
          ((D : ℝ))⁻¹ * ‖betaSpec p D b 1 (elemSymVal d c)‖ * (alphaSpec D 1) ^ b := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hD_pos.le))
        (pow_nonneg ha1_pos.le b)
    have htail : ‖((D : ℂ))⁻¹ * ∑ j ∈ tail,
        (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal d c)‖ ≤
        δ * (alphaSpec D 1) ^ b := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard : tail.card ≤ D / 2 := by
        have hsub : oddLt D ⊆ (Finset.range (D / 2)).image (fun j => 2 * j + 1) := by
          intro j hj
          simp only [oddLt, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj ⊢
          exact ⟨j / 2, by omega, by omega⟩
        exact le_trans Finset.card_erase_le (le_trans (Finset.card_le_card hsub)
          (le_trans Finset.card_image_le (by simp)))
      have hsum_le : ‖∑ j ∈ tail,
          (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal d c)‖ ≤
          (D : ℝ) ^ 2 * (alphaSpec D 3) ^ b := by
        calc _ ≤ ∑ j ∈ tail, ‖(alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal d c)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _j ∈ tail, (alphaSpec D 3) ^ b * (2 * (D : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj_ne := (Finset.mem_erase.mp hj).1
                have hj_mem := (Finset.mem_erase.mp hj).2
                have hj_lt : j < D := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
                have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj_mem).2
                have hj_pos := (alphaSpec_pos_of_lt hj_lt).1
                have hj_le3 : alphaSpec D j ≤ alphaSpec D 3 := by
                  by_cases h3 : j = 3
                  · rw [h3]
                  · exact (alphaSpec_strictAnti (by omega) hj_lt).le
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hj_pos.le]
                exact mul_le_mul (pow_le_pow_left₀ hj_pos.le hj_le3 b) (betaSpec_norm_le _ _ _ _ _)
                  (norm_nonneg _) (pow_nonneg ha3_pos.le b)
          _ = (tail.card : ℝ) * ((alphaSpec D 3) ^ b * (2 * (D : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((D / 2 : ℕ) : ℝ) * ((alphaSpec D 3) ^ b * (2 * (D : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ (D : ℝ) ^ 2 * (alphaSpec D 3) ^ b := by
                have h2div : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.mul_div_le D 2
                nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (alphaSpec D 3) ^ b by positivity]
      have hb_N0 : N0 ≤ b := le_trans (le_max_right _ _) hb
      have hlt_δ : (D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ b < δ := hN0 b hb_N0
      calc ((D : ℝ))⁻¹ * ‖∑ j ∈ tail, (alphaSpec D j : ℂ) ^ b * betaSpec p D b j (elemSymVal d c)‖
          ≤ ((D : ℝ))⁻¹ * ((D : ℝ) ^ 2 * (alphaSpec D 3) ^ b) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hD_pos.le)
        _ = ((D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ b) * (alphaSpec D 1) ^ b := by
            rw [div_pow]; field_simp [hD_pos.ne', ha1_pos.ne']
        _ ≤ δ * (alphaSpec D 1) ^ b := mul_le_mul_of_nonneg_right hlt_δ.le (pow_nonneg ha1_pos.le b)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ η * (alphaSpec D 1) ^ b + δ * (alphaSpec D 1) ^ b := add_le_add hlead htail
      _ = (η + δ) * (alphaSpec D 1) ^ b := by ring
  -- Lower bound `cStar` on `n` variables: `‖γ(cStar, n)‖ ≥ (η - δ) * α₁^n`.
  have hn_ge : c₀ ≤ n := by
    have hne : B.blocks ≠ [] := by intro h; simp [h] at hm
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have h1 := hblk_ge hd (by simp [hcons])
    have hsum := B.sum_sizes
    rw [hcons] at hsum
    simp only [List.map_cons, List.sum_cons] at hsum
    omega
  have hsym_lb : (η - δ) * (alphaSpec D 1) ^ n ≤ ‖corrComplex n p 2 (symPolyEval n d cStar)‖ := by
    rw [show symPolyEval n d cStar = fun x => elemSymVal d cStar (hammingWeight x) from rfl,
      corrComplex_sym]
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
    have hper := symPoly_prime_pow_periodic hp_prime hd_lt cStar
    rw [gkv12_lem2_1_spectral_parity hp_prime.ne_zero hD_odd hn1 _ hper]
    have h1_mem : 1 ∈ oddLt D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    let tail := (oddLt D).erase 1
    rw [← Finset.add_sum_erase _ _ h1_mem, mul_add]
    have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
    have ha3_pos : 0 < alphaSpec D 3 := (alphaSpec_pos_of_lt (by omega : 3 < D)).1
    have hlead : ‖((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ n * betaSpec p D n 1 (elemSymVal d cStar))‖ =
        η * (alphaSpec D 1) ^ n := by
      have hcStar_n : ‖betaSpec p D n 1 (elemSymVal d cStar)‖ = M_max := hcStar n
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ha1_pos.le, hcStar_n]
      dsimp [η]; field_simp [hD_pos.ne']
    have htail : ‖((D : ℂ))⁻¹ * ∑ j ∈ tail,
        (alphaSpec D j : ℂ) ^ n * betaSpec p D n j (elemSymVal d cStar)‖ ≤
        δ * (alphaSpec D 1) ^ n := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard : tail.card ≤ D / 2 := by
        have hsub : oddLt D ⊆ (Finset.range (D / 2)).image (fun j => 2 * j + 1) := by
          intro j hj
          simp only [oddLt, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj ⊢
          exact ⟨j / 2, by omega, by omega⟩
        exact le_trans Finset.card_erase_le (le_trans (Finset.card_le_card hsub)
          (le_trans Finset.card_image_le (by simp)))
      have hsum_le : ‖∑ j ∈ tail,
          (alphaSpec D j : ℂ) ^ n * betaSpec p D n j (elemSymVal d cStar)‖ ≤
          (D : ℝ) ^ 2 * (alphaSpec D 3) ^ n := by
        calc _ ≤ ∑ j ∈ tail, ‖(alphaSpec D j : ℂ) ^ n * betaSpec p D n j (elemSymVal d cStar)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _j ∈ tail, (alphaSpec D 3) ^ n * (2 * (D : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj_ne := (Finset.mem_erase.mp hj).1
                have hj_mem := (Finset.mem_erase.mp hj).2
                have hj_lt : j < D := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
                have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj_mem).2
                have hj_pos := (alphaSpec_pos_of_lt hj_lt).1
                have hj_le3 : alphaSpec D j ≤ alphaSpec D 3 := by
                  by_cases h3 : j = 3
                  · rw [h3]
                  · exact (alphaSpec_strictAnti (by omega) hj_lt).le
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hj_pos.le]
                exact mul_le_mul (pow_le_pow_left₀ hj_pos.le hj_le3 n) (betaSpec_norm_le _ _ _ _ _)
                  (norm_nonneg _) (pow_nonneg ha3_pos.le n)
          _ = (tail.card : ℝ) * ((alphaSpec D 3) ^ n * (2 * (D : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((D / 2 : ℕ) : ℝ) * ((alphaSpec D 3) ^ n * (2 * (D : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ (D : ℝ) ^ 2 * (alphaSpec D 3) ^ n := by
                have h2div : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.mul_div_le D 2
                nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (alphaSpec D 3) ^ n by positivity]
      have hn_N0 : N0 ≤ n := le_trans (le_max_right _ _) hn_ge
      have hlt_δ : (D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ n < δ := hN0 n hn_N0
      calc ((D : ℝ))⁻¹ * ‖∑ j ∈ tail, (alphaSpec D j : ℂ) ^ n * betaSpec p D n j (elemSymVal d cStar)‖
          ≤ ((D : ℝ))⁻¹ * ((D : ℝ) ^ 2 * (alphaSpec D 3) ^ n) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hD_pos.le)
        _ = ((D : ℝ) * (alphaSpec D 3 / alphaSpec D 1) ^ n) * (alphaSpec D 1) ^ n := by
            rw [div_pow]; field_simp [hD_pos.ne', ha1_pos.ne']
        _ ≤ δ * (alphaSpec D 1) ^ n := mul_le_mul_of_nonneg_right hlt_δ.le (pow_nonneg ha1_pos.le n)
    have hrev := norm_sub_norm_le
      (((D : ℂ))⁻¹ * ((alphaSpec D 1 : ℂ) ^ n * betaSpec p D n 1 (elemSymVal d cStar)))
      (-(((D : ℂ))⁻¹ * ∑ j ∈ tail, (alphaSpec D j : ℂ) ^ n * betaSpec p D n j (elemSymVal d cStar)))
    rw [sub_neg_eq_add, norm_neg, hlead] at hrev
    linarith
  -- Multiply the per-block bound across all `m = B.blocks.length ≥ 2` blocks!
  have hB_ub : ‖corrComplex n p 2 B.eval‖ ≤ (η + δ) ^ B.blocks.length * (alphaSpec D 1) ^ n := by
    rw [corrComplex_blockSymPoly]
    have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
    have hprod : ∀ (bs : List (ℕ × (Fin (d + 1) → ℤ))),
        (∀ blk ∈ bs, c₀ ≤ blk.1) →
        ‖(bs.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p 2)).prod‖ ≤
          (η + δ) ^ bs.length * (alphaSpec D 1) ^ (bs.map Prod.fst).sum := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, norm_mul]
          have h1 := htail_bound hd.1 (hbs hd (by simp)) hd.2
          have h2 := ih (fun blk hblk => hbs blk (by simp [hblk]))
          calc ‖corrSym (elemSymVal d hd.2) hd.1 p 2‖ *
                ‖(tl.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 p 2)).prod‖
              ≤ ((η + δ) * (alphaSpec D 1) ^ hd.1) *
                ((η + δ) ^ tl.length * (alphaSpec D 1) ^ (tl.map Prod.fst).sum) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (η + δ) ^ (tl.length + 1) * (alphaSpec D 1) ^ (hd.1 + (tl.map Prod.fst).sum) := by
                  rw [pow_succ', pow_add]; ring
    simpa [B.sum_sizes] using hprod B.blocks hblk_ge
  refine ⟨cStar, ?_⟩
  have ha1_pos : 0 < alphaSpec D 1 := (alphaSpec_pos_of_lt (by omega : 1 < D)).1
  have hpow_le : (η + δ) ^ B.blocks.length ≤ (η + δ) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) hηδ_lt1.le hm
  calc ‖corrComplex n p 2 B.eval‖
      ≤ (η + δ) ^ B.blocks.length * (alphaSpec D 1) ^ n := hB_ub
    _ ≤ (η + δ) ^ 2 * (alphaSpec D 1) ^ n :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg ha1_pos.le n)
    _ < (η - δ) * (alphaSpec D 1) ^ n :=
        mul_lt_mul_of_pos_right hsq_lt (pow_pos ha1_pos n)
    _ ≤ ‖corrComplex n p 2 (symPolyEval n d cStar)‖ := hsym_lb

/-! ## Section 4: Theorem 4.2 & Theorem 1.4 (`p = 2` vs. `Mod_3`) -/

/-- **Theorem 4.2 (`gkv12_thm4_2_mod2_vs_mod3`):** Let `p = 2`, `q = 3`, `d ≥ 2`, `h ≥ 2`,
`D = 2 ^ h` with `2 ^ (h - 1) ≤ d < D`. Then:
1. Exact spectral identity
   `corrSym r n 2 3 = (3D)⁻¹ * ∑_{ℓ < 3D} cos(πℓ / (3D))^n * ζ_{6D}^{-ℓn} * σ^(ℓ)`.
2. There is a unique active index `ℓ₀ ∈ {1, 3D - 1}` maximizing `|cos(πℓ / (3D))|` over all
   `ℓ < 3D` with `3 ∣ ℓ + D`, with leading magnitude `cos(π / (3D))` and every other active
   mode bounded by `cos(2π / (3D)) < cos(π / (3D))`.
3. Uniform spectral gap: `0 < M_max < 3D` where `M_max = max_{deg ≤ d} ‖σ^(ℓ₀)‖`. -/
theorem gkv12_thm4_2_mod2_vs_mod3 {d h : ℕ} (hh : 2 ≤ h) (hd_lo : 2 ^ (h - 1) ≤ d)
    (hd_hi : d < 2 ^ h) :
    let D := 2 ^ h
    let ℓ₀ := if 3 ∣ D + 1 then 1 else 3 * D - 1
    (∀ (n : ℕ) (r : ℕ → ℤ), (∀ k, r (k + D) ≡ r k [ZMOD 2]) →
      corrSym r n 2 3 =
        (((3 * D : ℕ) : ℂ))⁻¹ * ∑ ℓ ∈ Finset.range (3 * D),
          (Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ n *
            zetaPow (6 * D) (-(ℓ : ℤ) * (n : ℤ)) * sigmaCoeff 2 3 D r ℓ) ∧
    (ℓ₀ < 3 * D ∧ Odd ℓ₀ ∧ (3 ∣ ℓ₀ + D) ∧
      |Real.cos (Real.pi * (ℓ₀ : ℝ) / ((3 * D : ℕ) : ℝ))| =
        Real.cos (Real.pi / ((3 * D : ℕ) : ℝ)) ∧
      (∀ ℓ < 3 * D, ℓ ≠ ℓ₀ → (3 ∣ ℓ + D) →
        |Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ))| ≤
          Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ))) ∧
      Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ)) < Real.cos (Real.pi / ((3 * D : ℕ) : ℝ))) ∧
    (∃ M_max : ℝ, 0 < M_max ∧ M_max < ((3 * D : ℕ) : ℝ) ∧
      (∀ c : Fin (d + 1) → ℤ, ‖sigmaCoeff 2 3 D (elemSymVal d c) ℓ₀‖ ≤ M_max) ∧
      (∃ cStar : Fin (d + 1) → ℤ, ‖sigmaCoeff 2 3 D (elemSymVal d cStar) ℓ₀‖ = M_max)) := by
  intro D ℓ₀
  have hD4 : 4 ≤ D := by
    have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  have h3D_ne : 3 * D ≠ 0 := by omega
  have h4_dvd_D : 4 ∣ D := by
    have : D = 4 * 2 ^ (h - 2) := by
      dsimp [D]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    exact ⟨2 ^ (h - 2), this⟩
  -- `D = 2^h` is never divisible by `3`, so `D % 3 ∈ {1, 2}`.
  have hD_mod3 : D % 3 = 1 ∨ D % 3 = 2 := by
    have hnot3 : ¬ (3 ∣ 2 ^ h) := fun hdvd => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
      omega
    dsimp [D]; omega
  -- Part 1: exact spectral expansion from Lemma 2.2 + half-angle factorization.
  have hpart1 : ∀ (n : ℕ) (r : ℕ → ℤ), (∀ k, r (k + D) ≡ r k [ZMOD 2]) →
      corrSym r n 2 3 =
        (((3 * D : ℕ) : ℂ))⁻¹ * ∑ ℓ ∈ Finset.range (3 * D),
          (Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ n *
            zetaPow (6 * D) (-(ℓ : ℤ) * (n : ℤ)) * sigmaCoeff 2 3 D r ℓ := by
    intro n r hper
    rw [gkv12_lem2_2_green99 (by decide) (by omega : 0 < 3) hD_pos n r hper]
    have hterm : ∀ ℓ ∈ Finset.range (3 * D),
        (1 + zetaPow (3 * D) (-(ℓ : ℤ))) ^ n * sigmaCoeff 2 3 D r ℓ =
        (2 : ℂ) ^ n * ((Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ n *
          zetaPow (6 * D) (-(ℓ : ℤ) * (n : ℤ)) * sigmaCoeff 2 3 D r ℓ) := by
      intro ℓ _
      rw [one_add_zetaPow_neg h3D_ne (ℓ : ℤ), mul_pow, mul_pow, zetaPow_pow]
      have h6D : 2 * (3 * D) = 6 * D := by ring
      rw [h6D]
      have hcast : ((ℓ : ℤ) : ℝ) = (ℓ : ℝ) := Int.cast_natCast ℓ
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h3DC : ((3 * D : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h3D_ne
    rw [mul_inv]; field_simp [h2n, h3DC]
  -- Part 2: unique maximizing active mode `ℓ₀ ∈ {1, 3D - 1}`.
  have hℓ₀_props : ℓ₀ < 3 * D ∧ Odd ℓ₀ ∧ (3 ∣ ℓ₀ + D) ∧
      |Real.cos (Real.pi * (ℓ₀ : ℝ) / ((3 * D : ℕ) : ℝ))| =
        Real.cos (Real.pi / ((3 * D : ℕ) : ℝ)) ∧
      (∀ ℓ < 3 * D, ℓ ≠ ℓ₀ → (3 ∣ ℓ + D) →
        |Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ))| ≤
          Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ))) ∧
      Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ)) < Real.cos (Real.pi / ((3 * D : ℕ) : ℝ)) := by
    have hcos1_pos : 0 < Real.cos (Real.pi / ((3 * D : ℕ) : ℝ)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / ((3 * D : ℕ) : ℝ) by positivity]
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (2 : ℝ) < ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < 3 * D)
        nlinarith [Real.pi_pos]
    have hlt_cos : Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ)) <
        Real.cos (Real.pi / ((3 * D : ℕ) : ℝ)) := by
      apply Real.strictAntiOn_cos
      · exact ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (1 : ℝ) ≤ ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * D)
          nlinarith [Real.pi_pos]⟩
      · exact ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (2 : ℝ) ≤ ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 3 * D)
          nlinarith [Real.pi_pos]⟩
      · apply div_lt_div_of_pos_right _ (by positivity)
        linarith [Real.pi_pos]
    have hbound_mid : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ 3 * D - 2 →
        |Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ))| ≤
          Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ)) := by
      intro ℓ hℓ2 hℓhi
      let ℓ' : ℕ := min ℓ (3 * D - ℓ)
      have hℓ'_ge : 2 ≤ ℓ' := by dsimp [ℓ']; omega
      have hℓ'_le : 2 * ℓ' ≤ 3 * D := by dsimp [ℓ']; omega
      have hcos_eq : |Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ))| =
          Real.cos (Real.pi * (ℓ' : ℝ) / ((3 * D : ℕ) : ℝ)) := by
        have hpos' : 0 ≤ Real.cos (Real.pi * (ℓ' : ℝ) / ((3 * D : ℕ) : ℝ)) := by
          apply Real.cos_nonneg_of_mem_Icc
          constructor
          · linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * (ℓ' : ℝ) / ((3 * D : ℕ) : ℝ) by positivity]
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 : 2 * (ℓ' : ℝ) ≤ ((3 * D : ℕ) : ℝ) := by exact_mod_cast hℓ'_le
            nlinarith [Real.pi_pos]
        dsimp only [ℓ'] at hpos' ⊢
        by_cases hle : ℓ ≤ 3 * D - ℓ
        · rw [min_eq_left hle]; exact abs_of_nonneg (by rwa [min_eq_left hle] at hpos')
        · rw [min_eq_right (le_of_not_ge hle)]
          have h3DR : ((3 * D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h3D_ne
          have harg : Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ) =
              Real.pi - Real.pi * ((3 * D - ℓ : ℕ) : ℝ) / ((3 * D : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : ℓ ≤ 3 * D)]; field_simp [h3DR]; ring
          rw [harg, Real.cos_pi_sub, abs_neg]
          exact abs_of_nonneg (by rwa [min_eq_right (le_of_not_ge hle)] at hpos')
      rw [hcos_eq]
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (2 : ℝ) ≤ ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 3 * D)
          nlinarith [Real.pi_pos]⟩
      · exact ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (ℓ' : ℝ) ≤ ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ' ≤ 3 * D)
          nlinarith [Real.pi_pos]⟩
      · apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : (2 : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hℓ'_ge
        nlinarith [Real.pi_pos]
    by_cases h3D1 : 3 ∣ D + 1
    · have hℓ₀_eq : ℓ₀ = 1 := by simp [ℓ₀, h3D1]
      rw [hℓ₀_eq]
      refine ⟨by omega, ⟨0, rfl⟩, by simpa [add_comm] using h3D1, ?_, ?_, hlt_cos⟩
      · simp only [Nat.cast_one, mul_one, abs_of_pos hcos1_pos]
      · intro ℓ hℓlt hℓne h3
        have hnot0 : ℓ ≠ 0 := by
          intro h0; subst h0; simp at h3; omega
        have hnot_top : ℓ ≠ 3 * D - 1 := by
          intro ht; subst ht; omega
        exact hbound_mid ℓ (by omega) (by omega)
    · have hℓ₀_eq : ℓ₀ = 3 * D - 1 := by simp [ℓ₀, h3D1]
      rw [hℓ₀_eq]
      have hD_even : Even D := by obtain ⟨k, hk⟩ := h4_dvd_D; exact ⟨2 * k, by omega⟩
      have hodd : Odd (3 * D - 1) := by obtain ⟨k, hk⟩ := hD_even; exact ⟨3 * k - 1, by omega⟩
      have h3top : 3 ∣ (3 * D - 1) + D := by rcases hD_mod3 with h1 | h2 <;> omega
      refine ⟨by omega, hodd, h3top, ?_, ?_, hlt_cos⟩
      · have h3DR : ((3 * D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h3D_ne
        have harg : Real.pi * ((3 * D - 1 : ℕ) : ℝ) / ((3 * D : ℕ) : ℝ) =
            Real.pi - Real.pi / ((3 * D : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 3 * D)]; push_cast; field_simp [h3DR]
        rw [harg, Real.cos_pi_sub, abs_neg, abs_of_pos hcos1_pos]
      · intro ℓ hℓlt hℓne h3
        have hnot0 : ℓ ≠ 0 := by intro h0; subst h0; simp at h3; rcases hD_mod3 with h1 | h2 <;> omega
        have hnot1 : ℓ ≠ 1 := by intro h1; subst h1; apply h3D1; simpa [add_comm] using h3
        exact hbound_mid ℓ (by omega) (by omega)
  -- Part 3: Uniform spectral gap `0 < M_max < 3 * D` for `sigmaCoeff 2 3 D _ ℓ₀`.
  have hpart3 : ∃ M_max : ℝ, 0 < M_max ∧ M_max < ((3 * D : ℕ) : ℝ) ∧
      (∀ c : Fin (d + 1) → ℤ, ‖sigmaCoeff 2 3 D (elemSymVal d c) ℓ₀‖ ≤ M_max) ∧
      (∃ cStar : Fin (d + 1) → ℤ, ‖sigmaCoeff 2 3 D (elemSymVal d cStar) ℓ₀‖ = M_max) := by
    have hℓ₀_odd : Odd ℓ₀ := hℓ₀_props.2.1
    have h3_dvd : 3 ∣ ℓ₀ + D := hℓ₀_props.2.2.1
    -- Strict upper bound `< 3D` for ANY `r` via `k = 0` vs `k = 1` (`4 ∣ 3D` while `4 ∤ 2(D + ℓ₀)`).
    have hlt_3D : ∀ r : ℕ → ℤ, ‖sigmaCoeff 2 3 D r ℓ₀‖ < ((3 * D : ℕ) : ℝ) := by
      intro r
      unfold sigmaCoeff
      refine norm_sum_lt_of_unit_first_two_ne (by omega : 2 ≤ 3 * D) _ ?_ ?_
      · intro k _
        rw [norm_mul, norm_mul, zetaPow_norm, zetaPow_norm, zetaPow_norm, one_mul, one_mul]
      · intro heq
        -- Compare `k = 0` (`ζ_2^{r 0}`) and `k = 1` (`ζ_3^1 * ζ_2^{r 1} * ζ_{3D}^{ℓ₀}`): square both sides!
        have hsq := congrArg (fun z : ℂ => z ^ 2) heq
        simp only [Nat.cast_zero, zero_mul, zetaPow_zero, one_mul, mul_one, Nat.cast_one,
          mul_pow, zetaPow_pow] at hsq
        have h2sq : ∀ a : ℤ, zetaPow 2 (a * (2 : ℕ)) = 1 := fun a => by
          rw [zetaPow_eq_one_iff (by omega)]; exact ⟨a, by ring⟩
        rw [h2sq, h2sq, mul_one] at hsq
        -- Combine `ζ_3^2 * ζ_{3D}^{2ℓ₀} = ζ_{3D}^{2(D + ℓ₀)} = 1`.
        have hcomb : zetaPow 3 ((2 : ℕ) : ℤ) * zetaPow (3 * D) (((ℓ₀ : ℤ)) * (2 : ℕ)) =
            zetaPow (3 * D) (2 * ((D + ℓ₀ : ℕ) : ℤ)) := by
          have hscale : zetaPow 3 ((2 : ℕ) : ℤ) = zetaPow (3 * D) (2 * (D : ℤ)) := by
            have hs := zetaPow_mul_scale (u := 3) (c := D) (by omega) 2
            simpa [mul_comm] using hs.symm
          rw [hscale, ← zetaPow_add]
          congr 1; push_cast; ring
        rw [hcomb] at hsq
        have hdvd : ((3 * D : ℕ) : ℤ) ∣ 2 * ((D + ℓ₀ : ℕ) : ℤ) :=
          (zetaPow_eq_one_iff (by omega) _).mp hsq.symm
        have hdvdN : 3 * D ∣ 2 * (D + ℓ₀) := Int.ofNat_dvd.mp (by exact_mod_cast hdvd)
        -- `4 ∣ 3 * D` since `4 ∣ D`, hence `4 ∣ 2 * (D + ℓ₀)`, contradicting `Odd (D + ℓ₀)`!
        have h4_3D : 4 ∣ 3 * D := dvd_mul_of_dvd_right h4_dvd_D 3
        have h4_rhs : 4 ∣ 2 * (D + ℓ₀) := dvd_trans h4_3D hdvdN
        have h2_even : 2 ∣ D + ℓ₀ := by obtain ⟨k, hk⟩ := h4_rhs; exact ⟨k, by omega⟩
        have hD_even : Even D := by obtain ⟨k, hk⟩ := h4_dvd_D; exact ⟨2 * k, by omega⟩
        obtain ⟨k1, hk1⟩ := hD_even
        obtain ⟨k2, hk2⟩ := hℓ₀_odd
        obtain ⟨k3, hk3⟩ := h2_even
        omega
    -- Construct a degree-`≤ d` symmetric polynomial with `sigmaCoeff ≠ 0`:
    -- take `t(x) = e_{D/2}(x) + t_0(x)` (`D/2 = 2^(h-1) ≤ d`) and flip `r_0(0)` from `0` to `1`!
    have hex_pos : ∃ c₀ : Fin (d + 1) → ℤ, 0 < ‖sigmaCoeff 2 3 D (elemSymVal d c₀) ℓ₀‖ := by
      let half := 2 ^ (h - 1)
      have hD_half : D = 2 * half := by
        dsimp [D, half]; rw [mul_comm, ← pow_succ]; congr 1; omega
      have hhalf_pos : 0 < half := pow_pos (by omega) _
      -- Compare `cA` (`r(k) = C(k, half)`) and `cB` (`r(k) = C(k, half) + r_0(k)` with `r_0(0) = 1`).
      let cA : Fin (d + 1) → ℤ := fun j => if j.1 = half then 1 else 0
      obtain ⟨c0, hc0⟩ := gkv12_lem3_4_sym_interpolation (half - 1) (fun k => if k.1 = 0 then 1 else 0)
      let cB : Fin (d + 1) → ℤ := fun j =>
        (if j.1 = half then 1 else 0) + if hj : j.1 < half then c0 ⟨j.1, by omega⟩ else 0
      -- Write `D + ℓ₀ = 3 * u` with `u` odd!
      obtain ⟨u, hu⟩ := h3_dvd
      have hu_eq : D + ℓ₀ = 3 * u := by omega
      have hu_odd : Odd u := by
        have hD_ev : Even D := by obtain ⟨k, hk⟩ := h4_dvd_D; exact ⟨2 * k, by omega⟩
        obtain ⟨k1, hk1⟩ := hD_ev
        obtain ⟨k2, hk2⟩ := hℓ₀_odd
        exact Nat.odd_iff.mpr (by omega)
      -- Helper: for any `D`-periodic `r` mod `2`, `sigmaCoeff 2 3 D r ℓ₀ = 3 * ∑_{k < D} (-1)^{r k} ζ_D^{k u}`.
      have hsig_red : ∀ r : ℕ → ℤ, (∀ k, r (k + D) ≡ r k [ZMOD 2]) →
          sigmaCoeff 2 3 D r ℓ₀ = 3 * ∑ k ∈ Finset.range D, (-1 : ℂ) ^ (r k % 2).toNat *
            zetaPow D ((k : ℤ) * (u : ℤ)) := by
        intro r hper
        have hper_mul : ∀ m k, r (k + m * D) ≡ r k [ZMOD 2] := by
          intro m; induction m with
          | zero => intro k; simp [Int.ModEq.refl]
          | succ m ih =>
              intro k; rw [show k + (m + 1) * D = (k + m * D) + D by ring]
              exact (hper _).trans (ih k)
        unfold sigmaCoeff
        have hmul_sum : ∀ (M : ℕ) (g : ℕ → ℂ),
            ∑ k ∈ Finset.range (M * D), g k =
              ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range D, g (k + m * D) := by
          intro M g; induction M with
          | zero => simp
          | succ M ih =>
              rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
              congr 1; refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
        rw [hmul_sum 3]
        have hterm : ∀ m ∈ Finset.range 3, ∀ k ∈ Finset.range D,
            zetaPow 3 (k + m * D : ℕ) * zetaPow 2 (r (k + m * D)) *
              zetaPow (3 * D) (((k + m * D : ℕ) : ℤ) * (ℓ₀ : ℤ)) =
            (-1 : ℂ) ^ (r k % 2).toNat * zetaPow D ((k : ℤ) * (u : ℤ)) := by
          intro m _ k _
          rw [zetaPow_eq_of_modEq (by decide) (hper_mul m k)]
          have hz2 : zetaPow 2 (r k) = (-1 : ℂ) ^ (r k % 2).toNat := by
            rw [← zetaPow_two_nat]
            apply zetaPow_eq_of_modEq (by decide)
            have hnn : 0 ≤ r k % 2 := Int.emod_nonneg _ (by decide)
            rw [Int.toNat_of_nonneg hnn]
            exact (Int.mod_modEq (r k) 2).symm
          have hz3D : zetaPow 3 (k + m * D : ℕ) *
              zetaPow (3 * D) (((k + m * D : ℕ) : ℤ) * (ℓ₀ : ℤ)) =
              zetaPow D ((k : ℤ) * (u : ℤ)) := by
            have h1 : zetaPow 3 ((k + m * D : ℕ) : ℤ) =
                zetaPow (3 * D) (((k + m * D : ℕ) : ℤ) * (D : ℕ)) :=
              (zetaPow_mul_scale (u := 3) (c := D) (by omega) _).symm
            rw [h1, ← zetaPow_add]
            have hexp : ((k + m * D : ℕ) : ℤ) * (D : ℕ) + ((k + m * D : ℕ) : ℤ) * (ℓ₀ : ℤ) =
                ((k + m * D : ℕ) : ℤ) * (u : ℤ) * (3 : ℕ) := by
              have hcast : (D : ℤ) + (ℓ₀ : ℤ) = 3 * (u : ℤ) := by exact_mod_cast hu_eq
              calc ((k + m * D : ℕ) : ℤ) * (D : ℕ) + ((k + m * D : ℕ) : ℤ) * (ℓ₀ : ℤ)
                  = ((k + m * D : ℕ) : ℤ) * ((D : ℤ) + (ℓ₀ : ℤ)) := by ring
                _ = ((k + m * D : ℕ) : ℤ) * (3 * (u : ℤ)) := by rw [hcast]
                _ = ((k + m * D : ℕ) : ℤ) * (u : ℤ) * (3 : ℕ) := by push_cast; ring
            rw [hexp, mul_comm 3 D, zetaPow_mul_scale (by decide : (3 : ℕ) ≠ 0)]
            apply zetaPow_eq_of_modEq (by omega)
            rw [Int.modEq_iff_dvd]
            refine ⟨-(m : ℤ) * (u : ℤ), ?_⟩
            push_cast; ring
          rw [hz2]
          calc zetaPow 3 ↑(k + m * D) * (-1 : ℂ) ^ (r k % 2).toNat *
                zetaPow (3 * D) (↑(k + m * D) * ↑ℓ₀)
              = (-1 : ℂ) ^ (r k % 2).toNat *
                (zetaPow 3 ↑(k + m * D) * zetaPow (3 * D) (↑(k + m * D) * ↑ℓ₀)) := by ring
            _ = _ := by rw [hz3D]
        have hconst : ∑ m ∈ Finset.range 3, ∑ k ∈ Finset.range D,
            zetaPow 3 (k + m * D : ℕ) * zetaPow 2 (r (k + m * D)) *
              zetaPow (3 * D) (((k + m * D : ℕ) : ℤ) * (ℓ₀ : ℤ)) =
            ∑ _m ∈ Finset.range 3, ∑ k ∈ Finset.range D,
              (-1 : ℂ) ^ (r k % 2).toNat * zetaPow D ((k : ℤ) * (u : ℤ)) :=
          Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => hterm m hm k hk
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num
      -- Compute `sigmaCoeff (elemSymVal d cB) - sigmaCoeff (elemSymVal d cA) = -12 ≠ 0`!
      have hperA := symPoly_prime_pow_periodic Nat.prime_two hd_hi cA
      have hperB := symPoly_prime_pow_periodic Nat.prime_two hd_hi cB
      have hevalA : ∀ k < D, elemSymVal d cA k % 2 = if k < half then 0 else 1 := by
        intro k hk
        unfold elemSymVal
        have hmem : (⟨half, by omega⟩ : Fin (d + 1)) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hmem]
        have hrest : ∑ j ∈ Finset.univ.erase (⟨half, by omega⟩ : Fin (d + 1)),
            cA j * (Nat.choose k j.1 : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j.1 ≠ half := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
          simp [cA, hne]
        rw [hrest, add_zero]
        simp only [cA, ↓reduceIte, one_mul]
        have hluc := PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow Nat.prime_two k (h - 1)
        dsimp [half] at hk ⊢
        have hmodN : Nat.choose k (2 ^ (h - 1)) % 2 = if k < 2 ^ (h - 1) then 0 else 1 := by
          rw [hluc]
          by_cases hlt : k < 2 ^ (h - 1)
          · simp only [hlt, ↓reduceIte, Nat.div_eq_of_lt hlt, Nat.zero_mod]
          · simp only [hlt, ↓reduceIte]
            have hq : k / 2 ^ (h - 1) = 1 := by
              have h1 : 1 ≤ k / 2 ^ (h - 1) := Nat.div_pos (le_of_not_gt hlt) hhalf_pos
              have hk2 : k < 2 * 2 ^ (h - 1) := by
                have : D = 2 * 2 ^ (h - 1) := hD_half
                omega
              have h2 : k / 2 ^ (h - 1) < 2 := (Nat.div_lt_iff_lt_mul hhalf_pos).mpr hk2
              omega
            rw [hq]
        have hcast : ((Nat.choose k (2 ^ (h - 1)) : ℤ) % 2) = ((Nat.choose k (2 ^ (h - 1)) % 2 : ℕ) : ℤ) := by
          exact_mod_cast rfl
        rw [hcast, hmodN]
        split_ifs <;> rfl
      have hevalB : ∀ k < D, elemSymVal d cB k % 2 =
          ((if k < half then 0 else 1) + (if k % half = 0 then 1 else 0)) % 2 := by
        intro k hk
        -- Split `cB` into `cA` plus the `< half` part (which is `half`-periodic mod `2`!).
        have hsplit : elemSymVal d cB k = elemSymVal d cA k + elemSymVal (half - 1) c0 k := by
          unfold elemSymVal
          have hadd : ∑ j : Fin (d + 1), cB j * (Nat.choose k j.1 : ℤ) =
              ∑ j : Fin (d + 1), cA j * (Nat.choose k j.1 : ℤ) +
              ∑ j : Fin (d + 1), (if hj : j.1 < half then c0 ⟨j.1, by omega⟩ else 0) * (Nat.choose k j.1 : ℤ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp [cB, cA, add_mul]
          rw [hadd]
          congr 1
          let S := Finset.univ.filter (fun j : Fin (d + 1) => j.1 < half)
          have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), j ∉ S →
              (if hj : j.1 < half then c0 ⟨j.1, by omega⟩ else 0) * (Nat.choose k j.1 : ℤ) = 0 := by
            intro j _ hj
            have hnot : ¬ (j.1 < half) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hnot]
          rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
          refine Finset.sum_bij (fun j hj => ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i _ j _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _
            have hjlt : j.1 < half := by have := j.2; omega
            exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, Fin.ext rfl⟩
          · intro j hj
            have hlt : j.1 < half := (Finset.mem_filter.mp hj).2
            simp only [hlt, ↓reduceDIte]
        have hlow_per : elemSymVal (half - 1) c0 k ≡ elemSymVal (half - 1) c0 (k % half) [ZMOD 2] := by
          by_cases hlt : k < half
          · rw [Nat.mod_eq_of_lt hlt]
          · have hk_eq : k = k % half + half := by
              have hk2 : k < 2 * half := by omega
              have hq : k / half = 1 := by
                have h1 := Nat.div_pos (le_of_not_gt hlt) hhalf_pos
                have h2 := (Nat.div_lt_iff_lt_mul hhalf_pos).mpr hk2
                omega
              have hdiv := Nat.div_add_mod k half
              rw [hq, mul_one] at hdiv; omega
            conv_lhs => rw [hk_eq]
            exact symPoly_prime_pow_periodic Nat.prime_two (t := h - 1) (by omega) c0 (k % half)
        have hlow_val : elemSymVal (half - 1) c0 (k % half) = if k % half = 0 then 1 else 0 :=
          hc0 ⟨k % half, by have := Nat.mod_lt k hhalf_pos; omega⟩
        rw [hsplit, Int.add_emod, hevalA k hk]
        have hm : elemSymVal (half - 1) c0 k % 2 = (if k % half = 0 then 1 else 0) % 2 := by
          rw [← hlow_val]; exact hlow_per
        rw [hm]
        split_ifs <;> norm_num
      have hdiff_sig : sigmaCoeff 2 3 D (elemSymVal d cB) ℓ₀ -
          sigmaCoeff 2 3 D (elemSymVal d cA) ℓ₀ = -12 := by
        rw [hsig_red _ hperB, hsig_red _ hperA, ← mul_sub, ← Finset.sum_sub_distrib]
        -- Only `k = 0` and `k = half` differ, and BOTH contribute `-2` (`ζ_D^{half * u} = (-1)^u = -1`)!
        have hsub0 : ({0, half} : Finset ℕ) ⊆ Finset.range D := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
        have hrest0 : ∀ k ∈ Finset.range D, k ∉ ({0, half} : Finset ℕ) →
            (-1 : ℂ) ^ (elemSymVal d cB k % 2).toNat * zetaPow D ((k : ℤ) * (u : ℤ)) -
            (-1 : ℂ) ^ (elemSymVal d cA k % 2).toNat * zetaPow D ((k : ℤ) * (u : ℤ)) = 0 := by
          intro k hk hnot
          rw [Finset.mem_range] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hmod_ne : k % half ≠ 0 := by
            intro hm0
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
            have hq_lt : q < 2 := by nlinarith
            rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
            · exact hnot.1 (by simp [hq])
            · exact hnot.2 (by simp [hq])
          rw [hevalA k hk, hevalB k hk]
          simp only [hmod_ne, ↓reduceIte, add_zero]
          split_ifs <;> norm_num
        rw [← Finset.sum_subset hsub0 hrest0, Finset.sum_pair (by omega : (0 : ℕ) ≠ half)]
        rw [hevalA 0 (by omega), hevalB 0 (by omega), hevalA half (by omega), hevalB half (by omega)]
        have h0_lt : 0 < half := hhalf_pos
        have h0_mod : 0 % half = 0 := Nat.zero_mod half
        have hh_nlt : ¬ (half < half) := lt_irrefl _
        have hh_mod : half % half = 0 := Nat.mod_self half
        simp only [h0_lt, h0_mod, hh_nlt, hh_mod, ↓reduceIte]
        have hz_half : zetaPow D ((half : ℤ) * (u : ℤ)) = -1 := by
          rw [hD_half]
          have h1 : zetaPow (2 * half) ((half : ℤ) * (u : ℤ)) = zetaPow 2 (u : ℤ) := by
            rw [mul_comm (half : ℤ) (u : ℤ)]
            exact zetaPow_mul_scale (u := 2) (c := half) (by omega) (u : ℤ)
          rw [h1, zetaPow_two_nat, hu_odd.neg_one_pow]
        rw [hz_half]
        norm_num
      have hne : sigmaCoeff 2 3 D (elemSymVal d cB) ℓ₀ ≠ sigmaCoeff 2 3 D (elemSymVal d cA) ℓ₀ := by
        intro h; rw [h, sub_self] at hdiff_sig; norm_num at hdiff_sig
      by_cases hA : sigmaCoeff 2 3 D (elemSymVal d cA) ℓ₀ = 0
      · exact ⟨cB, norm_pos_iff.mpr (by rwa [hA] at hne)⟩
      · exact ⟨cA, norm_pos_iff.mpr hA⟩
    -- Take finite max over `Fin (d + 1) → ZMod 2`.
    let embed : (Fin (d + 1) → ZMod 2) → (Fin (d + 1) → ℤ) := fun f j => ((f j).val : ℤ)
    have hmod_inv : ∀ c : Fin (d + 1) → ℤ,
        sigmaCoeff 2 3 D (elemSymVal d c) ℓ₀ =
          sigmaCoeff 2 3 D (elemSymVal d (embed (fun j => (c j : ZMod 2)))) ℓ₀ := by
      intro c
      unfold sigmaCoeff
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; congr 1
      apply zetaPow_eq_of_modEq (by decide)
      unfold elemSymVal
      have hsum_mod : ∀ s : Finset (Fin (d + 1)),
          ∑ j ∈ s, c j * (Nat.choose k j.1 : ℤ) ≡
          ∑ j ∈ s, embed (fun i => (c i : ZMod 2)) j * (Nat.choose k j.1 : ℤ) [ZMOD 2] := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp [Int.ModEq.refl]
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            refine Int.ModEq.add (Int.ModEq.mul_right _ ?_) ih
            dsimp only [embed]
            exact (ZMod.intCast_eq_intCast_iff _ _ 2).mp (by simp)
      exact hsum_mod Finset.univ
    obtain ⟨fmax, _, hfmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1) → ZMod 2))
      (fun f => ‖sigmaCoeff 2 3 D (elemSymVal d (embed f)) ℓ₀‖) Finset.univ_nonempty
    obtain ⟨c₀, hc₀⟩ := hex_pos
    refine ⟨‖sigmaCoeff 2 3 D (elemSymVal d (embed fmax)) ℓ₀‖, ?_, hlt_3D _, ?_, ⟨embed fmax, rfl⟩⟩
    · calc 0 < ‖sigmaCoeff 2 3 D (elemSymVal d c₀) ℓ₀‖ := hc₀
        _ = ‖sigmaCoeff 2 3 D (elemSymVal d (embed (fun j => (c₀ j : ZMod 2)))) ℓ₀‖ := by rw [hmod_inv]
        _ ≤ _ := hfmax _ (Finset.mem_univ _)
    · intro c
      rw [hmod_inv c]
      exact hfmax _ (Finset.mem_univ _)
  exact ⟨hpart1, hℓ₀_props, hpart3⟩

/-- **Theorem 1.4 (`gkv12_thm1_4_sym_mod2_beats_block_mod3`):** For every fixed degree `d ≥ 2`,
there exists a block-size threshold `c₀ ≥ 1` such that for every `n : ℕ` and every degree-`≤ d`
block-symmetric polynomial `B : BlockSymPoly n d` mod `2` with at least `2` blocks all of size
`≥ c₀`, there exists a degree-`≤ d` symmetric polynomial `S` mod `2` strictly outperforming `B`
against the `Mod_3` function. -/
theorem gkv12_thm1_4_sym_mod2_beats_block_mod3 {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧
      ∀ (n : ℕ) (B : BlockSymPoly n d),
        2 ≤ B.blocks.length →
        (∀ blk ∈ B.blocks, c₀ ≤ blk.1) →
        ∃ S : Fin (d + 1) → ℤ,
          ‖corrComplex n 2 3 B.eval‖ < ‖corrComplex n 2 3 (symPolyEval n d S)‖ := by
  let h := Nat.log 2 d + 1
  have hh : 2 ≤ h := by
    have : 1 ≤ Nat.log 2 d := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    dsimp [h]; omega
  have hd_lo : 2 ^ (h - 1) ≤ d := by
    change 2 ^ (Nat.log 2 d + 1 - 1) ≤ d
    simp only [Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 2 (by omega)
  have hd_hi : d < 2 ^ h := Nat.lt_pow_succ_log_self (by omega) d
  set D := 2 ^ h
  let ℓ₀ := if 3 ∣ D + 1 then 1 else 3 * D - 1
  have hD4 : 4 ≤ D := by
    have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    dsimp [D]; omega
  have h3D_pos : (0 : ℝ) < ((3 * D : ℕ) : ℝ) := by positivity
  obtain ⟨hpart1, ⟨hℓ₀_lt, _, _, hcos_lead, hcos_other, hcos_gap⟩, ⟨M_max, hM_pos, hM_lt, hM_ub, ⟨cStar, hcStar⟩⟩⟩ :=
    gkv12_thm4_2_mod2_vs_mod3 hh hd_lo hd_hi
  let α₁ : ℝ := Real.cos (Real.pi / ((3 * D : ℕ) : ℝ))
  let α₂ : ℝ := Real.cos (2 * Real.pi / ((3 * D : ℕ) : ℝ))
  have hα₁_pos : 0 < α₁ := by
    dsimp [α₁]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / ((3 * D : ℕ) : ℝ) by positivity]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (2 : ℝ) < ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < 3 * D)
      nlinarith [Real.pi_pos]
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp [α₂]
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, show (0 : ℝ) ≤ 2 * Real.pi / ((3 * D : ℕ) : ℝ) by positivity]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (4 : ℝ) ≤ ((3 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 3 * D)
      nlinarith [Real.pi_pos]
  let η : ℝ := M_max / ((3 * D : ℕ) : ℝ)
  have hη_pos : 0 < η := div_pos hM_pos h3D_pos
  have hη_lt1 : η < 1 := (div_lt_one h3D_pos).mpr hM_lt
  let δ : ℝ := η * (1 - η) / 4
  have hδ_pos : 0 < δ := by positivity
  have hηδ_lt1 : η + δ < 1 := by dsimp [δ]; nlinarith
  have hsq_lt : (η + δ) ^ 2 < η - δ := by
    have hδ_le : δ ≤ 1 / 16 := by dsimp [δ]; nlinarith [sq_nonneg (η - 1 / 2)]
    have h4δ : 4 * δ = η * (1 - η) := by dsimp [δ]; ring
    nlinarith
  -- Choose `c₀ ≥ 1` so `(3 * D) * (α₂ / α₁)^c₀ < δ`.
  have hr_nn : 0 ≤ α₂ / α₁ := div_nonneg hα₂_nn hα₁_pos.le
  have hr_lt1 : α₂ / α₁ < 1 := (div_lt_one hα₁_pos).mpr hcos_gap
  have htend : Filter.Tendsto (fun b : ℕ => ((3 * D : ℕ) : ℝ) * (α₂ / α₁) ^ b)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul ((3 * D : ℕ) : ℝ)
  have hev := (tendsto_order.mp htend).2 δ hδ_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  let c₀ : ℕ := max 1 N0
  refine ⟨c₀, le_max_left _ _, fun n B hm hblk_ge => ?_⟩
  -- Helper: tail bound for any `b ≥ c₀` and any `c : Fin (d + 1) → ℤ`.
  have htail_le : ∀ (b : ℕ) (hb : c₀ ≤ b) (c : Fin (d + 1) → ℤ),
      ‖(((3 * D : ℕ) : ℂ))⁻¹ * ∑ ℓ ∈ (Finset.range (3 * D)).erase ℓ₀,
        (Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ b *
          zetaPow (6 * D) (-(ℓ : ℤ) * (b : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d c) ℓ‖ ≤
      δ * α₁ ^ b := by
    intro b hb c
    have hper := symPoly_prime_pow_periodic Nat.prime_two hd_hi c
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsig_le : ∀ ℓ, ‖sigmaCoeff 2 3 D (elemSymVal d c) ℓ‖ ≤ ((3 * D : ℕ) : ℝ) := by
      intro ℓ
      unfold sigmaCoeff
      calc _ ≤ ∑ k ∈ Finset.range (3 * D),
              ‖zetaPow 3 k * zetaPow 2 (elemSymVal d c k) *
                zetaPow (3 * D) ((k : ℤ) * (ℓ : ℤ))‖ := norm_sum_le _ _
        _ = ∑ _k ∈ Finset.range (3 * D), (1 : ℝ) := Finset.sum_congr rfl fun k _ => by
              rw [norm_mul, norm_mul, zetaPow_norm, zetaPow_norm, zetaPow_norm, one_mul, one_mul]
        _ = ((3 * D : ℕ) : ℝ) := by simp
    have hsum_le : ‖∑ ℓ ∈ (Finset.range (3 * D)).erase ℓ₀,
        (Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ b *
          zetaPow (6 * D) (-(ℓ : ℤ) * (b : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d c) ℓ‖ ≤
        ((3 * D : ℕ) : ℝ) ^ 2 * α₂ ^ b := by
      calc _ ≤ ∑ ℓ ∈ (Finset.range (3 * D)).erase ℓ₀,
            ‖(Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ b *
              zetaPow (6 * D) (-(ℓ : ℤ) * (b : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d c) ℓ‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _ℓ ∈ (Finset.range (3 * D)).erase ℓ₀, α₂ ^ b * ((3 * D : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              have hℓne := (Finset.mem_erase.mp hℓ).1
              have hℓlt := Finset.mem_range.mp (Finset.mem_erase.mp hℓ).2
              by_cases h3 : 3 ∣ ℓ + D
              · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, zetaPow_norm, mul_one]
                have hcos_le := hcos_other ℓ hℓlt hℓne h3
                exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcos_le b) (hsig_le ℓ)
                  (norm_nonneg _) (pow_nonneg hα₂_nn b)
              · rw [sigmaCoeff_eq_zero_of_not_dvd (by decide) (by omega) (by omega) _ hper ℓ h3,
                  mul_zero, norm_zero]
                positivity
        _ = (((Finset.range (3 * D)).erase ℓ₀).card : ℝ) * (α₂ ^ b * ((3 * D : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 * D : ℕ) : ℝ) * (α₂ ^ b * ((3 * D : ℕ) : ℝ)) := by
              have hc : ((Finset.range (3 * D)).erase ℓ₀).card ≤ 3 * D :=
                le_trans Finset.card_erase_le (by simp)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = ((3 * D : ℕ) : ℝ) ^ 2 * α₂ ^ b := by ring
    have hlt_δ : ((3 * D : ℕ) : ℝ) * (α₂ / α₁) ^ b < δ := hN0 b (le_trans (le_max_right _ _) hb)
    calc (((3 * D : ℕ) : ℝ))⁻¹ * _
        ≤ (((3 * D : ℕ) : ℝ))⁻¹ * (((3 * D : ℕ) : ℝ) ^ 2 * α₂ ^ b) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h3D_pos.le)
      _ = (((3 * D : ℕ) : ℝ) * (α₂ / α₁) ^ b) * α₁ ^ b := by
          rw [div_pow]; field_simp [h3D_pos.ne', hα₁_pos.ne']
      _ ≤ δ * α₁ ^ b := mul_le_mul_of_nonneg_right hlt_δ.le (pow_nonneg hα₁_pos.le b)
  -- Per-block upper bound `‖corrSym c b 2 3‖ ≤ (η + δ) * α₁^b`.
  have hblk_ub : ∀ b, c₀ ≤ b → ∀ c : Fin (d + 1) → ℤ,
      ‖corrSym (elemSymVal d c) b 2 3‖ ≤ (η + δ) * α₁ ^ b := by
    intro b hb c
    have hper := symPoly_prime_pow_periodic Nat.prime_two hd_hi c
    rw [hpart1 b _ hper, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hℓ₀_lt), mul_add]
    have hlead : ‖(((3 * D : ℕ) : ℂ))⁻¹ *
        ((Real.cos (Real.pi * (ℓ₀ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ b *
          zetaPow (6 * D) (-(ℓ₀ : ℤ) * (b : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d c) ℓ₀)‖ ≤
        η * α₁ ^ b := by
      rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, zetaPow_norm, mul_one, hcos_lead]
      dsimp only [η, α₁, D]
      have hM_c : ‖sigmaCoeff 2 3 (2 ^ h) (elemSymVal d c) ℓ₀‖ ≤ M_max := hM_ub c
      have h3D_nn : (0 : ℝ) ≤ (((3 * 2 ^ h : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr h3D_pos.le
      have hrw : (((3 * 2 ^ h : ℕ) : ℝ))⁻¹ * (Real.cos (Real.pi / ((3 * 2 ^ h : ℕ) : ℝ)) ^ b *
          ‖sigmaCoeff 2 3 (2 ^ h) (elemSymVal d c) ℓ₀‖) =
          (((3 * 2 ^ h : ℕ) : ℝ))⁻¹ * ‖sigmaCoeff 2 3 (2 ^ h) (elemSymVal d c) ℓ₀‖ *
            Real.cos (Real.pi / ((3 * 2 ^ h : ℕ) : ℝ)) ^ b := by ring
      have hdiv_rw : M_max / ((3 * 2 ^ h : ℕ) : ℝ) = (((3 * 2 ^ h : ℕ) : ℝ))⁻¹ * M_max := by
        rw [div_eq_inv_mul]
      rw [hrw, hdiv_rw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_c h3D_nn)
        (pow_nonneg hα₁_pos.le b)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ η * α₁ ^ b + δ * α₁ ^ b := add_le_add hlead (htail_le b hb c)
      _ = (η + δ) * α₁ ^ b := by ring
  -- Lower bound `cStar` on `n` variables.
  have hn_ge : c₀ ≤ n := by
    have hne : B.blocks ≠ [] := by intro h; simp [h] at hm
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have h1 := hblk_ge hd (by simp [hcons])
    have hsum := B.sum_sizes; rw [hcons] at hsum; simp at hsum; omega
  have hsym_lb : (η - δ) * α₁ ^ n ≤ ‖corrComplex n 2 3 (symPolyEval n d cStar)‖ := by
    rw [show symPolyEval n d cStar = fun x => elemSymVal d cStar (hammingWeight x) from rfl,
      corrComplex_sym]
    have hper := symPoly_prime_pow_periodic Nat.prime_two hd_hi cStar
    rw [hpart1 n _ hper, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hℓ₀_lt), mul_add]
    have hlead : ‖(((3 * D : ℕ) : ℂ))⁻¹ *
        ((Real.cos (Real.pi * (ℓ₀ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ n *
          zetaPow (6 * D) (-(ℓ₀ : ℤ) * (n : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d cStar) ℓ₀)‖ =
        η * α₁ ^ n := by
      rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, zetaPow_norm, mul_one, hcos_lead, hcStar]
      dsimp only [η, α₁, D]; field_simp [h3D_pos.ne']
    have hrev := norm_sub_norm_le
      ((((3 * D : ℕ) : ℂ))⁻¹ *
        ((Real.cos (Real.pi * (ℓ₀ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ n *
          zetaPow (6 * D) (-(ℓ₀ : ℤ) * (n : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d cStar) ℓ₀))
      (-((((3 * D : ℕ) : ℂ))⁻¹ * ∑ ℓ ∈ (Finset.range (3 * D)).erase ℓ₀,
        (Real.cos (Real.pi * (ℓ : ℝ) / ((3 * D : ℕ) : ℝ)) : ℂ) ^ n *
          zetaPow (6 * D) (-(ℓ : ℤ) * (n : ℤ)) * sigmaCoeff 2 3 D (elemSymVal d cStar) ℓ))
    rw [sub_neg_eq_add, norm_neg, hlead] at hrev
    linarith [htail_le n hn_ge cStar]
  -- Multiply across blocks of `B`.
  have hB_ub : ‖corrComplex n 2 3 B.eval‖ ≤ (η + δ) ^ B.blocks.length * α₁ ^ n := by
    rw [corrComplex_blockSymPoly]
    have hprod : ∀ (bs : List (ℕ × (Fin (d + 1) → ℤ))),
        (∀ blk ∈ bs, c₀ ≤ blk.1) →
        ‖(bs.map (fun blk => corrSym (elemSymVal d blk.2) blk.1 2 3)).prod‖ ≤
          (η + δ) ^ bs.length * α₁ ^ (bs.map Prod.fst).sum := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, norm_mul]
          calc _ ≤ ((η + δ) * α₁ ^ hd.1) * ((η + δ) ^ tl.length * α₁ ^ (tl.map Prod.fst).sum) :=
                mul_le_mul (hblk_ub hd.1 (hbs hd (by simp)) hd.2)
                  (ih fun blk hblk => hbs blk (by simp [hblk])) (norm_nonneg _) (by positivity)
            _ = (η + δ) ^ (tl.length + 1) * α₁ ^ (hd.1 + (tl.map Prod.fst).sum) := by
                rw [pow_succ', pow_add]; ring
    simpa [B.sum_sizes] using hprod B.blocks hblk_ge
  refine ⟨cStar, ?_⟩
  have hpow_le : (η + δ) ^ B.blocks.length ≤ (η + δ) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) hηδ_lt1.le hm
  calc ‖corrComplex n 2 3 B.eval‖
      ≤ (η + δ) ^ B.blocks.length * α₁ ^ n := hB_ub
    _ ≤ (η + δ) ^ 2 * α₁ ^ n := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hα₁_pos.le n)
    _ < (η - δ) * α₁ ^ n := mul_lt_mul_of_pos_right hsq_lt (pow_pos hα₁_pos n)
    _ ≤ ‖corrComplex n 2 3 (symPolyEval n d cStar)‖ := hsym_lb

end PNP.GKV12BlockVsSymmetricTheorem
