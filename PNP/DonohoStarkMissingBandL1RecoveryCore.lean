/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import PNP.ALMTStatisticalDimensionPhaseTheorem

/-!
# Donoho–Stark '89 Uncertainty Principles and Deterministic Missing-Band `ℓ₁` Recovery

This module formalizes the discrete Fourier uncertainty and deterministic missing-band `ℓ₁`
signal recovery theory of Donoho and Stark (1989, *SIAM J. Appl. Math.* 49(3):906–931,
`doi:10.1137/0149053`):

1. **Exact Discrete Fourier Transform on `Fin N` (`dft`, `idft`):**
   - Character orthogonality (`dftChar_sum_orthog`), exact Fourier inversion (`idft_dft`), and
     Parseval's identity (`dft_parseval`).
2. **Donoho–Stark '89 Quantitative Concentration & Uncertainty (`donohoStark89_l1_concentration`,
   `donohoStark89_l2_concentration`, `donohoStark89_uncertainty_product`):**
   - For every signal `f : Fin N → ℂ` whose DFT is supported in `W` and every time subset `T`:
     `∑_{j ∈ T} ‖f j‖ ≤ (|T| · |W| / N) · ∑_j ‖f j‖` (`ℓ₁` concentration) and
     `∑_{j ∈ T} ‖f j‖^2 ≤ (|T| · |W| / N) · ∑_j ‖f j‖^2` (`ℓ₂` concentration).
   - Immediate deduction of the discrete support-product uncertainty principle
     `N ≤ |supp(f)| · |supp(dft f)|` for every nonzero `f`, strictly subsuming
     `atlas-lean` `FiniteAbelianUncertainty.lean`.
3. **Deterministic Missing-Band `ℓ₁` Recovery & Noise Stability
   (`donohoStark89_l1_missing_band_exact_recovery`, `donohoStark89_l1_stable_noisy_recovery`,
   `donohoStark89_dual_missing_time_recovery`):**
   - Under `2 · |T| · |W| < N`, every signal supported on `T` is the UNIQUE global `ℓ₁` minimizer
     consistent with all Fourier measurements outside the missing band `W`, with explicit stability
     under both tail non-sparsity and frequency noise.
   - Time-frequency dual recovery of `W`-bandlimited signals from missing time samples `T`.
4. **Sharpness Counterexamples (`donohoStark89_zmod9_picket_fence_failure`,
   `donohoStark89_zmod4_equality_boundary`):**
   - On `ℤ/9ℤ`, the Dirac comb (picket fence) `P = δ₀ + δ₃ + δ₆` saturates `|T|·|W| = 3·3 = 9`
     and forces STRICT `ℓ₁` failure on `T = {0, 3}`, `W = {0, 3, 6}` where `|T|·|W| = 6 < 9 < 12 =
     2|T||W|` (`‖x'‖₁ = 1 < 2 = ‖x‖₁`), proving the factor `2` cannot be dropped.
   - On `ℤ/4ℤ`, `T = {0}`, `W = {0, 2}` achieves `2|T||W| = 4 = N` with non-unique `ℓ₁` minimizers
     `‖δ₀‖₁ = ‖-δ₂‖₁ = 1`, proving `<` cannot be weakened to `≤`.
5. **Explicit Fence & Bridge with `PNP.ALMTStatisticalDimensionPhaseTheorem` (`rip2_implies_nsp`):**
   - Derives `ALMT.HasNullSpaceProp` directly for the deterministic real-embedded missing-band
     Fourier operator under `2 · s · |W| < N` without random matrices or `RIP-2`, and contrasts it
     directly with `ALMTStatisticalDimensionPhaseTheorem.rip2_implies_nsp`.
-/

set_option autoImplicit false

namespace PNP.DonohoStarkMissingBandL1RecoveryCore

open scoped BigOperators

/-! ## Section 1: Discrete Fourier Characters, Orthogonality, Inversion, and Parseval -/

section DiscreteFourier

/-- Primitive `N`-th Fourier character `e^{2 π i a / N}` for `a : ℤ`. -/
noncomputable def dftChar (N : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ))

/-- `dftChar N 0 = 1`. -/
theorem dftChar_zero (N : ℕ) : dftChar N 0 = 1 := by
  simp [dftChar]

/-- Additive homomorphism law `dftChar N (a + b) = dftChar N a * dftChar N b`. -/
theorem dftChar_add (N : ℕ) (a b : ℤ) :
    dftChar N (a + b) = dftChar N a * dftChar N b := by
  unfold dftChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Negation gives the multiplicative inverse. -/
theorem dftChar_neg (N : ℕ) (a : ℤ) :
    dftChar N (-a) = (dftChar N a)⁻¹ := by
  unfold dftChar
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Complex conjugation coincides with negation of the character argument. -/
theorem dftChar_conj (N : ℕ) (a : ℤ) :
    starRingEnd ℂ (dftChar N a) = dftChar N (-a) := by
  unfold dftChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  push_cast
  ring

/-- Power law `(dftChar N a) ^ k = dftChar N (a * k)`. -/
theorem dftChar_pow (N : ℕ) (a : ℤ) (k : ℕ) :
    (dftChar N a) ^ k = dftChar N (a * (k : ℤ)) := by
  induction k with
  | zero => simp [dftChar_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← dftChar_add]
    congr 1
    push_cast
    ring

/-- Unit modulus `‖dftChar N a‖ = 1` for every `N : ℕ` and `a : ℤ`. -/
theorem norm_dftChar (N : ℕ) (a : ℤ) : ‖dftChar N a‖ = 1 := by
  unfold dftChar
  have harg : (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (a : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `dftChar N a = 1` iff `(N : ℤ) ∣ a` (when `0 < N`). -/
theorem dftChar_eq_one_iff {N : ℕ} (hN : 0 < N) (a : ℤ) :
    dftChar N a = 1 ↔ (N : ℤ) ∣ a := by
  unfold dftChar
  rw [Complex.exp_eq_one_iff]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨q, hq⟩
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (N : ℂ)) := by
      have h1 : (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) / (N : ℂ) * (N : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by
        rw [hq]
      rw [div_mul_cancel₀ _ hNc] at h1
      linear_combination h1
    have hcancel : (a : ℂ) = (q : ℂ) * (N : ℂ) := mul_left_cancel₀ h2piI hmul
    have hint : a = N * q := by
      have hcast : ((a : ℤ) : ℂ) = (((N : ℤ) * q : ℤ) : ℂ) := by
        push_cast
        linear_combination hcancel
      exact Int.cast_injective hcast
    exact ⟨q, hint⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    push_cast
    field_simp [hNc]

/-- Exact discrete Fourier character orthogonality over `Fin N`:
`∑ k : Fin N, dftChar N (m * k) = if (N : ℤ) ∣ m then N else 0`. -/
theorem dftChar_sum_orthog {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (∑ k : Fin N, dftChar N (m * (k.1 : ℤ))) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hpow : ∀ k : Fin N, dftChar N (m * (k.1 : ℤ)) = (dftChar N m) ^ k.1 :=
    fun k => (dftChar_pow N m k.1).symm
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun k => (dftChar N m) ^ k) N]
  by_cases hdiv : (N : ℤ) ∣ m
  · simp only [hdiv, ↓reduceIte]
    have h1 : dftChar N m = 1 := (dftChar_eq_one_iff hN m).mpr hdiv
    simp [h1]
  · simp only [hdiv, ↓reduceIte]
    have hne : dftChar N m ≠ 1 := fun h => hdiv ((dftChar_eq_one_iff hN m).mp h)
    have hpowN : (dftChar N m) ^ N = 1 := by
      rw [dftChar_pow]
      exact (dftChar_eq_one_iff hN _).mpr ⟨m, by ring⟩
    rw [geom_sum_eq hne, hpowN, sub_self, zero_div]

/-- Unnormalized discrete Fourier transform `(dft f)(k) = ∑_{j : Fin N} f(j) e^{-2π i j k / N}`. -/
noncomputable def dft {N : ℕ} (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ j : Fin N, f j * dftChar N (-((j.1 : ℤ) * (k.1 : ℤ)))

/-- Inverse discrete Fourier transform `(idft F)(j) = (1 / N) ∑_{k : Fin N} F(k) e^{2π i j k / N}`. -/
noncomputable def idft {N : ℕ} (F : Fin N → ℂ) (j : Fin N) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ k : Fin N, F k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))

/-- Linearity of `dft` under subtraction. -/
theorem dft_sub {N : ℕ} (f g : Fin N → ℂ) (k : Fin N) :
    dft (fun j => f j - g j) k = dft f k - dft g k := by
  unfold dft
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Linearity of `dft` under addition. -/
theorem dft_add {N : ℕ} (f g : Fin N → ℂ) (k : Fin N) :
    dft (fun j => f j + g j) k = dft f k + dft g k := by
  unfold dft
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Exact Discrete Fourier Inversion (`idft_dft`):**
For every `N > 0` and `f : Fin N → ℂ`, `idft (dft f) = f`. -/
theorem idft_dft {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) (j : Fin N) :
    idft (dft f) j = f j := by
  unfold idft dft
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hswap : (∑ k : Fin N, (∑ l : Fin N, f l * dftChar N (-((l.1 : ℤ) * (k.1 : ℤ)))) *
        dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) =
      ∑ l : Fin N, f l * ∑ k : Fin N, dftChar N (((j.1 : ℤ) - (l.1 : ℤ)) * (k.1 : ℤ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← dftChar_add]
    congr 2
    ring
  rw [hswap]
  have horth : ∀ l : Fin N,
      (∑ k : Fin N, dftChar N (((j.1 : ℤ) - (l.1 : ℤ)) * (k.1 : ℤ))) =
        if l = j then (N : ℂ) else 0 := by
    intro l
    rw [dftChar_sum_orthog hN]
    have hdiv : (N : ℤ) ∣ ((j.1 : ℤ) - (l.1 : ℤ)) ↔ l = j := by
      constructor
      · rintro ⟨q, hq⟩
        have hjlt : (j.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j.2
        have hllt : (l.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr l.2
        have hq0 : q = 0 := by nlinarith
        subst hq0
        have hval : j.1 = l.1 := by omega
        exact Fin.ext hval.symm
      · rintro rfl
        exact ⟨0, by ring⟩
    simp [hdiv]
  simp_rw [horth]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hNc]

/-- **Exact Forward-from-Inverse Inversion (`dft_idft`):**
For every `N > 0` and `F : Fin N → ℂ`, `dft (idft F) = F`. -/
theorem dft_idft {N : ℕ} (hN : 0 < N) (F : Fin N → ℂ) (k : Fin N) :
    dft (idft F) k = F k := by
  unfold dft idft
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hswap : (∑ j : Fin N, ((N : ℂ)⁻¹ * ∑ m : Fin N, F m * dftChar N ((j.1 : ℤ) * (m.1 : ℤ))) *
        dftChar N (-((j.1 : ℤ) * (k.1 : ℤ)))) =
      (N : ℂ)⁻¹ * ∑ m : Fin N, F m *
        ∑ j : Fin N, dftChar N (((m.1 : ℤ) - (k.1 : ℤ)) * (j.1 : ℤ)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← dftChar_add]
    congr 2
    ring
  rw [hswap]
  have horth : ∀ m : Fin N,
      (∑ j : Fin N, dftChar N (((m.1 : ℤ) - (k.1 : ℤ)) * (j.1 : ℤ))) =
        if m = k then (N : ℂ) else 0 := by
    intro m
    rw [dftChar_sum_orthog hN]
    have hdiv : (N : ℤ) ∣ ((m.1 : ℤ) - (k.1 : ℤ)) ↔ m = k := by
      constructor
      · rintro ⟨q, hq⟩
        have hmlt : (m.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m.2
        have hklt : (k.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr k.2
        have hq0 : q = 0 := by nlinarith
        subst hq0
        have hval : m.1 = k.1 := by omega
        exact Fin.ext hval
      · rintro rfl
        exact ⟨0, by ring⟩
    simp [hdiv]
  simp_rw [horth]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hNc]

/-- **Exact Parseval / Plancherel Identity (`dft_parseval`):**
For every `N > 0` and `f : Fin N → ℂ`, `∑ k, ‖dft f k‖ ^ 2 = N * ∑ j, ‖f j‖ ^ 2`. -/
theorem dft_parseval {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) :
    (∑ k : Fin N, ‖dft f k‖ ^ 2) = (N : ℝ) * ∑ j : Fin N, ‖f j‖ ^ 2 := by
  have hC : (∑ k : Fin N, ((‖dft f k‖ ^ 2 : ℝ) : ℂ)) =
      ((N : ℝ) : ℂ) * ∑ j : Fin N, ((‖f j‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnormSq]
    unfold dft
    have hexpand : ∀ k : Fin N,
        (∑ j : Fin N, f j * dftChar N (-((j.1 : ℤ) * (k.1 : ℤ)))) *
          starRingEnd ℂ (∑ l : Fin N, f l * dftChar N (-((l.1 : ℤ) * (k.1 : ℤ)))) =
        ∑ j : Fin N, ∑ l : Fin N,
          f j * starRingEnd ℂ (f l) * dftChar N (((l.1 : ℤ) - (j.1 : ℤ)) * (k.1 : ℤ)) := by
      intro k
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, dftChar_conj]
      have hchar : dftChar N (-((j.1 : ℤ) * (k.1 : ℤ))) * dftChar N (- -((l.1 : ℤ) * (k.1 : ℤ))) =
          dftChar N (((l.1 : ℤ) - (j.1 : ℤ)) * (k.1 : ℤ)) := by
        rw [← dftChar_add]
        congr 1
        ring
      linear_combination (f j * starRingEnd ℂ (f l)) * hchar
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        (∑ k : Fin N, ∑ l : Fin N,
          f j * starRingEnd ℂ (f l) * dftChar N (((l.1 : ℤ) - (j.1 : ℤ)) * (k.1 : ℤ))) =
        (N : ℂ) * (f j * starRingEnd ℂ (f j)) := by
      intro j
      rw [Finset.sum_comm]
      have horth : ∀ l : Fin N,
          (∑ k : Fin N, f j * starRingEnd ℂ (f l) *
            dftChar N (((l.1 : ℤ) - (j.1 : ℤ)) * (k.1 : ℤ))) =
          if l = j then (N : ℂ) * (f j * starRingEnd ℂ (f j)) else 0 := by
        intro l
        rw [← Finset.mul_sum, dftChar_sum_orthog hN]
        have hdiv : (N : ℤ) ∣ ((l.1 : ℤ) - (j.1 : ℤ)) ↔ l = j := by
          constructor
          · rintro ⟨q, hq⟩
            have hjlt : (j.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j.2
            have hllt : (l.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr l.2
            have hq0 : q = 0 := by nlinarith
            subst hq0
            exact Fin.ext (by omega)
          · rintro rfl; exact ⟨0, by ring⟩
        by_cases hlj : l = j
        · subst hlj
          simp
          ring
        · have hnd : ¬ ((N : ℤ) ∣ ((l.1 : ℤ) - (j.1 : ℤ))) := fun h => hlj (hdiv.mp h)
          simp [hlj, hnd]
      simp_rw [horth]
      simp
    simp_rw [hinner, ← Finset.mul_sum]
    simp
  have hreal : (((∑ k : Fin N, ‖dft f k‖ ^ 2 : ℝ) : ℂ)) =
      ((((N : ℝ) * ∑ j : Fin N, ‖f j‖ ^ 2 : ℝ) : ℂ)) := by
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hC
  exact Complex.ofReal_injective hreal

end DiscreteFourier

/-! ## Section 2: Donoho–Stark '89 Concentration & Discrete Uncertainty Principle -/

section ConcentrationAndUncertainty

/-- Complex `ℓ₁` norm on `Fin N → ℂ`. -/
noncomputable def cVecL1 {N : ℕ} (f : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N, ‖f j‖

/-- Support finset `{ j | f j ≠ 0 }` of `f : Fin N → ℂ`. -/
noncomputable def cSupport {N : ℕ} (f : Fin N → ℂ) : Finset (Fin N) :=
  by classical exact Finset.univ.filter fun j => f j ≠ 0

/-- Pointwise DFT bound `‖dft f k‖ ≤ ‖f‖₁`. -/
theorem norm_dft_le_l1 {N : ℕ} (f : Fin N → ℂ) (k : Fin N) :
    ‖dft f k‖ ≤ cVecL1 f := by
  unfold dft cVecL1
  calc
    ‖∑ j : Fin N, f j * dftChar N (-((j.1 : ℤ) * (k.1 : ℤ)))‖
      ≤ ∑ j : Fin N, ‖f j * dftChar N (-((j.1 : ℤ) * (k.1 : ℤ)))‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, ‖f j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_dftChar, mul_one]

/-- **Donoho–Stark '89 Pointwise Bandlimited Bound (`donohoStark89_pointwise_band_bound`):**
If `dft f` vanishes outside `W ⊆ Fin N`, then for every time index `j`,
`‖f j‖ ≤ (|W| / N) · ‖f‖₁`. -/
theorem donohoStark89_pointwise_band_bound {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℂ) (W : Finset (Fin N)) (hband : ∀ k : Fin N, k ∉ W → dft f k = 0)
    (j : Fin N) :
    ‖f j‖ ≤ ((W.card : ℝ) / (N : ℝ)) * cVecL1 f := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv := idft_dft hN f j
  rw [← hinv]
  unfold idft
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_eq : (∑ k : Fin N, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) =
      ∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ W) fun k _ hk => ?_
    rw [hband k hk, zero_mul]
  rw [hsum_eq]
  have hle : ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ≤
      (W.card : ℝ) * cVecL1 f := by
    calc
      ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖
        ≤ ∑ k ∈ W, ‖dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ := norm_sum_le _ _
      _ = ∑ k ∈ W, ‖dft f k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_dftChar, mul_one]
      _ ≤ ∑ _k ∈ W, cVecL1 f := Finset.sum_le_sum fun k _ => norm_dft_le_l1 f k
      _ = (W.card : ℝ) * cVecL1 f := by simp [nsmul_eq_mul]
  calc
    (N : ℝ)⁻¹ * ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖
      ≤ (N : ℝ)⁻¹ * ((W.card : ℝ) * cVecL1 f) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNpos.le)
    _ = ((W.card : ℝ) / (N : ℝ)) * cVecL1 f := by ring

/-- **Donoho–Stark '89 `ℓ₁` Time-Frequency Concentration Inequality
(`donohoStark89_l1_concentration`):**
For every `W`-bandlimited signal `f : Fin N → ℂ` and every time subset `T ⊆ Fin N`,
`∑_{j ∈ T} ‖f j‖ ≤ (|T| · |W| / N) · ‖f‖₁`. -/
theorem donohoStark89_l1_concentration {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℂ) (T W : Finset (Fin N)) (hband : ∀ k : Fin N, k ∉ W → dft f k = 0) :
    (∑ j ∈ T, ‖f j‖) ≤ (((T.card * W.card : ℕ) : ℝ) / (N : ℝ)) * cVecL1 f := by
  calc
    ∑ j ∈ T, ‖f j‖
      ≤ ∑ _j ∈ T, ((W.card : ℝ) / (N : ℝ)) * cVecL1 f :=
        Finset.sum_le_sum fun j _ => donohoStark89_pointwise_band_bound hN f W hband j
    _ = (T.card : ℝ) * (((W.card : ℝ) / (N : ℝ)) * cVecL1 f) := by simp [nsmul_eq_mul]
    _ = (((T.card * W.card : ℕ) : ℝ) / (N : ℝ)) * cVecL1 f := by push_cast; ring

/-- **Donoho–Stark '89 `ℓ₂` Time-Frequency Concentration Inequality
(`donohoStark89_l2_concentration`):**
For every `W`-bandlimited signal `f : Fin N → ℂ` and every time subset `T ⊆ Fin N`,
`∑_{j ∈ T} ‖f j‖^2 ≤ (|T| · |W| / N) · ∑_j ‖f j‖^2`. -/
theorem donohoStark89_l2_concentration {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℂ) (T W : Finset (Fin N)) (hband : ∀ k : Fin N, k ∉ W → dft f k = 0) :
    (∑ j ∈ T, ‖f j‖ ^ 2) ≤
      (((T.card * W.card : ℕ) : ℝ) / (N : ℝ)) * ∑ j : Fin N, ‖f j‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpt : ∀ j : Fin N,
      ‖f j‖ ^ 2 ≤ ((W.card : ℝ) / (N : ℝ)) * ∑ l : Fin N, ‖f l‖ ^ 2 := by
    intro j
    have hinv := idft_dft hN f j
    rw [← hinv]
    unfold idft
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    have hsum_eq : (∑ k : Fin N, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) =
        ∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ W) fun k _ hk => ?_
      rw [hband k hk, zero_mul]
    rw [hsum_eq]
    have htri : ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ≤
        ∑ k ∈ W, ‖dft f k‖ := by
      calc
        ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖
          ≤ ∑ k ∈ W, ‖dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ := norm_sum_le _ _
        _ = ∑ k ∈ W, ‖dft f k‖ := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_dftChar, mul_one]
    have hcs : (∑ k ∈ W, ‖dft f k‖) ^ 2 ≤ (W.card : ℝ) * ∑ k ∈ W, ‖dft f k‖ ^ 2 := by
      have hsq : (0 : ℝ) ≤ ∑ a ∈ W, ∑ b ∈ W, (‖dft f a‖ - ‖dft f b‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ a ∈ W, ∑ b ∈ W, (‖dft f a‖ - ‖dft f b‖) ^ 2) =
          2 * ((W.card : ℝ) * ∑ k ∈ W, ‖dft f k‖ ^ 2) - 2 * (∑ k ∈ W, ‖dft f k‖) ^ 2 := by
        have h1 : ∀ a ∈ W, (∑ b ∈ W, (‖dft f a‖ - ‖dft f b‖) ^ 2) =
            (W.card : ℝ) * ‖dft f a‖ ^ 2 - 2 * ‖dft f a‖ * (∑ b ∈ W, ‖dft f b‖) +
              ∑ b ∈ W, ‖dft f b‖ ^ 2 := fun a _ => by
          have hsub : ∀ b : Fin N, (‖dft f a‖ - ‖dft f b‖) ^ 2 =
              ‖dft f a‖ ^ 2 - 2 * ‖dft f a‖ * ‖dft f b‖ + ‖dft f b‖ ^ 2 := fun b => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x ∈ W, 2 * ‖dft f x‖ = 2 * ∑ x ∈ W, ‖dft f x‖ := by rw [← Finset.mul_sum]
        rw [h2]
        ring
      linarith
    have hW_le : ∑ k ∈ W, ‖dft f k‖ ^ 2 ≤ ∑ k : Fin N, ‖dft f k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) (fun _ _ _ => sq_nonneg _)
    have hpars := dft_parseval hN f
    have hsq_le : ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ^ 2 ≤
        (W.card : ℝ) * ((N : ℝ) * ∑ l : Fin N, ‖f l‖ ^ 2) := by
      calc
        ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ^ 2
          ≤ (∑ k ∈ W, ‖dft f k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (W.card : ℝ) * ∑ k ∈ W, ‖dft f k‖ ^ 2 := hcs
        _ ≤ (W.card : ℝ) * ∑ k : Fin N, ‖dft f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hW_le (Nat.cast_nonneg _)
        _ = (W.card : ℝ) * ((N : ℝ) * ∑ l : Fin N, ‖f l‖ ^ 2) := by rw [hpars]
    calc
      ((N : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ W, dft f k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ^ 2
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((W.card : ℝ) * ((N : ℝ) * ∑ l : Fin N, ‖f l‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (sq_nonneg _))
      _ = ((W.card : ℝ) / (N : ℝ)) * ∑ l : Fin N, ‖f l‖ ^ 2 := by
          field_simp [hNpos.ne']
  calc
    ∑ j ∈ T, ‖f j‖ ^ 2
      ≤ ∑ _j ∈ T, ((W.card : ℝ) / (N : ℝ)) * ∑ l : Fin N, ‖f l‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = (((T.card * W.card : ℕ) : ℝ) / (N : ℝ)) * ∑ l : Fin N, ‖f l‖ ^ 2 := by
        simp [nsmul_eq_mul]; ring

/-- **Donoho–Stark '89 Discrete Uncertainty Principle (`donohoStark89_uncertainty_product`):**
For every nonzero `f : Fin N → ℂ` (`N > 0`), `N ≤ |supp(f)| · |supp(dft f)|`, strictly deducing
`atlas-lean` `FiniteAbelianUncertainty.lean` for `ℤ/Nℤ` from the quantitative `ℓ₁` bound. -/
theorem donohoStark89_uncertainty_product {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℂ) (hf : ∃ j : Fin N, f j ≠ 0) :
    N ≤ (cSupport f).card * (cSupport (dft f)).card := by
  have hband : ∀ k : Fin N, k ∉ cSupport (dft f) → dft f k = 0 := by
    intro k hk
    by_contra hne
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
  have hconc := donohoStark89_l1_concentration hN f (cSupport f) (cSupport (dft f)) hband
  have hlhs : ∑ j ∈ cSupport f, ‖f j‖ = cVecL1 f := by
    unfold cVecL1
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hf0 : f j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hf0]
  rw [hlhs] at hconc
  rcases hf with ⟨j₀, hj₀⟩
  have hl1_pos : 0 < cVecL1 f := by
    unfold cVecL1
    have hmem : j₀ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ j₀
    have hle : ‖f j₀‖ ≤ ∑ j : Fin N, ‖f j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (f j)) hmem
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj₀) hle
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hratio : 1 ≤ (((cSupport f).card * (cSupport (dft f)).card : ℕ) : ℝ) / (N : ℝ) := by
    nlinarith
  have hreal : (N : ℝ) ≤ (((cSupport f).card * (cSupport (dft f)).card : ℕ) : ℝ) :=
    (one_le_div hNpos).mp hratio
  exact_mod_cast hreal

end ConcentrationAndUncertainty

/-! ## Section 3: Deterministic Missing-Band `ℓ₁` Recovery, Stability, & Time-Frequency Dual -/

section DeterministicL1Recovery

/-- **Donoho–Stark '89 Strict `ℓ₁` Nullspace Property (`donohoStark89_l1_nsp`):**
If `2 · |T| · |W| < N` and `dft h` vanishes outside `W`, then
`∑_{j ∈ T} ‖h j‖ ≤ ρ · ∑_{j ∈ Tᶜ} ‖h j‖` with `ρ = (|T|·|W|) / (N - |T|·|W|) < 1`.
In particular, if `h ≠ 0`, `∑_{j ∈ T} ‖h j‖ < ∑_{j ∈ Tᶜ} ‖h j‖`. -/
theorem donohoStark89_l1_nsp {N : ℕ} (hN : 0 < N)
    (T W : Finset (Fin N)) (hcond : 2 * T.card * W.card < N)
    (h : Fin N → ℂ) (hband : ∀ k : Fin N, k ∉ W → dft h k = 0) :
    let ρ : ℝ := ((T.card * W.card : ℕ) : ℝ) / ((N - T.card * W.card : ℕ) : ℝ)
    0 ≤ ρ ∧ ρ < 1 ∧ (∑ j ∈ T, ‖h j‖) ≤ ρ * ∑ j ∈ Tᶜ, ‖h j‖ := by
  intro ρ
  have h2TW : 2 * (T.card * W.card) < N := by rw [← mul_assoc]; exact hcond
  have hTW_lt : T.card * W.card < N := by omega
  have hden_pos : (0 : ℝ) < ((N - T.card * W.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTW_lt)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hρ1 : ρ < 1 := by
    rw [div_lt_one hden_pos]
    have hnat : T.card * W.card < N - T.card * W.card := by omega
    exact_mod_cast hnat
  refine ⟨hρ0, hρ1, ?_⟩
  have hconc := donohoStark89_l1_concentration hN h T W hband
  have hsplit : cVecL1 h = (∑ j ∈ T, ‖h j‖) + ∑ j ∈ Tᶜ, ‖h j‖ := by
    unfold cVecL1
    exact (Finset.sum_add_sum_compl T (fun j => ‖h j‖)).symm
  rw [hsplit] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hNpos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hNpos.ne'] at hmul
  have hsub_cast : ((N - T.card * W.card : ℕ) : ℝ) =
      (N : ℝ) - ((T.card * W.card : ℕ) : ℝ) := Nat.cast_sub hTW_lt.le
  have hrearr : ((N - T.card * W.card : ℕ) : ℝ) * (∑ j ∈ T, ‖h j‖) ≤
      ((T.card * W.card : ℕ) : ℝ) * ∑ j ∈ Tᶜ, ‖h j‖ := by
    rw [hsub_cast]
    linarith
  calc
    ∑ j ∈ T, ‖h j‖
      ≤ (((T.card * W.card : ℕ) : ℝ) * ∑ j ∈ Tᶜ, ‖h j‖) / ((N - T.card * W.card : ℕ) : ℝ) :=
        (le_div_iff₀ hden_pos).mpr (by linarith)
    _ = ρ * ∑ j ∈ Tᶜ, ‖h j‖ := by unfold ρ; ring

/-- **Donoho–Stark '89 Exact Deterministic Missing-Band `ℓ₁` Recovery Theorem
(`donohoStark89_l1_missing_band_exact_recovery`):**
Suppose `2 · |T| · |W| < N`. Let `x : Fin N → ℂ` be ANY signal supported on `T`
(`∀ j ∉ T, x j = 0`), and suppose we observe `dft x k` for every frequency `k ∉ W` while
frequencies in `W` are erased. Then `x` is the STRICT UNIQUE global `ℓ₁`-norm minimizer matching
the observed frequencies: for every feasible `xHat ≠ x`, `‖x‖₁ < ‖xHat‖₁`. -/
theorem donohoStark89_l1_missing_band_exact_recovery {N : ℕ} (hN : 0 < N)
    (T W : Finset (Fin N)) (hcond : 2 * T.card * W.card < N)
    (x xHat : Fin N → ℂ) (hx_supp : ∀ j : Fin N, j ∉ T → x j = 0)
    (hobs : ∀ k : Fin N, k ∉ W → dft xHat k = dft x k)
    (hne : xHat ≠ x) :
    cVecL1 x < cVecL1 xHat := by
  let h : Fin N → ℂ := fun j => xHat j - x j
  have hband : ∀ k : Fin N, k ∉ W → dft h k = 0 := by
    intro k hk
    change dft (fun j => xHat j - x j) k = 0
    rw [dft_sub, hobs k hk, sub_self]
  obtain ⟨hρ0, hρ1, hnsp⟩ := donohoStark89_l1_nsp hN T W hcond h hband
  have hne0 : ∃ j : Fin N, h j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    exact sub_eq_zero.mp (hall j)
  have hcomp_pos : 0 < ∑ j ∈ Tᶜ, ‖h j‖ := by
    by_contra hle0
    push Not at hle0
    have hcomp_zero : ∑ j ∈ Tᶜ, ‖h j‖ = 0 :=
      le_antisymm hle0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hT_zero : ∑ j ∈ T, ‖h j‖ = 0 := by
      have hle := hnsp
      rw [hcomp_zero, mul_zero] at hle
      exact le_antisymm hle (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have htot : cVecL1 h = 0 := by
      unfold cVecL1
      rw [← Finset.sum_add_sum_compl T (fun j => ‖h j‖), hT_zero, hcomp_zero, add_zero]
    rcases hne0 with ⟨j₀, hj₀⟩
    have hjle : ‖h j₀‖ ≤ cVecL1 h :=
      Finset.single_le_sum (fun j _ => norm_nonneg (h j)) (Finset.mem_univ j₀)
    have hjpos : 0 < ‖h j₀‖ := norm_pos_iff.mpr hj₀
    linarith
  have hstrict : ∑ j ∈ T, ‖h j‖ < ∑ j ∈ Tᶜ, ‖h j‖ := by
    calc
      ∑ j ∈ T, ‖h j‖ ≤ _ * ∑ j ∈ Tᶜ, ‖h j‖ := hnsp
      _ < 1 * ∑ j ∈ Tᶜ, ‖h j‖ := mul_lt_mul_of_pos_right hρ1 hcomp_pos
      _ = ∑ j ∈ Tᶜ, ‖h j‖ := one_mul _
  have hT_bound : ∑ j ∈ T, ‖x j‖ - ∑ j ∈ T, ‖h j‖ ≤ ∑ j ∈ T, ‖xHat j‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri := norm_sub_norm_le (x j) (xHat j)
    have hsym : ‖x j - xHat j‖ = ‖h j‖ := by
      change ‖x j - xHat j‖ = ‖xHat j - x j‖
      rw [norm_sub_rev]
    linarith
  have hTc_eq : ∑ j ∈ Tᶜ, ‖xHat j‖ = ∑ j ∈ Tᶜ, ‖h j‖ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hxj : x j = 0 := hx_supp j (Finset.mem_compl.mp hj)
    simp [h, hxj]
  have hx_eq : cVecL1 x = ∑ j ∈ T, ‖x j‖ := by
    unfold cVecL1
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
    rw [hx_supp j hj, norm_zero]
  have hxHat_split : cVecL1 xHat = (∑ j ∈ T, ‖xHat j‖) + ∑ j ∈ Tᶜ, ‖xHat j‖ := by
    unfold cVecL1
    exact (Finset.sum_add_sum_compl T (fun j => ‖xHat j‖)).symm
  linarith

/-- **Donoho–Stark '89 Stable & Noisy Missing-Band `ℓ₁` Recovery
(`donohoStark89_l1_stable_noisy_recovery`):**
Suppose `2 · |T| · |W| < N`, with `α = |T| · |W| / N < 1/2`. For ANY signal `x` (not necessarily
supported on `T`) and ANY `ℓ₁` reconstruction `xHat` satisfying `‖xHat‖₁ ≤ ‖x‖₁` and observed
frequency mismatch `∑_{k ∉ W} ‖dft xHat k - dft x k‖ ≤ ε`:
`‖xHat - x‖₁ ≤ (2 / (1 - 2 α)) · (∑_{j ∈ Tᶜ} ‖x j‖ + (|T| / N) · ε)`. -/
theorem donohoStark89_l1_stable_noisy_recovery {N : ℕ} (hN : 0 < N)
    (T W : Finset (Fin N)) (hcond : 2 * T.card * W.card < N)
    (x xHat : Fin N → ℂ) (hmin : cVecL1 xHat ≤ cVecL1 x)
    {ε : ℝ} (hnoise : (∑ k ∈ Wᶜ, ‖dft xHat k - dft x k‖) ≤ ε) :
    let α : ℝ := ((T.card * W.card : ℕ) : ℝ) / (N : ℝ)
    cVecL1 (fun j => xHat j - x j) ≤
      (2 / (1 - 2 * α)) * ((∑ j ∈ Tᶜ, ‖x j‖) + ((T.card : ℝ) / (N : ℝ)) * ε) := by
  intro α
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2α_lt : 2 * α < 1 := by
    unfold α
    have hnat : (2 * (T.card * W.card) : ℝ) < (N : ℝ) := by
      have : 2 * (T.card * W.card) < N := by rw [← mul_assoc]; exact hcond
      exact_mod_cast this
    have : 2 * (((T.card * W.card : ℕ) : ℝ) / (N : ℝ)) =
        (2 * (T.card * W.card) : ℝ) / (N : ℝ) := by push_cast; ring
    rw [this]
    exact (div_lt_one hNpos).mpr hnat
  have hden_pos : 0 < 1 - 2 * α := by linarith
  let h : Fin N → ℂ := fun j => xHat j - x j
  -- Step 1: Bound `∑_{j ∈ T} ‖h j‖ ≤ α ‖h‖₁ + (|T| / N) ε` via Fourier inversion split on `W ∪ Wᶜ`.
  have hpt : ∀ j : Fin N,
      ‖h j‖ ≤ ((W.card : ℝ) / (N : ℝ)) * cVecL1 h + (1 / (N : ℝ)) * ε := by
    intro j
    have hinv := idft_dft hN h j
    rw [← hinv]
    unfold idft
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsplitW : (∑ k : Fin N, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) =
        (∑ k ∈ W, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) +
        (∑ k ∈ Wᶜ, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) :=
      (Finset.sum_add_sum_compl W _).symm
    rw [hsplitW]
    have hW_bound : ‖∑ k ∈ W, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ≤
        (W.card : ℝ) * cVecL1 h := by
      calc
        ‖∑ k ∈ W, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖
          ≤ ∑ k ∈ W, ‖dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ := norm_sum_le _ _
        _ = ∑ k ∈ W, ‖dft h k‖ := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_dftChar, mul_one]
        _ ≤ ∑ _k ∈ W, cVecL1 h := Finset.sum_le_sum fun k _ => norm_dft_le_l1 h k
        _ = (W.card : ℝ) * cVecL1 h := by simp [nsmul_eq_mul]
    have hWc_bound : ‖∑ k ∈ Wᶜ, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ ≤ ε := by
      calc
        ‖∑ k ∈ Wᶜ, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖
          ≤ ∑ k ∈ Wᶜ, ‖dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))‖ := norm_sum_le _ _
        _ = ∑ k ∈ Wᶜ, ‖dft xHat k - dft x k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_dftChar, mul_one]
            change ‖dft (fun l => xHat l - x l) k‖ = ‖dft xHat k - dft x k‖
            rw [dft_sub]
        _ ≤ ε := hnoise
    have hsum_le := (norm_add_le _ _).trans (add_le_add hW_bound hWc_bound)
    calc
      (N : ℝ)⁻¹ * ‖(∑ k ∈ W, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) +
          (∑ k ∈ Wᶜ, dft h k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ)))‖
        ≤ (N : ℝ)⁻¹ * ((W.card : ℝ) * cVecL1 h + ε) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      _ = ((W.card : ℝ) / (N : ℝ)) * cVecL1 h + (1 / (N : ℝ)) * ε := by ring
  have hT_le : ∑ j ∈ T, ‖h j‖ ≤ α * cVecL1 h + ((T.card : ℝ) / (N : ℝ)) * ε := by
    calc
      ∑ j ∈ T, ‖h j‖
        ≤ ∑ _j ∈ T, (((W.card : ℝ) / (N : ℝ)) * cVecL1 h + (1 / (N : ℝ)) * ε) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (T.card : ℝ) * (((W.card : ℝ) / (N : ℝ)) * cVecL1 h + (1 / (N : ℝ)) * ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = α * cVecL1 h + ((T.card : ℝ) / (N : ℝ)) * ε := by
          unfold α; push_cast; ring
  -- Step 2: Cone inequality from `‖xHat‖₁ ≤ ‖x‖₁`: `∑_{Tᶜ} ‖h‖ ≤ ∑_T ‖h‖ + 2 ∑_{Tᶜ} ‖x‖`.
  have hcone : ∑ j ∈ Tᶜ, ‖h j‖ ≤ (∑ j ∈ T, ‖h j‖) + 2 * ∑ j ∈ Tᶜ, ‖x j‖ := by
    have hT_sub : ∑ j ∈ T, ‖x j‖ - ∑ j ∈ T, ‖h j‖ ≤ ∑ j ∈ T, ‖xHat j‖ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := norm_sub_norm_le (x j) (xHat j)
      have hrev : ‖x j - xHat j‖ = ‖h j‖ := by
        change ‖x j - xHat j‖ = ‖xHat j - x j‖; rw [norm_sub_rev]
      linarith
    have hTc_sub : ∑ j ∈ Tᶜ, ‖h j‖ - ∑ j ∈ Tᶜ, ‖x j‖ ≤ ∑ j ∈ Tᶜ, ‖xHat j‖ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : ‖xHat j - x j‖ ≤ ‖xHat j‖ + ‖x j‖ := norm_sub_le _ _
      change ‖xHat j - x j‖ - ‖x j‖ ≤ ‖xHat j‖
      linarith
    have hx_split : cVecL1 x = (∑ j ∈ T, ‖x j‖) + ∑ j ∈ Tᶜ, ‖x j‖ :=
      (Finset.sum_add_sum_compl T (fun j => ‖x j‖)).symm
    have hxHat_split : cVecL1 xHat = (∑ j ∈ T, ‖xHat j‖) + ∑ j ∈ Tᶜ, ‖xHat j‖ :=
      (Finset.sum_add_sum_compl T (fun j => ‖xHat j‖)).symm
    linarith
  have hh_split : cVecL1 h = (∑ j ∈ T, ‖h j‖) + ∑ j ∈ Tᶜ, ‖h j‖ :=
    (Finset.sum_add_sum_compl T (fun j => ‖h j‖)).symm
  have hkey : (1 - 2 * α) * cVecL1 h ≤
      2 * ((∑ j ∈ Tᶜ, ‖x j‖) + ((T.card : ℝ) / (N : ℝ)) * ε) := by
    linarith
  have hdiv := (le_div_iff₀ hden_pos).mpr (by linarith : cVecL1 h * (1 - 2 * α) ≤
      2 * ((∑ j ∈ Tᶜ, ‖x j‖) + ((T.card : ℝ) / (N : ℝ)) * ε))
  calc
    cVecL1 h
      ≤ (2 * ((∑ j ∈ Tᶜ, ‖x j‖) + ((T.card : ℝ) / (N : ℝ)) * ε)) / (1 - 2 * α) := hdiv
    _ = (2 / (1 - 2 * α)) * ((∑ j ∈ Tᶜ, ‖x j‖) + ((T.card : ℝ) / (N : ℝ)) * ε) := by ring

/-- **Time-Frequency Dual Missing-Time `ℓ₁` Recovery (`donohoStark89_dual_missing_time_recovery`):**
Suppose `2 · |T| · |W| < N`. If a signal `x` is bandlimited to `W` (`∀ k ∉ W, dft x k = 0`) and
its time samples in `T` are missing, then `x` is the STRICT UNIQUE minimizer of `‖dft xHat‖₁`
among all signals `xHat` matching `x` on `Tᶜ`. -/
theorem donohoStark89_dual_missing_time_recovery {N : ℕ} (hN : 0 < N)
    (T W : Finset (Fin N)) (hcond : 2 * T.card * W.card < N)
    (x xHat : Fin N → ℂ) (hx_band : ∀ k : Fin N, k ∉ W → dft x k = 0)
    (hobs : ∀ j : Fin N, j ∉ T → xHat j = x j)
    (hne : xHat ≠ x) :
    cVecL1 (dft x) < cVecL1 (dft xHat) := by
  -- Dualize via conjugate DFT: `g(k) = star(dft x k)` has `dft g j = N * star(x j)`.
  let F : Fin N → ℂ := fun k => starRingEnd ℂ (dft x k)
  let FHat : Fin N → ℂ := fun k => starRingEnd ℂ (dft xHat k)
  have hdft_conj : ∀ (u : Fin N → ℂ) (j : Fin N),
      dft (fun k => starRingEnd ℂ (dft u k)) j = (N : ℂ) * starRingEnd ℂ (u j) := by
    intro u j
    have hinv := idft_dft hN u j
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hconj := congrArg (starRingEnd ℂ) hinv
    unfold idft at hconj
    rw [map_mul, map_inv₀, map_natCast, map_sum] at hconj
    have hdft_eq : dft (fun k => starRingEnd ℂ (dft u k)) j =
        ∑ k : Fin N, starRingEnd ℂ (dft u k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ))) := by
      unfold dft
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, dftChar_conj]
      congr 2
      ring
    rw [hdft_eq]
    calc
      ∑ k : Fin N, starRingEnd ℂ (dft u k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ)))
        = (N : ℂ) * ((N : ℂ)⁻¹ *
            ∑ k : Fin N, starRingEnd ℂ (dft u k * dftChar N ((j.1 : ℤ) * (k.1 : ℤ)))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
      _ = (N : ℂ) * starRingEnd ℂ (u j) := by rw [hconj]
  have hcond' : 2 * W.card * T.card < N := by linarith
  have hF_supp : ∀ k : Fin N, k ∉ W → F k = 0 := fun k hk => by simp [F, hx_band k hk]
  have hobs' : ∀ j : Fin N, j ∉ T → dft FHat j = dft F j := by
    intro j hj
    rw [hdft_conj xHat j, hdft_conj x j, hobs j hj]
  have hne' : FHat ≠ F := by
    intro heq
    apply hne
    funext j
    have h1 := hdft_conj xHat j
    have h2 := hdft_conj x j
    have h3 : dft FHat j = dft F j := by rw [heq]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hstar : starRingEnd ℂ (xHat j) = starRingEnd ℂ (x j) :=
      mul_left_cancel₀ hNne (by rw [← h1, ← h2, h3])
    exact star_injective hstar
  have hlt := donohoStark89_l1_missing_band_exact_recovery hN W T hcond' F FHat hF_supp hobs' hne'
  have hl1_eq : ∀ u : Fin N → ℂ, cVecL1 (fun k => starRingEnd ℂ (dft u k)) = cVecL1 (dft u) := by
    intro u
    unfold cVecL1
    refine Finset.sum_congr rfl fun k _ => Complex.norm_conj (dft u k)
  simpa [F, FHat, hl1_eq] using hlt

end DeterministicL1Recovery

/-! ## Section 4: Sharpness Counterexamples (`ℤ/9ℤ` Picket Fence & `ℤ/4ℤ` Equality Boundary) -/

section SharpnessCounterexamples

/-- The `ℤ/9ℤ` Dirac comb (picket fence) `P = δ₀ + δ₃ + δ₆`. -/
def picketFence9 : Fin 9 → ℂ :=
  fun j => if j.1 % 3 = 0 then 1 else 0

/-- Support subset `{0, 3, 6} ⊆ Fin 9`. -/
def combSet9 : Finset (Fin 9) := {0, 3, 6}

/-- Time support `{0, 3} ⊆ Fin 9` of size `2` (`|T|·|W| = 6 < 9 < 12 = 2|T||W|`). -/
def twoPointSet9 : Finset (Fin 9) := {0, 3}

/-- Exact DFT of the `ℤ/9ℤ` picket fence: `(dft picketFence9)(k) = 3` for `k ∈ {0, 3, 6}`, and
`0` for all `k ∉ {0, 3, 6}`. -/
theorem dft_picketFence9 (k : Fin 9) :
    dft picketFence9 k = if k ∈ combSet9 then 3 else 0 := by
  have hsum : dft picketFence9 k =
      ∑ r : Fin 3, dftChar 3 (-(k.1 : ℤ) * (r.1 : ℤ)) := by
    unfold dft picketFence9
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.zero_mod, Nat.one_mod,
      Nat.reduceMod, Nat.reduceAdd, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add,
      show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide]
    have h0 : dftChar 9 (-((0 : ℤ) * (k.1 : ℤ))) = dftChar 3 (-(k.1 : ℤ) * (0 : ℤ)) := by
      simp [dftChar_zero]
    have h3 : dftChar 9 (-((3 : ℤ) * (k.1 : ℤ))) = dftChar 3 (-(k.1 : ℤ) * (1 : ℤ)) := by
      unfold dftChar; congr 1; push_cast; ring
    have h6 : dftChar 9 (-((6 : ℤ) * (k.1 : ℤ))) = dftChar 3 (-(k.1 : ℤ) * (2 : ℤ)) := by
      unfold dftChar; congr 1; push_cast; ring
    simp only [Fin.val_one, Fin.val_two, Fin.isValue, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one]
    rw [h0, h3, h6, add_assoc]
  rw [hsum, dftChar_sum_orthog (by decide : 0 < 3) (-(k.1 : ℤ))]
  have hmem : ((3 : ℤ) ∣ -(k.1 : ℤ)) ↔ k ∈ combSet9 := by
    unfold combSet9
    fin_cases k <;> decide
  simp [hmem]

/-- True `2`-sparse signal `x = δ₀ + δ₃` on `ℤ/9ℤ`. -/
def zmod9TrueSignal : Fin 9 → ℂ :=
  fun j => if j ∈ twoPointSet9 then 1 else 0

/-- Counterfeit `1`-sparse signal `x' = -δ₆ = x - P` on `ℤ/9ℤ`. -/
def zmod9CounterfeitSignal : Fin 9 → ℂ :=
  fun j => if j = (6 : Fin 9) then -1 else 0

/-- **Donoho–Stark '89 `ℤ/9ℤ` Picket-Fence Sharpness & Strict `ℓ₁` Failure Counterexample
(`donohoStark89_zmod9_picket_fence_failure`):**
On `N = 9` with missing frequency band `W = {0, 3, 6}` (`|W| = 3`):
1. The picket fence `P = δ₀ + δ₃ + δ₆` saturates the uncertainty bound
   `|supp(P)| · |supp(dft P)| = 3 · 3 = 9`.
2. For `T = {0, 3}` (`|T| = 2`), we have `|T| · |W| = 6 < 9` yet `2 · |T| · |W| = 12 ≥ 9`, and
   `zmod9TrueSignal` (`supp = T`, `‖x‖₁ = 2`) and `zmod9CounterfeitSignal` (`-δ₆`, `‖x'‖₁ = 1`)
   have IDENTICAL Fourier coefficients outside `W` while `‖x'‖₁ = 1 < 2 = ‖x‖₁`!
   Thus `ℓ₁` minimization strictly fails even though `|T| · |W| < N`. -/
theorem donohoStark89_zmod9_picket_fence_failure :
    ((cSupport picketFence9).card = 3 ∧
      (cSupport (dft picketFence9)).card = 3 ∧
      (cSupport picketFence9).card * (cSupport (dft picketFence9)).card = 9) ∧
    (twoPointSet9.card = 2 ∧ combSet9.card = 3 ∧
      twoPointSet9.card * combSet9.card < 9 ∧
      9 ≤ 2 * twoPointSet9.card * combSet9.card ∧
      (∀ j : Fin 9, j ∉ twoPointSet9 → zmod9TrueSignal j = 0) ∧
      (∀ k : Fin 9, k ∉ combSet9 → dft zmod9CounterfeitSignal k = dft zmod9TrueSignal k) ∧
      zmod9CounterfeitSignal ≠ zmod9TrueSignal ∧
      cVecL1 zmod9CounterfeitSignal = 1 ∧
      cVecL1 zmod9TrueSignal = 2 ∧
      cVecL1 zmod9CounterfeitSignal < cVecL1 zmod9TrueSignal) := by
  have hsuppP : cSupport picketFence9 = combSet9 := by
    ext j
    fin_cases j <;> simp [cSupport, picketFence9, combSet9]
  have hsuppDP : cSupport (dft picketFence9) = combSet9 := by
    ext k
    fin_cases k <;> simp [cSupport, dft_picketFence9, combSet9]
  have hcardW : combSet9.card = 3 := by decide
  have hcardT : twoPointSet9.card = 2 := by decide
  have hdiff : ∀ j : Fin 9, zmod9CounterfeitSignal j - zmod9TrueSignal j = -picketFence9 j := by
    intro j
    unfold zmod9CounterfeitSignal zmod9TrueSignal picketFence9 twoPointSet9
    fin_cases j <;> simp
  have hobs : ∀ k : Fin 9, k ∉ combSet9 →
      dft zmod9CounterfeitSignal k = dft zmod9TrueSignal k := by
    intro k hk
    have hd : dft zmod9CounterfeitSignal k - dft zmod9TrueSignal k = 0 := by
      rw [← dft_sub]
      have hfn : (fun j => zmod9CounterfeitSignal j - zmod9TrueSignal j) =
          fun j => -picketFence9 j := funext hdiff
      rw [hfn]
      have hneg : dft (fun j => -picketFence9 j) k = -dft picketFence9 k := by
        unfold dft
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg, dft_picketFence9]
      simp [hk]
    exact sub_eq_zero.mp hd
  have hne : zmod9CounterfeitSignal ≠ zmod9TrueSignal := by
    intro h
    have h0 := congrFun h (0 : Fin 9)
    simp [zmod9CounterfeitSignal, zmod9TrueSignal, twoPointSet9] at h0
  have hl1_c : cVecL1 zmod9CounterfeitSignal = 1 := by
    unfold cVecL1 zmod9CounterfeitSignal
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hl1_t : cVecL1 zmod9TrueSignal = 2 := by
    unfold cVecL1 zmod9TrueSignal twoPointSet9
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  refine ⟨⟨by rw [hsuppP, hcardW], by rw [hsuppDP, hcardW], by rw [hsuppP, hsuppDP, hcardW]⟩,
    hcardT, hcardW, by rw [hcardT, hcardW]; decide, by rw [hcardT, hcardW]; decide,
    fun j hj => by simp [zmod9TrueSignal, hj],
    hobs, hne, hl1_c, hl1_t, by linarith⟩

/-- **Exact Equality Boundary on `ℤ/4ℤ` (`donohoStark89_zmod4_equality_boundary`):**
At `N = 4`, `T = {0}` (`|T| = 1`), `W = {0, 2}` (`|W| = 2`), we have `2 · |T| · |W| = 4 = N`.
The signals `x = δ₀` and `x' = -δ₂` agree on every observed frequency `k ∉ W` (`k ∈ {1, 3}`)
and tie in `ℓ₁` norm (`‖x'‖₁ = ‖x‖₁ = 1`), showing `<` in `2 |T| |W| < N` cannot be relaxed to `≤`. -/
theorem donohoStark89_zmod4_equality_boundary :
    let T : Finset (Fin 4) := {0}
    let W : Finset (Fin 4) := {0, 2}
    let x : Fin 4 → ℂ := fun j => if j = 0 then 1 else 0
    let x' : Fin 4 → ℂ := fun j => if j = 2 then -1 else 0
    2 * T.card * W.card = 4 ∧
    (∀ j : Fin 4, j ∉ T → x j = 0) ∧
    (∀ k : Fin 4, k ∉ W → dft x' k = dft x k) ∧
    x' ≠ x ∧
    cVecL1 x' = cVecL1 x := by
  intro T W x x'
  refine ⟨by decide, fun j hj => by simp [x, T] at hj ⊢; exact hj, ?_, ?_, ?_⟩
  · intro k hk
    have hk13 : k = 1 ∨ k = 3 := by
      unfold W at hk
      fin_cases k <;> simp at hk ⊢
    have hdiff : dft x' k - dft x k = -(dftChar 4 0 + dftChar 4 (-2 * (k.1 : ℤ))) := by
      rw [← dft_sub]
      unfold dft x x'
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, ↓reduceIte]
      have hne1 : (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 0 := by decide
      have hne3 : (3 : Fin 4) ≠ 2 ∧ (3 : Fin 4) ≠ 0 := by decide
      have hne02 : (0 : Fin 4) ≠ 2 ∧ (2 : Fin 4) ≠ 0 := by decide
      simp [hne1.1, hne1.2, hne3.1, hne3.2, hne02.1, hne02.2]
      ring
    have hchar_neg1 : dftChar 4 (-2 * (k.1 : ℤ)) = -1 := by
      rcases hk13 with rfl | rfl
      · unfold dftChar
        have harg : (2 * (Real.pi : ℂ) * Complex.I * ((-2 * (((1 : Fin 4).1 : ℤ)) : ℤ) : ℂ) /
            ((4 : ℕ) : ℂ)) = -(Real.pi * Complex.I) := by
          simp only [Fin.val_one, Fin.isValue]
          push_cast
          ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      · unfold dftChar
        have harg : (2 * (Real.pi : ℂ) * Complex.I * ((-2 * (((3 : Fin 4).1 : ℤ)) : ℤ) : ℂ) /
            ((4 : ℕ) : ℂ)) = -(3 * (Real.pi * Complex.I)) := by
          have h3 : ((3 : Fin 4).1 : ℕ) = 3 := rfl
          rw [h3]
          push_cast
          ring
        rw [harg, Complex.exp_neg, show 3 * (Real.pi * Complex.I) =
            (Real.pi * Complex.I) + (Real.pi * Complex.I) + (Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
        norm_num
    have hz : dft x' k - dft x k = 0 := by
      rw [hdiff, dftChar_zero, hchar_neg1]
      ring
    exact sub_eq_zero.mp hz
  · intro h
    have h0 := congrFun h 0
    simp [x, x'] at h0
  · unfold cVecL1 x x'
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num

end SharpnessCounterexamples

/-! ## Section 5: Live Fence & Bridge with `ALMTStatisticalDimensionPhaseTheorem` (`rip2_implies_nsp`) -/

section ALMTFenceBridge

/-- Real-valued missing-band Fourier measurement operator `(Fin N → ℝ) →ₗ[ℝ] (Fin (2 * N) → ℝ)`
recording the real part of `dft x k` in coordinate `k` and the imaginary part in coordinate `N + k`
for every observed frequency `k ∉ W` (and `0` for missing frequencies `k ∈ W`). -/
noncomputable def realObservedDFT (N : ℕ) (W : Finset (Fin N)) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin (2 * N) → ℝ) where
  toFun x i :=
    if h1 : i.1 < N then
      let k : Fin N := ⟨i.1, h1⟩
      if k ∈ W then 0 else (dft (fun j => (x j : ℂ)) k).re
    else
      let k : Fin N := ⟨i.1 - N, by omega⟩
      if k ∈ W then 0 else (dft (fun j => (x j : ℂ)) k).im
  map_add' x y := by
    funext i
    dsimp only [Pi.add_apply]
    split_ifs with h1 hW hW'
    · ring
    · have hadd : dft (fun j => ((x j + y j : ℝ) : ℂ)) ⟨i.1, h1⟩ =
          dft (fun j => (x j : ℂ)) ⟨i.1, h1⟩ + dft (fun j => (y j : ℂ)) ⟨i.1, h1⟩ := by
        simpa [Complex.ofReal_add] using
          dft_add (fun j => (x j : ℂ)) (fun j => (y j : ℂ)) ⟨i.1, h1⟩
      rw [hadd, Complex.add_re]
    · ring
    · have hadd : dft (fun j => ((x j + y j : ℝ) : ℂ)) ⟨i.1 - N, by omega⟩ =
          dft (fun j => (x j : ℂ)) ⟨i.1 - N, by omega⟩ +
          dft (fun j => (y j : ℂ)) ⟨i.1 - N, by omega⟩ := by
        simpa [Complex.ofReal_add] using
          dft_add (fun j => (x j : ℂ)) (fun j => (y j : ℂ)) ⟨i.1 - N, by omega⟩
      rw [hadd, Complex.add_im]
  map_smul' c x := by
    funext i
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hdft_smul : ∀ k : Fin N,
        dft (fun j => ((c * x j : ℝ) : ℂ)) k = (c : ℂ) * dft (fun j => (x j : ℂ)) k := by
      intro k
      unfold dft
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    split_ifs with h1 hW hW'
    · ring
    · rw [hdft_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    · ring
    · rw [hdft_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Kernel characterization of `realObservedDFT`: `realObservedDFT N W v = 0` iff the DFT of `v`
vanishes on every observed frequency `k ∉ W`. -/
theorem realObservedDFT_eq_zero_iff {N : ℕ} (W : Finset (Fin N)) (v : Fin N → ℝ) :
    realObservedDFT N W v = 0 ↔ ∀ k : Fin N, k ∉ W → dft (fun j => (v j : ℂ)) k = 0 := by
  constructor
  · intro hv k hk
    have hre_at := congrFun hv ⟨k.1, by omega⟩
    have him_at := congrFun hv ⟨N + k.1, by omega⟩
    simp only [realObservedDFT, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hre_at him_at
    have h1 : k.1 < N := k.2
    have h2 : ¬ (N + k.1 < N) := by omega
    simp only [h1, ↓reduceDIte, hk, ↓reduceIte] at hre_at
    have hsub : (⟨N + k.1 - N, by omega⟩ : Fin N) = k := Fin.ext (Nat.add_sub_cancel_left N k.1)
    simp only [h2, ↓reduceDIte, hsub, hk, ↓reduceIte] at him_at
    exact Complex.ext hre_at him_at
  · intro hv
    funext i
    simp only [realObservedDFT, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h1 hW hW'
    · rfl
    · rw [hv ⟨i.1, h1⟩ hW, Complex.zero_re]
    · rfl
    · rw [hv ⟨i.1 - N, by omega⟩ hW', Complex.zero_im]

/-- **Deterministic Fourier NSP Theorem Bridging `ALMTStatisticalDimensionPhaseTheorem`
(`donohoStark89_almt_nsp_bridge`):**
Whenever `2 · s · |W| < N`, the deterministic real missing-band Fourier operator
`realObservedDFT N W` satisfies `ALMTStatisticalDimensionPhaseTheorem.HasNullSpaceProp` of order
`s` with constant `ρ = (s · |W|) / (N - s · |W|) < 1`, WITHOUT requiring random matrices or
`HasRIP2` (`rip2_implies_nsp`). Consequently, both uniform `ℓ₁` recovery and stable `ℓ₁`
approximation error follow immediately from `ALMTStatisticalDimensionPhaseTheorem`. -/
theorem donohoStark89_almt_nsp_bridge {N s : ℕ} (hN : 0 < N)
    (W : Finset (Fin N)) (hcond : 2 * s * W.card < N) :
    let ρ : ℝ := ((s * W.card : ℕ) : ℝ) / ((N - s * W.card : ℕ) : ℝ)
    PNP.ALMTStatisticalDimensionPhaseTheorem.HasNullSpaceProp (realObservedDFT N W) s ρ ∧
    (∀ x₀ : Fin N → ℝ, PNP.ALMTStatisticalDimensionPhaseTheorem.IsSparse s x₀ →
      PNP.ALMTStatisticalDimensionPhaseTheorem.IsUniqueL1Minimizer (realObservedDFT N W) x₀) ∧
    (∀ {x xHat : Fin N → ℝ},
      realObservedDFT N W xHat = realObservedDFT N W x →
      PNP.ALMTStatisticalDimensionPhaseTheorem.vecL1 xHat ≤
        PNP.ALMTStatisticalDimensionPhaseTheorem.vecL1 x →
      ∀ S : Finset (Fin N), S.card ≤ s →
        PNP.ALMTStatisticalDimensionPhaseTheorem.vecL1 (xHat - x) ≤
          (2 * (1 + ρ) / (1 - ρ)) * ∑ i ∈ Sᶜ, |x i|) := by
  intro ρ
  have h2sW : 2 * (s * W.card) < N := by rw [← mul_assoc]; exact hcond
  have hsW_lt : s * W.card < N := by omega
  have hden_pos : (0 : ℝ) < ((N - s * W.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hsW_lt)
  have hρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hρ1 : ρ < 1 := by
    rw [div_lt_one hden_pos]
    have hnat : s * W.card < N - s * W.card := by omega
    exact_mod_cast hnat
  have hNSP : PNP.ALMTStatisticalDimensionPhaseTheorem.HasNullSpaceProp
      (realObservedDFT N W) s ρ := by
    refine ⟨hρ0, hρ1, fun v hvKer S hScard => ?_⟩
    have hband := (realObservedDFT_eq_zero_iff W v).mp hvKer
    have hcondS : 2 * S.card * W.card < N := by nlinarith
    obtain ⟨_, _, hS_nsp⟩ := donohoStark89_l1_nsp hN S W hcondS (fun j => (v j : ℂ)) hband
    have hmono : ((S.card * W.card : ℕ) : ℝ) / ((N - S.card * W.card : ℕ) : ℝ) ≤ ρ := by
      unfold ρ
      have hSW_le : S.card * W.card ≤ s * W.card := Nat.mul_le_mul_right W.card hScard
      have hSW_lt : S.card * W.card < N := lt_of_le_of_lt hSW_le hsW_lt
      have hdenS_pos : (0 : ℝ) < ((N - S.card * W.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSW_lt)
      rw [div_le_div_iff₀ hdenS_pos hden_pos]
      have hnat : (S.card * W.card) * (N - s * W.card) ≤
          (s * W.card) * (N - S.card * W.card) := by
        have h1 : N - s * W.card ≤ N - S.card * W.card := Nat.sub_le_sub_left hSW_le N
        exact Nat.mul_le_mul hSW_le h1
      exact_mod_cast hnat
    have hnorm_eq : ∀ T : Finset (Fin N), (∑ i ∈ T, ‖(v i : ℂ)‖) = ∑ i ∈ T, |v i| := fun T =>
      Finset.sum_congr rfl fun i _ => Complex.norm_real (v i)
    rw [hnorm_eq S, hnorm_eq Sᶜ] at hS_nsp
    exact hS_nsp.trans (mul_le_mul_of_nonneg_right hmono
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  exact ⟨hNSP,
    PNP.ALMTStatisticalDimensionPhaseTheorem.nsp_implies_uniform_l1_recovery _ hNSP,
    fun hPhi hMin S hS =>
      PNP.ALMTStatisticalDimensionPhaseTheorem.nsp_stable_l1_error _ hNSP hPhi hMin S hS⟩

/-- **Explicit Fence Contrasting Donoho–Stark '89 vs. `ALMTStatisticalDimensionPhaseTheorem.rip2_implies_nsp`
(`donohoStark89_vs_almt_rip2_fence`):**
Pairs the deterministic Fourier missing-band NSP criterion `2 s |W| < N` alongside the
`ALMT` `RIP-2` criterion `δ_{2s} < 1/3` (`rip2_implies_nsp`), demonstrating two strictly distinct
sufficient paths to `HasNullSpaceProp` and exact `ℓ₁` recovery. -/
theorem donohoStark89_vs_almt_rip2_fence :
    (∀ {N s : ℕ}, 0 < N → ∀ W : Finset (Fin N), 2 * s * W.card < N →
      PNP.ALMTStatisticalDimensionPhaseTheorem.HasNullSpaceProp (realObservedDFT N W) s
        (((s * W.card : ℕ) : ℝ) / ((N - s * W.card : ℕ) : ℝ))) ∧
    (∀ {N m s : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ : ℝ},
      PNP.ALMTStatisticalDimensionPhaseTheorem.HasRIP2 Φ (2 * s) δ → δ < 1 / 3 →
      PNP.ALMTStatisticalDimensionPhaseTheorem.HasNullSpaceProp Φ s (δ / (1 - 2 * δ))) ∧
    (cVecL1 zmod9CounterfeitSignal < cVecL1 zmod9TrueSignal) :=
  ⟨fun hN W hcond => (donohoStark89_almt_nsp_bridge hN W hcond).1,
   fun {_ _ _} Φ {_} hRIP hδ => PNP.ALMTStatisticalDimensionPhaseTheorem.rip2_implies_nsp Φ hRIP hδ,
   donohoStark89_zmod9_picket_fence_failure.2.2.2.2.2.2.2.2.2.2⟩

end ALMTFenceBridge

end PNP.DonohoStarkMissingBandL1RecoveryCore
