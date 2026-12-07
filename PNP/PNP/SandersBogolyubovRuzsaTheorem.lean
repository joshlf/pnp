/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CrootSisaskAlmostPeriodCore
import PNP.HHLXORProtocolToPDTReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sanders' `O(log⁴(1/α))` Bogolyubov–Ruzsa Theorem in `𝔽₂^n`

This module proves Tom Sanders' quasi-polynomial Bogolyubov–Ruzsa theorem over `𝔽₂^n`
(*Anal. PDE* 5(3):627–655, 2012, `doi:10.2140/apde.2012.5.627`) from Croot–Sisask `L^{2m}`
almost-periodicity (`PNP.CrootSisaskAlmostPeriodCore`) and Chang's spectral lemma
(`PNP.HHLAffineSubspaceFourierCore.changs_lemma`), **directly discharging** the open
parameterized specification `PNP.HHLXORProtocolToPDTReduction.SandersBogolyubovSpec`:

1. **Unified Asymmetric Correlation Subspace Theorem (`sanders_asymmetric_correlation_subspace`):**
   - For any sets `M, A, B : Assignment n → Bool` with `A + B ⊆ M` and positive densities
     `α = 1_Â(0) > 0`, `β = 1_B̂(0) > 0`, constructs a linear subspace `V : LinearSubspace n`
     of codimension at most `sandersConst * (ln(1/α) + 1)^3 * (ln(1/β) + 1)` such that for every
     `v ∈ V`, `⟨T_v (1_M * μ_B), μ_A⟩ ≥ 3 / 4`.
   - Uses `m = ⌊ln(1/α)⌋ + 1`, `r = m + 5`, `k = 27648 * m * r^2`, Croot–Sisask almost-periods
     `T` of density `τ ≥ (1/2) β^{k+1}`, `L^{2m}` Jensen approximation `|Q₁(v) - Q₂(v)| ≤ 1/12`,
     and Fourier truncation on `V = Spec_{1/2}(μ_T)^⊥` via `changs_lemma`.
2. **Direct Discharge of `SandersBogolyubovSpec` (`sanders_bogolyubov_spec_holds`):**
   - Instantiating `B = A` and `M = A + A` proves that every `v ∈ V` satisfies
     `⟨T_v (1_{2A} * μ_A), μ_A⟩ ≥ 3/4 > 0`, hence `v ∈ 2A + 2A`, with
     `codim V ≤ sandersConst * (ln(1/α) + 1)^4`.
   - Directly proves `sanders_bogolyubov_spec_holds : SandersBogolyubovSpec sandersConst`,
     exponentially improving `HHLAffineSubspaceFourierCore.bogolyubov_subspace_chang` (`O(1/α)`).
3. **Asymmetric Dense-Coset Extraction (`sanders_dense_coset_of_sumset_subset`):**
   - Averaging `⟨T_v (1_M * μ_B), μ_A⟩ ≥ 3/4` over `v ∈ V` extracts an affine shift `a₀` such
     that `Pr_{v ∈ V}[M(a₀ ⊕ v) = true] ≥ 3/4`, serving as the additive-combinatorial engine for
     Hatami–Hosseini–Lovett monochromatic subspace extraction.

## References & Prior Formalization Credit

- Tom Sanders (2012), *On the Bogolyubov–Ruzsa lemma*, *Anal. PDE* 5(3):627–655,
  `doi:10.2140/apde.2012.5.627`.
- Ernie Croot and Olof Sisask (2010), *A Probabilistic Technique for Finding Almost-Periods of
  Convolutions*, *Geom. Funct. Anal.* 20(6):1367–1396, `doi:10.1007/s00039-010-0101-8`.
- Mei-Chu Chang (2002), *A polynomial bound in Freiman's theorem*, *Duke Math. J.*
  113(3):399–419, `doi:10.1215/S0012-7094-02-11331-3`.
- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2018), *Structure of Protocols for XOR
  Functions*, *SIAM J. Comput.* 47(1):208–217, `doi:10.1137/17m1136869`.
- Prior Lean 4 work credited: https://github.com/google-deepmind/formal-papers
  (`CrootSisask.lean` and `FreimanRuzsa.lean`) and https://github.com/facebookresearch/atlas-lean
  (`Freiman.lean` over `ZMod N`). Here we directly discharge the live open specification
  `PNP.HHLXORProtocolToPDTReduction.SandersBogolyubovSpec` over `Assignment n`.
-/

namespace PNP.SandersBogolyubovRuzsaTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left
    vecXor_zero_right sum_xor_shift walshCharF walshCharF_zero_left walshCharF_zero_right
    fourierCoeff fourier_inversion parseval_identity boolZeroOne conv fourierCoeff_conv
    card_assignment)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim orthComp subspaceDim_orthComp orthComp_orthComp
    subspaceEmbed vecZMod_subspaceEmbed_mem restrictFn fourierCoeff_boolZeroOne_zero_bounds
    changs_lemma)
open PNP.HHLXORProtocolToPDTReduction (SandersBogolyubovSpec)
open PNP.CrootSisaskAlmostPeriodCore
  (avgMoment2m translateFn supportFinset normInd convUniform iterConvUniform sumsetBool
    sumsetBool_eq_true fourierCoeff_boolZeroOne_zero_eq_card supportFinset_nonempty_iff
    avgMoment2m_nonneg avgMoment2m_translate convUniform_eq_conv_normInd avg_pow_two_mul_le
    croot_sisask_almost_periods avgMoment2m_iterConvUniform_sub_le)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Explicit constant `C_S = 7962640` in Sanders' `O(log⁴(1/α))` Bogolyubov–Ruzsa theorem. -/
def sandersConst : Nat := 7962640

/-! ## Section 1: Fourier Coefficients of Normalized Indicators & Iterated Convolutions -/

/-- Fourier coefficient of the normalized indicator `μ_T` equals `1_T̂(S) / 1_T̂(0)`. -/
theorem fourierCoeff_normInd {n : Nat} (T : Assignment n → Bool)
    (hT : (supportFinset T).Nonempty) (S : Assignment n) :
    fourierCoeff ℝ (normInd T) S =
      fourierCoeff ℝ (boolZeroOne ℝ T) S / fourierCoeff ℝ (boolZeroOne ℝ T) (vecZero n) := by
  rw [fourierCoeff_boolZeroOne_zero_eq_card]
  dsimp only [fourierCoeff, normInd, boolZeroOne]
  have hcard : ((supportFinset T).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ x : Assignment n,
      (if T x = true then (2 ^ n : ℝ) / ((supportFinset T).card : ℝ) else 0) * walshCharF ℝ S x =
      ((2 ^ n : ℝ) / ((supportFinset T).card : ℝ)) *
        ((if T x = true then (1 : ℝ) else 0) * walshCharF ℝ S x) := by
    intro x; by_cases h : T x = true <;> simp [h]
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hcard, h2n]

/-- Fourier coefficient of `iterConvUniform g T r` equals `ĝ(S) * (μ_T̂(S))^r`. -/
theorem fourierCoeff_iterConvUniform {n : Nat} (g : Assignment n → ℝ)
    (T : Assignment n → Bool) (hT : (supportFinset T).Nonempty) (S : Assignment n) :
    ∀ r : Nat, fourierCoeff ℝ (iterConvUniform g T r) S =
      fourierCoeff ℝ g S * fourierCoeff ℝ (normInd T) S ^ r
  | 0 => by simp [iterConvUniform]
  | r + 1 => by
      have hconv_eq : iterConvUniform g T (r + 1) =
          conv ℝ (iterConvUniform g T r) (normInd T) := by
        funext x
        exact convUniform_eq_conv_normInd (iterConvUniform g T r) T hT x
      rw [hconv_eq, fourierCoeff_conv, fourierCoeff_iterConvUniform g T hT S r, pow_succ]
      ring

/-- `L²` energy of `normInd A` equals `1 / α` where `α = 1_Â(0) > 0`. -/
theorem parseval_normInd {n : Nat} (A : Assignment n → Bool)
    (hA : (supportFinset A).Nonempty) :
    ∑ S : Assignment n, fourierCoeff ℝ (normInd A) S ^ 2 =
      1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [parseval_identity h2, fourierCoeff_boolZeroOne_zero_eq_card]
  have hcard : ((supportFinset A).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ x : Assignment n,
      normInd A x ^ 2 =
        if A x = true then ((2 ^ n : ℝ) / ((supportFinset A).card : ℝ)) ^ 2 else 0 := by
    intro x; dsimp only [normInd]; by_cases h : A x = true <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (2 ^ n : ℝ)⁻¹ * (((supportFinset A).card : ℝ) *
      ((2 ^ n : ℝ) / ((supportFinset A).card : ℝ)) ^ 2) = _
  field_simp [hcard, h2n]

/-- Pointwise `[0, 1]` bounds on `convUniform (boolZeroOne ℝ M) B`. -/
theorem convUniform_boolZeroOne_bounds {n : Nat} (M B : Assignment n → Bool)
    (hB : (supportFinset B).Nonempty) (x : Assignment n) :
    0 ≤ convUniform (boolZeroOne ℝ M) B x ∧ convUniform (boolZeroOne ℝ M) B x ≤ 1 := by
  have hcard : (0 : ℝ) < ((supportFinset B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  dsimp only [convUniform, boolZeroOne]
  constructor
  · refine mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun b _ => ?_)
    cases M (vecXor x b) <;> norm_num
  · have hle : ∑ b ∈ supportFinset B, (if M (vecXor x b) = true then (1 : ℝ) else 0) ≤
        ∑ _b ∈ supportFinset B, (1 : ℝ) :=
      Finset.sum_le_sum fun b _ => by cases M (vecXor x b) <;> norm_num
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    calc
      ((supportFinset B).card : ℝ)⁻¹ *
          ∑ b ∈ supportFinset B, (if M (vecXor x b) = true then (1 : ℝ) else 0)
          ≤ ((supportFinset B).card : ℝ)⁻¹ * ((supportFinset B).card : ℝ) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard.le)
      _ = 1 := inv_mul_cancel₀ hcard.ne'

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-! ## Section 2: Unified Asymmetric Sanders–Croot–Sisask Correlation Subspace Theorem -/

/-- **Unified Sanders–Croot–Sisask Asymmetric Correlation Subspace Theorem:**
Let `M, A, B : Assignment n → Bool` satisfy `A + B ⊆ M` with positive densities `α = 1_Â(0) > 0`
and `β = 1_B̂(0) > 0`. Then there exists a linear subspace `V : LinearSubspace n` such that:
1. `(subspaceCodim V : ℝ) ≤ sandersConst * (Real.log (1 / α) + 1)^3 * (Real.log (1 / β) + 1)`;
2. For every `v ∈ V`,
   `(3 / 4 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ * ∑ x, convUniform (boolZeroOne ℝ M) B (vecXor x v) * normInd A x`. -/
theorem sanders_asymmetric_correlation_subspace {n : Nat}
    (M A B : Assignment n → Bool)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (hβ : 0 < fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n))
    (hsub : ∀ a b : Assignment n, A a = true → B b = true → M (vecXor a b) = true) :
    ∃ V : LinearSubspace n,
      (subspaceCodim V : ℝ) ≤
        (sandersConst : ℝ) *
          (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) ^ 3 *
          (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n)) + 1) ∧
      ∀ v : Assignment n, vecZMod v ∈ V →
        (3 / 4 : ℝ) ≤
          (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
            convUniform (boolZeroOne ℝ M) B (vecXor x v) * normInd A x := by
  classical
  let α := fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)
  let β := fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n)
  have hA : (supportFinset A).Nonempty := (supportFinset_nonempty_iff A).mpr hα
  have hB : (supportFinset B).Nonempty := (supportFinset_nonempty_iff B).mpr hβ
  have hα_le : α ≤ 1 := (fourierCoeff_boolZeroOne_zero_bounds A).2
  have hβ_le : β ≤ 1 := (fourierCoeff_boolZeroOne_zero_bounds B).2
  have hlogα_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα_le)
  have hlogβ_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ_le)
  let Lα : ℝ := Real.log (1 / α) + 1
  let Lβ : ℝ := Real.log (1 / β) + 1
  have hLα_ge1 : 1 ≤ Lα := by dsimp only [Lα]; linarith
  have hLβ_ge1 : 1 ≤ Lβ := by dsimp only [Lβ]; linarith
  -- Choose Croot–Sisask parameters `m`, `r`, `k`
  let m : Nat := Nat.floor (Real.log (1 / α)) + 1
  let r : Nat := m + 5
  let k : Nat := 27648 * m * r ^ 2
  have hm_pos : 1 ≤ m := by omega
  have hr_pos : 1 ≤ r := by omega
  have hk_pos : 1 ≤ k := by
    have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
    dsimp only [k]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hm_pos) hr2
  have hm_ge_log : Real.log (1 / α) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (1 / α))
    dsimp only [m]; push_cast; linarith
  have hm_le_Lα : (m : ℝ) ≤ Lα := by
    have hfl := Nat.floor_le hlogα_nn
    dsimp only [m, Lα]; push_cast; linarith
  have hr_le_6Lα : (r : ℝ) ≤ 6 * Lα := by
    dsimp only [r]; push_cast; linarith
  have hinvα_le_3m : 1 / α ≤ (3 : ℝ) ^ m := by
    have hexp : 1 / α = Real.exp (Real.log (1 / α)) := (Real.exp_log (by positivity)).symm
    rw [hexp]
    calc
      Real.exp (Real.log (1 / α)) ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hm_ge_log
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three m
  have hsqrtα_le_2m : Real.sqrt (1 / α) ≤ (2 : ℝ) ^ m := by
    have hle4 : 1 / α ≤ ((2 : ℝ) ^ m) ^ 2 := by
      have h34 : (3 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h42 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith [hinvα_le_3m, h34, h42]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle4⟩
  -- Apply Croot–Sisask to `f = 1_M`, `B = B`, `S = B`
  let fM : Assignment n → ℝ := boolZeroOne ℝ M
  let g : Assignment n → ℝ := convUniform fM B
  obtain ⟨T, hT, _, hTcard_nat, hTalmost⟩ := croot_sisask_almost_periods fM B B hB hB hk_pos hm_pos
  let τ : ℝ := fourierCoeff ℝ (boolZeroOne ℝ T) (vecZero n)
  have hτ_pos : 0 < τ := (supportFinset_nonempty_iff T).mp hT
  -- Lower bound on density `τ ≥ (1 / 2) * β ^ (k + 1)`
  have hτ_lb : (1 / 2 : ℝ) * β ^ (k + 1) ≤ τ := by
    have hBS_le : (supportFinset (sumsetBool B B)).card ≤ 2 ^ n := by
      calc
        (supportFinset (sumsetBool B B)).card ≤ Fintype.card (Assignment n) := Finset.card_le_univ _
        _ = 2 ^ n := card_assignment n
    have hnat : (supportFinset B).card ^ (k + 1) ≤ 2 * (supportFinset T).card * (2 ^ n) ^ k := by
      have h1 : (supportFinset B).card ^ (k + 1) =
          (supportFinset B).card * (supportFinset B).card ^ k := pow_succ' _ k
      rw [h1]
      exact hTcard_nat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBS_le k))
    have hreal : ((supportFinset B).card : ℝ) ^ (k + 1) ≤
        2 * ((supportFinset T).card : ℝ) * (2 ^ n : ℝ) ^ k := by exact_mod_cast hnat
    have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    dsimp only [τ, β]
    rw [fourierCoeff_boolZeroOne_zero_eq_card T, fourierCoeff_boolZeroOne_zero_eq_card B, div_pow]
    have h2pow : (2 ^ n : ℝ) ^ (k + 1) = (2 ^ n : ℝ) * (2 ^ n : ℝ) ^ k := pow_succ' _ k
    rw [h2pow]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h2n]
    nlinarith [hreal]
  -- Define `Λ = Spec_{1/2}(μ_T)` and `V = (span Λ)^⊥`
  let Λ : Finset (Assignment n) :=
    Finset.univ.filter fun S : Assignment n =>
      (1 / 2 : ℝ) * τ ≤ |fourierCoeff ℝ (boolZeroOne ℝ T) S|
  let W : LinearSubspace n :=
    Submodule.span (ZMod 2) ((Λ.image vecZMod : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))
  let V : LinearSubspace n := orthComp W
  refine ⟨V, ?_, ?_⟩
  -- Part 1: Codimension bound via Chang's Lemma (`codim V ≤ 8 ln(1/τ) ≤ sandersConst * Lα^3 * Lβ`)
  · have hcodim_eq : subspaceCodim V = subspaceDim W := by
      rw [← subspaceDim_orthComp V, orthComp_orthComp W]
    have hchang := changs_lemma T (by norm_num : (0 : ℝ) ≤ 1 / 2) Λ hτ_pos
      (fun S hS => (Finset.mem_filter.mp hS).2)
    have hcod_8 : (subspaceCodim V : ℝ) ≤ 8 * Real.log (1 / τ) := by
      rw [hcodim_eq]
      dsimp only [W]
      linarith
    have hlogτ : Real.log (1 / τ) ≤ Real.log 2 + ((k : ℝ) + 1) * Real.log (1 / β) := by
      have hinv_le : 1 / τ ≤ 2 * (1 / β) ^ (k + 1) := by
        have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) * β ^ (k + 1) := by positivity
        have h1 : 1 / τ ≤ 1 / ((1 / 2 : ℝ) * β ^ (k + 1)) :=
          one_div_le_one_div_of_le hpos1 hτ_lb
        have h2 : 1 / ((1 / 2 : ℝ) * β ^ (k + 1)) = 2 * (1 / β) ^ (k + 1) := by
          rw [one_div_pow]; field_simp [hβ.ne']
        rwa [h2] at h1
      have hlog1 := Real.log_le_log (by positivity) hinv_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
      push_cast at hlog1
      exact hlog1
    have hk_le : (k : ℝ) ≤ 995328 * Lα ^ 3 := by
      dsimp only [k]
      push_cast
      have hr2 : (r : ℝ) ^ 2 ≤ (6 * Lα) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr_le_6Lα 2
      have hm_r2 : (m : ℝ) * (r : ℝ) ^ 2 ≤ Lα * (6 * Lα) ^ 2 :=
        mul_le_mul hm_le_Lα hr2 (by positivity) (by positivity)
      calc
        27648 * (m : ℝ) * (r : ℝ) ^ 2 = 27648 * ((m : ℝ) * (r : ℝ) ^ 2) := by ring
        _ ≤ 27648 * (Lα * (6 * Lα) ^ 2) := mul_le_mul_of_nonneg_left hm_r2 (by norm_num)
        _ = 995328 * Lα ^ 3 := by ring
    have hLα3_ge1 : 1 ≤ Lα ^ 3 := one_le_pow₀ hLα_ge1
    have hprod_ge1 : 1 ≤ Lα ^ 3 * Lβ := by nlinarith
    have hlogβ_le : Real.log (1 / β) ≤ Lβ := by dsimp only [Lβ]; linarith
    have hk1_le : ((k : ℝ) + 1) * Real.log (1 / β) ≤ 995329 * Lα ^ 3 * Lβ := by
      have h1 : (k : ℝ) + 1 ≤ 995329 * Lα ^ 3 := by linarith
      have h2 := mul_le_mul h1 hlogβ_le hlogβ_nn (by positivity)
      linarith
    have hlog_tot : Real.log (1 / τ) ≤ 995330 * Lα ^ 3 * Lβ := by
      linarith [hlogτ, log_two_le_one, hk1_le, hprod_ge1]
    dsimp only [sandersConst]
    push_cast
    linarith [hcod_8, hlog_tot]
  -- Part 2: Lower bound `Q₁(v) ≥ 3/4` for every `v ∈ V`
  · intro v hv
    let gr : Assignment n → ℝ := iterConvUniform g T r
    let Q1 : Assignment n → ℝ := fun w =>
      (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, g (vecXor x w) * normInd A x
    let Q2 : Assignment n → ℝ := fun w =>
      (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, gr (vecXor x w) * normInd A x
    -- Step A: `Q1 0 = 1`
    have hQ1_zero : Q1 (vecZero n) = 1 := by
      dsimp only [Q1]
      have hga : ∀ a : Assignment n, A a = true → g a = 1 := by
        intro a ha
        dsimp only [g, convUniform, fM, boolZeroOne]
        have hall : ∀ b ∈ supportFinset B, (if M (vecXor a b) = true then (1 : ℝ) else 0) = 1 := by
          intro b hb
          simp [hsub a b ha (Finset.mem_filter.mp hb).2]
        rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ((supportFinset B).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr hB).ne'
        exact inv_mul_cancel₀ hcard
      have hterm : ∀ x : Assignment n,
          g (vecXor x (vecZero n)) * normInd A x =
            if A x = true then (2 ^ n : ℝ) / ((supportFinset A).card : ℝ) else 0 := by
        intro x
        rw [vecXor_zero_right]
        dsimp only [normInd]
        by_cases hx : A x = true
        · simp [hx, hga x hx]
        · simp [hx]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change (2 ^ n : ℝ)⁻¹ * (((supportFinset A).card : ℝ) *
          ((2 ^ n : ℝ) / ((supportFinset A).card : ℝ))) = 1
      have hcard : ((supportFinset A).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hA).ne'
      have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp [hcard, h2n]
    -- Step B: `|Q1 w - Q2 w| ≤ 1 / 12` for ALL `w : Assignment n` via `L^{2m}` Jensen
    have hQ12_diff : ∀ w : Assignment n, |Q1 w - Q2 w| ≤ 1 / 12 := by
      intro w
      have hdiff_eq : Q1 w - Q2 w =
          ((supportFinset A).card : ℝ)⁻¹ *
            ∑ a ∈ supportFinset A, (g (vecXor a w) - gr (vecXor a w)) := by
        dsimp only [Q1, Q2, normInd]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ x : Assignment n,
            g (vecXor x w) * (if A x = true then (2 ^ n : ℝ) / ((supportFinset A).card : ℝ) else 0) -
            gr (vecXor x w) * (if A x = true then (2 ^ n : ℝ) / ((supportFinset A).card : ℝ) else 0) =
            if A x = true then ((2 ^ n : ℝ) / ((supportFinset A).card : ℝ)) *
              (g (vecXor x w) - gr (vecXor x w)) else 0 := by
          intro x; by_cases hx : A x = true <;> simp [hx]; ring
        simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
        have hcard : ((supportFinset A).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr hA).ne'
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        change (2 ^ n : ℝ)⁻¹ * (((2 ^ n : ℝ) / ((supportFinset A).card : ℝ)) * _) = _
        field_simp [hcard, h2n]
        rfl
      have hpow_le : (Q1 w - Q2 w) ^ (2 * m) ≤
          (1 / α) * avgMoment2m m (fun x => gr x - g x) := by
        rw [hdiff_eq]
        refine (avg_pow_two_mul_le (supportFinset A) hA m _).trans ?_
        have hcardA_pos : (0 : ℝ) < ((supportFinset A).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hA
        have hsum_le : ∑ a ∈ supportFinset A, (g (vecXor a w) - gr (vecXor a w)) ^ (2 * m) ≤
            ∑ x : Assignment n, (gr (vecXor x w) - g (vecXor x w)) ^ (2 * m) := by
          have hflip : ∀ a : Assignment n,
              (g (vecXor a w) - gr (vecXor a w)) ^ (2 * m) =
              (gr (vecXor a w) - g (vecXor a w)) ^ (2 * m) := by
            intro a
            rw [← neg_sub (gr (vecXor a w)), pow_mul, pow_mul, neg_sq]
          simp_rw [hflip]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
        have hshift := sum_xor_shift w (fun x => (gr x - g x) ^ (2 * m))
        rw [hshift] at hsum_le
        have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcardA_pos.le)
        refine hmul.trans_eq ?_
        dsimp only [α, avgMoment2m]
        rw [fourierCoeff_boolZeroOne_zero_eq_card A]
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [hcardA_pos.ne', h2n]
      have hmom_fM : avgMoment2m m fM ≤ 1 := by
        dsimp only [avgMoment2m, fM, boolZeroOne]
        have hle : ∑ x : Assignment n, (if M x = true then (1 : ℝ) else 0) ^ (2 * m) ≤
            ∑ _x : Assignment n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          cases M x
          · simp [zero_pow (by omega : 2 * m ≠ 0)]
          · simp
        rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one] at hle
        push_cast at hle
        calc
          (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, (if M x = true then (1 : ℝ) else 0) ^ (2 * m)
              ≤ (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      have hmom_gr : avgMoment2m m (fun x => gr x - g x) ≤
          2 * ((1 / 864 : ℝ) ^ m) := by
        have hiter := avgMoment2m_iterConvUniform_sub_le g T hT
          (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m fM)
          (mul_nonneg (by positivity) (avgMoment2m_nonneg m fM))
          hTalmost r hr_pos
        refine hiter.trans ?_
        have h1 : (r : ℝ) ^ (2 * m) * (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * avgMoment2m m fM) ≤
            (r : ℝ) ^ (2 * m) * (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom_fM (by positivity)) (by positivity)
        refine h1.trans_eq ?_
        have hk_eq : (k : ℝ) = 27648 * (m : ℝ) * (r : ℝ) ^ 2 := by dsimp only [k]; push_cast; rfl
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have hratio : (r : ℝ) ^ 2 * (32 * (m : ℝ) / (k : ℝ)) = 1 / 864 := by
          rw [hk_eq]; field_simp [hm_ne, hr_ne]; norm_num
        calc
          (r : ℝ) ^ (2 * m) * (2 * (32 * (m : ℝ) / (k : ℝ)) ^ m * 1)
              = 2 * (((r : ℝ) ^ 2) ^ m * (32 * (m : ℝ) / (k : ℝ)) ^ m) := by rw [pow_mul]; ring
          _ = 2 * (((r : ℝ) ^ 2 * (32 * (m : ℝ) / (k : ℝ))) ^ m) := by rw [mul_pow]
          _ = 2 * ((1 / 864 : ℝ) ^ m) := by rw [hratio]
      have hpow12 : (Q1 w - Q2 w) ^ (2 * m) ≤ (1 / 12 : ℝ) ^ (2 * m) := by
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_pos
          simpa using this
        have h6 : (1 / α) * 2 ≤ (6 : ℝ) ^ m := by
          calc
            (1 / α) * 2 ≤ (3 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul hinvα_le_3m h2le (by norm_num) (by positivity)
            _ = (6 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        calc
          (Q1 w - Q2 w) ^ (2 * m)
              ≤ (1 / α) * avgMoment2m m (fun x => gr x - g x) := hpow_le
          _ ≤ (1 / α) * (2 * (1 / 864 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hmom_gr (by positivity)
          _ = ((1 / α) * 2) * (1 / 864 : ℝ) ^ m := by ring
          _ ≤ (6 : ℝ) ^ m * (1 / 864 : ℝ) ^ m := mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = (6 * (1 / 864 : ℝ)) ^ m := (mul_pow _ _ m).symm
          _ = ((1 / 12 : ℝ) ^ 2) ^ m := by norm_num
          _ = (1 / 12 : ℝ) ^ (2 * m) := (pow_mul _ 2 m).symm
      have habs_pow : |Q1 w - Q2 w| ^ (2 * m) ≤ (1 / 12 : ℝ) ^ (2 * m) := by
        rwa [pow_mul, sq_abs, ← pow_mul]
      by_contra hgt
      push Not at hgt
      have hlt : (1 / 12 : ℝ) ^ (2 * m) < |Q1 w - Q2 w| ^ (2 * m) :=
        pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      linarith
    -- Step C: `|Q2 0 - Q2 v| ≤ 1 / 12` via Fourier inversion + Cauchy–Schwarz + Parseval
    have hQ2_fourier : ∀ w : Assignment n,
        Q2 w = ∑ S : Assignment n,
          fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A) S *
            fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S w := by
      intro w
      have hconv_eq : Q2 w = conv ℝ (normInd A) gr w := by
        dsimp only [Q2, conv]
        congr 1
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hconv_eq, fourier_inversion (by norm_num : (2 : ℝ) ≠ 0) (conv ℝ (normInd A) gr) w]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_conv, fourierCoeff_iterConvUniform g T hT S r]
      ring
    have hQ2_diff : |Q2 (vecZero n) - Q2 v| ≤ 1 / 12 := by
      rw [hQ2_fourier (vecZero n), hQ2_fourier v, ← Finset.sum_sub_distrib]
      have hchar_Λ : ∀ S ∈ Λ, walshCharF ℝ S v = 1 := by
        intro S hS
        have hSspan : vecZMod S ∈ W :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem vecZMod hS))
        have hdot0 : dotProduct (vecZMod v) (vecZMod S) = 0 := hv (vecZMod S) hSspan
        have hdotf : PNP.XORCommFourierSparsityCore.f2Dot S v = false := by
          dsimp only [PNP.XORCommFourierSparsityCore.f2Dot]
          rw [dotProduct_comm, hdot0]; decide
        simp [walshCharF, PNP.XORCommFourierSparsityCore.walshSignF, hdotf]
      have hterm_le : ∀ S : Assignment n,
          |fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S (vecZero n) -
           fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S v| ≤
          2 * (1 / 2 : ℝ) ^ r * (|fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A) S|) := by
        intro S
        have hfac : fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S (vecZero n) -
            fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A) S *
              fourierCoeff ℝ (normInd T) S ^ r * walshCharF ℝ S v =
            fourierCoeff ℝ g S * fourierCoeff ℝ (normInd A) S *
              fourierCoeff ℝ (normInd T) S ^ r * (1 - walshCharF ℝ S v) := by
          rw [walshCharF_zero_right]; ring
        rw [hfac]
        by_cases hS : S ∈ Λ
        · rw [hchar_Λ S hS, sub_self, mul_zero, abs_zero]
          positivity
        · have hlt_half : |fourierCoeff ℝ (normInd T) S| ≤ 1 / 2 := by
            have hnot : ¬ ((1 / 2 : ℝ) * τ ≤ |fourierCoeff ℝ (boolZeroOne ℝ T) S|) := by
              simpa [Λ] using hS
            rw [fourierCoeff_normInd T hT S, abs_div, abs_of_pos hτ_pos]
            rw [div_le_iff₀ hτ_pos]
            linarith
          have hpow_half : |fourierCoeff ℝ (normInd T) S| ^ r ≤ (1 / 2 : ℝ) ^ r :=
            pow_le_pow_left₀ (abs_nonneg _) hlt_half r
          have h1sub : |1 - walshCharF ℝ S v| ≤ 2 := by
            have hw : |walshCharF ℝ S v| = 1 := by
              dsimp only [walshCharF, PNP.XORCommFourierSparsityCore.walshSignF]
              cases PNP.XORCommFourierSparsityCore.f2Dot S v <;> simp
            calc
              |1 - walshCharF ℝ S v| ≤ |1| + |walshCharF ℝ S v| := abs_sub 1 _
              _ = 2 := by rw [abs_one, hw]; norm_num
          rw [abs_mul, abs_mul, abs_mul, abs_pow]
          have h1 := mul_le_mul hpow_half h1sub (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (fourierCoeff ℝ g S))
            (abs_nonneg (fourierCoeff ℝ (normInd A) S)))
          linarith
      have hcs : ∑ S : Assignment n, |fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A) S| ≤
          Real.sqrt (1 / α) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Assignment n))
          (fun S => |fourierCoeff ℝ g S|) (fun S => |fourierCoeff ℝ (normInd A) S|)
        have hg_l2 : ∑ S : Assignment n, |fourierCoeff ℝ g S| ^ 2 ≤ 1 := by
          simp_rw [sq_abs]
          rw [parseval_identity (by norm_num : (2 : ℝ) ≠ 0)]
          have hsum_le : ∑ x : Assignment n, g x ^ 2 ≤ ∑ _x : Assignment n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            obtain ⟨h0, h1⟩ := convUniform_boolZeroOne_bounds M B hB x
            nlinarith
          rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one] at hsum_le
          push_cast at hsum_le
          calc
            (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, g x ^ 2
                ≤ (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)
        have hA_l2 : ∑ S : Assignment n, |fourierCoeff ℝ (normInd A) S| ^ 2 = 1 / α := by
          simp_rw [sq_abs]
          exact parseval_normInd A hA
        have hprod_le : (∑ S : Assignment n, |fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A) S|) ^ 2 ≤
            1 / α := by
          rw [hA_l2] at hsq
          have h1 := mul_le_mul_of_nonneg_right hg_l2 (by positivity : (0 : ℝ) ≤ 1 / α)
          linarith
        exact Real.le_sqrt_of_sq_le hprod_le
      calc
        |∑ S : Assignment n, _|
            ≤ ∑ S : Assignment n, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S : Assignment n,
              2 * (1 / 2 : ℝ) ^ r * (|fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A) S|) :=
              Finset.sum_le_sum fun S _ => hterm_le S
        _ = 2 * (1 / 2 : ℝ) ^ r *
              ∑ S : Assignment n, |fourierCoeff ℝ g S| * |fourierCoeff ℝ (normInd A) S| := by
              rw [← Finset.mul_sum]
        _ ≤ 2 * (1 / 2 : ℝ) ^ r * Real.sqrt (1 / α) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 2 * (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left hsqrtα_le_2m (by positivity)
        _ = 1 / 16 := by
              dsimp only [r]
              rw [pow_add, one_div_pow, one_div_pow]
              have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
              field_simp [h2m]
              norm_num
        _ ≤ 1 / 12 := by norm_num
    -- Combine: `Q1 v ≥ Q1 0 - |Q1 0 - Q2 0| - |Q2 0 - Q2 v| - |Q2 v - Q1 v| ≥ 1 - 3/12 = 3/4`
    have h0 := (abs_sub_le_iff.mp (hQ12_diff (vecZero n))).1
    have hv1 := (abs_sub_le_iff.mp (hQ12_diff v)).2
    have hmid := (abs_sub_le_iff.mp hQ2_diff).1
    linarith [hQ1_zero, h0, hv1, hmid]

/-! ## Section 3: Sanders' Bogolyubov–Ruzsa Theorem & Direct Discharge of `SandersBogolyubovSpec` -/

/-- **Sanders (2012) `O(log⁴(1/α))` Bogolyubov–Ruzsa Theorem (`sanders_bogolyubov_ruzsa`):**
For every `A : Assignment n → Bool` of density `α = 1_Â(0) > 0`, there exists a linear subspace
`V ⊆ 2A + 2A` of codimension at most `sandersConst * (Real.log (1 / α) + 1) ^ 4`. -/
theorem sanders_bogolyubov_ruzsa {n : Nat} (A : Assignment n → Bool)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) :
    ∃ V : LinearSubspace n,
      (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
        A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
        vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
      (subspaceCodim V : ℝ) ≤
        (sandersConst : ℝ) *
          (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) ^ 4 := by
  let M : Assignment n → Bool := sumsetBool A A
  have hsub : ∀ a b : Assignment n, A a = true → A b = true → M (vecXor a b) = true :=
    fun a b ha hb => (sumsetBool_eq_true A A _).mpr ⟨a, b, ha, hb, rfl⟩
  obtain ⟨V, hcodim, hcorr⟩ := sanders_asymmetric_correlation_subspace M A A hα hα hsub
  refine ⟨V, ?_, ?_⟩
  · intro v hv
    have hpos : (0 : ℝ) < (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n,
        convUniform (boolZeroOne ℝ M) A (vecXor x v) * normInd A x := by
      linarith [hcorr v hv]
    have hA : (supportFinset A).Nonempty := (supportFinset_nonempty_iff A).mpr hα
    have hex_x : ∃ x : Assignment n,
        0 < convUniform (boolZeroOne ℝ M) A (vecXor x v) * normInd A x := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∑ x : Assignment n,
          convUniform (boolZeroOne ℝ M) A (vecXor x v) * normInd A x ≤ 0 :=
        Finset.sum_nonpos fun x _ => hnone x
      have hmul0 := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹) hle0
      linarith
    obtain ⟨a₁, ha₁_pos⟩ := hex_x
    have ha₁_true : A a₁ = true := by
      by_contra hne
      have h0 : normInd A a₁ = 0 := by dsimp only [normInd]; simp [hne]
      rw [h0, mul_zero] at ha₁_pos
      linarith
    have hg_pos : 0 < convUniform (boolZeroOne ℝ M) A (vecXor a₁ v) := by
      have hnorm_pos : 0 < normInd A a₁ := by
        dsimp only [normInd]; simp only [ha₁_true, ↓reduceIte]
        have hcard : (0 : ℝ) < ((supportFinset A).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hA
        positivity
      exact pos_of_mul_pos_left ha₁_pos hnorm_pos.le
    have hex_b : ∃ a₂ ∈ supportFinset A, M (vecXor (vecXor a₁ v) a₂) = true := by
      by_contra hnone
      push Not at hnone
      have hz : convUniform (boolZeroOne ℝ M) A (vecXor a₁ v) = 0 := by
        dsimp only [convUniform, boolZeroOne]
        have h0 : ∑ b ∈ supportFinset A,
            (if M (vecXor (vecXor a₁ v) b) = true then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hnone b hb]
        rw [h0, mul_zero]
      linarith
    obtain ⟨a₂, ha₂_mem, hM_true⟩ := hex_b
    have ha₂_true : A a₂ = true := (Finset.mem_filter.mp ha₂_mem).2
    obtain ⟨a₃, a₄, ha₃, ha₄, ha₃₄⟩ := (sumsetBool_eq_true A A _).mp hM_true
    refine ⟨a₁, a₂, a₃, a₄, ha₁_true, ha₂_true, ha₃, ha₄, ?_⟩
    rw [ha₃₄]
    funext i
    dsimp only [vecXor]
    cases a₁ i <;> cases a₂ i <;> cases v i <;> decide
  · have hpow4 : (sandersConst : ℝ) *
        (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) ^ 3 *
        (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) =
        (sandersConst : ℝ) *
          (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) ^ 4 := by ring
    rwa [hpow4] at hcodim

/-- **Direct Live Discharge of `PNP.HHLXORProtocolToPDTReduction.SandersBogolyubovSpec`:**
Proves `SandersBogolyubovSpec sandersConst` unconditionally with zero extra axioms. -/
theorem sanders_bogolyubov_spec_holds : SandersBogolyubovSpec sandersConst :=
  fun A hα => sanders_bogolyubov_ruzsa A hα

/-- Existential form of the unconditional Sanders Bogolyubov–Ruzsa discharge. -/
theorem exists_sanders_bogolyubov_spec : ∃ C_S : Nat, SandersBogolyubovSpec C_S :=
  ⟨sandersConst, sanders_bogolyubov_spec_holds⟩

/-! ## Section 4: Asymmetric Dense-Coset Extraction for Hatami–Hosseini–Lovett -/

/-- **Asymmetric Dense-Coset Extraction (`sanders_dense_coset_of_sumset_subset`):**
If `A + B ⊆ M` with positive densities `α = 1_Â(0) > 0` and `β = 1_B̂(0) > 0`, then there exist
a linear subspace `V : LinearSubspace n` of codimension at most
`sandersConst * (ln(1/α) + 1)^3 * (ln(1/β) + 1)` and a shift `a₀ : Assignment n` such that
`M` has density at least `3 / 4` on the affine coset `a₀ + V`. -/
theorem sanders_dense_coset_of_sumset_subset {n : Nat}
    (M A B : Assignment n → Bool)
    (hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))
    (hβ : 0 < fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n))
    (hsub : ∀ a b : Assignment n, A a = true → B b = true → M (vecXor a b) = true) :
    ∃ (V : LinearSubspace n) (a₀ : Assignment n),
      (subspaceCodim V : ℝ) ≤
        (sandersConst : ℝ) *
          (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) + 1) ^ 3 *
          (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ B) (vecZero n)) + 1) ∧
      (3 / 4 : ℝ) ≤
        fourierCoeff ℝ (boolZeroOne ℝ (restrictFn M V a₀)) (vecZero (subspaceDim V)) := by
  classical
  have hA : (supportFinset A).Nonempty := (supportFinset_nonempty_iff A).mpr hα
  have hB : (supportFinset B).Nonempty := (supportFinset_nonempty_iff B).mpr hβ
  obtain ⟨V, hcodim, hcorr⟩ := sanders_asymmetric_correlation_subspace M A B hα hβ hsub
  have havg_V : (3 / 4 : ℝ) ≤
      ((supportFinset A).card : ℝ)⁻¹ * ∑ a ∈ supportFinset A,
        ((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B,
          fourierCoeff ℝ (boolZeroOne ℝ (restrictFn M V (vecXor a b))) (vecZero (subspaceDim V)) := by
    have hstep : ∀ u : Assignment (subspaceDim V),
        (3 / 4 : ℝ) ≤
          ((supportFinset A).card : ℝ)⁻¹ * ∑ a ∈ supportFinset A,
            ((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B,
              boolZeroOne ℝ M (vecXor (vecXor a b) (subspaceEmbed V u)) := by
      intro u
      have hu := hcorr (subspaceEmbed V u) (vecZMod_subspaceEmbed_mem V u)
      refine hu.trans_eq ?_
      dsimp only [convUniform, normInd]
      have hcardA : ((supportFinset A).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hA).ne'
      have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
      have hterm : ∀ x : Assignment n,
          (((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B,
              boolZeroOne ℝ M (vecXor (vecXor x (subspaceEmbed V u)) b)) *
            (if A x = true then (2 ^ n : ℝ) / ((supportFinset A).card : ℝ) else 0) =
          if A x = true then ((2 ^ n : ℝ) / ((supportFinset A).card : ℝ)) *
            (((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B,
              boolZeroOne ℝ M (vecXor (vecXor x b) (subspaceEmbed V u))) else 0 := by
        intro x
        by_cases hx : A x = true
        · simp only [hx, ↓reduceIte]
          rw [mul_comm]
          congr 2
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [vecXor_assoc, vecXor_comm (subspaceEmbed V u) b, ← vecXor_assoc]
        · simp [hx]
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
      change (2 ^ n : ℝ)⁻¹ * (((2 ^ n : ℝ) / ((supportFinset A).card : ℝ)) * _) = _
      field_simp [hcardA, h2n]
      rfl
    have hsum_u := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hstep u
    rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
      nsmul_eq_mul] at hsum_u
    push_cast at hsum_u
    have hdiv := mul_le_mul_of_nonneg_left hsum_u (by positivity : (0 : ℝ) ≤ (2 ^ subspaceDim V : ℝ)⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hdiv
    refine hdiv.trans_eq ?_
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ supportFinset A,
        ∑ u : Assignment (subspaceDim V), ∑ b ∈ supportFinset B,
          boolZeroOne ℝ M (vecXor (vecXor a b) (subspaceEmbed V u)) =
        ∑ b ∈ supportFinset B, ∑ u : Assignment (subspaceDim V),
          boolZeroOne ℝ M (vecXor (vecXor a b) (subspaceEmbed V u)) := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a ha => hinner a ha]
    dsimp only [fourierCoeff]
    simp only [walshCharF_zero_left, mul_one]
    simp_rw [← Finset.mul_sum]
    have hsum_eq :
        ∑ a ∈ supportFinset A, ∑ b ∈ supportFinset B, ∑ u : Assignment (subspaceDim V),
          boolZeroOne ℝ M (vecXor (vecXor a b) (subspaceEmbed V u)) =
        ∑ a ∈ supportFinset A, ∑ b ∈ supportFinset B, ∑ u : Assignment (subspaceDim V),
          boolZeroOne ℝ (restrictFn M V (vecXor a b)) u := rfl
    rw [hsum_eq]
    ring
  -- Extract maximizing `(a, b) ∈ A × B`
  have hex_a : ∃ a ∈ supportFinset A,
      (3 / 4 : ℝ) ≤ ((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B,
        fourierCoeff ℝ (boolZeroOne ℝ (restrictFn M V (vecXor a b))) (vecZero (subspaceDim V)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ a ∈ supportFinset A,
        (((supportFinset B).card : ℝ)⁻¹ * ∑ b ∈ supportFinset B,
          fourierCoeff ℝ (boolZeroOne ℝ (restrictFn M V (vecXor a b))) (vecZero (subspaceDim V))) <
        ∑ _a ∈ supportFinset A, (3 / 4 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hA fun a ha => hnone a ha
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcardA : (0 : ℝ) < ((supportFinset A).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
    have hlt' := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcardA)
    rw [← mul_assoc, inv_mul_cancel₀ hcardA.ne', one_mul] at hlt'
    linarith
  obtain ⟨a, _, ha_ge⟩ := hex_a
  have hex_b : ∃ b ∈ supportFinset B,
      (3 / 4 : ℝ) ≤
        fourierCoeff ℝ (boolZeroOne ℝ (restrictFn M V (vecXor a b))) (vecZero (subspaceDim V)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ b ∈ supportFinset B,
        fourierCoeff ℝ (boolZeroOne ℝ (restrictFn M V (vecXor a b))) (vecZero (subspaceDim V)) <
        ∑ _b ∈ supportFinset B, (3 / 4 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hB fun b hb => hnone b hb
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcardB : (0 : ℝ) < ((supportFinset B).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
    have hlt' := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcardB)
    rw [← mul_assoc, inv_mul_cancel₀ hcardB.ne', one_mul] at hlt'
    linarith
  obtain ⟨b, _, hb_ge⟩ := hex_b
  exact ⟨V, vecXor a b, hcodim, hb_ge⟩

end PNP.SandersBogolyubovRuzsaTheorem
