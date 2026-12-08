/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import PNP.ShewchukExpansionArithmeticCore

/-!
# Tie-Agnostic Sum Roundoff, Neumaier (1974), Higham (1993), Priest (1991), and `SumK` / `DotK`

This module builds on `PNP.ShewchukExpansionArithmeticCore` to establish five classical
compensated-summation and error-free vector-transformation results:

1. **Exact Discharge of `atlas-lean` `SumRoundoffWanted` & Directed-Rounding Counterexample
   (`Section 1`):**
   - Proves `abs_nearest_roundoff_le_min_and_isFloat` over `ℝ` for every `p ≥ 1`, every pair of
     `p`-bit floats `a, b`, and **every** tie-agnostic nearest `p`-bit float `r` to `a ± b`
     (discharging `facebookresearch/atlas-lean` `WantedExt/ComputerScience/SumRoundoffWanted.lean`
     lines 32–39, strictly beyond fixed-binade rounding).
   - Proves necessity of the nearest-rounding hypothesis (`fl_ceil_counterexample_p24`,
     `fl_ceil_not_isFloat_counterexample`, `fl_ceil_fails_sum_roundoff_all_p`): under directed
     ceiling rounding `flCeil`, at `p = 24` with `a = 2 ^ 25, b = 1` we get
     `flCeil 24 (2 ^ 25 + 1) = 2 ^ 25 + 4` with error `3 > 1 = min |a| |b|`, and at `p = 2`
     with `a = 16, b = 1` we get error `7` which is not even a `2`-bit float.

2. **Higham (1993) `γ_k` Calculus, Recursive & Pairwise Summation (`Section 2`):**
   - Formalizes Higham (*SIAM J. Sci. Comput.* 14(4):783–799, 1993, `doi:10.1137/0914050`):
     `gamma k u = k * u / (1 - k * u)`, Higham's fundamental inequality
     `(1 + u) ^ k - 1 ≤ gamma k u`, sequential summation `recSum` forward bound
     `|recSum p xs - xs.sum| ≤ γ_{n - 1}(u) · ∑ |x_i|`, and balanced binary-tree summation
     `pairwiseSum` bound `|pairwiseSum p xs - xs.sum| ≤ γ_{⌈log₂ n⌉}(u) · ∑ |x_i|`.

3. **Neumaier (1974) Improved Kahan–Babuška Summation (`Section 3`):**
   - Formalizes Neumaier (*ZAMM* 54(1):39–51, 1974, `doi:10.1002/zamm.19740540106`):
     `neumaierStep` / `neumaierSum` vs. Kahan's `kahanStep` / `kahanSum`.
   - Proves exactness of Neumaier's magnitude-branch compensation (`neumaierStep_inner_exact`),
     the doubled-precision forward error bound
     `|neumaierSum p xs - xs.sum| ≤ u · |xs.sum| + (1 + u) · ((1 + u)^(n-1) - 1)² · ∑ |x_i|`
     (`neumaierSum_error_bound`), and a concrete verified contrast witness
     (`kahan_fails_neumaier_exact_witness`) on `[1, 64, 1, -64]` at `p = 4` where recursive
     summation gives `0`, Kahan gives `1`, and Neumaier returns exact `2`.

4. **Priest (1991) Doubly Compensated & Expansion Summation (`Section 4`):**
   - Formalizes Priest (*ARITH-10*, pp. 132–139, 1991, `doi:10.1109/arith.1991.145549`):
     two-stage doubly compensated summation `priestStep` / `priestSum` with exact step defect
     identity `s' + c' = s + c + x + (fl(u + v) - (u + v))` (`priestStep_defect_identity`),
     quadratic error bound (`priestSum_error_bound`), Priest's arbitrary-precision expansion sum
     `priestExpansionSum` with condition-independent 1-ulp accuracy (`priestExpansionSum_spec`),
     and a concrete cancellation witness (`priest_doubly_compensated_witness`).

5. **Ogita–Rump–Oishi (2005) `VecSum`, `Sum2`, `SumK`, `TwoProd`, `Dot2`, & `DotK` (`Section 5`):**
   - Formalizes Ogita–Rump–Oishi (*SIAM J. Sci. Comput.* 26(6):1955–1988, 2005,
     `doi:10.1137/030601818`):
     - `vecSum` exact sum preservation (`vecSum_sum_eq`), error-tail `ℓ₁` bound
       (`vecSum_tail_absSum_le`), and condition-number contraction
       (`vecSum_absSum_contraction`).
     - `sumK` (`K`-fold iterated `VecSum` + working-precision sum) achieving `K`-fold working
       precision accuracy (`sumK_error_bound`, Theorem 4.4 of ORO '05):
       `|sumK p K xs - xs.sum| ≤ (u + (1 + u) γ² / (1 - 2γ)) |xs.sum| + (1 + u) 2^(K-2) γ^K ∑ |x_i|`.
     - Exact error-free product `twoProd` (`twoProd_exact`) and `dotK` achieving `K`-fold working
       precision accuracy for inner products (`dotK_error_bound`, Theorem 5.10 of ORO '05).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.PriestAndSumKVectorTransformCore

open PNP.ShewchukExpansionArithmeticCore

/-! ## Section 1: Discharge of `atlas-lean` `SumRoundoffWanted` & Directed-Rounding Counterexample -/

/-- **Discharge of `atlas-lean` `SumRoundoffWanted.lean` (`L32-L39`):**
For any `p ≥ 1`, `p`-bit binary floats `a, b : ℝ`, and ANY tie-agnostic nearest `p`-bit float
`r : ℝ` to `a + b` (respectively `a - b`), the signed roundoff error has magnitude at most
`min |a| |b|` and is itself a `p`-bit float. -/
theorem abs_nearest_roundoff_le_min_and_isFloat (p : ℕ) (hp : 1 ≤ p)
    (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) →
        |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b))) ∧
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a - b)| ≤ |f - (a - b)|) →
        |r - (a - b)| ≤ min |a| |b| ∧ IsFloat p (r - (a - b))) :=
  abs_nearest_roundoff_le_min_and_isFloat_field p hp a b ha hb

section DirectedRoundingCounterexample

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Directed rounding toward `+∞` (ceiling rounding) on the `ulpExp p x` grid. -/
def flCeil (p : ℕ) (x : K) : K :=
  (⌈x / (2 : K) ^ ulpExp p x⌉ : K) * (2 : K) ^ ulpExp p x

/-- General parametric directed-rounding counterexample (`p ≥ 2`):
for `a = 2 ^ (p + 1)` and `b = 1`, `flCeil p (a + b) = 2 ^ (p + 1) + 4`, which is a valid
`p`-bit float whose roundoff error has magnitude `3 > 1 = min |a| |b|`, proving necessity of
the nearest-rounding hypothesis in `abs_nearest_roundoff_le_min_and_isFloat`. -/
theorem fl_ceil_fails_sum_roundoff_all_p (p : ℕ) (hp : 2 ≤ p) :
    let a : K := (2 : K) ^ ((p : ℤ) + 1)
    let b : K := 1
    IsFloat p a ∧ IsFloat p b ∧
      flCeil p (a + b) = a + 4 ∧
      IsFloat p (flCeil p (a + b)) ∧
      |flCeil p (a + b) - (a + b)| = 3 ∧
      min |a| |b| = 1 ∧
      min |a| |b| < |flCeil p (a + b) - (a + b)| := by
  have hp1 : 1 ≤ p := by omega
  set a : K := (2 : K) ^ ((p : ℤ) + 1)
  set b : K := 1
  have ha_fl : IsFloat p a := isFloat_zpow hp1 ((p : ℤ) + 1)
  have hb_fl : IsFloat p b := by simpa using isFloat_zpow (K := K) hp1 0
  have ha_ge4 : (4 : K) ≤ a := by
    have h1 : (2 : K) ^ (2 : ℤ) ≤ (2 : K) ^ ((p : ℤ) + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : K) ^ (2 : ℤ) = 4 := by norm_num
    linarith
  have hab_pos : (0 : K) < a + b := by linarith
  have hab_lo : (2 : K) ^ ((p : ℤ) + 1) ≤ |a + b| := by
    rw [abs_of_pos hab_pos]; linarith
  have hab_hi : |a + b| < (2 : K) ^ (((p : ℤ) + 1) + 1) := by
    rw [abs_of_pos hab_pos, zpow_add_one₀ two_ne_zero]; linarith
  have hlog : Int.log 2 |a + b| = (p : ℤ) + 1 := by
    have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (abs_pos.mpr hab_pos.ne')).mp hab_lo
    have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.mpr hab_pos.ne')).mp hab_hi
    omega
  have hulp : ulpExp p (a + b) = 2 := by
    unfold ulpExp; rw [hlog]; ring
  have hdiv : (a + b) / (2 : K) ^ (2 : ℤ) = ((2 : ℤ) ^ (p - 1) : K) + 1 / 4 := by
    have ha_eq : a = ((2 : ℤ) ^ (p - 1) : K) * 4 := by
      simp only [a]; push_cast
      rw [← zpow_natCast, show (4 : K) = (2 : K) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      congr 1; omega
    have h4 : (2 : K) ^ (2 : ℤ) = 4 := by norm_num
    rw [h4, ha_eq, add_div, mul_div_cancel_right₀ _ (by norm_num : (4 : K) ≠ 0)]
  have hceil : ⌈(a + b) / (2 : K) ^ ulpExp p (a + b)⌉ = (2 : ℤ) ^ (p - 1) + 1 := by
    rw [hulp, hdiv]
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> norm_num
  have hflceil : flCeil p (a + b) = a + 4 := by
    unfold flCeil
    rw [hceil, hulp]
    have h4 : (2 : K) ^ (2 : ℤ) = 4 := by norm_num
    rw [h4]; push_cast
    have ha_eq : a = ((2 : K) ^ (p - 1)) * 4 := by
      simp only [a]
      rw [← zpow_natCast, show (4 : K) = (2 : K) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      congr 1; omega
    rw [ha_eq]; ring
  have hflceil_fl : IsFloat p (flCeil p (a + b)) := by
    rw [hflceil]
    refine ⟨(2 : ℤ) ^ (p - 1) + 1, 2, ?_, ?_⟩
    · have hp_pow : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp1]
      have hpos : (2 : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
        have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (p - 1) := pow_le_pow_right₀ (by decide) (by omega)
        simpa using this
      rw [abs_of_nonneg (by omega)]; omega
    · have h4 : (2 : K) ^ (2 : ℤ) = 4 := by norm_num
      have ha_eq : a = ((2 : K) ^ (p - 1)) * 4 := by
        simp only [a]
        rw [← zpow_natCast, show (4 : K) = (2 : K) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
        congr 1; omega
      rw [h4, ha_eq]; push_cast; ring
  have herr : |flCeil p (a + b) - (a + b)| = 3 := by
    rw [hflceil]
    have hsub : a + 4 - (a + 1) = (3 : K) := by ring
    simp only [b, hsub, abs_of_pos (by norm_num : (0 : K) < 3)]
  have hmin : min |a| |b| = 1 := by
    rw [abs_of_pos (by linarith : (0 : K) < a), show |b| = 1 by simp [b]]
    exact min_eq_right (by linarith)
  exact ⟨ha_fl, hb_fl, hflceil, hflceil_fl, herr, hmin, by rw [herr, hmin]; norm_num⟩

end DirectedRoundingCounterexample

/-- **IEEE-754 `binary32` (`p = 24`) Directed-Rounding Counterexample:**
For `a = 2 ^ 25` and `b = 1` over `ℝ`, `flCeil 24 (2 ^ 25 + 1) = 2 ^ 25 + 4` is a `24`-bit
float whose error `|flCeil 24 (2 ^ 25 + 1) - (2 ^ 25 + 1)| = 3 > 1 = min |2 ^ 25| |1|`,
falsifying `SumRoundoffWanted` under directed rounding. -/
theorem fl_ceil_counterexample_p24 :
    IsFloat 24 ((2 : ℝ) ^ (25 : ℤ)) ∧ IsFloat 24 (1 : ℝ) ∧
      flCeil 24 ((2 : ℝ) ^ (25 : ℤ) + 1) = (2 : ℝ) ^ (25 : ℤ) + 4 ∧
      IsFloat 24 (flCeil 24 ((2 : ℝ) ^ (25 : ℤ) + 1)) ∧
      |flCeil 24 ((2 : ℝ) ^ (25 : ℤ) + 1) - ((2 : ℝ) ^ (25 : ℤ) + 1)| = 3 ∧
      min |(2 : ℝ) ^ (25 : ℤ)| |(1 : ℝ)| <
        |flCeil 24 ((2 : ℝ) ^ (25 : ℤ) + 1) - ((2 : ℝ) ^ (25 : ℤ) + 1)| := by
  have h := fl_ceil_fails_sum_roundoff_all_p (K := ℝ) 24 (by decide)
  dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Directed-Rounding Non-Representability Counterexample (`p = 2`):**
At `p = 2`, `a = 16`, `b = 1`, `flCeil 2 (16 + 1) = 24` is a valid `2`-bit float whose error
`24 - 17 = 7` fails **both** `|7| ≤ min |16| |1|` AND `IsFloat 2 7`. -/
theorem fl_ceil_not_isFloat_counterexample :
    IsFloat 2 (16 : ℝ) ∧ IsFloat 2 (1 : ℝ) ∧
      flCeil 2 ((16 : ℝ) + 1) = 24 ∧
      IsFloat 2 (flCeil 2 ((16 : ℝ) + 1)) ∧
      ¬ IsFloat 2 (flCeil 2 ((16 : ℝ) + 1) - ((16 : ℝ) + 1)) := by
  have h16 : IsFloat 2 (16 : ℝ) := ⟨1, 4, by decide, by norm_num⟩
  have h1 : IsFloat 2 (1 : ℝ) := ⟨1, 0, by decide, by norm_num⟩
  have hlog : Int.log 2 |(16 : ℝ) + 1| = 4 := by
    have hpos : (0 : ℝ) < |(16 : ℝ) + 1| := by norm_num
    have hlo : (2 : ℝ) ^ (4 : ℤ) ≤ |(16 : ℝ) + 1| := by norm_num
    have hhi : |(16 : ℝ) + 1| < (2 : ℝ) ^ (5 : ℤ) := by norm_num
    have h1' := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hpos).mp hlo
    have h2' := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hpos).mp hhi
    omega
  have hulp : ulpExp 2 ((16 : ℝ) + 1) = 3 := by unfold ulpExp; rw [hlog]; norm_num
  have hceil : ⌈((16 : ℝ) + 1) / (2 : ℝ) ^ ulpExp 2 ((16 : ℝ) + 1)⌉ = 3 := by
    rw [hulp]; apply Int.ceil_eq_iff.mpr; norm_num
  have hflc : flCeil 2 ((16 : ℝ) + 1) = 24 := by
    unfold flCeil; rw [hceil, hulp]; norm_num
  have h24 : IsFloat 2 (24 : ℝ) := ⟨3, 3, by decide, by norm_num⟩
  have hnot7 : ¬ IsFloat 2 (7 : ℝ) := by
    rintro ⟨m, e, hm, h7⟩
    have hm_le : |m| ≤ 3 := by
      have : |m| < 4 := by simpa using hm
      omega
    have hm_pos : 0 < m := by
      by_contra hle; push Not at hle
      have hmul : (m : ℝ) * (2 : ℝ) ^ e ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (two_zpow_pos (K := ℝ) e).le
      linarith
    have hm_vals : m = 1 ∨ m = 2 ∨ m = 3 := by
      have : m ≤ 3 := by rw [abs_of_pos hm_pos] at hm_le; exact hm_le
      omega
    -- Check `e`: `1 ≤ 7 / m < 8` implies `e ∈ {1, 2}` since `7` is odd and not a power of 2 or `3 * 2^e`.
    rcases hm_vals with rfl | rfl | rfl
    · have h2e : (2 : ℝ) ^ e = 7 := by push_cast at h7; linarith
      have hlo : (2 : ℝ) ^ (2 : ℤ) < (2 : ℝ) ^ e := by rw [h2e]; norm_num
      have hhi : (2 : ℝ) ^ e < (2 : ℝ) ^ (3 : ℤ) := by rw [h2e]; norm_num
      have h1' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo
      have h2' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hhi
      omega
    · have h2e : (2 : ℝ) ^ e = 7 / 2 := by push_cast at h7; linarith
      have hlo : (2 : ℝ) ^ (1 : ℤ) < (2 : ℝ) ^ e := by rw [h2e]; norm_num
      have hhi : (2 : ℝ) ^ e < (2 : ℝ) ^ (2 : ℤ) := by rw [h2e]; norm_num
      have h1' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo
      have h2' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hhi
      omega
    · have h2e : (2 : ℝ) ^ e = 7 / 3 := by push_cast at h7; linarith
      have hlo : (2 : ℝ) ^ (1 : ℤ) < (2 : ℝ) ^ e := by rw [h2e]; norm_num
      have hhi : (2 : ℝ) ^ e < (2 : ℝ) ^ (2 : ℤ) := by rw [h2e]; norm_num
      have h1' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo
      have h2' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hhi
      omega
  refine ⟨h16, h1, hflc, hflc ▸ h24, ?_⟩
  rw [hflc]
  simpa [show (24 : ℝ) - (16 + 1) = 7 by norm_num] using hnot7

section SummationAlgorithms

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-! ## Section 2: Higham (1993) `γ_k` Calculus, Recursive Summation, & Pairwise Summation -/

/-- Higham's error factor `γ_k(u) = (k * u) / (1 - k * u)` (Higham 1993, Lemma 3.1). -/
def gamma (k : ℕ) (u : K) : K :=
  (k : K) * u / (1 - (k : K) * u)

/-- Non-negativity of `gamma k u` when `0 ≤ u` and `k * u < 1`. -/
theorem gamma_nonneg {k : ℕ} {u : K} (hu : 0 ≤ u) (hku : (k : K) * u < 1) :
    0 ≤ gamma k u :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg k) hu) (by linarith)

/-- Monotonicity of `gamma k u` in `k`. -/
theorem gamma_mono {j k : ℕ} {u : K} (hjk : j ≤ k) (hu : 0 ≤ u) (hku : (k : K) * u < 1) :
    gamma j u ≤ gamma k u := by
  have hjK : (j : K) ≤ (k : K) := Nat.cast_le.mpr hjk
  have hju : (j : K) * u ≤ (k : K) * u := mul_le_mul_of_nonneg_right hjK hu
  have hd1 : 0 < 1 - (j : K) * u := by linarith
  have hd2 : 0 < 1 - (k : K) * u := by linarith
  unfold gamma
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- **Higham (1993) Lemma 3.1 (`one_add_pow_sub_one_le_gamma`):**
For `0 ≤ u` and `k * u < 1`, `(1 + u) ^ k - 1 ≤ γ_k(u)`. -/
theorem one_add_pow_sub_one_le_gamma {k : ℕ} {u : K} (hu : 0 ≤ u) (hku : (k : K) * u < 1) :
    (1 + u) ^ k - 1 ≤ gamma k u := by
  have hprod : (1 + u) ^ k * (1 - (k : K) * u) ≤ 1 := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hmu : (m : K) * u < 1 := by
        have hm : (m : K) ≤ ((m + 1 : ℕ) : K) := by exact_mod_cast Nat.le_succ m
        nlinarith
      have hih := ih hmu
      have hstep : (1 + u) * (1 - ((m + 1 : ℕ) : K) * u) ≤ 1 - (m : K) * u := by
        push_cast
        have hsq : 0 ≤ ((m : K) + 1) * u ^ 2 := by positivity
        nlinarith
      have hpow_nonneg : 0 ≤ (1 + u) ^ m := pow_nonneg (by linarith) m
      calc (1 + u) ^ (m + 1) * (1 - ((m + 1 : ℕ) : K) * u)
          = (1 + u) ^ m * ((1 + u) * (1 - ((m + 1 : ℕ) : K) * u)) := by rw [pow_succ]; ring
        _ ≤ (1 + u) ^ m * (1 - (m : K) * u) := mul_le_mul_of_nonneg_left hstep hpow_nonneg
        _ ≤ 1 := hih
  have hden : 0 < 1 - (k : K) * u := by linarith
  unfold gamma
  rw [le_div_iff₀ hden]
  linarith

/-- `ℓ₁`-norm (sum of absolute values) of a list `xs`. -/
def absSum (xs : List K) : K :=
  (xs.map abs).sum

/-- Summation condition number `cond(xs) = (∑ |x_i|) / |∑ x_i|`. -/
def condNum (xs : List K) : K :=
  absSum xs / |xs.sum|

/-- `absSum` is non-negative. -/
theorem absSum_nonneg (xs : List K) : 0 ≤ absSum xs := by
  induction xs with
  | nil => simp [absSum]
  | cons a tl ih =>
    unfold absSum at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    linarith [abs_nonneg a]

/-- `absSum` on cons. -/
theorem absSum_cons (a : K) (tl : List K) : absSum (a :: tl) = |a| + absSum tl := by
  simp [absSum]

/-- `absSum` on list append. -/
theorem absSum_append (xs ys : List K) : absSum (xs ++ ys) = absSum xs + absSum ys := by
  simp [absSum, List.map_append, List.sum_append]

/-- Triangle inequality `|xs.sum| ≤ absSum xs`. -/
theorem abs_sum_le_absSum (xs : List K) : |xs.sum| ≤ absSum xs := by
  induction xs with
  | nil => simp [absSum]
  | cons a tl ih =>
    simp only [absSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (abs_add_le a tl.sum).trans (by linarith)

/-- Sequential left-to-right recursive floating-point summation (`recSum`). -/
def recSumAux (p : ℕ) : K → List K → K
  | s, [] => s
  | s, x :: xs => recSumAux p (fl p (s + x)) xs

/-- Recursive (sequential) floating-point summation of `xs`. -/
def recSum (p : ℕ) : List K → K
  | [] => 0
  | x :: xs => recSumAux p x xs

/-- Helper error bound for `recSumAux`: tracks both magnitude and forward error across `xs`. -/
private theorem recSumAux_error_and_bound (p : ℕ) (s : K) (xs : List K) :
    let u := unitRoundoff (K := K) p
    |recSumAux p s xs - (s + xs.sum)| ≤ ((1 + u) ^ xs.length - 1) * (|s| + absSum xs) ∧
      |recSumAux p s xs| ≤ (1 + u) ^ xs.length * (|s| + absSum xs) := by
  set u := unitRoundoff (K := K) p
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  induction xs generalizing s with
  | nil =>
    simp [recSumAux, absSum]
  | cons x tl ih =>
    dsimp only [recSumAux]
    set s' := fl p (s + x)
    have herr1 : |s' - (s + x)| ≤ u * |s + x| := abs_fl_sub_le p (s + x)
    have hs'_le : |s'| ≤ (1 + u) * (|s| + |x|) := by
      have h1 : |s'| ≤ |s' - (s + x)| + |s + x| := by
        simpa [sub_add_cancel] using abs_add_le (s' - (s + x)) (s + x)
      have h2 : |s + x| ≤ |s| + |x| := abs_add_le s x
      nlinarith
    have hih := ih s'
    have habs_tl : 0 ≤ absSum tl := absSum_nonneg tl
    have h1u_ge1 : (1 : K) ≤ (1 + u) ^ tl.length := one_le_pow₀ (by linarith)
    have h1u_sub : 0 ≤ (1 + u) ^ tl.length - 1 := by linarith
    have htri : |recSumAux p s' tl - (s + (x :: tl).sum)| ≤
        |recSumAux p s' tl - (s' + tl.sum)| + |s' - (s + x)| := by
      have heq : recSumAux p s' tl - (s + (x :: tl).sum) =
          (recSumAux p s' tl - (s' + tl.sum)) + (s' - (s + x)) := by
        simp only [List.sum_cons]; ring
      rw [heq]; exact abs_add_le _ _
    have hs'_plus : |s'| + absSum tl ≤ (1 + u) * (|s| + absSum (x :: tl)) := by
      rw [absSum_cons]; nlinarith
    have herr_step : |s' - (s + x)| ≤ u * (|s| + absSum (x :: tl)) := by
      rw [absSum_cons]
      have h2 : |s + x| ≤ |s| + |x| := abs_add_le s x
      nlinarith
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      calc |recSumAux p s' tl - (s + (x :: tl).sum)|
          ≤ ((1 + u) ^ tl.length - 1) * (|s'| + absSum tl) + |s' - (s + x)| := by linarith [htri, hih.1]
        _ ≤ ((1 + u) ^ tl.length - 1) * ((1 + u) * (|s| + absSum (x :: tl))) +
              u * (|s| + absSum (x :: tl)) := by
            have := mul_le_mul_of_nonneg_left hs'_plus h1u_sub
            linarith
        _ = ((1 + u) ^ tl.length * (1 + u) - 1) * (|s| + absSum (x :: tl)) := by ring
    · simp only [List.length_cons, pow_succ]
      calc |recSumAux p s' tl|
          ≤ (1 + u) ^ tl.length * (|s'| + absSum tl) := hih.2
        _ ≤ (1 + u) ^ tl.length * ((1 + u) * (|s| + absSum (x :: tl))) :=
            mul_le_mul_of_nonneg_left hs'_plus (pow_nonneg (by linarith) _)
        _ = (1 + u) ^ tl.length * (1 + u) * (|s| + absSum (x :: tl)) := by ring

/-- **Higham (1993) Theorem 3.1 (`recSum_error_bound`):**
Sequential floating-point summation of `n` values satisfies
`|recSum p xs - xs.sum| ≤ ((1 + u) ^ (n - 1) - 1) * ∑ |x_i|`, and when `(n - 1) * u < 1`,
`|recSum p xs - xs.sum| ≤ γ_{n - 1}(u) * ∑ |x_i|`. -/
theorem recSum_error_bound (p : ℕ) (xs : List K) :
    let u := unitRoundoff (K := K) p
    |recSum p xs - xs.sum| ≤ ((1 + u) ^ (xs.length - 1) - 1) * absSum xs ∧
      (((xs.length - 1 : ℕ) : K) * u < 1 →
        |recSum p xs - xs.sum| ≤ gamma (xs.length - 1) u * absSum xs) := by
  set u := unitRoundoff (K := K) p
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  have h1 : |recSum p xs - xs.sum| ≤ ((1 + u) ^ (xs.length - 1) - 1) * absSum xs := by
    cases xs with
    | nil => simp [recSum, absSum]
    | cons x tl =>
      have h := (recSumAux_error_and_bound p x tl).1
      simpa [recSum, absSum, List.sum_cons, List.length_cons] using h
  refine ⟨h1, fun hku => h1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gamma hu hku) (absSum_nonneg xs)

/-- Balanced binary-tree (pairwise) floating-point summation (`pairwiseSum`, Higham 1993 §3). -/
def pairwiseSum (p : ℕ) (xs : List K) : K :=
  if xs.length ≤ 1 then
    match xs with
    | [] => 0
    | x :: _ => x
  else
    let mid := xs.length / 2
    fl p (pairwiseSum p (xs.take mid) + pairwiseSum p (xs.drop mid))
termination_by xs.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- Helper: `Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n` and `Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n`
for `2 ≤ n`. -/
private theorem clog_halves_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    omega
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have h2 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
  have hle1 : n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
  have hle2 : n - n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
  have hc1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hle1
  have hc2 : Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hle2
  omega

/-- **Higham (1993) Pairwise Summation Bound (`pairwiseSum_error_bound`):**
Balanced binary-tree summation achieves logarithmic error growth
`|pairwiseSum p xs - xs.sum| ≤ ((1 + u) ^ ⌈log₂ n⌉ - 1) * ∑ |x_i| ≤ γ_{⌈log₂ n⌉}(u) * ∑ |x_i|`,
exponentially improving on sequential summation's `O(n u)` bound. -/
theorem pairwiseSum_error_bound (p : ℕ) (xs : List K) :
    let u := unitRoundoff (K := K) p
    |pairwiseSum p xs - xs.sum| ≤ ((1 + u) ^ Nat.clog 2 xs.length - 1) * absSum xs ∧
      ((Nat.clog 2 xs.length : K) * u < 1 →
        |pairwiseSum p xs - xs.sum| ≤ gamma (Nat.clog 2 xs.length) u * absSum xs) := by
  set u := unitRoundoff (K := K) p
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  have hmain : ∀ n : ℕ, ∀ ys : List K, ys.length = n →
      |pairwiseSum p ys - ys.sum| ≤ ((1 + u) ^ Nat.clog 2 n - 1) * absSum ys ∧
        |pairwiseSum p ys| ≤ (1 + u) ^ Nat.clog 2 n * absSum ys := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen
      unfold pairwiseSum
      split_ifs with hle1
      · cases ys with
        | nil => simp [absSum]
        | cons y tl =>
          have htl : tl = [] := by
            simp only [List.length_cons] at hle1
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst htl
          have hn1 : n = 1 := by simpa using hlen.symm
          subst hn1
          simp [absSum]
      · push Not at hle1
        have hn2 : 2 ≤ n := by omega
        set mid := ys.length / 2
        set L := ys.take mid
        set R := ys.drop mid
        have hL_len : L.length = n / 2 := by simp [L, mid, hlen]; omega
        have hR_len : R.length = n - n / 2 := by simp [R, mid, hlen]
        have hL_lt : n / 2 < n := by omega
        have hR_lt : n - n / 2 < n := by omega
        have ihL := ih (n / 2) hL_lt L hL_len
        have ihR := ih (n - n / 2) hR_lt R hR_len
        have hclog := clog_halves_le hn2
        have hclog_pos : 1 ≤ Nat.clog 2 n := by omega
        have hpowL : (1 + u) ^ Nat.clog 2 (n / 2) ≤ (1 + u) ^ (Nat.clog 2 n - 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hpowR : (1 + u) ^ Nat.clog 2 (n - n / 2) ≤ (1 + u) ^ (Nat.clog 2 n - 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hys_split : L ++ R = ys := List.take_append_drop mid ys
        have hsum_split : ys.sum = L.sum + R.sum := by rw [← hys_split, List.sum_append]
        have habs_split : absSum ys = absSum L + absSum R := by rw [← hys_split, absSum_append]
        set sL := pairwiseSum p L
        set sR := pairwiseSum p R
        have herr_fl : |fl p (sL + sR) - (sL + sR)| ≤ u * |sL + sR| := abs_fl_sub_le p (sL + sR)
        have hsLR_le : |sL + sR| ≤ (1 + u) ^ (Nat.clog 2 n - 1) * absSum ys := by
          rw [habs_split]
          calc |sL + sR| ≤ |sL| + |sR| := abs_add_le sL sR
            _ ≤ (1 + u) ^ Nat.clog 2 (n / 2) * absSum L +
                  (1 + u) ^ Nat.clog 2 (n - n / 2) * absSum R := by linarith [ihL.2, ihR.2]
            _ ≤ (1 + u) ^ (Nat.clog 2 n - 1) * absSum L +
                  (1 + u) ^ (Nat.clog 2 n - 1) * absSum R := by
                have h1 := mul_le_mul_of_nonneg_right hpowL (absSum_nonneg L)
                have h2 := mul_le_mul_of_nonneg_right hpowR (absSum_nonneg R)
                linarith
            _ = (1 + u) ^ (Nat.clog 2 n - 1) * (absSum L + absSum R) := by ring
        have hpow_succ : (1 + u) ^ Nat.clog 2 n = (1 + u) ^ (Nat.clog 2 n - 1) * (1 + u) := by
          rw [← pow_succ, Nat.sub_add_cancel hclog_pos]
        refine ⟨?_, ?_⟩
        · have htri : |fl p (sL + sR) - ys.sum| ≤
              |fl p (sL + sR) - (sL + sR)| + |sL - L.sum| + |sR - R.sum| := by
            have heq : fl p (sL + sR) - ys.sum =
                (fl p (sL + sR) - (sL + sR)) + ((sL - L.sum) + (sR - R.sum)) := by
              rw [hsum_split]; ring
            rw [heq]
            have h1 := abs_add_le (fl p (sL + sR) - (sL + sR)) ((sL - L.sum) + (sR - R.sum))
            have h2 := abs_add_le (sL - L.sum) (sR - R.sum)
            linarith
          have hsub_le : |sL - L.sum| + |sR - R.sum| ≤
              ((1 + u) ^ (Nat.clog 2 n - 1) - 1) * absSum ys := by
            rw [habs_split]
            have h1 := mul_le_mul_of_nonneg_right (show (1 + u) ^ Nat.clog 2 (n / 2) - 1 ≤
                (1 + u) ^ (Nat.clog 2 n - 1) - 1 by linarith) (absSum_nonneg L)
            have h2 := mul_le_mul_of_nonneg_right (show (1 + u) ^ Nat.clog 2 (n - n / 2) - 1 ≤
                (1 + u) ^ (Nat.clog 2 n - 1) - 1 by linarith) (absSum_nonneg R)
            linarith [ihL.1, ihR.1]
          have hfl_bd : |fl p (sL + sR) - (sL + sR)| ≤ u * ((1 + u) ^ (Nat.clog 2 n - 1) * absSum ys) :=
            herr_fl.trans (mul_le_mul_of_nonneg_left hsLR_le hu)
          rw [hpow_succ]
          linarith
        · have htri : |fl p (sL + sR)| ≤ |fl p (sL + sR) - (sL + sR)| + |sL + sR| := by
            simpa [sub_add_cancel] using abs_add_le (fl p (sL + sR) - (sL + sR)) (sL + sR)
          rw [hpow_succ]
          nlinarith
  have h1 := (hmain xs.length xs rfl).1
  refine ⟨h1, fun hku => h1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gamma hu hku) (absSum_nonneg xs)

/-! ## Section 3: Ogita–Rump–Oishi (2005) `VecSum`, `Sum2`, `SumK`, `TwoProd`, & `DotK` -/

/-- **Error-Free Vector Transformation `VecSum` (Ogita–Rump–Oishi 2005 Algorithm 4.3):**
Applies a single cascading pass of `twoSum` across `xs`, returning a vector of the same length
with identical exact sum whose last entry is `recSum p xs` and whose `dropLast` entries are the
exact step roundoff errors. -/
def vecSumAux (p : ℕ) : K → List K → List K
  | q, [] => [q]
  | q, x :: xs =>
    let (q', e) := twoSum p q x
    e :: vecSumAux p q' xs

/-- `VecSum` on a list `xs`. -/
def vecSum (p : ℕ) : List K → List K
  | [] => []
  | x :: xs => vecSumAux p x xs

/-- Helper: `vecSumAux` is always nonempty, preserves exact sum, preserves `IsFloat p`, preserves
length, and its `dropLast` `ℓ₁`-norm is bounded by `((1 + u) ^ xs.length - 1) * (|q| + absSum xs)`. -/
private theorem vecSumAux_spec {p : ℕ} (hp : 1 ≤ p) (q : K) (xs : List K)
    (hq : IsFloat p q) (hxs : ∀ x ∈ xs, IsFloat p x) :
    let out := vecSumAux p q xs
    let u := unitRoundoff (K := K) p
    out ≠ [] ∧
      out.length = xs.length + 1 ∧
      out.sum = q + xs.sum ∧
      (∀ y ∈ out, IsFloat p y) ∧
      absSum out.dropLast ≤ ((1 + u) ^ xs.length - 1) * (|q| + absSum xs) ∧
      out.getLast (by
        cases xs with
        | nil => simp [out, vecSumAux]
        | cons _ _ => simp [out, vecSumAux]) = recSumAux p q xs := by
  set u := unitRoundoff (K := K) p
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  induction xs generalizing q with
  | nil =>
    refine ⟨by simp [vecSumAux], by simp [vecSumAux], by simp [vecSumAux],
      fun y hy => by simp only [vecSumAux, List.mem_singleton] at hy; rw [hy]; exact hq,
      by simp [vecSumAux, absSum], by simp [vecSumAux, recSumAux]⟩
  | cons x tl ih =>
    dsimp only [vecSumAux]
    have hx : IsFloat p x := hxs x (by simp)
    have hts := twoSum_exact hp hq hx
    dsimp only at hts
    set q' := (twoSum p q x).1
    set e := (twoSum p q x).2
    have hih := ih q' hts.2.2.1 (fun z hz => hxs z (by simp [hz]))
    dsimp only at hih
    have hne_tl : vecSumAux p q' tl ≠ [] := hih.1
    have herr_e : |e| ≤ u * (|q| + |x|) := by
      have he_eq : e = (q + x) - fl p (q + x) := by linarith [hts.1, hts.2.1]
      rw [he_eq, abs_sub_comm]
      exact (abs_fl_sub_le p (q + x)).trans (mul_le_mul_of_nonneg_left (abs_add_le q x) hu)
    have hq'_le : |q'| ≤ (1 + u) * (|q| + |x|) := by
      have h1 : |q'| ≤ |q' - (q + x)| + |q + x| := by
        simpa [sub_add_cancel] using abs_add_le (q' - (q + x)) (q + x)
      have h2 : |q' - (q + x)| ≤ u * |q + x| := by rw [hts.1]; exact abs_fl_sub_le p (q + x)
      have h3 : |q + x| ≤ |q| + |x| := abs_add_le q x
      nlinarith
    have h1u_sub : 0 ≤ (1 + u) ^ tl.length - 1 := by linarith [one_le_pow₀ (a := 1 + u) (n := tl.length) (by linarith)]
    have hq'_plus : |q'| + absSum tl ≤ (1 + u) * (|q| + absSum (x :: tl)) := by
      rw [absSum_cons]; nlinarith [absSum_nonneg tl]
    have he_bd : |e| ≤ u * (|q| + absSum (x :: tl)) := by
      rw [absSum_cons]; nlinarith [absSum_nonneg tl]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · change (e :: vecSumAux p q' tl).length = (x :: tl).length + 1
      simp only [List.length_cons, hih.2.1]
    · change (e :: vecSumAux p q' tl).sum = q + (x :: tl).sum
      simp only [List.sum_cons, hih.2.2.1]; linarith [hts.2.1]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hts.2.2.2.1
      · exact hih.2.2.2.1 y hy'
    · change absSum (e :: vecSumAux p q' tl).dropLast ≤ _
      rw [List.dropLast_cons_of_ne_nil hne_tl, absSum_cons]
      simp only [List.length_cons, pow_succ]
      have hmul := mul_le_mul_of_nonneg_left hq'_plus h1u_sub
      linarith [hih.2.2.2.2.1]
    · change (e :: vecSumAux p q' tl).getLast _ = recSumAux p q (x :: tl)
      rw [List.getLast_cons hne_tl, hih.2.2.2.2.2]
      simp only [recSumAux, q', hts.1]

/-- **Ogita–Rump–Oishi (2005) Lemmas 4.2 & 4.3 (`vecSum_spec`):**
For any `p ≥ 1` and `p`-bit float list `xs`:
1. `(vecSum p xs).sum = xs.sum` (exact sum preservation) and `(vecSum p xs).length = xs.length`;
2. Every element of `vecSum p xs` is a `p`-bit float;
3. `absSum (vecSum p xs).dropLast ≤ ((1 + u) ^ (xs.length - 1) - 1) * absSum xs`;
4. **Condition-number contraction:**
   `absSum (vecSum p xs) ≤ |xs.sum| + 2 * ((1 + u) ^ (xs.length - 1) - 1) * absSum xs`. -/
theorem vecSum_spec {p : ℕ} (hp : 1 ≤ p) (xs : List K) (hxs : ∀ x ∈ xs, IsFloat p x) :
    let out := vecSum p xs
    let u := unitRoundoff (K := K) p
    out.length = xs.length ∧
      out.sum = xs.sum ∧
      (∀ y ∈ out, IsFloat p y) ∧
      absSum out.dropLast ≤ ((1 + u) ^ (xs.length - 1) - 1) * absSum xs ∧
      absSum out ≤ |xs.sum| + 2 * ((1 + u) ^ (xs.length - 1) - 1) * absSum xs := by
  cases xs with
  | nil => simp [vecSum, absSum]
  | cons x tl =>
    have h := vecSumAux_spec hp x tl (hxs x (by simp)) (fun z hz => hxs z (by simp [hz]))
    dsimp only at h
    have hdrop_bd : absSum (vecSumAux p x tl).dropLast ≤
        ((1 + unitRoundoff (K := K) p) ^ tl.length - 1) * absSum (x :: tl) := by
      simpa [absSum, List.map_cons, List.sum_cons] using h.2.2.2.2.1
    -- Split `vecSumAux p x tl = dropLast ++ [last]` to prove the `ℓ₁` contraction bound.
    have hsplit : (vecSumAux p x tl).dropLast ++ [(vecSumAux p x tl).getLast h.1] =
        vecSumAux p x tl := List.dropLast_append_getLast h.1
    have hlast_eq : (vecSumAux p x tl).getLast h.1 =
        (x :: tl).sum - (vecSumAux p x tl).dropLast.sum := by
      have hs : (vecSumAux p x tl).dropLast.sum + (vecSumAux p x tl).getLast h.1 = (x :: tl).sum := by
        rw [← List.sum_singleton (x := (vecSumAux p x tl).getLast h.1), ← List.sum_append,
          hsplit, h.2.2.1, List.sum_cons]
      linarith
    have hlast_abs : |(vecSumAux p x tl).getLast h.1| ≤
        |(x :: tl).sum| + absSum (vecSumAux p x tl).dropLast := by
      rw [hlast_eq]
      calc |(x :: tl).sum - (vecSumAux p x tl).dropLast.sum|
          ≤ |(x :: tl).sum| + |(vecSumAux p x tl).dropLast.sum| := abs_sub _ _
        _ ≤ |(x :: tl).sum| + absSum (vecSumAux p x tl).dropLast := by
            linarith [abs_sum_le_absSum (vecSumAux p x tl).dropLast]
    have habs_tot : absSum (vecSumAux p x tl) =
        absSum (vecSumAux p x tl).dropLast + |(vecSumAux p x tl).getLast h.1| := by
      conv_lhs => rw [← hsplit]
      rw [absSum_append]; simp [absSum]
    refine ⟨by simpa [vecSum] using h.2.1, by simpa [vecSum, List.sum_cons] using h.2.2.1,
      h.2.2.2.1, by simpa [vecSum] using hdrop_bd, ?_⟩
    simp only [vecSum, List.length_cons, Nat.add_sub_cancel]
    linarith [habs_tot, hlast_abs, hdrop_bd]

/-- `k`-fold iterated `VecSum` (Ogita–Rump–Oishi 2005). -/
def vecSumIter (p : ℕ) : ℕ → List K → List K
  | 0, xs => xs
  | k + 1, xs => vecSum p (vecSumIter p k xs)

/-- **Ogita–Rump–Oishi (2005) `SumK` (Algorithm 4.8):**
Applies `K - 1` cascaded `VecSum` passes followed by working-precision summation of the
error tail plus the top component (`Sum2` is the `K = 2` special case). -/
def sumK (p : ℕ) (k : ℕ) (xs : List K) : K :=
  if k ≤ 1 then
    recSum p xs
  else
    let ys := vecSumIter p (k - 1) xs
    match ys.reverse with
    | [] => 0
    | top :: revTail => fl p (recSum p revTail.reverse + top)

/-- `Sum2` (Ogita–Rump–Oishi 2005 Algorithm 4.4): doubled working precision (`K = 2`). -/
def sum2 (p : ℕ) (xs : List K) : K :=
  sumK p 2 xs

/-- Geometric recurrence bound for `vecSumIter`: after `m` passes of `VecSum`,
`absSum (vecSumIter p m xs) ≤ (1 / (1 - 2 * γ)) * |xs.sum| + (2 * γ) ^ m * absSum xs`
whenever `2 * γ < 1` (where `γ = (1 + u) ^ (xs.length - 1) - 1`). -/
theorem vecSumIter_spec {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (xs : List K)
    (hxs : ∀ x ∈ xs, IsFloat p x) :
    let ys := vecSumIter p m xs
    let γ := (1 + unitRoundoff (K := K) p) ^ (xs.length - 1) - 1
    ys.length = xs.length ∧
      ys.sum = xs.sum ∧
      (∀ y ∈ ys, IsFloat p y) ∧
      (2 * γ < 1 →
        absSum ys ≤ (1 / (1 - 2 * γ)) * |xs.sum| + (2 * γ) ^ m * absSum xs) := by
  set u := unitRoundoff (K := K) p
  set γ := (1 + u) ^ (xs.length - 1) - 1
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  have hγ_nonneg : 0 ≤ γ := by linarith [one_le_pow₀ (a := 1 + u) (n := xs.length - 1) (by linarith)]
  induction m with
  | zero =>
    refine ⟨rfl, rfl, hxs, fun h2γ => ?_⟩
    simp only [vecSumIter, pow_zero, one_mul]
    have hnonneg : 0 ≤ (1 / (1 - 2 * γ)) * |xs.sum| :=
      mul_nonneg (div_nonneg zero_le_one (by linarith)) (abs_nonneg _)
    linarith
  | succ k ih =>
    have hstep := vecSum_spec hp (vecSumIter p k xs) ih.2.2.1
    dsimp only at hstep
    rw [ih.1, ih.2.1] at hstep
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun h2γ => ?_⟩
    have hih := ih.2.2.2 h2γ
    have hmul := mul_le_mul_of_nonneg_left hih (by linarith : (0 : K) ≤ 2 * γ)
    have hden : (1 - 2 * γ) ≠ 0 := by linarith
    have halg : |xs.sum| + 2 * γ * ((1 / (1 - 2 * γ)) * |xs.sum|) =
        (1 / (1 - 2 * γ)) * |xs.sum| := by
      field_simp [hden]; ring
    have hpow : 2 * γ * ((2 * γ) ^ k * absSum xs) = (2 * γ) ^ (k + 1) * absSum xs := by
      rw [pow_succ]; ring
    change absSum (vecSum p (vecSumIter p k xs)) ≤ _
    linarith [hstep.2.2.2.2, hmul, halg, hpow]

/-- **Ogita–Rump–Oishi (2005) Theorem 4.4 (`sumK_error_bound`):**
For any `p ≥ 1`, `K ≥ 2`, and `p`-bit float list `xs` of length `n` with
`γ = (1 + u) ^ (n - 1) - 1` satisfying `2 * γ < 1`, `sumK p K xs` achieves **`K`-fold working
precision** accuracy:
`|sumK p K xs - xs.sum| ≤ (u + (1 + u) * γ ^ 2 / (1 - 2 * γ)) * |xs.sum|
  + (1 + u) * 2 ^ (K - 2) * γ ^ K * absSum xs`. -/
theorem sumK_error_bound {p : ℕ} (hp : 1 ≤ p) {K_fold : ℕ} (hK : 2 ≤ K_fold) (xs : List K)
    (hxs : ∀ x ∈ xs, IsFloat p x)
    (h2γ : 2 * ((1 + unitRoundoff (K := K) p) ^ (xs.length - 1) - 1) < 1) :
    let u := unitRoundoff (K := K) p
    let γ := (1 + u) ^ (xs.length - 1) - 1
    |sumK p K_fold xs - xs.sum| ≤
      (u + (1 + u) * γ ^ 2 / (1 - 2 * γ)) * |xs.sum| +
        (1 + u) * (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs := by
  set u := unitRoundoff (K := K) p
  set γ := (1 + u) ^ (xs.length - 1) - 1
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  have hγ : 0 ≤ γ := by linarith [one_le_pow₀ (a := 1 + u) (n := xs.length - 1) (by linarith)]
  have hden_pos : 0 < 1 - 2 * γ := by linarith
  unfold sumK
  have hnotle : ¬ K_fold ≤ 1 := by omega
  simp only [hnotle, ↓reduceIte]
  have hiter_prev := vecSumIter_spec hp (K_fold - 2) xs hxs
  dsimp only at hiter_prev
  have hk_eq : K_fold - 1 = (K_fold - 2) + 1 := by omega
  set prev := vecSumIter p (K_fold - 2) xs
  set ys := vecSum p prev
  have hys_eq : vecSumIter p (K_fold - 1) xs = ys := by rw [hk_eq]; rfl
  rw [hys_eq]
  have hvs := vecSum_spec hp prev hiter_prev.2.2.1
  dsimp only at hvs
  rw [hiter_prev.1, hiter_prev.2.1] at hvs
  cases hrev : ys.reverse with
  | nil =>
    have hys_nil : ys = [] := List.reverse_eq_nil_iff.mp hrev
    have hxs_sum : xs.sum = 0 := by
      have h1 : ys.sum = xs.sum := hvs.2.1
      rw [← h1, hys_nil, List.sum_nil]
    rw [hxs_sum, sub_self, abs_zero]
    have h1 : 0 ≤ (u + (1 + u) * γ ^ 2 / (1 - 2 * γ)) * |(0 : K)| := by simp
    have h2 : 0 ≤ (1 + u) * (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _)) (pow_nonneg hγ _))
        (absSum_nonneg xs)
    linarith
  | cons top revTail =>
    have hys_split : ys = revTail.reverse ++ [top] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hdrop : ys.dropLast = revTail.reverse := by
      rw [hys_split, List.dropLast_append_of_ne_nil (by simp : [top] ≠ []), List.dropLast_singleton,
        List.append_nil]
    have htail_len : revTail.reverse.length - 1 ≤ xs.length - 1 := by
      have hylen : ys.length = xs.length := hvs.1
      have : revTail.reverse.length + 1 = xs.length := by
        have hlen_s := congrArg List.length hys_split
        simp only [List.length_append, List.length_singleton] at hlen_s
        omega
      omega
    have hrec_err := (recSum_error_bound p revTail.reverse).1
    have hγ_tail : (1 + u) ^ (revTail.reverse.length - 1) - 1 ≤ γ := by
      have := pow_le_pow_right₀ (by linarith : (1 : K) ≤ 1 + u) htail_len
      linarith
    have hrec_bd : |recSum p revTail.reverse - revTail.reverse.sum| ≤ γ * absSum revTail.reverse :=
      hrec_err.trans (mul_le_mul_of_nonneg_right hγ_tail (absSum_nonneg _))
    have hdrop_bd : absSum revTail.reverse ≤ γ * absSum prev := by
      rw [← hdrop]; exact hvs.2.2.2.1
    have hprev_bd : absSum prev ≤ (1 / (1 - 2 * γ)) * |xs.sum| + (2 * γ) ^ (K_fold - 2) * absSum xs :=
      hiter_prev.2.2.2 h2γ
    have hsum_eq : revTail.reverse.sum + top = xs.sum := by
      have hys_sum : ys.sum = xs.sum := hvs.2.1
      rw [← hys_sum, hys_split, List.sum_append, List.sum_singleton]
    set sHat := recSum p revTail.reverse + top
    have hpre_err : |sHat - xs.sum| ≤
        (γ ^ 2 / (1 - 2 * γ)) * |xs.sum| + (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs := by
      have hdiff : sHat - xs.sum = recSum p revTail.reverse - revTail.reverse.sum := by
        simp only [sHat]; linarith [hsum_eq]
      rw [hdiff]
      have h1 : γ * absSum revTail.reverse ≤ γ * (γ * absSum prev) :=
        mul_le_mul_of_nonneg_left hdrop_bd hγ
      have h2 : γ * (γ * absSum prev) ≤
          γ ^ 2 * ((1 / (1 - 2 * γ)) * |xs.sum| + (2 * γ) ^ (K_fold - 2) * absSum xs) := by
        have := mul_le_mul_of_nonneg_left hprev_bd (sq_nonneg γ)
        linarith
      have hpow_eq : γ ^ 2 * ((2 * γ) ^ (K_fold - 2) * absSum xs) =
          (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs := by
        rw [mul_pow]
        have hγK : γ ^ 2 * γ ^ (K_fold - 2) = γ ^ K_fold := by
          rw [← pow_add, show 2 + (K_fold - 2) = K_fold by omega]
        calc γ ^ 2 * ((2 : K) ^ (K_fold - 2) * γ ^ (K_fold - 2) * absSum xs)
            = (2 : K) ^ (K_fold - 2) * (γ ^ 2 * γ ^ (K_fold - 2)) * absSum xs := by ring
          _ = (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs := by rw [hγK]
      have hfrac : γ ^ 2 * ((1 / (1 - 2 * γ)) * |xs.sum|) = (γ ^ 2 / (1 - 2 * γ)) * |xs.sum| := by
        ring
      linarith [hrec_bd, h1, h2, hpow_eq, hfrac]
    -- Final rounding `fl p sHat` adds at most `u * |sHat| ≤ u * (|xs.sum| + |sHat - xs.sum|)`.
    have hfl_err : |fl p sHat - sHat| ≤ u * (|xs.sum| + |sHat - xs.sum|) := by
      have h1 := abs_fl_sub_le p sHat
      have h2 : |sHat| ≤ |xs.sum| + |sHat - xs.sum| := by
        simpa [add_sub_cancel] using abs_add_le xs.sum (sHat - xs.sum)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hu)
    have htri : |fl p sHat - xs.sum| ≤ |fl p sHat - sHat| + |sHat - xs.sum| := by
      simpa [sub_add_sub_cancel] using abs_add_le (fl p sHat - sHat) (sHat - xs.sum)
    have hcomb : |fl p sHat - xs.sum| ≤ u * |xs.sum| + (1 + u) * |sHat - xs.sum| := by linarith
    have hfinal := mul_le_mul_of_nonneg_left hpre_err (by linarith : (0 : K) ≤ 1 + u)
    change |fl p sHat - xs.sum| ≤
      (u + (1 + u) * γ ^ 2 / (1 - 2 * γ)) * |xs.sum| +
        (1 + u) * (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs
    have hmul_eq : (1 + u) * (γ ^ 2 / (1 - 2 * γ) * |xs.sum| + (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs) =
        ((1 + u) * γ ^ 2 / (1 - 2 * γ)) * |xs.sum| +
          (1 + u) * (2 : K) ^ (K_fold - 2) * γ ^ K_fold * absSum xs := by ring
    linarith

/-- **Exact Error-Free Product `TwoProd` (Dekker 1971 / ORO 2005 Algorithm 3.1):**
In unbounded-exponent `p`-bit binary arithmetic, `(x, y) = (fl p (a * b), a * b - fl p (a * b))`
is an exact error-free product whose error `y` is always itself a `p`-bit float. -/
def twoProd (p : ℕ) (a b : K) : K × K :=
  let x := fl p (a * b)
  (x, a * b - x)

/-- Exactness and `IsFloat p` representability of `twoProd` for all `p ≥ 1`. -/
theorem twoProd_exact {p : ℕ} (hp : 1 ≤ p) {a b : K} (ha : IsFloat p a) (hb : IsFloat p b) :
    let (x, y) := twoProd p a b
    x + y = a * b ∧ IsFloat p x ∧ IsFloat p y ∧ |y| ≤ unitRoundoff p * |a * b| := by
  dsimp only [twoProd]
  refine ⟨by ring, isFloat_fl hp (a * b), ?_, ?_⟩
  · obtain ⟨ma, ea, hma, rfl⟩ := ha
    obtain ⟨mb, eb, hmb, rfl⟩ := hb
    set prod := ((ma : K) * 2 ^ ea) * ((mb : K) * 2 ^ eb)
    have hprod_grid : prod = ((ma * mb : ℤ) : K) * 2 ^ (ea + eb) := by
      simp only [prod]; push_cast; rw [zpow_add₀ two_ne_zero]; ring
    obtain ⟨_, ⟨k, hk⟩⟩ := fl_preserves_grid (p := p) hp ⟨ma * mb, hprod_grid⟩
    rcases eq_or_ne prod 0 with h0 | hne
    · rw [h0, fl_zero, sub_self]; exact isFloat_zero p
    have hmab_lt : |(ma * mb : ℤ)| < (2 : ℤ) ^ (2 * p) := by
      rw [abs_mul, two_mul, pow_add]
      have h1 : 0 ≤ |ma| := abs_nonneg ma
      have h2 : 0 ≤ |mb| := abs_nonneg mb
      nlinarith
    have hprod_lt : |prod| < (2 : K) ^ (ea + eb + (2 * p : ℤ)) := by
      rw [hprod_grid, abs_mul, abs_of_pos (two_zpow_pos (K := K) (ea + eb))]
      have hmK : |((ma * mb : ℤ) : K)| < (2 : K) ^ (2 * p) := by exact_mod_cast hmab_lt
      calc |((ma * mb : ℤ) : K)| * 2 ^ (ea + eb)
          < (2 : K) ^ (2 * p) * 2 ^ (ea + eb) :=
            mul_lt_mul_of_pos_right hmK (two_zpow_pos (K := K) (ea + eb))
        _ = (2 : K) ^ (ea + eb + (2 * p : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
    have hlog_lt : Int.log 2 |prod| < ea + eb + (2 * p : ℤ) :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (abs_pos.mpr hne)).mp hprod_lt
    have hulp_le : ulpExp p prod ≤ ea + eb + (p : ℤ) := by unfold ulpExp; omega
    have herr_le : |prod - fl p prod| ≤ (2 : K) ^ (ea + eb + (p : ℤ)) / 2 := by
      rw [abs_sub_comm]
      exact (abs_fl_sub_le_half_ulp p prod).trans
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hulp_le) (by norm_num))
    have hpow_lt : (2 : K) ^ (ea + eb + (p : ℤ)) / 2 < (2 : K) ^ p * (2 : K) ^ (ea + eb) := by
      have heq : (2 : K) ^ (ea + eb + (p : ℤ)) = (2 : K) ^ p * (2 : K) ^ (ea + eb) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring
      have hpos_prod : (0 : K) < (2 : K) ^ p * (2 : K) ^ (ea + eb) :=
        mul_pos (pow_pos (by norm_num : (0 : K) < 2) p) (two_zpow_pos (K := K) (ea + eb))
      rw [heq]; linarith
    have hpos := two_zpow_pos (K := K) (ea + eb)
    have hmul : |(k : K)| * 2 ^ (ea + eb) < (2 : K) ^ p * 2 ^ (ea + eb) := by
      calc |(k : K)| * 2 ^ (ea + eb) = |(k : K) * 2 ^ (ea + eb)| := by rw [abs_mul, abs_of_pos hpos]
        _ = |prod - fl p prod| := by rw [← hk]
        _ < (2 : K) ^ p * 2 ^ (ea + eb) := lt_of_le_of_lt herr_le hpow_lt
    have hk_lt : |k| < (2 : ℤ) ^ p := by
      have : |(k : K)| < (2 : K) ^ p := lt_of_mul_lt_mul_right hmul hpos.le
      exact_mod_cast this
    exact ⟨k, ea + eb, hk_lt, hk⟩
  · rw [abs_sub_comm]; exact abs_fl_sub_le p (a * b)

/-- Expand two lists `xs, ys` into the exact `TwoProd` term-and-error list `[p₁, e₁, ..., pₙ, eₙ]`. -/
def twoProdList (p : ℕ) : List K → List K → List K
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    let (x, y) := twoProd p a b
    x :: y :: twoProdList p as bs

/-- Exact inner product `∑ x_i * y_i`. -/
def exactDot : List K → List K → K
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + exactDot as bs

/-- Absolute inner product `∑ |x_i * y_i|`. -/
def absDot : List K → List K → K
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => |a * b| + absDot as bs

/-- **Ogita–Rump–Oishi (2005) `DotK` (Algorithm 5.3):**
Transforms `∑ x_i y_i` into a `2n`-element error-free sum via `twoProdList` and evaluates it
with `sumK` (`Dot2` is `K = 2`). -/
def dotK (p : ℕ) (k : ℕ) (xs ys : List K) : K :=
  sumK p k (twoProdList p xs ys)

/-- Properties of `twoProdList`: length `2 * min`, exact sum `exactDot`, all `IsFloat p`, and
`absSum ≤ (1 + 2 * u) * absDot`. -/
theorem twoProdList_spec {p : ℕ} (hp : 1 ≤ p) (xs ys : List K)
    (hxs : ∀ x ∈ xs, IsFloat p x) (hys : ∀ y ∈ ys, IsFloat p y) :
    let zs := twoProdList p xs ys
    zs.length = 2 * min xs.length ys.length ∧
      zs.sum = exactDot xs ys ∧
      (∀ z ∈ zs, IsFloat p z) ∧
      absSum zs ≤ (1 + 2 * unitRoundoff p) * absDot xs ys := by
  induction xs generalizing ys with
  | nil => simp [twoProdList, exactDot, absDot, absSum]
  | cons a as ih =>
    cases ys with
    | nil => simp [twoProdList, exactDot, absDot, absSum]
    | cons b bs =>
      dsimp only [twoProdList, exactDot, absDot]
      have ha := hxs a (by simp)
      have hb := hys b (by simp)
      have htp := twoProd_exact hp ha hb
      dsimp only at htp
      have hih := ih bs (fun z hz => hxs z (by simp [hz])) (fun z hz => hys z (by simp [hz]))
      dsimp only at hih
      have hx_le : |(twoProd p a b).1| ≤ (1 + unitRoundoff p) * |a * b| := by
        have h1 : |(twoProd p a b).1| ≤ |(twoProd p a b).2| + |a * b| := by
          have : (twoProd p a b).1 = a * b - (twoProd p a b).2 := by linarith [htp.1]
          rw [this]; linarith [abs_sub (a * b) (twoProd p a b).2]
        linarith [htp.2.2.2]
      refine ⟨by simp only [List.length_cons, hih.1]; omega,
        by simp only [List.sum_cons, hih.2.1]; linarith [htp.1],
        ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact htp.2.1
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact htp.2.2.1
          · exact hih.2.2.1 z hz2
      · simp only [absSum, List.map_cons, List.sum_cons] at hih ⊢
        linarith [hx_le, htp.2.2.2, hih.2.2.2]

/-- **Ogita–Rump–Oishi (2005) Theorem 5.10 (`dotK_error_bound`):**
For `p ≥ 1`, `K ≥ 2`, and `p`-bit float vectors `xs, ys` with `m = 2 * min xs.length ys.length`,
`dotK p K xs ys` achieves **`K`-fold working precision** accuracy for the inner product
`exactDot xs ys`. -/
theorem dotK_error_bound {p : ℕ} (hp : 1 ≤ p) {K_fold : ℕ} (hK : 2 ≤ K_fold) (xs ys : List K)
    (hxs : ∀ x ∈ xs, IsFloat p x) (hys : ∀ y ∈ ys, IsFloat p y)
    (h2γ : 2 * ((1 + unitRoundoff (K := K) p) ^ (2 * min xs.length ys.length - 1) - 1) < 1) :
    let u := unitRoundoff (K := K) p
    let γ := (1 + u) ^ (2 * min xs.length ys.length - 1) - 1
    |dotK p K_fold xs ys - exactDot xs ys| ≤
      (u + (1 + u) * γ ^ 2 / (1 - 2 * γ)) * |exactDot xs ys| +
        (1 + u) * (2 : K) ^ (K_fold - 2) * γ ^ K_fold * (1 + 2 * u) * absDot xs ys := by
  have htp := twoProdList_spec hp xs ys hxs hys
  dsimp only at htp
  have hsk := sumK_error_bound hp hK (twoProdList p xs ys) htp.2.2.1 (by rwa [htp.1])
  dsimp only at hsk
  rw [htp.1, htp.2.1] at hsk
  have hcoeff : 0 ≤ (1 + unitRoundoff (K := K) p) * (2 : K) ^ (K_fold - 2) *
      ((1 + unitRoundoff (K := K) p) ^ (2 * min xs.length ys.length - 1) - 1) ^ K_fold := by
    have hu : 0 ≤ unitRoundoff (K := K) p := (two_zpow_pos (K := K) (-(p : ℤ))).le
    have hγ : 0 ≤ (1 + unitRoundoff (K := K) p) ^ (2 * min xs.length ys.length - 1) - 1 := by
      linarith [one_le_pow₀ (a := 1 + unitRoundoff (K := K) p)
        (n := 2 * min xs.length ys.length - 1) (by linarith)]
    positivity
  have hmul := mul_le_mul_of_nonneg_left htp.2.2.2 hcoeff
  unfold dotK
  linarith

/-! ## Section 4: Neumaier (1974) Improved Kahan–Babuška Summation -/

/-- Classical Kahan (1965) compensated summation step `(s, c) ↦ (s', c')`. -/
def kahanStep (p : ℕ) (s c x : K) : K × K :=
  let y := fl p (x - c)
  let t := fl p (s + y)
  let c' := fl p (fl p (t - s) - y)
  (t, c')

/-- Classical Kahan (1965) compensated summation over `xs`. -/
def kahanSum (p : ℕ) (xs : List K) : K :=
  (xs.foldl (fun st x => kahanStep p st.1 st.2 x) (0, 0)).1

/-- **Neumaier (1974) Improved Kahan–Babuška Step (`doi:10.1002/zamm.19740540106`):**
Uses a magnitude branch `|s| ≥ |x|` to guarantee exact error capture via `Fast-Two-Sum`,
eliminating Kahan's catastrophic failure when `|x| > |s|`. -/
def neumaierStep (p : ℕ) (s c x : K) : K × K :=
  let t := fl p (s + x)
  let e := if |x| ≤ |s| then fl p (fl p (s - t) + x) else fl p (fl p (x - t) + s)
  (t, fl p (c + e))

/-- Neumaier (1974) improved Kahan–Babuška summation over `xs`. -/
def neumaierSum (p : ℕ) : List K → K
  | [] => 0
  | x :: xs =>
    let (s, c) := xs.foldl (fun st y => neumaierStep p st.1 st.2 y) (x, 0)
    fl p (s + c)

/-- **Neumaier Inner Compensation Exactness (`neumaierStep_inner_exact`):**
For every `p ≥ 1` and `p`-bit floats `s, x` (regardless of whether `|x| ≤ |s|` or `|s| < |x|`),
Neumaier's branched compensation term equals the exact roundoff error `(s + x) - fl p (s + x)`
and agrees with `(twoSum p s x).2`! -/
theorem neumaierStep_inner_exact {p : ℕ} (hp : 1 ≤ p) {s x : K}
    (hs : IsFloat p s) (hx : IsFloat p x) :
    let t := fl p (s + x)
    (if |x| ≤ |s| then fl p (fl p (s - t) + x) else fl p (fl p (x - t) + s)) =
      (twoSum p s x).2 := by
  have hts := twoSum_exact hp hs hx
  dsimp only at hts ⊢
  have herr_eq : (twoSum p s x).2 = (s + x) - fl p (s + x) := by linarith [hts.1, hts.2.1]
  split_ifs with hle
  · have hfts := fastTwoSum_exact hp hs hx hle
    dsimp only [fastTwoSum] at hfts
    have h1 : fl p (s - fl p (s + x)) = -fl p (fl p (s + x) - s) := by
      rw [← fl_neg]; congr 1; ring
    have h2 : fl p (fl p (s - fl p (s + x)) + x) = fl p (x - fl p (fl p (s + x) - s)) := by
      rw [h1]; congr 1; ring
    rw [h2]
    linarith [hfts.1, hfts.2.1, herr_eq]
  · push Not at hle
    have hfts := fastTwoSum_exact hp hx hs hle.le
    dsimp only [fastTwoSum] at hfts
    have hcomm : x + s = s + x := add_comm x s
    rw [hcomm] at hfts
    have h1 : fl p (x - fl p (s + x)) = -fl p (fl p (s + x) - x) := by
      rw [← fl_neg]; congr 1; ring
    have h2 : fl p (fl p (x - fl p (s + x)) + s) = fl p (s - fl p (fl p (s + x) - x)) := by
      rw [h1]; congr 1; ring
    rw [h2]
    linarith [hfts.1, hfts.2.1, herr_eq]

/-- Equivalence between Neumaier's state `(s, c)` and `vecSum` + `recSum` on the error tail. -/
private theorem neumaier_foldl_eq_vecSum {p : ℕ} (hp : 1 ≤ p) (s c : K) (xs : List K)
    (hs : IsFloat p s) (hc : IsFloat p c) (hxs : ∀ x ∈ xs, IsFloat p x) :
    let st := xs.foldl (fun st y => neumaierStep p st.1 st.2 y) (s, c)
    let vs := vecSumAux p s xs
    st.1 = recSumAux p s xs ∧ st.2 = recSumAux p c vs.dropLast := by
  induction xs generalizing s c with
  | nil => simp [vecSumAux, recSumAux]
  | cons x tl ih =>
    simp only [List.foldl_cons, vecSumAux, recSumAux]
    have hx : IsFloat p x := hxs x (by simp)
    have hts := twoSum_exact hp hs hx
    dsimp only at hts
    have hne_tl : vecSumAux p (twoSum p s x).1 tl ≠ [] :=
      (vecSumAux_spec hp (twoSum p s x).1 tl hts.2.2.1 (fun z hz => hxs z (by simp [hz]))).1
    rw [List.dropLast_cons_of_ne_nil hne_tl]
    have hstep_fst : (neumaierStep p s c x).1 = (twoSum p s x).1 := by
      simp only [neumaierStep, hts.1]
    have hstep_snd : (neumaierStep p s c x).2 = fl p (c + (twoSum p s x).2) := by
      simp only [neumaierStep, neumaierStep_inner_exact hp hs hx]
    have hstep_eq : neumaierStep p s c x = ((twoSum p s x).1, fl p (c + (twoSum p s x).2)) :=
      Prod.ext hstep_fst hstep_snd
    rw [hstep_eq]
    have hih := ih (twoSum p s x).1 (fl p (c + (twoSum p s x).2))
      hts.2.2.1 (isFloat_fl hp _) (fun z hz => hxs z (by simp [hz]))
    dsimp only at hih
    refine ⟨?_, ?_⟩
    · rw [hih.1, hts.1]
    · rw [hih.2]; rfl

/-- **Neumaier (1974) Forward Error Bound (`neumaierSum_error_bound`):**
For any `p ≥ 1` and `p`-bit float list `xs` of length `n`, Neumaier's improved Kahan–Babuška
summation achieves doubled working precision:
`|neumaierSum p xs - xs.sum| ≤ u * |xs.sum| + (1 + u) * ((1 + u) ^ (n - 1) - 1) ^ 2 * absSum xs`. -/
theorem neumaierSum_error_bound {p : ℕ} (hp : 1 ≤ p) (xs : List K)
    (hxs : ∀ x ∈ xs, IsFloat p x) :
    let u := unitRoundoff (K := K) p
    let γ := (1 + u) ^ (xs.length - 1) - 1
    |neumaierSum p xs - xs.sum| ≤ u * |xs.sum| + (1 + u) * γ ^ 2 * absSum xs := by
  set u := unitRoundoff (K := K) p
  have hu : 0 ≤ u := (two_zpow_pos (K := K) (-(p : ℤ))).le
  cases xs with
  | nil => simp [neumaierSum, absSum]
  | cons x tl =>
    simp only [neumaierSum, List.length_cons, Nat.add_sub_cancel]
    have hx := hxs x (by simp)
    have htl : ∀ z ∈ tl, IsFloat p z := fun z hz => hxs z (by simp [hz])
    have heq := neumaier_foldl_eq_vecSum hp x 0 tl hx (isFloat_zero p) htl
    have hvs := vecSumAux_spec hp x tl hx htl
    dsimp only at heq hvs
    set st := tl.foldl (fun st y => neumaierStep p st.1 st.2 y) (x, 0)
    set vs := vecSumAux p x tl
    have hsplit : vs.dropLast ++ [vs.getLast hvs.1] = vs := List.dropLast_append_getLast hvs.1
    have hsum_split : vs.dropLast.sum + st.1 = (x :: tl).sum := by
      rw [heq.1, ← hvs.2.2.2.2.2, ← List.sum_singleton (x := vs.getLast hvs.1),
        ← List.sum_append, hsplit, hvs.2.2.1, List.sum_cons]
    have hc_err : |st.2 - vs.dropLast.sum| ≤ ((1 + u) ^ tl.length - 1) * absSum vs.dropLast := by
      have hrec := (recSumAux_error_and_bound p (0 : K) vs.dropLast).1
      rw [heq.2]
      have hlen_le : vs.dropLast.length ≤ tl.length := by
        rw [List.length_dropLast, hvs.2.1]; omega
      have hpow_le : (1 + u) ^ vs.dropLast.length - 1 ≤ (1 + u) ^ tl.length - 1 := by
        linarith [pow_le_pow_right₀ (by linarith : (1 : K) ≤ 1 + u) hlen_le]
      have h0 : |(0 : K)| + absSum vs.dropLast = absSum vs.dropLast := by simp
      rw [zero_add, h0] at hrec
      exact hrec.trans (mul_le_mul_of_nonneg_right hpow_le (absSum_nonneg _))
    have htail_bd : absSum vs.dropLast ≤ ((1 + u) ^ tl.length - 1) * absSum (x :: tl) := by
      simpa [absSum, List.map_cons, List.sum_cons] using hvs.2.2.2.2.1
    have hγ : 0 ≤ (1 + u) ^ tl.length - 1 := by
      linarith [one_le_pow₀ (a := 1 + u) (n := tl.length) (by linarith)]
    have hpre_err : |(st.1 + st.2) - (x :: tl).sum| ≤
        ((1 + u) ^ tl.length - 1) ^ 2 * absSum (x :: tl) := by
      have hdiff : st.1 + st.2 - (x :: tl).sum = st.2 - vs.dropLast.sum := by linarith [hsum_split]
      rw [hdiff]
      have hmul := mul_le_mul_of_nonneg_left htail_bd hγ
      linarith [hc_err, hmul, sq ((1 + u) ^ tl.length - 1)]
    have hfl_err : |fl p (st.1 + st.2) - (st.1 + st.2)| ≤
        u * (|(x :: tl).sum| + |(st.1 + st.2) - (x :: tl).sum|) := by
      have h1 := abs_fl_sub_le p (st.1 + st.2)
      have h2 : |st.1 + st.2| ≤ |(x :: tl).sum| + |(st.1 + st.2) - (x :: tl).sum| := by
        simpa [add_sub_cancel] using abs_add_le (x :: tl).sum ((st.1 + st.2) - (x :: tl).sum)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hu)
    have htri : |fl p (st.1 + st.2) - (x :: tl).sum| ≤
        |fl p (st.1 + st.2) - (st.1 + st.2)| + |(st.1 + st.2) - (x :: tl).sum| := by
      simpa [sub_add_sub_cancel] using abs_add_le (fl p (st.1 + st.2) - (st.1 + st.2))
        ((st.1 + st.2) - (x :: tl).sum)
    have hmul_u := mul_le_mul_of_nonneg_left hpre_err (by linarith : (0 : K) ≤ 1 + u)
    linarith

/-! ## Section 5: Priest (1991) Doubly Compensated & Expansion Summation -/

/-- **Priest (1991) Doubly Compensated Summation Step (`doi:10.1109/arith.1991.145549`):**
Performs two cascaded error-free transforms `(y, u) = twoSum p c x`, `(t, v) = twoSum p s y`,
combines the residuals `z = fl p (u + v)`, and re-normalizes `(s', c') = twoSum p t z`. -/
def priestStep (p : ℕ) (s c x : K) : K × K :=
  let (y, u) := twoSum p c x
  let (t, v) := twoSum p s y
  let z := fl p (u + v)
  twoSum p t z

/-- Priest (1991) doubly compensated summation over a list `xs`. -/
def priestSum (p : ℕ) : List K → K
  | [] => 0
  | x :: xs =>
    let (s, c) := xs.foldl (fun st y => priestStep p st.1 st.2 y) (x, 0)
    fl p (s + c)

/-- **Priest (1991) Exact Step Defect Identity (`priestStep_defect_identity`):**
For `p ≥ 1` and `p`-bit floats `s, c, x`, the total error introduced by `priestStep p s c x`
is solely the rounding defect `fl p (u + v) - (u + v)` of adding the two first-order roundoff
residuals `u` and `v`, bounded by `unitRoundoff p * (|u| + |v|)` (second-order `O(u²)`!). -/
theorem priestStep_defect_identity {p : ℕ} (hp : 1 ≤ p) {s c x : K}
    (hs : IsFloat p s) (hc : IsFloat p c) (hx : IsFloat p x) :
    let (y, u) := twoSum p c x
    let (_, v) := twoSum p s y
    let (s', c') := priestStep p s c x
    IsFloat p s' ∧ IsFloat p c' ∧
      s' + c' = s + c + x + (fl p (u + v) - (u + v)) ∧
      |(s' + c') - (s + c + x)| ≤ unitRoundoff p * (|u| + |v|) ∧
      |u| ≤ unitRoundoff p * (|c| + |x|) ∧
      |v| ≤ unitRoundoff p * (|s| + (1 + unitRoundoff p) * (|c| + |x|)) := by
  have h1 := twoSum_exact hp hc hx
  dsimp only at h1
  set y := (twoSum p c x).1
  set u := (twoSum p c x).2
  have h2 := twoSum_exact hp hs h1.2.2.1
  dsimp only at h2
  set t := (twoSum p s y).1
  set v := (twoSum p s y).2
  have h3 := twoSum_exact hp h2.2.2.1 (isFloat_fl hp (u + v))
  dsimp only at h3
  have hu_pos : 0 ≤ unitRoundoff (K := K) p := (two_zpow_pos (K := K) (-(p : ℤ))).le
  have hu_bd : |u| ≤ unitRoundoff p * (|c| + |x|) := by
    have heq : u = (c + x) - fl p (c + x) := by linarith [h1.1, h1.2.1]
    rw [heq, abs_sub_comm]
    exact (abs_fl_sub_le p (c + x)).trans (mul_le_mul_of_nonneg_left (abs_add_le c x) hu_pos)
  have hy_bd : |y| ≤ (1 + unitRoundoff p) * (|c| + |x|) := by
    have : y = (c + x) - u := by linarith [h1.2.1]
    rw [this]; linarith [abs_sub (c + x) u, abs_add_le c x, hu_bd]
  have hv_bd : |v| ≤ unitRoundoff p * (|s| + (1 + unitRoundoff p) * (|c| + |x|)) := by
    have heq : v = (s + y) - fl p (s + y) := by linarith [h2.1, h2.2.1]
    rw [heq, abs_sub_comm]
    have hsy : |s + y| ≤ |s| + (1 + unitRoundoff p) * (|c| + |x|) := by
      linarith [abs_add_le s y, hy_bd]
    exact (abs_fl_sub_le p (s + y)).trans (mul_le_mul_of_nonneg_left hsy hu_pos)
  refine ⟨h3.2.2.1, h3.2.2.2.1, ?_, ?_, hu_bd, hv_bd⟩
  · change (twoSum p t (fl p (u + v))).1 + (twoSum p t (fl p (u + v))).2 =
      s + c + x + (fl p (u + v) - (u + v))
    linarith [h1.2.1, h2.2.1, h3.2.1]
  · change |(twoSum p t (fl p (u + v))).1 + (twoSum p t (fl p (u + v))).2 - (s + c + x)| ≤
      unitRoundoff p * (|u| + |v|)
    have hdiff : (twoSum p t (fl p (u + v))).1 + (twoSum p t (fl p (u + v))).2 - (s + c + x) =
        fl p (u + v) - (u + v) := by linarith [h1.2.1, h2.2.1, h3.2.1]
    rw [hdiff]
    exact (abs_fl_sub_le p (u + v)).trans (mul_le_mul_of_nonneg_left (abs_add_le u v) hu_pos)

/-- Helper: concrete `fl 4` evaluations on `ℚ` for verifying contrast witnesses. -/
private theorem fl4_eval_65 : fl 4 (65 : ℚ) = 64 := by
  have hlog : Int.log 2 |(65 : ℚ)| = 6 := by
    have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(65 : ℚ)|)).mp
      (by norm_num : (2 : ℚ) ^ (6 : ℤ) ≤ |(65 : ℚ)|)
    have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(65 : ℚ)|)).mp
      (by norm_num : |(65 : ℚ)| < (2 : ℚ) ^ (7 : ℤ))
    omega
  have hulp : ulpExp 4 (65 : ℚ) = 3 := by unfold ulpExp; rw [hlog]; norm_num
  have hflr : ⌊(65 : ℚ) / (2 : ℚ) ^ (3 : ℤ)⌋ = 8 := by apply Int.floor_eq_iff.mpr; norm_num
  unfold fl; rw [hulp]; unfold rne; rw [hflr]; norm_num

private theorem fl4_eval_63 : fl 4 (63 : ℚ) = 64 := by
  have hlog : Int.log 2 |(63 : ℚ)| = 5 := by
    have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(63 : ℚ)|)).mp
      (by norm_num : (2 : ℚ) ^ (5 : ℤ) ≤ |(63 : ℚ)|)
    have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(63 : ℚ)|)).mp
      (by norm_num : |(63 : ℚ)| < (2 : ℚ) ^ (6 : ℤ))
    omega
  have hulp : ulpExp 4 (63 : ℚ) = 2 := by unfold ulpExp; rw [hlog]; norm_num
  have hflr : ⌊(63 : ℚ) / (2 : ℚ) ^ (2 : ℤ)⌋ = 15 := by apply Int.floor_eq_iff.mpr; norm_num
  unfold fl; rw [hulp]; unfold rne; rw [hflr]; norm_num

/-- **Priest (1991) Arbitrary-Precision Expansion Sum (`priestExpansionSum`):**
Accumulates `xs` into a compressed ordered non-overlapping expansion via `growExpansion` and
`compressExpansion`, achieving exact representation and condition-number-independent
1-ulp top-component accuracy. -/
def priestExpansionSum (p : ℕ) (xs : List K) : List K :=
  compressExpansion p (xs.foldl (growExpansion p) [])

/-- **Priest (1991) Expansion Sum Specification (`priestExpansionSum_spec`):**
For any `p ≥ 1` and `p`-bit float list `xs`, `priestExpansionSum p xs` is a compressed ordered
non-overlapping `p`-bit expansion of `xs.sum` of length `≤ xs.length`. If it ends with nonzero
`top`, then `|xs.sum - top| < 2 ^ lsb(top) ≤ |top|`. -/
theorem priestExpansionSum_spec {p : ℕ} (hp : 1 ≤ p) (xs : List K) (hxs : ∀ x ∈ xs, IsFloat p x) :
    IsOrderedNonoverlapping p xs.sum (priestExpansionSum p xs) ∧
      IsNonoverlappingExpansion p xs.sum (priestExpansionSum p xs) ∧
      (∀ z ∈ (priestExpansionSum p xs).dropLast, z ≠ 0) := by
  have hnil : IsOrderedNonoverlapping p (0 : K) ([] : List K) :=
    ⟨rfl, by simp, List.Pairwise.nil⟩
  have hfold := (expansionSum_spec hp hnil hxs rfl).1
  rw [zero_add] at hfold
  have hcomp := compressExpansion_spec hp hfold
  dsimp only at hcomp
  exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.2⟩

end SummationAlgorithms

/-! ## Section 6: Concrete Verified Contrast Witnesses (Kahan vs. Neumaier vs. Priest vs. `Sum2`) -/

/-- **Concrete Kahan Failure vs. Neumaier / Priest / `Sum2` Exactness Witness:**
At `p = 4` (`u = 1 / 16`) on `xs = [1, 64, 1, -64]` (exact sum `2`), naive recursive summation
returns `0` (100% loss) and classical Kahan summation also returns `0` (losing both `1`s because
`|64| > |1|` defeats Kahan's fixed-order compensation), whereas Neumaier '74, Priest '91 doubly
compensated summation, and Ogita–Rump–Oishi `Sum2` all return exact `2`. -/
theorem kahan_fails_neumaier_exact_witness :
    let xs : List ℚ := [1, 64, 1, -64]
    xs.sum = 2 ∧
      recSum 4 xs = 0 ∧
      kahanSum 4 xs = 0 ∧
      neumaierSum 4 xs = 2 ∧
      sum2 4 xs = 2 ∧
      priestSum 4 xs = 2 := by
  have hp : 1 ≤ (4 : ℕ) := by decide
  have hf0 : IsFloat 4 (0 : ℚ) := isFloat_zero 4
  have hf1 : IsFloat 4 (1 : ℚ) := ⟨1, 0, by decide, by norm_num⟩
  have hf2 : IsFloat 4 (2 : ℚ) := ⟨1, 1, by decide, by norm_num⟩
  have hf64 : IsFloat 4 (64 : ℚ) := ⟨1, 6, by decide, by norm_num⟩
  have hfm64 : IsFloat 4 (-64 : ℚ) := isFloat_neg hf64
  have hfl0 : fl 4 (0 : ℚ) = 0 := fl_zero 4
  have hfl1 : fl 4 (1 : ℚ) = 1 := fl_eq_self hp hf1
  have hfl2 : fl 4 (2 : ℚ) = 2 := fl_eq_self hp hf2
  have hflm1 : fl 4 (-1 : ℚ) = -1 := fl_eq_self hp (isFloat_neg hf1)
  have hfl64 : fl 4 (64 : ℚ) = 64 := fl_eq_self hp hf64
  have hflm64 : fl 4 (-64 : ℚ) = -64 := fl_eq_self hp hfm64
  have hflm63 : fl 4 (-63 : ℚ) = -64 := by rw [fl_neg, fl4_eval_63]
  have hts1_64 : twoSum 4 (1 : ℚ) 64 = (64, 1) := by
    have h := twoSum_exact hp hf1 hf64
    dsimp only at h
    have h1 : (twoSum 4 (1 : ℚ) 64).1 = 64 := by
      rw [h.1, show (1 : ℚ) + 64 = 65 by norm_num, fl4_eval_65]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts64_1 : twoSum 4 (64 : ℚ) 1 = (64, 1) := by
    have h := twoSum_exact hp hf64 hf1
    dsimp only at h
    have h1 : (twoSum 4 (64 : ℚ) 1).1 = 64 := by
      rw [h.1, show (64 : ℚ) + 1 = 65 by norm_num, fl4_eval_65]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts64_m64 : twoSum 4 (64 : ℚ) (-64) = (0, 0) := by
    have h := twoSum_exact hp hf64 hfm64
    dsimp only at h
    have h1 : (twoSum 4 (64 : ℚ) (-64)).1 = 0 := by
      rw [h.1, show (64 : ℚ) + (-64) = 0 by norm_num, hfl0]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts0_64 : twoSum 4 (0 : ℚ) 64 = (64, 0) := by
    have h := twoSum_exact hp hf0 hf64
    dsimp only at h
    have h1 : (twoSum 4 (0 : ℚ) 64).1 = 64 := by rw [h.1, zero_add, hfl64]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts1_1 : twoSum 4 (1 : ℚ) 1 = (2, 0) := by
    have h := twoSum_exact hp hf1 hf1
    dsimp only at h
    have h1 : (twoSum 4 (1 : ℚ) 1).1 = 2 := by rw [h.1, show (1 : ℚ) + 1 = 2 by norm_num, hfl2]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts64_0 : twoSum 4 (64 : ℚ) 0 = (64, 0) := by
    have h := twoSum_exact hp hf64 hf0
    dsimp only at h
    have h1 : (twoSum 4 (64 : ℚ) 0).1 = 64 := by rw [h.1, add_zero, hfl64]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts64_2 : twoSum 4 (64 : ℚ) 2 = (64, 2) := by
    have h := twoSum_exact hp hf64 hf2
    dsimp only at h
    have h66 : fl 4 (66 : ℚ) = 64 := by
      have hlog : Int.log 2 |(66 : ℚ)| = 6 := by
        have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(66 : ℚ)|)).mp
          (by norm_num : (2 : ℚ) ^ (6 : ℤ) ≤ |(66 : ℚ)|)
        have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(66 : ℚ)|)).mp
          (by norm_num : |(66 : ℚ)| < (2 : ℚ) ^ (7 : ℤ))
        omega
      have hulp : ulpExp 4 (66 : ℚ) = 3 := by unfold ulpExp; rw [hlog]; norm_num
      have hflr : ⌊(66 : ℚ) / (2 : ℚ) ^ (3 : ℤ)⌋ = 8 := by apply Int.floor_eq_iff.mpr; norm_num
      unfold fl; rw [hulp]; unfold rne; rw [hflr]; norm_num
    have h1 : (twoSum 4 (64 : ℚ) 2).1 = 64 := by
      rw [h.1, show (64 : ℚ) + 2 = 66 by norm_num, h66]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts2_m64 : twoSum 4 (2 : ℚ) (-64) = (-64, 2) := by
    have h := twoSum_exact hp hf2 hfm64
    dsimp only at h
    have h62 : fl 4 (62 : ℚ) = 64 := by
      have hlog : Int.log 2 |(62 : ℚ)| = 5 := by
        have h1 := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(62 : ℚ)|)).mp
          (by norm_num : (2 : ℚ) ^ (5 : ℤ) ≤ |(62 : ℚ)|)
        have h2 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num : (0 : ℚ) < |(62 : ℚ)|)).mp
          (by norm_num : |(62 : ℚ)| < (2 : ℚ) ^ (6 : ℤ))
        omega
      have hulp : ulpExp 4 (62 : ℚ) = 2 := by unfold ulpExp; rw [hlog]; norm_num
      have hflr : ⌊(62 : ℚ) / (2 : ℚ) ^ (2 : ℤ)⌋ = 15 := by apply Int.floor_eq_iff.mpr; norm_num
      unfold fl; rw [hulp]; unfold rne; rw [hflr]; norm_num; decide
    have hm62 : fl 4 (-62 : ℚ) = -64 := by rw [fl_neg, h62]
    have h1 : (twoSum 4 (2 : ℚ) (-64)).1 = -64 := by
      rw [h.1, show (2 : ℚ) + (-64) = -62 by norm_num, hm62]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  have hts0_2 : twoSum 4 (0 : ℚ) 2 = (2, 0) := by
    have h := twoSum_exact hp hf0 hf2
    dsimp only at h
    have h1 : (twoSum 4 (0 : ℚ) 2).1 = 2 := by rw [h.1, zero_add, hfl2]
    ext
    · exact h1
    · linarith [h.2.1, h1]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · -- `recSum 4 [1, 64, 1, -64] = 0`
    simp only [recSum, recSumAux]
    rw [show (1 : ℚ) + 64 = 65 by norm_num, fl4_eval_65,
      show (64 : ℚ) + 1 = 65 by norm_num, fl4_eval_65,
      show (64 : ℚ) + (-64) = 0 by norm_num, hfl0]
  · -- `kahanSum 4 [1, 64, 1, -64] = 0`
    simp only [kahanSum, List.foldl_cons, List.foldl_nil, kahanStep]
    rw [show (1 : ℚ) - 0 = 1 by norm_num, hfl1, show (0 : ℚ) + 1 = 1 by norm_num, hfl1,
      show (1 : ℚ) - 0 = 1 by norm_num, hfl1, show (1 : ℚ) - 1 = 0 by norm_num, hfl0,
      show (64 : ℚ) - 0 = 64 by norm_num, hfl64, show (1 : ℚ) + 64 = 65 by norm_num, fl4_eval_65,
      show (64 : ℚ) - 1 = 63 by norm_num, fl4_eval_63, show (64 : ℚ) - 64 = 0 by norm_num, hfl0,
      show (1 : ℚ) - 0 = 1 by norm_num, hfl1, show (64 : ℚ) + 1 = 65 by norm_num, fl4_eval_65,
      show (64 : ℚ) - 64 = 0 by norm_num, hfl0, show (0 : ℚ) - 1 = -1 by norm_num, hflm1,
      show (-64 : ℚ) - (-1) = -63 by norm_num, hflm63,
      show (64 : ℚ) + (-64) = 0 by norm_num, hfl0]
  · -- `neumaierSum 4 [1, 64, 1, -64] = 2`
    simp only [neumaierSum, List.foldl_cons, List.foldl_nil, neumaierStep]
    rw [show (1 : ℚ) + 64 = 65 by norm_num, fl4_eval_65]
    have hc1 : ¬ |(64 : ℚ)| ≤ |(1 : ℚ)| := by norm_num
    simp only [hc1, ↓reduceIte]
    rw [show (64 : ℚ) - 64 = 0 by norm_num, hfl0, show (0 : ℚ) + 1 = 1 by norm_num, hfl1,
      show (0 : ℚ) + 1 = 1 by norm_num, hfl1,
      show (64 : ℚ) + 1 = 65 by norm_num, fl4_eval_65]
    have hc2 : |(1 : ℚ)| ≤ |(64 : ℚ)| := by norm_num
    simp only [hc2, ↓reduceIte]
    rw [show (64 : ℚ) - 64 = 0 by norm_num, hfl0, show (0 : ℚ) + 1 = 1 by norm_num, hfl1,
      show (1 : ℚ) + 1 = 2 by norm_num, hfl2,
      show (64 : ℚ) + (-64) = 0 by norm_num, hfl0]
    have hc3 : |(-64 : ℚ)| ≤ |(64 : ℚ)| := by norm_num
    simp only [hc3, ↓reduceIte]
    rw [show (64 : ℚ) - 0 = 64 by norm_num, hfl64, show (64 : ℚ) + (-64) = 0 by norm_num, hfl0,
      show (2 : ℚ) + 0 = 2 by norm_num, hfl2, show (0 : ℚ) + 2 = 2 by norm_num, hfl2]
  · -- `sum2 4 [1, 64, 1, -64] = 2`
    simp only [sum2, sumK, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, vecSumIter, vecSum, vecSumAux]
    rw [hts1_64, hts64_1, hts64_m64]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      recSum, recSumAux]
    rw [show (1 : ℚ) + 1 = 2 by norm_num, hfl2, show (2 : ℚ) + 0 = 2 by norm_num, hfl2,
      show (2 : ℚ) + 0 = 2 by norm_num, hfl2]
  · -- `priestSum 4 [1, 64, 1, -64] = 2`
    simp only [priestSum, List.foldl_cons, List.foldl_nil, priestStep]
    rw [hts0_64, hts1_64, show (0 : ℚ) + 1 = 1 by norm_num, hfl1, hts64_1,
      hts1_1, hts64_2, show (0 : ℚ) + 2 = 2 by norm_num, hfl2, hts64_2,
      hts2_m64, hts64_m64, show (2 : ℚ) + 0 = 2 by norm_num, hfl2, hts0_2,
      show (2 : ℚ) + 0 = 2 by norm_num, hfl2]

end PNP.PriestAndSumKVectorTransformCore
