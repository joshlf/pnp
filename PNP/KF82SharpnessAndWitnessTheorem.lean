/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KF82MaximizationAndIntegrationEquivCore

/-!
# Ko–Friedman (1982): Sharpness Contrasts and Executable Dyadic Witnesses

This module establishes three structural sharpness results explaining the exact hypotheses and
boundaries of Ker-I Ko and Harvey Friedman, *"Computational complexity of real functions"*,
*Theoretical Computer Science* **20**(3):323–352, 1982 (`doi:10.1016/s0304-3975(82)80003-0`),
followed by four executable `decide`-checked dyadic witnesses:

1. **Landscape Separation (`kf82_bisection_unconditional_vs_max_int`):**
   Unconditional `P`-time bisection root-finding (both approximate roots for every sign-changing
   `SignedPolyTimeRealFn` and exact `PolyTimeReal` roots under `HasPolyInverseModulus`) contrasts
   sharply with `P = NP ↔ ∀ f, PolyTimeIntervalMax f` and `FP = #P ↔ ∀ f, PolyTimeIndefIntegral f`,
   together with the implication hierarchy `(∀ f, PolyTimeIndefIntegral f) → (∀ f, PolyTimeIntervalMax f)`.
2. **Modulus-of-Continuity Necessity (`kf82_non_poly_modulus_breaks_grid_bound`):**
   An explicit exponentially narrow spike `expSpikeFn k` of height `1` supported strictly inside
   `(2^{-(2^k + 1)}, 2^{-2^k})` evaluates to `0` at EVERY point of every polynomial-resolution
   dyadic grid `j / 2^{c (k + 1)^d}` for all sufficiently large `k`, proving that Ko–Friedman's
   polynomial modulus of continuity is strictly necessary for grid-based maximization and integration.
3. **Argmax Non-Uniqueness vs. Unique Max Value (`kf82_flat_plateau_argmax_nonunique`):**
   An explicit `PolyTimeRealFn` (`doublePeakFn`) has a unique `PolyTimeGlobalMax` (`1 / 2`), yet
   attains it at both `1 / 4` and `3 / 4` (separated by `1 / 2`) with arbitrarily small `±ε` linear
   tilts flipping the unique maximizer discontinuously between `1 / 4` and `3 / 4`.
4. **Executable `decide`-Checked Witnesses:**
   Four concrete witnesses covering 4-micro-interval tent max/integral, 4-panel Riemann-sum error,
   4-step dyadic bisection of `3x - 1`, and the double-peak sharpness witness.
-/

set_option autoImplicit false

namespace PNP.KF82SharpnessAndWitnessTheorem

open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.CuttingPlanesWordArith hiding core_fst_of core_snd_of core_tailW_of core_isNil_of
  core_consBit_of
open PNP.KF82DyadicRealAndPolyFnCore
open PNP.KF82MaximizationAndIntegrationEquivCore

/-! ## Section 1: Sharpness Contrast 1 — Unconditional Bisection vs. Maximization & Integration -/

/-- **Sharpness Contrast 1 (`kf82_bisection_unconditional_vs_max_int`):**
Unites the three regimes of Ko–Friedman (1982) in a single landscape theorem:
1. Unconditional `P`-time approximate root-finding for every sign-changing `SignedPolyTimeRealFn`,
2. Unconditional `P`-time exact `PolyTimeReal` root-finding under `HasPolyInverseModulus`,
3. Exact equivalence `P = NP ↔ ∀ f : PolyTimeRealFn, PolyTimeIntervalMax f`,
4. Exact equivalence `FP = #P ↔ ∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f`,
5. Polynomial-time integration implies polynomial-time maximization (mirroring `FP = #P → P = NP`). -/
theorem kf82_bisection_unconditional_vs_max_int :
    (∀ f : SignedPolyTimeRealFn, HasSignChange f →
      ∃ (rootW : Word → Word) (x : Nat → KFDyadic), PolyWordFn rootW ∧
        (∀ n : Nat, rootW (List.replicate n true) = encodeDyadic (x n)) ∧
        (∀ n : Nat, 0 ≤ (x n).toRat ∧ (x n).toRat ≤ 1) ∧
        (∀ n r : Nat, |(f.approxEval (x n) r).toRat| ≤
          (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ r)) ∧
    (∀ f : SignedPolyTimeRealFn, HasSignChange f → HasPolyInverseModulus f →
      ∃ r : DyadicReal, IsRoot f r ∧ PolyTimeReal r) ∧
    ((∀ L : Lang, InNP L → InP L) ↔ (∀ f : PolyTimeRealFn, PolyTimeIntervalMax f)) ∧
    ((∀ g : Word → Nat, InSharpP g → InFP g) ↔ (∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f)) ∧
    ((∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f) →
      (∀ f : PolyTimeRealFn, PolyTimeIntervalMax f)) := by
  refine ⟨kf82_bisection_approx_root_in_p, kf82_bisection_root_in_p,
    kf82_p_eq_np_iff_poly_maximization, kf82_fp_eq_sharpp_iff_poly_integration, ?_⟩
  intro hInt
  have hFP : ∀ g : Word → Nat, InSharpP g → InFP g :=
    kf82_fp_eq_sharpp_iff_poly_integration.mpr hInt
  have hPNP : ∀ L : Lang, InNP L → InP L := fp_eq_sharpP_implies_p_eq_np hFP
  exact kf82_p_eq_np_iff_poly_maximization.mp hPNP

/-! ## Section 2: Sharpness Contrast 2 — Modulus-of-Continuity Necessity -/

/-- Exponentially narrow unit-height spike supported strictly inside `(2^{-(2^k + 1)}, 2^{-2^k})`,
peaking at `3 / 2^{2^k + 2}` with value `1`. -/
def expSpikeFn (k : Nat) (x : ℚ) : ℚ :=
  if (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) < x ∧ x < (1 : ℚ) / (2 : ℚ) ^ (2 ^ k) then
    (2 : ℚ) ^ (2 ^ k + 2) *
      min (x - (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1)) ((1 : ℚ) / (2 : ℚ) ^ (2 ^ k) - x)
  else 0

/-- Exact dyadic peak point `3 / 2^{2^k + 2}` of `expSpikeFn k`. -/
def expSpikePeak (k : Nat) : KFDyadic :=
  kfOfNatPow2 3 (2 ^ k + 2)

/-- `expSpikeFn k` stays within `[0, 1]` everywhere on `ℚ`. -/
theorem expSpikeFn_bounds (k : Nat) (x : ℚ) :
    0 ≤ expSpikeFn k x ∧ expSpikeFn k x ≤ 1 := by
  unfold expSpikeFn
  split_ifs with h
  · rcases h with ⟨hlo, hhi⟩
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 ^ k + 2) := two_pow_rat_pos _
    have hmin0 : 0 ≤ min (x - (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1))
        ((1 : ℚ) / (2 : ℚ) ^ (2 ^ k) - x) := le_min (by linarith) (by linarith)
    refine ⟨mul_nonneg (le_of_lt hpos) hmin0, ?_⟩
    have hwidth : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k) - (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) =
        (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) := by
      rw [pow_succ]; ring
    have hmin_le : min (x - (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1))
        ((1 : ℚ) / (2 : ℚ) ^ (2 ^ k) - x) ≤ (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by
      have hhalf : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) + (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) =
          (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) := by
        have : 2 ^ k + 2 = (2 ^ k + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rcases le_total (x - (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1))
          ((1 : ℚ) / (2 : ℚ) ^ (2 ^ k) - x) with h1 | h2
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h2]; linarith
    have hmul := mul_le_mul_of_nonneg_left hmin_le (le_of_lt hpos)
    have h1 : (2 : ℚ) ^ (2 ^ k + 2) * ((1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2)) = 1 :=
      mul_one_div_cancel (two_pow_rat_ne_zero _)
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- `expSpikePeak k` lies in `[0, 1]` and attains the exact maximum `expSpikeFn k = 1`. -/
theorem expSpikeFn_at_peak (k : Nat) :
    0 ≤ (expSpikePeak k).toRat ∧ (expSpikePeak k).toRat ≤ 1 ∧
    expSpikeFn k (expSpikePeak k).toRat = 1 := by
  have hpeak : (expSpikePeak k).toRat = (3 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by
    simp [expSpikePeak, kfOfNatPow2]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 ^ k + 2) := two_pow_rat_pos _
  have h2 : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) = (2 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by
    have : 2 ^ k + 2 = (2 ^ k + 1) + 1 := by omega
    rw [this, pow_succ]; ring
  have h4 : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k) = (4 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by
    rw [pow_add]; norm_num; ring
  have hlo : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) < (expSpikePeak k).toRat := by
    rw [hpeak, h2]; exact div_lt_div_of_pos_right (by norm_num) hpos
  have hhi : (expSpikePeak k).toRat < (1 : ℚ) / (2 : ℚ) ^ (2 ^ k) := by
    rw [hpeak, h4]; exact div_lt_div_of_pos_right (by norm_num) hpos
  have hle1 : (expSpikePeak k).toRat ≤ 1 := by
    have h1 : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k) ≤ 1 := by
      rw [div_le_one (two_pow_rat_pos _)]
      exact_mod_cast Nat.one_le_pow (2 ^ k) 2 (by decide)
    linarith
  refine ⟨by rw [hpeak]; exact div_nonneg (by norm_num) (le_of_lt hpos), hle1, ?_⟩
  unfold expSpikeFn
  simp only [hlo, hhi, and_self, ↓reduceIte]
  rw [hpeak, h2, h4]
  have hd1 : (3 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) - (2 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) =
      (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by ring
  have hd2 : (4 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) - (3 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) =
      (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by ring
  rw [hd1, hd2, min_self]
  exact mul_one_div_cancel (two_pow_rat_ne_zero _)

/-- Any dyadic grid point `j / 2^m` with `m ≤ 2^k` misses the support `(2^{-(2^k + 1)}, 2^{-2^k})`
and evaluates `expSpikeFn k (j / 2^m) = 0`. -/
theorem expSpikeFn_zero_on_coarse_grid (k m j : Nat) (hm : m ≤ 2 ^ k) :
    expSpikeFn k ((j : ℚ) / (2 : ℚ) ^ m) = 0 := by
  unfold expSpikeFn
  split_ifs with h
  · exfalso
    rcases h with ⟨hlo, hhi⟩
    have hj_pos : 0 < j := by
      cases j with
      | zero =>
          simp only [Nat.cast_zero, zero_div] at hlo
          have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) :=
            div_pos zero_lt_one (two_pow_rat_pos _)
          linarith
      | succ _ => exact Nat.succ_pos _
    have hge1 : (1 : ℚ) / (2 : ℚ) ^ m ≤ (j : ℚ) / (2 : ℚ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj_pos) (le_of_lt (two_pow_rat_pos m))
    have hinv : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k) ≤ (1 : ℚ) / (2 : ℚ) ^ m :=
      inv_pow2_le_of_le hm
    linarith
  · rfl

private theorem linear_le_pow2_half : ∀ q : Nat, 8 ≤ q → q + 1 ≤ 2 ^ (q / 2) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
      intro hq
      by_cases h10 : q < 10
      · have hcases : q = 8 ∨ q = 9 := by omega
        rcases hcases with rfl | rfl <;> decide
      · have hprev := ih (q - 2) (by omega) (by omega)
        have hdiv : q / 2 = (q - 2) / 2 + 1 := by omega
        rw [hdiv, Nat.pow_succ]
        omega

/-- Elementary exponential-dominates-polynomial lemma: for all `c, d : Nat`, there exists `k₀` such
that `c * (k + 1) ^ d < 2 ^ k` for all `k ≥ k₀`. -/
theorem poly_lt_two_pow (c d : Nat) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, c * (k + 1) ^ d < 2 ^ k := by
  set s := d + 2
  set Q := 2 * (s + 4)
  refine ⟨max (s * Q) (s * (c + 1)), fun k hk => ?_⟩
  set q := k / s
  have hqQ : Q ≤ q := by
    have h1 : s * Q ≤ k := le_trans (le_max_left _ _) hk
    exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hqc : c + 1 ≤ q := by
    have h1 : s * (c + 1) ≤ k := le_trans (le_max_right _ _) hk
    exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hq8 : 8 ≤ q := by omega
  have hsq : s ≤ q / 2 := by omega
  have hs_pow : s ≤ 2 ^ (q / 2) :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsq)
  have hq_pow : q + 1 ≤ 2 ^ (q / 2) := linear_le_pow2_half q hq8
  have hk_le : k + 1 ≤ s * (q + 1) := by
    have hmod := Nat.div_add_mod k s
    have hlt := Nat.mod_lt k (by omega : 0 < s)
    have hmul : s * (q + 1) = s * q + s := Nat.mul_succ s q
    dsimp only [q] at hmul ⊢
    omega
  have hk_pow : k + 1 ≤ 2 ^ q := by
    calc k + 1 ≤ s * (q + 1) := hk_le
      _ ≤ 2 ^ (q / 2) * 2 ^ (q / 2) := Nat.mul_le_mul hs_pow hq_pow
      _ = 2 ^ (q / 2 + q / 2) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hc_lt : c < 2 ^ q := lt_of_lt_of_le (by omega : c < q) (le_of_lt Nat.lt_two_pow_self)
  have hkd : (k + 1) ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left hk_pow d
  have hprod : c * (k + 1) ^ d < 2 ^ q * (2 ^ q) ^ d := by
    have hpos : 0 < (2 ^ q) ^ d := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
    calc c * (k + 1) ^ d ≤ c * (2 ^ q) ^ d := Nat.mul_le_mul_left c hkd
      _ < 2 ^ q * (2 ^ q) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpos
  have hexp : 2 ^ q * (2 ^ q) ^ d = 2 ^ ((d + 1) * q) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1; ring
  have hle_k : (d + 1) * q ≤ k := by
    have h1 : (d + 1) * q ≤ s * q := Nat.mul_le_mul_right q (by omega)
    exact le_trans h1 (Nat.mul_div_le k s)
  exact lt_of_lt_of_le (hexp ▸ hprod) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle_k)

/-- **Sharpness Contrast 2 (`kf82_non_poly_modulus_breaks_grid_bound`):**
For EVERY polynomial grid resolution `m(k) = c * (k + 1)^d`, there exists `k₀` such that for all
`k ≥ k₀`:
1. `expSpikeFn k` attains maximum `1` at `expSpikePeak k ∈ [0, 1]`,
2. EVERY grid sample `j / 2^{m(k)}` evaluates `expSpikeFn k (j / 2^{m(k)}) = 0` (so the grid-sample
   maximum is `0`, missing the true maximum by `1`), and
3. `expSpikeFn k` violates the polynomial continuity modulus `m(k)` at points `2^{-(2^k + 1)}` and
   `expSpikePeak k` (distance `2^{-(2^k + 2)} ≤ 2^{-m(k)}` yet value jump `= 1`). -/
theorem kf82_non_poly_modulus_breaks_grid_bound (c d : Nat) :
    ∃ k₀ : Nat, ∀ k ≥ k₀,
      let m := c * (k + 1) ^ d
      expSpikeFn k (expSpikePeak k).toRat = 1 ∧
      (∀ j : Nat, j < 2 ^ m → expSpikeFn k ((j : ℚ) / (2 : ℚ) ^ m) = 0) ∧
      ∃ x y : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        |x - y| ≤ (1 : ℚ) / (2 : ℚ) ^ m ∧
        |expSpikeFn k x - expSpikeFn k y| = 1 := by
  obtain ⟨k₀, hk₀⟩ := poly_lt_two_pow c d
  refine ⟨k₀, fun k hk => ?_⟩
  set m := c * (k + 1) ^ d
  have hm : m ≤ 2 ^ k := le_of_lt (hk₀ k hk)
  refine ⟨(expSpikeFn_at_peak k).2.2, fun j _ => expSpikeFn_zero_on_coarse_grid k m j hm, ?_⟩
  refine ⟨(1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1), (expSpikePeak k).toRat,
    div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _)),
    (div_le_one (two_pow_rat_pos _)).mpr (by exact_mod_cast Nat.one_le_pow _ 2 (by decide)),
    (expSpikeFn_at_peak k).1, (expSpikeFn_at_peak k).2.1, ?_, ?_⟩
  · have hpeak : (expSpikePeak k).toRat = (3 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by
      simp [expSpikePeak, kfOfNatPow2]
    have h2 : (1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1) = (2 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) := by
      have : 2 ^ k + 2 = (2 ^ k + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpeak, h2]
    have hsub : (2 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) - (3 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2) =
        -((1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 2)) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _)))]
    exact inv_pow2_le_of_le (by omega)
  · have hleft : expSpikeFn k ((1 : ℚ) / (2 : ℚ) ^ (2 ^ k + 1)) = 0 := by
      unfold expSpikeFn; simp
    rw [hleft, (expSpikeFn_at_peak k).2.2]
    norm_num

/-! ## Section 3: Sharpness Contrast 3 — Non-Uniqueness of Argmax vs. Unique Max Value -/

/-- Exact piecewise-linear double-peak function on `[0, 1]`:
two symmetric tents peaking at `1 / 4` and `3 / 4` with height `1 / 2` and slope `±2`, vanishing at
`0`, `1 / 2`, and `1`. -/
def doublePeakVal (x : ℚ) : ℚ :=
  if x ≤ 0 ∨ 1 ≤ x then 0
  else if x ≤ (1 : ℚ) / 2 then min (2 * x) (1 - 2 * x)
  else min (2 * x - 1) (2 - 2 * x)

/-- Exact dyadic evaluation of `doublePeakVal` at any `d : KFDyadic` (zero truncation error). -/
def doublePeakDyadic (d : KFDyadic) : KFDyadic :=
  if d.num ≤ 0 ∨ ((2 ^ d.prec : Nat) : Int) ≤ d.num then kfZero
  else
    let twoX : KFDyadic := ⟨2 * d.num, d.prec⟩
    let oneD : KFDyadic := kfOne
    let twoD : KFDyadic := ⟨2, 0⟩
    if 2 * d.num ≤ ((2 ^ d.prec : Nat) : Int) then
      let l := twoX
      let r := oneD.sub twoX
      if 4 * d.num ≤ ((2 ^ d.prec : Nat) : Int) then l else r
    else
      let l := twoX.sub oneD
      let r := twoD.sub twoX
      if 4 * d.num ≤ 3 * ((2 ^ d.prec : Nat) : Int) then l else r

/-- `doublePeakDyadic d` evaluates `doublePeakVal d.toRat` identically for every `d : KFDyadic`. -/
theorem doublePeakDyadic_toRat (d : KFDyadic) :
    (doublePeakDyadic d).toRat = doublePeakVal d.toRat := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ d.prec := two_pow_rat_pos d.prec
  have hle0 : d.num ≤ 0 ↔ d.toRat ≤ 0 := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
    rw [div_nonpos_iff]
    constructor
    · intro h; right; exact ⟨by exact_mod_cast h, le_of_lt hpos⟩
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact_mod_cast h1
  have hge1 : ((2 ^ d.prec : Nat) : Int) ≤ d.num ↔ 1 ≤ d.toRat := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat, one_le_div hpos]
    constructor <;> (intro h; exact_mod_cast h)
  have hhalf : 2 * d.num ≤ ((2 ^ d.prec : Nat) : Int) ↔ d.toRat ≤ (1 : ℚ) / 2 := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
    constructor
    · intro h; have hq : (2 : ℚ) * (d.num : ℚ) ≤ (2 : ℚ) ^ d.prec := by exact_mod_cast h
      linarith
    · intro h; have hq : ((2 * d.num : Int) : ℚ) ≤ (((2 ^ d.prec : Nat) : Int) : ℚ) := by
        push_cast; linarith
      exact_mod_cast hq
  have hqtr : 4 * d.num ≤ ((2 ^ d.prec : Nat) : Int) ↔ 2 * d.toRat ≤ 1 - 2 * d.toRat := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
    have h4 : 2 * ((d.num : ℚ) / (2 : ℚ) ^ d.prec) ≤ 1 - 2 * ((d.num : ℚ) / (2 : ℚ) ^ d.prec) ↔
        4 * (d.num : ℚ) ≤ (2 : ℚ) ^ d.prec := by
      have hnz := two_pow_rat_ne_zero d.prec
      constructor
      · intro h; have := mul_le_mul_of_nonneg_right h (le_of_lt hpos); field_simp [hnz] at this; linarith
      · intro h
        have h1 : (4 * (d.num : ℚ)) / (2 : ℚ) ^ d.prec ≤ 1 := (div_le_one hpos).mpr h
        have h2 : 4 * ((d.num : ℚ) / (2 : ℚ) ^ d.prec) = (4 * (d.num : ℚ)) / (2 : ℚ) ^ d.prec := by ring
        linarith
    rw [h4]
    constructor
    · intro h; exact_mod_cast h
    · intro h; have : ((4 * d.num : Int) : ℚ) ≤ (((2 ^ d.prec : Nat) : Int) : ℚ) := by
        push_cast; exact h
      exact_mod_cast this
  have h3qtr : 4 * d.num ≤ 3 * ((2 ^ d.prec : Nat) : Int) ↔ 2 * d.toRat - 1 ≤ 2 - 2 * d.toRat := by
    simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]
    have h4 : 2 * ((d.num : ℚ) / (2 : ℚ) ^ d.prec) - 1 ≤ 2 - 2 * ((d.num : ℚ) / (2 : ℚ) ^ d.prec) ↔
        4 * (d.num : ℚ) ≤ 3 * (2 : ℚ) ^ d.prec := by
      have hnz := two_pow_rat_ne_zero d.prec
      constructor
      · intro h; have := mul_le_mul_of_nonneg_right h (le_of_lt hpos); field_simp [hnz] at this; linarith
      · intro h
        have h1 : (4 * (d.num : ℚ)) / (2 : ℚ) ^ d.prec ≤ 3 := (div_le_iff₀ hpos).mpr h
        have h2 : 4 * ((d.num : ℚ) / (2 : ℚ) ^ d.prec) = (4 * (d.num : ℚ)) / (2 : ℚ) ^ d.prec := by ring
        linarith
    rw [h4]
    constructor
    · intro h; exact_mod_cast h
    · intro h; have : ((4 * d.num : Int) : ℚ) ≤ ((3 * ((2 ^ d.prec : Nat) : Int) : Int) : ℚ) := by
        push_cast; exact h
      exact_mod_cast this
  unfold doublePeakDyadic doublePeakVal
  by_cases hout : d.num ≤ 0 ∨ ((2 ^ d.prec : Nat) : Int) ≤ d.num
  · have hout' : d.toRat ≤ 0 ∨ 1 ≤ d.toRat := by
      rcases hout with h | h
      · left; exact hle0.mp h
      · right; exact hge1.mp h
    simp only [hout, hout', ↓reduceIte, kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero]
  · have hout' : ¬ (d.toRat ≤ 0 ∨ 1 ≤ d.toRat) := by
      intro h; apply hout
      rcases h with h | h
      · left; exact hle0.mpr h
      · right; exact hge1.mpr h
    simp only [hout, hout', ↓reduceIte]
    have h2x : (⟨2 * d.num, d.prec⟩ : KFDyadic).toRat = 2 * d.toRat := by
      simp [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]; ring
    by_cases hh : 2 * d.num ≤ ((2 ^ d.prec : Nat) : Int)
    · have hh' : d.toRat ≤ (1 : ℚ) / 2 := hhalf.mp hh
      simp only [hh, hh', ↓reduceIte]
      by_cases hq : 4 * d.num ≤ ((2 ^ d.prec : Nat) : Int)
      · have hq' := hqtr.mp hq
        simp only [hq, ↓reduceIte, min_eq_left hq', h2x]
      · have hq' : ¬ (2 * d.toRat ≤ 1 - 2 * d.toRat) := fun hc => hq (hqtr.mpr hc)
        simp only [hq, ↓reduceIte, min_eq_right (le_of_not_ge hq'),
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub, kfOne,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_one, h2x]
    · have hh' : ¬ (d.toRat ≤ (1 : ℚ) / 2) := fun hc => hh (hhalf.mpr hc)
      simp only [hh, hh', ↓reduceIte]
      by_cases hq : 4 * d.num ≤ 3 * ((2 ^ d.prec : Nat) : Int)
      · have hq' := h3qtr.mp hq
        simp only [hq, ↓reduceIte, min_eq_left hq',
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub, kfOne,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_one, h2x]
      · have hq' : ¬ (2 * d.toRat - 1 ≤ 2 - 2 * d.toRat) := fun hc => hq (h3qtr.mpr hc)
        simp only [hq, ↓reduceIte, min_eq_right (le_of_not_ge hq'),
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub, h2x]
        simp [KF82DyadicRealAndPolyFnCore.Dyadic.toRat]

/-- `doublePeakVal` lies in `[0, 1 / 2]` everywhere on `ℚ` and is `2`-Lipschitz on `ℚ`. -/
theorem doublePeakVal_bounds_and_lipschitz :
    (∀ x : ℚ, 0 ≤ doublePeakVal x ∧ doublePeakVal x ≤ (1 : ℚ) / 2) ∧
    (∀ x y : ℚ, |doublePeakVal x - doublePeakVal y| ≤ 2 * |x - y|) := by
  have hformula : ∀ x : ℚ,
      doublePeakVal x = max 0 ((1 : ℚ) / 2 - |2 * |x - (1 : ℚ) / 2| - (1 : ℚ) / 2|) := by
    intro x
    unfold doublePeakVal
    by_cases h0 : x ≤ 0
    · have ha1 : |x - (1 : ℚ) / 2| = (1 : ℚ) / 2 - x := by
        rw [abs_of_nonpos (by linarith)]; ring
      have ha2 : |2 * ((1 : ℚ) / 2 - x) - (1 : ℚ) / 2| = (1 : ℚ) / 2 - 2 * x := by
        rw [abs_of_nonneg (by linarith)]; ring
      have hor : x ≤ 0 ∨ 1 ≤ x := Or.inl h0
      simp only [hor, ↓reduceIte, ha1, ha2, max_eq_left (by linarith : (1 : ℚ) / 2 - ((1 : ℚ) / 2 - 2 * x) ≤ 0)]
    · by_cases h1 : 1 ≤ x
      · have ha1 : |x - (1 : ℚ) / 2| = x - (1 : ℚ) / 2 := abs_of_nonneg (by linarith)
        have ha2 : |2 * (x - (1 : ℚ) / 2) - (1 : ℚ) / 2| = 2 * x - (3 : ℚ) / 2 := by
          rw [abs_of_nonneg (by linarith)]; ring
        have hor : x ≤ 0 ∨ 1 ≤ x := Or.inr h1
        simp only [hor, ↓reduceIte, ha1, ha2, max_eq_left (by linarith : (1 : ℚ) / 2 - (2 * x - (3 : ℚ) / 2) ≤ 0)]
      · have hx0 : 0 < x := lt_of_not_ge h0
        have hx1 : x < 1 := lt_of_not_ge h1
        have hnor : ¬ (x ≤ 0 ∨ 1 ≤ x) := by intro hc; rcases hc with hc | hc <;> linarith
        simp only [hnor, ↓reduceIte]
        by_cases hh : x ≤ (1 : ℚ) / 2
        · simp only [hh, ↓reduceIte]
          have ha1 : |x - (1 : ℚ) / 2| = (1 : ℚ) / 2 - x := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [ha1]
          rcases le_total x ((1 : ℚ) / 4) with hq | hq
          · have ha2 : |2 * ((1 : ℚ) / 2 - x) - (1 : ℚ) / 2| = (1 : ℚ) / 2 - 2 * x := by
              rw [abs_of_nonneg (by linarith)]; ring
            rw [ha2, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · have ha2 : |2 * ((1 : ℚ) / 2 - x) - (1 : ℚ) / 2| = 2 * x - (1 : ℚ) / 2 := by
              rw [abs_of_nonpos (by linarith)]; ring
            rw [ha2, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · simp only [hh, ↓reduceIte]
          have ha1 : |x - (1 : ℚ) / 2| = x - (1 : ℚ) / 2 := abs_of_nonneg (by linarith)
          rw [ha1]
          rcases le_total x ((3 : ℚ) / 4) with hq | hq
          · have ha2 : |2 * (x - (1 : ℚ) / 2) - (1 : ℚ) / 2| = (3 : ℚ) / 2 - 2 * x := by
              rw [abs_of_nonpos (by linarith)]; ring
            rw [ha2, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · have ha2 : |2 * (x - (1 : ℚ) / 2) - (1 : ℚ) / 2| = 2 * x - (3 : ℚ) / 2 := by
              rw [abs_of_nonneg (by linarith)]; ring
            rw [ha2, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [hformula x]
    have hnn : 0 ≤ |2 * |x - (1 : ℚ) / 2| - (1 : ℚ) / 2| := abs_nonneg _
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · rw [hformula x, hformula y]
    have hmax_lip : ∀ a b : ℚ, |max 0 a - max 0 b| ≤ |a - b| := by
      intro a b
      rw [abs_le]
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]; exact abs_le.mp le_rfl
      · rw [max_eq_right ha, max_eq_left hb]
        have := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
        constructor <;> linarith
      · rw [max_eq_left ha, max_eq_right hb]
        have := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
        constructor <;> linarith
      · rw [max_eq_left ha, max_eq_left hb]; simp
    set ax := |x - (1 : ℚ) / 2|
    set ay := |y - (1 : ℚ) / 2|
    have h1 := hmax_lip ((1 : ℚ) / 2 - |2 * ax - (1 : ℚ) / 2|)
      ((1 : ℚ) / 2 - |2 * ay - (1 : ℚ) / 2|)
    have h2 : |((1 : ℚ) / 2 - |2 * ax - (1 : ℚ) / 2|) -
        ((1 : ℚ) / 2 - |2 * ay - (1 : ℚ) / 2|)| =
        |(|2 * ax - (1 : ℚ) / 2| - |2 * ay - (1 : ℚ) / 2|)| := by
      rw [show ((1 : ℚ) / 2 - |2 * ax - (1 : ℚ) / 2|) -
          ((1 : ℚ) / 2 - |2 * ay - (1 : ℚ) / 2|) =
          -(|2 * ax - (1 : ℚ) / 2| - |2 * ay - (1 : ℚ) / 2|) by ring, abs_neg]
    have h3 : |(|2 * ax - (1 : ℚ) / 2| - |2 * ay - (1 : ℚ) / 2|)| ≤
        |(2 * ax - (1 : ℚ) / 2) - (2 * ay - (1 : ℚ) / 2)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have h4 : |(2 * ax - (1 : ℚ) / 2) - (2 * ay - (1 : ℚ) / 2)| = 2 * |ax - ay| := by
      rw [show (2 * ax - (1 : ℚ) / 2) - (2 * ay - (1 : ℚ) / 2) = 2 * (ax - ay) by ring,
        abs_mul, abs_of_pos (by norm_num)]
    have h5 : |ax - ay| ≤ |x - y| := by
      simpa [ax, ay, sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (x - (1 : ℚ) / 2) (y - (1 : ℚ) / 2)
    linarith

private def doublePeakWord (p : Word) : Word :=
  let dW := fstWord p
  let numW := fstWord dW
  let precW := sndWord dW
  let p2W := mkIntB false (pow2NatB precW.length)
  let twoNum := mulIntB (encodeIntB 2) numW
  let fourNum := mulIntB (encodeIntB 4) numW
  let threeP2 := mulIntB (encodeIntB 3) p2W
  let twoX := pairWord twoNum precW
  let oneW := encodeDyadic kfOne
  let twoW := encodeDyadic ⟨2, 0⟩
  if leIntB numW (encodeIntB 0) || leIntB p2W numW then encodeDyadic kfZero
  else if leIntB twoNum p2W then
    if leIntB fourNum p2W then twoX else subDyadicW oneW twoX
  else
    if leIntB fourNum threeP2 then subDyadicW twoX oneW else subDyadicW twoW twoX

private theorem doublePeakWord_core : CorePolyTimeFn doublePeakWord := by
  have hdW : CorePolyTimeFn (fun p => fstWord p) := core_fst
  have hnum : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of hdW
  have hprec : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of hdW
  have hp2 : CorePolyTimeFn (fun p => mkIntB false (pow2NatB (sndWord (fstWord p)).length)) :=
    core_mkIntB_of (core_const [false]) (core_pow2NatB_of hprec)
  have h2n := core_mulIntB_of (core_const (encodeIntB 2)) hnum
  have h4n := core_mulIntB_of (core_const (encodeIntB 4)) hnum
  have h3p2 := core_mulIntB_of (core_const (encodeIntB 3)) hp2
  have h2x := core_pair h2n hprec
  have h1 := core_const (encodeDyadic kfOne)
  have h2 := core_const (encodeDyadic ⟨2, 0⟩)
  have hcondOut := core_orW (core_leIntB_of hnum (core_const (encodeIntB 0))) (core_leIntB_of hp2 hnum)
  have hcondHalf := core_leIntB_of h2n hp2
  have hcondL := core_leIntB_of h4n hp2
  have hcondR := core_leIntB_of h4n h3p2
  have hleft := core_iteBool hcondL h2x (core_subDyadicW_of h1 h2x)
  have hright := core_iteBool hcondR (core_subDyadicW_of h2x h1) (core_subDyadicW_of h2 h2x)
  exact (core_iteBool hcondOut (core_const (encodeDyadic kfZero))
    (core_iteBool hcondHalf hleft hright)).of_eq fun _ => rfl

private theorem doublePeakWord_spec (d : KFDyadic) (n : Nat) :
    doublePeakWord (pairWord (encodeDyadic d) (List.replicate n true)) =
      encodeDyadic (doublePeakDyadic d) := by
  dsimp only [doublePeakWord, doublePeakDyadic]
  rw [fstWord_pairWord]
  have hnum : fstWord (encodeDyadic d) = encodeIntB d.num := fstWord_pairWord _ _
  have hprec : sndWord (encodeDyadic d) = List.replicate d.prec true := sndWord_pairWord _ _
  rw [hnum, hprec, List.length_replicate]
  have hp2 : mkIntB false (pow2NatB d.prec) = encodeIntB ((2 ^ d.prec : Nat) : Int) := by
    rw [pow2NatB_eq_encodeNatB]
    have hsp := mkIntB_spec false (encodeNatB (2 ^ d.prec))
    rw [decodeNatB_encodeNatB] at hsp
    simpa using hsp
  have h2n : mulIntB (encodeIntB 2) (encodeIntB d.num) = encodeIntB (2 * d.num) := by
    have h := mulIntB_eq (encodeIntB 2) (encodeIntB d.num)
    rwa [(encodeIntB_spec 2).2, (encodeIntB_spec d.num).2] at h
  have h4n : mulIntB (encodeIntB 4) (encodeIntB d.num) = encodeIntB (4 * d.num) := by
    have h := mulIntB_eq (encodeIntB 4) (encodeIntB d.num)
    rwa [(encodeIntB_spec 4).2, (encodeIntB_spec d.num).2] at h
  have h3p2 : mulIntB (encodeIntB 3) (encodeIntB ((2 ^ d.prec : Nat) : Int)) =
      encodeIntB (3 * ((2 ^ d.prec : Nat) : Int)) := by
    have h := mulIntB_eq (encodeIntB 3) (encodeIntB ((2 ^ d.prec : Nat) : Int))
    rwa [(encodeIntB_spec 3).2, (encodeIntB_spec _).2] at h
  rw [hp2, h2n, h4n, h3p2]
  have hle_enc : ∀ a b : Int, leIntB (encodeIntB a) (encodeIntB b) = decide (a ≤ b) := by
    intro a b
    have h := leIntB_iff (encodeIntB a) (encodeIntB b) (encodeIntB_spec a).1 (encodeIntB_spec b).1
    rw [(encodeIntB_spec a).2, (encodeIntB_spec b).2] at h
    cases hb : leIntB (encodeIntB a) (encodeIntB b) <;> simp_all
  rw [hle_enc, hle_enc, hle_enc, hle_enc, hle_enc]
  have h2x_enc : pairWord (encodeIntB (2 * d.num)) (List.replicate d.prec true) =
      encodeDyadic ⟨2 * d.num, d.prec⟩ := rfl
  rw [h2x_enc, subDyadicW_spec, subDyadicW_spec, subDyadicW_spec]
  by_cases h0 : d.num ≤ 0
  · simp only [h0, true_or, decide_true, Bool.true_or, ↓reduceIte]
  · by_cases h1 : ((2 ^ d.prec : Nat) : Int) ≤ d.num
    · simp only [h0, h1, or_true, decide_false, decide_true, Bool.false_or, ↓reduceIte]
    · simp only [h0, h1, or_self, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 * d.num ≤ ((2 ^ d.prec : Nat) : Int)
      · simp only [h2, decide_true, ↓reduceIte]
        by_cases h4 : 4 * d.num ≤ ((2 ^ d.prec : Nat) : Int)
        · simp only [h4, decide_true, ↓reduceIte]
        · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : 4 * d.num ≤ 3 * ((2 ^ d.prec : Nat) : Int)
        · simp only [h3, decide_true, ↓reduceIte]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Constructive packaging of `doublePeakVal` as a `PolyTimeRealFn` with polynomial modulus
`m(n) = 1 * (n + 1) ^ 1 = n + 1`. -/
def doublePeakFn : PolyTimeRealFn where
  approxEval d _ := doublePeakDyadic d
  modC := 1
  modK := 1
  inRange d _ := by
    rw [doublePeakDyadic_toRat]
    have h := doublePeakVal_bounds_and_lipschitz.1 d.toRat
    exact ⟨h.1, by linarith⟩
  selfConsistent d n₁ n₂ _ _ := by
    simp only [sub_self, abs_zero]
    exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))
  uniformCont d₁ d₂ n k _ _ _ _ hdist := by
    rw [doublePeakDyadic_toRat, doublePeakDyadic_toRat]
    have hlip := doublePeakVal_bounds_and_lipschitz.2 d₁.toRat d₂.toRat
    have h2 : 2 * ((1 : ℚ) / (2 : ℚ) ^ (1 * (n + 1) ^ 1)) = (1 : ℚ) / (2 : ℚ) ^ n := by
      have hexp : 1 * (n + 1) ^ 1 = n + 1 := by ring
      rw [hexp, pow_succ]
      have hnz := two_pow_rat_ne_zero n
      field_simp [hnz]
    have hk_pos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
    linarith
  polyComputable := ⟨doublePeakWord, (polyWordFn_iff_corePolyTimeFn _).mpr doublePeakWord_core,
    doublePeakWord_spec⟩

/-- **Sharpness Contrast 3 (`kf82_flat_plateau_argmax_nonunique`):**
`doublePeakFn : PolyTimeRealFn` has a unique `PolyTimeGlobalMax` equal to `1 / 2`, yet attains this
maximum at two separated dyadic maximizers `x₁ = 1 / 4` and `x₂ = 3 / 4` (`|x₂ - x₁| = 1 / 2`), and
for every `ε > 0`, adding `ε * x` (respectively `-ε * x`) strictly favors `3 / 4` (respectively
`1 / 4`), demonstrating discontinuous argmax sensitivity under arbitrarily small perturbations. -/
theorem kf82_flat_plateau_argmax_nonunique :
    let x₁ := kfOfNatPow2 1 2
    let x₂ := kfOfNatPow2 3 2
    PolyTimeGlobalMax doublePeakFn ∧
    IsIntervalMax doublePeakFn kfZero kfOne (DyadicReal.ofDyadic KF82DyadicRealAndPolyFnCore.Dyadic.half) ∧
    (0 ≤ x₁.toRat ∧ x₁.toRat ≤ 1 ∧ 0 ≤ x₂.toRat ∧ x₂.toRat ≤ 1) ∧
    (∀ k : Nat, (doublePeakFn.approxEval x₁ k).toRat = (1 : ℚ) / 2 ∧
      (doublePeakFn.approxEval x₂ k).toRat = (1 : ℚ) / 2) ∧
    |x₂.toRat - x₁.toRat| = (1 : ℚ) / 2 ∧
    (∀ ε : ℚ, 0 < ε →
      doublePeakVal x₁.toRat + ε * x₁.toRat < doublePeakVal x₂.toRat + ε * x₂.toRat ∧
      doublePeakVal x₂.toRat - ε * x₂.toRat < doublePeakVal x₁.toRat - ε * x₁.toRat) := by
  intro x₁ x₂
  have hx1 : x₁.toRat = (1 : ℚ) / 4 := by simp [x₁, kfOfNatPow2]; norm_num
  have hx2 : x₂.toRat = (3 : ℚ) / 4 := by simp [x₂, kfOfNatPow2]; norm_num
  have hval1 : doublePeakVal x₁.toRat = (1 : ℚ) / 2 := by rw [hx1]; unfold doublePeakVal; norm_num
  have hval2 : doublePeakVal x₂.toRat = (1 : ℚ) / 2 := by rw [hx2]; unfold doublePeakVal; norm_num
  have hM : IsIntervalMax doublePeakFn kfZero kfOne
      (DyadicReal.ofDyadic KF82DyadicRealAndPolyFnCore.Dyadic.half) := by
    refine ⟨fun d k n _ _ => ?_, fun n k => ?_⟩
    · change (doublePeakDyadic d).toRat ≤ (1 : ℚ) / 2 ^ 1 + (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (2 : ℚ) ^ n
      rw [doublePeakDyadic_toRat]
      have hbd := (doublePeakVal_bounds_and_lipschitz.1 d.toRat).2
      have hhalf : (1 : ℚ) / 2 ^ 1 = (1 : ℚ) / 2 := by norm_num
      have h1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
      have h2 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n := div_pos zero_lt_one (two_pow_rat_pos n)
      linarith
    · refine ⟨x₁, by rw [hx1]; simp [kfZero], by rw [hx1]; simp [kfOne]; norm_num, ?_⟩
      change (1 : ℚ) / 2 ^ 1 ≤ (doublePeakDyadic x₁).toRat +
        (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ k
      rw [doublePeakDyadic_toRat, hval1]
      have hhalf : (1 : ℚ) / 2 ^ 1 = (1 : ℚ) / 2 := by norm_num
      have h1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n := div_pos zero_lt_one (two_pow_rat_pos n)
      have h2 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
      linarith
  refine ⟨⟨DyadicReal.ofDyadic KF82DyadicRealAndPolyFnCore.Dyadic.half, hM,
      polyTimeReal_ofDyadic _⟩,
    hM, ⟨by rw [hx1]; norm_num, by rw [hx1]; norm_num, by rw [hx2]; norm_num, by rw [hx2]; norm_num⟩,
    fun _ => ⟨by change (doublePeakDyadic x₁).toRat = _; rw [doublePeakDyadic_toRat, hval1],
      by change (doublePeakDyadic x₂).toRat = _; rw [doublePeakDyadic_toRat, hval2]⟩,
    by rw [hx1, hx2]; norm_num,
    fun ε hε => ⟨by rw [hval1, hval2, hx1, hx2]; linarith,
      by rw [hval1, hval2, hx1, hx2]; linarith⟩⟩

/-! ## Section 4: Executable `decide`-Checked Dyadic Witnesses -/

/-- Exact integer-scaled (`8 * f(t / 8)`) evaluator for a 4-micro-interval tent function on `[0, 1]`
with micro-tent width `1 / 4`, slope `2`, and peak height `1 / 4` (`= 2 / 8`) on each active slot
`active j = true`. -/
def microTent4Scaled8 (active : Nat → Bool) (t : Nat) : Nat :=
  if t = 0 ∨ 8 ≤ t then 0
  else
    let j := t / 2
    if active j then 2 * min (t - 2 * j) (2 * (j + 1) - t)
    else 0

/-- Executable `decide` witness 1: on 4 micro-intervals (`t / 8`, `t < 8`), `active = {0, 2}`
(2 active witnesses) attains exact peak height `2 / 8 = 1 / 4` at `t = 1` and `t = 5` and exact
8-panel Riemann sum `4 / 64 = 1 / 16` (`= 2 * (1/2) * (1/4) * (1/4)`), whereas `active = ∅`
(0 active witnesses) yields exact max `0` and exact 8-panel Riemann sum `0`. -/
theorem witness_tent_bump_max_and_integral_4 :
    let act2 : Nat → Bool := fun j => j == 0 || j == 2
    let act0 : Nat → Bool := fun _ => false
    let rSum64 := fun act => ((List.range 8).map (microTent4Scaled8 act)).sum
    let maxScaled8 := fun act => ((List.range 8).map (microTent4Scaled8 act)).foldl Nat.max 0
    microTent4Scaled8 act2 1 = 2 ∧
    microTent4Scaled8 act2 5 = 2 ∧
    maxScaled8 act2 = 2 ∧
    rSum64 act2 = 4 ∧
    maxScaled8 act0 = 0 ∧
    rSum64 act0 = 0 := by
  decide

/-- Executable `decide` witness 2: exact 4-panel left Riemann sum of `f(x) = x` on `[0, 1]`
computed in exact `KFDyadic` arithmetic (`∑_{j < 4} (1/4) · (j/4) = 6 / 16 = 3 / 8`), exact
integral `1 / 2 = 8 / 16`, and error `|6/16 - 8/16| = 2 / 16 = 1 / 8 ≤ 4 / 16 = 1 / 4`. -/
theorem witness_riemann_sum_error_bound_4 :
    let sumDyadic : KFDyadic :=
      ((List.range 4).map fun j => kfOfNatPow2 j 4).foldl
        KF82DyadicRealAndPolyFnCore.Dyadic.add kfZero
    sumDyadic.num * 8 = 3 * (2 ^ sumDyadic.prec : Int) ∧
    (sumDyadic.num * 2 - (2 ^ sumDyadic.prec : Int)).natAbs * 4 ≤ 2 ^ (sumDyadic.prec + 1) := by
  decide

/-- Executable `k`-step integer dyadic bisection of `g(x) = 3x - 1` at denominator `D`
(testing `0 ≤ 3 * mid - D`). -/
def bisectSteps3x1 (D : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | k + 1, (lo, hi) =>
      let mid := (lo + hi) / 2
      if D ≤ 3 * mid then bisectSteps3x1 D k (lo, mid) else bisectSteps3x1 D k (mid, hi)

/-- Executable `decide` witness 3: 4-step dyadic bisection on `g(x) = 3x - 1` over `[0, 1]`
(at denominator `16`) locates the root `1 / 3` inside `[5 / 16, 6 / 16]` (width `1 / 16`,
`g(5/16) = -1/16 ≤ 0 ≤ 2/16 = g(6/16)`, and `|5/16 - 1/3| = 1/48 ≤ 1/16`). -/
theorem witness_bisection_root_3x_minus_1 :
    let res := bisectSteps3x1 16 4 (0, 16)
    res = (5, 6) ∧
    res.2 - res.1 = 1 ∧
    3 * res.1 ≤ 16 ∧ 16 ≤ 3 * res.2 ∧
    ((3 * (res.1 : Int) - 16).natAbs : Nat) ≤ 3 := by
  decide

/-- Executable `decide` witness 4: exact `doublePeakDyadic` evaluations at `0, 1/4, 1/2, 3/4, 1`
confirming `f(1/4) = f(3/4) = 1/2`, `f(0) = f(1/2) = f(1) = 0`, and peak separation
`|3/4 - 1/4| = 2/4 = 1/2`. -/
theorem witness_double_peak_plateau_sharpness :
    let d0 := doublePeakDyadic (kfOfNatPow2 0 2)
    let d1 := doublePeakDyadic (kfOfNatPow2 1 2)
    let d2 := doublePeakDyadic (kfOfNatPow2 2 2)
    let d3 := doublePeakDyadic (kfOfNatPow2 3 2)
    let d4 := doublePeakDyadic (kfOfNatPow2 4 2)
    d0.num = 0 ∧
    d1.num * 2 = (2 ^ d1.prec : Int) ∧
    d2.num = 0 ∧
    d3.num * 2 = (2 ^ d3.prec : Int) ∧
    d4.num = 0 ∧
    ((3 : Int) - 1).natAbs * 2 = 4 := by
  decide

end PNP.KF82SharpnessAndWitnessTheorem
