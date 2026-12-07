/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wig83ThreeColorSqrtCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wigderson (1983) General `k`-Colorable `O(k · n^{1 - 1/(k - 1)})` Theorem & Sharpness Witnesses

Formalizes the general inductive `k`-coloring theorem of Avi Wigderson, *Improving the performance
guarantee for approximate graph coloring* (*J. ACM* 30(4):729–735, 1983, doi:10.1145/2157.2158;
*STOC '82*, pp. 325–329, doi:10.1145/800070.802207), together with concrete non-vacuity and
algorithmic sharpness witnesses:

1. **Exact Fractional-Power Thresholds & Bernoulli Induction (`Section 1`):**
   - `ceilWigBound k n := ⌈n^{1 - 1/(k - 1)}⌉` (defined computably via integer powers
     `n ^ (k - 2) ≤ t ^ (k - 1)`, coinciding with `ceilSqrt n` at `k = 3`).
   - Exact Bernoulli induction step (`wigderson_inductive_step_real`): using
     `(1 - δ) ^ m ≥ 1 - m * δ`, proves that peeling neighborhoods of size `≥ t` yields
     `((m + 1) * n * t ^ (-1 / m) + t) ≤ (m + 2) * n ^ (m / (m + 1))` whenever `t ≥ m + 1`, while
     for `t ≤ m` the small-`n` bound `n ≤ 2 * m ≤ (m + 2) ^ (m + 1)` closes via `greedyColor`.

2. **General Recursive `k`-Coloring Algorithm (`Section 2`):**
   - `wigdersonPeelLoop` factors the inner neighborhood-peeling loop from the structural induction
     on `k`.
   - `wigdersonKColor k G` (`k ≥ 2`): base `k = 2` runs `bipartiteTwoColor`; inductive step
     `k' + 3` peels high-degree neighborhoods recursively via `wigdersonKColor (k' + 2)` and
     cleans up the low-degree remainder via `greedyColor`.

3. **Flagship Wigderson (1983) Theorems (`Section 3`):**
   - `wigdersonKColor_isProper`: unconditional proper coloring for all `k` and all `G`.
   - `wigderson83_k_colorable_rpow`: `numColors ≤ k * n ^ (1 - 1 / (k - 1))` in `ℝ`.
   - `wigderson83_k_colorable_pow`: pure-`Nat` power form `numColors ^ (k - 1) ≤ k ^ (k - 1) * n ^ (k - 2)`.
   - `wigderson83_k_colorable_approx`: `numColors ≤ k * ceilWigBound k n ≤ (k + 1) * ceilWigBound k n`
     with uniform cubic step bound `steps ≤ (2 * k + 1) * n ^ 3`.

4. **Concrete Non-Vacuity Witnesses, Greedy Separation, & `Θ(√n)` Tightness (`Section 4`):**
   - Concrete `3`-colorable graphs: `cycle5Graph` (`C_5`), `completeTripartiteGraph` (`K_{3,3,3}`
     and `K_{5,5,6}` with `12 < 16` colors), and `petersenGraph` (`10` vertices, `3`-regular).
   - Adversarial greedy sharpness counterexample (`crownGraph m` on `2 * m` vertices and strictly
     `3`-chromatic `crownPlusTriangle m`): `greedyColor` uses `≥ m = Ω(n)` colors while
     `wigderson3Color` uses `≤ 3 * ceilSqrt (2 * m) = O(√n)` colors (`greedy_vs_wigderson3Color_separation`).
   - Algorithmic tightness witness (`tripartiteBlocksGraph s` = `s` disjoint copies of `K_{s,s,s}`
     on `n = 3 * s^2` vertices): `2 * s`-regular, strictly `3`-chromatic, and `wigderson3Color`
     uses between `2 * s` and `6 * s` colors (`Θ(√n)` matching the upper bound up to a constant!).
   - Exact `k = 2` vs `k = 3` complexity contrast (`twoColor_poly_decidable_certificate`).
-/

set_option autoImplicit false

namespace PNP.Wig83

/-! ## Section 1: Fractional-Power Ceiling Threshold & Bernoulli Induction Step -/

/-- Linear search helper finding the least `t ≥ cur` (within `fuel` steps) such that
`n ^ a ≤ t ^ b`. -/
def ceilPowFracAux (a b n cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 => if n ^ a ≤ cur ^ b then cur else ceilPowFracAux a b n (cur + 1) fuel

/-- Exact integer ceiling `⌈n^{1 - 1/(k - 1)}⌉` for Wigderson's `k`-coloring bound:
- `0` when `n = 0`;
- `1` when `k ≤ 2` and `n ≥ 1`;
- the least `t` with `n ^ (k - 2) ≤ t ^ (k - 1)` when `k ≥ 3`. -/
def ceilWigBound (k n : Nat) : Nat :=
  if n = 0 then 0
  else if k ≤ 2 then 1
  else ceilPowFracAux (k - 2) (k - 1) n 0 n

private theorem ceilPowFracAux_spec (a b n cur fuel : Nat)
    (hex : ∃ t, cur ≤ t ∧ t ≤ cur + fuel ∧ n ^ a ≤ t ^ b)
    (hprev : ∀ u < cur, u ^ b < n ^ a) :
    let t := ceilPowFracAux a b n cur fuel
    n ^ a ≤ t ^ b ∧ t ≤ cur + fuel ∧ cur ≤ t ∧ (∀ u < t, u ^ b < n ^ a) := by
  induction fuel generalizing cur with
  | zero =>
    simp only [ceilPowFracAux]
    rcases hex with ⟨t, h1, h2, h3⟩
    have ht : t = cur := by omega
    subst ht
    exact ⟨h3, Nat.le_refl _, Nat.le_refl _, hprev⟩
  | succ f ih =>
    simp only [ceilPowFracAux]
    split_ifs with hle
    · exact ⟨hle, by omega, Nat.le_refl _, hprev⟩
    · have hcur_lt : cur ^ b < n ^ a := Nat.lt_of_not_ge hle
      have hex' : ∃ t, cur + 1 ≤ t ∧ t ≤ cur + 1 + f ∧ n ^ a ≤ t ^ b := by
        rcases hex with ⟨t, h1, h2, h3⟩
        have hne : t ≠ cur := fun heq => hle (heq ▸ h3)
        exact ⟨t, by omega, by omega, h3⟩
      have hprev' : ∀ u < cur + 1, u ^ b < n ^ a := by
        intro u hu
        by_cases huc : u = cur
        · exact huc ▸ hcur_lt
        · exact hprev u (by omega)
      obtain ⟨h1, h2, h3, h4⟩ := ih (cur + 1) hex' hprev'
      exact ⟨h1, by omega, by omega, h4⟩

/-- `ceilWigBound k 0 = 0`. -/
@[simp] theorem ceilWigBound_zero (k : Nat) : ceilWigBound k 0 = 0 := by
  simp [ceilWigBound]

/-- `ceilWigBound 2 n = 1` for `n ≥ 1`. -/
theorem ceilWigBound_two {n : Nat} (hn : 1 ≤ n) : ceilWigBound 2 n = 1 := by
  have hne : n ≠ 0 := by omega
  simp [ceilWigBound, hne]

/-- Exact integer power characterization of `ceilWigBound k n` for `k ≥ 3` and `n ≥ 1`. -/
theorem ceilWigBound_spec {k n : Nat} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    1 ≤ ceilWigBound k n ∧
    ceilWigBound k n ≤ n ∧
    n ^ (k - 2) ≤ (ceilWigBound k n) ^ (k - 1) ∧
    (ceilWigBound k n - 1) ^ (k - 1) < n ^ (k - 2) := by
  have hne : n ≠ 0 := by omega
  have hnot2 : ¬ k ≤ 2 := by omega
  have hpow_le : n ^ (k - 2) ≤ n ^ (k - 1) := Nat.pow_le_pow_right hn (by omega)
  have hex : ∃ t, 0 ≤ t ∧ t ≤ 0 + n ∧ n ^ (k - 2) ≤ t ^ (k - 1) :=
    ⟨n, Nat.zero_le n, by omega, hpow_le⟩
  have hspec := ceilPowFracAux_spec (k - 2) (k - 1) n 0 n hex (fun _ hu => by omega)
  have hdef : ceilWigBound k n = ceilPowFracAux (k - 2) (k - 1) n 0 n := by
    simp [ceilWigBound, hne, hnot2]
  rw [hdef]
  obtain ⟨h1, h2, _, h4⟩ := hspec
  have ht_pos : 1 ≤ ceilPowFracAux (k - 2) (k - 1) n 0 n := by
    by_contra h0
    have heq0 : ceilPowFracAux (k - 2) (k - 1) n 0 n = 0 := by omega
    rw [heq0, Nat.zero_pow (by omega : 0 < k - 1)] at h1
    have hpow_pos : 0 < n ^ (k - 2) := Nat.pow_pos hn
    omega
  exact ⟨ht_pos, by omega, h1, h4 _ (by omega)⟩

/-- At `k = 3`, `ceilWigBound 3 n` coincides identically with `ceilSqrt n`. -/
theorem ceilWigBound_three (n : Nat) : ceilWigBound 3 n = ceilSqrt n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 1 ≤ n := by omega
    obtain ⟨h1, _, h3, h4⟩ := ceilWigBound_spec (k := 3) (by omega) hpos
    have hs1 : 1 ≤ ceilSqrt n := ceilSqrt_pos hpos
    have hs2 : n ≤ ceilSqrt n * ceilSqrt n := le_ceilSqrt_sq n
    have hs3 : (ceilSqrt n - 1) * (ceilSqrt n - 1) < n := ceilSqrt_sub_one_sq_lt hpos
    simp only [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, pow_one, sq] at h3 h4
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ceilWigBound 3 n ≤ ceilSqrt n - 1 := by omega
      have hmul : ceilWigBound 3 n * ceilWigBound 3 n ≤ (ceilSqrt n - 1) * (ceilSqrt n - 1) :=
        Nat.mul_le_mul hle hle
      omega
    · have hle : ceilSqrt n ≤ ceilWigBound 3 n - 1 := by omega
      have hmul : ceilSqrt n * ceilSqrt n ≤ (ceilWigBound 3 n - 1) * (ceilWigBound 3 n - 1) :=
        Nat.mul_le_mul hle hle
      omega

/-- Elementary Bernoulli inequality: for `0 ≤ x ≤ 1` and `m : Nat`, `1 - m * x ≤ (1 - x) ^ m`. -/
theorem bernoulli_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : Nat) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((k + 1 : Nat) : ℝ) * x
        = 1 - (k : ℝ) * x - x := by push_cast; ring
      _ ≤ (1 - (k : ℝ) * x) * (1 - x) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) * x * x := by positivity
          nlinarith
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (k + 1) := by rw [pow_succ]

/-- For `m ≥ 1` and `0 ≤ δ ≤ 1`, `(1 - δ) ^ (1 / m : ℝ) ≤ 1 - δ / m`. -/
private theorem rpow_inv_le_bernoulli {m : Nat} (hm : 1 ≤ m) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1 - δ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 1 - δ / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : 0 ≤ δ / (m : ℝ) := div_nonneg h0 (le_of_lt hm_pos)
  have hx1 : δ / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    exact le_trans h1 hm_ge1
  have hbern : 1 - δ ≤ (1 - δ / (m : ℝ)) ^ m := by
    have hb := bernoulli_sub_le hx0 hx1 m
    have hmul : (m : ℝ) * (δ / (m : ℝ)) = δ := mul_div_cancel₀ δ (ne_of_gt hm_pos)
    rwa [hmul] at hb
  have hbase_nonneg : 0 ≤ 1 - δ / (m : ℝ) := by linarith
  have h1d_nonneg : 0 ≤ 1 - δ := by linarith
  have hpow := Real.rpow_le_rpow h1d_nonneg hbern (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hrhs : ((1 - δ / (m : ℝ)) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = 1 - δ / (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg]
    have hmul1 : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp
    rw [hmul1, Real.rpow_one]
  rwa [hrhs] at hpow

/-- Elementary power growth lemma: `m ≤ 2 ^ m` for every natural number `m`. -/
private theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- If `a ^ k ≤ b ^ k` with `k ≠ 0` in `Nat`, then `a ≤ b`. -/
private theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : k ≠ 0) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hgt
  have hlt : b ^ k < a ^ k := Nat.pow_lt_pow_left (by omega : b < a) hk
  omega

/-- Small-`n` closure lemma for Wigderson's induction: when `t = ceilWigBound (m + 2) n ≤ m`
(`m ≥ 1`, `n ≥ 1`), `n ≤ (m + 2) ^ (m + 1)`, so even `n` colors satisfy Wigderson's bound
`(n : ℝ) ≤ (m + 2) * n ^ (m / (m + 1))`. -/
theorem wigderson_small_n_bound {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : ceilWigBound (m + 2) n ≤ m) :
    (n : ℝ) ≤ ((m + 2 : Nat) : ℝ) * (n : ℝ) ^ (((m : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) := by
  have hspec := ceilWigBound_spec (k := m + 2) (by omega) hn
  have hnm : n ^ m ≤ (ceilWigBound (m + 2) n) ^ (m + 1) := by
    simpa [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using hspec.2.2.1
  have hnm_le : n ^ m ≤ m ^ (m + 1) :=
    Nat.le_trans hnm (Nat.pow_le_pow_left ht (m + 1))
  have hm_pow_le : m ^ (m + 1) ≤ (2 * m) ^ m := by
    rw [Nat.pow_succ, Nat.mul_pow, Nat.mul_comm (m ^ m) m]
    exact Nat.mul_le_mul_right (m ^ m) (nat_le_two_pow m)
  have hn_le_2m : n ≤ 2 * m :=
    nat_le_of_pow_le_pow (by omega : m ≠ 0) (Nat.le_trans hnm_le hm_pow_le)
  have h2m_le : 2 * m ≤ (m + 2) ^ (m + 1) := by
    have hsq : 2 * m ≤ (m + 2) ^ 2 := by
      rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    exact Nat.le_trans hsq (Nat.pow_le_pow_right (by omega : 1 ≤ m + 2) (by omega : 2 ≤ m + 1))
  have hn_le_pow : n ≤ (m + 2) ^ (m + 1) := Nat.le_trans hn_le_2m h2m_le
  have hpow_nat : n ^ (m + 1) ≤ (m + 2) ^ (m + 1) * n ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm (n ^ m) n]
    exact Nat.mul_le_mul_right (n ^ m) hn_le_pow
  have hpow_real : ((n : ℝ) ^ (m + 1)) ≤ (((m + 2 : Nat) : ℝ) ^ (m + 1)) * ((n : ℝ) ^ m) := by
    exact_mod_cast hpow_nat
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := by positivity
  have hroot := Real.rpow_le_rpow (by positivity) hpow_real
    (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : Nat) : ℝ))
  have hlhs : ((n : ℝ) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
    have : ((m + 1 : Nat) : ℝ) * ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hrhs : ((((m + 2 : Nat) : ℝ) ^ (m + 1)) * ((n : ℝ) ^ m)) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) =
      ((m + 2 : Nat) : ℝ) * (n : ℝ) ^ (((m : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : ((m + 1 : Nat) : ℝ) * ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
      congr 1
      ring
  rwa [hlhs, hrhs] at hroot

/-- **Core Bernoulli Induction Step for Wigderson (1983) (`wigderson_inductive_step_real`):**
for `m ≥ 1`, `n ≥ 1`, and `t = ceilWigBound (m + 2) n ≥ m + 1`,
`(m + 1) * n * t ^ (-1 / m) + t ≤ (m + 2) * n ^ (m / (m + 1))`. -/
theorem wigderson_inductive_step_real {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : m + 1 ≤ ceilWigBound (m + 2) n) :
    let t := ceilWigBound (m + 2) n
    ((m + 1 : Nat) : ℝ) * (n : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) + (t : ℝ) ≤
      ((m + 2 : Nat) : ℝ) * (n : ℝ) ^ (((m : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) := by
  dsimp only
  set t := ceilWigBound (m + 2) n
  have hspec := ceilWigBound_spec (k := m + 2) (by omega) hn
  have hle_pow : n ^ m ≤ t ^ (m + 1) := by
    simpa [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using hspec.2.2.1
  have hlt_pow : (t - 1) ^ (m + 1) < n ^ m := by
    simpa [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using hspec.2.2.2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := by omega
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := by positivity
  set x : ℝ := (n : ℝ) ^ (((m : Nat) : ℝ) / ((m + 1 : Nat) : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
  -- Show (t - 1 : ℝ) < x ≤ t
  have hx_le_t : x ≤ (t : ℝ) := by
    have hpow_r : (n : ℝ) ^ m ≤ (t : ℝ) ^ (m + 1) := by exact_mod_cast hle_pow
    have hroot := Real.rpow_le_rpow (by positivity) hpow_r
      (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : Nat) : ℝ))
    have hlhs : ((n : ℝ) ^ m) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      dsimp only [x]; congr 1; ring
    have hrhs : ((t : ℝ) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = (t : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos)]
      have : ((m + 1 : Nat) : ℝ) * ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hlhs, hrhs] at hroot
  have ht1_lt_x : (t : ℝ) - 1 < x := by
    have hpow_r : ((t - 1 : Nat) : ℝ) ^ (m + 1) < (n : ℝ) ^ m := by exact_mod_cast hlt_pow
    have hcast : ((t - 1 : Nat) : ℝ) = (t : ℝ) - 1 := by
      have : 1 ≤ t := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast] at hpow_r
    have ht1_nonneg : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      linarith
    have hroot := Real.rpow_lt_rpow (by positivity) hpow_r
      (by positivity : (0 : ℝ) < 1 / ((m + 1 : Nat) : ℝ))
    have hlhs : (((t : ℝ) - 1) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = (t : ℝ) - 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht1_nonneg]
      have : ((m + 1 : Nat) : ℝ) * ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hrhs : ((n : ℝ) ^ m) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      dsimp only [x]; congr 1; ring
    rwa [hlhs, hrhs] at hroot
  set s : ℝ := x / (t : ℝ)
  set δ : ℝ := 1 - s
  have hs_pos : 0 < s := div_pos hx_pos ht_pos
  have hs_le1 : s ≤ 1 := (div_le_one ht_pos).mpr hx_le_t
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδ_lt_inv : δ < 1 / (t : ℝ) := by
    have h1 : (t : ℝ) * δ = (t : ℝ) - x := by
      dsimp only [δ, s]
      field_simp
    have h2 : (t : ℝ) - x < 1 := by linarith
    rw [lt_div_iff₀ ht_pos]
    linarith
  have hm1_le_t : ((m + 1 : Nat) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hm1_δ : ((m + 1 : Nat) : ℝ) * δ ≤ 1 := by
    have h1 : ((m + 1 : Nat) : ℝ) * δ ≤ (t : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hm1_le_t hδ0
    have h2 : (t : ℝ) * δ < 1 := by
      have := (lt_div_iff₀ ht_pos).mp hδ_lt_inv
      linarith
    linarith
  -- Key identity: (n : ℝ) * t ^ (-1 / m) = t * s * s ^ (1 / m)
  have hnt_eq : (n : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) =
      (t : ℝ) * (s * s ^ ((1 : ℝ) / (m : ℝ))) := by
    have hx_pow : x * x ^ ((1 : ℝ) / (m : ℝ)) = (n : ℝ) := by
      have hx1 : x = (n : ℝ) ^ (((m : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) := rfl
      have hxp : x ^ ((1 : ℝ) / (m : ℝ)) =
          (n : ℝ) ^ ((1 : ℝ) / ((m + 1 : Nat) : ℝ)) := by
        rw [hx1, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1
        field_simp
      rw [hx1, hxp, ← Real.rpow_add hn_pos]
      have hexp : ((m : Nat) : ℝ) / ((m + 1 : Nat) : ℝ) +
          (1 : ℝ) / ((m + 1 : Nat) : ℝ) = 1 := by
        push_cast; field_simp
      rw [hexp, Real.rpow_one]
    have hs_rpow : s ^ ((1 : ℝ) / (m : ℝ)) =
        x ^ ((1 : ℝ) / (m : ℝ)) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
      dsimp only [s]
      rw [Real.div_rpow (le_of_lt hx_pos) (le_of_lt ht_pos), div_eq_mul_inv,
          ← Real.rpow_neg (le_of_lt ht_pos)]
      congr 2
      ring
    rw [hs_rpow]
    calc (n : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
        = (x * x ^ ((1 : ℝ) / (m : ℝ))) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by rw [hx_pow]
      _ = (t : ℝ) * ((x / (t : ℝ)) * (x ^ ((1 : ℝ) / (m : ℝ)) *
            (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))) := by field_simp
  -- Apply Bernoulli: s ^ (1 / m) ≤ 1 - δ / m
  have hs_bern : s ^ ((1 : ℝ) / (m : ℝ)) ≤ 1 - δ / (m : ℝ) := by
    have hs_eq : s = 1 - δ := by dsimp only [δ]; ring
    rw [hs_eq]
    exact rpow_inv_le_bernoulli hm hδ0 hδ1
  have hprod : s * s ^ ((1 : ℝ) / (m : ℝ)) ≤ (1 - δ) * (1 - δ / (m : ℝ)) := by
    have hs_eq : s = 1 - δ := by dsimp only [δ]; ring
    calc s * s ^ ((1 : ℝ) / (m : ℝ))
        ≤ s * (1 - δ / (m : ℝ)) := mul_le_mul_of_nonneg_left hs_bern (le_of_lt hs_pos)
      _ = (1 - δ) * (1 - δ / (m : ℝ)) := by rw [hs_eq]
  -- Core algebraic inequality: (m + 1) * (1 - δ) * (1 - δ / m) + 1 ≤ (m + 2) * (1 - δ)
  have halg : ((m + 1 : Nat) : ℝ) * ((1 - δ) * (1 - δ / (m : ℝ))) + 1 ≤
      ((m + 2 : Nat) : ℝ) * (1 - δ) := by
    have hdiff : ((m + 2 : Nat) : ℝ) * (1 - δ) -
        (((m + 1 : Nat) : ℝ) * ((1 - δ) * (1 - δ / (m : ℝ))) + 1) =
        (δ / (m : ℝ)) * (1 - ((m + 1 : Nat) : ℝ) * δ) := by
      push_cast
      field_simp
      ring
    have hnonneg : 0 ≤ (δ / (m : ℝ)) * (1 - ((m + 1 : Nat) : ℝ) * δ) :=
      mul_nonneg (div_nonneg hδ0 (le_of_lt hm_pos)) (by linarith)
    linarith
  have hscaled : ((m + 1 : Nat) : ℝ) * (s * s ^ ((1 : ℝ) / (m : ℝ))) + 1 ≤
      ((m + 2 : Nat) : ℝ) * s := by
    have hs_eq : s = 1 - δ := by dsimp only [δ]; ring
    have h1 : ((m + 1 : Nat) : ℝ) * (s * s ^ ((1 : ℝ) / (m : ℝ))) ≤
        ((m + 1 : Nat) : ℝ) * ((1 - δ) * (1 - δ / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    linarith
  have hmul_t := mul_le_mul_of_nonneg_left hscaled (le_of_lt ht_pos)
  have htx : (t : ℝ) * s = x := by dsimp only [s]; field_simp
  rw [mul_assoc, hnt_eq]
  calc ((m + 1 : Nat) : ℝ) * ((t : ℝ) * (s * s ^ ((1 : ℝ) / (m : ℝ)))) + (t : ℝ)
      = (t : ℝ) * (((m + 1 : Nat) : ℝ) * (s * s ^ ((1 : ℝ) / (m : ℝ))) + 1) := by ring
    _ ≤ (t : ℝ) * (((m + 2 : Nat) : ℝ) * s) := hmul_t
    _ = ((m + 2 : Nat) : ℝ) * ((t : ℝ) * s) := by ring
    _ = ((m + 2 : Nat) : ℝ) * x := by rw [htx]

/-! ## Section 2: General Recursive `k`-Coloring Algorithm `wigdersonKColor` -/

/-- Generic neighborhood-peeling loop parameterized by a sub-colorer `sub` for `(k - 1)`-colorable
neighborhood subgraphs. Peels open neighborhoods of vertices with `degOn G S v ≥ t`, colors each
compressed neighborhood with `sub` using fresh colors, and finishes the low-degree remainder with
`greedyColor`. -/
def wigdersonPeelLoop
    (sub : ∀ {m : Nat} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], WigColoring m)
    {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) : WigColoring n :=
  match hfind : findHighDegVertex G S t with
  | none =>
    let H := compressSubgraph G S
    let g := greedyColor H
    let c := if S.card = 0 then 0 else maxDeg H + 1
    { color := liftColoring S g
      numColors := c
      steps := S.card * S.card + greedyColorSteps S.card }
  | some v =>
    let N := nbhdOn G S v
    let H_N := compressSubgraph G N
    let resN := sub H_N
    let rest := wigdersonPeelLoop sub G t ht (S \ N)
    { color := combineColorings N resN.numColors (liftColoring N resN.color) rest.color
      numColors := resN.numColors + rest.numColors
      steps := S.card * S.card + resN.steps + rest.steps }
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- **Wigderson's General `k`-Colorable Recursive Algorithm (`wigdersonKColor k G`):**
- `k ≤ 1`: `greedyColor G`;
- `k = 2`: `bipartiteTwoColorWithSteps G` (with greedy fallback on non-bipartite inputs);
- `k = k' + 3 ≥ 3`: sets `t = ceilWigBound (k' + 3) n = ⌈n^{1 - 1/(k' + 2)}⌉`; if `t ≤ k' + 1`
  (small-`n` regime where `n ≤ 2 * (k' + 1)`), runs `greedyColor G`; otherwise runs
  `wigdersonPeelLoop (wigdersonKColor (k' + 2)) G t` peeling neighborhoods of size `≥ t`. -/
def wigdersonKColor : (k : Nat) → ∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    WigColoring n
  | 0, n, G, _ =>
    { color := greedyColor G
      numColors := if n = 0 then 0 else maxDeg G + 1
      steps := greedyColorSteps n }
  | 1, n, G, _ =>
    { color := greedyColor G
      numColors := if n = 0 then 0 else maxDeg G + 1
      steps := greedyColorSteps n }
  | 2, n, G, _ =>
    let res2 := bipartiteTwoColorWithSteps G
    { color := match res2.1 with
        | .coloring f => f
        | .oddCycle _ => greedyColor G
      numColors := match res2.1 with
        | .coloring _ => if n = 0 then 0 else 2
        | .oddCycle _ => if n = 0 then 0 else maxDeg G + 1
      steps := res2.2 }
  | k' + 3, n, G, _ =>
    if hn : n = 0 then
      { color := greedyColor G
        numColors := 0
        steps := 0 }
    else
      let t := ceilWigBound (k' + 3) n
      if ht : k' + 2 ≤ t then
        wigdersonPeelLoop (fun H _ => wigdersonKColor (k' + 2) H) G t (by omega) Finset.univ
      else
        { color := greedyColor G
          numColors := maxDeg G + 1
          steps := greedyColorSteps n }

/-! ## Section 3: Unconditional Correctness, `O(k · n^{1 - 1/(k - 1)})` Bound, & Cubic Steps -/

/-- Unconditional properness of `wigdersonPeelLoop` given a proper sub-colorer `sub`. -/
theorem wigdersonPeelLoop_isProper
    (sub : ∀ {m : Nat} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], WigColoring m)
    (hsub_prop : ∀ {m : Nat} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsProperColoring H (sub H).numColors (sub H).color)
    {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) :
    IsProperColoringOn G S (wigdersonPeelLoop sub G t ht S).numColors
      (wigdersonPeelLoop sub G t ht S).color := by
  unfold wigdersonPeelLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    dsimp only
    apply isProperColoring_compress_lift
    split_ifs with h0
    · constructor
      · intro i; exact absurd i.isLt (by omega)
      · intro i; exact absurd i.isLt (by omega)
    · exact greedyColor_uses_le_maxDeg_add_one (compressSubgraph G S)
  | some v =>
    dsimp only
    set N := nbhdOn G S v
    have hsub : N ⊆ S := nbhdOn_subset G S v
    have hunion : N ∪ (S \ N) = S := Finset.union_sdiff_of_subset hsub
    have hN_prop := isProperColoring_compress_lift (hsub_prop (compressSubgraph G N))
    have hrest := wigdersonPeelLoop_isProper sub hsub_prop G t ht (S \ N)
    have hcomb := isProperColoringOn_combine (Nat.le_refl _) hN_prop hrest
    rwa [hunion] at hcomb
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- **Unconditional Properness (`wigdersonKColor_isProper`):**
for every `k` and every `n`-vertex graph `G`, `wigdersonKColor k G` outputs a valid proper
coloring using `< numColors` colors. -/
theorem wigdersonKColor_isProper (k : Nat) {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsProperColoring G (wigdersonKColor k G).numColors (wigdersonKColor k G).color := by
  match k with
  | 0 =>
    dsimp only [wigdersonKColor]
    split_ifs with h0
    · subst h0; exact greedyColor_zero_verts G
    · exact greedyColor_uses_le_maxDeg_add_one G
  | 1 =>
    dsimp only [wigdersonKColor]
    split_ifs with h0
    · subst h0; exact greedyColor_zero_verts G
    · exact greedyColor_uses_le_maxDeg_add_one G
  | 2 =>
    dsimp only [wigdersonKColor]
    cases hres : (bipartiteTwoColorWithSteps G).1 with
    | coloring f =>
      split_ifs with h0
      · subst h0; exact ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
      · exact (bipartiteTwoColor_correct G).1 f hres
    | oddCycle C =>
      split_ifs with h0
      · subst h0; exact greedyColor_zero_verts G
      · exact greedyColor_uses_le_maxDeg_add_one G
  | k' + 3 =>
    unfold wigdersonKColor
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceDIte]
      exact greedyColor_zero_verts G
    · simp only [hn, ↓reduceDIte]
      by_cases ht : k' + 2 ≤ ceilWigBound (k' + 3) n
      · simp only [ht, ↓reduceDIte]
        exact isProperColoringOn_univ_iff.mp
          (wigdersonPeelLoop_isProper (fun H _ => wigdersonKColor (k' + 2) H)
            (fun H _ => wigdersonKColor_isProper (k' + 2) H) G _ (by omega) Finset.univ)
      · simp only [ht, ↓reduceDIte]
        exact greedyColor_uses_le_maxDeg_add_one G

/-- Additive-peeling color bound on `wigdersonPeelLoop`: if the sub-colorer `sub` satisfies
`(sub H).numColors ≤ C * |V(H)| ^ ((m - 1) / m)` on every `(m + 1)`-colorable graph `H` of size
`≥ 1`, then on any `(m + 2)`-colorable subset `S`,
`numColors ≤ C * S.card * t ^ (-1 / m) + t`. -/
private theorem wigdersonPeelLoop_numColors_real_le
    (sub : ∀ {d : Nat} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj], WigColoring d)
    (m : Nat) (hm : 1 ≤ m) (C : ℝ) (hC : 0 ≤ C)
    (hsub_bound : ∀ {d : Nat} (hd : 1 ≤ d) (H : SimpleGraph (Fin d)) [DecidableRel H.Adj],
      IsKColorable H (m + 1) →
      ((sub H).numColors : ℝ) ≤ C * (d : ℝ) ^ (((m - 1 : Nat) : ℝ) / (m : ℝ)))
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) (hcol : IsKColorableOn G S (m + 2)) :
    ((wigdersonPeelLoop sub G t ht S).numColors : ℝ) ≤
      C * (S.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) + (t : ℝ) := by
  unfold wigdersonPeelLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    dsimp only
    have hnonneg : 0 ≤ C * (S.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by positivity
    split_ifs with h0
    · simp only [Nat.cast_zero]; positivity
    · have hlt := findHighDegVertex_none hfind
      have hmax : maxDeg (compressSubgraph G S) ≤ t - 1 :=
        maxDeg_compressSubgraph_le G S (fun v hv => Nat.le_sub_one_of_lt (hlt v hv))
      have hle_t : (maxDeg (compressSubgraph G S) + 1 : Nat) ≤ t := by omega
      have hle_tr : ((maxDeg (compressSubgraph G S) + 1 : Nat) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast hle_t
      linarith
  | some v =>
    dsimp only
    obtain ⟨hvS, hdeg⟩ := findHighDegVertex_some hfind
    set N := nbhdOn G S v
    set H_N := compressSubgraph G N
    have hsub : N ⊆ S := nbhdOn_subset G S v
    have hN_ge_t : t ≤ N.card := hdeg
    have hN_pos : 1 ≤ N.card := by omega
    have hN_col : IsKColorable H_N (m + 1) := compressNbhdOn_isKMinusOneColorable hvS hcol
    have hsub_r := hsub_bound hN_pos H_N hN_col
    -- Bound (N.card : ℝ) ^ ((m - 1) / m) ≤ (N.card : ℝ) * t ^ (-1 / m)
    have hN_rpos : (0 : ℝ) < (N.card : ℝ) := by positivity
    have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hN_pow_le : (N.card : ℝ) ^ (((m - 1 : Nat) : ℝ) / (m : ℝ)) ≤
        (N.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
      have hexp : (((m - 1 : Nat) : ℝ) / (m : ℝ)) = 1 + (-(1 : ℝ) / (m : ℝ)) := by
        have hm1 : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_one]
        rw [hm1]; field_simp; ring
      rw [hexp, Real.rpow_add hN_rpos, Real.rpow_one]
      have ht_le_N : (t : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hN_ge_t
      have hneg_pow : (N.card : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) ≤ (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
        have h1 : (t : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ (N.card : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (le_of_lt ht_rpos) ht_le_N (by positivity)
        have hpos_t : 0 < (t : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos ht_rpos _
        have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hN_rpos _) hpos_t).mpr h1
        rw [← Real.rpow_neg (le_of_lt hN_rpos), ← Real.rpow_neg (le_of_lt ht_rpos)] at hinv
        simpa [neg_div] using hinv
      exact mul_le_mul_of_nonneg_left hneg_pow (le_of_lt hN_rpos)
    have hN_colors : ((sub H_N).numColors : ℝ) ≤
        C * (N.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
      calc ((sub H_N).numColors : ℝ)
          ≤ C * (N.card : ℝ) ^ (((m - 1 : Nat) : ℝ) / (m : ℝ)) := hsub_r
        _ ≤ C * ((N.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hN_pow_le hC
        _ = C * (N.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by ring
    have hrest_col : IsKColorableOn G (S \ N) (m + 2) :=
      isKColorableOn_subset Finset.sdiff_subset hcol
    have hih := wigdersonPeelLoop_numColors_real_le sub m hm C hC hsub_bound t ht (S \ N) hrest_col
    have hcard_sum : (N.card : ℝ) + ((S \ N).card : ℝ) = (S.card : ℝ) := by
      have hcard_nat : N.card + (S \ N).card = S.card := by
        have hc := Finset.card_sdiff_of_subset hsub
        have hle := Finset.card_le_card hsub
        omega
      exact_mod_cast hcard_nat
    push_cast
    calc ((sub H_N).numColors : ℝ) + ((wigdersonPeelLoop sub G t ht (S \ N)).numColors : ℝ)
        ≤ C * (N.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) +
          (C * ((S \ N).card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) + (t : ℝ)) :=
            add_le_add hN_colors hih
      _ = C * ((N.card : ℝ) + ((S \ N).card : ℝ)) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) + (t : ℝ) := by
            ring
      _ = C * (S.card : ℝ) * (t : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) + (t : ℝ) := by rw [hcard_sum]
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- Real-power inductive bound for `wigdersonKColor (m + 1)`:
for all `m ≥ 1`, `n ≥ 1`, and `(m + 1)`-colorable `G`,
`numColors ≤ (m + 1) * n ^ ((m - 1) / m)`. -/
private theorem wigdersonKColor_rpow_aux (m : Nat) (hm : 1 ≤ m) :
    ∀ {n : Nat}, 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsKColorable G (m + 1) →
      ((wigdersonKColor (m + 1) G).numColors : ℝ) ≤
        ((m + 1 : Nat) : ℝ) * (n : ℝ) ^ (((m - 1 : Nat) : ℝ) / (m : ℝ)) := by
  induction m with
  | zero => omega
  | succ j ih =>
    intro n hn G _ hcol
    cases j with
    | zero =>
      -- Base case m = 1, k = 2
      have hne : n ≠ 0 := by omega
      unfold wigdersonKColor
      dsimp only
      cases hres : (bipartiteTwoColorWithSteps G).1 with
      | coloring _ =>
        simp only [hne, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
        norm_num
      | oddCycle C =>
        exact absurd hcol ((bipartiteTwoColor_correct G).2 C hres).2
    | succ k' =>
      -- Inductive step: m = k' + 2, k = k' + 3, previous level m' = k' + 1 ≥ 1
      have hne : n ≠ 0 := by omega
      have hm'_pos : 1 ≤ k' + 1 := by omega
      unfold wigdersonKColor
      simp only [hne, ↓reduceDIte]
      by_cases ht : k' + 2 ≤ ceilWigBound (k' + 3) n
      · simp only [ht, ↓reduceDIte]
        have hloop := wigdersonPeelLoop_numColors_real_le
          (fun H _ => wigdersonKColor (k' + 2) H)
          (k' + 1) hm'_pos ((k' + 2 : Nat) : ℝ) (by positivity)
          (fun {d} hd H _ hH => ih hm'_pos hd H hH)
          (ceilWigBound (k' + 3) n) (by omega) Finset.univ
          (isKColorableOn_univ_iff.mpr hcol)
        simp only [Finset.card_univ, Fintype.card_fin] at hloop
        have hstep := wigderson_inductive_step_real (m := k' + 1) (n := n) hm'_pos hn ht
        have hcast_eq : (((k' + 1 + 1 - 1 : Nat) : ℝ) / ((k' + 1 + 1 : Nat) : ℝ)) =
            (((k' + 1 : Nat) : ℝ) / ((k' + 2 : Nat) : ℝ)) := by
          congr 1
        rw [hcast_eq]
        exact le_trans hloop hstep
      · simp only [ht, ↓reduceDIte]
        have hle_n : maxDeg G + 1 ≤ n := maxDeg_add_one_le G hn
        have hle_nr : ((maxDeg G + 1 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
        have ht_le : ceilWigBound (k' + 1 + 2) n ≤ k' + 1 := by
          have : k' + 1 + 2 = k' + 3 := by omega
          rw [this]; omega
        have hsmall := wigderson_small_n_bound (m := k' + 1) (n := n) hm'_pos hn ht_le
        have hcast_eq : (((k' + 1 + 1 - 1 : Nat) : ℝ) / ((k' + 1 + 1 : Nat) : ℝ)) =
            (((k' + 1 : Nat) : ℝ) / ((k' + 2 : Nat) : ℝ)) := by
          congr 1
        rw [hcast_eq]
        exact le_trans hle_nr hsmall

/-- **Wigderson (1983) Real-Power Color Bound (`wigderson83_k_colorable_rpow`):**
for every `k ≥ 2`, `n ≥ 1`, and every `k`-colorable `n`-vertex graph `G`,
`(wigdersonKColor k G).numColors ≤ k * n ^ (1 - 1 / (k - 1))`. -/
theorem wigderson83_k_colorable_rpow {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hcol : IsKColorable G k) :
    ((wigdersonKColor k G).numColors : ℝ) ≤
      (k : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / ((k : ℝ) - 1)) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hm : 1 ≤ k - 1 := by omega
  have haux := wigdersonKColor_rpow_aux (k - 1) hm hn G (by rwa [hk_eq])
  rw [hk_eq] at haux
  have hexp : (((k - 1 - 1 : Nat) : ℝ) / ((k - 1 : Nat) : ℝ)) =
      1 - (1 : ℝ) / ((k : ℝ) - 1) := by
    have h1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h2 : ((k - 1 - 1 : Nat) : ℝ) = (k : ℝ) - 2 := by
      have : k - 1 - 1 = k - 2 := by omega
      rw [this, Nat.cast_sub hk]; norm_num
    have hne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [h1, h2]
    field_simp
    ring
  rwa [hexp] at haux

/-- **Pure-`Nat` Power Form of Wigderson (1983) (`wigderson83_k_colorable_pow`):**
for every `k ≥ 2`, `n ≥ 1`, and every `k`-colorable `n`-vertex graph `G`,
`(wigdersonKColor k G).numColors ^ (k - 1) ≤ k ^ (k - 1) * n ^ (k - 2)`. -/
theorem wigderson83_k_colorable_pow {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hcol : IsKColorable G k) :
    (wigdersonKColor k G).numColors ^ (k - 1) ≤ k ^ (k - 1) * n ^ (k - 2) := by
  have hr := wigderson83_k_colorable_rpow hk hn hcol
  have hpow := pow_le_pow_left₀ (by positivity) hr (k - 1)
  have hrhs : ((k : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / ((k : ℝ) - 1))) ^ (k - 1) =
      ((k ^ (k - 1) * n ^ (k - 2) : Nat) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    have hexp : (1 - (1 : ℝ) / ((k : ℝ) - 1)) * ((k - 1 : Nat) : ℝ) = ((k - 2 : Nat) : ℝ) := by
      have h1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have h2 : ((k - 2 : Nat) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk]; norm_num
      have hne : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [h1, h2]
      field_simp
      ring
    rw [hexp, Real.rpow_natCast]
    push_cast
    rfl
  rw [hrhs] at hpow
  exact_mod_cast hpow

/-- Cubic step bound on `wigdersonPeelLoop`: if the sub-colorer `sub` runs in `≤ C * d ^ 3`
steps, then `wigdersonPeelLoop sub G t ht S` runs in `≤ (C + 2) * S.card ^ 3` steps. -/
private theorem wigdersonPeelLoop_steps_le
    (sub : ∀ {d : Nat} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj], WigColoring d)
    (C : Nat)
    (hsub_steps : ∀ {d : Nat} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj],
      (sub H).steps ≤ C * (d * d * d))
    {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Nat) (ht : 1 ≤ t) (S : Finset (Fin n)) :
    (wigdersonPeelLoop sub G t ht S).steps ≤
      (S.card / t + 2) * (S.card * S.card) + C * (S.card * S.card * S.card) := by
  unfold wigdersonPeelLoop
  cases hfind : findHighDegVertex G S t with
  | none =>
    dsimp only
    have hg : greedyColorSteps S.card ≤ S.card * S.card := greedyColorSteps_le S.card
    have h2 : 2 * (S.card * S.card) ≤ (S.card / t + 2) * (S.card * S.card) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left 2 (S.card / t))
    have h2mul : 2 * (S.card * S.card) = S.card * S.card + S.card * S.card := Nat.two_mul _
    omega
  | some v =>
    dsimp only
    obtain ⟨_, hdeg⟩ := findHighDegVertex_some hfind
    set N := nbhdOn G S v
    set H_N := compressSubgraph G N
    have hsub : N ⊆ S := nbhdOn_subset G S v
    have hcard_sdiff : (S \ N).card = S.card - N.card := Finset.card_sdiff_of_subset hsub
    have hN_le : N.card ≤ S.card := Finset.card_le_card hsub
    have hsum_card : N.card + (S \ N).card = S.card := by omega
    have hsub_s := hsub_steps H_N
    have hih := wigdersonPeelLoop_steps_le sub C hsub_steps G t ht (S \ N)
    have hdiv_step : (S \ N).card / t + 1 ≤ S.card / t := by
      rw [hcard_sdiff]
      have hsub_le : S.card - N.card ≤ S.card - t := Nat.sub_le_sub_left hdeg S.card
      have hdiv_le : (S.card - N.card) / t ≤ (S.card - t) / t := Nat.div_le_div_right hsub_le
      have hdiv_sub : (S.card - t) / t + 1 = S.card / t := by
        have ht_le_S : t ≤ S.card := Nat.le_trans hdeg hN_le
        have heq : S.card = (S.card - t) + t := (Nat.sub_add_cancel ht_le_S).symm
        conv_rhs => rw [heq]
        rw [Nat.add_div_right _ (by omega : 0 < t)]
      omega
    have hsq_le : (S \ N).card * (S \ N).card ≤ S.card * S.card :=
      Nat.mul_le_mul (by omega) (by omega)
    have hscan : S.card * S.card + ((S \ N).card / t + 2) * ((S \ N).card * (S \ N).card) ≤
        (S.card / t + 2) * (S.card * S.card) := by
      calc S.card * S.card + ((S \ N).card / t + 2) * ((S \ N).card * (S \ N).card)
          ≤ S.card * S.card + ((S \ N).card / t + 2) * (S.card * S.card) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq_le) _
        _ = (((S \ N).card / t + 2) + 1) * (S.card * S.card) := by
            rw [Nat.add_comm (S.card * S.card)]
            exact (Nat.succ_mul ((S \ N).card / t + 2) (S.card * S.card)).symm
        _ ≤ (S.card / t + 2) * (S.card * S.card) :=
            Nat.mul_le_mul_right _ (by omega)
    have hcube : C * (N.card * N.card * N.card) +
        C * ((S \ N).card * (S \ N).card * (S \ N).card) ≤
        C * (S.card * S.card * S.card) := by
      have hc := cube_add_le_add_cube N.card (S \ N).card
      rw [hsum_card] at hc
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left C hc
    show S.card * S.card + (sub H_N).steps + (wigdersonPeelLoop sub G t ht (S \ N)).steps ≤
      (S.card / t + 2) * (S.card * S.card) + C * (S.card * S.card * S.card)
    omega
termination_by S.card
decreasing_by
  have hspec := findHighDegVertex_some hfind
  have hsub : nbhdOn G S v ⊆ S := nbhdOn_subset G S v
  have hcard : (S \ nbhdOn G S v).card = S.card - (nbhdOn G S v).card :=
    Finset.card_sdiff_of_subset hsub
  have hge : t ≤ (nbhdOn G S v).card := hspec.2
  have hle : (nbhdOn G S v).card ≤ S.card := Finset.card_le_card hsub
  omega

/-- **Uniform Cubic Step Bound (`wigdersonKColor_steps_le`):**
for every `k` and every `n`-vertex graph `G`, `wigdersonKColor k G` performs at most
`(3 * k) * n ^ 3` elementary adjacency inspections (linear in `k`, cubic in `n`, with no
`n ^ k` blowup because recursive calls partition disjoint neighborhoods). -/
theorem wigdersonKColor_steps_le (k : Nat) {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (wigdersonKColor k G).steps ≤ (3 * k + 1) * (n * n * n) := by
  match k with
  | 0 =>
    dsimp only [wigdersonKColor]
    by_cases hn : n = 0
    · subst hn; simp [greedyColorSteps]
    · have h1 := greedyColorSteps_le n
      have h2 : n * n ≤ n * n * n := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (n * n) (by omega : 1 ≤ n)
      omega
  | 1 =>
    dsimp only [wigdersonKColor]
    by_cases hn : n = 0
    · subst hn; simp [greedyColorSteps]
    · have h1 := greedyColorSteps_le n
      have h2 : n * n ≤ n * n * n := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (n * n) (by omega : 1 ≤ n)
      omega
  | 2 =>
    dsimp only [wigdersonKColor]
    have hb : (bipartiteTwoColorWithSteps G).2 ≤ 2 * n * n * n := bipartiteTwoColorSteps_le G
    have hmul : 2 * n * n * n = 2 * (n * n * n) := by
      rw [Nat.mul_assoc 2 n n, Nat.mul_assoc 2 (n * n) n]
    omega
  | k' + 3 =>
    unfold wigdersonKColor
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceDIte]
      have hnpos : 1 ≤ n := by omega
      have hnn_le : n * n ≤ n * n * n := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (n * n) hnpos
      by_cases ht : k' + 2 ≤ ceilWigBound (k' + 3) n
      · simp only [ht, ↓reduceDIte]
        have hloop := wigdersonPeelLoop_steps_le
          (fun H _ => wigdersonKColor (k' + 2) H) (3 * (k' + 2) + 1)
          (fun H _ => wigdersonKColor_steps_le (k' + 2) H)
          G (ceilWigBound (k' + 3) n) (by omega) Finset.univ
        simp only [Finset.card_univ, Fintype.card_fin] at hloop
        have hdiv : n / ceilWigBound (k' + 3) n ≤ n := Nat.div_le_self n _
        have hscan : (n / ceilWigBound (k' + 3) n + 2) * (n * n) ≤ 3 * (n * n * n) := by
          calc (n / ceilWigBound (k' + 3) n + 2) * (n * n)
              ≤ (n + 2) * (n * n) := Nat.mul_le_mul_right _ (by omega)
            _ = n * (n * n) + 2 * (n * n) := Nat.add_mul n 2 (n * n)
            _ = n * n * n + 2 * (n * n) := by rw [Nat.mul_assoc]
            _ ≤ n * n * n + 2 * (n * n * n) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 2 hnn_le) _
            _ = 3 * (n * n * n) := by omega
        have hcomb : 3 * (n * n * n) + (3 * (k' + 2) + 1) * (n * n * n) =
            (3 * (k' + 3) + 1) * (n * n * n) := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      · simp only [ht, ↓reduceDIte]
        have h1 := greedyColorSteps_le n
        have h2 : n * n * n ≤ (3 * (k' + 3) + 1) * (n * n * n) := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right (n * n * n) (by omega : 1 ≤ 3 * (k' + 3) + 1)
        omega

/-- **Flagship Wigderson (1983) `k`-Coloring Theorem (`wigderson83_k_colorable_approx`):**
for every `k ≥ 2` and every `k`-colorable `n`-vertex graph `G`, `wigdersonKColor k G` outputs a
valid proper coloring using at most `k * ceilWigBound k n` (and hence at most
`(k + 1) * ceilWigBound k n`) colors in at most `(3 * k + 1) * n ^ 3` elementary adjacency
inspections. -/
theorem wigderson83_k_colorable_approx {k n : Nat} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hcol : IsKColorable G k) :
    IsProperColoring G (wigdersonKColor k G).numColors (wigdersonKColor k G).color ∧
    (wigdersonKColor k G).numColors ≤ k * ceilWigBound k n ∧
    (wigdersonKColor k G).numColors ≤ (k + 1) * ceilWigBound k n ∧
    (wigdersonKColor k G).steps ≤ (3 * k + 1) * (n * n * n) := by
  have hprop := wigdersonKColor_isProper k G
  have hsteps := wigdersonKColor_steps_le k G
  have hbound : (wigdersonKColor k G).numColors ≤ k * ceilWigBound k n := by
    by_cases hn : n = 0
    · subst hn
      cases k with
      | zero => omega
      | succ k1 =>
        cases k1 with
        | zero => omega
        | succ k2 =>
          cases k2 with
          | zero =>
            unfold wigdersonKColor
            dsimp only
            cases (bipartiteTwoColorWithSteps G).1 <;> simp
          | succ k3 =>
            unfold wigdersonKColor
            simp
    · have hnpos : 1 ≤ n := by omega
      have hpow := wigderson83_k_colorable_pow hk hnpos hcol
      by_cases hk2 : k = 2
      · subst hk2
        rw [ceilWigBound_two hnpos]
        simpa using hpow
      · have hk3 : 3 ≤ k := by omega
        have hspec := ceilWigBound_spec hk3 hnpos
        have hmul : k ^ (k - 1) * n ^ (k - 2) ≤ (k * ceilWigBound k n) ^ (k - 1) := by
          rw [Nat.mul_pow]
          exact Nat.mul_le_mul_left _ hspec.2.2.1
        exact nat_le_of_pow_le_pow (by omega : k - 1 ≠ 0) (Nat.le_trans hpow hmul)
  have hbound_plus : (wigdersonKColor k G).numColors ≤ (k + 1) * ceilWigBound k n :=
    Nat.le_trans hbound (Nat.mul_le_mul_right _ (Nat.le_succ k))
  exact ⟨hprop, hbound, hbound_plus, hsteps⟩

/-- Explicit `k = 2`, `k = 3`, and `k = 4` specializations of `wigderson83_k_colorable_approx`. -/
theorem wigderson83_small_k_specializations {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (IsKColorable G 2 → (wigdersonKColor 2 G).numColors ≤ 2) ∧
    (IsKColorable G 3 → (wigdersonKColor 3 G).numColors ≤ 3 * ceilSqrt n) ∧
    (IsKColorable G 4 → (wigdersonKColor 4 G).numColors ≤ 4 * ceilWigBound 4 n ∧
      (1 ≤ n → (wigdersonKColor 4 G).numColors ^ 3 ≤ 64 * n ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h2
    have h := (wigderson83_k_colorable_approx (by omega : 2 ≤ 2) h2).2.1
    by_cases hn : n = 0
    · subst hn; simp at h; omega
    · rw [ceilWigBound_two (by omega)] at h; omega
  · intro h3
    have h := (wigderson83_k_colorable_approx (by omega : 2 ≤ 3) h3).2.1
    rwa [ceilWigBound_three n] at h
  · intro h4
    refine ⟨(wigderson83_k_colorable_approx (by omega : 2 ≤ 4) h4).2.1, fun hn => ?_⟩
    simpa using wigderson83_k_colorable_pow (k := 4) (by omega) hn h4

/-! ## Section 4: Concrete Non-Vacuity Witnesses, Greedy Separation, & `Θ(√n)` Tightness -/

/-- The `5`-cycle `C_5` on `Fin 5`. -/
def cycle5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

/-- Decidable adjacency for `cycle5Graph`. -/
instance instDecidableRelCycle5 : DecidableRel cycle5Graph.Adj :=
  fun u v => by dsimp [cycle5Graph]; infer_instance

/-- Complete tripartite graph `K_{a, b, c}` on `Fin (a + b + c)` with parts `[0, a)`,
`[a, a + b)`, and `[a + b, a + b + c)`. -/
def triPart (a b : Nat) (v : Nat) : Nat :=
  if v < a then 0 else if v < a + b then 1 else 2

/-- Complete tripartite graph `K_{a, b, c}` on `Fin (a + b + c)`. -/
def completeTripartiteGraph (a b c : Nat) : SimpleGraph (Fin (a + b + c)) where
  Adj u v := triPart a b u.val ≠ triPart a b v.val
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Decidable adjacency for `completeTripartiteGraph a b c`. -/
instance instDecidableRelCompleteTripartite (a b c : Nat) :
    DecidableRel (completeTripartiteGraph a b c).Adj :=
  fun u v => by dsimp [completeTripartiteGraph]; infer_instance

/-- `completeTripartiteGraph a b c` is `3`-colorable for all `a, b, c`. -/
theorem completeTripartiteGraph_isThreeColorable (a b c : Nat) :
    IsKColorable (completeTripartiteGraph a b c) 3 := by
  refine ⟨fun v => triPart a b v.val, ?_, fun u v hadj => hadj⟩
  intro u
  dsimp [triPart]
  split_ifs <;> omega

/-- `completeTripartiteGraph a b c` is NOT `2`-colorable whenever all three parts are nonempty. -/
theorem completeTripartiteGraph_not_twoColorable {a b c : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ¬ IsKColorable (completeTripartiteGraph a b c) 2 := by
  rintro ⟨f, hf_lt, hf_adj⟩
  let u0 : Fin (a + b + c) := ⟨0, by omega⟩
  let u1 : Fin (a + b + c) := ⟨a, by omega⟩
  let u2 : Fin (a + b + c) := ⟨a + b, by omega⟩
  have hp0 : triPart a b u0.val = 0 := by
    dsimp [triPart, u0]; split_ifs <;> omega
  have hp1 : triPart a b u1.val = 1 := by
    dsimp [triPart, u1]; split_ifs <;> omega
  have hp2 : triPart a b u2.val = 2 := by
    dsimp [triPart, u2]; split_ifs <;> omega
  have h01 : (completeTripartiteGraph a b c).Adj u0 u1 := by
    show triPart a b u0.val ≠ triPart a b u1.val; omega
  have h12 : (completeTripartiteGraph a b c).Adj u1 u2 := by
    show triPart a b u1.val ≠ triPart a b u2.val; omega
  have h02 : (completeTripartiteGraph a b c).Adj u0 u2 := by
    show triPart a b u0.val ≠ triPart a b u2.val; omega
  have hne01 := hf_adj u0 u1 h01
  have hne12 := hf_adj u1 u2 h12
  have hne02 := hf_adj u0 u2 h02
  have hlt0 := hf_lt u0
  have hlt1 := hf_lt u1
  have hlt2 := hf_lt u2
  omega

/-- The Petersen graph on `Fin 10`: outer `5`-cycle `{0,1,2,3,4}`, inner `5`-star `{5,6,7,8,9}`
with `5+i` adjacent to `5+(i+2)%5`, and spokes `i — 5+i`. -/
def petersenAdjBool (u v : Fin 10) : Bool :=
  if u.val < 5 ∧ v.val < 5 then
    decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
  else if 5 ≤ u.val ∧ 5 ≤ v.val then
    let a := u.val - 5
    let b := v.val - 5
    decide ((a + 2) % 5 = b ∨ (b + 2) % 5 = a)
  else
    decide (u.val + 5 = v.val ∨ v.val + 5 = u.val)

/-- The Petersen graph as a `SimpleGraph (Fin 10)`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

/-- Decidable adjacency for `petersenGraph`. -/
instance instDecidableRelPetersen : DecidableRel petersenGraph.Adj :=
  fun u v => by dsimp [petersenGraph]; infer_instance

/-- Concrete `3`-colorability of `cycle5Graph` (and non-`2`-colorability via explicit `5`-cycle). -/
theorem cycle5Graph_witness :
    IsKColorable cycle5Graph 3 ∧
    ¬ IsKColorable cycle5Graph 2 ∧
    IsProperColoring cycle5Graph (wigderson3Color cycle5Graph).numColors
      (wigderson3Color cycle5Graph).color ∧
    (wigderson3Color cycle5Graph).numColors ≤ 3 * ceilSqrt 5 := by
  have h3 : IsKColorable cycle5Graph 3 := by
    refine ⟨fun v => if v.val = 4 then 2 else v.val % 2, ?_, ?_⟩
    · intro u; revert u; decide
    · intro u v; revert u v; decide
  have hnot2 : ¬ IsKColorable cycle5Graph 2 := by
    apply oddClosedWalk_not_twoColorable (W := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      ⟨3, by omega⟩, ⟨4, by omega⟩])
    refine ⟨rfl, ?_⟩
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +revert
  exact ⟨h3, hnot2, wigderson3Color_isProper cycle5Graph, (wigderson3Color_numColors_le h3).2⟩

/-- Concrete `3`-colorability & sublinear coloring witnesses on `K_{3,3,3}`, `K_{5,5,6}` (`16`
vertices, `≤ 12 < 16` colors), and the `10`-vertex Petersen graph. -/
theorem concrete_nonvacuity_witnesses :
    (IsKColorable (completeTripartiteGraph 3 3 3) 3 ∧
      ¬ IsKColorable (completeTripartiteGraph 3 3 3) 2 ∧
      (wigderson3Color (completeTripartiteGraph 3 3 3)).numColors ≤ 9) ∧
    (IsKColorable (completeTripartiteGraph 5 5 6) 3 ∧
      ¬ IsKColorable (completeTripartiteGraph 5 5 6) 2 ∧
      (wigderson3Color (completeTripartiteGraph 5 5 6)).numColors ≤ 12 ∧
      (wigderson3Color (completeTripartiteGraph 5 5 6)).numColors < 16) ∧
    (IsKColorable petersenGraph 3 ∧
      ¬ IsKColorable petersenGraph 2 ∧
      IsProperColoring petersenGraph (wigderson3Color petersenGraph).numColors
        (wigderson3Color petersenGraph).color ∧
      (wigderson3Color petersenGraph).numColors ≤ 3 * ceilSqrt 10) := by
  have h333 : IsKColorable (completeTripartiteGraph 3 3 3) 3 :=
    completeTripartiteGraph_isThreeColorable 3 3 3
  have h556 : IsKColorable (completeTripartiteGraph 5 5 6) 3 :=
    completeTripartiteGraph_isThreeColorable 5 5 6
  have hpet3 : IsKColorable petersenGraph 3 := by
    let f : Fin 10 → Nat := fun v =>
      match v.val with
      | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2
      | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 0 | _ => 0
    refine ⟨f, ?_, ?_⟩
    · intro u; revert u; decide
    · intro u v; revert u v; decide
  have hpetNot2 : ¬ IsKColorable petersenGraph 2 := by
    apply oddClosedWalk_not_twoColorable (W := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      ⟨3, by omega⟩, ⟨4, by omega⟩])
    refine ⟨rfl, ?_⟩
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +revert
  have hb333 : (wigderson3Color (completeTripartiteGraph 3 3 3)).numColors ≤ 3 * ceilSqrt 9 :=
    (wigderson3Color_numColors_le h333).2
  have hb556 : (wigderson3Color (completeTripartiteGraph 5 5 6)).numColors ≤ 3 * ceilSqrt 16 :=
    (wigderson3Color_numColors_le h556).2
  have hc9 : ceilSqrt 9 = 3 := by
    have h1 := le_ceilSqrt_sq 9
    have h2 := ceilSqrt_sub_one_sq_lt (n := 9) (by omega)
    have hle : ceilSqrt 9 ≤ 3 := by
      by_contra h
      have := Nat.mul_le_mul (by omega : 3 ≤ ceilSqrt 9 - 1) (by omega : 3 ≤ ceilSqrt 9 - 1)
      omega
    have hge : 3 ≤ ceilSqrt 9 := by
      by_contra h
      have := Nat.mul_le_mul (by omega : ceilSqrt 9 ≤ 2) (by omega : ceilSqrt 9 ≤ 2)
      omega
    omega
  have hc16 : ceilSqrt 16 = 4 := by
    have h1 := le_ceilSqrt_sq 16
    have h2 := ceilSqrt_sub_one_sq_lt (n := 16) (by omega)
    have hle : ceilSqrt 16 ≤ 4 := by
      by_contra h
      have := Nat.mul_le_mul (by omega : 4 ≤ ceilSqrt 16 - 1) (by omega : 4 ≤ ceilSqrt 16 - 1)
      omega
    have hge : 4 ≤ ceilSqrt 16 := by
      by_contra h
      have := Nat.mul_le_mul (by omega : ceilSqrt 16 ≤ 3) (by omega : ceilSqrt 16 ≤ 3)
      omega
    omega
  rw [hc9] at hb333
  rw [hc16] at hb556
  refine ⟨⟨h333, completeTripartiteGraph_not_twoColorable (by omega) (by omega) (by omega),
      by omega⟩,
    ⟨h556, completeTripartiteGraph_not_twoColorable (by omega) (by omega) (by omega),
      by omega, by omega⟩,
    ⟨hpet3, hpetNot2, wigderson3Color_isProper petersenGraph,
      (wigderson3Color_numColors_le hpet3).2⟩⟩

/-- **Adversarial-Order Crown Graph (`crownGraph m` on `2 * m` vertices):**
even vertex `2 * i` represents `a_i`, odd vertex `2 * i + 1` represents `b_i`, with `a_i` adjacent
to `b_j` iff `i ≠ j`. This graph is `2`-colorable (hence `3`-colorable), yet canonical-order
`greedyColor` assigns color `i` to both `2 * i` and `2 * i + 1`, using `m = n / 2` colors! -/
def crownGraph (m : Nat) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u.val % 2 ≠ v.val % 2 ∧ u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨Ne.symm h1, Ne.symm h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩

/-- Decidable adjacency for `crownGraph m`. -/
instance instDecidableRelCrown (m : Nat) : DecidableRel (crownGraph m).Adj :=
  fun u v => by dsimp [crownGraph]; infer_instance

/-- Every `crownGraph m` is `2`-colorable (and hence `3`-colorable). -/
theorem crownGraph_isTwoColorable (m : Nat) : IsKColorable (crownGraph m) 2 :=
  ⟨fun u => u.val % 2, fun u => Nat.mod_lt _ (by omega), fun _ _ ⟨h, _⟩ => h⟩

/-- Every `crownGraph m` is `3`-colorable. -/
theorem crownGraph_isThreeColorable (m : Nat) : IsKColorable (crownGraph m) 3 :=
  isKColorable_mono (by omega : 2 ≤ 3) (crownGraph_isTwoColorable m)

/-- Exact closed-form evaluation of `greedyColor` on `crownGraph m`: vertex `v` receives color
`v.val / 2` (so vertices `2 * i` and `2 * i + 1` both receive color `i`, using `m` colors). -/
theorem greedyColor_crownGraph_eq (m : Nat) (v : Fin (2 * m)) :
    greedyColor (crownGraph m) v = v.val / 2 := by
  -- Strong induction on v.val
  have hstrong : ∀ k (hk : k < 2 * m), greedyColor (crownGraph m) ⟨k, hk⟩ = k / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [greedyColor_eq_firstFree (crownGraph m) ⟨k, hk⟩]
      set S := earlierNeighborColors (crownGraph m) k hk (greedyColor (crownGraph m))
      have hS_eq : ∀ c, c ∈ S ↔ c < k / 2 := by
        intro c
        simp only [S, earlierNeighborColors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨u, ⟨hult, hmod, hdiv⟩, rfl⟩
          have hu_col : greedyColor (crownGraph m) u = u.val / 2 := ih u.val hult u.isLt
          dsimp at hdiv
          rw [hu_col]
          omega
        · intro hclt
          by_cases hkpar : k % 2 = 0
          · let u : Fin (2 * m) := ⟨2 * c + 1, by omega⟩
            refine ⟨u, ⟨by dsimp [u]; omega, ?_⟩, ?_⟩
            · dsimp [crownGraph, u]; omega
            · have hu_col := ih u.val (by dsimp [u]; omega) u.isLt
              dsimp [u] at hu_col ⊢; omega
          · let u : Fin (2 * m) := ⟨2 * c, by omega⟩
            refine ⟨u, ⟨by dsimp [u]; omega, ?_⟩, ?_⟩
            · dsimp [crownGraph, u]; omega
            · have hu_col := ih u.val (by dsimp [u]; omega) u.isLt
              dsimp [u] at hu_col ⊢; omega
      have hspec := firstFree_spec S
      have hnot : ¬ firstFree S < k / 2 := fun hlt => hspec.1 ((hS_eq _).mpr hlt)
      have hle : firstFree S ≤ k / 2 := by
        by_contra hgt
        have hmem := hspec.2.2 (k / 2) (by omega)
        have hlt := (hS_eq (k / 2)).mp hmem
        omega
      omega
  exact hstrong v.val v.isLt

/-- **Algorithmic Separation (`greedy_vs_wigderson3Color_separation`):**
for all `m ≥ 73`, `crownGraph m` (`n = 2 * m` vertices) is `3`-colorable, `greedyColor` uses
at least `m = n / 2` colors (attaining color `m - 1`), whereas `wigderson3Color` uses at most
`3 * ceilSqrt (2 * m) < m` colors (`O(√n)` vs `Ω(n)`). -/
theorem greedy_vs_wigderson3Color_separation {m : Nat} (hm : 73 ≤ m) :
    IsKColorable (crownGraph m) 3 ∧
    greedyColor (crownGraph m) ⟨2 * m - 1, by omega⟩ = m - 1 ∧
    (wigderson3Color (crownGraph m)).numColors ≤ 3 * ceilSqrt (2 * m) ∧
    (wigderson3Color (crownGraph m)).numColors < m := by
  have h3 := crownGraph_isThreeColorable m
  have hgr := greedyColor_crownGraph_eq m ⟨2 * m - 1, by omega⟩
  have hwig := (wigderson3Color_numColors_le h3).2
  -- Show 3 * ceilSqrt (2 * m) < m for m ≥ 73: since ceilSqrt (2*m) - 1 < √(2*m)
  -- equivalently 2 * m ≤ (m / 3 - 1) ^ 2 for m ≥ 73? Check: at m = 73, 2*73 = 146, ceilSqrt 146 = 13, 3*13 = 39 < 73!
  have hlt : 3 * ceilSqrt (2 * m) < m := by
    have hle_sqrt := ceilSqrt_le_sqrt_add_one (2 * m)
    -- Show 3 * (Nat.sqrt (2 * m) + 1) < m, i.e., Nat.sqrt (2 * m) + 1 ≤ (m - 1) / 3
    have hs : Nat.sqrt (2 * m) ≤ (m - 4) / 3 := by
      have hsq : 2 * m < ((m - 4) / 3 + 1) * ((m - 4) / 3 + 1) := by
        set q := (m - 4) / 3
        have hq : 3 * q + 6 ≥ m := by omega
        have hq_ge : 23 ≤ q := by omega
        -- (q + 1)^2 > 6 * q + 12 >= 2 * m since q >= 23
        have h1 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : 23 * q ≤ q * q := Nat.mul_le_mul_right q hq_ge
        omega
      exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by simpa [Nat.succ_eq_add_one, sq] using hsq))
    omega
  exact ⟨h3, by dsimp at hgr; omega, hwig, by omega⟩

/-- Strictly `3`-chromatic crown-plus-triangle graph on `2 * m + 3` vertices (`crownGraph m` on
`[0, 2 * m)` disjoint union `K_3` on `{2 * m, 2 * m + 1, 2 * m + 2}`). -/
def crownPlusTriangle (m : Nat) : SimpleGraph (Fin (2 * m + 3)) where
  Adj u v :=
    (u.val < 2 * m ∧ v.val < 2 * m ∧ u.val % 2 ≠ v.val % 2 ∧ u.val / 2 ≠ v.val / 2) ∨
    (2 * m ≤ u.val ∧ 2 * m ≤ v.val ∧ u.val ≠ v.val)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, Ne.symm h3, Ne.symm h4⟩
    · exact Or.inr ⟨h2, h1, Ne.symm h3⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, h3, _⟩ | ⟨_, _, h3⟩ <;> exact h3 rfl⟩

/-- Decidable adjacency for `crownPlusTriangle m`. -/
instance instDecidableRelCrownPlusTriangle (m : Nat) :
    DecidableRel (crownPlusTriangle m).Adj :=
  fun u v => by dsimp [crownPlusTriangle]; infer_instance

/-- Strictly `3`-chromatic (`χ = 3`) separation: `crownPlusTriangle m` is `3`-colorable, NOT
`2`-colorable, `greedyColor` uses `≥ m = Ω(n)` colors, while `wigderson3Color` uses
`≤ 3 * ceilSqrt (2 * m + 3) = O(√n)` colors. -/
theorem crownPlusTriangle_strict3_separation {m : Nat} (hm : 73 ≤ m) :
    IsKColorable (crownPlusTriangle m) 3 ∧
    ¬ IsKColorable (crownPlusTriangle m) 2 ∧
    greedyColor (crownPlusTriangle m) ⟨2 * m - 1, by omega⟩ = m - 1 ∧
    (wigderson3Color (crownPlusTriangle m)).numColors ≤ 3 * ceilSqrt (2 * m + 3) := by
  have h3 : IsKColorable (crownPlusTriangle m) 3 := by
    refine ⟨fun v => if v.val < 2 * m then v.val % 2 else v.val - 2 * m, ?_, ?_⟩
    · intro u; dsimp; split_ifs <;> omega
    · intro u v hadj
      dsimp only
      rcases hadj with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3⟩
      · simp only [h1, h2, ↓reduceIte]; exact h3
      · have hn1 : ¬ u.val < 2 * m := by omega
        have hn2 : ¬ v.val < 2 * m := by omega
        simp only [hn1, hn2, ↓reduceIte]; omega
  have hnot2 : ¬ IsKColorable (crownPlusTriangle m) 2 := by
    rintro ⟨f, hf_lt, hf_adj⟩
    let a : Fin (2 * m + 3) := ⟨2 * m, by omega⟩
    let b : Fin (2 * m + 3) := ⟨2 * m + 1, by omega⟩
    let c : Fin (2 * m + 3) := ⟨2 * m + 2, by omega⟩
    have hab := hf_adj a b (Or.inr ⟨by dsimp [a]; omega, by dsimp [b]; omega, by dsimp [a, b]; omega⟩)
    have hbc := hf_adj b c (Or.inr ⟨by dsimp [b]; omega, by dsimp [c]; omega, by dsimp [b, c]; omega⟩)
    have hac := hf_adj a c (Or.inr ⟨by dsimp [a]; omega, by dsimp [c]; omega, by dsimp [a, c]; omega⟩)
    have ha := hf_lt a; have hb := hf_lt b; have hc := hf_lt c
    omega
  have hagree : ∀ k (hk : k < 2 * m),
      greedyColor (crownPlusTriangle m) ⟨k, by omega⟩ = greedyColor (crownGraph m) ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [greedyColor_eq_firstFree (crownPlusTriangle m) ⟨k, by omega⟩,
          greedyColor_eq_firstFree (crownGraph m) ⟨k, hk⟩]
      congr 1
      ext c
      simp only [earlierNeighborColors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨u, ⟨hult, hadj⟩, rfl⟩
        have hu_lt2m : u.val < 2 * m := by omega
        have hadj' : (crownGraph m).Adj ⟨u.val, hu_lt2m⟩ ⟨k, hk⟩ := by
          rcases hadj with ⟨_, _, h1, h2⟩ | ⟨h1, _, _⟩
          · exact ⟨h1, h2⟩
          · omega
        exact ⟨⟨u.val, hu_lt2m⟩, ⟨hult, hadj'⟩, (ih u.val hult hu_lt2m).symm⟩
      · rintro ⟨u, ⟨hult, hadj⟩, rfl⟩
        refine ⟨⟨u.val, by omega⟩, ⟨hult, Or.inl ⟨u.isLt, hk, hadj.1, hadj.2⟩⟩, ?_⟩
        exact ih u.val hult u.isLt
  have hgr : greedyColor (crownPlusTriangle m) ⟨2 * m - 1, by omega⟩ = m - 1 := by
    rw [hagree (2 * m - 1) (by omega), greedyColor_crownGraph_eq m ⟨2 * m - 1, by omega⟩]
    dsimp; omega
  exact ⟨h3, hnot2, hgr, (wigderson3Color_numColors_le h3).2⟩

/-- **`Θ(√n)` Tightness Witness (`tripartiteBlocksGraph s` on `3 * s * s` vertices):**
disjoint union of `s` copies of `K_{s, s, s}` (`3 * s` vertices per copy, `2 * s`-regular).
Each vertex `v : Fin (3 * s * s)` belongs to block `v.val / (3 * s)` and color part
`(v.val % (3 * s)) / s`. -/
def tripartiteBlocksGraph (s : Nat) : SimpleGraph (Fin (3 * s * s)) where
  Adj u v :=
    u.val / (3 * s) = v.val / (3 * s) ∧
    (u.val % (3 * s)) / s ≠ (v.val % (3 * s)) / s
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, Ne.symm h2⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

/-- Decidable adjacency for `tripartiteBlocksGraph s`. -/
instance instDecidableRelTripartiteBlocks (s : Nat) :
    DecidableRel (tripartiteBlocksGraph s).Adj :=
  fun u v => by dsimp [tripartiteBlocksGraph]; infer_instance

/-- **Exact `Θ(√n)` Sharpness of `wigderson3Color` (`wigderson3Color_theta_sqrt_sharpness`):**
for every `s ≥ 1`, `tripartiteBlocksGraph s` (`n = 3 * s^2` vertices) is strictly `3`-chromatic,
`2 * s`-regular, and `wigderson3Color` uses between `2 * s` and `6 * s` colors
(`2 * s ≤ numColors ≤ 3 * ceilSqrt (3 * s^2) ≤ 6 * s`). -/
theorem wigderson3Color_theta_sqrt_sharpness {s : Nat} (hs : 1 ≤ s) :
    IsKColorable (tripartiteBlocksGraph s) 3 ∧
    ¬ IsKColorable (tripartiteBlocksGraph s) 2 ∧
    (∀ v : Fin (3 * s * s), deg (tripartiteBlocksGraph s) v = 2 * s) ∧
    2 * s ≤ (wigderson3Color (tripartiteBlocksGraph s)).numColors ∧
    (wigderson3Color (tripartiteBlocksGraph s)).numColors ≤ 3 * ceilSqrt (3 * s * s) ∧
    3 * ceilSqrt (3 * s * s) ≤ 6 * s := by
  have hs3_pos : 0 < 3 * s := by omega
  have h3ss : 3 * s * s = 3 * (s * s) := Nat.mul_assoc 3 s s
  have hn_pos : 1 ≤ 3 * s * s := by
    have : 1 * 1 ≤ s * s := Nat.mul_le_mul hs hs
    omega
  have h3 : IsKColorable (tripartiteBlocksGraph s) 3 := by
    refine ⟨fun v => (v.val % (3 * s)) / s, ?_, fun _ _ ⟨_, h2⟩ => h2⟩
    intro v
    have hlt : v.val % (3 * s) < 3 * s := Nat.mod_lt _ hs3_pos
    exact (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
  have hnot2 : ¬ IsKColorable (tripartiteBlocksGraph s) 2 := by
    rintro ⟨f, hf_lt, hf_adj⟩
    have hs_le_ss : s ≤ s * s := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right s hs
    let a : Fin (3 * s * s) := ⟨0, by omega⟩
    let b : Fin (3 * s * s) := ⟨s, by omega⟩
    let c : Fin (3 * s * s) := ⟨2 * s, by omega⟩
    have ha_div : a.val / (3 * s) = 0 := Nat.div_eq_of_lt (by dsimp [a]; omega)
    have hb_div : b.val / (3 * s) = 0 := Nat.div_eq_of_lt (by dsimp [b]; omega)
    have hc_div : c.val / (3 * s) = 0 := Nat.div_eq_of_lt (by dsimp [c]; omega)
    have ha_part : (a.val % (3 * s)) / s = 0 := by simp [a]
    have hb_part : (b.val % (3 * s)) / s = 1 := by
      dsimp [b]; rw [Nat.mod_eq_of_lt (by omega), Nat.div_self hs]
    have hc_part : (c.val % (3 * s)) / s = 2 := by
      dsimp [c]; rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel 2 hs]
    have hab := hf_adj a b ⟨by rw [ha_div, hb_div], by rw [ha_part, hb_part]; omega⟩
    have hbc := hf_adj b c ⟨by rw [hb_div, hc_div], by rw [hb_part, hc_part]; omega⟩
    have hac := hf_adj a c ⟨by rw [ha_div, hc_div], by rw [ha_part, hc_part]; omega⟩
    have hfa := hf_lt a; have hfb := hf_lt b; have hfc := hf_lt c
    omega
  -- Define the s disjoint isolated blocks B_i = {v | v.val / (3 * s) = i}
  let B : Fin s → Finset (Fin (3 * s * s)) := fun i =>
    Finset.univ.filter (fun v : Fin (3 * s * s) => v.val / (3 * s) = i.val)
  have hB_card : ∀ i : Fin s, (B i).card = 3 * s := by
    intro i
    let emb : Fin (3 * s) → Fin (3 * s * s) := fun j =>
      ⟨i.val * (3 * s) + j.val, by
        have h1 : (i.val + 1) * (3 * s) ≤ s * (3 * s) := Nat.mul_le_mul_right (3 * s) i.isLt
        have h2 : s * (3 * s) = 3 * s * s := by
          calc s * (3 * s) = (3 * s) * s := Nat.mul_comm _ _
            _ = 3 * s * s := rfl
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega⟩
    have hinj : Function.Injective emb := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      dsimp [emb] at hv
      exact Fin.ext (by omega)
    have himg : Finset.univ.image emb = B i := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        dsimp [emb]
        rw [Nat.mul_comm i.val (3 * s), Nat.mul_add_div hs3_pos, Nat.div_eq_of_lt j.isLt,
            Nat.add_zero]
      · intro hdiv
        refine ⟨⟨v.val % (3 * s), Nat.mod_lt _ hs3_pos⟩, ?_⟩
        apply Fin.ext
        dsimp [emb]
        rw [← hdiv, Nat.mul_comm (v.val / (3 * s)) (3 * s)]
        exact Nat.div_add_mod v.val (3 * s)
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdeg_in_B : ∀ (i : Fin s) (v : Fin (3 * s * s)), v ∈ B i →
      degOn (tripartiteBlocksGraph s) (B i) v = 2 * s := by
    intro i v hv
    have hv_div : v.val / (3 * s) = i.val := (Finset.mem_filter.mp hv).2
    let p := (v.val % (3 * s)) / s
    have hp : p < 3 := (Nat.div_lt_iff_lt_mul hs).mpr (by
      have := Nat.mod_lt v.val hs3_pos; omega)
    -- Same-part vertices in B i have cardinality s
    let samePart : Finset (Fin (3 * s * s)) :=
      (B i).filter (fun u => (u.val % (3 * s)) / s = p)
    have hsp_card : samePart.card = s := by
      let emb : Fin s → Fin (3 * s * s) := fun r =>
        ⟨i.val * (3 * s) + (p * s + r.val), by
          have h1 : (i.val + 1) * (3 * s) ≤ s * (3 * s) := Nat.mul_le_mul_right (3 * s) i.isLt
          have h2 : s * (3 * s) = 3 * s * s := Nat.mul_comm s (3 * s)
          have h3 : p * s + r.val < 3 * s := by
            have hps : (p + 1) * s ≤ 3 * s := Nat.mul_le_mul_right s hp
            rw [Nat.add_mul, Nat.one_mul] at hps; omega
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
      have hinj : Function.Injective emb := by
        intro r₁ r₂ heq
        have hv' := congrArg Fin.val heq
        dsimp [emb] at hv'
        exact Fin.ext (by omega)
      have himg : Finset.univ.image emb = samePart := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, samePart, B, Finset.mem_filter]
        constructor
        · rintro ⟨r, rfl⟩
          dsimp [emb]
          have hrem_lt : p * s + r.val < 3 * s := by
            have hps : (p + 1) * s ≤ 3 * s := Nat.mul_le_mul_right s hp
            rw [Nat.add_mul, Nat.one_mul] at hps; omega
          constructor
          · rw [Nat.mul_comm i.val (3 * s), Nat.mul_add_div hs3_pos, Nat.div_eq_of_lt hrem_lt,
                Nat.add_zero]
          · rw [Nat.mul_comm i.val (3 * s), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt,
                Nat.mul_comm p s, Nat.mul_add_div hs, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        · rintro ⟨hu_div, hu_part⟩
          refine ⟨⟨(u.val % (3 * s)) % s, Nat.mod_lt _ hs⟩, ?_⟩
          apply Fin.ext
          dsimp [emb]
          have h1 : p * s + (u.val % (3 * s)) % s = u.val % (3 * s) := by
            rw [← hu_part, Nat.mul_comm ((u.val % (3 * s)) / s) s]
            exact Nat.div_add_mod (u.val % (3 * s)) s
          rw [h1, ← hu_div, Nat.mul_comm (u.val / (3 * s)) (3 * s)]
          exact Nat.div_add_mod u.val (3 * s)
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hnb_eq : nbhdOn (tripartiteBlocksGraph s) (B i) v = (B i) \ samePart := by
      ext u
      rw [mem_nbhdOn_iff, Finset.mem_sdiff]
      simp only [samePart, B, Finset.mem_filter, Finset.mem_univ, true_and, tripartiteBlocksGraph]
      constructor
      · rintro ⟨hu_div, _, hne⟩
        exact ⟨hu_div, fun ⟨_, heq⟩ => hne heq.symm⟩
      · rintro ⟨hu_div, hnot⟩
        exact ⟨hu_div, hv_div.trans hu_div.symm, fun heq => hnot ⟨hu_div, heq.symm⟩⟩
    dsimp [degOn]
    rw [hnb_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hB_card i, hsp_card]
    omega
  have hdeg_all : ∀ v : Fin (3 * s * s), deg (tripartiteBlocksGraph s) v = 2 * s := by
    intro v
    have hi_lt : v.val / (3 * s) < s := (Nat.div_lt_iff_lt_mul hs3_pos).mpr (by
      have : s * (3 * s) = 3 * s * s := Nat.mul_comm s (3 * s)
      have := v.isLt; omega)
    let i : Fin s := ⟨v.val / (3 * s), hi_lt⟩
    have hv_in : v ∈ B i := by simp [B, i]
    have heq : nbhd (tripartiteBlocksGraph s) v = nbhdOn (tripartiteBlocksGraph s) (B i) v := by
      ext u
      rw [mem_nbhd_iff, mem_nbhdOn_iff]
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, tripartiteBlocksGraph, i]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
    dsimp [deg]
    rw [heq]
    exact hdeg_in_B i v hv_in
  have hceil_le : ceilSqrt (3 * s * s) ≤ 2 * s := by
    by_contra hgt
    have hge : 2 * s ≤ ceilSqrt (3 * s * s) - 1 := by omega
    have hmul : (2 * s) * (2 * s) ≤ (ceilSqrt (3 * s * s) - 1) * (ceilSqrt (3 * s * s) - 1) :=
      Nat.mul_le_mul hge hge
    have hlt := ceilSqrt_sub_one_sq_lt hn_pos
    have h4 : 2 * s * (2 * s) = 4 * (s * s) := by
      calc 2 * s * (2 * s) = 2 * (s * (2 * s)) := Nat.mul_assoc 2 s (2 * s)
        _ = 2 * (2 * (s * s)) := by rw [Nat.mul_left_comm s 2 s]
        _ = 4 * (s * s) := by rw [← Nat.mul_assoc]
    have h3s : 3 * s * s = 3 * (s * s) := Nat.mul_assoc 3 s s
    omega
  have hht : 1 ≤ ceilSqrt (3 * s * s) := ceilSqrt_pos hn_pos
  have hpeel := wigderson3ColorLoop_peels_blocks (G := tripartiteBlocksGraph s)
    (ceilSqrt (3 * s * s)) hht Finset.univ (isKColorableOn_univ_iff.mpr h3) B
    (fun i j hij => by
      rw [Finset.disjoint_left]
      intro u hui huj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
      exact hij (Fin.ext (hui.symm.trans huj)))
    (fun i u hu v hadj => by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hadj.1.symm.trans hu)
    (fun i => Finset.card_pos.mp (by rw [hB_card i]; omega))
    (fun i u hu => by rw [hdeg_in_B i u hu]; exact hceil_le)
  have hall_in : (Finset.univ.filter (fun i : Fin s => B i ⊆ Finset.univ)).card = s := by
    have : Finset.univ.filter (fun i : Fin s => B i ⊆ Finset.univ) = Finset.univ := by
      ext i; simp
    rw [this, Finset.card_univ, Fintype.card_fin]
  rw [hall_in] at hpeel
  have hlb : 2 * s ≤ (wigderson3Color (tripartiteBlocksGraph s)).numColors := by
    unfold wigderson3Color wigderson3ColorWithThreshold
    simp only [hht, ↓reduceDIte]
    exact hpeel
  exact ⟨h3, hnot2, hdeg_all, hlb, (wigderson3Color_numColors_le h3).2, by omega⟩

/-- **Exact `k = 2` vs `k = 3` Algorithmic Contrast (`twoColor_poly_decidable_certificate`):**
`2`-colorability is decided exactly in `≤ 2 * n^3` adjacency inspections with an explicit
proper `2`-coloring or odd simple cycle, whereas for `3`-colorable graphs Wigderson's algorithm
achieves a `3 ⌈√n⌉` polynomial-time approximation in `≤ 5 * n^3` adjacency inspections. -/
theorem twoColor_poly_decidable_certificate {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((IsKColorable G 2 ↔ ∃ f, bipartiteTwoColor G = .coloring f) ∧
      (¬ IsKColorable G 2 ↔ ∃ C, bipartiteTwoColor G = .oddCycle C) ∧
      bipartiteTwoColorSteps G ≤ 2 * n * n * n) ∧
    (IsKColorable G 3 →
      IsProperColoring G (wigderson3Color G).numColors (wigderson3Color G).color ∧
      (wigderson3Color G).numColors ≤ 3 * ceilSqrt n ∧
      (wigderson3Color G).steps ≤ 5 * (n * n * n)) :=
  ⟨⟨(bipartiteTwoColor_iff G).1, (bipartiteTwoColor_iff G).2, bipartiteTwoColorSteps_le G⟩,
   fun h3 => ⟨wigderson3Color_isProper G, (wigderson3Color_numColors_le h3).2,
     (wigderson3Color_steps_le G).2⟩⟩

end PNP.Wig83
