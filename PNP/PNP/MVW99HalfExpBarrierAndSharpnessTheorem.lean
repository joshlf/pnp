/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MVW99ExpHierarchyCircuitLBCore

/-!
# The Half-Exponential Barrier and Sharpness Theorems (MVW 1999)

This module formalizes the mathematical optimality and sharpness of the **half-exponential
barrier** discovered by Peter Bro Miltersen, N. V. Vinodchandran, and Osamu Watanabe (1999),
*"Super-Polynomial Versus Half-Exponential Circuit Size in the Exponential Hierarchy"*
(COCOON '99, LNCS 1627, pp. 210–220, `doi:10.1007/3-540-48686-0_21`; BRICS RS-99-46,
`doi:10.7146/brics.v6i46.20116`), together with concrete kernel-checked (`decide`) finite
witnesses.

## Core Results

1. **Generalized Upper Inverse & Trade-Off Score (`Section 1`):**
   For any size function `f : ℕ → ℕ`, we define the computable generalized upper inverse
   `upperInv f y` (the largest `m ≤ y` satisfying `f m ≤ y`, or `0` if `f 0 > y`) and the
   win-win trade-off score
   `tradeoffMin f c n := min (f n) (upperInv f (2 ^ (c * n)))`
   (along with its `EXP`-scale polynomial-exponent counterpart `tradeoffMinExp f c d n`).

2. **The Half-Exponential Barrier Theorem (`Section 2`):**
   - *Universal Ceiling (`half_exponential_barrier_ceiling`):* For EVERY monotone `f` and
     EVERY function `h` dominated by `tradeoffMin f c` (with `h n ≥ N` eventually),
     `h (h n) ≤ 2 ^ (c * n)` holds for all sufficiently large `n`. Thus NO win-win argument
     balancing a circuit-size assumption `SIZE(f)` against an exponential-time simulation of
     size `f⁻¹(2^{O(n)})` can ever surpass the half-exponential barrier `h(h(n)) ≤ 2^{O(n)}`
     (and likewise `h(h(n)) ≤ 2^{c n^d}` at `EXP`-scale).
   - *Both Extremes Collapse to Polynomial:*
     - If `f` is polynomially bounded (`f n ≤ a * (n + 1) ^ k`), then `tradeoffMin f c n` is
       polynomially bounded even though `upperInv f (2 ^ (c * n))` is exponential (`2^{Ω(n/k)}`).
     - If `f` grows at least as fast as ANY stretched exponential `2^{n^{1/k}}` (formalized as
       `∀ r, 2 ^ r ≤ f (r ^ k)` for any `k ≥ 1`, encompassing `2^{n/d}`, `2^{√n}`, and
       `2^{n^{1/k}}`), then `upperInv f (2 ^ (c * n)) < (c * n + 1) ^ k` is strictly
       polynomial, collapsing `tradeoffMin f c n` back to polynomial!
   - *Exact Fixed-Point Optimality of `halfExp`:* For all `c ≥ 1` and `n ≥ 2`,
     `upperInv halfExp (2 ^ n) = halfExp n` and `tradeoffMin halfExp c n = halfExp n`,
     which is both super-polynomial and super-quasipolynomial.

3. **Sharpness Impossibility Theorem (`Section 3`):**
   We prove `no_exact_halfExp_with_sq_exp_resilience`: NO monotone function `f : ℕ → ℕ` can
   simultaneously satisfy a lower half-exponential bound `2 ^ (n / a) ≤ f (f n)` eventually AND
   quadratic-argument `E`-scale self-resilience `f ((f n) ^ 2) ≤ 2 ^ (C * n + B)` eventually.
   This explains mathematically why exact `halfExp` achieves `EXP`-scale polynomial resilience
   (`mvw99_s2EXP_sigma2EXP_halfExp_lb`) while `E`-scale `O(s log s)` resilience uses the
   log-shaved companion `halfExpE` (`mvw99_s2E_sigma2E_halfExpE_lb`).

4. **Concrete Kernel-Checked (`decide`) Witnesses (`Section 4`):**
   Four executable theorems verified directly by the Lean kernel via `decide`:
   - `halfExp_small_exact_table_decide`: exact values of `halfExp n` and
     `halfExp (halfExp n) = 2 ^ n` for `n = 2 .. 8`;
   - `finite_shannon_m3_hard_tt_decide`: finite counting separation on `m = 3` bits showing
     `|(coveredTables 3 0)| < 256` and explicit uncoveredness of `lexFirstHardTT 3 0`;
   - `tradeoffMin_contrast_decide`: concrete evaluation of `tradeoffMin f 1 n` at `n = 6, 7`
     showing `halfExp` strictly outperforming `k ^ 2`, `2 ^ Nat.sqrt k`, and `2 ^ (k / 2)`;
   - `cnfSelfReduce_concrete_two_var_decide`: exact downward self-reduction on concrete
     2-variable CNF formulas recovering satisfying assignments.

## Historical Context (1999–2024)

For twenty-four years after Miltersen–Vinodchandran–Watanabe (1999), the half-exponential
circuit lower bound remained the frontier for `S_2^E`, `Σ_2^E ∩ Π_2^E`, and `MA_E`, precisely
because every classical win-win case split balancing `NP ⊆ SIZE(f)` against `f⁻¹(2^{O(n)})`
hits the `h(h(n)) ≤ 2^{O(n)}` ceiling formalized in Section 2. The barrier was finally broken
in 2023–2024 by Lijie Chen, Shuichi Hirahara, and Hanlin Ren (*"Symmetric Exponential Time
Requires Near-Maximum Circuit Size"*, STOC 2024, extending Chen–Lu–Oliveira–Ren–Santhanam
pseudodeterministic constructions and range-avoidance techniques), who established
near-maximum (`2^n / n`) circuit lower bounds for `S_2^E / 1` and `Σ_2^E` by bypassing the
pure `f`-vs-`f⁻¹` single-round win-win trade-off.
-/

namespace PNP.MVW99

/-! ## Section 1: Computable Upper Inverse and Trade-Off Score -/

/-- Bounded downward scan computing the largest `m ≤ k` such that `f m ≤ y` (or `0` if none). -/
def upperInvAux (f : ℕ → ℕ) (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if f (m + 1) ≤ y then m + 1 else upperInvAux f y m

/-- Generalized upper inverse `f⁻¹(y)`: largest `m ≤ y` with `f m ≤ y` (returning `0` when
`f 0 > y`). Computable directly in the kernel so small instances verify by `decide`. -/
def upperInv (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  upperInvAux f y y

/-- Every value returned by `upperInvAux f y k` is at most `k`. -/
theorem upperInvAux_le_bound (f : ℕ → ℕ) (y : ℕ) : ∀ k : ℕ, upperInvAux f y k ≤ k
  | 0 => le_refl 0
  | k + 1 => by
      unfold upperInvAux
      split_ifs
      · exact le_refl (k + 1)
      · exact le_trans (upperInvAux_le_bound f y k) (Nat.le_succ k)

/-- `upperInv f y ≤ y` unconditionally. -/
theorem upperInv_le_self (f : ℕ → ℕ) (y : ℕ) : upperInv f y ≤ y :=
  upperInvAux_le_bound f y y

/-- Whenever `f 0 ≤ y`, `f (upperInvAux f y k) ≤ y`. -/
theorem f_upperInvAux_le {f : ℕ → ℕ} {y : ℕ} (h0 : f 0 ≤ y) :
    ∀ k : ℕ, f (upperInvAux f y k) ≤ y
  | 0 => h0
  | k + 1 => by
      unfold upperInvAux
      split_ifs with h
      · exact h
      · exact f_upperInvAux_le h0 k

/-- Whenever `f 0 ≤ y`, the generalized upper inverse satisfies `f (upperInv f y) ≤ y`. -/
theorem f_upperInv_le {f : ℕ → ℕ} {y : ℕ} (h0 : f 0 ≤ y) :
    f (upperInv f y) ≤ y :=
  f_upperInvAux_le h0 y

/-- Maximality of `upperInvAux`: any `m ≤ k` satisfying `f m ≤ y` obeys `m ≤ upperInvAux f y k`. -/
theorem le_upperInvAux {f : ℕ → ℕ} {y : ℕ} :
    ∀ {k m : ℕ}, m ≤ k → f m ≤ y → m ≤ upperInvAux f y k
  | 0, m, hmk, _ => by omega
  | k + 1, m, hmk, hfm => by
      unfold upperInvAux
      split_ifs with h
      · exact hmk
      · have hne : m ≠ k + 1 := fun heq => h (heq ▸ hfm)
        exact le_upperInvAux (by omega) hfm

/-- Maximality of `upperInv`: any `m ≤ y` with `f m ≤ y` satisfies `m ≤ upperInv f y`. -/
theorem le_upperInv {f : ℕ → ℕ} {y m : ℕ} (hmy : m ≤ y) (hfm : f m ≤ y) :
    m ≤ upperInv f y :=
  le_upperInvAux hmy hfm

/-- If `y < f 0` and `f` is monotone, then `upperInvAux f y k = 0`. -/
theorem upperInvAux_eq_zero_of_lt_f0 {f : ℕ → ℕ} {y : ℕ}
    (hmono : ∀ a b, a ≤ b → f a ≤ f b) (hlt : y < f 0) :
    ∀ k : ℕ, upperInvAux f y k = 0
  | 0 => rfl
  | k + 1 => by
      unfold upperInvAux
      have hge : f 0 ≤ f (k + 1) := hmono 0 (k + 1) (Nat.zero_le _)
      have hnot : ¬ f (k + 1) ≤ y := by omega
      simp only [hnot, ↓reduceIte]
      exact upperInvAux_eq_zero_of_lt_f0 hmono hlt k

/-- Strict upper bound on `upperInv`: if `f` is monotone, `1 ≤ m`, and `y < f m`,
then `upperInv f y < m`. -/
theorem upperInv_lt_of_gt {f : ℕ → ℕ} {y m : ℕ}
    (hmono : ∀ a b, a ≤ b → f a ≤ f b) (hm1 : 1 ≤ m) (hgt : y < f m) :
    upperInv f y < m := by
  by_cases h0 : f 0 ≤ y
  · have hle : f (upperInv f y) ≤ y := f_upperInv_le h0
    by_contra hge
    have hm_le : m ≤ upperInv f y := by omega
    have hfm := hmono m (upperInv f y) hm_le
    omega
  · have hzero : upperInv f y = 0 :=
      upperInvAux_eq_zero_of_lt_f0 hmono (by omega) y
    omega

/-- Non-strict upper bound on `upperInv`: if `f` is monotone and `y < f m`,
then `upperInv f y ≤ m`. -/
theorem upperInv_le_of_gt {f : ℕ → ℕ} {y m : ℕ}
    (hmono : ∀ a b, a ≤ b → f a ≤ f b) (hgt : y < f m) :
    upperInv f y ≤ m := by
  cases m with
  | zero =>
      have hzero : upperInv f y = 0 :=
        upperInvAux_eq_zero_of_lt_f0 hmono hgt y
      omega
  | succ m' =>
      exact Nat.le_of_lt (upperInv_lt_of_gt hmono (Nat.succ_pos m') hgt)

/-- Monotonicity of `upperInv f` in its target argument `y` (for monotone `f`). -/
theorem upperInv_mono_arg {f : ℕ → ℕ} (hmono : ∀ a b, a ≤ b → f a ≤ f b)
    {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) : upperInv f y₁ ≤ upperInv f y₂ := by
  by_cases h0 : f 0 ≤ y₁
  · exact le_upperInv (le_trans (upperInv_le_self f y₁) hy)
      (le_trans (f_upperInv_le h0) hy)
  · rw [upperInv, upperInvAux_eq_zero_of_lt_f0 hmono (by omega) y₁]
    exact Nat.zero_le _

/-- `E`-scale MVW99 win-win trade-off score balancing `f n` against `f⁻¹(2 ^ (c * n))`. -/
def tradeoffMin (f : ℕ → ℕ) (c n : ℕ) : ℕ :=
  min (f n) (upperInv f (2 ^ (c * n)))

/-- `EXP`-scale MVW99 win-win trade-off score balancing `f n` against `f⁻¹(2 ^ (c * (n + 1) ^ d))`. -/
def tradeoffMinExp (f : ℕ → ℕ) (c d n : ℕ) : ℕ :=
  min (f n) (upperInv f (2 ^ (c * (n + 1) ^ d)))

/-! ## Section 2: The Half-Exponential Barrier Theorem -/

/-- **Universal Half-Exponential Barrier Ceiling (`E`-scale):**
For ANY monotone function `f : ℕ → ℕ`, ANY constant `c ≥ 1`, and ANY target growth function
`h : ℕ → ℕ` dominated by `tradeoffMin f c` on `n ≥ N` with `h n ≥ N` eventually:
necessarily `h (h n) ≤ 2 ^ (c * n)` for all sufficiently large `n`.
Thus NO case-split win-win balancing `f` against `f⁻¹ ∘ exp` can surpass half-exponential growth! -/
theorem half_exponential_barrier_ceiling {f h : ℕ → ℕ} {c N : ℕ}
    (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hc : 1 ≤ c)
    (hdom : ∀ n ≥ N, h n ≤ tradeoffMin f c n)
    (hgeN : ∀ n ≥ N, N ≤ h n) :
    ∃ N' : ℕ, ∀ n ≥ N', h (h n) ≤ 2 ^ (c * n) := by
  refine ⟨max N (f 0), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnf0 : f 0 ≤ n := le_trans (le_max_right _ _) hn
  have hf0_pow : f 0 ≤ 2 ^ (c * n) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : n ≤ c * n := Nat.le_mul_of_pos_left n hc
    exact le_trans (le_trans hnf0 (Nat.le_of_lt h1))
      (Nat.pow_le_pow_right (by decide) h2)
  have hdom_n := hdom n hnN
  have h_le_inv : h n ≤ upperInv f (2 ^ (c * n)) := le_trans hdom_n (min_le_right _ _)
  have h_hh_le_fh : h (h n) ≤ f (h n) :=
    le_trans (hdom (h n) (hgeN n hnN)) (min_le_left _ _)
  exact le_trans h_hh_le_fh
    (le_trans (hf_mono _ _ h_le_inv) (f_upperInv_le hf0_pow))

/-- **Universal Half-Exponential Barrier Ceiling (`EXP`-scale):**
Even allowing polynomial exponents `2 ^ (c * (n + 1) ^ d)` (`c ≥ 1`, `d ≥ 1`) on the simulation
side, ANY target `h` dominated by `tradeoffMinExp f c d` with `h n ≥ N` satisfies
`h (h n) ≤ 2 ^ (c * (n + 1) ^ d)` for all sufficiently large `n`. -/
theorem half_exponential_barrier_ceiling_exp {f h : ℕ → ℕ} {c d N : ℕ}
    (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hdom : ∀ n ≥ N, h n ≤ tradeoffMinExp f c d n)
    (hgeN : ∀ n ≥ N, N ≤ h n) :
    ∃ N' : ℕ, ∀ n ≥ N', h (h n) ≤ 2 ^ (c * (n + 1) ^ d) := by
  refine ⟨max N (f 0), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnf0 : f 0 ≤ n := le_trans (le_max_right _ _) hn
  have hf0_pow : f 0 ≤ 2 ^ (c * (n + 1) ^ d) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have hge : n + 1 ≤ (n + 1) ^ d := by
      cases d with
      | zero => omega
      | succ d' =>
          rw [Nat.pow_succ]
          exact Nat.le_mul_of_pos_left (n + 1) (Nat.one_le_pow d' (n + 1) (Nat.succ_pos n))
    have hcm : (n + 1) ^ d ≤ c * (n + 1) ^ d := Nat.le_mul_of_pos_left _ hc
    have h2 : n ≤ c * (n + 1) ^ d := by omega
    exact le_trans (le_trans hnf0 (Nat.le_of_lt h1))
      (Nat.pow_le_pow_right (by decide) h2)
  have hdom_n := hdom n hnN
  have h_le_inv : h n ≤ upperInv f (2 ^ (c * (n + 1) ^ d)) := le_trans hdom_n (min_le_right _ _)
  have h_hh_le_fh : h (h n) ≤ f (h n) :=
    le_trans (hdom (h n) (hgeN n hnN)) (min_le_left _ _)
  exact le_trans h_hh_le_fh
    (le_trans (hf_mono _ _ h_le_inv) (f_upperInv_le hf0_pow))

/-- **Slow-Extremum Collapse (Polynomial `f`):**
If `f` is polynomially bounded (`f n ≤ a * (n + 1) ^ k`), then `tradeoffMin f c n` is also
polynomially bounded, even though `upperInv f (2 ^ (c * n))` grows exponentially. -/
theorem tradeoffMin_poly_collapse_slow {f : ℕ → ℕ} {a k c : ℕ}
    (hf : ∀ n, f n ≤ a * (n + 1) ^ k) (n : ℕ) :
    tradeoffMin f c n ≤ a * (n + 1) ^ k :=
  le_trans (min_le_left _ _) (hf n)

/-- Companion exponential lower bound on the inverse of a polynomial:
for `f m = (m + 1) ^ k` (`k ≥ 1`), `upperInv f (2 ^ n) ≥ 2 ^ (n / (2 * k))` for all `n ≥ 2 * k`. -/
theorem upperInv_poly_is_exp {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    2 ^ (n / (2 * k)) ≤ upperInv (fun m => (m + 1) ^ k) (2 ^ n) := by
  set m := 2 ^ (n / (2 * k))
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ 2 (by decide)
  have hq : 1 ≤ n / (2 * k) := Nat.div_pos hn (by omega)
  have hle_y : m ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_self n (2 * k))
  have hfm : (m + 1) ^ k ≤ 2 ^ n := by
    have hm1 : m + 1 ≤ 2 ^ (n / (2 * k) + 1) := by
      have hpow : 2 ^ (n / (2 * k) + 1) = 2 * m := by rw [Nat.pow_succ]; ring
      omega
    have hpowk : (m + 1) ^ k ≤ 2 ^ (k * (n / (2 * k) + 1)) := by
      calc (m + 1) ^ k ≤ (2 ^ (n / (2 * k) + 1)) ^ k := Nat.pow_le_pow_left hm1 k
        _ = 2 ^ ((n / (2 * k) + 1) * k) := (Nat.pow_mul 2 _ k).symm
        _ = 2 ^ (k * (n / (2 * k) + 1)) := by rw [Nat.mul_comm]
    have hexp : k * (n / (2 * k) + 1) ≤ n := by
      have hmul : 2 * k * (n / (2 * k)) ≤ n := Nat.mul_div_le n (2 * k)
      have hdiv : n / (2 * k) + 1 ≤ 2 * (n / (2 * k)) := by omega
      calc k * (n / (2 * k) + 1) ≤ k * (2 * (n / (2 * k))) := Nat.mul_le_mul_left k hdiv
        _ = 2 * k * (n / (2 * k)) := by ring
        _ ≤ n := hmul
    exact le_trans hpowk (Nat.pow_le_pow_right (by decide) hexp)
  exact le_upperInv hle_y hfm

/-- **Fast-Extremum Collapse (Stretched-Exponential `f(n) ≥ 2^{n^{1/k}}`):**
If `f` is monotone and satisfies `2 ^ r ≤ f (r ^ k)` for all `r` (capturing `2 ^ (n ^ (1/k))`
for every `k ≥ 1`), then `upperInv f (2 ^ (c * n)) < (c * n + 1) ^ k`, collapsing
`tradeoffMin f c n` strictly below a degree-`k` polynomial! -/
theorem tradeoffMin_stretched_exp_collapse_fast {f : ℕ → ℕ} {k c : ℕ}
    (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hfast : ∀ r : ℕ, 2 ^ r ≤ f (r ^ k)) (n : ℕ) :
    upperInv f (2 ^ (c * n)) < (c * n + 1) ^ k ∧
    tradeoffMin f c n < (c * n + 1) ^ k := by
  have hm1 : 1 ≤ (c * n + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
  have hgt : 2 ^ (c * n) < f ((c * n + 1) ^ k) :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (c * n)))
      (hfast (c * n + 1))
  have hinv : upperInv f (2 ^ (c * n)) < (c * n + 1) ^ k :=
    upperInv_lt_of_gt hf_mono hm1 hgt
  exact ⟨hinv, lt_of_le_of_lt (min_le_right _ _) hinv⟩

/-- Corollary for `f m = 2 ^ Nat.sqrt m` (`ε = 1/2`): `tradeoffMin` collapses strictly below
`(c * n + 1) ^ 2` for every `c, n : ℕ`. -/
theorem tradeoffMin_sqrt_exp_collapse (c n : ℕ) :
    tradeoffMin (fun m => 2 ^ Nat.sqrt m) c n < (c * n + 1) ^ 2 := by
  have hmono : ∀ a b, a ≤ b → 2 ^ Nat.sqrt a ≤ 2 ^ Nat.sqrt b :=
    fun _ _ hab => Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_sqrt hab)
  have hfast : ∀ r : ℕ, 2 ^ r ≤ 2 ^ Nat.sqrt (r ^ 2) := by
    intro r
    have hsq : Nat.sqrt (r * r) = r := Nat.sqrt_eq r
    have hpow : r ^ 2 = r * r := by ring
    rw [hpow, hsq]
  exact (tradeoffMin_stretched_exp_collapse_fast hmono hfast n).2

/-- Corollary for `f m = 2 ^ (m / d)` (`d ≥ 1`, exponential growth): `tradeoffMin` collapses
strictly below the linear bound `d * (c * n + 1)`! -/
theorem tradeoffMin_exp_collapse_linear {d : ℕ} (hd : 1 ≤ d) (c n : ℕ) :
    tradeoffMin (fun m => 2 ^ (m / d)) c n < d * (c * n + 1) := by
  have hmono : ∀ a b, a ≤ b → 2 ^ (a / d) ≤ 2 ^ (b / d) :=
    fun _ _ hab => Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hab)
  have hm1 : 1 ≤ d * (c * n + 1) := by
    calc 1 = 1 * 1 := rfl
      _ ≤ d * (c * n + 1) := Nat.mul_le_mul hd (Nat.succ_pos _)
  have hdiv : (d * (c * n + 1)) / d = c * n + 1 := Nat.mul_div_right (c * n + 1) (by omega)
  have hgt : 2 ^ (c * n) < 2 ^ ((d * (c * n + 1)) / d) := by
    rw [hdiv]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (c * n))
  exact lt_of_le_of_lt (min_le_right _ _) (upperInv_lt_of_gt hmono hm1 hgt)

/-- **Exact Upper Inverse of `halfExp` on Powers of Two:**
For every `n ≥ 2`, `upperInv halfExp (2 ^ n) = halfExp n`! -/
theorem upperInv_halfExp_two_pow {n : ℕ} (hn : 2 ≤ n) :
    upperInv halfExp (2 ^ n) = halfExp n := by
  have hcomp : halfExp (halfExp n) = 2 ^ n := halfExp_comp_eq hn
  have hle_y : halfExp n ≤ 2 ^ n := by
    have hlt : n < halfExp n := le_halfExp_succ n
    have hlt2 : halfExp n < halfExp (halfExp n) := halfExp_strictMono hlt
    omega
  have hge : halfExp n ≤ upperInv halfExp (2 ^ n) :=
    le_upperInv hle_y (le_of_eq hcomp)
  have hlt_succ : 2 ^ n < halfExp (halfExp n + 1) := by
    rw [← hcomp]
    exact halfExp_strictMono (Nat.lt_succ_self (halfExp n))
  have hle : upperInv halfExp (2 ^ n) < halfExp n + 1 :=
    upperInv_lt_of_gt (fun _ _ h => halfExp_mono h) (Nat.succ_pos _) hlt_succ
  omega

/-- **Fixed-Point Optimality of `halfExp` under `tradeoffMin`:**
For every `c ≥ 1` and `n ≥ 2`, `tradeoffMin halfExp c n = halfExp n` — matching the exact
half-exponential fixed point and strictly dominating every polynomial and stretched-exponential
choice of `f`. -/
theorem tradeoffMin_halfExp_exact {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    tradeoffMin halfExp c n = halfExp n := by
  unfold tradeoffMin
  have h2le : 2 ^ n ≤ 2 ^ (c * n) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left n hc)
  have hinv_ge : halfExp n ≤ upperInv halfExp (2 ^ (c * n)) := by
    rw [← upperInv_halfExp_two_pow hn]
    exact upperInv_mono_arg (fun _ _ h => halfExp_mono h) h2le
  exact Nat.min_eq_left hinv_ge

/-- The `halfExp` trade-off score is simultaneously super-polynomial and super-quasipolynomial. -/
theorem tradeoffMin_halfExp_isSuperQuasiPoly {c : ℕ} (hc : 1 ≤ c) :
    IsSuperPoly (tradeoffMin halfExp c) ∧ IsSuperQuasiPoly (tradeoffMin halfExp c) := by
  have hsqp : IsSuperQuasiPoly (tradeoffMin halfExp c) := by
    intro d
    obtain ⟨N, hN⟩ := halfExp_isSuperQuasiPoly d
    refine ⟨max N 2, fun n hn => ?_⟩
    rw [tradeoffMin_halfExp_exact hc (le_trans (le_max_right _ _) hn)]
    exact hN n (le_trans (le_max_left _ _) hn)
  exact ⟨hsqp.isSuperPoly, hsqp⟩

/-! ## Section 3: Sharpness Impossibility Theorem (Why `E`-Scale Needs Log Shaving) -/

/-- **Sharpness Impossibility (`no_exact_halfExp_with_sq_exp_resilience`):**
NO monotone function `f : ℕ → ℕ` can simultaneously satisfy:
1. A half-exponential lower bound `2 ^ (n / a) ≤ f (f n)` for all sufficiently large `n`, AND
2. Quadratic-argument `E`-scale self-resilience `f ((f n) ^ 2) ≤ 2 ^ (C * n + B)` eventually!

Proof idea: Combining (1) and (2) forces `(f n) ^ 2 < f (K * n)` for `K = 2 a (C + 1) + 2` and all
large `n`, which iterates to `f (K ^ t * n₀) ≥ 2 ^ (2 ^ t)`. Applying this lower bound a second
time at `M = K ^ t * n₀` yields a triple-exponential lower bound on `f (f M)` that contradicts
the double-exponential upper bound `f (f M) ≤ 2 ^ (C * M + B)` for large `t`.

This explains why `E`-scale MVW99 win-win lower bounds (`mvw99_s2E_sigma2E_halfExpE_lb`) shave
a logarithmic factor (`halfExpE n = halfExp n / (log₂(halfExp n) + 2)`), whereas `EXP`-scale
(`mvw99_s2EXP_sigma2EXP_halfExp_lb`) supports exact `halfExp` under polynomial blowups. -/
theorem no_exact_halfExp_with_sq_exp_resilience {f : ℕ → ℕ}
    (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (hlow : ∃ a N₁ : ℕ, 1 ≤ a ∧ ∀ n ≥ N₁, 2 ^ (n / a) ≤ f (f n))
    (hsq : ∃ C B N₂ : ℕ, ∀ n ≥ N₂, f ((f n) ^ 2) ≤ 2 ^ (C * n + B)) :
    False := by
  obtain ⟨a, N₁, ha1, hlow⟩ := hlow
  obtain ⟨C, B, N₂, hsq⟩ := hsq
  set N := max (max N₁ N₂) (max (B + 2) (2 * a))
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNB : B + 2 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNa : 2 * a ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 1: `f` must reach at least `2` at some `n₀ ≥ N`.
  have hex2 : ∃ n₀ ≥ N, 2 ≤ f n₀ := by
    by_contra hall
    have hlt2 : ∀ n ≥ N, f n ≤ 1 := by
      intro n hn
      by_contra hge2
      exact hall ⟨n, hn, by omega⟩
    let nBig := max N (a * (f 1 + 2))
    have hnBig_N : N ≤ nBig := le_max_left _ _
    have hfn_le1 : f nBig ≤ 1 := hlt2 nBig hnBig_N
    have hff_le : f (f nBig) ≤ f 1 := hf_mono _ _ hfn_le1
    have hdiv : f 1 + 2 ≤ nBig / a := by
      have h1 : a * (f 1 + 2) ≤ nBig := le_max_right _ _
      have h2 := Nat.div_le_div_right (c := a) h1
      rw [Nat.mul_div_right (f 1 + 2) (by omega)] at h2
      exact h2
    have hpow := hlow nBig (le_trans hN1 hnBig_N)
    have hlt_pow : f 1 < 2 ^ (nBig / a) :=
      lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨n₀, hn₀_N, hfn₀⟩ := hex2
  -- Step 2: For `K = 2 * a * (C + 1) + 2`, every `n ≥ N` satisfies `(f n) ^ 2 < f (K * n)`.
  set K := 2 * a * (C + 1) + 2
  have hK2 : 2 ≤ K := by dsimp only [K]; omega
  have hstep : ∀ n ≥ N, (f n) ^ 2 < f (K * n) := by
    intro n hn
    by_contra hle
    have hle' : f (K * n) ≤ (f n) ^ 2 := by omega
    have hKn_N : N ≤ K * n := le_trans hn (Nat.le_mul_of_pos_left n (by omega))
    have h1 : 2 ^ ((K * n) / a) ≤ f (f (K * n)) := hlow (K * n) (le_trans hN1 hKn_N)
    have h2 : f (f (K * n)) ≤ f ((f n) ^ 2) := hf_mono _ _ hle'
    have h3 : f ((f n) ^ 2) ≤ 2 ^ (C * n + B) := hsq n (le_trans hN2 hn)
    have hpow_le : 2 ^ ((K * n) / a) ≤ 2 ^ (C * n + B) := le_trans h1 (le_trans h2 h3)
    have hexp_le : (K * n) / a ≤ C * n + B := by
      by_contra hgt
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : C * n + B < (K * n) / a)
      omega
    have hdiv_ge : 2 * (C + 1) * n ≤ (K * n) / a := by
      have hmul : a * (2 * (C + 1) * n) ≤ K * n := by
        calc a * (2 * (C + 1) * n) = (2 * a * (C + 1)) * n := by ring
          _ ≤ K * n := Nat.mul_le_mul_right n (by dsimp only [K]; omega)
      have hd := Nat.div_le_div_right (c := a) hmul
      rwa [Nat.mul_div_right _ (by omega)] at hd
    have h2cn : 2 * (C + 1) * n = 2 * (C * n) + 2 * n := by ring
    omega
  -- Step 3: Iterating Step 2 yields `2 ^ (2 ^ t) ≤ f (K ^ t * n₀)` for all `t : ℕ`.
  have hiter : ∀ t : ℕ, 2 ^ (2 ^ t) ≤ f (K ^ t * n₀) := by
    intro t
    induction t with
    | zero => simpa using hfn₀
    | succ t ih =>
        have hKt_ge : N ≤ K ^ t * n₀ :=
          le_trans hn₀_N (Nat.le_mul_of_pos_left n₀ (Nat.one_le_pow t K (by omega)))
        have hlt := hstep (K ^ t * n₀) hKt_ge
        have hKeq : K * (K ^ t * n₀) = K ^ (t + 1) * n₀ := by rw [Nat.pow_succ]; ring
        rw [hKeq] at hlt
        have hsq_le : (2 ^ (2 ^ t)) ^ 2 ≤ (f (K ^ t * n₀)) ^ 2 := Nat.pow_le_pow_left ih 2
        have hpow_eq : (2 ^ (2 ^ t)) ^ 2 = 2 ^ (2 ^ (t + 1)) := by
          rw [← Nat.pow_mul, Nat.pow_succ]
        omega
  -- Step 4: Upper bound `K ^ r * n₀ ≤ 2 ^ (L * (r + 1))` with `L = log₂ K + log₂ n₀ + 3`.
  set L := Nat.log2 K + Nat.log2 n₀ + 3
  have hL3 : 3 ≤ L := by dsimp only [L]; omega
  have hK_lt : K ≤ 2 ^ L := by
    have h1 : K < 2 ^ (Nat.log2 K + 1) := lt_two_pow_log2_succ (by omega)
    exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) (by dsimp only [L]; omega))
  have hn0_lt : n₀ ≤ 2 ^ L := by
    have h1 : n₀ < 2 ^ (Nat.log2 n₀ + 1) := lt_two_pow_log2_succ (by omega)
    exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) (by dsimp only [L]; omega))
  have hpow_upper : ∀ r : ℕ, K ^ r * n₀ ≤ 2 ^ (L * (r + 1)) := by
    intro r
    calc K ^ r * n₀ ≤ (2 ^ L) ^ r * 2 ^ L := Nat.mul_le_mul (Nat.pow_le_pow_left hK_lt r) hn0_lt
      _ = 2 ^ (L * r) * 2 ^ L := by rw [Nat.pow_mul]
      _ = 2 ^ (L * (r + 1)) := (Nat.pow_add 2 (L * r) L).symm
  -- Step 5: Pick `t` large so `s = 2 ^ t / (2 * L)` satisfies both `L * (s + 1) ≤ 2 ^ t`
  -- and `C * (K ^ t * n₀) + B < 2 ^ s`, contradicting `2 ^ (2 ^ s) ≤ f (f (K ^ t * n₀))`.
  set A := 2 * L * (L + B + C + 4)
  obtain ⟨T₀, hT₀⟩ := scaled_poly_lt_two_pow A 1
  set t := max T₀ (2 * L + 4)
  have ht_T0 : T₀ ≤ t := le_max_left _ _
  have ht_ge : 2 * L + 4 ≤ t := le_max_right _ _
  have hAt : A * t < 2 ^ t := by
    have h := hT₀ t ht_T0
    simp only [Nat.pow_one] at h
    have hle : A * t ≤ A * (t + 1) := Nat.mul_le_mul_left A (Nat.le_succ t)
    omega
  set s := 2 ^ t / (2 * L)
  have hLs_le : L * (s + 1) ≤ 2 ^ t := by
    have h1 : 2 * L * s ≤ 2 ^ t := Nat.mul_div_le (2 ^ t) (2 * L)
    have h2 : 2 * L ≤ 2 ^ t := le_trans (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := t)))
    have h3 : 2 * (L * s) = 2 * L * s := by ring
    have h4 : L * (s + 1) = L * s + L := by ring
    omega
  set M := K ^ t * n₀
  have hM_N : N ≤ M :=
    le_trans hn₀_N (Nat.le_mul_of_pos_left n₀ (Nat.one_le_pow t K (by omega)))
  have hKs_le_fM : K ^ s * n₀ ≤ f M :=
    le_trans (hpow_upper s) (le_trans (Nat.pow_le_pow_right (by decide) hLs_le) (hiter t))
  have hffM_low : 2 ^ (2 ^ s) ≤ f (f M) :=
    le_trans (hiter s) (hf_mono _ _ hKs_le_fM)
  have hffM_high : f (f M) ≤ 2 ^ (C * M + B) := by
    have hf_le_sq : f M ≤ (f M) ^ 2 := by
      rw [Nat.pow_two]
      cases hfm : f M with
      | zero => omega
      | succ k => exact Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos k)
    exact le_trans (hf_mono _ _ hf_le_sq) (hsq M (le_trans hN2 hM_N))
  have h2s_le : 2 ^ s ≤ C * M + B := by
    by_contra hgt
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : C * M + B < 2 ^ s)
    omega
  -- Upper bound `C * M + B < 2 ^ s`:
  have hCM_le : C * M + B < 2 ^ (L * (t + 1) + C + B + 1) := by
    have hM_le : M ≤ 2 ^ (L * (t + 1)) := hpow_upper t
    have hC_le : C + 1 ≤ 2 ^ C := by
      have hgen : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
        intro k; induction k with
        | zero => decide
        | succ k ihk =>
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            omega
      exact hgen C
    have hB_le : B < 2 ^ B := Nat.lt_two_pow_self
    have hCM : C * M ≤ 2 ^ (L * (t + 1) + C) := by
      calc C * M ≤ 2 ^ C * 2 ^ (L * (t + 1)) := Nat.mul_le_mul (by omega) hM_le
        _ = 2 ^ (C + L * (t + 1)) := (Nat.pow_add 2 C _).symm
        _ = 2 ^ (L * (t + 1) + C) := by rw [Nat.add_comm]
    have h1 : 2 ^ (L * (t + 1) + C) ≤ 2 ^ (L * (t + 1) + C + B) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : B < 2 ^ (L * (t + 1) + C + B) :=
      lt_of_lt_of_le hB_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow : 2 ^ (L * (t + 1) + C + B + 1) = 2 * 2 ^ (L * (t + 1) + C + B) := by
      rw [Nat.pow_succ]; ring
    omega
  have hexp_lt : L * (t + 1) + C + B + 1 ≤ s := by
    have hlin : L * (t + 1) + C + B + 1 ≤ (L + B + C + 4) * t := by
      have h1 : L * (t + 1) = L * t + L := by ring
      have h2 : (L + B + C + 4) * t = L * t + B * t + C * t + 4 * t := by ring
      have hB1 : B ≤ B * t := Nat.le_mul_of_pos_right B (by omega)
      have hC1 : C ≤ C * t := Nat.le_mul_of_pos_right C (by omega)
      omega
    have hmul : 2 * L * (L * (t + 1) + C + B + 1) ≤ 2 ^ t := by
      calc 2 * L * (L * (t + 1) + C + B + 1)
          ≤ 2 * L * ((L + B + C + 4) * t) := Nat.mul_le_mul_left _ hlin
        _ = A * t := by dsimp only [A]; ring
        _ ≤ 2 ^ t := Nat.le_of_lt hAt
    have hd := Nat.div_le_div_right (c := 2 * L) hmul
    rwa [Nat.mul_div_right _ (by omega)] at hd
  have h2s_gt : C * M + B < 2 ^ s :=
    lt_of_lt_of_le hCM_le (Nat.pow_le_pow_right (by decide) hexp_lt)
  omega

/-! ## Section 4: Concrete Kernel-Checked (`decide`) Sharpness Witnesses -/

/-- **Kernel Witness 1 (`decide`):**
Exact evaluation of `halfExp` and its exact functional-square-root identity
`halfExp (halfExp n) = 2 ^ n` across `n = 2 .. 8`. -/
theorem halfExp_small_exact_table_decide :
    halfExp 2 = 3 ∧ halfExp 3 = 4 ∧ halfExp 4 = 8 ∧ halfExp 5 = 10 ∧
    halfExp 6 = 12 ∧ halfExp 7 = 14 ∧ halfExp 8 = 16 ∧
    halfExp (halfExp 2) = 2 ^ 2 ∧ halfExp (halfExp 3) = 2 ^ 3 ∧
    halfExp (halfExp 4) = 2 ^ 4 ∧ halfExp (halfExp 5) = 2 ^ 5 ∧
    halfExp (halfExp 6) = 2 ^ 6 ∧ halfExp (halfExp 7) = 2 ^ 7 ∧
    halfExp (halfExp 8) = 2 ^ 8 := by
  decide

/-- **Kernel Witness 2 (`decide`):**
Finite Shannon counting separation on `m = 3` input bits (`2 ^ 3 = 8` rows, `256` total Boolean
functions) against size-`0` circuits (`circuitEncLen 3 0 = 3 < 8`), plus full `lexFirstHardTT`
extraction on `m = 2` bits (`16` truth tables): `(coveredTables 3 0)` has strictly fewer than
`256` entries and omits the all-false `8`-bit truth table, while `lexFirstHardTT 2 0` is an
explicit `4`-bit truth table omitted from `coveredTables 2 0`. -/
theorem finite_shannon_m3_hard_tt_decide :
    circuitEncLen 3 0 = 3 ∧
    (coveredTables 3 0).length < 2 ^ (2 ^ 3) ∧
    (coveredTables 3 0).contains (List.replicate (2 ^ 3) false) = false ∧
    (lexFirstHardTT 2 0).length = 2 ^ 2 ∧
    (coveredTables 2 0).contains (lexFirstHardTT 2 0) = false := by
  decide

/-- Kernel-reducible structural-fuel integer square root auxiliary scan. -/
def natSqrtKernelAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if (r + 1) * (r + 1) ≤ n then r + 1 else natSqrtKernelAux n r

/-- Kernel-reducible integer square root (`natSqrtKernel n = Nat.sqrt n`), used for
instantaneous `decide` evaluation in `tradeoffMin_contrast_decide`. -/
def natSqrtKernel (n : ℕ) : ℕ :=
  natSqrtKernelAux n n

/-- `natSqrtKernel` agrees with `Nat.sqrt` on every natural number. -/
theorem natSqrtKernel_eq_sqrt (n : ℕ) : natSqrtKernel n = Nat.sqrt n := by
  have hle : ∀ k : ℕ, natSqrtKernelAux n k * natSqrtKernelAux n k ≤ n := by
    intro k; induction k with
    | zero => simp [natSqrtKernelAux]
    | succ k ih =>
        unfold natSqrtKernelAux
        split_ifs with h
        · exact h
        · exact ih
  have hge : ∀ k r : ℕ, r ≤ k → r * r ≤ n → r ≤ natSqrtKernelAux n k := by
    intro k; induction k with
    | zero => intro r hr _; omega
    | succ k ih =>
        intro r hr hrr
        unfold natSqrtKernelAux
        split_ifs with h
        · exact hr
        · have hne : r ≠ k + 1 := fun heq => h (heq ▸ hrr)
          exact ih r (by omega) hrr
  have h1 : natSqrtKernel n * natSqrtKernel n ≤ n := hle n
  have h2 : Nat.sqrt n ≤ natSqrtKernel n :=
    hge n (Nat.sqrt n) (Nat.sqrt_le_self n) (Nat.sqrt_le n)
  have h3 : natSqrtKernel n ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  omega

/-- **Kernel Witness 3 (`decide`):**
Direct evaluation of the MVW99 trade-off score `tradeoffMin f 1 n = min (f n) (upperInv f (2 ^ n))`
at `n = 6` (`2 ^ 6 = 64`) and `n = 7` (`2 ^ 7 = 128`), demonstrating concretely that `halfExp`
strictly beats quadratic (`k ^ 2`), square-root stretched-exponential (`2 ^ natSqrtKernel k`),
and half-rate exponential (`2 ^ (k / 2)`). -/
theorem tradeoffMin_contrast_decide :
    tradeoffMin halfExp 1 6 = 12 ∧
    tradeoffMin (fun k => k ^ 2) 1 6 = 8 ∧
    tradeoffMin (fun k => 2 ^ natSqrtKernel k) 1 6 = 4 ∧
    tradeoffMin (fun k => 2 ^ (k / 2)) 1 6 = 8 ∧
    tradeoffMin halfExp 1 7 = 14 ∧
    tradeoffMin (fun k => k ^ 2) 1 7 = 11 ∧
    tradeoffMin (fun k => 2 ^ natSqrtKernel k) 1 7 = 4 ∧
    tradeoffMin (fun k => 2 ^ (k / 2)) 1 7 = 8 := by
  decide

/-- Executable brute-force `2`-variable CNF satisfiability decider for concrete self-reduction
witness verification. -/
def decideSat2Var (φ : CNFFormula) : Bool :=
  (wordsOfLen 2).any fun w => evalCNF (fun i => w.getD i false) φ

/-- Concrete 2-variable CNF formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁)` with unique satisfying
assignment `[true, true]`. -/
def concreteCNFUnique : CNFFormula :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)]]

/-- Concrete 2-variable CNF formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)` satisfied by `[false, true]` and
`[true, true]`, whose lexicographically first witness is `[false, true]`. -/
def concreteCNFLexFirst : CNFFormula :=
  [[(0, true), (1, true)], [(0, false), (1, true)]]

/-- **Kernel Witness 4 (`decide`):**
Exact downward self-reduction `cnfSelfReduce` recovers `[true, true]` for `concreteCNFUnique`
and the lexicographically first satisfying witness `[false, true]` for `concreteCNFLexFirst`,
both directly verified by `evalCNF`. -/
theorem cnfSelfReduce_concrete_two_var_decide :
    cnfSelfReduce decideSat2Var 0 2 concreteCNFUnique = [true, true] ∧
    evalCNF (fun i => (cnfSelfReduce decideSat2Var 0 2 concreteCNFUnique).getD i false)
      concreteCNFUnique = true ∧
    cnfSelfReduce decideSat2Var 0 2 concreteCNFLexFirst = [false, true] ∧
    evalCNF (fun i => (cnfSelfReduce decideSat2Var 0 2 concreteCNFLexFirst).getD i false)
      concreteCNFLexFirst = true := by
  decide

/-! ## Section 5: Packaged MVW99 Barrier & Sharpness Synthesis -/

/-- **Packaged Half-Exponential Barrier & Sharpness Theorem:**
Collects the universal `E`-scale barrier ceiling, slow/fast polynomial collapses, exact `halfExp`
fixed-point optimality, and the sharpness impossibility theorem in one theorem statement. -/
theorem mvw99_half_exponential_barrier_and_sharpness :
    (∀ {f h : ℕ → ℕ} {c N : ℕ},
      (∀ a b, a ≤ b → f a ≤ f b) → 1 ≤ c →
      (∀ n ≥ N, h n ≤ tradeoffMin f c n) → (∀ n ≥ N, N ≤ h n) →
      ∃ N' : ℕ, ∀ n ≥ N', h (h n) ≤ 2 ^ (c * n)) ∧
    (∀ {f : ℕ → ℕ} {a k c : ℕ}, (∀ n, f n ≤ a * (n + 1) ^ k) →
      ∀ n, tradeoffMin f c n ≤ a * (n + 1) ^ k) ∧
    (∀ {f : ℕ → ℕ} {k c : ℕ}, (∀ a b, a ≤ b → f a ≤ f b) →
      (∀ r, 2 ^ r ≤ f (r ^ k)) → ∀ n, tradeoffMin f c n < (c * n + 1) ^ k) ∧
    (∀ {c n : ℕ}, 1 ≤ c → 2 ≤ n → tradeoffMin halfExp c n = halfExp n) ∧
    (∀ {f : ℕ → ℕ}, (∀ a b, a ≤ b → f a ≤ f b) →
      (∃ a N₁ : ℕ, 1 ≤ a ∧ ∀ n ≥ N₁, 2 ^ (n / a) ≤ f (f n)) →
      (∃ C B N₂ : ℕ, ∀ n ≥ N₂, f ((f n) ^ 2) ≤ 2 ^ (C * n + B)) → False) :=
  ⟨fun hf hc hd hg => half_exponential_barrier_ceiling hf hc hd hg,
   fun hf n => tradeoffMin_poly_collapse_slow hf n,
   fun hf hfast n => (tradeoffMin_stretched_exp_collapse_fast hf hfast n).2,
   fun hc hn => tradeoffMin_halfExp_exact hc hn,
   fun hf hlow hsq => no_exact_halfExp_with_sq_exp_resilience hf hlow hsq⟩

end PNP.MVW99
