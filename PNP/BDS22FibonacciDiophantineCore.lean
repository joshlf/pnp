/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golden-Ratio Fibonacci Sequences & Modular Diophantine Core (`BDS '22` §4 & App. A)

This module formalizes the Fibonacci-exponent sequences, Diophantine base-`(b₀, …, b_{Δ-2})`
representations, Bernoulli telescoping bounds, and modular fractional-distance lower bounds
from Section 4 and Appendix A of C. S. Bhargav, Sagnik Dutta, and Nitin Saxena (*Improved Lower
Bound, and Proof Barrier, for Constant Depth Algebraic Circuits*, *MFCS 2022*, LIPIcs Vol. 241,
Art. 18, `https://doi.org/10.4230/LIPIcs.MFCS.2022.18`):

1. **Shifted Fibonacci Sequence `bdsFib`, Gap `bdsG`, & Golden Ratio (`Section 1`):**
   - Defines `bdsFib` (`F(0) = 1, F(1) = 2, F(n + 2) = F(n + 1) + F(n)`) and
     `bdsG(i) = F(i) - 1`, proving `bdsG(i + 2) = bdsG(i + 1) + bdsG(i) + 1`,
     `bdsG Δ < 2 ^ Δ - 1` (`Δ ≥ 3`), and the golden-ratio bracket
     `φ ^ n ≤ bdsFib n ≤ 2 * φ ^ n` (`φ = (1 + √5) / 2`).
2. **Repaired Sequences `{r_m, b_m, c_m, p, q}` & Generalized Bernoulli Bound (`Section 2`):**
   - Isolates `Δ = 2` directly via `p = λ, q = λ^2 + 1` and defines the explicit sentinel
     `c_{Δ-1} := c_{Δ-2} r_{Δ-2} + c_{Δ-3} = (-1)^{Δ-1}` for `Δ ≥ 3`.
   - Proves `p · b_m ≡ c_m (mod q)` for `0 ≤ m ≤ Δ - 2` and proves `Lemma 17` (`λ^{...}/2 ≤ b_m,
     |c_m| ≤ λ^{...}`) under the repaired threshold `λ ≥ 3` (with a kernel-verified counterexample
     at `λ = 2, Δ = 6, m = 0`: `|c_0| = 932 < 1024`).
3. **Base-`b` Representation, Signed Modular Cancellation, & Inequality `(3)` (`Section 3`):**
   - Formalizes the greedy base-`(b_0, …, b_{Δ-2})` decomposition, proves `Claim 8`, `Lemma 18`,
     `Claim 9`, and `Claim 10` with absolute-value bars restored (`|·|`) and the `f = 0` boundary
     handled without `c_{-1}`, and establishes Inequality `(3)` for all `Δ ≥ 2, λ ≥ 3, 2 ≤ δ ≤ Δ`.
4. **Combinatorial List/Finset Helpers, Base-4 Partitioning, & Greedy Prefix Words (`Section 4`):**
   - Provides pure `List`/`Finset` correspondence and sum/product inequalities, `[BDS22-E6]`
     `k = q * ⌊log_2 n / (4q)⌋` bounds, rational half-power cancellation, and greedy balanced
     prefix-sum sequences (`greedyPrefixSum`, `greedySignedPrefix`) supporting Section 6 barriers.
-/

set_option autoImplicit false

namespace PNP.BDS22FibonacciDiophantineCore

open scoped BigOperators

/-! ## Section 1: Shifted Fibonacci Sequence `bdsFib`, `bdsG`, and Golden Ratio -/

/-- Shifted Fibonacci sequence `F(0) = 1`, `F(1) = 2`, `F(n + 2) = F(n + 1) + F(n)`. -/
def bdsFib : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => bdsFib (n + 1) + bdsFib n

/-- `bdsFib n` coincides with `Nat.fib (n + 2)`. -/
theorem bdsFib_eq_natFib (n : Nat) : bdsFib n = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => rfl
      | 1 => decide
      | k + 2 =>
          rw [bdsFib, ih (k + 1) (by omega), ih k (by omega)]
          have h : Nat.fib ((k + 2) + 2) = Nat.fib (k + 2) + Nat.fib ((k + 2) + 1) :=
            Nat.fib_add_two
          have heq1 : k + 1 + 2 = (k + 2) + 1 := by omega
          have heq2 : k + 2 + 2 = (k + 2) + 2 := rfl
          rw [heq1]
          omega

/-- `bdsFib n ≥ 1` for every `n`. -/
theorem bdsFib_pos (n : Nat) : 1 ≤ bdsFib n := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
      rw [bdsFib]
      have := bdsFib_pos (k + 1)
      omega

/-- Monotonicity of `bdsFib`. -/
theorem bdsFib_mono {m n : Nat} (h : m ≤ n) : bdsFib m ≤ bdsFib n := by
  rw [bdsFib_eq_natFib, bdsFib_eq_natFib]
  exact Nat.fib_mono (by omega)

/-- `bdsFib` is strictly increasing. -/
theorem bdsFib_lt_succ (n : Nat) : bdsFib n < bdsFib (n + 1) := by
  match n with
  | 0 => decide
  | k + 1 =>
      have h : bdsFib (k + 2) = bdsFib (k + 1) + bdsFib k := rfl
      have hp := bdsFib_pos k
      change bdsFib (k + 1) < bdsFib (k + 2)
      omega

/-- Exponent denominator `G(i) := bdsFib i - 1` (`G(0) = 0, G(1) = 1, G(2) = 2, G(3) = 4`). -/
def bdsG (i : Nat) : Nat :=
  bdsFib i - 1

/-- Exact value `bdsG 0 = 0`. -/
@[simp] theorem bdsG_zero : bdsG 0 = 0 := rfl

/-- Exact value `bdsG 1 = 1`. -/
@[simp] theorem bdsG_one : bdsG 1 = 1 := rfl

/-- Exact value `bdsG 2 = 2`. -/
@[simp] theorem bdsG_two : bdsG 2 = 2 := rfl

/-- Exact value `bdsG 3 = 4`. -/
@[simp] theorem bdsG_three : bdsG 3 = 4 := rfl

/-- Exact value `bdsG 4 = 7`. -/
@[simp] theorem bdsG_four : bdsG 4 = 7 := rfl

/-- Fundamental recurrence `G(i + 2) = G(i + 1) + G(i) + 1`. -/
theorem bdsG_add_two (i : Nat) : bdsG (i + 2) = bdsG (i + 1) + bdsG i + 1 := by
  unfold bdsG
  have h1 := bdsFib_pos (i + 1)
  have h2 := bdsFib_pos i
  have hrec : bdsFib (i + 2) = bdsFib (i + 1) + bdsFib i := rfl
  omega

/-- Monotonicity of `bdsG`. -/
theorem bdsG_mono {m n : Nat} (h : m ≤ n) : bdsG m ≤ bdsG n := by
  unfold bdsG
  exact Nat.sub_le_sub_right (bdsFib_mono h) 1

/-- Strict step growth `bdsG i < bdsG (i + 1)` for all `i`. -/
theorem bdsG_lt_succ (i : Nat) : bdsG i < bdsG (i + 1) := by
  unfold bdsG
  have h1 := bdsFib_pos i
  have hlt := bdsFib_lt_succ i
  omega

/-- `i ≤ bdsG i` for all `i`. -/
theorem le_bdsG (i : Nat) : i ≤ bdsG i := by
  induction i with
  | zero => simp
  | succ k ih =>
      have := bdsG_lt_succ k
      omega

/-- Gap lower bound `max 1 i ≤ bdsG (i + 1) - bdsG i` for all `i`. -/
theorem max_one_le_bdsG_diff (i : Nat) : max 1 i ≤ bdsG (i + 1) - bdsG i := by
  match i with
  | 0 => decide
  | k + 1 =>
      rw [bdsG_add_two]
      have := le_bdsG k
      omega

/-- Strict exponent improvement over `LST`: `bdsG Δ < 2 ^ Δ - 1` for all `Δ ≥ 3`. -/
theorem bdsG_lt_two_pow_sub_one : ∀ Δ : Nat, 3 ≤ Δ → bdsG Δ < 2 ^ Δ - 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | 4, _ => by decide
  | n + 5, _ => by
      have ih1 := bdsG_lt_two_pow_sub_one (n + 4) (by omega)
      have ih0 := bdsG_lt_two_pow_sub_one (n + 3) (by omega)
      have hrec := bdsG_add_two (n + 3)
      have heq1 : n + 3 + 2 = n + 5 := rfl
      have heq2 : n + 3 + 1 = n + 4 := rfl
      rw [heq1, heq2] at hrec
      have hpow : 2 ^ (n + 5) = 2 ^ (n + 4) + 2 ^ (n + 3) + 2 ^ (n + 3) := by
        have h1 : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by rw [show n + 5 = (n + 4) + 1 by rfl, pow_succ']
        have h2 : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by rw [show n + 4 = (n + 3) + 1 by rfl, pow_succ']
        omega
      have h2pos : 1 ≤ 2 ^ (n + 3) := Nat.one_le_pow _ _ (by norm_num)
      have h2pos1 : 1 ≤ 2 ^ (n + 4) := Nat.one_le_pow _ _ (by norm_num)
      omega

/-- Explicit `2Δ` comparison: `bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1` for all `Δ ≥ 2`. -/
theorem bdsG_two_mul_lt {Δ : Nat} (hΔ : 2 ≤ Δ) : bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1 :=
  bdsG_lt_two_pow_sub_one (2 * Δ) (by omega)

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Golden ratio quadratic identity `φ ^ 2 = φ + 1`. -/
theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  unfold goldenRatio
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 =
    (1 + 2 * Real.sqrt 5 + (Real.sqrt 5) ^ 2) / 4 by ring]

/-- Golden ratio bounds `3 / 2 < φ < 2`. -/
theorem goldenRatio_bounds : (3 / 2 : ℝ) < goldenRatio ∧ goldenRatio < 2 := by
  unfold goldenRatio
  have hs1 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Exact golden-ratio asymptotic bracket `φ ^ n ≤ bdsFib n ≤ 2 * φ ^ n` for all `n`. -/
theorem bdsFib_golden_bracket : ∀ n : Nat,
    goldenRatio ^ n ≤ (bdsFib n : ℝ) ∧ (bdsFib n : ℝ) ≤ 2 * goldenRatio ^ n
  | 0 => by
      simp [bdsFib]
  | 1 => by
      simp only [pow_one, bdsFib]
      norm_num
      have hb := goldenRatio_bounds
      constructor <;> linarith
  | n + 2 => by
      have ih1 := bdsFib_golden_bracket (n + 1)
      have ih0 := bdsFib_golden_bracket n
      have hstep : (bdsFib (n + 2) : ℝ) = (bdsFib (n + 1) : ℝ) + (bdsFib n : ℝ) := by
        have : bdsFib (n + 2) = bdsFib (n + 1) + bdsFib n := rfl
        exact_mod_cast this
      have hpow : goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by
        calc goldenRatio ^ (n + 2)
            = goldenRatio ^ n * goldenRatio ^ 2 := by rw [pow_add]
          _ = goldenRatio ^ n * (goldenRatio + 1) := by rw [goldenRatio_sq]
          _ = goldenRatio ^ (n + 1) + goldenRatio ^ n := by rw [pow_succ]; ring
      rw [hstep, hpow]
      constructor <;> linarith

/-! ## Section 2: Repaired `{r_m, b_m, c_m, p, q}` Sequences & Lemma 17 -/

/-- Step multiplier `r_m := λ ^ (G(m + 1) - G(m)) - 1`. -/
def bdsR (lam m : Nat) : Nat :=
  lam ^ (bdsG (m + 1) - bdsG m) - 1

/-- Lower bound `lam - 1 ≤ bdsR lam m` for all `m`. -/
theorem lam_sub_one_le_bdsR {lam : Nat} (hlam : 1 ≤ lam) (m : Nat) :
    lam - 1 ≤ bdsR lam m := by
  unfold bdsR
  have hexp : 1 ≤ bdsG (m + 1) - bdsG m := le_trans (le_max_left 1 m) (max_one_le_bdsG_diff m)
  have hpow : lam ≤ lam ^ (bdsG (m + 1) - bdsG m) := Nat.le_self_pow (by omega) lam
  omega

/-- Exact value at `m = 0`: `bdsR lam 0 = lam - 1`. -/
@[simp] theorem bdsR_zero (lam : Nat) : bdsR lam 0 = lam - 1 := by
  simp [bdsR]

/-- Ascending basis sequence `b_0 = 1, b_1 = λ, b_m = b_{m-2} + r_{m-1} b_{m-1}`. -/
def bdsB (lam : Nat) : Nat → Nat
  | 0 => 1
  | 1 => lam
  | m + 2 => bdsB lam m + bdsR lam (m + 1) * bdsB lam (m + 1)

/-- Positivity `1 ≤ bdsB lam m` for `1 ≤ lam`. -/
theorem bdsB_pos {lam : Nat} (hlam : 1 ≤ lam) : ∀ m : Nat, 1 ≤ bdsB lam m
  | 0 => le_rfl
  | 1 => hlam
  | m + 2 => by
      have ih := bdsB_pos hlam m
      rw [bdsB]
      omega

/-- Strict monotonicity `bdsB lam m < bdsB lam (m + 1)` for `2 ≤ lam`. -/
theorem bdsB_lt_succ {lam : Nat} (hlam : 2 ≤ lam) : ∀ m : Nat, bdsB lam m < bdsB lam (m + 1)
  | 0 => by simp [bdsB]; omega
  | m + 1 => by
      change bdsB lam (m + 1) < bdsB lam (m + 2)
      rw [bdsB]
      have hr1 := lam_sub_one_le_bdsR (show 1 ≤ lam by omega) (m + 1)
      have hr : 1 ≤ bdsR lam (m + 1) := by omega
      have hmul : bdsB lam (m + 1) ≤ bdsR lam (m + 1) * bdsB lam (m + 1) :=
        Nat.le_mul_of_pos_left _ hr
      have hb_pos : 1 ≤ bdsB lam m := bdsB_pos (by omega) m
      omega

/-- Monotonicity `bdsB lam m ≤ bdsB lam n` for `2 ≤ lam` and `m ≤ n`. -/
theorem bdsB_mono {lam : Nat} (hlam : 2 ≤ lam) {m n : Nat} (hmn : m ≤ n) :
    bdsB lam m ≤ bdsB lam n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (Nat.le_of_lt (bdsB_lt_succ hlam k))

/-- Exact value `(bdsB lam (m + 1) - 1) / bdsB lam m = bdsR lam m` for `2 ≤ lam`. -/
theorem bdsB_succ_sub_one_div {lam : Nat} (hlam : 2 ≤ lam) (m : Nat) :
    (bdsB lam (m + 1) - 1) / bdsB lam m = bdsR lam m := by
  match m with
  | 0 =>
      simp [bdsB, bdsR]
  | k + 1 =>
      have hstep : bdsB lam (k + 2) = bdsB lam k + bdsR lam (k + 1) * bdsB lam (k + 1) := rfl
      have hlt : bdsB lam k < bdsB lam (k + 1) := bdsB_lt_succ hlam k
      have hk_pos : 1 ≤ bdsB lam k := bdsB_pos (by omega) k
      have hk1_pos : 0 < bdsB lam (k + 1) := bdsB_pos (by omega) (k + 1)
      have hrew : bdsB lam (k + 2) - 1 =
          (bdsB lam k - 1) + bdsB lam (k + 1) * bdsR lam (k + 1) := by
        rw [hstep, Nat.mul_comm (bdsR lam (k + 1))]; omega
      rw [hrew, Nat.add_mul_div_left _ _ hk1_pos, Nat.div_eq_of_lt (by omega), zero_add]

/-- Structurally recursive fuel helper for `|c_m|` (kernel-computable under `decide`). -/
def bdsCAbsAux (Δ lam : Nat) : Nat → Nat → Nat
  | 0, m =>
      if Δ - 2 ≤ m then 1 else lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2))
  | k + 1, m =>
      if Δ - 2 ≤ m then 1
      else if m = Δ - 3 then lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2))
      else bdsCAbsAux Δ lam k (m + 2) + bdsR lam (m + 1) * bdsCAbsAux Δ lam k (m + 1)

/-- Fuel irrelevance for `bdsCAbsAux`: once `Δ - m ≤ k + 3`, increasing `k` has no effect. -/
private theorem bdsCAbsAux_fuel_irrel (Δ lam : Nat) :
    ∀ k m : Nat, Δ - m ≤ k + 3 → bdsCAbsAux Δ lam k m = bdsCAbsAux Δ lam (k + 1) m
  | 0, m, h => by
      by_cases h1 : Δ - 2 ≤ m
      · simp [bdsCAbsAux, h1]
      · have h2 : m = Δ - 3 := by omega
        simp [bdsCAbsAux, h2]
  | k + 1, m, h => by
      by_cases h1 : Δ - 2 ≤ m
      · simp [bdsCAbsAux, h1]
      · by_cases h2 : m = Δ - 3
        · simp [bdsCAbsAux, h2]
        · have ih2 := bdsCAbsAux_fuel_irrel Δ lam k (m + 2) (by omega)
          have ih1 := bdsCAbsAux_fuel_irrel Δ lam k (m + 1) (by omega)
          conv_lhs => rw [bdsCAbsAux]
          conv_rhs => rw [bdsCAbsAux]
          simp only [h1, h2, ↓reduceIte]
          rw [ih2, ih1]

/-- Fuel monotonicity for `bdsCAbsAux`. -/
private theorem bdsCAbsAux_eq_of_le (Δ lam : Nat) {k₁ k₂ m : Nat}
    (hk1 : Δ - m ≤ k₁ + 3) (hk12 : k₁ ≤ k₂) :
    bdsCAbsAux Δ lam k₁ m = bdsCAbsAux Δ lam k₂ m := by
  have hshift : ∀ d : Nat, bdsCAbsAux Δ lam k₁ m = bdsCAbsAux Δ lam (k₁ + d) m := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => exact ih.trans (bdsCAbsAux_fuel_irrel Δ lam (k₁ + d) m (by omega))
  rw [show k₂ = k₁ + (k₂ - k₁) by omega]
  exact hshift (k₂ - k₁)

/-- Descending magnitudes `|c_m|` for `0 ≤ m ≤ Δ - 1` (with sentinel `|c_{Δ-1}| = 1`). -/
def bdsCAbs (Δ lam m : Nat) : Nat :=
  bdsCAbsAux Δ lam (Δ - m) m

/-- Base case `bdsCAbs Δ lam (Δ - 2) = 1`. -/
theorem bdsCAbs_sub_two (Δ lam : Nat) : bdsCAbs Δ lam (Δ - 2) = 1 := by
  unfold bdsCAbs
  cases h : Δ - (Δ - 2) with
  | zero => simp [bdsCAbsAux]
  | succ k => simp [bdsCAbsAux]

/-- Sentinel magnitude `bdsCAbs Δ lam (Δ - 1) = 1`. -/
theorem bdsCAbs_sub_one (Δ lam : Nat) : bdsCAbs Δ lam (Δ - 1) = 1 := by
  unfold bdsCAbs
  have hle : Δ - 2 ≤ Δ - 1 := by omega
  cases h : Δ - (Δ - 1) with
  | zero => simp [bdsCAbsAux, hle]
  | succ k => simp [bdsCAbsAux, hle]

/-- Next-to-last case `bdsCAbs Δ lam (Δ - 3) = lam ^ (G(Δ - 1) - G(Δ - 2))` for `Δ ≥ 3`. -/
theorem bdsCAbs_sub_three {Δ : Nat} (hΔ : 3 ≤ Δ) (lam : Nat) :
    bdsCAbs Δ lam (Δ - 3) = lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2)) := by
  unfold bdsCAbs
  have hd : Δ - (Δ - 3) = 3 := by omega
  rw [hd]
  simp [bdsCAbsAux, show ¬ (Δ - 2 ≤ Δ - 3) by omega]

/-- Recurrence `bdsCAbs Δ lam m = bdsCAbs Δ lam (m + 2) + r_{m+1} * bdsCAbs Δ lam (m + 1)`
for `m + 4 ≤ Δ`. -/
theorem bdsCAbs_step {Δ lam m : Nat} (hm : m + 4 ≤ Δ) :
    bdsCAbs Δ lam m = bdsCAbs Δ lam (m + 2) + bdsR lam (m + 1) * bdsCAbs Δ lam (m + 1) := by
  unfold bdsCAbs
  have h1 : Δ - m = (Δ - (m + 1)) + 1 := by omega
  rw [h1, bdsCAbsAux]
  have hnot1 : ¬ (Δ - 2 ≤ m) := by omega
  have hnot2 : m ≠ Δ - 3 := by omega
  simp only [hnot1, hnot2, ↓reduceIte]
  have hfuel : bdsCAbsAux Δ lam (Δ - (m + 1)) (m + 2) =
      bdsCAbsAux Δ lam (Δ - (m + 2)) (m + 2) := by
    have hstep : Δ - (m + 1) = (Δ - (m + 2)) + 1 := by omega
    rw [hstep]
    exact (bdsCAbsAux_fuel_irrel Δ lam (Δ - (m + 2)) (m + 2) (by omega)).symm
  rw [hfuel]

/-- Positivity `1 ≤ bdsCAbs Δ lam m` for `1 ≤ lam`. -/
theorem bdsCAbs_pos {Δ lam : Nat} (hlam : 1 ≤ lam) : ∀ m : Nat, 1 ≤ bdsCAbs Δ lam m := by
  have hstrong : ∀ k m : Nat, Δ - m = k → 1 ≤ bdsCAbs Δ lam m := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        intro m hrem
        by_cases h1 : Δ - 2 ≤ m
        · unfold bdsCAbs
          cases h : Δ - m with
          | zero => simp [bdsCAbsAux, h1]
          | succ t => simp [bdsCAbsAux, h1]
        · by_cases h2 : m = Δ - 3
          · have hΔ3 : 3 ≤ Δ := by omega
            rw [h2, bdsCAbs_sub_three hΔ3]
            exact Nat.one_le_pow _ _ hlam
          · have hm4 : m + 4 ≤ Δ := by omega
            rw [bdsCAbs_step hm4]
            have hih := ih (Δ - (m + 2)) (by omega) (m + 2) rfl
            omega
  intro m
  exact hstrong (Δ - m) m rfl

/-- Signed sequence `c_m := (-1)^m |c_m|` including explicit sentinel `m = Δ - 1`. -/
def bdsC (Δ lam m : Nat) : ℤ :=
  (-1 : ℤ) ^ m * (bdsCAbs Δ lam m : ℤ)

/-- Sign parity of `bdsC Δ lam m`: positive at even `m`. -/
theorem bdsC_even_pos {Δ lam m : Nat} (hlam : 1 ≤ lam) (heven : m % 2 = 0) :
    0 < bdsC Δ lam m := by
  unfold bdsC
  have hpow : (-1 : ℤ) ^ m = 1 := by
    rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
  have hp := bdsCAbs_pos (Δ := Δ) hlam m
  rw [hpow, one_mul]
  exact_mod_cast hp

/-- Sign parity at odd `m`: `bdsC Δ lam m < 0` when `1 ≤ lam`. -/
theorem bdsC_odd_neg {Δ lam m : Nat} (hlam : 1 ≤ lam) (hodd : m % 2 = 1) :
    bdsC Δ lam m < 0 := by
  unfold bdsC
  have hpow : (-1 : ℤ) ^ m = -1 := by
    rw [show m = 2 * (m / 2) + 1 by omega, pow_add, pow_mul]; norm_num
  have hp := bdsCAbs_pos (Δ := Δ) hlam m
  rw [hpow]
  omega

/-- Absolute value of `bdsC Δ lam m` equals `bdsCAbs Δ lam m`. -/
theorem bdsC_abs (Δ lam m : Nat) : |bdsC Δ lam m| = (bdsCAbs Δ lam m : ℤ) := by
  unfold bdsC
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Sentinel identity: `c_{Δ-1} = c_{Δ-2} r_{Δ-2} + c_{Δ-3} = (-1)^{Δ-1}` for `Δ ≥ 3`. -/
theorem bdsC_sentinel_eq {Δ : Nat} (hΔ : 3 ≤ Δ) (lam : Nat) (hlam : 1 ≤ lam) :
    bdsC Δ lam (Δ - 1) =
      bdsC Δ lam (Δ - 2) * (bdsR lam (Δ - 2) : ℤ) + bdsC Δ lam (Δ - 3) := by
  have hc1 : bdsC Δ lam (Δ - 1) = (-1 : ℤ) ^ (Δ - 1) := by
    unfold bdsC; rw [bdsCAbs_sub_one]; simp
  have hc2 : bdsC Δ lam (Δ - 2) = (-1 : ℤ) ^ (Δ - 2) := by
    unfold bdsC; rw [bdsCAbs_sub_two]; simp
  have hc3 : bdsC Δ lam (Δ - 3) =
      (-1 : ℤ) ^ (Δ - 3) * (lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2)) : ℤ) := by
    unfold bdsC; rw [bdsCAbs_sub_three hΔ]; push_cast; rfl
  have hr : (bdsR lam (Δ - 2) : ℤ) = (lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2)) : ℤ) - 1 := by
    unfold bdsR
    have heq : Δ - 2 + 1 = Δ - 1 := by omega
    rw [heq]
    have hpow : 1 ≤ lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2)) := Nat.one_le_pow _ _ hlam
    rw [Nat.cast_sub hpow]
    push_cast; rfl
  have hp1 : (-1 : ℤ) ^ (Δ - 1) = -((-1 : ℤ) ^ (Δ - 2)) := by
    rw [show Δ - 1 = (Δ - 2) + 1 by omega, pow_succ]; ring
  have hp3 : (-1 : ℤ) ^ (Δ - 3) = (-1 : ℤ) ^ (Δ - 1) := by
    rw [show Δ - 1 = (Δ - 3) + 2 by omega, pow_add]; norm_num
  rw [hc1, hc2, hc3, hr, hp3, hp1]
  ring

/-- Universal signed recurrence `c_{m+2} = c_m + r_{m+1} * c_{m+1}` for all `m + 3 ≤ Δ`
(`Δ ≥ 3`, `1 ≤ lam`). -/
theorem bdsC_add_two {Δ lam m : Nat} (hΔ : 3 ≤ Δ) (hlam : 1 ≤ lam) (hm : m + 3 ≤ Δ) :
    bdsC Δ lam (m + 2) = bdsC Δ lam m + (bdsR lam (m + 1) : ℤ) * bdsC Δ lam (m + 1) := by
  by_cases hm3 : m + 3 = Δ
  · have hm_eq : m = Δ - 3 := by omega
    have hm1_eq : m + 1 = Δ - 2 := by omega
    have hm2_eq : m + 2 = Δ - 1 := by omega
    rw [hm2_eq, hm1_eq, hm_eq, bdsC_sentinel_eq hΔ lam hlam]
    ring
  · have hm4 : m + 4 ≤ Δ := by omega
    unfold bdsC
    rw [bdsCAbs_step hm4]
    have hp1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
    have hp2 : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by rw [pow_add]; norm_num
    push_cast
    rw [hp1, hp2]
    ring

/-- Monotone descent `r_{m+1} * |c_{m+1}| ≤ |c_m|` and `|c_{m+1}| ≤ |c_m|` for `m + 3 ≤ Δ`. -/
theorem bdsCAbs_mul_r_le {Δ lam m : Nat} (hΔ : 3 ≤ Δ) (hlam : 2 ≤ lam) (hm : m + 3 ≤ Δ) :
    bdsR lam (m + 1) * bdsCAbs Δ lam (m + 1) ≤ bdsCAbs Δ lam m ∧
      bdsCAbs Δ lam (m + 1) ≤ bdsCAbs Δ lam m := by
  by_cases hm3 : m + 3 = Δ
  · have hm_eq : m = Δ - 3 := by omega
    have hm1_eq : m + 1 = Δ - 2 := by omega
    rw [hm1_eq, hm_eq, bdsCAbs_sub_three hΔ, bdsCAbs_sub_two]
    unfold bdsR
    have heq : Δ - 2 + 1 = Δ - 1 := by omega
    rw [heq]
    have hpow : 1 ≤ lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2)) := Nat.one_le_pow _ _ (by omega)
    omega
  · have hm4 : m + 4 ≤ Δ := by omega
    rw [bdsCAbs_step hm4]
    have hr1 := lam_sub_one_le_bdsR (show 1 ≤ lam by omega) (m + 1)
    have hr : 1 ≤ bdsR lam (m + 1) := by omega
    have hmul : bdsCAbs Δ lam (m + 1) ≤ bdsR lam (m + 1) * bdsCAbs Δ lam (m + 1) :=
      Nat.le_mul_of_pos_left _ hr
    omega

/-- Monotone descent `bdsCAbs Δ lam f ≤ bdsCAbs Δ lam e` for `e ≤ f ≤ Δ - 2`. -/
theorem bdsCAbs_antitone {Δ lam e f : Nat} (hΔ : 3 ≤ Δ) (hlam : 2 ≤ lam)
    (hef : e ≤ f) (hf : f ≤ Δ - 2) : bdsCAbs Δ lam f ≤ bdsCAbs Δ lam e := by
  induction hef with
  | refl => exact le_rfl
  | @step m hm ih =>
      exact (bdsCAbs_mul_r_le hΔ hlam (by omega)).2.trans (ih (by omega))

/-- Numerator `p` of the fractional-part shift `α = 1 - p/q`, isolated for `Δ = 2` vs `Δ ≥ 3`. -/
def bdsP (Δ lam : Nat) : Nat :=
  if Δ ≤ 1 then 1
  else if Δ = 2 then lam
  else bdsCAbs Δ lam 0

/-- Denominator `q` of the fractional-part shift `α = 1 - p/q`, isolated for `Δ = 2` vs `Δ ≥ 3`. -/
def bdsQ (Δ lam : Nat) : Nat :=
  if Δ ≤ 1 then 2
  else if Δ = 2 then lam ^ 2 + 1
  else bdsCAbs Δ lam 0 * lam + bdsCAbs Δ lam 1

/-- Positivity `1 ≤ bdsP Δ lam` when `1 ≤ lam`. -/
theorem bdsP_pos {Δ lam : Nat} (hlam : 1 ≤ lam) : 1 ≤ bdsP Δ lam := by
  unfold bdsP
  split_ifs
  · omega
  · exact hlam
  · exact bdsCAbs_pos hlam 0

/-- Positivity `2 ≤ bdsQ Δ lam` when `1 ≤ lam`. -/
theorem bdsQ_pos {Δ lam : Nat} (hlam : 1 ≤ lam) : 2 ≤ bdsQ Δ lam := by
  unfold bdsQ
  split_ifs
  · omega
  · nlinarith
  · have h0 := bdsCAbs_pos (Δ := Δ) hlam 0
    have h1 := bdsCAbs_pos (Δ := Δ) hlam 1
    nlinarith

/-- For `Δ ≥ 3`, `(bdsQ Δ lam : ℤ) = (bdsP Δ lam : ℤ) * (lam : ℤ) - bdsC Δ lam 1`. -/
theorem bdsQ_eq_int {Δ : Nat} (hΔ : 3 ≤ Δ) (lam : Nat) :
    (bdsQ Δ lam : ℤ) = (bdsP Δ lam : ℤ) * (lam : ℤ) - bdsC Δ lam 1 := by
  have h1 : ¬ Δ ≤ 1 := by omega
  have h2 : Δ ≠ 2 := by omega
  simp only [bdsQ, bdsP, h1, h2, ↓reduceIte, bdsC, pow_one, neg_mul, one_mul]
  push_cast
  ring

/-- For `Δ ≥ 3`, `(bdsQ Δ lam : ℤ) - (bdsP Δ lam : ℤ) = c_0 r_0 - c_1`. -/
theorem bdsQ_sub_bdsP_eq {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 1 ≤ lam) :
    (bdsQ Δ lam : ℤ) - (bdsP Δ lam : ℤ) =
      bdsC Δ lam 0 * (bdsR lam 0 : ℤ) - bdsC Δ lam 1 := by
  rw [bdsQ_eq_int hΔ]
  have h1 : ¬ Δ ≤ 1 := by omega
  have h2 : Δ ≠ 2 := by omega
  have hp : (bdsP Δ lam : ℤ) = bdsC Δ lam 0 := by
    simp [bdsP, bdsC, h1, h2]
  rw [hp, bdsR_zero]
  have hr : ((lam - 1 : Nat) : ℤ) = (lam : ℤ) - 1 := by omega
  rw [hr]
  ring

/-- `2 * bdsP Δ lam ≤ bdsQ Δ lam` whenever `2 ≤ lam` (so `α = 1 - p/q ≥ 1/2`). -/
theorem two_mul_bdsP_le_bdsQ {Δ lam : Nat} (hlam : 2 ≤ lam) :
    2 * bdsP Δ lam ≤ bdsQ Δ lam := by
  unfold bdsP bdsQ
  split_ifs
  · omega
  · nlinarith
  · nlinarith

/-- Lower bound `bdsQ Δ lam ≤ 2 * lam * bdsP Δ lam` whenever `Δ ≥ 2, 2 ≤ lam`. -/
theorem bdsQ_le_two_lam_bdsP {Δ lam : Nat} (hΔ : 2 ≤ Δ) (hlam : 2 ≤ lam) :
    bdsQ Δ lam ≤ 2 * lam * bdsP Δ lam := by
  unfold bdsP bdsQ
  have h1 : ¬ Δ ≤ 1 := by omega
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : Δ = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    nlinarith
  · rw [ite_eq_right h2, ite_eq_right h2]
    have hΔ3 : 3 ≤ Δ := by omega
    have hdesc := (bdsCAbs_mul_r_le hΔ3 hlam (m := 0) (by omega)).2
    nlinarith

/-- Modular congruence `(2)`: `p * b_m ≡ c_m [ZMOD q]` for all `0 ≤ m ≤ Δ - 2` (`Δ ≥ 3`). -/
theorem bds_p_mul_b_modEq_c {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 1 ≤ lam) :
    ∀ m : Nat, m ≤ Δ - 2 →
      ((bdsP Δ lam : ℤ) * (bdsB lam m : ℤ)) ≡ bdsC Δ lam m [ZMOD (bdsQ Δ lam : ℤ)] := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      match m with
      | 0 =>
          have h1 : ¬ Δ ≤ 1 := by omega
          have h2 : Δ ≠ 2 := by omega
          simp [bdsB, bdsP, bdsC, h1, h2]
      | 1 =>
          rw [bdsB, bdsQ_eq_int hΔ, Int.modEq_iff_dvd]
          refine ⟨-1, ?_⟩
          ring
      | k + 2 =>
          have hk0 := ih k (by omega) (by omega)
          have hk1 := ih (k + 1) (by omega) (by omega)
          have hb_step : (bdsB lam (k + 2) : ℤ) =
              (bdsB lam k : ℤ) + (bdsR lam (k + 1) : ℤ) * (bdsB lam (k + 1) : ℤ) := by
            have hnat : bdsB lam (k + 2) = bdsB lam k + bdsR lam (k + 1) * bdsB lam (k + 1) := rfl
            exact_mod_cast hnat
          have hc_step := bdsC_add_two hΔ hlam (m := k) (by omega)
          rw [hb_step, mul_add, ← mul_assoc, mul_comm (bdsP Δ lam : ℤ) (bdsR lam (k + 1) : ℤ),
            mul_assoc, hc_step]
          exact hk0.add (Int.ModEq.mul_left _ hk1)

/-- Generalized Bernoulli inequality in `ℚ`: for any list of rationals in `[0, 1]`,
`1 - l.sum ≤ (l.map (fun a => 1 - a)).prod`. -/
theorem bernoulli_sub_prod_ge : ∀ l : List ℚ,
    (∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) → 1 - l.sum ≤ (l.map (fun a => 1 - a)).prod
  | [], _ => by simp
  | a :: tl, h => by
      have ha : 0 ≤ a ∧ a ≤ 1 := h a (by simp)
      have htl : ∀ x ∈ tl, 0 ≤ x ∧ x ≤ 1 := fun x hx => h x (by simp [hx])
      have ih := bernoulli_sub_prod_ge tl htl
      have hsum_nonneg : 0 ≤ tl.sum := List.sum_nonneg (fun x hx => (htl x hx).1)
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      have hmul : (1 - a) * (1 - tl.sum) ≤ (1 - a) * (tl.map (fun x => 1 - x)).prod :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hquad : 1 - (a + tl.sum) ≤ (1 - a) * (1 - tl.sum) := by
        nlinarith [mul_nonneg ha.1 hsum_nonneg]
      exact hquad.trans hmul

/-- Geometric sum bound `∑_{j=0}^{r-1} (1 / λ^{a + j}) ≤ 1 / (λ^{a - 1} * (λ - 1))`
for `λ ≥ 2, 1 ≤ a`. -/
private theorem geom_inv_sum_le {lam : Nat} (hlam : 2 ≤ lam) (a r : Nat) (ha : 1 ≤ a) :
    ((List.range r).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (a + j))).sum ≤
      1 / ((lam : ℚ) ^ (a - 1) * ((lam : ℚ) - 1)) := by
  have hl1 : (1 : ℚ) < (lam : ℚ) := by exact_mod_cast (by omega : 1 < lam)
  have hsum :
      ((List.range r).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (a + j))).sum * ((lam : ℚ) - 1) =
        1 / (lam : ℚ) ^ (a - 1) - 1 / (lam : ℚ) ^ (a - 1 + r) := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [List.range_succ, List.map_append, List.sum_append, add_mul, ih]
        simp only [List.map_singleton, List.sum_singleton]
        have h1 : (lam : ℚ) ^ (a + r) = (lam : ℚ) ^ (a - 1 + r) * (lam : ℚ) := by
          rw [← pow_succ]; congr 1; omega
        have hpos1 : (lam : ℚ) ^ (a - 1 + r) ≠ 0 := by positivity
        rw [h1]
        field_simp [hpos1]
        ring
  have hle : ((List.range r).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (a + j))).sum * ((lam : ℚ) - 1) ≤
      1 / (lam : ℚ) ^ (a - 1) := by
    rw [hsum]
    have : 0 ≤ (1 : ℚ) / (lam : ℚ) ^ (a - 1 + r) := by positivity
    linarith
  have hlsub : (0 : ℚ) < (lam : ℚ) - 1 := by linarith
  rw [div_mul_eq_div_div]
  exact (le_div_iff₀ hlsub).mpr hle

/-- Telescoping lower bound helper for `bdsB`. -/
private theorem bdsB_tel_lb {lam : Nat} (hlam : 3 ≤ lam) (t : Nat) :
    (lam : ℚ) ^ bdsG (t + 1) *
      ((List.range t).map (fun j =>
        1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)))).prod ≤
      (bdsB lam (t + 1) : ℚ) := by
  induction t with
  | zero =>
      simp [bdsB]
  | succ s ihs =>
      rw [List.range_succ, List.map_append, List.prod_append]
      simp only [List.map_singleton, List.prod_singleton]
      have hstep : ((lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) - 1) * (bdsB lam (s + 1) : ℚ) ≤
          (bdsB lam (s + 2) : ℚ) := by
        have hr : (bdsR lam (s + 1) : ℚ) =
            (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) - 1 := by
          unfold bdsR
          have h1 : 1 ≤ lam ^ (bdsG (s + 2) - bdsG (s + 1)) := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub h1]; push_cast; rfl
        rw [← hr]
        have hnat : bdsR lam (s + 1) * bdsB lam (s + 1) ≤ bdsB lam (s + 2) := by
          change _ ≤ bdsB lam s + bdsR lam (s + 1) * bdsB lam (s + 1); omega
        exact_mod_cast hnat
      have hfac_eq : ((lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) - 1) =
          (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) *
            (1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1))) := by
        have hp : (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) ≠ 0 := by positivity
        field_simp [hp]
      have hmul_nonneg : 0 ≤ (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) - 1 := by
        have h1 : (1 : ℚ) ≤ (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) := by
          exact_mod_cast Nat.one_le_pow _ lam (by omega)
        linarith
      have hpow_split : (lam : ℚ) ^ bdsG (s + 2) =
          (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) * (lam : ℚ) ^ bdsG (s + 1) := by
        rw [← pow_add]
        congr 1
        have hlt1 := bdsG_lt_succ (s + 1)
        have hle : bdsG (s + 1) ≤ bdsG (s + 2) := Nat.le_of_lt hlt1
        omega
      calc (lam : ℚ) ^ bdsG (s + 2) *
            (((List.range s).map (fun j =>
              1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)))).prod *
              (1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1))))
          = ((lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) *
              (1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)))) *
              ((lam : ℚ) ^ bdsG (s + 1) *
                ((List.range s).map (fun j =>
                  1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)))).prod) := by
            rw [hpow_split]; ring
        _ ≤ ((lam : ℚ) ^ (bdsG (s + 2) - bdsG (s + 1)) - 1) * (bdsB lam (s + 1) : ℚ) := by
            rw [← hfac_eq]
            exact mul_le_mul_of_nonneg_left ihs hmul_nonneg
        _ ≤ (bdsB lam (s + 2) : ℚ) := hstep

/-- **Lemma 17 (Part 1 — `b_m` Bounds, `[BDS22-E1]`):**
For every `3 ≤ lam` and every `m`, `(lam : ℚ) ^ bdsG m / 2 ≤ bdsB lam m ≤ lam ^ bdsG m`. -/
theorem bds22_lemma17_b_bounds {lam : Nat} (hlam : 3 ≤ lam) :
    ∀ m : Nat, (lam : ℚ) ^ bdsG m / 2 ≤ (bdsB lam m : ℚ) ∧ bdsB lam m ≤ lam ^ bdsG m := by
  intro m
  have hub : ∀ k : Nat, bdsB lam k ≤ lam ^ bdsG k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        match k with
        | 0 => simp [bdsB]
        | 1 => simp [bdsB]
        | j + 2 =>
            rw [bdsB]
            have ih1 := ih (j + 1) (by omega)
            have hlt : bdsB lam j < bdsB lam (j + 1) := bdsB_lt_succ (by omega) j
            have hr1 : bdsR lam (j + 1) + 1 = lam ^ (bdsG (j + 2) - bdsG (j + 1)) := by
              unfold bdsR
              have h1 : 1 ≤ lam ^ (bdsG (j + 2) - bdsG (j + 1)) := Nat.one_le_pow _ _ (by omega)
              have h2 : j + 1 + 1 = j + 2 := rfl
              rw [h2]
              omega
            have hpow : lam ^ (bdsG (j + 2) - bdsG (j + 1)) * lam ^ bdsG (j + 1) =
                lam ^ bdsG (j + 2) := by
              rw [← pow_add]
              congr 1
              have hg := bdsG_lt_succ (j + 1)
              have hle : bdsG (j + 1) ≤ bdsG (j + 2) := Nat.le_of_lt hg
              omega
            calc bdsB lam j + bdsR lam (j + 1) * bdsB lam (j + 1)
                ≤ (bdsR lam (j + 1) + 1) * bdsB lam (j + 1) := by nlinarith
              _ ≤ (bdsR lam (j + 1) + 1) * lam ^ bdsG (j + 1) :=
                  Nat.mul_le_mul_left _ ih1
              _ = lam ^ bdsG (j + 2) := by rw [hr1, hpow]
  refine ⟨?_, hub m⟩
  match m with
  | 0 => simp [bdsB]; norm_num
  | 1 =>
      simp only [bdsG_one, pow_one, bdsB]
      have : (0 : ℚ) ≤ (lam : ℚ) := by positivity
      linarith
  | k + 2 =>
      let ts : List ℚ := (List.range (k + 1)).map (fun j =>
        (1 : ℚ) / (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)))
      have hlist : ∀ a ∈ ts, 0 ≤ a ∧ a ≤ 1 := by
        intro a ha
        rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
        have h1 : (1 : ℚ) ≤ (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)) := by
          exact_mod_cast Nat.one_le_pow _ lam (by omega)
        exact ⟨by positivity, (div_le_one (by positivity)).mpr h1⟩
      have hbern := bernoulli_sub_prod_ge ts hlist
      have hsum_le : ts.sum ≤ 1 / 2 := by
        have hcomp : ts.sum ≤
            ((List.range (k + 1)).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (1 + j))).sum := by
          dsimp only [ts]
          clear hbern hlist
          induction (k + 1) with
          | zero => simp
          | succ n ihn =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_append,
                List.sum_append]
              simp only [List.map_singleton, List.sum_singleton]
              have hexp0 := max_one_le_bdsG_diff (n + 1)
              have hexp : 1 + n ≤ bdsG (n + 2) - bdsG (n + 1) := by
                have h1 : max 1 (n + 1) = n + 1 := Nat.max_eq_right (by omega)
                have h2 : n + 1 + 1 = n + 2 := rfl
                rw [h1, h2] at hexp0
                omega
              have hpow : (lam : ℚ) ^ (1 + n) ≤ (lam : ℚ) ^ (bdsG (n + 2) - bdsG (n + 1)) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ lam)) hexp
              exact add_le_add ihn (one_div_le_one_div_of_le (by positivity) hpow)
        have hgeom := geom_inv_sum_le (lam := lam) (by omega) 1 (k + 1) le_rfl
        have hhalf : (1 : ℚ) / ((lam : ℚ) ^ 0 * ((lam : ℚ) - 1)) ≤ 1 / 2 := by
          have hl : (3 : ℚ) ≤ (lam : ℚ) := by exact_mod_cast hlam
          rw [pow_zero, one_mul]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        exact hcomp.trans (by simpa using hgeom.trans hhalf)
      have hprod_ge : (1 / 2 : ℚ) ≤
          ((List.range (k + 1)).map (fun j =>
            1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)))).prod := by
        have hmap : ((List.range (k + 1)).map (fun j =>
            1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (j + 2) - bdsG (j + 1)))) =
            ts.map (fun a => 1 - a) := by
          dsimp only [ts]; simp [List.map_map, Function.comp_def]
        rw [hmap]
        linarith
      have htel := bdsB_tel_lb hlam (k + 1)
      have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ (lam : ℚ) ^ bdsG (k + 2))
      have hdiv : (lam : ℚ) ^ bdsG (k + 2) / 2 = (lam : ℚ) ^ bdsG (k + 2) * (1 / 2) := by ring
      rw [hdiv]
      exact hmul.trans htel

/-- Telescoping lower bound helper for `bdsCAbs Δ lam (Δ - 3 - t)`. -/
private theorem bdsCAbs_tel_lb {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    ∀ t : Nat, t ≤ Δ - 3 →
      (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (Δ - 2 - t)) *
        ((List.range t).map (fun j =>
          1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))).prod ≤
        (bdsCAbs Δ lam (Δ - 3 - t) : ℚ)
  | 0, _ => by
      simp [bdsCAbs_sub_three hΔ]
  | s + 1, hs => by
      have ih := bdsCAbs_tel_lb hΔ hlam s (by omega)
      rw [List.range_succ, List.map_append, List.prod_append]
      simp only [List.map_singleton, List.prod_singleton]
      let m := Δ - 3 - (s + 1)
      have hm4 : m + 4 ≤ Δ := by dsimp only [m]; omega
      have hstep_nat : bdsR lam (m + 1) * bdsCAbs Δ lam (m + 1) ≤ bdsCAbs Δ lam m := by
        rw [bdsCAbs_step hm4]; omega
      have hm1_eq : m + 1 = Δ - 3 - s := by dsimp only [m]; omega
      have hm2_eq : m + 2 = Δ - 2 - s := by dsimp only [m]; omega
      have hg_diff : bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s) = bdsG (m + 2) - bdsG (m + 1) := by
        rw [hm2_eq, hm1_eq]
      have hr : (bdsR lam (m + 1) : ℚ) =
          (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) - 1 := by
        unfold bdsR
        rw [hg_diff]
        have h1 : 1 ≤ lam ^ (bdsG (m + 2) - bdsG (m + 1)) := Nat.one_le_pow _ _ (by omega)
        have hadd : m + 1 + 1 = m + 2 := rfl
        rw [hadd, Nat.cast_sub h1]; push_cast; rfl
      have hfac_eq : ((lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) - 1) =
          (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) *
            (1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s))) := by
        have hp : (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) ≠ 0 := by positivity
        field_simp [hp]
      have hmul_nonneg : 0 ≤ (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) - 1 := by
        have h1 : (1 : ℚ) ≤ (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) := by
          exact_mod_cast Nat.one_le_pow _ lam (by omega)
        linarith
      have hpow_split :
          (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (Δ - 2 - (s + 1))) =
            (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) *
              (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (Δ - 2 - s)) := by
        rw [← pow_add]
        congr 1
        have heq3 : Δ - 2 - (s + 1) = m + 1 := by dsimp only [m]; omega
        rw [← hm2_eq, ← hm1_eq, heq3]
        have hm2 : m + 2 ≤ Δ - 1 := by dsimp only [m]; omega
        have hm1 : m + 1 ≤ Δ - 1 := by dsimp only [m]; omega
        have hmono1 : bdsG (m + 1) ≤ bdsG (m + 2) := Nat.le_of_lt (bdsG_lt_succ (m + 1))
        have hmono3 : bdsG (m + 2) ≤ bdsG (Δ - 1) := bdsG_mono hm2
        have hmono4 : bdsG (m + 1) ≤ bdsG (Δ - 1) := hmono1.trans hmono3
        omega
      calc (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (Δ - 2 - (s + 1))) *
            (((List.range s).map (fun j =>
              1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))).prod *
              (1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s))))
          = ((lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) *
              (1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)))) *
              ((lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (Δ - 2 - s)) *
                ((List.range s).map (fun j =>
                  1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))).prod) := by
            rw [hpow_split]; ring
        _ ≤ ((lam : ℚ) ^ (bdsG (Δ - 2 - s) - bdsG (Δ - 3 - s)) - 1) *
              (bdsCAbs Δ lam (Δ - 3 - s) : ℚ) := by
            rw [← hfac_eq]
            exact mul_le_mul_of_nonneg_left ih hmul_nonneg
        _ ≤ (bdsCAbs Δ lam (Δ - 3 - (s + 1)) : ℚ) := by
            rw [← hr, ← hm1_eq]
            exact_mod_cast hstep_nat

/-- **Lemma 17 (Part 2 — `|c_m|` Bounds, `[BDS22-E1]`):**
For every `Δ ≥ 3`, `3 ≤ lam`, and `m ≤ Δ - 2`,
`(lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (m + 1)) / 2 ≤ bdsCAbs Δ lam m ≤ lam ^ (bdsG (Δ - 1) - bdsG (m + 1))`. -/
theorem bds22_lemma17_c_bounds {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    ∀ m : Nat, m ≤ Δ - 2 →
      (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (m + 1)) / 2 ≤ (bdsCAbs Δ lam m : ℚ) ∧
        bdsCAbs Δ lam m ≤ lam ^ (bdsG (Δ - 1) - bdsG (m + 1)) := by
  have hub : ∀ t : Nat, t ≤ Δ - 2 →
      bdsCAbs Δ lam (Δ - 2 - t) ≤ lam ^ (bdsG (Δ - 1) - bdsG (Δ - 2 - t + 1)) := by
    intro t ht
    induction t with
    | zero =>
        rw [Nat.sub_zero, bdsCAbs_sub_two]
        exact Nat.one_le_pow _ _ (by omega)
    | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0
          have heq : Δ - 2 - 1 = Δ - 3 := by omega
          rw [heq, bdsCAbs_sub_three hΔ]
          have heq2 : Δ - 3 + 1 = Δ - 2 := by omega
          rw [heq2]
        · have hs1 : 1 ≤ s := by omega
          let m := Δ - 2 - (s + 1)
          have hm4 : m + 4 ≤ Δ := by dsimp only [m]; omega
          rw [bdsCAbs_step hm4]
          have ih1 := ih (by omega)
          have hm1_eq : m + 1 = Δ - 2 - s := by dsimp only [m]; omega
          have hm2_eq : m + 2 = Δ - 2 - (s - 1) := by dsimp only [m]; omega
          have hdesc := (bdsCAbs_mul_r_le hΔ (lam := lam) (by omega) (m := m + 1) (by omega)).2
          have hle : bdsCAbs Δ lam (m + 2) + bdsR lam (m + 1) * bdsCAbs Δ lam (m + 1) ≤
              (bdsR lam (m + 1) + 1) * bdsCAbs Δ lam (m + 1) := by
            have : bdsCAbs Δ lam (m + 1 + 1) ≤ bdsCAbs Δ lam (m + 1) := hdesc
            nlinarith
          have hr1 : bdsR lam (m + 1) + 1 = lam ^ (bdsG (m + 2) - bdsG (m + 1)) := by
            unfold bdsR
            have h1 : 1 ≤ lam ^ (bdsG (m + 2) - bdsG (m + 1)) := Nat.one_le_pow _ _ (by omega)
            have h2 : m + 1 + 1 = m + 2 := rfl
            rw [h2]
            omega
          have hpow : lam ^ (bdsG (m + 2) - bdsG (m + 1)) *
              lam ^ (bdsG (Δ - 1) - bdsG (m + 2)) =
              lam ^ (bdsG (Δ - 1) - bdsG (m + 1)) := by
            rw [← pow_add]
            congr 1
            have h1 := bdsG_lt_succ (m + 1)
            have h1' : m + 1 + 1 = m + 2 := rfl
            rw [h1'] at h1
            have h2 : bdsG (m + 2) ≤ bdsG (Δ - 1) := bdsG_mono (by dsimp only [m]; omega)
            omega
          have ih1' : bdsCAbs Δ lam (m + 1) ≤ lam ^ (bdsG (Δ - 1) - bdsG (m + 2)) := by
            rw [hm1_eq]
            have hadd : Δ - 2 - s + 1 = m + 2 := by omega
            rwa [hadd] at ih1
          have haddm : m + 1 = Δ - 2 - (s + 1) + 1 := rfl
          calc bdsCAbs Δ lam (m + 2) + bdsR lam (m + 1) * bdsCAbs Δ lam (m + 1)
              ≤ (bdsR lam (m + 1) + 1) * bdsCAbs Δ lam (m + 1) := hle
            _ ≤ (bdsR lam (m + 1) + 1) * lam ^ (bdsG (Δ - 1) - bdsG (m + 2)) :=
                Nat.mul_le_mul_left _ ih1'
            _ = lam ^ (bdsG (Δ - 1) - bdsG (m + 1)) := by rw [hr1, hpow]
  intro m hm
  refine ⟨?_, ?_⟩
  · by_cases hm2 : m = Δ - 2
    · subst hm2
      rw [bdsCAbs_sub_two]
      have hsub : bdsG (Δ - 1) - bdsG (Δ - 2 + 1) = 0 := by
        have heq : Δ - 2 + 1 = Δ - 1 := by omega
        rw [heq, Nat.sub_self]
      rw [hsub, pow_zero]
      norm_num
    · by_cases hm3 : m = Δ - 3
      · subst hm3
        rw [bdsCAbs_sub_three hΔ]
        have heq : Δ - 3 + 1 = Δ - 2 := by omega
        rw [heq]
        have hpos : (0 : ℚ) ≤ (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (Δ - 2)) := by positivity
        push_cast; linarith
      · let t := Δ - 3 - m
        have ht_le : t ≤ Δ - 3 := by dsimp only [t]; omega
        have ht_pos : 1 ≤ t := by dsimp only [t]; omega
        have hm_eq : m = Δ - 3 - t := by dsimp only [t]; omega
        let ts : List ℚ := (List.range t).map (fun j =>
          (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))
        have hlist : ∀ a ∈ ts, 0 ≤ a ∧ a ≤ 1 := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
          have h1 : (1 : ℚ) ≤ (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)) := by
            exact_mod_cast Nat.one_le_pow _ lam (by omega)
          exact ⟨by positivity, (div_le_one (by positivity)).mpr h1⟩
        have hbern := bernoulli_sub_prod_ge ts hlist
        have hsum_le : ts.sum ≤ 1 / 2 := by
          have hcomp : ts.sum ≤
              ((List.range t).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (m + 1 + (t - 1 - j)))).sum := by
            dsimp only [ts]
            clear hbern hlist
            have hle_el : ∀ j ∈ List.range t,
                (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)) ≤
                (1 : ℚ) / (lam : ℚ) ^ (m + 1 + (t - 1 - j)) := by
              intro j hj
              have hj_lt : j < t := List.mem_range.mp hj
              have hid : Δ - 3 - j = m + 1 + (t - 1 - j) := by dsimp only [t] at hj_lt ⊢; omega
              have hid1 : Δ - 2 - j = (Δ - 3 - j) + 1 := by dsimp only [t] at hj_lt ⊢; omega
              rw [hid1, ← hid]
              have hexp0 := max_one_le_bdsG_diff (Δ - 3 - j)
              have hexp2 : Δ - 3 - j ≤ bdsG (Δ - 3 - j + 1) - bdsG (Δ - 3 - j) :=
                (le_max_right 1 _).trans hexp0
              have hpow : (lam : ℚ) ^ (Δ - 3 - j) ≤
                  (lam : ℚ) ^ (bdsG (Δ - 3 - j + 1) - bdsG (Δ - 3 - j)) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ lam)) hexp2
              exact one_div_le_one_div_of_le (by positivity) hpow
            have hgen : ∀ (l : List Nat), (∀ j ∈ l,
                (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)) ≤
                (1 : ℚ) / (lam : ℚ) ^ (m + 1 + (t - 1 - j))) →
                (l.map (fun j => (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))).sum ≤
                (l.map (fun j => (1 : ℚ) / (lam : ℚ) ^ (m + 1 + (t - 1 - j)))).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons a as ihl =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_le_add (hl a (by simp)) (ihl (fun x hx => hl x (by simp [hx])))
            exact hgen (List.range t) hle_el
          have hrev :
              ((List.range t).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (m + 1 + (t - 1 - j)))).sum =
              ((List.range t).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (m + 1 + j))).sum := by
            have heq : (List.range t).reverse.map (fun j =>
                (1 : ℚ) / (lam : ℚ) ^ (m + 1 + (t - 1 - j))) =
                (List.range t).map (fun j => (1 : ℚ) / (lam : ℚ) ^ (m + 1 + j)) := by
              refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
              simp only [List.length_map, List.length_range] at hi2
              simp only [List.getElem_map, List.getElem_reverse, List.getElem_range,
                List.length_range]
              congr 3; omega
            rw [← heq, List.map_reverse, List.sum_reverse]
          have hgeom := geom_inv_sum_le (lam := lam) (by omega) (m + 1) t (by omega)
          have hhalf : (1 : ℚ) / ((lam : ℚ) ^ m * ((lam : ℚ) - 1)) ≤ 1 / 2 := by
            have hl : (3 : ℚ) ≤ (lam : ℚ) := by exact_mod_cast hlam
            have hpm : (1 : ℚ) ≤ (lam : ℚ) ^ m := by exact_mod_cast Nat.one_le_pow m lam (by omega)
            have hmul : (2 : ℚ) ≤ (lam : ℚ) ^ m * ((lam : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le (by norm_num) hmul
          have hm_sub : m + 1 - 1 = m := by omega
          rw [hm_sub] at hgeom
          exact hcomp.trans (by rw [hrev]; exact hgeom.trans hhalf)
        have hprod_ge : (1 / 2 : ℚ) ≤
            ((List.range t).map (fun j =>
              1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))).prod := by
          have hmap : ((List.range t).map (fun j =>
              1 - (1 : ℚ) / (lam : ℚ) ^ (bdsG (Δ - 2 - j) - bdsG (Δ - 3 - j)))) =
              ts.map (fun a => 1 - a) := by
            dsimp only [ts]; simp [List.map_map, Function.comp_def]
          rw [hmap]
          linarith
        have htel := bdsCAbs_tel_lb hΔ hlam t ht_le
        have heq_m1 : Δ - 2 - t = m + 1 := by omega
        rw [heq_m1, ← hm_eq] at htel
        have hmul := mul_le_mul_of_nonneg_left hprod_ge
          (by positivity : 0 ≤ (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (m + 1)))
        have hdiv : (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (m + 1)) / 2 =
            (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (m + 1)) * (1 / 2) := by ring
        rw [hdiv]
        exact hmul.trans htel
  · have h := hub (Δ - 2 - m) (by omega)
    have heq : Δ - 2 - (Δ - 2 - m) = m := by omega
    rw [heq] at h
    exact h

/-- **Kernel-Verified Counterexample for `[BDS22-E1]`:**
At `λ = 2, Δ = 6, m = 0`, `|c_0| = 932 < 1024 = 2 ^ (G(5) - G(1)) / 2`, refuting `Lemma 17` at `λ = 2`. -/
theorem bds22_erratum_e1_lambda2_counterexample :
    bdsCAbs 6 2 0 = 932 ∧ 932 < 2 ^ (bdsG 5 - bdsG 1) / 2 := by
  decide

/-- Upper bound `bdsQ Δ lam ≤ 2 * lam ^ bdsG (Δ - 1)` for `Δ ≥ 3, 3 ≤ lam`. -/
theorem bdsQ_le_two_pow_G {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    bdsQ Δ lam ≤ 2 * lam ^ bdsG (Δ - 1) := by
  have h1 : ¬ Δ ≤ 1 := by omega
  have h2 : Δ ≠ 2 := by omega
  simp only [bdsQ, h1, h2, ↓reduceIte]
  have hc0 := (bds22_lemma17_c_bounds hΔ hlam 0 (by omega)).2
  have hc1 := (bds22_lemma17_c_bounds hΔ hlam 1 (by omega)).2
  rw [bdsG_one] at hc0
  have hg1 : 1 ≤ bdsG (Δ - 1) := le_trans (by omega : 1 ≤ Δ - 1) (le_bdsG (Δ - 1))
  have hpow0 : lam ^ (bdsG (Δ - 1) - 1) * lam = lam ^ bdsG (Δ - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hpow1 : lam ^ (bdsG (Δ - 1) - bdsG 2) ≤ lam ^ bdsG (Δ - 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  calc bdsCAbs Δ lam 0 * lam + bdsCAbs Δ lam 1
      ≤ lam ^ (bdsG (Δ - 1) - 1) * lam + lam ^ (bdsG (Δ - 1) - bdsG 2) :=
        Nat.add_le_add (Nat.mul_le_mul_right lam hc0) hc1
    _ = lam ^ bdsG (Δ - 1) + lam ^ (bdsG (Δ - 1) - bdsG 2) := by rw [hpow0]
    _ ≤ 2 * lam ^ bdsG (Δ - 1) := by omega

/-- Universal bound `bdsQ Δ lam ≤ d + 1` whenever `lam ^ bdsG Δ ≤ d`, `Δ ≥ 2`, `3 ≤ lam`
(and `bdsQ Δ lam ≤ d` whenever `Δ ≥ 3`). -/
theorem bdsQ_le_d_add_one {Δ lam d : Nat} (hΔ : 2 ≤ Δ) (hlam : 3 ≤ lam)
    (hd : lam ^ bdsG Δ ≤ d) : bdsQ Δ lam ≤ d + 1 := by
  by_cases h2 : Δ = 2
  · subst h2
    simp only [bdsQ, show ¬ (2 ≤ 1) by omega, ↓reduceIte]
    rw [bdsG_two] at hd
    omega
  · have hΔ3 : 3 ≤ Δ := by omega
    have hq := bdsQ_le_two_pow_G hΔ3 hlam
    have hg : bdsG (Δ - 1) + 1 ≤ bdsG Δ := by
      have hrec := bdsG_add_two (Δ - 2)
      have heq1 : Δ - 2 + 2 = Δ := by omega
      have heq2 : Δ - 2 + 1 = Δ - 1 := by omega
      rw [heq1, heq2] at hrec
      have hpos : 1 ≤ bdsG (Δ - 2) := le_trans (by omega : 1 ≤ Δ - 2) (le_bdsG (Δ - 2))
      omega
    have hmul : 2 * lam ^ bdsG (Δ - 1) ≤ lam ^ bdsG Δ := by
      calc 2 * lam ^ bdsG (Δ - 1)
          ≤ lam * lam ^ bdsG (Δ - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = lam ^ (bdsG (Δ - 1) + 1) := (pow_succ' _ _).symm
        _ ≤ lam ^ bdsG Δ := Nat.pow_le_pow_right (by omega) hg
    omega

/-! ## Section 3: Base-`b` Representation, Claims 8–10, & Inequality (3) -/

/-- Structurally recursive fuel helper for greedy base-`b` remainders (kernel-computable). -/
def bdsBaseBRemAux (Δ lam a : Nat) : Nat → Nat → Nat
  | 0, _ => a
  | k + 1, m =>
      if Δ - 1 ≤ m then a
      else bdsBaseBRemAux Δ lam a k (m + 1) % bdsB lam m

/-- Fuel irrelevance for `bdsBaseBRemAux` once `(Δ - 1) - m ≤ k`. -/
private theorem bdsBaseBRemAux_fuel_irrel (Δ lam a : Nat) :
    ∀ k m : Nat, (Δ - 1) - m ≤ k →
      bdsBaseBRemAux Δ lam a k m = bdsBaseBRemAux Δ lam a (k + 1) m
  | 0, m, h => by
      have hge : Δ - 1 ≤ m := by omega
      simp [bdsBaseBRemAux, hge]
  | k + 1, m, h => by
      by_cases hge : Δ - 1 ≤ m
      · simp [bdsBaseBRemAux, hge]
      · have ih := bdsBaseBRemAux_fuel_irrel Δ lam a k (m + 1) (by omega)
        simp only [bdsBaseBRemAux, hge, ↓reduceIte, ih]

/-- Greedy remainder at step `m` in base `(b_0, ..., b_{Δ-2})`. -/
def bdsBaseBRem (Δ lam a m : Nat) : Nat :=
  bdsBaseBRemAux Δ lam a (Δ - m) m

/-- Greedy digit `y_m` at step `m` in base `(b_0, ..., b_{Δ-2})`. -/
def bdsBaseBDigit (Δ lam a m : Nat) : Nat :=
  if Δ - 1 ≤ m then 0
  else bdsBaseBRem Δ lam a (m + 1) / bdsB lam m

/-- `bdsBaseBRem` equals `a` for `m ≥ Δ - 1`. -/
theorem bdsBaseBRem_eq_a {Δ lam a m : Nat} (hm : Δ - 1 ≤ m) :
    bdsBaseBRem Δ lam a m = a := by
  unfold bdsBaseBRem
  cases h : Δ - m with
  | zero => simp [bdsBaseBRemAux]
  | succ k => simp [bdsBaseBRemAux, hm]

/-- Step relation `bdsBaseBRem Δ lam a m = bdsBaseBRem Δ lam a (m + 1) % bdsB lam m`
for `m < Δ - 1`. -/
theorem bdsBaseBRem_step {Δ lam a m : Nat} (hm : m < Δ - 1) :
    bdsBaseBRem Δ lam a m = bdsBaseBRem Δ lam a (m + 1) % bdsB lam m := by
  unfold bdsBaseBRem
  have h1 : Δ - m = (Δ - (m + 1)) + 1 := by omega
  rw [h1, bdsBaseBRemAux, ite_eq_right (by omega)]

/-- Remainder at `m = 0` is `0` when `Δ ≥ 2`. -/
theorem bdsBaseBRem_zero {Δ : Nat} (hΔ : 2 ≤ Δ) (lam a : Nat) :
    bdsBaseBRem Δ lam a 0 = 0 := by
  rw [bdsBaseBRem_step (by omega)]
  simp [bdsB, Nat.mod_one]

/-- Exact reconstruction `a = ∑_{m=0}^{Δ-2} b_m y_m` for `Δ ≥ 2`. -/
theorem bdsBaseB_sum_eq {Δ : Nat} (hΔ : 2 ≤ Δ) (lam a : Nat) :
    ∑ m ∈ Finset.range (Δ - 1), bdsB lam m * bdsBaseBDigit Δ lam a m = a := by
  have hinv : ∀ k : Nat, k ≤ Δ - 1 →
      (∑ m ∈ Finset.Ico k (Δ - 1), bdsB lam m * bdsBaseBDigit Δ lam a m) +
        bdsBaseBRem Δ lam a k = a := by
    intro k hk
    induction hrem : (Δ - 1) - k generalizing k with
    | zero =>
        have hkeq : k = Δ - 1 := by omega
        subst hkeq
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        exact bdsBaseBRem_eq_a le_rfl
    | succ t ih =>
        have hlt : k < Δ - 1 := by omega
        have ih1 := ih (k + 1) (by omega) (by omega)
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
        have hstep_rem := bdsBaseBRem_step (Δ := Δ) (lam := lam) (a := a) hlt
        have hstep_dig : bdsBaseBDigit Δ lam a k = bdsBaseBRem Δ lam a (k + 1) / bdsB lam k := by
          rw [bdsBaseBDigit, ite_eq_right (by omega)]
        rw [hstep_rem, hstep_dig]
        have hdiv := Nat.div_add_mod (bdsBaseBRem Δ lam a (k + 1)) (bdsB lam k)
        omega
  have h0 := hinv 0 (Nat.zero_le _)
  rw [bdsBaseBRem_zero hΔ, add_zero, Nat.Ico_zero_eq_range] at h0
  exact h0

/-- Remainder invariant `(4)`: if `a < bdsB lam m_0` (`2 ≤ lam`), then `bdsBaseBRem = a` and
`bdsBaseBDigit = 0` for all `m ≥ m_0`. -/
theorem bdsBaseB_eq_zero_of_lt {Δ lam a m0 : Nat} (hlam : 2 ≤ lam) (ha : a < bdsB lam m0) :
    ∀ m : Nat, m0 ≤ m → bdsBaseBRem Δ lam a m = a ∧ bdsBaseBDigit Δ lam a m = 0 := by
  intro m hm
  induction hrem : Δ - m generalizing m with
  | zero =>
      have hge : Δ - 1 ≤ m := by omega
      exact ⟨bdsBaseBRem_eq_a hge, by rw [bdsBaseBDigit, ite_eq_left hge]⟩
  | succ k ih =>
      by_cases hge : Δ - 1 ≤ m
      · exact ⟨bdsBaseBRem_eq_a hge, by rw [bdsBaseBDigit, ite_eq_left hge]⟩
      · have ih1 := ih (m + 1) (by omega) (by omega)
        have hlt_b : a < bdsB lam m := lt_of_lt_of_le ha (bdsB_mono hlam hm)
        have hm_lt : m < Δ - 1 := by omega
        constructor
        · rw [bdsBaseBRem_step hm_lt, ih1.1, Nat.mod_eq_of_lt hlt_b]
        · rw [bdsBaseBDigit, ite_eq_right hge, ih1.1, Nat.div_eq_of_lt hlt_b]

/-- Inequality `(4)`: if `8 * a < lam ^ bdsG (δ - 1)` (`3 ≤ lam`, `2 ≤ δ`), then `y_m = 0` for
all `m ≥ δ - 1`. -/
theorem bdsBaseBDigit_eq_zero {Δ lam δ a : Nat} (hlam : 3 ≤ lam) (_hδ : 2 ≤ δ)
    (ha : 8 * a < lam ^ bdsG (δ - 1)) :
    ∀ m : Nat, δ - 1 ≤ m → bdsBaseBDigit Δ lam a m = 0 := by
  have hb := (bds22_lemma17_b_bounds hlam (δ - 1)).1
  have ha_lt_b : a < bdsB lam (δ - 1) := by
    have hq : (a : ℚ) < (bdsB lam (δ - 1) : ℚ) := by
      have haq : 8 * (a : ℚ) < (lam : ℚ) ^ bdsG (δ - 1) := by exact_mod_cast ha
      linarith
    exact_mod_cast hq
  exact fun m hm => (bdsBaseB_eq_zero_of_lt (by omega) ha_lt_b m hm).2

/-- Inequality `(5)`: `2 * y_{δ - 2} ≤ r_{δ - 2}` when `8 * a < lam ^ bdsG (δ - 1)`,
`3 ≤ lam`, `2 ≤ δ ≤ Δ`. -/
theorem bdsBaseBDigit_top_le_half_r {Δ lam δ a : Nat} (hlam : 3 ≤ lam) (hδ : 2 ≤ δ) (hδΔ : δ ≤ Δ)
    (ha : 8 * a < lam ^ bdsG (δ - 1)) :
    2 * bdsBaseBDigit Δ lam a (δ - 2) ≤ bdsR lam (δ - 2) := by
  have hb1 := (bds22_lemma17_b_bounds hlam (δ - 1)).1
  have ha_lt_b : a < bdsB lam (δ - 1) := by
    have hq : (a : ℚ) < (bdsB lam (δ - 1) : ℚ) := by
      have haq : 8 * (a : ℚ) < (lam : ℚ) ^ bdsG (δ - 1) := by exact_mod_cast ha
      linarith
    exact_mod_cast hq
  have hrem_eq : bdsBaseBRem Δ lam a (δ - 1) = a :=
    (bdsBaseB_eq_zero_of_lt (Δ := Δ) (by omega) ha_lt_b (δ - 1) le_rfl).1
  have hdig : bdsBaseBDigit Δ lam a (δ - 2) = a / bdsB lam (δ - 2) := by
    rw [bdsBaseBDigit, ite_eq_right (by omega), show δ - 2 + 1 = δ - 1 by omega, hrem_eq]
  rw [hdig]
  have hb2 := (bds22_lemma17_b_bounds hlam (δ - 2)).1
  have hb2_nat : lam ^ bdsG (δ - 2) ≤ 2 * bdsB lam (δ - 2) := by
    exact_mod_cast (by linarith : (lam : ℚ) ^ bdsG (δ - 2) ≤ 2 * (bdsB lam (δ - 2) : ℚ))
  have hmul_le : (a / bdsB lam (δ - 2)) * bdsB lam (δ - 2) ≤ a := Nat.div_mul_le_self a _
  have h4 : 4 * (a / bdsB lam (δ - 2)) * lam ^ bdsG (δ - 2) < lam ^ bdsG (δ - 1) := by
    calc 4 * (a / bdsB lam (δ - 2)) * lam ^ bdsG (δ - 2)
        ≤ 4 * (a / bdsB lam (δ - 2)) * (2 * bdsB lam (δ - 2)) :=
          Nat.mul_le_mul_left _ hb2_nat
      _ = 8 * ((a / bdsB lam (δ - 2)) * bdsB lam (δ - 2)) := by ring
      _ ≤ 8 * a := Nat.mul_le_mul_left 8 hmul_le
      _ < lam ^ bdsG (δ - 1) := ha
  have hpow : lam ^ bdsG (δ - 1) =
      lam ^ (bdsG (δ - 1) - bdsG (δ - 2)) * lam ^ bdsG (δ - 2) := by
    rw [← pow_add]; congr 1
    have hlt := bdsG_lt_succ (δ - 2)
    have heq : δ - 2 + 1 = δ - 1 := by omega
    rw [heq] at hlt
    omega
  rw [hpow] at h4
  have h4_lt : 4 * (a / bdsB lam (δ - 2)) < lam ^ (bdsG (δ - 1) - bdsG (δ - 2)) := by
    by_contra hge
    push Not at hge
    have : lam ^ (bdsG (δ - 1) - bdsG (δ - 2)) * lam ^ bdsG (δ - 2) ≤
        4 * (a / bdsB lam (δ - 2)) * lam ^ bdsG (δ - 2) := Nat.mul_le_mul_right _ hge
    omega
  unfold bdsR
  have heq : δ - 2 + 1 = δ - 1 := by omega
  rw [heq]
  omega

/-- Inequality `(6)`: `y_m ≤ r_m` for all `m < Δ - 2` (`2 ≤ lam`). -/
theorem bdsBaseBDigit_lt_top_le_r {Δ lam a m : Nat} (hlam : 2 ≤ lam) (hm : m + 2 < Δ) :
    bdsBaseBDigit Δ lam a m ≤ bdsR lam m := by
  have hge : bdsBaseBRem Δ lam a (m + 1) < bdsB lam (m + 1) := by
    rw [bdsBaseBRem_step (by omega)]
    exact Nat.mod_lt _ (bdsB_pos (by omega) (m + 1))
  have hdig : bdsBaseBDigit Δ lam a m = bdsBaseBRem Δ lam a (m + 1) / bdsB lam m := by
    rw [bdsBaseBDigit, ite_eq_right (by omega)]
  rw [hdig]
  have hle : bdsBaseBRem Δ lam a (m + 1) / bdsB lam m ≤ (bdsB lam (m + 1) - 1) / bdsB lam m :=
    Nat.div_le_div_right (by omega)
  exact hle.trans (le_of_eq (bdsB_succ_sub_one_div hlam m))

/-- Even partial sum identity for `Claim 8`:
`∑_{j=0}^{k} c_{2j} r_{2j} = (c_0 r_0 - c_1) + c_{2k+1}`. -/
private theorem sum_even_c_mul_r {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 1 ≤ lam) :
    ∀ k : Nat, 2 * k + 2 ≤ Δ →
      (∑ j ∈ Finset.range (k + 1), bdsC Δ lam (2 * j) * (bdsR lam (2 * j) : ℤ)) =
        (bdsC Δ lam 0 * (bdsR lam 0 : ℤ) - bdsC Δ lam 1) + bdsC Δ lam (2 * k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := sum_even_c_mul_r hΔ hlam k (by omega)
      rw [Finset.sum_range_succ, ih]
      have hc := bdsC_add_two hΔ hlam (m := 2 * k + 1) (by omega)
      have he1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have he2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [he1, he2] at hc
      linarith

/-- Odd partial sum identity for `Claim 8`:
`∑_{j=0}^{k-1} c_{2j+1} r_{2j+1} = c_{2k} - c_0`. -/
private theorem sum_odd_c_mul_r {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 1 ≤ lam) :
    ∀ k : Nat, 2 * k + 1 ≤ Δ →
      (∑ j ∈ Finset.range k, bdsC Δ lam (2 * j + 1) * (bdsR lam (2 * j + 1) : ℤ)) =
        bdsC Δ lam (2 * k) - bdsC Δ lam 0
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := sum_odd_c_mul_r hΔ hlam k (by omega)
      rw [Finset.sum_range_succ, ih]
      have hc := bdsC_add_two hΔ hlam (m := 2 * k) (by omega)
      have he2 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [he2] at hc
      linarith

/-- **Claim 8 (`bds22_claim8_abs_sum_lt`, `[BDS22-E2,E3]`):**
For `3 ≤ Δ`, `3 ≤ lam`, and any `y : ℕ → ℕ` with `∀ m < Δ - 1, y m ≤ bdsR lam m`,
`|(∑ m ∈ Finset.range (Δ - 1), bdsC Δ lam m * (y m : ℤ))| < q - c_0`. -/
theorem bds22_claim8_abs_sum_lt {Δ lam : Nat} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam)
    (y : Nat → Nat) (hy : ∀ m, m < Δ - 1 → y m ≤ bdsR lam m) :
    |(∑ m ∈ Finset.range (Δ - 1), bdsC Δ lam m * (y m : ℤ))| <
      (bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ) := by
  let Ke := (Δ - 2) / 2
  let Ko := (Δ - 1) / 2
  let Se : ℤ := ∑ j ∈ Finset.range (Ke + 1), bdsC Δ lam (2 * j) * (y (2 * j) : ℤ)
  let So : ℤ := ∑ j ∈ Finset.range Ko, bdsC Δ lam (2 * j + 1) * (y (2 * j + 1) : ℤ)
  have hsplit : (∑ m ∈ Finset.range (Δ - 1), bdsC Δ lam m * (y m : ℤ)) = Se + So := by
    have hpart : ∀ N : Nat, 1 ≤ N →
        (∑ m ∈ Finset.range N, bdsC Δ lam m * (y m : ℤ)) =
        (∑ j ∈ Finset.range ((N - 1) / 2 + 1), bdsC Δ lam (2 * j) * (y (2 * j) : ℤ)) +
        (∑ j ∈ Finset.range (N / 2), bdsC Δ lam (2 * j + 1) * (y (2 * j + 1) : ℤ)) := by
      intro N hN
      induction N with
      | zero => omega
      | succ n ihn =>
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have ihn' := ihn (by omega)
            rw [Finset.sum_range_succ, ihn']
            by_cases hev : n % 2 = 0
            · have hq1 : (n + 1 - 1) / 2 = (n - 1) / 2 + 1 := by omega
              have hq2 : (n + 1) / 2 = n / 2 := by omega
              have hn_eq : 2 * ((n - 1) / 2 + 1) = n := by omega
              rw [hq1, hq2]
              conv_rhs =>
                arg 1
                rw [Finset.sum_range_succ, hn_eq]
              ring
            · have hq1 : (n + 1 - 1) / 2 = (n - 1) / 2 := by omega
              have hq2 : (n + 1) / 2 = n / 2 + 1 := by omega
              have hn_eq : 2 * (n / 2) + 1 = n := by omega
              rw [hq1, hq2]
              conv_rhs =>
                arg 2
                rw [Finset.sum_range_succ, hn_eq]
              ring
    simpa [Se, So, Ke, Ko, show Δ - 1 - 1 = Δ - 2 by omega] using hpart (Δ - 1) (by omega)
  have hSe_nonneg : 0 ≤ Se := by
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (le_of_lt (bdsC_even_pos (Δ := Δ) (lam := lam) (m := 2 * j) (by omega) (by omega)))
      (Nat.cast_nonneg _)
  have hSo_nonpos : So ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    exact mul_nonpos_of_nonpos_of_nonneg
      (le_of_lt (bdsC_odd_neg (Δ := Δ) (lam := lam) (m := 2 * j + 1) (by omega) (by omega)))
      (Nat.cast_nonneg _)
  have hq_sub : (bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ) =
      bdsC Δ lam 0 * (bdsR lam 0 : ℤ) - bdsC Δ lam 1 := by
    have h1 : bdsC Δ lam 0 = (bdsCAbs Δ lam 0 : ℤ) := by simp [bdsC]
    rw [← h1, ← bdsQ_sub_bdsP_eq hΔ (by omega)]
    have h1' : ¬ Δ ≤ 1 := by omega
    have h2' : Δ ≠ 2 := by omega
    simp [bdsP, h1', h2', h1]
  have hSe_lt : Se < (bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ) := by
    have hle : Se ≤ ∑ j ∈ Finset.range (Ke + 1), bdsC Δ lam (2 * j) * (bdsR lam (2 * j) : ℤ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < Ke + 1 := Finset.mem_range.mp hj
      have h2j : 2 * j < Δ - 1 := by dsimp only [Ke] at hj_lt; omega
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hy (2 * j) h2j))
        (le_of_lt (bdsC_even_pos (Δ := Δ) (lam := lam) (m := 2 * j) (by omega) (by omega)))
    have hke_bd : 2 * Ke + 2 ≤ Δ := by dsimp only [Ke]; omega
    rw [sum_even_c_mul_r hΔ (by omega) Ke hke_bd, ← hq_sub] at hle
    have hodd := bdsC_odd_neg (Δ := Δ) (lam := lam) (by omega) (m := 2 * Ke + 1) (by omega)
    omega
  have hSo_gt : -((bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ)) < So := by
    have hge : ∑ j ∈ Finset.range Ko, bdsC Δ lam (2 * j + 1) * (bdsR lam (2 * j + 1) : ℤ) ≤ So := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < Ko := Finset.mem_range.mp hj
      have h2j : 2 * j + 1 < Δ - 1 := by
        dsimp only [Ko] at hj_lt; omega
      exact mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr (hy (2 * j + 1) h2j))
        (le_of_lt (bdsC_odd_neg (Δ := Δ) (lam := lam) (m := 2 * j + 1) (by omega) (by omega)))
    have h2Ko : 2 * Ko + 1 ≤ Δ := by dsimp only [Ko]; omega
    rw [sum_odd_c_mul_r hΔ (by omega) Ko h2Ko] at hge
    have hev := bdsC_even_pos (Δ := Δ) (lam := lam) (by omega) (m := 2 * Ko) (by omega)
    have hq_ge : (bdsCAbs Δ lam 0 : ℤ) < (bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ) := by
      rw [hq_sub, bdsR_zero]
      have hc0 : bdsC Δ lam 0 = (bdsCAbs Δ lam 0 : ℤ) := by simp [bdsC]
      have hc1 := bdsC_odd_neg (Δ := Δ) (lam := lam) (by omega) (m := 1) (by decide)
      have hr0 : (2 : ℤ) ≤ ((lam - 1 : Nat) : ℤ) := by omega
      have hc0_pos : (1 : ℤ) ≤ (bdsCAbs Δ lam 0 : ℤ) := by
        exact_mod_cast bdsCAbs_pos (Δ := Δ) (by omega) 0
      have hmul : 2 * (bdsCAbs Δ lam 0 : ℤ) ≤ bdsC Δ lam 0 * ((lam - 1 : Nat) : ℤ) := by
        rw [hc0]; nlinarith
      omega
    have hc0 : bdsC Δ lam 0 = (bdsCAbs Δ lam 0 : ℤ) := by simp [bdsC]
    rw [hc0] at hge
    omega
  rw [hsplit]
  exact abs_lt.mpr ⟨by omega, by omega⟩

/-- **Lemma 18 (`bds22_lemma18`):**
Two-step sign-preserving cancellation along `{c_m}` for `e + 2 ≤ f ≤ Δ - 2`. -/
theorem bds22_lemma18 {Δ lam e f : Nat} (hΔ : 3 ≤ Δ) (hlam : 2 ≤ lam) (hef : e + 2 ≤ f)
    (hf : f ≤ Δ - 2) (z : Nat → Nat) (hz : ∀ m, e ≤ m → m ≤ f → z m ≤ bdsR lam m) (Y : ℤ)
    (hsame : (e % 2 = 0 ∧ (bdsCAbs Δ lam e : ℤ) ≤ Y) ∨
      (e % 2 = 1 ∧ Y ≤ -(bdsCAbs Δ lam e : ℤ))) :
    ∃ Y' : ℤ,
      (((e + 2) % 2 = 0 ∧ (bdsCAbs Δ lam (e + 2) : ℤ) ≤ Y') ∨
        ((e + 2) % 2 = 1 ∧ Y' ≤ -(bdsCAbs Δ lam (e + 2) : ℤ))) ∧
      |Y + bdsC Δ lam e * (z e : ℤ) +
          ∑ m ∈ Finset.Icc (e + 1) f, bdsC Δ lam m * (z m : ℤ)| =
        |Y' + bdsC Δ lam (e + 2) * (z (e + 2) : ℤ) +
          ∑ m ∈ Finset.Icc (e + 3) f, bdsC Δ lam m * (z m : ℤ)| := by
  let Y' : ℤ :=
    (Y - bdsC Δ lam e) + bdsC Δ lam e * (z e : ℤ) + bdsC Δ lam (e + 2) -
      bdsC Δ lam (e + 1) * ((bdsR lam (e + 1) - z (e + 1) : Nat) : ℤ)
  have hz1 : z (e + 1) ≤ bdsR lam (e + 1) := hz (e + 1) (by omega) (by omega)
  have hm3 : e + 3 ≤ Δ := by omega
  have hc_step := bdsC_add_two hΔ (lam := lam) (by omega) hm3
  have heq_sum :
      Y + bdsC Δ lam e * (z e : ℤ) +
          ∑ m ∈ Finset.Icc (e + 1) f, bdsC Δ lam m * (z m : ℤ) =
        Y' + bdsC Δ lam (e + 2) * (z (e + 2) : ℤ) +
          ∑ m ∈ Finset.Icc (e + 3) f, bdsC Δ lam m * (z m : ℤ) := by
    have hsplit1 : ∑ m ∈ Finset.Icc (e + 1) f, bdsC Δ lam m * (z m : ℤ) =
        bdsC Δ lam (e + 1) * (z (e + 1) : ℤ) +
          (bdsC Δ lam (e + 2) * (z (e + 2) : ℤ) +
            ∑ m ∈ Finset.Icc (e + 3) f, bdsC Δ lam m * (z m : ℤ)) := by
      have h1 : Finset.Icc (e + 1) f = insert (e + 1) (Finset.Icc (e + 2) f) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc (e + 2) f = insert (e + 2) (Finset.Icc (e + 3) f) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
    rw [hsplit1]
    have hcast : ((bdsR lam (e + 1) - z (e + 1) : Nat) : ℤ) =
        (bdsR lam (e + 1) : ℤ) - (z (e + 1) : ℤ) := by omega
    dsimp only [Y']
    rw [hcast]
    have hc' : bdsC Δ lam (e + 2) =
        bdsC Δ lam e + (bdsR lam (e + 1) : ℤ) * bdsC Δ lam (e + 1) := hc_step
    linarith [hc']
  refine ⟨Y', ?_, congrArg abs heq_sum⟩
  rcases hsame with ⟨hev, hge⟩ | ⟨hod, hle⟩
  · left
    refine ⟨by omega, ?_⟩
    have hc_e : bdsC Δ lam e = (bdsCAbs Δ lam e : ℤ) := by
      unfold bdsC
      rw [show e = 2 * (e / 2) by omega, pow_mul]; norm_num
    have hc_e1 : bdsC Δ lam (e + 1) = -(bdsCAbs Δ lam (e + 1) : ℤ) := by
      unfold bdsC
      rw [show e + 1 = 2 * (e / 2) + 1 by omega, pow_add, pow_mul]; norm_num
    have hc_e2 : bdsC Δ lam (e + 2) = (bdsCAbs Δ lam (e + 2) : ℤ) := by
      unfold bdsC
      rw [show e + 2 = 2 * (e / 2 + 1) by omega, pow_mul]; norm_num
    dsimp only [Y']
    rw [hc_e, hc_e1, hc_e2]
    have t1 : 0 ≤ Y - (bdsCAbs Δ lam e : ℤ) := by omega
    have t2 : 0 ≤ (bdsCAbs Δ lam e : ℤ) * (z e : ℤ) := by positivity
    have t3 : 0 ≤ (bdsCAbs Δ lam (e + 1) : ℤ) * ((bdsR lam (e + 1) - z (e + 1) : Nat) : ℤ) := by
      positivity
    linarith
  · right
    refine ⟨by omega, ?_⟩
    have hc_e : bdsC Δ lam e = -(bdsCAbs Δ lam e : ℤ) := by
      unfold bdsC
      rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_mul]; norm_num
    have hc_e1 : bdsC Δ lam (e + 1) = (bdsCAbs Δ lam (e + 1) : ℤ) := by
      unfold bdsC
      rw [show e + 1 = 2 * (e / 2 + 1) by omega, pow_mul]; norm_num
    have hc_e2 : bdsC Δ lam (e + 2) = -(bdsCAbs Δ lam (e + 2) : ℤ) := by
      unfold bdsC
      rw [show e + 2 = 2 * (e / 2 + 1) + 1 by omega, pow_add, pow_mul]; norm_num
    dsimp only [Y']
    rw [hc_e, hc_e1, hc_e2]
    have t1 : Y - -(bdsCAbs Δ lam e : ℤ) ≤ 0 := by omega
    have t2 : -(bdsCAbs Δ lam e : ℤ) * (z e : ℤ) ≤ 0 := by nlinarith
    have t3 : (bdsCAbs Δ lam (e + 1) : ℤ) * ((bdsR lam (e + 1) - z (e + 1) : Nat) : ℤ) ≥ 0 := by
      positivity
    linarith

/-- **Claim 9 (`bds22_claim9_abs_sum_ge`, `[BDS22-E3]`):**
Restores `|·|` and handles `f = 0` explicitly without `c_{-1}` (`|c_0 y_0| ≥ c_0`), while
for `1 ≤ f ≤ Δ - 2`, `min |c_f y_f| (|c_{f-1}| - |c_f y_f|) ≤ |∑_{m=e}^f c_m y_m|`. -/
theorem bds22_claim9_abs_sum_ge {Δ lam e f : Nat} (hΔ : 3 ≤ Δ) (hlam : 2 ≤ lam)
    (hef : e ≤ f) (hf : f ≤ Δ - 2) (y : Nat → Nat)
    (hye : 1 ≤ y e) (hy : ∀ m, e ≤ m → m ≤ f → y m ≤ bdsR lam m) :
    (if f = 0 then (bdsCAbs Δ lam 0 : ℤ) ≤ |∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ)|
     else min ((bdsCAbs Δ lam f : ℤ) * (y f : ℤ))
        ((bdsCAbs Δ lam (f - 1) : ℤ) - (bdsCAbs Δ lam f : ℤ) * (y f : ℤ)) ≤
          |∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ)|) := by
  by_cases hf0 : f = 0
  · subst hf0
    have he0 : e = 0 := by omega
    subst he0
    rw [ite_eq_left rfl, Finset.Icc_self, Finset.sum_singleton, abs_mul, bdsC_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 : (1 : ℤ) ≤ (y 0 : ℤ) := by exact_mod_cast hye
    nlinarith [show (0 : ℤ) ≤ (bdsCAbs Δ lam 0 : ℤ) by positivity]
  · rw [ite_eq_right hf0]
    have hf1 : 1 ≤ f := by omega
    by_cases hef0 : e = f
    · subst hef0
      rw [Finset.Icc_self, Finset.sum_singleton, abs_mul, bdsC_abs,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact min_le_left _ _
    · by_cases hef1 : e + 1 = f
      · subst hef1
        have hIcc : Finset.Icc e (e + 1) = {e, e + 1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hIcc, Finset.sum_pair (by omega)]
        have htri : |bdsC Δ lam e * (y e : ℤ)| - |bdsC Δ lam (e + 1) * (y (e + 1) : ℤ)| ≤
            |bdsC Δ lam e * (y e : ℤ) + bdsC Δ lam (e + 1) * (y (e + 1) : ℤ)| := by
          have h := abs_sub_abs_le_abs_sub (bdsC Δ lam e * (y e : ℤ))
            (-(bdsC Δ lam (e + 1) * (y (e + 1) : ℤ)))
          simpa [abs_neg, sub_neg_eq_add] using h
        rw [abs_mul, bdsC_abs, abs_of_nonneg (Nat.cast_nonneg _),
          abs_mul, bdsC_abs, abs_of_nonneg (Nat.cast_nonneg _)] at htri
        have hye1 : (bdsCAbs Δ lam e : ℤ) ≤ (bdsCAbs Δ lam e : ℤ) * (y e : ℤ) := by
          have : (1 : ℤ) ≤ (y e : ℤ) := by exact_mod_cast hye
          nlinarith [show (0 : ℤ) ≤ (bdsCAbs Δ lam e : ℤ) by positivity]
        simp only [Nat.add_sub_cancel]
        exact (min_le_right _ _).trans (by linarith)
      · have hsplit_head : ∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ) =
            bdsC Δ lam e + bdsC Δ lam e * ((y e - 1 : Nat) : ℤ) +
              ∑ m ∈ Finset.Icc (e + 1) f, bdsC Δ lam m * (y m : ℤ) := by
          have h1 : Finset.Icc e f = insert e (Finset.Icc (e + 1) f) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp)]
          have hcast : ((y e - 1 : Nat) : ℤ) = (y e : ℤ) - 1 := by omega
          rw [hcast]; ring
        let z : Nat → Nat := fun m => if m = e then y e - 1 else y m
        have hz : ∀ m, e ≤ m → m ≤ f → z m ≤ bdsR lam m := by
          intro m hm1 hm2
          dsimp only [z]
          split_ifs with hme
          · subst hme; exact Nat.le_trans (Nat.sub_le _ 1) (hy m hm1 hm2)
          · exact hy m hm1 hm2
        have heven_step : ∀ k j : Nat, j + 2 * k ≤ f → e ≤ j →
            ∀ Y : ℤ, ((j % 2 = 0 ∧ (bdsCAbs Δ lam j : ℤ) ≤ Y) ∨
              (j % 2 = 1 ∧ Y ≤ -(bdsCAbs Δ lam j : ℤ))) →
            ∃ Y' : ℤ,
              (((j + 2 * k) % 2 = 0 ∧ (bdsCAbs Δ lam (j + 2 * k) : ℤ) ≤ Y') ∨
                ((j + 2 * k) % 2 = 1 ∧ Y' ≤ -(bdsCAbs Δ lam (j + 2 * k) : ℤ))) ∧
              |Y + bdsC Δ lam j * (z j : ℤ) +
                  ∑ m ∈ Finset.Icc (j + 1) f, bdsC Δ lam m * (z m : ℤ)| =
                |Y' + bdsC Δ lam (j + 2 * k) * (z (j + 2 * k) : ℤ) +
                  ∑ m ∈ Finset.Icc (j + 2 * k + 1) f, bdsC Δ lam m * (z m : ℤ)| := by
          intro k
          induction k with
          | zero =>
              intro j _ _ Y hY
              exact ⟨Y, by simpa using hY, by simp⟩
          | succ k ih =>
              intro j hjk hje Y hY
              obtain ⟨Y1, hY1, heq1⟩ := bds22_lemma18 hΔ hlam (by omega) hf z
                (fun m hm1 hm2 => hz m (by omega) hm2) Y hY
              obtain ⟨Y2, hY2, heq2⟩ := ih (j + 2) (by omega) (by omega) Y1 hY1
              have hid1 : j + 2 + 2 * k = j + 2 * (k + 1) := by omega
              have hid2 : j + 2 + 1 = j + 3 := by omega
              rw [hid1] at hY2 heq2
              rw [hid2] at heq1
              exact ⟨Y2, hY2, heq1.trans heq2⟩
        have hY0 : ((e % 2 = 0 ∧ (bdsCAbs Δ lam e : ℤ) ≤ bdsC Δ lam e) ∨
            (e % 2 = 1 ∧ bdsC Δ lam e ≤ -(bdsCAbs Δ lam e : ℤ))) := by
          rcases Nat.mod_two_eq_zero_or_one e with hev | hod
          · left; refine ⟨hev, ?_⟩
            unfold bdsC; rw [show e = 2 * (e / 2) by omega, pow_mul]; norm_num
          · right; refine ⟨hod, ?_⟩
            unfold bdsC; rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_mul]; norm_num
        have hrew_init : |∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ)| =
            |bdsC Δ lam e + bdsC Δ lam e * (z e : ℤ) +
              ∑ m ∈ Finset.Icc (e + 1) f, bdsC Δ lam m * (z m : ℤ)| := by
          rw [hsplit_head]
          congr 1; congr 1
          · dsimp only [z]; simp
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hm_gt : m ≠ e := by
              have := (Finset.mem_Icc.mp hm).1; omega
            dsimp only [z]; simp [hm_gt]
        rw [hrew_init]
        by_cases hpar : (f - e) % 2 = 0
        · let k := (f - e) / 2
          have hfk : e + 2 * k = f := by omega
          obtain ⟨Y', hY', heq'⟩ := heven_step k e (by omega) le_rfl (bdsC Δ lam e) hY0
          rw [hfk] at hY' heq'
          have hIcc_empty : Finset.Icc (f + 1) f = ∅ :=
            Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self f)
          rw [heq', hIcc_empty, Finset.sum_empty, add_zero]
          have hzf : z f = y f := by dsimp only [z]; simp [show f ≠ e by omega]
          rw [hzf]
          have hlb : (bdsCAbs Δ lam f : ℤ) * (y f : ℤ) ≤ |Y' + bdsC Δ lam f * (y f : ℤ)| := by
            rcases hY' with ⟨hfv, hge⟩ | ⟨hfv, hle⟩
            · have hcf : bdsC Δ lam f = (bdsCAbs Δ lam f : ℤ) := by
                unfold bdsC; rw [show f = 2 * (f / 2) by omega, pow_mul]; norm_num
              rw [hcf]
              have hnonneg : 0 ≤ Y' + (bdsCAbs Δ lam f : ℤ) * (y f : ℤ) := by
                have hc_pos : 0 ≤ (bdsCAbs Δ lam f : ℤ) := by positivity
                nlinarith
              rw [abs_of_nonneg hnonneg]
              have hca_nn : 0 ≤ (bdsCAbs Δ lam f : ℤ) := by positivity
              nlinarith
            · have hcf : bdsC Δ lam f = -(bdsCAbs Δ lam f : ℤ) := by
                unfold bdsC; rw [show f = 2 * (f / 2) + 1 by omega, pow_add, pow_mul]; norm_num
              rw [hcf]
              have hnonpos : Y' + -(bdsCAbs Δ lam f : ℤ) * (y f : ℤ) ≤ 0 := by
                have hc_pos : 0 ≤ (bdsCAbs Δ lam f : ℤ) := by positivity
                nlinarith
              rw [abs_of_nonpos hnonpos]
              have hca_nn : 0 ≤ (bdsCAbs Δ lam f : ℤ) := by positivity
              nlinarith
          exact (min_le_left _ _).trans hlb
        · let k := (f - 1 - e) / 2
          have hfk : e + 2 * k = f - 1 := by omega
          obtain ⟨Y', hY', heq'⟩ := heven_step k e (by omega) le_rfl (bdsC Δ lam e) hY0
          rw [hfk] at hY' heq'
          have hIcc_sing : Finset.Icc (f - 1 + 1) f = {f} := by
            rw [Nat.sub_add_cancel hf1, Finset.Icc_self]
          rw [heq', hIcc_sing, Finset.sum_singleton]
          have hzf : z f = y f := by dsimp only [z]; simp [show f ≠ e by omega]
          rw [hzf]
          have htri : |Y' + bdsC Δ lam (f - 1) * (z (f - 1) : ℤ)| -
              |bdsC Δ lam f * (y f : ℤ)| ≤
              |Y' + bdsC Δ lam (f - 1) * (z (f - 1) : ℤ) + bdsC Δ lam f * (y f : ℤ)| := by
            have h := abs_sub_abs_le_abs_sub (Y' + bdsC Δ lam (f - 1) * (z (f - 1) : ℤ))
              (-(bdsC Δ lam f * (y f : ℤ)))
            simpa [abs_neg, sub_neg_eq_add] using h
          have hmain_ge : (bdsCAbs Δ lam (f - 1) : ℤ) ≤
              |Y' + bdsC Δ lam (f - 1) * (z (f - 1) : ℤ)| := by
            rcases hY' with ⟨hfv, hge⟩ | ⟨hfv, hle⟩
            · have hcf1 : bdsC Δ lam (f - 1) = (bdsCAbs Δ lam (f - 1) : ℤ) := by
                unfold bdsC; rw [show f - 1 = 2 * ((f - 1) / 2) by omega, pow_mul]; norm_num
              rw [hcf1]
              have hnonneg : 0 ≤ Y' + (bdsCAbs Δ lam (f - 1) : ℤ) * (z (f - 1) : ℤ) := by
                have : 0 ≤ (bdsCAbs Δ lam (f - 1) : ℤ) := by positivity
                nlinarith
              rw [abs_of_nonneg hnonneg]
              have : 0 ≤ (bdsCAbs Δ lam (f - 1) : ℤ) * (z (f - 1) : ℤ) := by positivity
              linarith
            · have hcf1 : bdsC Δ lam (f - 1) = -(bdsCAbs Δ lam (f - 1) : ℤ) := by
                unfold bdsC
                rw [show f - 1 = 2 * ((f - 1) / 2) + 1 by omega, pow_add, pow_mul]; norm_num
              rw [hcf1]
              have hnonpos : Y' + -(bdsCAbs Δ lam (f - 1) : ℤ) * (z (f - 1) : ℤ) ≤ 0 := by
                have : 0 ≤ (bdsCAbs Δ lam (f - 1) : ℤ) := by positivity
                nlinarith
              rw [abs_of_nonpos hnonpos]
              have : 0 ≤ (bdsCAbs Δ lam (f - 1) : ℤ) * (z (f - 1) : ℤ) := by positivity
              linarith
          have h2eq : |bdsC Δ lam f * (y f : ℤ)| = (bdsCAbs Δ lam f : ℤ) * (y f : ℤ) := by
            rw [abs_mul, bdsC_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          rw [h2eq] at htri
          exact (min_le_right _ _).trans (by linarith)

/-- **Claim 10 (`bds22_claim10_min_ge`):**
Combines `Claim 9` with `2 * y_{δ-2} ≤ r_{δ-2}` and `y_{δ-2} = ⌊a / b_{δ-2}⌋` to lower-bound
`|∑_{m=e}^f c_m y_m|` by `(bdsCAbs Δ lam (δ - 2) : ℚ) * a / (2 * bdsB lam (δ - 2))`. -/
theorem bds22_claim10_min_ge {Δ lam δ a e f : Nat} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam)
    (hδ : 2 ≤ δ) (hδΔ : δ ≤ Δ) (hef : e ≤ f) (hf : f ≤ δ - 2)
    (y : Nat → Nat)
    (hy_top : y (δ - 2) = a / bdsB lam (δ - 2))
    (hy_top_half : 2 * y (δ - 2) ≤ bdsR lam (δ - 2))
    (hye : 1 ≤ y e) (hyf : 1 ≤ y f) (hy : ∀ m, e ≤ m → m ≤ f → y m ≤ bdsR lam m)
    (hf_max : f < δ - 2 → y (δ - 2) = 0)
    (ha_lt : y (δ - 2) = 0 → a < bdsB lam (δ - 2)) :
    (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ)) ≤
      |(∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ) : ℤ)| := by
  have hb_pos : (0 : ℚ) < (bdsB lam (δ - 2) : ℚ) := by
    exact_mod_cast bdsB_pos (by omega) (δ - 2)
  have h2b_pos : (0 : ℚ) < 2 * (bdsB lam (δ - 2) : ℚ) := by linarith
  have hc_nonneg : (0 : ℚ) ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) := by positivity
  by_cases hf0 : f = 0
  · subst hf0
    have he0 : e = 0 := by omega
    subst he0
    have h9 := bds22_claim9_abs_sum_ge hΔ (by omega) (le_rfl : 0 ≤ 0) (by omega) y hye hy
    rw [ite_eq_left rfl] at h9
    have h9q : (bdsCAbs Δ lam 0 : ℚ) ≤
        |(∑ m ∈ Finset.Icc 0 0, bdsC Δ lam m * (y m : ℤ) : ℤ)| := by exact_mod_cast h9
    by_cases htop0 : δ - 2 = 0
    · have hy0 : 1 ≤ y 0 := hye
      rw [htop0] at hy_top
      have hlt_a : a < bdsB lam 0 * (a / bdsB lam 0 + 1) :=
        Nat.lt_mul_div_succ a (bdsB_pos (by omega) 0)
      have h2y : a / bdsB lam 0 + 1 ≤ 2 * y 0 := by rw [← hy_top]; omega
      have hnat : a ≤ 2 * y 0 * bdsB lam 0 := by
        calc a ≤ bdsB lam 0 * (a / bdsB lam 0 + 1) := Nat.le_of_lt hlt_a
          _ ≤ bdsB lam 0 * (2 * y 0) := Nat.mul_le_mul_left _ h2y
          _ = 2 * y 0 * bdsB lam 0 := by ring
      have hdiv_ge : (a : ℚ) ≤ 2 * (y 0 : ℚ) * (bdsB lam 0 : ℚ) := by exact_mod_cast hnat
      have hsum_eq : |(∑ m ∈ Finset.Icc 0 0, bdsC Δ lam m * (y m : ℤ) : ℤ)| =
          (bdsCAbs Δ lam 0 : ℤ) * (y 0 : ℤ) := by
        rw [Finset.Icc_self, Finset.sum_singleton, abs_mul, bdsC_abs,
          abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hsum_eq]; push_cast
      rw [htop0]
      have hb0_pos : (0 : ℚ) < 2 * (bdsB lam 0 : ℚ) := by
        exact_mod_cast (by have := bdsB_pos (by omega : 1 ≤ lam) 0; omega : 0 < 2 * bdsB lam 0)
      rw [div_le_iff₀ hb0_pos]
      calc (bdsCAbs Δ lam 0 : ℚ) * (a : ℚ)
          ≤ (bdsCAbs Δ lam 0 : ℚ) * (2 * (y 0 : ℚ) * (bdsB lam 0 : ℚ)) :=
            mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
        _ = (bdsCAbs Δ lam 0 : ℚ) * (y 0 : ℚ) * (2 * (bdsB lam 0 : ℚ)) := by ring
    · have htop_pos : 0 < δ - 2 := by omega
      have ha_lt_top : a < bdsB lam (δ - 2) := ha_lt (hf_max htop_pos)
      have ha_le : (a : ℚ) ≤ 2 * (bdsB lam (δ - 2) : ℚ) := by
        have hnat : a ≤ 2 * bdsB lam (δ - 2) := by omega
        exact_mod_cast hnat
      have hc_mono : (bdsCAbs Δ lam (δ - 2) : ℚ) ≤ (bdsCAbs Δ lam 0 : ℚ) := by
        exact_mod_cast bdsCAbs_antitone hΔ (by omega) (Nat.zero_le _) (by omega)
      calc (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ))
          ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) * (2 * (bdsB lam (δ - 2) : ℚ)) /
              (2 * (bdsB lam (δ - 2) : ℚ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hc_nonneg) h2b_pos.le
        _ = (bdsCAbs Δ lam (δ - 2) : ℚ) := by field_simp [hb_pos.ne']
        _ ≤ (bdsCAbs Δ lam 0 : ℚ) := hc_mono
        _ ≤ |(∑ m ∈ Finset.Icc 0 0, bdsC Δ lam m * (y m : ℤ) : ℤ)| := h9q
  · have hf1 : 1 ≤ f := by omega
    have h9 := bds22_claim9_abs_sum_ge hΔ (by omega) hef (by omega) y hye hy
    rw [ite_eq_right hf0] at h9
    have h9q : min ((bdsCAbs Δ lam f : ℚ) * (y f : ℚ))
        ((bdsCAbs Δ lam (f - 1) : ℚ) - (bdsCAbs Δ lam f : ℚ) * (y f : ℚ)) ≤
        |(∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ) : ℤ)| := by exact_mod_cast h9
    by_cases htop : f = δ - 2
    · have hfy_pos : 1 ≤ y (δ - 2) := by rw [← htop]; exact hyf
      have hlt_a : a < bdsB lam (δ - 2) * (a / bdsB lam (δ - 2) + 1) :=
        Nat.lt_mul_div_succ a (bdsB_pos (by omega) (δ - 2))
      have h2y : a / bdsB lam (δ - 2) + 1 ≤ 2 * y (δ - 2) := by rw [← hy_top]; omega
      have hnat_a : a ≤ 2 * y (δ - 2) * bdsB lam (δ - 2) := by
        calc a ≤ bdsB lam (δ - 2) * (a / bdsB lam (δ - 2) + 1) := Nat.le_of_lt hlt_a
          _ ≤ bdsB lam (δ - 2) * (2 * y (δ - 2)) := Nat.mul_le_mul_left _ h2y
          _ = 2 * y (δ - 2) * bdsB lam (δ - 2) := by ring
      have hdiv_le : (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ)) ≤
          (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) := by
        rw [div_le_iff₀ h2b_pos]
        have haq : (a : ℚ) ≤ 2 * (y (δ - 2) : ℚ) * (bdsB lam (δ - 2) : ℚ) := by
          exact_mod_cast hnat_a
        calc (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ)
            ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) * (2 * (y (δ - 2) : ℚ) * (bdsB lam (δ - 2) : ℚ)) :=
              mul_le_mul_of_nonneg_left haq hc_nonneg
          _ = (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) * (2 * (bdsB lam (δ - 2) : ℚ)) := by
              ring
      have hmul_r := (bdsCAbs_mul_r_le hΔ (lam := lam) (by omega) (m := δ - 3) (by omega)).1
      have hsub31 : δ - 3 + 1 = δ - 2 := by omega
      rw [hsub31] at hmul_r
      have h2cf : 2 * bdsCAbs Δ lam (δ - 2) * y (δ - 2) ≤ bdsCAbs Δ lam (δ - 3) := by
        calc 2 * bdsCAbs Δ lam (δ - 2) * y (δ - 2)
            = bdsCAbs Δ lam (δ - 2) * (2 * y (δ - 2)) := by ring
          _ ≤ bdsCAbs Δ lam (δ - 2) * bdsR lam (δ - 2) := Nat.mul_le_mul_left _ hy_top_half
          _ = bdsR lam (δ - 2) * bdsCAbs Δ lam (δ - 2) := by ring
          _ ≤ bdsCAbs Δ lam (δ - 3) := hmul_r
      have hright : (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) ≤
          (bdsCAbs Δ lam (f - 1) : ℚ) - (bdsCAbs Δ lam f : ℚ) * (y f : ℚ) := by
        have hsubf : f - 1 = δ - 3 := by omega
        rw [hsubf, htop]
        have h2q : 2 * (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) ≤
            (bdsCAbs Δ lam (δ - 3) : ℚ) := by exact_mod_cast h2cf
        linarith
      have hleft : (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) ≤
          (bdsCAbs Δ lam f : ℚ) * (y f : ℚ) := by rw [htop]
      exact hdiv_le.trans ((le_min hleft hright).trans h9q)
    · have hf_lt : f < δ - 2 := by omega
      have ha_lt_top : a < bdsB lam (δ - 2) := ha_lt (hf_max hf_lt)
      have ha_le : (a : ℚ) ≤ 2 * (bdsB lam (δ - 2) : ℚ) := by
        have hnat : a ≤ 2 * bdsB lam (δ - 2) := by omega
        exact_mod_cast hnat
      have hc_le_div : (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ)) ≤
          (bdsCAbs Δ lam (δ - 2) : ℚ) := by
        calc (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ))
            ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) * (2 * (bdsB lam (δ - 2) : ℚ)) /
                (2 * (bdsB lam (δ - 2) : ℚ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hc_nonneg) h2b_pos.le
          _ = (bdsCAbs Δ lam (δ - 2) : ℚ) := by field_simp [hb_pos.ne']
      have hleft : (bdsCAbs Δ lam (δ - 2) : ℚ) ≤ (bdsCAbs Δ lam f : ℚ) * (y f : ℚ) := by
        have hc_f : bdsCAbs Δ lam (δ - 2) ≤ bdsCAbs Δ lam f :=
          bdsCAbs_antitone hΔ (by omega) (by omega) (by omega)
        have hfy_mul : bdsCAbs Δ lam f ≤ bdsCAbs Δ lam f * y f :=
          Nat.le_mul_of_pos_right _ hyf
        exact_mod_cast hc_f.trans hfy_mul
      have hright : (bdsCAbs Δ lam (δ - 2) : ℚ) ≤
          (bdsCAbs Δ lam (f - 1) : ℚ) - (bdsCAbs Δ lam f : ℚ) * (y f : ℚ) := by
        have hstep := bdsCAbs_step (Δ := Δ) (lam := lam) (m := f - 1) (by omega)
        have hf1_sub : f - 1 + 1 = f := by omega
        have hf2_sub : f - 1 + 2 = f + 1 := by omega
        rw [hf1_sub, hf2_sub] at hstep
        have hyf_le_r : y f ≤ bdsR lam f := hy f hef le_rfl
        have hmul_le : bdsCAbs Δ lam f * y f ≤ bdsR lam f * bdsCAbs Δ lam f := by
          nlinarith
        have hdiff_nat : bdsCAbs Δ lam (f + 1) ≤
            bdsCAbs Δ lam (f - 1) - bdsCAbs Δ lam f * y f := by omega
        have hc_f1 : bdsCAbs Δ lam (δ - 2) ≤ bdsCAbs Δ lam (f + 1) :=
          bdsCAbs_antitone hΔ (by omega) (by omega) (by omega)
        have hc_nat : bdsCAbs Δ lam (δ - 2) + bdsCAbs Δ lam f * y f ≤
            bdsCAbs Δ lam (f - 1) := by omega
        have hc_q : (bdsCAbs Δ lam (δ - 2) : ℚ) + (bdsCAbs Δ lam f : ℚ) * (y f : ℚ) ≤
            (bdsCAbs Δ lam (f - 1) : ℚ) := by exact_mod_cast hc_nat
        linarith
      exact hc_le_div.trans ((le_min hleft hright).trans h9q)

/-- **Inequality `(3)` (`bds22_ineq3_mod_dist_ge`, `[BDS22-E2,E3]`):**
For all `Δ ≥ 2`, `λ ≥ 3`, `2 ≤ δ ≤ Δ`, and `8 * a < λ ^ G(δ - 1)`,
`min ((a * p % q) / q) (1 - (a * p % q) / q) ≥ a / (8 * λ ^ (G(δ) - 1))`. -/
theorem bds22_ineq3_mod_dist_ge {Δ lam δ a : Nat} (hΔ : 2 ≤ Δ) (hlam : 3 ≤ lam)
    (hδ : 2 ≤ δ) (hδΔ : δ ≤ Δ) (ha : 8 * a < lam ^ bdsG (δ - 1)) :
    (a : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) ≤
      min ((((a * bdsP Δ lam) % bdsQ Δ lam : Nat) : ℚ) / (bdsQ Δ lam : ℚ))
        (1 - (((a * bdsP Δ lam) % bdsQ Δ lam : Nat) : ℚ) / (bdsQ Δ lam : ℚ)) := by
  have hq_pos : (0 : ℚ) < (bdsQ Δ lam : ℚ) := by
    exact_mod_cast (by have := bdsQ_pos (Δ := Δ) (by omega : 1 ≤ lam); omega : 0 < bdsQ Δ lam)
  by_cases hΔ2 : Δ = 2
  · subst hΔ2
    have hδ2 : δ = 2 := by omega
    subst hδ2
    have h1 : ¬ (2 : Nat) ≤ 1 := by omega
    simp only [bdsP, bdsQ, h1, ↓reduceIte]
    rw [bdsG_one, pow_one] at ha
    rw [bdsG_two]
    have h21 : (2 - 1 : Nat) = 1 := rfl
    rw [h21, pow_one]
    have hap_lt : a * lam < lam ^ 2 + 1 := by nlinarith
    rw [Nat.mod_eq_of_lt hap_lt]
    have h8lam : (0 : ℚ) < 8 * (lam : ℚ) := by positivity
    have hlq : (0 : ℚ) < ((lam ^ 2 + 1 : Nat) : ℚ) := by positivity
    have hleft : (a : ℚ) / (8 * (lam : ℚ)) ≤
        ((a * lam : Nat) : ℚ) / ((lam ^ 2 + 1 : Nat) : ℚ) := by
      rw [div_le_div_iff₀ h8lam hlq]
      have hnat : a * (lam ^ 2 + 1) ≤ a * lam * (8 * lam) := by
        calc a * (lam ^ 2 + 1) ≤ a * (8 * lam ^ 2) := Nat.mul_le_mul_left a (by nlinarith)
          _ = a * lam * (8 * lam) := by ring
      exact_mod_cast hnat
    have hright : (a : ℚ) / (8 * (lam : ℚ)) ≤
        1 - ((a * lam : Nat) : ℚ) / ((lam ^ 2 + 1 : Nat) : ℚ) := by
      rw [one_sub_div hlq.ne', div_le_div_iff₀ h8lam hlq]
      have hmid : a * lam ≤ lam ^ 2 + 1 - a * lam := by
        have : 2 * (a * lam) ≤ lam ^ 2 + 1 := by nlinarith
        omega
      have hnat : a * (lam ^ 2 + 1) ≤ (lam ^ 2 + 1 - a * lam) * (8 * lam) := by
        calc a * (lam ^ 2 + 1) ≤ a * lam * (8 * lam) := by
              calc a * (lam ^ 2 + 1) ≤ a * (8 * lam ^ 2) := Nat.mul_le_mul_left a (by nlinarith)
                _ = a * lam * (8 * lam) := by ring
          _ ≤ (lam ^ 2 + 1 - a * lam) * (8 * lam) := Nat.mul_le_mul_right _ hmid
      have hle_ap : a * lam ≤ lam ^ 2 + 1 := Nat.le_of_lt hap_lt
      have hsub : ((lam ^ 2 + 1 : Nat) : ℚ) - ((a * lam : Nat) : ℚ) =
          ((lam ^ 2 + 1 - a * lam : Nat) : ℚ) := by
        rw [← Nat.cast_sub hle_ap]
      rw [hsub]
      exact_mod_cast hnat
    exact le_min hleft hright
  · have hΔ3 : 3 ≤ Δ := by omega
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_mul, Nat.zero_mod, Nat.cast_zero, zero_div, sub_zero]
      exact le_min le_rfl (by norm_num)
    · have ha_pos : 1 ≤ a := by omega
      let y : Nat → Nat := bdsBaseBDigit Δ lam a
      have hy_sum := bdsBaseB_sum_eq (Δ := Δ) (by omega) lam a
      have hy_zero := bdsBaseBDigit_eq_zero (Δ := Δ) hlam hδ ha
      have hy_half := bdsBaseBDigit_top_le_half_r (Δ := Δ) hlam hδ hδΔ ha
      have hy_le : ∀ m, m < Δ - 1 → y m ≤ bdsR lam m := by
        intro m hm
        by_cases hlt : m < δ - 2
        · exact bdsBaseBDigit_lt_top_le_r (by omega) (by omega)
        · by_cases heq : m = δ - 2
          · subst heq; exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hy_half
          · have hge : δ - 1 ≤ m := by omega
            rw [show y m = 0 from hy_zero m hge]
            exact Nat.zero_le _
      have hb_top := (bds22_lemma17_b_bounds hlam (δ - 1)).1
      have ha_lt_b : a < bdsB lam (δ - 1) := by
        have hq : (a : ℚ) < (bdsB lam (δ - 1) : ℚ) := by
          have haq : 8 * (a : ℚ) < (lam : ℚ) ^ bdsG (δ - 1) := by exact_mod_cast ha
          linarith
        exact_mod_cast hq
      have hrem_eq : bdsBaseBRem Δ lam a (δ - 1) = a :=
        (bdsBaseB_eq_zero_of_lt (Δ := Δ) (by omega) ha_lt_b (δ - 1) le_rfl).1
      have hy_top : y (δ - 2) = a / bdsB lam (δ - 2) := by
        dsimp only [y]
        rw [bdsBaseBDigit, ite_eq_right (by omega), show δ - 2 + 1 = δ - 1 by omega, hrem_eq]
      have ha_lt_quot : y (δ - 2) = 0 → a < bdsB lam (δ - 2) := by
        intro hz
        rw [hy_top, Nat.div_eq_zero_iff] at hz
        rcases hz with h0 | hlt
        · exact absurd h0 (Nat.ne_of_gt (bdsB_pos (by omega) (δ - 2)))
        · exact hlt
      let nz : Finset Nat := (Finset.range (δ - 1)).filter (fun m => 1 ≤ y m)
      have hnz : nz.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hzero : ∀ m ∈ Finset.range (Δ - 1), y m = 0 := by
          intro m hm
          rw [Finset.mem_range] at hm
          by_cases hmd : m < δ - 1
          · by_contra hnz_m
            have hmem : m ∈ nz :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmd, by omega⟩
            rw [hne] at hmem
            exact Finset.notMem_empty m hmem
          · exact hy_zero m (by omega)
        have hsum0 : ∑ m ∈ Finset.range (Δ - 1), bdsB lam m * y m = 0 :=
          Finset.sum_eq_zero fun m hm => by rw [hzero m hm, mul_zero]
        change ∑ m ∈ Finset.range (Δ - 1), bdsB lam m * bdsBaseBDigit Δ lam a m = 0 at hsum0
        omega
      let e := nz.min' hnz
      let f := nz.max' hnz
      have he_mem : e ∈ nz := Finset.min'_mem nz hnz
      have hf_mem : f ∈ nz := Finset.max'_mem nz hnz
      have hef : e ≤ f := Finset.min'_le nz f hf_mem
      have hf_le : f ≤ δ - 2 := by
        have := (Finset.mem_filter.mp hf_mem).1
        rw [Finset.mem_range] at this
        omega
      have hye : 1 ≤ y e := (Finset.mem_filter.mp he_mem).2
      have hyf : 1 ≤ y f := (Finset.mem_filter.mp hf_mem).2
      have hf_max : f < δ - 2 → y (δ - 2) = 0 := by
        intro hflt
        by_contra hy0
        have hmem : δ - 2 ∈ nz :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have hle := Finset.le_max' nz (δ - 2) hmem
        omega
      have hy_icc_eq :
          ∑ m ∈ Finset.range (Δ - 1), bdsC Δ lam m * (y m : ℤ) =
            ∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ) := by
        symm
        refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
        · rw [Finset.mem_Icc] at hm
          rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at hnot
          have hy0 : y m = 0 := by
            by_cases hlt_d : m < δ - 1
            · by_contra hne0
              have hmem : m ∈ nz :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_d, by omega⟩
              have h1 := Finset.min'_le nz m hmem
              have h2 := Finset.le_max' nz m hmem
              exact hnot ⟨h1, h2⟩
            · exact hy_zero m (by omega)
          rw [hy0]; simp
      let S : ℤ := ∑ m ∈ Finset.Icc e f, bdsC Δ lam m * (y m : ℤ)
      have hsum_mod :
          ∀ s : Finset Nat, (∀ m ∈ s, m ≤ Δ - 2) →
            (∑ m ∈ s, ((bdsP Δ lam : ℤ) * (bdsB lam m : ℤ)) * (y m : ℤ)) ≡
              (∑ m ∈ s, bdsC Δ lam m * (y m : ℤ)) [ZMOD (bdsQ Δ lam : ℤ)] := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [Int.ModEq.refl]
        | @insert m s hms ih =>
            rw [Finset.sum_insert hms, Finset.sum_insert hms]
            have hm_le : m ≤ Δ - 2 := hs m (Finset.mem_insert_self m s)
            have hm_eq := bds_p_mul_b_modEq_c hΔ3 (by omega : 1 ≤ lam) m hm_le
            exact (hm_eq.mul_right (y m : ℤ)).add
              (ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)))
      have hmod : ((a * bdsP Δ lam : Nat) : ℤ) ≡ S [ZMOD (bdsQ Δ lam : ℤ)] := by
        calc ((a * bdsP Δ lam : Nat) : ℤ)
            = (bdsP Δ lam : ℤ) * (a : ℤ) := by push_cast; ring
          _ = (bdsP Δ lam : ℤ) * ∑ m ∈ Finset.range (Δ - 1),
                (bdsB lam m : ℤ) * (y m : ℤ) := by
              congr 1; exact_mod_cast hy_sum.symm
          _ = ∑ m ∈ Finset.range (Δ - 1),
                ((bdsP Δ lam : ℤ) * (bdsB lam m : ℤ)) * (y m : ℤ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
          _ ≡ ∑ m ∈ Finset.range (Δ - 1), bdsC Δ lam m * (y m : ℤ)
                [ZMOD (bdsQ Δ lam : ℤ)] := by
              exact hsum_mod (Finset.range (Δ - 1)) fun m hm => by
                rw [Finset.mem_range] at hm; omega
          _ = S := by rw [hy_icc_eq]
      have h8 := bds22_claim8_abs_sum_lt hΔ3 hlam y hy_le
      rw [hy_icc_eq] at h8
      have hS_lt_q : |S| < (bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ) := h8
      have hc0_pos : (1 : ℤ) ≤ (bdsCAbs Δ lam 0 : ℤ) := by
        exact_mod_cast bdsCAbs_pos (Δ := Δ) (by omega) 0
      have hS_abs_lt : |S| < (bdsQ Δ lam : ℤ) := by omega
      let rem : Nat := (a * bdsP Δ lam) % bdsQ Δ lam
      have hrem_mod : (rem : ℤ) ≡ S [ZMOD (bdsQ Δ lam : ℤ)] := by
        have hrem_def : ((a * bdsP Δ lam : Nat) : ℤ) ≡ (rem : ℤ) [ZMOD (bdsQ Δ lam : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have hdiv_z :
              (bdsQ Δ lam : ℤ) * ((a * bdsP Δ lam / bdsQ Δ lam : Nat) : ℤ) + (rem : ℤ) =
                ((a * bdsP Δ lam : Nat) : ℤ) := by
            exact_mod_cast Nat.div_add_mod (a * bdsP Δ lam) (bdsQ Δ lam)
          refine ⟨-((a * bdsP Δ lam / bdsQ Δ lam : Nat) : ℤ), ?_⟩
          linarith
        exact hrem_def.symm.trans hmod
      have hrem_lt : rem < bdsQ Δ lam :=
        Nat.mod_lt _ (by have := bdsQ_pos (Δ := Δ) (by omega : 1 ≤ lam); omega)
      have hmin_eq : min (rem : ℤ) ((bdsQ Δ lam : ℤ) - (rem : ℤ)) =
          min |S| ((bdsQ Δ lam : ℤ) - |S|) := by
        rw [Int.modEq_iff_dvd] at hrem_mod
        rcases hrem_mod with ⟨k, hk⟩
        have hq_pos_z : (0 : ℤ) < (bdsQ Δ lam : ℤ) := by
          exact_mod_cast (by have := bdsQ_pos (Δ := Δ) (by omega : 1 ≤ lam); omega : 0 < bdsQ Δ lam)
        have hr0_z : 0 ≤ (rem : ℤ) := Nat.cast_nonneg _
        have hrl_z : (rem : ℤ) < (bdsQ Δ lam : ℤ) := by exact_mod_cast hrem_lt
        by_cases hS_nonneg : 0 ≤ S
        · have hS_lt : S < (bdsQ Δ lam : ℤ) := by
            rw [abs_of_nonneg hS_nonneg] at hS_abs_lt; exact hS_abs_lt
          have hqk_gt : -(bdsQ Δ lam : ℤ) < (bdsQ Δ lam : ℤ) * k := by linarith
          have hqk_lt : (bdsQ Δ lam : ℤ) * k < (bdsQ Δ lam : ℤ) := by linarith
          have hk0 : k = 0 := by
            by_contra hne
            rcases Int.lt_or_lt_of_ne hne with hlt | hgt
            · have : (bdsQ Δ lam : ℤ) * k ≤ (bdsQ Δ lam : ℤ) * (-1) :=
                Int.mul_le_mul_of_nonneg_left (by omega) hq_pos_z.le
              linarith
            · have : (bdsQ Δ lam : ℤ) * 1 ≤ (bdsQ Δ lam : ℤ) * k :=
                Int.mul_le_mul_of_nonneg_left (by omega) hq_pos_z.le
              linarith
          subst hk0
          have hrem_eq : (rem : ℤ) = S := by linarith
          rw [hrem_eq, abs_of_nonneg hS_nonneg]
        · have hS_neg : S < 0 := by omega
          have hS_gt : -(bdsQ Δ lam : ℤ) < S := by
            rw [abs_of_neg hS_neg] at hS_abs_lt; omega
          have hqk_gt : -2 * (bdsQ Δ lam : ℤ) < (bdsQ Δ lam : ℤ) * k := by linarith
          have hqk_lt : (bdsQ Δ lam : ℤ) * k < 0 := by linarith
          have hk1 : k = -1 := by
            by_contra hne
            rcases Int.lt_or_lt_of_ne hne with hlt | hgt
            · have : (bdsQ Δ lam : ℤ) * k ≤ (bdsQ Δ lam : ℤ) * (-2) :=
                Int.mul_le_mul_of_nonneg_left (by omega) hq_pos_z.le
              linarith
            · have : (bdsQ Δ lam : ℤ) * 0 ≤ (bdsQ Δ lam : ℤ) * k :=
                Int.mul_le_mul_of_nonneg_left (by omega) hq_pos_z.le
              linarith
          subst hk1
          have hrem_eq : (rem : ℤ) = (bdsQ Δ lam : ℤ) + S := by linarith
          rw [hrem_eq, abs_of_neg hS_neg]
          have hsub : (bdsQ Δ lam : ℤ) - ((bdsQ Δ lam : ℤ) + S) = -S := by ring
          have hadd : (bdsQ Δ lam : ℤ) + S = (bdsQ Δ lam : ℤ) - -S := by ring
          rw [hsub, hadd, min_comm]
      have h10 := bds22_claim10_min_ge hΔ3 hlam hδ hδΔ hef hf_le y hy_top hy_half hye hyf
        (fun m _ _ => hy_le m (by omega)) hf_max ha_lt_quot
      have hq_sub_ge :
          (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ)) ≤
            ((bdsQ Δ lam : ℤ) - |S| : ℚ) := by
        have hb_pos : (0 : ℚ) < (bdsB lam (δ - 2) : ℚ) := by
          exact_mod_cast bdsB_pos (by omega) (δ - 2)
        have hc_nn : (0 : ℚ) ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) := by positivity
        by_cases hδ2 : δ = 2
        · subst hδ2
          have he0 : e = 0 := by omega
          have hf0 : f = 0 := by omega
          have hS_eq : |S| = (bdsCAbs Δ lam 0 : ℤ) * (y 0 : ℤ) := by
            dsimp only [S]
            rw [he0, hf0, Finset.Icc_self, Finset.sum_singleton, abs_mul, bdsC_abs,
              abs_of_nonneg (Nat.cast_nonneg _)]
          have hq_expr : (bdsQ Δ lam : ℤ) - (bdsCAbs Δ lam 0 : ℤ) * (y 0 : ℤ) ≥
              (bdsCAbs Δ lam 0 : ℤ) * (y 0 : ℤ) := by
            have hqsub := bdsQ_sub_bdsP_eq hΔ3 (by omega : 1 ≤ lam)
            have h1 : ¬ Δ ≤ 1 := by omega
            have h2 : Δ ≠ 2 := by omega
            have hp : (bdsP Δ lam : ℤ) = (bdsCAbs Δ lam 0 : ℤ) := by simp [bdsP, h1, h2]
            have hc0_eq : bdsC Δ lam 0 = (bdsCAbs Δ lam 0 : ℤ) := by simp [bdsC]
            have hc1_neg := bdsC_odd_neg (Δ := Δ) (lam := lam) (by omega) (m := 1) (by decide)
            have hy0_half : 2 * (y 0 : ℤ) ≤ (bdsR lam 0 : ℤ) := by exact_mod_cast hy_half
            have hmul : (bdsCAbs Δ lam 0 : ℤ) * (2 * (y 0 : ℤ)) ≤
                (bdsCAbs Δ lam 0 : ℤ) * (bdsR lam 0 : ℤ) := by nlinarith
            rw [hp, hc0_eq] at hqsub
            linarith
          have hlt_a : a < bdsB lam 0 * (a / bdsB lam 0 + 1) :=
            Nat.lt_mul_div_succ a (bdsB_pos (by omega) 0)
          have hy0_eq : y 0 = a / bdsB lam 0 := by simpa using hy_top
          have hy0_pos : 1 ≤ y 0 := by rwa [← he0]
          have h2y : a / bdsB lam 0 + 1 ≤ 2 * y 0 := by omega
          have hnat_a : a ≤ 2 * y 0 * bdsB lam 0 := by
            calc a ≤ bdsB lam 0 * (a / bdsB lam 0 + 1) := Nat.le_of_lt hlt_a
              _ ≤ bdsB lam 0 * (2 * y 0) := Nat.mul_le_mul_left _ h2y
              _ = 2 * y 0 * bdsB lam 0 := by ring
          have haq : (a : ℚ) ≤ 2 * (y 0 : ℚ) * (bdsB lam 0 : ℚ) := by exact_mod_cast hnat_a
          have h2b_pos : (0 : ℚ) < 2 * (bdsB lam 0 : ℚ) := by linarith
          have hdiv_le : (bdsCAbs Δ lam 0 : ℚ) * (a : ℚ) / (2 * (bdsB lam 0 : ℚ)) ≤
              (bdsCAbs Δ lam 0 : ℚ) * (y 0 : ℚ) := by
            rw [div_le_iff₀ h2b_pos]
            calc (bdsCAbs Δ lam 0 : ℚ) * (a : ℚ)
                ≤ (bdsCAbs Δ lam 0 : ℚ) * (2 * (y 0 : ℚ) * (bdsB lam 0 : ℚ)) :=
                  mul_le_mul_of_nonneg_left haq hc_nn
              _ = (bdsCAbs Δ lam 0 : ℚ) * (y 0 : ℚ) * (2 * (bdsB lam 0 : ℚ)) := by ring
          have hq_expr_q : (bdsCAbs Δ lam 0 : ℚ) * (y 0 : ℚ) ≤
              ((bdsQ Δ lam : ℤ) - |S| : ℚ) := by
            rw [hS_eq]; exact_mod_cast hq_expr
          simpa using hdiv_le.trans hq_expr_q
        · have hδ3 : 3 ≤ δ := by omega
          have hq_c0 : (bdsCAbs Δ lam 0 : ℚ) ≤ ((bdsQ Δ lam : ℤ) - |S| : ℚ) := by
            exact_mod_cast (by omega : (bdsCAbs Δ lam 0 : ℤ) ≤ (bdsQ Δ lam : ℤ) - |S|)
          have hle_c0 :
              (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ)) ≤
                (bdsCAbs Δ lam 0 : ℚ) := by
            by_cases hy0 : y (δ - 2) = 0
            · have ha_lt_top : a < bdsB lam (δ - 2) := ha_lt_quot hy0
              have ha_le : (a : ℚ) ≤ 2 * (bdsB lam (δ - 2) : ℚ) := by
                exact_mod_cast (by omega : a ≤ 2 * bdsB lam (δ - 2))
              have h2b_pos : (0 : ℚ) < 2 * (bdsB lam (δ - 2) : ℚ) := by linarith
              calc (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ))
                  ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) * (2 * (bdsB lam (δ - 2) : ℚ)) /
                      (2 * (bdsB lam (δ - 2) : ℚ)) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hc_nn) h2b_pos.le
                _ = (bdsCAbs Δ lam (δ - 2) : ℚ) := by field_simp [hb_pos.ne']
                _ ≤ (bdsCAbs Δ lam 0 : ℚ) := by
                    exact_mod_cast bdsCAbs_antitone hΔ3 (by omega) (Nat.zero_le _) (by omega)
            · have hlt_a : a < bdsB lam (δ - 2) * (a / bdsB lam (δ - 2) + 1) :=
                Nat.lt_mul_div_succ a (bdsB_pos (by omega) (δ - 2))
              have h2y : a / bdsB lam (δ - 2) + 1 ≤ 2 * y (δ - 2) := by rw [← hy_top]; omega
              have hnat_a : a ≤ 2 * y (δ - 2) * bdsB lam (δ - 2) := by
                calc a ≤ bdsB lam (δ - 2) * (a / bdsB lam (δ - 2) + 1) := Nat.le_of_lt hlt_a
                  _ ≤ bdsB lam (δ - 2) * (2 * y (δ - 2)) := Nat.mul_le_mul_left _ h2y
                  _ = 2 * y (δ - 2) * bdsB lam (δ - 2) := by ring
              have h2b_pos : (0 : ℚ) < 2 * (bdsB lam (δ - 2) : ℚ) := by linarith
              have haq : (a : ℚ) ≤ 2 * (y (δ - 2) : ℚ) * (bdsB lam (δ - 2) : ℚ) := by
                exact_mod_cast hnat_a
              have hdiv_le : (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) /
                  (2 * (bdsB lam (δ - 2) : ℚ)) ≤
                  (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) := by
                rw [div_le_iff₀ h2b_pos]
                calc (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ)
                    ≤ (bdsCAbs Δ lam (δ - 2) : ℚ) *
                        (2 * (y (δ - 2) : ℚ) * (bdsB lam (δ - 2) : ℚ)) :=
                      mul_le_mul_of_nonneg_left haq hc_nn
                  _ = (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) *
                        (2 * (bdsB lam (δ - 2) : ℚ)) := by ring
              have hmul_r :=
                (bdsCAbs_mul_r_le hΔ3 (lam := lam) (by omega) (m := δ - 3) (by omega)).1
              have hsub31 : δ - 3 + 1 = δ - 2 := by omega
              rw [hsub31] at hmul_r
              have hcy_le : bdsCAbs Δ lam (δ - 2) * y (δ - 2) ≤ bdsCAbs Δ lam (δ - 3) := by
                have hy_le_r : y (δ - 2) ≤ bdsR lam (δ - 2) := by
                  change bdsBaseBDigit Δ lam a (δ - 2) ≤ bdsR lam (δ - 2)
                  omega
                calc bdsCAbs Δ lam (δ - 2) * y (δ - 2)
                    ≤ bdsCAbs Δ lam (δ - 2) * bdsR lam (δ - 2) :=
                      Nat.mul_le_mul_left _ hy_le_r
                  _ = bdsR lam (δ - 2) * bdsCAbs Δ lam (δ - 2) := by ring
                  _ ≤ bdsCAbs Δ lam (δ - 3) := hmul_r
              have hc3_c0 : bdsCAbs Δ lam (δ - 3) ≤ bdsCAbs Δ lam 0 :=
                bdsCAbs_antitone hΔ3 (by omega) (Nat.zero_le _) (by omega)
              have hcy_c0 : (bdsCAbs Δ lam (δ - 2) : ℚ) * (y (δ - 2) : ℚ) ≤
                  (bdsCAbs Δ lam 0 : ℚ) := by exact_mod_cast hcy_le.trans hc3_c0
              exact hdiv_le.trans hcy_c0
          exact hle_c0.trans hq_c0
      have hmin_ge :
          (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ)) ≤
            min ((rem : ℚ)) ((bdsQ Δ lam : ℚ) - (rem : ℚ)) := by
        have hmin_q : min (rem : ℚ) ((bdsQ Δ lam : ℚ) - (rem : ℚ)) =
            min (|S| : ℚ) (((bdsQ Δ lam : ℤ) - |S| : ℤ) : ℚ) := by
          have := congrArg (fun x : ℤ => (x : ℚ)) hmin_eq
          push_cast at this
          simpa using this
        rw [hmin_q]
        push_cast at hq_sub_ge ⊢
        exact le_min (by simpa [S] using h10) hq_sub_ge
      have hmin_div :
          (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ)) ≤
            min ((rem : ℚ) / (bdsQ Δ lam : ℚ)) (1 - (rem : ℚ) / (bdsQ Δ lam : ℚ)) := by
        have hleft_div :
            (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ)) ≤
              (rem : ℚ) / (bdsQ Δ lam : ℚ) := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right (hmin_ge.trans (min_le_left _ _)) hq_pos.le
        have hright_div :
            (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) / (2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ)) ≤
              1 - (rem : ℚ) / (bdsQ Δ lam : ℚ) := by
          rw [one_sub_div hq_pos.ne', ← div_div]
          exact div_le_div_of_nonneg_right (hmin_ge.trans (min_le_right _ _)) hq_pos.le
        exact le_min hleft_div hright_div
      have hc_lb := (bds22_lemma17_c_bounds hΔ3 hlam (δ - 2) (by omega)).1
      have hb_ub := (bds22_lemma17_b_bounds hlam (δ - 2)).2
      have hq_ub := bdsQ_le_two_pow_G hΔ3 hlam
      have heq_sub1 : δ - 2 + 1 = δ - 1 := by omega
      rw [heq_sub1] at hc_lb
      have hlam_pos : (0 : ℚ) < (lam : ℚ) := by positivity
      have hpow_g : (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (δ - 1)) * (lam : ℚ) ^ bdsG (δ - 1) =
          (lam : ℚ) ^ bdsG (Δ - 1) := by
        rw [← pow_add]; congr 1
        have := bdsG_mono (show δ - 1 ≤ Δ - 1 by omega)
        omega
      have hpow_sum : (lam : ℚ) ^ bdsG (δ - 1) * (lam : ℚ) ^ bdsG (δ - 2) =
          (lam : ℚ) ^ (bdsG δ - 1) := by
        rw [← pow_add]; congr 1
        have hrec := bdsG_add_two (δ - 2)
        have h1 : δ - 2 + 2 = δ := by omega
        have h2 : δ - 2 + 1 = δ - 1 := by omega
        rw [h1, h2] at hrec
        omega
      have hfin : (a : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) ≤
          (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) /
            (2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ)) := by
        have hb_ub_q : (bdsB lam (δ - 2) : ℚ) ≤ (lam : ℚ) ^ bdsG (δ - 2) := by
          exact_mod_cast hb_ub
        have hq_ub_q : (bdsQ Δ lam : ℚ) ≤ 2 * (lam : ℚ) ^ bdsG (Δ - 1) := by
          exact_mod_cast hq_ub
        have hden_le : 2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ) ≤
            4 * (lam : ℚ) ^ bdsG (δ - 2) * (lam : ℚ) ^ bdsG (Δ - 1) := by
          have := mul_le_mul hb_ub_q hq_ub_q (by positivity) (by positivity)
          linarith
        have hden_pos : (0 : ℚ) < 2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ) := by
          have := bdsB_pos (by omega : 1 ≤ lam) (δ - 2)
          positivity
        have hnum_le : (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (δ - 1)) / 2 * (a : ℚ) ≤
            (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) :=
          mul_le_mul_of_nonneg_right hc_lb (Nat.cast_nonneg _)
        have hstep1 :
            ((lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (δ - 1)) / 2 * (a : ℚ)) /
              (4 * (lam : ℚ) ^ bdsG (δ - 2) * (lam : ℚ) ^ bdsG (Δ - 1)) ≤
              (bdsCAbs Δ lam (δ - 2) : ℚ) * (a : ℚ) /
                (2 * (bdsB lam (δ - 2) : ℚ) * (bdsQ Δ lam : ℚ)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_le
        have hid : ((lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (δ - 1)) / 2 * (a : ℚ)) /
            (4 * (lam : ℚ) ^ bdsG (δ - 2) * (lam : ℚ) ^ bdsG (Δ - 1)) =
            (a : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) := by
          rw [← hpow_sum, ← hpow_g]
          have hp1 : (lam : ℚ) ^ (bdsG (Δ - 1) - bdsG (δ - 1)) ≠ 0 := by positivity
          have hp2 : (lam : ℚ) ^ bdsG (δ - 1) ≠ 0 := by positivity
          have hp3 : (lam : ℚ) ^ bdsG (δ - 2) ≠ 0 := by positivity
          field_simp [hp1, hp2, hp3]
          ring
        linarith
      exact hfin.trans hmin_div

/-- **Witness for `[BDS22-E3]`:** At `Δ = 4, lam = 3, y = [0, 1, 0]`, `∑ c_m y_m = -9 < 0`,
demonstrating that signed sums in `(7)`/`Claim 8`/`Claim 9` can be strictly negative. -/
theorem bds22_erratum_e3_neg_sum_witness :
    ∑ m ∈ Finset.range 3, bdsC 4 3 m * (([0, 1, 0][m]?.getD 0 : Nat) : ℤ) = -9 := by
  decide

/-! ## Section 4: Pure List, Finset, Base-4, & Greedy Prefix-Sum Helpers -/

/-- Disjointness from a folded `Finset` union given pairwise disjointness with head. -/
theorem disjoint_foldr_proj {ι α : Type*} [DecidableEq ι] (f : α → Finset ι)
    (A : Finset ι) (ls : List α) (h : ∀ x ∈ ls, Disjoint A (f x)) :
    Disjoint A (ls.foldr (fun x acc => f x ∪ acc) ∅) := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨h x (by simp), ih fun y hy => h y (by simp [hy])⟩

/-- Cardinality of a pairwise-disjoint folded `Finset` union equals the sum of piece sizes. -/
theorem card_foldr_union_eq_sum_map {ι α : Type*} [DecidableEq ι] (f : α → Finset ι) :
    ∀ (ls : List α), ls.Pairwise (fun a b => Disjoint (f a) (f b)) →
      (ls.foldr (fun j acc => f j ∪ acc) ∅).card = (ls.map fun j => (f j).card).sum
  | [], _ => by simp
  | a :: tl, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_a, hpw_tl⟩
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint (disjoint_foldr_proj f (f a) tl hdisj_a),
        card_foldr_union_eq_sum_map f tl hpw_tl]

/-- Pairwise-disjoint nonempty subsets of `S` have count at most `S.card`. -/
theorem list_disjoint_length_le_card {α : Type*} [DecidableEq α] :
    ∀ (ls : List (Finset α)) (S : Finset α),
      (∀ T ∈ ls, T.Nonempty ∧ T ⊆ S) → ls.Pairwise Disjoint → ls.length ≤ S.card
  | [], _, _, _ => Nat.zero_le _
  | T :: ts, S, hsub, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw_tl⟩
      have hT := hsub T List.mem_cons_self
      have htl : ∀ U ∈ ts, U.Nonempty ∧ U ⊆ S \ T := fun U hU =>
        ⟨(hsub U (List.mem_cons_of_mem _ hU)).1,
          Finset.subset_sdiff.mpr ⟨(hsub U (List.mem_cons_of_mem _ hU)).2, (hdisj U hU).symm⟩⟩
      have ih := list_disjoint_length_le_card ts (S \ T) htl hpw_tl
      have hcard : T.card + (S \ T).card = S.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hT.2]
      have hpos := hT.1.card_pos
      simp only [List.length_cons]
      omega

/-- Filtering preserves `List.Pairwise`. -/
theorem pairwise_filter {α : Type*} {R : α → α → Prop} (pred : α → Bool) :
    ∀ {ls : List α}, ls.Pairwise R → (ls.filter pred).Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: as, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨ha, htl⟩
      have ih := pairwise_filter pred htl
      by_cases hp : pred a = true
      · rw [List.filter_cons_of_pos hp]
        exact List.pairwise_cons.mpr ⟨fun x hx => ha x (List.mem_filter.mp hx).1, ih⟩
      · rw [List.filter_cons_of_neg hp]
        exact ih

/-- Sum of `f` over a filtered list is at most the sum over the full list. -/
theorem list_filter_map_sum_le {α : Type*} (pred : α → Bool) (f : α → Nat) :
    ∀ (ls : List α), ((ls.filter pred).map f).sum ≤ (ls.map f).sum
  | [] => by simp
  | a :: as => by
      have ih := list_filter_map_sum_le pred f as
      by_cases hp : pred a = true
      · rw [List.filter_cons_of_pos hp]; simp only [List.map_cons, List.sum_cons]; omega
      · rw [List.filter_cons_of_neg hp]; simp only [List.map_cons, List.sum_cons]; omega

/-- Lift `List.Forall₂` membership from left to right. -/
theorem forall₂_mem_right {α β : Type*} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ P as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hP⟩ := ih ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

/-- `List.Forall₂` pointwise equality implies equal mapped sums. -/
theorem forall₂_map_sum {α β M : Type*} [AddCommMonoid M]
    {g : α → M} {h : β → M} {as : List α} {bs : List β}
    (hf : List.Forall₂ (fun a b => g a = h b) as bs) :
    (as.map g).sum = (bs.map h).sum := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => simp [hab, ih]

/-- `List.Forall₂` pointwise equality implies equal mapped products. -/
theorem forall₂_map_prod {α β M : Type*} [CommMonoid M]
    {g : α → M} {h : β → M} {as : List α} {bs : List β}
    (hf : List.Forall₂ (fun a b => g a = h b) as bs) :
    (as.map g).prod = (bs.map h).prod := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => simp [hab, ih]

/-- `List.Forall₂` equal-set correspondence preserves pairwise disjointness. -/
theorem forall₂_pairwise {α β γ : Type*} {wa : α → Finset γ} {wb : β → Finset γ}
    {as : List α} {bs : List β} (hf : List.Forall₂ (fun a b => wa a = wb b) as bs)
    (hpw : bs.Pairwise (fun b₁ b₂ => Disjoint (wb b₁) (wb b₂))) :
    as.Pairwise (fun a₁ a₂ => Disjoint (wa a₁) (wa a₂)) := by
  induction hf with
  | nil => exact List.Pairwise.nil
  | @cons a b as bs hab htl ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
      refine List.pairwise_cons.mpr ⟨fun a' ha' => ?_, ih htail⟩
      obtain ⟨b', hb', hb'eq⟩ := forall₂_mem_right htl ha'
      rw [hab, hb'eq]
      exact hhead b' hb'

/-- `List.Forall₂` equal-set correspondence preserves folded union. -/
theorem forall₂_foldr_union {α β γ : Type*} [DecidableEq γ]
    {wa : α → Finset γ} {wb : β → Finset γ}
    {as : List α} {bs : List β} (hf : List.Forall₂ (fun a b => wa a = wb b) as bs) :
    as.foldr (fun a acc => wa a ∪ acc) ∅ = bs.foldr (fun b acc => wb b ∪ acc) ∅ := by
  induction hf with
  | nil => rfl
  | cons hab _ ih => simp only [List.foldr_cons, hab, ih]

/-- `Finset.sum` expressed via `s.toList`. -/
theorem finset_sum_toList {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = s.sum f := by
  calc (s.toList.map f).sum
      = (↑(s.toList.map f) : Multiset M).sum := by simp
    _ = ((↑s.toList : Multiset α).map f).sum := by simp
    _ = (s.1.map f).sum := by rw [s.coe_toList]
    _ = s.sum f := rfl

/-- `Finset.prod` expressed via `s.toList`. -/
theorem finset_prod_toList {α M : Type*} [CommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).prod = s.prod f := by
  calc (s.toList.map f).prod
      = (↑(s.toList.map f) : Multiset M).prod := by simp
    _ = ((↑s.toList : Multiset α).map f).prod := by simp
    _ = (s.1.map f).prod := by rw [s.coe_toList]
    _ = s.prod f := rfl

/-- Triangle inequality for the `natAbs` of a `Finset` integer sum. -/
theorem finset_abs_sum_le_sum_abs {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
      rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Weighted sum inequality along a list. -/
theorem sum_map_le_mul_sum_map {α : Type*} (f g : α → Nat) (c : Nat) :
    ∀ (ls : List α), (∀ x ∈ ls, f x ≤ c * g x) → (ls.map f).sum ≤ c * (ls.map g).sum
  | [], _ => by simp
  | a :: tl, h => by
      have ha := h a (by simp)
      have htl := sum_map_le_mul_sum_map f g c tl (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons]; nlinarith

/-- Scalar multiplication distributes over `(ls.map f).sum`. -/
theorem list_map_mul_sum {α : Type*} (c : Nat) (f : α → Nat) :
    ∀ (ls : List α), (ls.map fun x => c * f x).sum = c * (ls.map f).sum
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.sum_cons, list_map_mul_sum c f tl]; ring

/-- Cast `max (1 : ℚ) (a : ℚ) ≤ x` to `((max 1 a : Nat) : ℚ) ≤ x`. -/
theorem cast_max_one_le {a : Nat} {x : ℚ} (h : max (1 : ℚ) (a : ℚ) ≤ x) :
    ((max 1 a : Nat) : ℚ) ≤ x := by
  by_cases ha : a = 0
  · subst ha; simpa using h
  · rw [max_eq_right (Nat.pos_of_ne_zero ha)]
    exact (le_max_right 1 (a : ℚ)).trans h

/-- Modular distance lower bound for `K * q - m` with `m < q`. -/
theorem int_mul_sub_nat_abs_ge_mod_min (K : ℤ) {m q : Nat} (hm : m < q) :
    min m (q - m) ≤ (K * (q : ℤ) - (m : ℤ)).natAbs := by
  by_cases hK : K ≤ 0
  · have hmul : K * (q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK (by positivity)
    have hmin : min m (q - m) ≤ m := min_le_left _ _
    omega
  · have hmul : (q : ℤ) ≤ K * (q : ℤ) := by nlinarith
    have hmin : min m (q - m) ≤ q - m := min_le_right _ _
    omega

/-- Convert `(1/2)^E ≤ S * (1/2)^M` over `ℚ` to `2^M ≤ S * 2^E` over `Nat`. -/
theorem cancel_half_pow_nat (M S E : Nat)
    (hq : (1 / 2 : ℚ) ^ E ≤ (S : ℚ) * (1 / 2 : ℚ) ^ M) :
    2 ^ M ≤ S * 2 ^ E := by
  have h1 : (1 / 2 : ℚ) ^ E * (2 : ℚ) ^ E = 1 := by rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℚ) ^ M * (2 : ℚ) ^ M = 1 := by rw [← mul_pow]; norm_num
  have hmul : (2 : ℚ) ^ M ≤ (S : ℚ) * (2 : ℚ) ^ E := by
    calc (2 : ℚ) ^ M = ((1 / 2 : ℚ) ^ E * (2 : ℚ) ^ E) * (2 : ℚ) ^ M := by rw [h1, one_mul]
      _ ≤ ((S : ℚ) * (1 / 2 : ℚ) ^ M) * ((2 : ℚ) ^ E * (2 : ℚ) ^ M) := by
          nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ E * (2 : ℚ) ^ M by positivity]
      _ = (S : ℚ) * (2 : ℚ) ^ E * ((1 / 2 : ℚ) ^ M * (2 : ℚ) ^ M) := by ring
      _ = (S : ℚ) * (2 : ℚ) ^ E := by rw [h2, mul_one]
  exact_mod_cast hmul

/-- `[BDS22-E6]` arithmetic for `mult = ⌊log_2 n⌋ / (4q)`, `k = q * mult`, `4^(2k) ≤ n`. -/
theorem bds22_e6_k_bounds {q n : Nat} (hq : 2 ≤ q) (hn : 8 * q ≤ Nat.log 2 n) :
    let mult := Nat.log 2 n / (4 * q); let k := q * mult
    2 ≤ mult ∧ Nat.log 2 n / 4 ≤ 2 * k ∧ 2 * k ≤ Nat.log 2 n / 2 ∧ 4 ^ (2 * k) ≤ n := by
  dsimp only
  set mult := Nat.log 2 n / (4 * q); set k := q * mult
  have hmult : 2 ≤ mult := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have h4k_le : 4 * k ≤ Nat.log 2 n := by
    simpa [k, mul_assoc] using Nat.mul_div_le (Nat.log 2 n) (4 * q)
  have h2k_hi : 2 * k ≤ Nat.log 2 n / 2 := by omega
  have h4k_lo : Nat.log 2 n < 4 * k + 4 * q := by
    have hlt := Nat.lt_div_mul_add (a := Nat.log 2 n) (by omega : 0 < 4 * q)
    linarith [show Nat.log 2 n / (4 * q) * (4 * q) = 4 * k by dsimp only [k, mult]; ring]
  have h2k_lo : Nat.log 2 n / 4 ≤ 2 * k := by omega
  have hn0 : n ≠ 0 := by intro h0; simp [h0] at hn; omega
  have hpow4 : 4 ^ (2 * k) ≤ n := calc
    4 ^ (2 * k) = (2 ^ 2) ^ (2 * k) := by norm_num
    _ = 2 ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) h4k_le
    _ ≤ n := Nat.pow_log_le_self 2 hn0
  exact ⟨hmult, h2k_lo, h2k_hi, hpow4⟩

/-- Greedy prefix-sum sequence for the unbiased `{wpos, -k}` word (`Lemma 5`). -/
def greedyPrefixSum (wpos k : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      let prev := greedyPrefixSum wpos k t
      if prev < k then prev + wpos else prev - k

/-- `greedyPrefixSum wpos k t < 2 * k` whenever `1 ≤ wpos ≤ k`. -/
theorem greedyPrefixSum_lt {wpos k : Nat} (hwpos : 1 ≤ wpos) (hwk : wpos ≤ k) :
    ∀ t : Nat, greedyPrefixSum wpos k t < 2 * k
  | 0 => by simp only [greedyPrefixSum]; omega
  | t + 1 => by have ih := greedyPrefixSum_lt hwpos hwk t; simp only [greedyPrefixSum]; split_ifs <;> omega

/-- Greedy balanced prefix sum for unsigned block sizes `s : Fin d → Nat` (`[BDS22-E5]`). -/
def greedySignedPrefix {d : Nat} (s : Fin d → Nat) : Nat → ℤ
  | 0 => 0
  | t + 1 =>
      if ht : t < d then
        let prev := greedySignedPrefix s t
        if prev ≤ 0 then prev + (s ⟨t, ht⟩ : ℤ) else prev - (s ⟨t, ht⟩ : ℤ)
      else greedySignedPrefix s t

/-- Prefix sum bound `|greedySignedPrefix s t| ≤ k` whenever `1 ≤ s i ≤ k`. -/
theorem greedySignedPrefix_abs_le {d k : Nat} {s : Fin d → Nat} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ k) :
    ∀ t : Nat, -(k : ℤ) ≤ greedySignedPrefix s t ∧ greedySignedPrefix s t ≤ (k : ℤ)
  | 0 => by simp [greedySignedPrefix]
  | t + 1 => by
      have ih := greedySignedPrefix_abs_le hs t
      simp only [greedySignedPrefix]
      split_ifs with ht hle
      · have h1 := (hs ⟨t, ht⟩).1; have h2 := (hs ⟨t, ht⟩).2; omega
      · have h1 := (hs ⟨t, ht⟩).1; have h2 := (hs ⟨t, ht⟩).2; omega
      · exact ih

end PNP.BDS22FibonacciDiophantineCore
