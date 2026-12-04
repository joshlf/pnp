/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PNP.MorgensternBoundedCoeffLinearLB
import PNP.Raz03BoundedCoeffArithCircuitCore
import PNP.Raz03MatrixProductRankPotentialCore

/-!
# Raz (2003) Unconditional `Ω_c(n² log n)` Matrix-Product Lower Bound & Upper Bounds

This module proves the headline theorems of Ran Raz (*SIAM J. Comput.* 32(5):1356–1369, 2003,
*"On the Complexity of Matrix Product"*, `doi:10.1137/s0097539702402147`; preliminary *STOC 2002*,
pp. 144–153, `doi:10.1145/509931.509932`), together with matching bounded-coefficient (`c = 1`)
upper bounds and a direct contrast with Morgenstern's linear-circuit theorem:

1. **Unconditional `Ω_c(n² log n)` Lower Bounds (`raz03_bilinear_pow2_lb`, `raz03_arith_pow2_lb`,
   `raz03_matmul_n2_log_n_lb`):**
   - For every power of two `n = 2 ^ q` (`q ≥ 1`) and every scalar coefficient bound `c ≥ 1`, any
     well-formed `c`-bounded bilinear circuit computing `X * Y` over `ℝ` satisfies
     `n² * log n ≤ 40 * B.size * log (2 * c)`, and any well-formed `c`-bounded general arithmetic
     circuit computing `X * Y` over `ℝ` satisfies `n² * log n ≤ 80 * C.size * log (2 * c)`.
   - Via a size- and bound-preserving zero-padding restriction (`restrictMatMulArithCirc`), extends
     unconditionally to **every** `n ≥ 2` and every `c ≥ 1`:
     `n² * log n ≤ 640 * C.size * log (2 * c)` and
     `n² * log₂ n / (640 * log₂ (2 * c)) ≤ C.size` (both for general arithmetic circuits and for
     bilinear circuits).
2. **Matching Bounded-Coefficient (`c = 1`) Upper Bounds & Non-Vacuity:**
   - Constructs the explicit naive `O(n³)` unit-coefficient bilinear circuit
     `naiveMatMulCircuit n` (`size = n³ + n² (n - 1) ≤ 2 n³`, `AllSymBounded 1`, `ComputesMatMul`).
   - Constructs the explicit recursive Strassen `O(n^{log₂ 7})` unit-coefficient bilinear circuit
     `strassenMatMulCircuit q` for every `n = 2 ^ q` (`numMul = 7^q`,
     `size = 7 * 7^q - 6 * 4^q ≤ 7 * n^{log₂ 7}`, `AllSymBounded 1`, `ComputesMatMul`), with
     `strassen2x2Circuit := strassenMatMulCircuit 1` realizing the canonical 7-multiplication
     `2 × 2` scheme.
   - Packages both bounds in `raz03_matmul_sandwich`, demonstrating non-vacuity and sandwiching
     bounded-coefficient matrix-product complexity between `Ω_c(n² log n)` and `O(n^{log₂ 7})`.
3. **Direct Contrast with Morgenstern (1973) (`raz03_vs_morgenstern_contrast`):**
   - Contrasts `PNP.MorgensternBoundedCoeffLinearLB.morgenstern_sylvester_theta_n_log_n` (linear
     circuits, `Θ(N log N)` for `N`-input Walsh–Hadamard) and
     `morgenstern_bounded_vs_unbounded_contrast` (why bounded scalars are essential) with Raz's
     superlinear `Ω_c(n² log n)` lower bound for non-linear arithmetic circuits computing the
     `2 n²`-input matrix product `X * Y`.
-/

namespace PNP.Raz03MatMulN2LogNLowerBoundTheorem

open scoped BigOperators Matrix
open PNP.MorgensternBoundedCoeffLinearLB
open PNP.Raz03BoundedCoeffArithCircuitCore
open PNP.Raz03MatrixProductRankPotentialCore

/-! ## Section 1: Power-of-Two `Ω_c(n² log n)` Lower Bounds -/

/-- Helper converting a natural-log lower bound `X * log n ≤ K * S * log (2 * c)` into the
base-2 logarithmic form `X * logb 2 n / (K * logb 2 (2 * c)) ≤ S`. -/
theorem natLog_lb_to_logb2 {X nR K S c : ℝ} (hc1 : 1 ≤ c) (hK : 0 < K)
    (h : X * Real.log nR ≤ K * S * Real.log (2 * c)) :
    X * Real.logb 2 nR / (K * Real.logb 2 (2 * c)) ≤ S := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2c_pos : 0 < Real.log (2 * c) := Real.log_pos (by linarith)
  have hden_pos : 0 < K * Real.logb 2 (2 * c) := by
    rw [Real.logb]
    exact mul_pos hK (div_pos hlog2c_pos hlog2_pos)
  rw [div_le_iff₀ hden_pos, Real.logb, Real.logb]
  have hre1 : X * (Real.log nR / Real.log 2) = (X * Real.log nR) / Real.log 2 := by ring
  have hre2 : S * (K * (Real.log (2 * c) / Real.log 2)) =
      (K * S * Real.log (2 * c)) / Real.log 2 := by ring
  rw [hre1, hre2]
  exact div_le_div_of_nonneg_right h (le_of_lt hlog2_pos)

/-- **Raz (2003) Unconditional `Ω_c(n² log n)` Bilinear Lower Bound for `n = 2 ^ q`
(`raz03_bilinear_pow2_lb`):**
For every `q ≥ 1` (`n = 2 ^ q`) and every `c ≥ 1`, any well-formed `c`-bounded bilinear circuit
`B : BilinMatMulCirc ℝ n` computing `X * Y` satisfies
`n² * log n ≤ 40 * B.size * log (2 * c)` and `n² * q / (40 * log₂ (2 * c)) ≤ B.size`. -/
theorem raz03_bilinear_pow2_lb {q : Nat} (hq : 1 ≤ q)
    (B : BilinMatMulCirc ℝ (2 ^ q)) (hWF : B.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : B.AllSymBounded c) (hcomp : B.ComputesMatMul) :
    let n : Nat := 2 ^ q
    ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 40 * (B.size : ℝ) * Real.log (2 * c) ∧
      ((n : ℝ) ^ 2) * (q : ℝ) / (40 * Real.logb 2 (2 * c)) ≤ (B.size : ℝ) := by
  dsimp only
  have _ := hq
  let n : Nat := 2 ^ q
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (2 * c) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2c_pos : 0 < Real.log (2 * c) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hlogn : Real.log (n : ℝ) = (q : ℝ) * Real.log 2 := by
    simp [n, Real.log_pow]
  have hlogb_n : Real.logb 2 (n : ℝ) = (q : ℝ) := by
    rw [Real.logb, hlogn, mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
  have hmain : ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 40 * (B.size : ℝ) * Real.log (2 * c) := by
    by_cases hq40 : q < 40
    · have hrank : n * n ≤ B.numMul := bilinear_rank_ge_sq B hWF hcomp
      have hsize_ge : n * n ≤ B.size := le_trans hrank (by simp [BilinMatMulCirc.size]; omega)
      have hnsq_le : (n : ℝ) ^ 2 ≤ (B.size : ℝ) := by
        have h : ((n * n : Nat) : ℝ) ≤ (B.size : ℝ) := by exact_mod_cast hsize_ge
        simpa [sq] using h
      have hq_le : (q : ℝ) ≤ 40 := by exact_mod_cast le_of_lt hq40
      have hlogn_le : Real.log (n : ℝ) ≤ 40 * Real.log (2 * c) := by
        rw [hlogn]
        calc (q : ℝ) * Real.log 2 ≤ 40 * Real.log 2 :=
                mul_le_mul_of_nonneg_right hq_le (le_of_lt hlog2_pos)
          _ ≤ 40 * Real.log (2 * c) := mul_le_mul_of_nonneg_left hlog2_le (by norm_num)
      calc ((n : ℝ) ^ 2) * Real.log (n : ℝ)
          ≤ ((n : ℝ) ^ 2) * (40 * Real.log (2 * c)) :=
              mul_le_mul_of_nonneg_left hlogn_le (sq_nonneg _)
        _ = 40 * ((n : ℝ) ^ 2) * Real.log (2 * c) := by ring
        _ ≤ 40 * (B.size : ℝ) * Real.log (2 * c) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hlog2c_pos)
              exact mul_le_mul_of_nonneg_left hnsq_le (by norm_num)
    · have hq2 : 2 ≤ q := by omega
      have hq_ge40 : (40 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 40 ≤ q by omega)
      have hmaster := raz03_bilinear_master_ineq hq2 B hWF c hc1 hb hcomp
      dsimp only at hmaster
      have hlhs_pos : (0 : ℝ) < ((n : ℝ) ^ (n * n / 2)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        exact pow_pos hn_pos _
      have hlog := Real.log_le_log hlhs_pos hmaster
      have h2_dvd : 2 ∣ n * n := by
        have h2n : 2 ∣ n := by
          have hq' : q = (q - 1) + 1 := by omega
          rw [show n = 2 ^ q from rfl, hq', pow_add]
          exact dvd_mul_left 2 _
        exact dvd_mul_of_dvd_left h2n n
      have hdiv_real : ((n * n / 2 : Nat) : ℝ) = (n : ℝ) ^ 2 / 2 := by
        have hmul : 2 * (n * n / 2) = n * n := Nat.mul_div_cancel' h2_dvd
        have hmulR : (2 : ℝ) * ((n * n / 2 : Nat) : ℝ) = (n : ℝ) ^ 2 := by
          have : ((2 * (n * n / 2) : Nat) : ℝ) = ((n * n : Nat) : ℝ) := by exact_mod_cast hmul
          simpa [sq] using this
        linarith
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog
      change ((n * n / 2 : Nat) : ℝ) * Real.log (n : ℝ) ≤
        ((10 * (n * n) : Nat) : ℝ) * Real.log 2 +
        ((8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size + 2 * B.outCirc.size : Nat) : ℝ) *
          Real.log (2 * c) at hlog
      rw [hdiv_real] at hlog
      have h10 : ((10 * (n * n) : Nat) : ℝ) = 10 * (n : ℝ) ^ 2 := by push_cast; ring
      have hlin_le : (8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size +
          2 * B.outCirc.size : Nat) ≤ 8 * B.size := by
        simp only [BilinMatMulCirc.size]; omega
      have hlin_R : ((8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size +
          2 * B.outCirc.size : Nat) : ℝ) ≤ 8 * (B.size : ℝ) := by exact_mod_cast hlin_le
      rw [h10] at hlog
      have h20 : 20 * (n : ℝ) ^ 2 * Real.log 2 ≤ ((n : ℝ) ^ 2 / 2) * Real.log (n : ℝ) := by
        rw [hlogn]
        have hpos : (0 : ℝ) ≤ (n : ℝ) ^ 2 * Real.log 2 :=
          mul_nonneg (sq_nonneg _) (le_of_lt hlog2_pos)
        nlinarith
      have h16 : ((n : ℝ) ^ 2 / 2) * Real.log (n : ℝ) ≤ 16 * (B.size : ℝ) * Real.log (2 * c) := by
        have hB_nn : (0 : ℝ) ≤ (B.size : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hB_nn : (0 : ℝ) ≤ (B.size : ℝ) := Nat.cast_nonneg _
      nlinarith
  refine ⟨hmain, ?_⟩
  rw [← hlogb_n]
  exact natLog_lb_to_logb2 hc1 (by norm_num) hmain

/-- **Raz (2003) Unconditional `Ω_c(n² log n)` General Arithmetic Circuit Lower Bound for
`n = 2 ^ q` (`raz03_arith_pow2_lb`):**
For every `q ≥ 1` (`n = 2 ^ q`) and every `c ≥ 1`, any well-formed `c`-bounded general arithmetic
circuit `C : MatMulArithCirc ℝ n` computing `X * Y` satisfies
`n² * log n ≤ 80 * C.size * log (2 * c)` and `n² * q / (80 * log₂ (2 * c)) ≤ C.size`. -/
theorem raz03_arith_pow2_lb {q : Nat} (hq : 1 ≤ q)
    (C : MatMulArithCirc ℝ (2 ^ q)) (hWF : C.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : C.AllSymBounded c) (hcomp : C.ComputesMatMul) :
    let n : Nat := 2 ^ q
    ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 80 * (C.size : ℝ) * Real.log (2 * c) ∧
      ((n : ℝ) ^ 2) * (q : ℝ) / (80 * Real.logb 2 (2 * c)) ≤ (C.size : ℝ) := by
  dsimp only
  have _ := hq
  let n : Nat := 2 ^ q
  have hn1 : 1 ≤ n := Nat.one_le_pow q 2 (by decide)
  have hbil := C.bilinearize_spec hn1 hWF c hc1 hb hcomp
  dsimp only at hbil
  set B := C.bilinearize
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (2 * c) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2c_pos : 0 < Real.log (2 * c) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hlogn : Real.log (n : ℝ) = (q : ℝ) * Real.log 2 := by simp [n, Real.log_pow]
  have hlogb_n : Real.logb 2 (n : ℝ) = (q : ℝ) := by
    rw [Real.logb, hlogn, mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
  have hmain : ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 80 * (C.size : ℝ) * Real.log (2 * c) := by
    by_cases hq40 : q < 40
    · have hrank : n * n ≤ B.numMul := bilinear_rank_ge_sq B hbil.1 hbil.2.2.1
      have h2S : n * n ≤ 2 * C.size := le_trans hrank hbil.2.2.2.2.2.1
      have hnsq_le : (n : ℝ) ^ 2 ≤ 2 * (C.size : ℝ) := by
        have h : ((n * n : Nat) : ℝ) ≤ ((2 * C.size : Nat) : ℝ) := by exact_mod_cast h2S
        simpa [sq] using h
      have hq_le : (q : ℝ) ≤ 40 := by exact_mod_cast le_of_lt hq40
      have hlogn_le : Real.log (n : ℝ) ≤ 40 * Real.log (2 * c) := by
        rw [hlogn]
        calc (q : ℝ) * Real.log 2 ≤ 40 * Real.log 2 :=
                mul_le_mul_of_nonneg_right hq_le (le_of_lt hlog2_pos)
          _ ≤ 40 * Real.log (2 * c) := mul_le_mul_of_nonneg_left hlog2_le (by norm_num)
      calc ((n : ℝ) ^ 2) * Real.log (n : ℝ)
          ≤ ((n : ℝ) ^ 2) * (40 * Real.log (2 * c)) :=
              mul_le_mul_of_nonneg_left hlogn_le (sq_nonneg _)
        _ = 40 * ((n : ℝ) ^ 2) * Real.log (2 * c) := by ring
        _ ≤ 40 * (2 * (C.size : ℝ)) * Real.log (2 * c) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hlog2c_pos)
              exact mul_le_mul_of_nonneg_left hnsq_le (by norm_num)
        _ = 80 * (C.size : ℝ) * Real.log (2 * c) := by ring
    · have hq2 : 2 ≤ q := by omega
      have hq_ge40 : (40 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 40 ≤ q by omega)
      have hmaster := raz03_bilinear_master_ineq hq2 B hbil.1 c hc1 hbil.2.1 hbil.2.2.1
      dsimp only at hmaster
      have hlhs_pos : (0 : ℝ) < ((n : ℝ) ^ (n * n / 2)) := pow_pos (by positivity) _
      have hlog := Real.log_le_log hlhs_pos hmaster
      have h2_dvd : 2 ∣ n * n := by
        have h2n : 2 ∣ n := by
          have hq' : q = (q - 1) + 1 := by omega
          rw [show n = 2 ^ q from rfl, hq', pow_add]
          exact dvd_mul_left 2 _
        exact dvd_mul_of_dvd_left h2n n
      have hdiv_real : ((n * n / 2 : Nat) : ℝ) = (n : ℝ) ^ 2 / 2 := by
        have hmul : 2 * (n * n / 2) = n * n := Nat.mul_div_cancel' h2_dvd
        have hmulR : (2 : ℝ) * ((n * n / 2 : Nat) : ℝ) = (n : ℝ) ^ 2 := by
          have : ((2 * (n * n / 2) : Nat) : ℝ) = ((n * n : Nat) : ℝ) := by exact_mod_cast hmul
          simpa [sq] using this
        linarith
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog
      change ((n * n / 2 : Nat) : ℝ) * Real.log (n : ℝ) ≤
        ((10 * (n * n) : Nat) : ℝ) * Real.log 2 +
        ((8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size + 2 * B.outCirc.size : Nat) : ℝ) *
          Real.log (2 * c) at hlog
      rw [hdiv_real] at hlog
      have h10 : ((10 * (n * n) : Nat) : ℝ) = 10 * (n : ℝ) ^ 2 := by push_cast; ring
      have hlin_le : (8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size +
          2 * B.outCirc.size : Nat) ≤ 20 * C.size := by
        have h1 := hbil.2.2.2.1
        have h2 := hbil.2.2.2.2.1
        have h3 := hbil.2.2.2.2.2.1
        have h4 := hbil.2.2.2.2.2.2.1
        omega
      have hlin_R : ((8 * B.leftCirc.size + 4 * B.numMul + 2 * B.rightCirc.size +
          2 * B.outCirc.size : Nat) : ℝ) ≤ 20 * (C.size : ℝ) := by exact_mod_cast hlin_le
      rw [h10] at hlog
      have h20 : 20 * (n : ℝ) ^ 2 * Real.log 2 ≤ ((n : ℝ) ^ 2 / 2) * Real.log (n : ℝ) := by
        rw [hlogn]
        have hpos : (0 : ℝ) ≤ (n : ℝ) ^ 2 * Real.log 2 :=
          mul_nonneg (sq_nonneg _) (le_of_lt hlog2_pos)
        nlinarith
      have hS_nn : (0 : ℝ) ≤ (C.size : ℝ) := Nat.cast_nonneg _
      nlinarith
  refine ⟨hmain, ?_⟩
  rw [← hlogb_n]
  exact natLog_lb_to_logb2 hc1 (by norm_num) hmain

/-! ## Section 2: Zero-Padding Restriction & Unconditional All-`n ≥ 2` Lower Bound -/

/-- Zero-pad an `m × m` matrix into the top-left block of an `n × n` matrix (`m ≤ n`). -/
def zeroPadMat {R : Type} [Zero R] {m n : Nat} (_hm : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Zero-padding commutes with matrix multiplication:
`zeroPadMat hm X * zeroPadMat hm Y = zeroPadMat hm (X * Y)`. -/
theorem zeroPadMat_mul {R : Type} [CommRing R] {m n : Nat} (hm : m ≤ n)
    (X Y : Matrix (Fin m) (Fin m) R) :
    zeroPadMat hm X * zeroPadMat hm Y = zeroPadMat hm (X * Y) := by
  ext i k
  simp only [Matrix.mul_apply, zeroPadMat, Matrix.of_apply]
  by_cases hi : i.val < m
  · by_cases hk : k.val < m
    · simp only [hi, hk, ↓reduceDIte]
      have hsplit : (∑ j : Fin n,
          (if hj : j.val < m then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) *
          (if hj : j.val < m then Y ⟨j.val, hj⟩ ⟨k.val, hk⟩ else 0)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m),
            (if hj : j.val < m then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) *
            (if hj : j.val < m then Y ⟨j.val, hj⟩ ⟨k.val, hk⟩ else 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp [hnot]
      rw [hsplit]
      refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩
      · intro j hj
        have hlt : j.val < m := (Finset.mem_filter.mp hj).2
        simp [hlt]
    · simp only [hi, hk, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro j _
      split_ifs <;> simp
  · simp only [hi, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro j _
    simp

/-- Zero-eliminating restriction pass on arithmetic gates: drops wires known to be identically zero
(`none`) while preserving `size` and symmetric coefficient bounds. -/
def restrictArithPass {R : Type} [Zero R] :
    (nextIdx : Nat) → (tab : List (Option Nat)) → List (ArithGate R) →
      List (ArithGate R) × List (Option Nat)
  | _, tab, [] => ([], tab)
  | nextIdx, tab, .lin α u β v :: gs =>
      match tab.getD u none, tab.getD v none with
      | some u', some v' =>
          let res := restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.lin α u' β v' :: res.1, res.2)
      | some u', none =>
          let res := restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.lin α u' 0 u' :: res.1, res.2)
      | none, some v' =>
          let res := restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.lin 0 v' β v' :: res.1, res.2)
      | none, none =>
          restrictArithPass nextIdx (tab ++ [none]) gs
  | nextIdx, tab, .mul u v :: gs =>
      match tab.getD u none, tab.getD v none with
      | some u', some v' =>
          let res := restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.mul u' v' :: res.1, res.2)
      | _, _ =>
          restrictArithPass nextIdx (tab ++ [none]) gs

private theorem list_getD_append_left'' {α : Type} (xs ys : List α) (d : α)
    {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_getD_snoc_self'' {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem restrictArithPass_spec {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : R) (hc : 0 ≤ c) :
    ∀ (nextIdx : Nat) (tab : List (Option Nat)) (gs : List (ArithGate R))
      (wsSmall wsBig : List R),
      wsSmall.length = nextIdx →
      wsBig.length = tab.length →
      (∀ g ∈ gs, g.SymBounded c) →
      arithGatesValidFrom tab.length gs = true →
      (∀ w < tab.length, match tab.getD w none with
        | some u' => u' < nextIdx ∧ wsSmall.getD u' 0 = wsBig.getD w 0
        | none    => wsBig.getD w 0 = 0) →
      let res := restrictArithPass nextIdx tab gs
      res.1.length ≤ gs.length ∧
      res.2.length = tab.length + gs.length ∧
      arithGatesValidFrom nextIdx res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded c) ∧
      (∀ w < res.2.length, match res.2.getD w none with
        | some u' => u' < nextIdx + res.1.length ∧
            (evalArithWiresFrom wsSmall res.1).getD u' 0 = (evalArithWiresFrom wsBig gs).getD w 0
        | none    => (evalArithWiresFrom wsBig gs).getD w 0 = 0)
  | _, tab, [], _, _, _, _, _, _, hinv => by
      refine ⟨Nat.le_refl 0, by simp [restrictArithPass], rfl,
        fun g hg => by simp [restrictArithPass] at hg, ?_⟩
      simpa [restrictArithPass, evalArithWiresFrom, evalArithWiresFromHom] using hinv
  | nextIdx, tab, g :: gs, wsSmall, wsBig, hlenS, hlenB, hbnd, hval, hinv => by
      have hbg : g.SymBounded c := hbnd g List.mem_cons_self
      have hbgs : ∀ g' ∈ gs, g'.SymBounded c := fun g' hg' => hbnd g' (List.mem_cons_of_mem g hg')
      simp only [arithGatesValidFrom, Bool.and_eq_true] at hval
      cases g with
      | lin α u β v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hαc : |α| ≤ c := hbg.1
          have hβc : |β| ≤ c := hbg.2
          set wsBig1 := wsBig ++ [α * wsBig.getD u 0 + β * wsBig.getD v 0]
          have hu_inv := hinv u hval.1.1
          have hv_inv := hinv v hval.1.2
          cases hu_eq : tab.getD u none <;> cases hv_eq : tab.getD v none
          · rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            have hinv1 : ∀ w < (tab ++ [none]).length, match (tab ++ [none]).getD w none with
                | some k' => k' < nextIdx ∧ wsSmall.getD k' 0 = wsBig1.getD w 0
                | none    => wsBig1.getD w 0 = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left'' tab _ none hlt,
                  show wsBig1 = _ from rfl, list_getD_append_left'' wsBig _ 0 (hlenB ▸ hlt)]
                exact hinv w hlt
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self'', ← hlenB, show wsBig1 = _ from rfl,
                  list_getD_snoc_self'', hu_inv, hv_inv]; ring
            have hih := restrictArithPass_spec c hc nextIdx (tab ++ [none]) gs wsSmall wsBig1
              hlenS (by simp [wsBig1, hlenB]) hbgs (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [none]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact Nat.le_trans hih.1 (Nat.le_succ _)
            · simp only [restrictArithPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact hih.2.2.1
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact hih.2.2.2.1
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact hih.2.2.2.2
          · rename_i v'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsSmall1 := wsSmall ++ [0 * wsSmall.getD v' 0 + β * wsSmall.getD v' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsSmall1.getD k' 0 = wsBig1.getD w 0
                | none    => wsBig1.getD w 0 = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left'' tab _ none hlt,
                  show wsBig1 = _ from rfl, list_getD_append_left'' wsBig _ 0 (hlenB ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsSmall1 = _ from rfl,
                      list_getD_append_left'' wsSmall _ 0 (hlenS ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self'', ← hlenB, show wsBig1 = _ from rfl, list_getD_snoc_self'']
                refine ⟨by omega, ?_⟩
                rw [← hlenS, show wsSmall1 = _ from rfl, list_getD_snoc_self'', hu_inv, hv_inv.2]
                ring
            have hih := restrictArithPass_spec c hc (nextIdx + 1) (tab ++ [some nextIdx]) gs
              wsSmall1 wsBig1 (by simp [wsSmall1, hlenS]) (by simp [wsBig1, hlenB]) hbgs
              (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, arithGatesValidFrom, ArithGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hv_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [restrictArithPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨by rw [abs_zero]; exact hc, hβc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          · rename_i u'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsSmall1 := wsSmall ++ [α * wsSmall.getD u' 0 + 0 * wsSmall.getD u' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsSmall1.getD k' 0 = wsBig1.getD w 0
                | none    => wsBig1.getD w 0 = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left'' tab _ none hlt,
                  show wsBig1 = _ from rfl, list_getD_append_left'' wsBig _ 0 (hlenB ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsSmall1 = _ from rfl,
                      list_getD_append_left'' wsSmall _ 0 (hlenS ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self'', ← hlenB, show wsBig1 = _ from rfl, list_getD_snoc_self'']
                refine ⟨by omega, ?_⟩
                rw [← hlenS, show wsSmall1 = _ from rfl, list_getD_snoc_self'', hv_inv, hu_inv.2]
                ring
            have hih := restrictArithPass_spec c hc (nextIdx + 1) (tab ++ [some nextIdx]) gs
              wsSmall1 wsBig1 (by simp [wsSmall1, hlenS]) (by simp [wsBig1, hlenB]) hbgs
              (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, arithGatesValidFrom, ArithGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hu_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [restrictArithPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨hαc, by rw [abs_zero]; exact hc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          · rename_i u' v'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsSmall1 := wsSmall ++ [α * wsSmall.getD u' 0 + β * wsSmall.getD v' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsSmall1.getD k' 0 = wsBig1.getD w 0
                | none    => wsBig1.getD w 0 = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left'' tab _ none hlt,
                  show wsBig1 = _ from rfl, list_getD_append_left'' wsBig _ 0 (hlenB ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsSmall1 = _ from rfl,
                      list_getD_append_left'' wsSmall _ 0 (hlenS ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self'', ← hlenB, show wsBig1 = _ from rfl, list_getD_snoc_self'']
                refine ⟨by omega, ?_⟩
                rw [← hlenS, show wsSmall1 = _ from rfl, list_getD_snoc_self'', hu_inv.2, hv_inv.2]
            have hih := restrictArithPass_spec c hc (nextIdx + 1) (tab ++ [some nextIdx]) gs
              wsSmall1 wsBig1 (by simp [wsSmall1, hlenS]) (by simp [wsBig1, hlenB]) hbgs
              (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, arithGatesValidFrom, ArithGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [restrictArithPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨hαc, hβc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
      | mul u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          set wsBig1 := wsBig ++ [wsBig.getD u 0 * wsBig.getD v 0]
          have hu_inv := hinv u hval.1.1
          have hv_inv := hinv v hval.1.2
          cases hu_eq : tab.getD u none <;> cases hv_eq : tab.getD v none
          case some.some u' v' =>
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsSmall1 := wsSmall ++ [wsSmall.getD u' 0 * wsSmall.getD v' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsSmall1.getD k' 0 = wsBig1.getD w 0
                | none    => wsBig1.getD w 0 = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left'' tab _ none hlt,
                  show wsBig1 = _ from rfl, list_getD_append_left'' wsBig _ 0 (hlenB ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsSmall1 = _ from rfl,
                      list_getD_append_left'' wsSmall _ 0 (hlenS ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self'', ← hlenB, show wsBig1 = _ from rfl, list_getD_snoc_self'']
                refine ⟨by omega, ?_⟩
                rw [← hlenS, show wsSmall1 = _ from rfl, list_getD_snoc_self'', hu_inv.2, hv_inv.2]
            have hih := restrictArithPass_spec c hc (nextIdx + 1) (tab ++ [some nextIdx]) gs
              wsSmall1 wsBig1 (by simp [wsSmall1, hlenS]) (by simp [wsBig1, hlenB]) hbgs
              (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq, arithGatesValidFrom, ArithGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [restrictArithPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · trivial
              · exact hih.2.2.2.1 g' hg'
            · simp only [restrictArithPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (restrictArithPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          all_goals
            have hmul0 : wsBig.getD u 0 * wsBig.getD v 0 = 0 := by
              first
              | (rw [hu_eq] at hu_inv; rw [hu_inv, zero_mul])
              | (rw [hv_eq] at hv_inv; rw [hv_inv, mul_zero])
            have hinv1 : ∀ w < (tab ++ [none]).length, match (tab ++ [none]).getD w none with
                | some k' => k' < nextIdx ∧ wsSmall.getD k' 0 = wsBig1.getD w 0
                | none    => wsBig1.getD w 0 = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left'' tab _ none hlt,
                  show wsBig1 = _ from rfl, list_getD_append_left'' wsBig _ 0 (hlenB ▸ hlt)]
                exact hinv w hlt
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self'', ← hlenB, show wsBig1 = _ from rfl,
                  list_getD_snoc_self'', hmul0]
            have hih := restrictArithPass_spec c hc nextIdx (tab ++ [none]) gs wsSmall wsBig1
              hlenS (by simp [wsBig1, hlenB]) hbgs (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [none]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact Nat.le_trans hih.1 (Nat.le_succ _)
            · simp only [restrictArithPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact hih.2.2.1
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact hih.2.2.2.1
            · simp only [restrictArithPass, hu_eq, hv_eq]; exact hih.2.2.2.2

/-- Restrict an `n × n` arithmetic circuit to an `m × m` subproblem (`m ≤ n`) by setting
out-of-range matrix inputs to `0` and eliminating zero wires. -/
def restrictMatMulArithCirc {R : Type} [Zero R] {m n : Nat} (hm : m ≤ n)
    (C : MatMulArithCirc R n) : MatMulArithCirc R m :=
  let initBlock (off : Nat) : List (Option Nat) :=
    (List.finRange (n * n)).map fun p =>
      let ij := finProdFinEquiv.symm p
      if hi : ij.1.val < m then
        if hj : ij.2.val < m then some (off + (finProdFinEquiv (⟨ij.1.val, hi⟩, ⟨ij.2.val, hj⟩)).val)
        else none
      else none
  let initTab := initBlock 0 ++ initBlock (m * m)
  let res := restrictArithPass (2 * (m * m)) initTab C.gates
  { gates := res.1
    outputs := fun i k =>
      (res.2.getD (C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
        none).getD 0 }

/-- Specification of `restrictMatMulArithCirc`: preserves well-formedness, coefficient bound `c`,
matrix-multiplication correctness, and satisfies `size ≤ C.size`. -/
theorem restrictMatMulArithCirc_spec {m n : Nat} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (C : MatMulArithCirc ℝ n) (hWF : C.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : C.AllSymBounded c) (hcomp : C.ComputesMatMul) :
    let C' := restrictMatMulArithCirc hm C
    C'.WellFormed = true ∧
    C'.AllSymBounded c ∧
    C'.ComputesMatMul ∧
    C'.size ≤ C.size := by
  have hc0 : (0 : ℝ) ≤ c := le_trans zero_le_one hc1
  simp only [MatMulArithCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  rcases hWF with ⟨hval, hout⟩
  let initBlock (off : Nat) : List (Option Nat) :=
    (List.finRange (n * n)).map fun p =>
      let ij := finProdFinEquiv.symm p
      if hi : ij.1.val < m then
        if hj : ij.2.val < m then some (off + (finProdFinEquiv (⟨ij.1.val, hi⟩, ⟨ij.2.val, hj⟩)).val)
        else none
      else none
  let initTab := initBlock 0 ++ initBlock (m * m)
  have hinit_len : initTab.length = 2 * (n * n) := by simp [initTab, initBlock]; omega
  have hpass : ∀ X Y : Matrix (Fin m) (Fin m) ℝ,
      let res := restrictArithPass (2 * (m * m)) initTab C.gates
      res.1.length ≤ C.gates.length ∧
      res.2.length = 2 * (n * n) + C.gates.length ∧
      arithGatesValidFrom (2 * (m * m)) res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded c) ∧
      (∀ w < res.2.length, match res.2.getD w none with
        | some u' => u' < 2 * (m * m) + res.1.length ∧
            (evalArithWiresFrom (initMatMulWires X Y) res.1).getD u' 0 =
              (evalArithWiresFrom (initMatMulWires (zeroPadMat hm X) (zeroPadMat hm Y)) C.gates).getD w 0
        | none    =>
            (evalArithWiresFrom (initMatMulWires (zeroPadMat hm X) (zeroPadMat hm Y)) C.gates).getD w 0 = 0) := by
    intro X Y
    have hsp := restrictArithPass_spec c hc0 (2 * (m * m)) initTab C.gates
      (initMatMulWires X Y) (initMatMulWires (zeroPadMat hm X) (zeroPadMat hm Y))
      (by simp [initMatMulWires, initWireVals]; omega)
      (by simp [initMatMulWires, initWireVals, hinit_len]; omega)
      hb (hinit_len ▸ hval)
      (by
        intro w hw
        rw [hinit_len] at hw
        by_cases hwN : w < n * n
        · have hlenB : (initBlock 0).length = n * n := by simp [initBlock]
          have hlenX : (initWireVals (matToVec (zeroPadMat hm X))).length = n * n := by
            simp [initWireVals]
          have hlenXm : (initWireVals (matToVec X)).length = m * m := by simp [initWireVals]
          have hgetTab : initTab.getD w none =
              (let ij := finProdFinEquiv.symm ⟨w, hwN⟩
               if hi : ij.1.val < m then
                 if hj : ij.2.val < m then
                   some (0 + (finProdFinEquiv (⟨ij.1.val, hi⟩, ⟨ij.2.val, hj⟩)).val)
                 else none
               else none) := by
            rw [show initTab = initBlock 0 ++ initBlock (m * m) from rfl,
              List.getD_eq_getElem?_getD,
              List.getElem?_append_left (hlenB.symm ▸ hwN),
              List.getElem?_eq_getElem (hlenB.symm ▸ hwN), Option.getD_some]
            simp only [initBlock, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          have hgetBig : (initMatMulWires (zeroPadMat hm X) (zeroPadMat hm Y)).getD w 0 =
              matToVec (zeroPadMat hm X) ⟨w, hwN⟩ := by
            rw [initMatMulWires, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (hlenX.symm ▸ hwN),
              List.getElem?_eq_getElem (hlenX.symm ▸ hwN), Option.getD_some]
            simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [hgetTab, hgetBig]
          dsimp only
          split_ifs with hi hj
          · set qm := finProdFinEquiv (⟨(finProdFinEquiv.symm ⟨w, hwN⟩).1.val, hi⟩,
              ⟨(finProdFinEquiv.symm ⟨w, hwN⟩).2.val, hj⟩)
            refine ⟨by have := qm.isLt; omega, ?_⟩
            have hltS : 0 + qm.val < (initWireVals (matToVec X)).length := by
              rw [hlenXm]; have := qm.isLt; omega
            rw [initMatMulWires, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hltS, List.getElem?_eq_getElem hltS, Option.getD_some]
            simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              Nat.zero_add, matToVec, zeroPadMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
            have hqm : (⟨qm.val, by exact qm.isLt⟩ : Fin (m * m)) = qm := Fin.ext rfl
            rw [hqm, Equiv.symm_apply_apply]
          · simp only [matToVec, zeroPadMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
          · simp only [matToVec, zeroPadMat, Matrix.of_apply, hi, ↓reduceDIte]
        · have hw_sub : w - n * n < n * n := by omega
          have hlenB : (initBlock 0).length = n * n := by simp [initBlock]
          have hlenB2 : (initBlock (m * m)).length = n * n := by simp [initBlock]
          have hlenX : (initWireVals (matToVec (zeroPadMat hm X))).length = n * n := by
            simp [initWireVals]
          have hlenY : (initWireVals (matToVec (zeroPadMat hm Y))).length = n * n := by
            simp [initWireVals]
          have hlenXm : (initWireVals (matToVec X)).length = m * m := by simp [initWireVals]
          have hlenYm : (initWireVals (matToVec Y)).length = m * m := by simp [initWireVals]
          have hgetTab : initTab.getD w none =
              (let ij := finProdFinEquiv.symm ⟨w - n * n, hw_sub⟩
               if hi : ij.1.val < m then
                 if hj : ij.2.val < m then
                   some (m * m + (finProdFinEquiv (⟨ij.1.val, hi⟩, ⟨ij.2.val, hj⟩)).val)
                 else none
               else none) := by
            rw [show initTab = initBlock 0 ++ initBlock (m * m) from rfl,
              List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (initBlock 0).length ≤ w)]
            simp only [hlenB]
            rw [List.getElem?_eq_getElem (hlenB2.symm ▸ hw_sub), Option.getD_some]
            simp only [initBlock, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          have hgetBig : (initMatMulWires (zeroPadMat hm X) (zeroPadMat hm Y)).getD w 0 =
              matToVec (zeroPadMat hm Y) ⟨w - n * n, hw_sub⟩ := by
            rw [initMatMulWires, List.getD_eq_getElem?_getD,
              List.getElem?_append_right
                (by omega : (initWireVals (matToVec (zeroPadMat hm X))).length ≤ w)]
            simp only [hlenX]
            rw [List.getElem?_eq_getElem (hlenY.symm ▸ hw_sub), Option.getD_some]
            simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [hgetTab, hgetBig]
          dsimp only
          split_ifs with hi hj
          · set qm := finProdFinEquiv (⟨(finProdFinEquiv.symm ⟨w - n * n, hw_sub⟩).1.val, hi⟩,
              ⟨(finProdFinEquiv.symm ⟨w - n * n, hw_sub⟩).2.val, hj⟩)
            refine ⟨by have := qm.isLt; omega, ?_⟩
            have hgeS : (initWireVals (matToVec X)).length ≤ m * m + qm.val := by
              rw [hlenXm]; omega
            have hltY : (m * m + qm.val) - m * m < (initWireVals (matToVec Y)).length := by
              rw [hlenYm]; have := qm.isLt; omega
            rw [initMatMulWires, List.getD_eq_getElem?_getD,
              List.getElem?_append_right hgeS]
            simp only [hlenXm]
            rw [List.getElem?_eq_getElem hltY, Option.getD_some]
            simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              Nat.add_sub_cancel_left, matToVec, zeroPadMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
            have hqm : (⟨qm.val, by exact qm.isLt⟩ : Fin (m * m)) = qm := Fin.ext rfl
            rw [hqm, Equiv.symm_apply_apply]
          · simp only [matToVec, zeroPadMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
          · simp only [matToVec, zeroPadMat, Matrix.of_apply, hi, ↓reduceDIte])
    simpa [hinit_len] using hsp
  set res := restrictArithPass (2 * (m * m)) initTab C.gates
  have hpass0 := hpass 0 0
  -- Every output (i, k) for Fin m is nonzero on elementary matrices, hence maps to `some u'`
  have hout_some : ∀ i k : Fin m, ∃ u',
      res.2.getD (C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
        none = some u' ∧ u' < 2 * (m * m) + res.1.length := by
    intro i k
    let h0 : Fin m := ⟨0, by omega⟩
    let X0 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r c => if r = i ∧ c = h0 then 1 else 0
    let Y0 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r c => if r = h0 ∧ c = k then 1 else 0
    have hprod1 : (X0 * Y0) i k = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single h0]
      · simp [X0, Y0]
      · intro b _ hb; simp [X0, Y0, hb]
      · intro hnot; exact absurd (Finset.mem_univ h0) hnot
    have hce := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
      M ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
      (hcomp (zeroPadMat hm X0) (zeroPadMat hm Y0))
    rw [zeroPadMat_mul] at hce
    have hzp : (zeroPadMat hm (X0 * Y0)) ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
        ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ = 1 := by
      simp [zeroPadMat, i.isLt, k.isLt, hprod1]
    rw [hzp] at hce
    simp only [MatMulArithCirc.eval, Matrix.of_apply] at hce
    have hp := hpass X0 Y0
    have hlt : C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ <
        res.2.length := by
      rw [hp.2.1]; exact hout _ _
    have hstep := hp.2.2.2.2 _ hlt
    cases htab : res.2.getD
        (C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) none with
    | none => rw [htab] at hstep; exfalso; linarith
    | some u' => rw [htab] at hstep; exact ⟨u', rfl, hstep.1⟩
  have hWF' : (restrictMatMulArithCirc hm C).WellFormed = true := by
    simp only [MatMulArithCirc.WellFormed, restrictMatMulArithCirc, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨hpass0.2.2.1, fun i k => ?_⟩
    obtain ⟨u', hu', hult⟩ := hout_some i k
    apply decide_eq_true
    change (res.2.getD (C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) none).getD 0 < 2 * (m * m) + res.1.length
    rw [hu']
    exact hult
  have hcomp' : (restrictMatMulArithCirc hm C).ComputesMatMul := by
    intro X Y
    ext i k
    have hp := hpass X Y
    obtain ⟨u', hu', _⟩ := hout_some i k
    have hlt : C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ <
        res.2.length := by
      rw [hp.2.1]; exact hout _ _
    have hstep := hp.2.2.2.2 _ hlt
    rw [hu'] at hstep
    have hce := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
      M ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
      (hcomp (zeroPadMat hm X) (zeroPadMat hm Y))
    rw [zeroPadMat_mul] at hce
    have hzp : (zeroPadMat hm (X * Y)) ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
        ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ = (X * Y) i k := by
      simp [zeroPadMat, i.isLt, k.isLt]
    rw [hzp] at hce
    simp only [MatMulArithCirc.eval, Matrix.of_apply] at hce
    change (evalArithWiresFrom (initMatMulWires X Y) res.1).getD
      ((res.2.getD (C.outputs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
        ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) none).getD 0) 0 = (X * Y) i k
    rw [hu', Option.getD_some]
    exact hstep.2.trans hce
  exact ⟨hWF', hpass0.2.2.2.1, hcomp', hpass0.1⟩

/-- **Raz (2003) Headline Unconditional `Ω_c(n² log n)` Lower Bound (`raz03_matmul_n2_log_n_lb`):**
For EVERY matrix dimension `n ≥ 2` and EVERY scalar coefficient bound `c ≥ 1`, any well-formed
`c`-bounded general arithmetic circuit `C : MatMulArithCirc ℝ n` computing `n × n` matrix product
`X * Y` over `ℝ` satisfies:
`n² * log n ≤ 640 * C.size * log (2 * c)` and
`n² * log₂ n / (640 * log₂ (2 * c)) ≤ C.size`. -/
theorem raz03_matmul_n2_log_n_lb {n : Nat} (hn : 2 ≤ n)
    (C : MatMulArithCirc ℝ n) (hWF : C.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : C.AllSymBounded c) (hcomp : C.ComputesMatMul) :
    ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 640 * (C.size : ℝ) * Real.log (2 * c) ∧
      ((n : ℝ) ^ 2) * Real.logb 2 (n : ℝ) / (640 * Real.logb 2 (2 * c)) ≤ (C.size : ℝ) := by
  let q := Nat.log 2 n
  have hq1 : 1 ≤ q := by
    have hmono : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn
    have hlog22 : Nat.log 2 2 = 1 := by decide
    omega
  let m := 2 ^ q
  have hm1 : 1 ≤ m := Nat.one_le_pow q 2 (by decide)
  have hm_le : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    simpa [m, q, Nat.pow_succ, Nat.mul_comm] using h
  have hres := restrictMatMulArithCirc_spec hm1 hm_le C hWF c hc1 hb hcomp
  dsimp only at hres
  have hlb := (raz03_arith_pow2_lb hq1 (restrictMatMulArithCirc hm_le C) hres.1 c hc1 hres.2.1
    hres.2.2.1).1
  have hnsq_le : (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
    have hnR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast le_of_lt hn_lt
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogm : Real.log (m : ℝ) = (q : ℝ) * Real.log 2 := by simp [m, Real.log_pow]
    have hlog_lt : Real.log (n : ℝ) ≤ Real.log ((2 * m : Nat) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hn_lt)
    have h2m : Real.log ((2 * m : Nat) : ℝ) = ((q + 1 : Nat) : ℝ) * Real.log 2 := by
      have : (2 * m : Nat) = 2 ^ (q + 1) := by simp [m, Nat.pow_succ, Nat.mul_comm]
      rw [this]; simp [Real.log_pow]
    have hq_le : ((q + 1 : Nat) : ℝ) ≤ 2 * (q : ℝ) := by
      have : q + 1 ≤ 2 * q := by omega
      exact_mod_cast this
    rw [h2m] at hlog_lt
    rw [hlogm]
    calc Real.log (n : ℝ) ≤ ((q + 1 : Nat) : ℝ) * Real.log 2 := hlog_lt
      _ ≤ (2 * (q : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hq_le (le_of_lt hlog2_pos)
      _ = 2 * ((q : ℝ) * Real.log 2) := by ring
  have hsz_le : ((restrictMatMulArithCirc hm_le C).size : ℝ) ≤ (C.size : ℝ) := by
    exact_mod_cast hres.2.2.2
  have hlog2c_pos : 0 < Real.log (2 * c) := Real.log_pos (by linarith)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hmain : ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 640 * (C.size : ℝ) * Real.log (2 * c) := by
    calc ((n : ℝ) ^ 2) * Real.log (n : ℝ)
        ≤ (4 * (m : ℝ) ^ 2) * (2 * Real.log (m : ℝ)) :=
            mul_le_mul hnsq_le hlog_le hlogn_nn (by positivity)
      _ = 8 * (((m : ℝ) ^ 2) * Real.log (m : ℝ)) := by ring
      _ ≤ 8 * (80 * ((restrictMatMulArithCirc hm_le C).size : ℝ) * Real.log (2 * c)) :=
            mul_le_mul_of_nonneg_left hlb (by norm_num)
      _ = 640 * ((restrictMatMulArithCirc hm_le C).size : ℝ) * Real.log (2 * c) := by ring
      _ ≤ 640 * (C.size : ℝ) * Real.log (2 * c) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hlog2c_pos)
            exact mul_le_mul_of_nonneg_left hsz_le (by norm_num)
  exact ⟨hmain, natLog_lb_to_logb2 hc1 (by norm_num) hmain⟩

/-- Unconditional `Ω_c(n² log n)` lower bound for `c`-bounded bilinear circuits for ALL `n ≥ 2`. -/
theorem raz03_bilinear_n2_log_n_lb {n : Nat} (hn : 2 ≤ n)
    (B : BilinMatMulCirc ℝ n) (hWF : B.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : B.AllSymBounded c) (hcomp : B.ComputesMatMul) :
    ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 640 * (B.size : ℝ) * Real.log (2 * c) ∧
      ((n : ℝ) ^ 2) * Real.logb 2 (n : ℝ) / (640 * Real.logb 2 (2 * c)) ≤ (B.size : ℝ) := by
  have hsp := B.toArithCirc_spec hWF c hb
  dsimp only at hsp
  have hcompA : B.toArithCirc.ComputesMatMul := fun X Y => (hsp.2.2.2 X Y).trans (hcomp X Y)
  have hlb := raz03_matmul_n2_log_n_lb hn B.toArithCirc hsp.1 c hc1 hsp.2.2.1 hcompA
  rwa [hsp.2.1] at hlb

/-! ## Section 3: Matching `c = 1` Upper Bounds — Naive `O(n³)` & Recursive Strassen `O(n^{log₂ 7})` -/

/-- Build a chain of `len - 1` unit addition gates summing wires `base, base + 1, ..., base + len - 1`,
returning `(gates, outputWire)`. -/
def sumChainGates {R : Type} [One R] (outStart : Nat) :
    (inStart len : Nat) → List (LinFormGate R) × Nat
  | inStart, 0     => ([], inStart)
  | inStart, 1     => ([], inStart)
  | inStart, k + 2 =>
      let prev := sumChainGates outStart inStart (k + 1)
      let newWire := outStart + prev.1.length
      (prev.1 ++ [.lin 1 prev.2 1 (inStart + k + 1)], newWire)

private theorem sumChainGates_spec {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ (outStart inStart len : Nat),
      1 ≤ len →
      inStart + len ≤ outStart →
      let res := sumChainGates (R := R) outStart inStart len
      res.1.length = len - 1 ∧
      res.2 < outStart + res.1.length ∧
      linFormGatesValidFrom outStart res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded 1) ∧
      (∀ ws : List R, ws.length = outStart →
        (evalLinFormWiresFrom ws res.1).getD res.2 0 =
          ∑ j : Fin len, ws.getD (inStart + j.val) 0)
  | _, _, 0, hlen, _ => by omega
  | outStart, inStart, 1, _, hbound => by
      refine ⟨by simp [sumChainGates], by simp [sumChainGates]; omega,
        by simp [sumChainGates, linFormGatesValidFrom],
        fun g hg => by simp [sumChainGates] at hg, ?_⟩
      intro ws _
      simp [sumChainGates, evalLinFormWiresFrom]
  | outStart, inStart, k + 2, _, hbound => by
      dsimp only [sumChainGates]
      have ih := sumChainGates_spec (R := R) outStart inStart (k + 1) (by omega) (by omega)
      dsimp only at ih
      let prev := sumChainGates (R := R) outStart inStart (k + 1)
      have hlen_res :
          (prev.1 ++ [LinFormGate.lin (1 : R) prev.2 1 (inStart + k + 1)]).length = k + 1 := by
        simp [prev, ih.1]
      refine ⟨hlen_res, ?_, ?_, ?_, ?_⟩
      · change outStart + prev.1.length < outStart + (prev.1 ++ [_]).length
        rw [hlen_res, ih.1]; omega
      · change linFormGatesValidFrom outStart (prev.1 ++ [_]) = true
        rw [linFormGatesValidFrom_append]
        simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨ih.2.2.1, ih.2.1, by omega⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact ih.2.2.2.1 g hg
        · exact ⟨by simp, by simp⟩
      · intro ws hws_len
        change (evalLinFormWiresFrom ws
          (prev.1 ++ [LinFormGate.lin (1 : R) prev.2 1 (inStart + k + 1)])).getD
          (outStart + prev.1.length) 0 = _
        simp only [evalLinFormWiresFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set ws1 := evalLinFormWiresFrom ws prev.1
        have hws1_len : ws1.length = outStart + prev.1.length := by
          have hl : ∀ (w : List R) (gs : List (LinFormGate R)),
              (evalLinFormWiresFrom w gs).length = w.length + gs.length := by
            intro w gs; induction gs generalizing w with
            | nil => simp [evalLinFormWiresFrom]
            | cons g gs ihg =>
                rcases g with ⟨α, u, β, v⟩
                simp only [evalLinFormWiresFrom, List.foldl_cons, List.length_cons]
                change (evalLinFormWiresFrom _ gs).length = _
                rw [ihg, List.length_append, List.length_singleton]; omega
          rw [show ws1 = evalLinFormWiresFrom ws prev.1 from rfl, hl, hws_len]
        have hpref : ws1.getD (inStart + k + 1) 0 = ws.getD (inStart + k + 1) 0 := by
          have hp : ∀ (w : List R) (gs : List (LinFormGate R)) {idx : Nat},
              idx < w.length → (evalLinFormWiresFrom w gs).getD idx 0 = w.getD idx 0 := by
            intro w gs; induction gs generalizing w with
            | nil => intro _ _; rfl
            | cons g gs ihg =>
                intro idx hidx
                rcases g with ⟨α, u, β, v⟩
                simp only [evalLinFormWiresFrom, List.foldl_cons]
                change (evalLinFormWiresFrom _ gs).getD idx 0 = _
                rw [ihg _ (by simp; omega), list_getD_append_left'' w _ 0 hidx]
          exact hp ws prev.1 (by omega)
        change (ws1 ++ [1 * ws1.getD prev.2 0 + 1 * ws1.getD (inStart + k + 1) 0]).getD
          (outStart + prev.1.length) 0 = _
        rw [← hws1_len, list_getD_snoc_self'', one_mul, one_mul, hpref,
          ih.2.2.2.2 ws hws_len, Fin.sum_univ_castSucc (n := k + 1)]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_assoc]

/-- Concatenate `count` consecutive sum chains of length `n` starting at `outBase`, computing
each output entry `(X * Y) i k = ∑_j X_{i,j} * Y_{j,k}`. -/
def buildNaiveOutGates {R : Type} [One R] (n : Nat) :
    (outCur inCur count : Nat) → List (LinFormGate R) × List Nat
  | _, _, 0 => ([], [])
  | outCur, inCur, c + 1 =>
      let ch := sumChainGates (R := R) outCur inCur n
      let rest := buildNaiveOutGates n (outCur + ch.1.length) (inCur + n) c
      (ch.1 ++ rest.1, ch.2 :: rest.2)

private theorem buildNaiveOutGates_spec {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : Nat) (hn : 1 ≤ n) :
    ∀ (outCur inCur count : Nat),
      inCur + count * n ≤ outCur →
      let res := buildNaiveOutGates (R := R) n outCur inCur count
      res.1.length = count * (n - 1) ∧
      res.2.length = count ∧
      linFormGatesValidFrom outCur res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded 1) ∧
      (∀ p < count, res.2.getD p 0 < outCur + res.1.length) ∧
      (∀ ws : List R, ws.length = outCur →
        ∀ p < count,
          (evalLinFormWiresFrom ws res.1).getD (res.2.getD p 0) 0 =
            ∑ j : Fin n, ws.getD (inCur + p * n + j.val) 0)
  | _, _, 0, _ => by
      refine ⟨by simp [buildNaiveOutGates], by simp [buildNaiveOutGates],
        by simp [buildNaiveOutGates, linFormGatesValidFrom],
        fun g hg => by simp [buildNaiveOutGates] at hg,
        fun p hp => by omega, fun _ _ p hp => by omega⟩
  | outCur, inCur, c + 1, hbound => by
      dsimp only [buildNaiveOutGates]
      let ch := sumChainGates (R := R) outCur inCur n
      have hch := sumChainGates_spec (R := R) outCur inCur n hn (by nlinarith)
      dsimp only at hch
      let rest := buildNaiveOutGates (R := R) n (outCur + ch.1.length) (inCur + n) c
      have ih := buildNaiveOutGates_spec (R := R) n hn (outCur + ch.1.length) (inCur + n) c
        (by nlinarith)
      dsimp only at ih
      have hlen : (ch.1 ++ rest.1).length = (c + 1) * (n - 1) := by
        rw [List.length_append, hch.1, ih.1]; ring
      refine ⟨hlen, by change (ch.2 :: rest.2).length = c + 1; rw [List.length_cons, ih.2.1],
        ?_, ?_, ?_, ?_⟩
      · change linFormGatesValidFrom outCur (ch.1 ++ rest.1) = true
        rw [linFormGatesValidFrom_append]
        have hv1 : linFormGatesValidFrom outCur ch.1 = true := hch.2.2.1
        have hv2 : linFormGatesValidFrom (outCur + ch.1.length) rest.1 = true := ih.2.2.1
        rw [hv1, hv2]; rfl
      · intro g hg
        simp only [List.mem_append] at hg
        rcases hg with hg | hg
        · exact hch.2.2.2.1 g hg
        · exact ih.2.2.2.1 g hg
      · intro p hp
        cases p with
        | zero =>
            change (ch.2 :: rest.2).getD 0 0 < outCur + (ch.1 ++ rest.1).length
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              Option.getD_some, List.length_append]
            have h1 : ch.2 < outCur + ch.1.length := hch.2.1
            omega
        | succ p =>
            change (ch.2 :: rest.2).getD (p + 1) 0 < outCur + (ch.1 ++ rest.1).length
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.length_append]
            have h : rest.2.getD p 0 < outCur + ch.1.length + rest.1.length :=
              ih.2.2.2.2.1 p (by omega)
            simp only [List.getD_eq_getElem?_getD] at h
            omega
      · intro ws hws_len p hp
        change (evalLinFormWiresFrom ws (ch.1 ++ rest.1)).getD
          ((ch.2 :: rest.2).getD p 0) 0 = _
        simp only [evalLinFormWiresFrom, List.foldl_append]
        set ws1 := evalLinFormWiresFrom ws ch.1
        have hws1_len : ws1.length = outCur + ch.1.length := by
          have hl : ∀ (w : List R) (gs : List (LinFormGate R)),
              (evalLinFormWiresFrom w gs).length = w.length + gs.length := by
            intro w gs; induction gs generalizing w with
            | nil => simp [evalLinFormWiresFrom]
            | cons g gs ihg =>
                rcases g with ⟨α, u, β, v⟩
                simp only [evalLinFormWiresFrom, List.foldl_cons, List.length_cons]
                change (evalLinFormWiresFrom _ gs).length = _
                rw [ihg, List.length_append, List.length_singleton]; omega
          rw [show ws1 = evalLinFormWiresFrom ws ch.1 from rfl, hl, hws_len]
        have hpref : ∀ (w : List R) (gs : List (LinFormGate R)) {idx : Nat},
            idx < w.length → (evalLinFormWiresFrom w gs).getD idx 0 = w.getD idx 0 := by
          intro w gs; induction gs generalizing w with
          | nil => intro _ _; rfl
          | cons g gs ihg =>
              intro idx hidx
              rcases g with ⟨α, u, β, v⟩
              simp only [evalLinFormWiresFrom, List.foldl_cons]
              change (evalLinFormWiresFrom _ gs).getD idx 0 = _
              rw [ihg _ (by simp; omega), list_getD_append_left'' w _ 0 hidx]
        cases p with
        | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              Nat.zero_mul, Nat.add_zero]
            change (evalLinFormWiresFrom ws1 rest.1).getD ch.2 0 = _
            rw [hpref ws1 rest.1 (by rw [hws1_len]; exact hch.2.1)]
            exact hch.2.2.2.2 ws hws_len
        | succ p =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            change (evalLinFormWiresFrom ws1 rest.1).getD (rest.2.getD p 0) 0 = _
            rw [ih.2.2.2.2.2 ws1 hws1_len p (by omega)]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hidx_eq : inCur + n + p * n + j.val = inCur + (p + 1) * n + j.val := by ring
            rw [hidx_eq]
            exact hpref ws ch.1 (by have := j.isLt; nlinarith)

/-- **Naive `O(n³)` Unit-Coefficient Bilinear Matrix-Multiplication Circuit
(`naiveMatMulCircuit n`):**
Uses `0` left linear gates, `0` right linear gates, `n³` multiplication gates `X_{i,j} * Y_{j,k}`,
and `n² * (n - 1)` unit addition gates (total size `n³ + n² (n - 1) ≤ 2 n³`, `c = 1`). -/
def naiveMatMulCircuit (n : Nat) : BilinMatMulCirc ℝ n :=
  let M := (n * n) * n
  let outRes := buildNaiveOutGates (R := ℝ) n M 0 (n * n)
  { numMul := M
    leftCirc :=
      { gates := []
        outputs := fun t =>
          let pk := finProdFinEquiv.symm t
          let ik := finProdFinEquiv.symm pk.1
          (finProdFinEquiv (ik.1, pk.2)).val }
    rightCirc :=
      { gates := []
        outputs := fun t =>
          let pk := finProdFinEquiv.symm t
          let ik := finProdFinEquiv.symm pk.1
          (finProdFinEquiv (pk.2, ik.2)).val }
    outCirc :=
      { gates := outRes.1
        outputs := fun p => outRes.2.getD p.val 0 } }

/-- Specification of `naiveMatMulCircuit n`: well-formed, unit-bounded (`c = 1`), computes `X * Y`,
and achieves exact size `n ^ 3 + n ^ 2 * (n - 1) ≤ 2 * n ^ 3` for every `n ≥ 1`. -/
theorem naiveMatMulCircuit_spec {n : Nat} (hn : 1 ≤ n) :
    let B := naiveMatMulCircuit n
    B.WellFormed = true ∧
    B.AllSymBounded 1 ∧
    B.ComputesMatMul ∧
    B.numMul = n ^ 3 ∧
    B.size = n ^ 3 + n ^ 2 * (n - 1) ∧
    B.size ≤ 2 * n ^ 3 := by
  have hout := buildNaiveOutGates_spec (R := ℝ) n hn ((n * n) * n) 0 (n * n) (by simp)
  dsimp only at hout
  have hWF : (naiveMatMulCircuit n).WellFormed = true := by
    simp only [BilinMatMulCirc.WellFormed, naiveMatMulCircuit, LinFormCirc.WellFormed,
      linFormGatesValidFrom, List.length_nil, Nat.add_zero, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨⟨fun _ => decide_eq_true (Fin.isLt _), fun _ => decide_eq_true (Fin.isLt _)⟩,
      ⟨hout.2.2.1, fun p => decide_eq_true (hout.2.2.2.2.1 p.val p.isLt)⟩⟩
  have hbnd : (naiveMatMulCircuit n).AllSymBounded 1 := by
    refine ⟨fun g hg => by simp [naiveMatMulCircuit] at hg,
      fun g hg => by simp [naiveMatMulCircuit] at hg, hout.2.2.2.1⟩
  have hcomp : (naiveMatMulCircuit n).ComputesMatMul := by
    intro X Y
    ext i k
    simp only [BilinMatMulCirc.eval, vecToMat, Matrix.of_apply, naiveMatMulCircuit,
      LinFormCirc.evalVec]
    set p := finProdFinEquiv (i, k)
    let prodVec : Fin ((n * n) * n) → ℝ := fun t =>
      (evalLinFormWiresFrom (initWireVals (matToVec X)) []).getD
        (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1,
          (finProdFinEquiv.symm t).2)).val 0 *
      (evalLinFormWiresFrom (initWireVals (matToVec Y)) []).getD
        (finProdFinEquiv ((finProdFinEquiv.symm t).2,
          (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2)).val 0
    have hev := hout.2.2.2.2.2 (initWireVals prodVec) (by simp [initWireVals]) p.val p.isLt
    rw [hev, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : 0 + p.val * n + j.val = (finProdFinEquiv (p, j)).val := by
      simp [finProdFinEquiv]; ring
    have hlt : 0 + p.val * n + j.val < (n * n) * n := by
      rw [hidx]; exact (finProdFinEquiv (p, j)).isLt
    have hlen : (initWireVals prodVec).length = (n * n) * n := by simp [initWireVals]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hlt), Option.getD_some]
    simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hfin : (⟨0 + p.val * n + j.val, hlt⟩ : Fin ((n * n) * n)) = finProdFinEquiv (p, j) :=
      Fin.ext hidx
    rw [hfin]
    simp only [prodVec, evalLinFormWiresFrom, List.foldl_nil, Equiv.symm_apply_apply, p]
    have hXget : (initWireVals (matToVec X)).getD (finProdFinEquiv (i, j)).val 0 = X i j := by
      have hl : (initWireVals (matToVec X)).length = n * n := by simp [initWireVals]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hl.symm ▸ (finProdFinEquiv (i, j)).isLt), Option.getD_some]
      simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk, matToVec]
      have heq : (⟨(finProdFinEquiv (i, j)).val, (finProdFinEquiv (i, j)).isLt⟩ : Fin (n * n)) =
          finProdFinEquiv (i, j) := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
    have hYget : (initWireVals (matToVec Y)).getD (finProdFinEquiv (j, k)).val 0 = Y j k := by
      have hl : (initWireVals (matToVec Y)).length = n * n := by simp [initWireVals]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hl.symm ▸ (finProdFinEquiv (j, k)).isLt), Option.getD_some]
      simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk, matToVec]
      have heq : (⟨(finProdFinEquiv (j, k)).val, (finProdFinEquiv (j, k)).isLt⟩ : Fin (n * n)) =
          finProdFinEquiv (j, k) := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
    rw [hXget, hYget]
  have hM : (naiveMatMulCircuit n).numMul = n ^ 3 := by
    simp [naiveMatMulCircuit]; ring
  have hS : (naiveMatMulCircuit n).size = n ^ 3 + n ^ 2 * (n - 1) := by
    simp only [BilinMatMulCirc.size, naiveMatMulCircuit, LinFormCirc.size, List.length_nil,
      Nat.zero_add, hout.1]
    ring
  have hS2 : (naiveMatMulCircuit n).size ≤ 2 * n ^ 3 := by
    rw [hS]
    have h1 : n ^ 2 * (n - 1) ≤ n ^ 3 := by
      have : n ^ 3 = n ^ 2 * n := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
    omega
  exact ⟨hWF, hbnd, hcomp, hM, hS, hS2⟩

/-! ### Recursive Strassen `O(n^{log₂ 7})` Unit-Coefficient Bilinear Circuit -/

/-- Emit `H` unit linear gates `.lin 1 (u p) sgn (v p)` for `p : Fin H`, computing block sum or
difference `u + sgn * v` starting at wire offset `base`. -/
def blockPairGates {R : Type} [One R] {H : Nat} (sgn : R) (u v : Fin H → Nat) :
    List (LinFormGate R) :=
  (List.finRange H).map fun p => LinFormGate.lin 1 (u p) sgn (v p)

private theorem blockPairGates_spec {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {H : Nat} (sgn : R) (hsgn : |sgn| ≤ 1) (base : Nat) (u v : Fin H → Nat)
    (hu : ∀ p : Fin H, u p < base) (hv : ∀ p : Fin H, v p < base) :
    let gs := blockPairGates sgn u v
    gs.length = H ∧
    linFormGatesValidFrom base gs = true ∧
    (∀ g ∈ gs, g.SymBounded 1) ∧
    (∀ (ws : List R) (xu xv : Fin H → R),
      ws.length = base →
      (∀ p : Fin H, ws.getD (u p) 0 = xu p) →
      (∀ p : Fin H, ws.getD (v p) 0 = xv p) →
      ∀ p : Fin H, (evalLinFormWiresFrom ws gs).getD (base + p.val) 0 = xu p + sgn * xv p) := by
  have hlen : (blockPairGates sgn u v).length = H := by simp [blockPairGates]
  have hval : linFormGatesValidFrom base (blockPairGates sgn u v) = true := by
    have hsub : ∀ (off : Nat) (xs : List (Fin H)), base ≤ off →
        linFormGatesValidFrom off (xs.map fun p => LinFormGate.lin (1 : R) (u p) sgn (v p)) = true := by
      intro off xs hoff
      induction xs generalizing off with
      | nil => rfl
      | cons p xs ih =>
          simp only [List.map_cons, linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨⟨lt_of_lt_of_le (hu p) hoff, lt_of_lt_of_le (hv p) hoff⟩, ih (off + 1) (by omega)⟩
    exact hsub base (List.finRange H) le_rfl
  have hbnd : ∀ g ∈ blockPairGates sgn u v, g.SymBounded 1 := by
    intro g hg
    simp only [blockPairGates, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨p, rfl⟩ := hg
    exact ⟨by simp, hsgn⟩
  have heval : ∀ (ws : List R) (xu xv : Fin H → R),
      ws.length = base →
      (∀ p : Fin H, ws.getD (u p) 0 = xu p) →
      (∀ p : Fin H, ws.getD (v p) 0 = xv p) →
      ∀ p : Fin H, (evalLinFormWiresFrom ws (blockPairGates sgn u v)).getD (base + p.val) 0 =
        xu p + sgn * xv p := by
    intro ws xu xv hws_len hxu hxv p
    have hstep : ∀ (wcur : List R) (xs : List (Fin H)),
        (∀ q : Fin H, u q < wcur.length ∧ v q < wcur.length ∧
          wcur.getD (u q) 0 = xu q ∧ wcur.getD (v q) 0 = xv q) →
        ∀ (idx : Nat) (hidx : idx < xs.length),
          (evalLinFormWiresFrom wcur (xs.map fun q => LinFormGate.lin (1 : R) (u q) sgn (v q))).getD
            (wcur.length + idx) 0 = xu (xs[idx]'hidx) + sgn * xv (xs[idx]'hidx) := by
      intro wcur xs hwcur idx hidx
      induction xs generalizing wcur idx with
      | nil => simp at hidx
      | cons q xs ih =>
          simp only [List.map_cons, evalLinFormWiresFrom, List.foldl_cons]
          set w1 := wcur ++ [1 * wcur.getD (u q) 0 + sgn * wcur.getD (v q) 0]
          cases idx with
          | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              have hpref : ∀ (w : List R) (gs : List (LinFormGate R)) {i : Nat},
                  i < w.length → (evalLinFormWiresFrom w gs).getD i 0 = w.getD i 0 := by
                intro w gs; induction gs generalizing w with
                | nil => intro _ _; rfl
                | cons g gs ihg =>
                    intro i hi; rcases g with ⟨α, a, β, b⟩
                    simp only [evalLinFormWiresFrom, List.foldl_cons]
                    change (evalLinFormWiresFrom _ gs).getD i 0 = _
                    rw [ihg _ (by simp; omega), list_getD_append_left'' w _ 0 hi]
              change (evalLinFormWiresFrom w1 _).getD wcur.length 0 = _
              rw [hpref w1 _ (by simp [w1]), show w1 = _ from rfl, list_getD_snoc_self'',
                one_mul, (hwcur q).2.2.1, (hwcur q).2.2.2]
          | succ idx =>
              have hidx' : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
              have hw1_len : w1.length = wcur.length + 1 := by simp [w1]
              have hw1_inv : ∀ q' : Fin H, u q' < w1.length ∧ v q' < w1.length ∧
                  w1.getD (u q') 0 = xu q' ∧ w1.getD (v q') 0 = xv q' := fun q' => by
                have h' := hwcur q'
                refine ⟨by omega, by omega, ?_, ?_⟩
                · rw [show w1 = wcur ++ _ from rfl, list_getD_append_left'' wcur _ 0 h'.1, h'.2.2.1]
                · rw [show w1 = wcur ++ _ from rfl, list_getD_append_left'' wcur _ 0 h'.2.1, h'.2.2.2]
              have hrec := ih w1 hw1_inv idx hidx'
              rw [hw1_len, Nat.add_assoc, Nat.add_comm 1 idx] at hrec
              exact hrec
    have h := hstep ws (List.finRange H)
      (fun q => ⟨hws_len.symm ▸ hu q, hws_len.symm ▸ hv q, hxu q, hxv q⟩) p.val (by simp [p.isLt])
    simpa [hws_len, blockPairGates, List.getElem_finRange] using h
  exact ⟨hlen, hval, hbnd, heval⟩

/-- Remap a `LinFormCirc R K M` to operate on arbitrary earlier input wires `inMap : Fin K → Nat`,
placing its gates starting at wire index `base`. -/
def applyLinCirc {R : Type} {K M : Nat} (base : Nat) (inMap : Fin K → Nat)
    (L : LinFormCirc R K M) : List (LinFormGate R) × (Fin M → Nat) :=
  let f : Nat → Nat := fun w =>
    if hw : w < K then inMap ⟨w, hw⟩ else base + (w - K)
  (L.gates.map (remapLinGate f), fun t => f (L.outputs t))

private theorem applyLinCirc_spec {R : Type} [CommRing R] [LinearOrder R]
    {K M : Nat} (base : Nat) (inMap : Fin K → Nat) (L : LinFormCirc R K M)
    (hWF : L.WellFormed = true) (c : R) (hb : L.AllSymBounded c)
    (hin : ∀ i : Fin K, inMap i < base) :
    let res := applyLinCirc base inMap L
    res.1.length = L.size ∧
    (∀ t : Fin M, res.2 t < base + res.1.length) ∧
    linFormGatesValidFrom base res.1 = true ∧
    (∀ g ∈ res.1, g.SymBounded c) ∧
    (∀ (ws : List R) (x : Fin K → R),
      ws.length = base →
      (∀ i : Fin K, ws.getD (inMap i) 0 = x i) →
      ∀ t : Fin M, (evalLinFormWiresFrom ws res.1).getD (res.2 t) 0 = L.evalVec x t) := by
  simp only [LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  let f : Nat → Nat := fun w => if hw : w < K then inMap ⟨w, hw⟩ else base + (w - K)
  have hf_lt : ∀ (s w : Nat), w < K + s → f w < base + s := fun s w hw => by
    dsimp only [f]
    split_ifs with h
    · exact lt_of_lt_of_le (hin ⟨w, h⟩) (Nat.le_add_right _ _)
    · omega
  have hlen : (applyLinCirc base inMap L).1.length = L.size := by
    simp [applyLinCirc, LinFormCirc.size]
  have hout : ∀ t : Fin M, (applyLinCirc base inMap L).2 t < base + (applyLinCirc base inMap L).1.length := by
    intro t; rw [hlen]; exact hf_lt L.gates.length (L.outputs t) (hWF.2 t)
  have hval : linFormGatesValidFrom base (applyLinCirc base inMap L).1 = true := by
    have hsub : ∀ (k0 : Nat) (gs : List (LinFormGate R)),
        linFormGatesValidFrom (K + k0) gs = true →
        linFormGatesValidFrom (base + k0) (gs.map (remapLinGate f)) = true := by
      intro k0 gs
      induction gs generalizing k0 with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro hv
          rcases g with ⟨α, u, β, v⟩
          simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
            decide_eq_true_eq] at hv
          simp only [List.map_cons, linFormGatesValidFrom, remapLinGate, LinFormGate.valid,
            Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hf_lt k0 u hv.1.1, hf_lt k0 v hv.1.2⟩, ?_⟩
          have hv2 : linFormGatesValidFrom (K + (k0 + 1)) gs = true := by
            simpa [Nat.add_assoc] using hv.2
          simpa [Nat.add_assoc] using ih (k0 + 1) hv2
    simpa [applyLinCirc] using hsub 0 L.gates (by simpa using hWF.1)
  have hbnd : ∀ g ∈ (applyLinCirc base inMap L).1, g.SymBounded c := by
    intro g hg
    simp only [applyLinCirc, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have hgb := hb g' hg'
    rcases g' with ⟨α, u, β, v⟩
    simpa [LinFormGate.SymBounded, LinFormGate.coeffL, LinFormGate.coeffR, remapLinGate] using hgb
  have heval : ∀ (ws : List R) (x : Fin K → R),
      ws.length = base →
      (∀ i : Fin K, ws.getD (inMap i) 0 = x i) →
      ∀ t : Fin M, (evalLinFormWiresFrom ws (applyLinCirc base inMap L).1).getD
        ((applyLinCirc base inMap L).2 t) 0 = L.evalVec x t := by
    intro ws x hws_len hws_in t
    have hsim : ∀ (k0 : Nat) (wsA wsL : List R) (gs : List (LinFormGate R)),
        wsA.length = base + k0 →
        wsL.length = K + k0 →
        linFormGatesValidFrom (K + k0) gs = true →
        (∀ w < K + k0, wsA.getD (f w) 0 = wsL.getD w 0 ∧ f w < wsA.length) →
        ∀ w < K + k0 + gs.length,
          (evalLinFormWiresFrom wsA (gs.map (remapLinGate f))).getD (f w) 0 =
            (evalLinFormWiresFrom wsL gs).getD w 0 := by
      intro k0 wsA wsL gs
      induction gs generalizing k0 wsA wsL with
      | nil =>
          intro _ _ _ hmatch w hw
          exact (hmatch w (by simpa using hw)).1
      | cons g gs ih =>
          intro hlenA hlenL hv hmatch w hw
          rcases g with ⟨α, u, β, v⟩
          simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
            decide_eq_true_eq] at hv
          simp only [List.map_cons, remapLinGate, evalLinFormWiresFrom, List.foldl_cons]
          set valA := α * wsA.getD (f u) 0 + β * wsA.getD (f v) 0
          set valL := α * wsL.getD u 0 + β * wsL.getD v 0
          have hvalEq : valA = valL := by
            simp only [valA, valL, (hmatch u hv.1.1).1, (hmatch v hv.1.2).1]
          set wsA1 := wsA ++ [valA]
          set wsL1 := wsL ++ [valL]
          have hmatch1 : ∀ w' < K + (k0 + 1), wsA1.getD (f w') 0 = wsL1.getD w' 0 ∧
              f w' < wsA1.length := fun w' hw' => by
            by_cases hlt : w' < K + k0
            · have hm := hmatch w' hlt
              refine ⟨?_, by simp [wsA1]; omega⟩
              rw [show wsA1 = _ from rfl, show wsL1 = _ from rfl,
                list_getD_append_left'' wsA _ 0 hm.2,
                list_getD_append_left'' wsL _ 0 (hlenL ▸ hlt), hm.1]
            · have heq : w' = K + k0 := by omega
              have hfw : f w' = base + k0 := by
                rw [heq]; dsimp only [f]
                rw [dite_eq_right_iff.mpr (by omega)]; omega
              rw [hfw]
              refine ⟨?_, by simp [wsA1, hlenA]⟩
              rw [show wsA1 = _ from rfl, ← hlenA, list_getD_snoc_self'',
                show wsL1 = _ from rfl, heq, ← hlenL, list_getD_snoc_self'', hvalEq]
          have hv2 : linFormGatesValidFrom (K + (k0 + 1)) gs = true := by
            simpa [Nat.add_assoc] using hv.2
          have hw' : w < K + (k0 + 1) + gs.length := by simp only [List.length_cons] at hw; omega
          exact ih (k0 + 1) wsA1 wsL1 (by simp [wsA1, hlenA]; omega)
            (by simp [wsL1, hlenL]; omega) hv2 hmatch1 w hw'
    exact hsim 0 ws (initWireVals x) L.gates (by simpa using hws_len)
      (by simp [initWireVals]) (by simpa using hWF.1)
      (by
        intro w hw
        have hwK : w < K := by omega
        have hfw : f w = inMap ⟨w, hwK⟩ := by simp [f, hwK]
        rw [hfw]
        refine ⟨?_, hws_len.symm ▸ hin ⟨w, hwK⟩⟩
        rw [hws_in ⟨w, hwK⟩]
        have hl : (initWireVals x).length = K := by simp [initWireVals]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ hwK), Option.getD_some]
        simp [initWireVals, List.getElem_finRange])
      (L.outputs t) (by simpa using hWF.2 t)
  exact ⟨hlen, hout, hval, hbnd, heval⟩

/-- Extract one of the four `h × h` quadrant submatrices of a `2h × 2h` matrix (`h = 2^q`),
indexed by `(rb, cb) : Bool × Bool`. -/
def quadBlock {R : Type} (q : Nat) (rb cb : Bool)
    (M : Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) R) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) R :=
  let h := 2 ^ q
  have h2 : 2 ^ (q + 1) = h + h := by rw [Nat.pow_succ, Nat.mul_two]
  Matrix.of fun i j =>
    M ⟨(if rb then h else 0) + i.val, by split_ifs <;> omega⟩
      ⟨(if cb then h else 0) + j.val, by split_ifs <;> omega⟩

/-- Flattened wire-index embedding of quadrant `(rb, cb)` (`Fin (h * h) → Nat`) into the
`4 * h²` input wires of a `2h × 2h` matrix (`h = 2^q`). -/
def quadWireMap (q : Nat) (rb cb : Bool) : Fin (2 ^ q * 2 ^ q) → Nat :=
  let h := 2 ^ q
  have h2 : 2 ^ (q + 1) = h + h := by rw [Nat.pow_succ, Nat.mul_two]
  fun p =>
    let ij := finProdFinEquiv.symm p
    (finProdFinEquiv
      ((⟨(if rb then h else 0) + ij.1.val, by split_ifs <;> omega⟩ : Fin (2 ^ (q + 1))),
       (⟨(if cb then h else 0) + ij.2.val, by split_ifs <;> omega⟩ : Fin (2 ^ (q + 1))))).val

private theorem quadBlock_mul {R : Type} [CommRing R] (q : Nat) (rb cb : Bool)
    (X Y : Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) R) :
    quadBlock q rb cb (X * Y) =
      quadBlock q rb false X * quadBlock q false cb Y +
      quadBlock q rb true X * quadBlock q true cb Y := by
  let h := 2 ^ q
  have h2 : 2 ^ (q + 1) = h + h := by rw [Nat.pow_succ, Nat.mul_two]
  ext i k
  simp only [quadBlock, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  let e : Fin (h + h) ≃ Fin (2 ^ (q + 1)) := finCongr h2.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hjlt : j.val < h := j.isLt
    have hj : e (Fin.castAdd h j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [e])
    rw [hj]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hjlt : j.val < h := j.isLt
    have hj : e (Fin.natAdd h j) = ⟨h + j.val, by omega⟩ := Fin.ext (by simp [e]; omega)
    rw [hj]
    simp only [↓reduceIte, h]

/-- Concatenate seven shifted copies of a linear circuit `L`, starting at wire offsets
`base + k * L.size` for `k = 0, ..., 6`. -/
def strassenSevenGates {R : Type} {K M : Nat} (base : Nat)
    (inF : Fin 7 → Fin K → Nat) (L : LinFormCirc R K M) : List (LinFormGate R) :=
  (applyLinCirc (base + 0 * L.size) (inF 0) L).1 ++
  (applyLinCirc (base + 1 * L.size) (inF 1) L).1 ++
  (applyLinCirc (base + 2 * L.size) (inF 2) L).1 ++
  (applyLinCirc (base + 3 * L.size) (inF 3) L).1 ++
  (applyLinCirc (base + 4 * L.size) (inF 4) L).1 ++
  (applyLinCirc (base + 5 * L.size) (inF 5) L).1 ++
  (applyLinCirc (base + 6 * L.size) (inF 6) L).1

/-- Left-side input wire maps for Strassen's 7 recursive products (`q → q + 1`). -/
def strassenInL (q : Nat) : Fin 7 → Fin (2 ^ q * 2 ^ q) → Nat :=
  let H := 2 ^ q * 2 ^ q
  let N := 2 ^ (q + 1) * 2 ^ (q + 1)
  fun idx p =>
    match idx.val with
    | 0 => N + p.val
    | 1 => N + H + p.val
    | 2 => quadWireMap q false false p
    | 3 => quadWireMap q true true p
    | 4 => N + 2 * H + p.val
    | 5 => N + 3 * H + p.val
    | _ => N + 4 * H + p.val

/-- Right-side input wire maps for Strassen's 7 recursive products (`q → q + 1`). -/
def strassenInR (q : Nat) : Fin 7 → Fin (2 ^ q * 2 ^ q) → Nat :=
  let H := 2 ^ q * 2 ^ q
  let N := 2 ^ (q + 1) * 2 ^ (q + 1)
  fun idx p =>
    match idx.val with
    | 0 => N + p.val
    | 1 => quadWireMap q false false p
    | 2 => N + H + p.val
    | 3 => N + 2 * H + p.val
    | 4 => quadWireMap q true true p
    | 5 => N + 3 * H + p.val
    | _ => N + 4 * H + p.val

/-- Output-side input wire maps for Strassen's 7 recursive products (`Fin 7 × Fin M → Fin (7 * M)`). -/
def strassenInO (M : Nat) : Fin 7 → Fin M → Nat :=
  fun idx t => (finProdFinEquiv (idx, t)).val

/-- Output wire maps for Strassen's 7 recursive sub-products `P₁, ..., P₇` before block combination. -/
def strassenOutP {q : Nat} (S : BilinMatMulCirc ℝ (2 ^ q)) :
    Fin 7 → Fin (2 ^ q * 2 ^ q) → Nat :=
  fun idx p =>
    (applyLinCirc (7 * S.numMul + idx.val * S.outCirc.size)
      (strassenInO S.numMul idx) S.outCirc).2 p

/-- One recursive Strassen step lifting any `2^q × 2^q` bilinear matrix-multiplication circuit `S`
to a `2^(q+1) × 2^(q+1)` bilinear circuit using `7 * S.numMul` multiplications and `18 * 4^q`
additional unit `{+1, -1}` linear combination gates. -/
def strassenStep {q : Nat} (S : BilinMatMulCirc ℝ (2 ^ q)) : BilinMatMulCirc ℝ (2 ^ (q + 1)) :=
  let h := 2 ^ q
  let H := h * h
  let N := 2 ^ (q + 1) * 2 ^ (q + 1)
  let M := S.numMul
  let w00 := quadWireMap q false false
  let w01 := quadWireMap q false true
  let w10 := quadWireMap q true false
  let w11 := quadWireMap q true true
  let gL1 := blockPairGates (1 : ℝ) w00 w11
  let gL2 := blockPairGates (1 : ℝ) w10 w11
  let gL5 := blockPairGates (1 : ℝ) w00 w01
  let gL6 := blockPairGates (-1 : ℝ) w10 w00
  let gL7 := blockPairGates (-1 : ℝ) w01 w11
  let baseL0 := N + 5 * H
  let gsL := (gL1 ++ gL2 ++ gL5 ++ gL6 ++ gL7) ++
    strassenSevenGates baseL0 (strassenInL q) S.leftCirc
  let outL : Fin (7 * M) → Nat := fun t =>
    let kt := finProdFinEquiv.symm t
    (applyLinCirc (baseL0 + kt.1.val * S.leftCirc.size) (strassenInL q kt.1) S.leftCirc).2 kt.2
  let gR1 := blockPairGates (1 : ℝ) w00 w11
  let gR3 := blockPairGates (-1 : ℝ) w01 w11
  let gR4 := blockPairGates (-1 : ℝ) w10 w00
  let gR6 := blockPairGates (1 : ℝ) w00 w01
  let gR7 := blockPairGates (1 : ℝ) w10 w11
  let baseR0 := N + 5 * H
  let gsR := (gR1 ++ gR3 ++ gR4 ++ gR6 ++ gR7) ++
    strassenSevenGates baseR0 (strassenInR q) S.rightCirc
  let outR : Fin (7 * M) → Nat := fun t =>
    let kt := finProdFinEquiv.symm t
    (applyLinCirc (baseR0 + kt.1.val * S.rightCirc.size) (strassenInR q kt.1) S.rightCirc).2 kt.2
  let baseO0 := 7 * M
  let outP := strassenOutP S
  let baseComb := baseO0 + 7 * S.outCirc.size
  let gC0 := blockPairGates (1 : ℝ) (outP 0) (outP 3)
  let gC1 := blockPairGates (-1 : ℝ) (fun p => baseComb + p.val) (outP 4)
  let gC2 := blockPairGates (1 : ℝ) (fun p => baseComb + H + p.val) (outP 6)
  let gC3 := blockPairGates (1 : ℝ) (outP 2) (outP 4)
  let gC4 := blockPairGates (1 : ℝ) (outP 1) (outP 3)
  let gC5 := blockPairGates (-1 : ℝ) (outP 0) (outP 1)
  let gC6 := blockPairGates (1 : ℝ) (fun p => baseComb + 5 * H + p.val) (outP 2)
  let gC7 := blockPairGates (1 : ℝ) (fun p => baseComb + 6 * H + p.val) (outP 5)
  let gsO := strassenSevenGates baseO0 (strassenInO M) S.outCirc ++
    (gC0 ++ gC1 ++ gC2 ++ gC3 ++ gC4 ++ gC5 ++ gC6 ++ gC7)
  let outZ : Fin N → Nat := fun p =>
    let ij := finProdFinEquiv.symm p
    let i' : Fin h := ⟨ij.1.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let j' : Fin h := ⟨ij.2.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let subP := (finProdFinEquiv (i', j')).val
    if ij.1.val < h then
      if ij.2.val < h then baseComb + 2 * H + subP
      else baseComb + 3 * H + subP
    else
      if ij.2.val < h then baseComb + 4 * H + subP
      else baseComb + 7 * H + subP
  { numMul := 7 * M
    leftCirc := { gates := gsL, outputs := outL }
    rightCirc := { gates := gsR, outputs := outR }
    outCirc := { gates := gsO, outputs := outZ } }

/-- **Recursive Strassen `O(n^{log₂ 7})` Unit-Coefficient Bilinear Circuit
(`strassenMatMulCircuit q`):**
Computes `2^q × 2^q` matrix multiplication over `ℝ` with `c = 1` (`{+1, -1}`) coefficients,
exactly `7 ^ q` multiplications, and total size `7 * 7 ^ q - 6 * 4 ^ q ≤ 7 * 7 ^ q`. -/
def strassenMatMulCircuit : (q : Nat) → BilinMatMulCirc ℝ (2 ^ q)
  | 0 =>
      { numMul := 1
        leftCirc := { gates := [], outputs := fun _ => 0 }
        rightCirc := { gates := [], outputs := fun _ => 0 }
        outCirc := { gates := [], outputs := fun _ => 0 } }
  | q + 1 => strassenStep (strassenMatMulCircuit q)

/-- Explicit `2 × 2` Strassen bilinear circuit (`7` multiplications, unit `{+1, -1}` coefficients). -/
def strassen2x2Circuit : BilinMatMulCirc ℝ 2 := strassenMatMulCircuit 1

private theorem evalLinFormWiresFrom_prefix'' {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) {w : Nat} (hw : w < ws.length) :
    (evalLinFormWiresFrom ws gs).getD w 0 = ws.getD w 0 := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, List.foldl_cons]
      change (evalLinFormWiresFrom _ gs).getD w 0 = _
      rw [ih _ (by simp; omega), list_getD_append_left'' ws _ 0 hw]

private theorem evalLinFormWiresFrom_length'' {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) :
    (evalLinFormWiresFrom ws gs).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp [evalLinFormWiresFrom]
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, List.foldl_cons, List.length_cons]
      change (evalLinFormWiresFrom _ gs).length = _
      rw [ih, List.length_append, List.length_singleton]; omega

private theorem evalLinFormWiresFrom_append'' {R : Type} [Ring R]
    (ws : List R) (g1 g2 : List (LinFormGate R)) :
    evalLinFormWiresFrom ws (g1 ++ g2) = evalLinFormWiresFrom (evalLinFormWiresFrom ws g1) g2 :=
  List.foldl_append

private theorem seven_applyLinCirc_spec {R : Type} [CommRing R] [LinearOrder R]
    {K M : Nat} (base : Nat) (inF : Fin 7 → Fin K → Nat) (L : LinFormCirc R K M)
    (hWF : L.WellFormed = true) (c : R) (hb : L.AllSymBounded c)
    (hin : ∀ idx : Fin 7, ∀ i : Fin K, inF idx i < base) :
    (strassenSevenGates base inF L).length = 7 * L.size ∧
    linFormGatesValidFrom base (strassenSevenGates base inF L) = true ∧
    (∀ g ∈ strassenSevenGates base inF L, g.SymBounded c) ∧
    (∀ (idx : Fin 7) (t : Fin M),
      (applyLinCirc (base + idx.val * L.size) (inF idx) L).2 t < base + 7 * L.size) ∧
    (∀ (ws : List R) (xs : Fin 7 → Fin K → R),
      ws.length = base →
      (∀ idx : Fin 7, ∀ i : Fin K, ws.getD (inF idx i) 0 = xs idx i) →
      ∀ (idx : Fin 7) (t : Fin M),
        (evalLinFormWiresFrom ws (strassenSevenGates base inF L)).getD
          ((applyLinCirc (base + idx.val * L.size) (inF idx) L).2 t) 0 =
          L.evalVec (xs idx) t) := by
  have hsp : ∀ idx : Fin 7,
      let res := applyLinCirc (base + idx.val * L.size) (inF idx) L
      res.1.length = L.size ∧
      (∀ t : Fin M, res.2 t < base + idx.val * L.size + res.1.length) ∧
      linFormGatesValidFrom (base + idx.val * L.size) res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded c) ∧
      (∀ (ws : List R) (x : Fin K → R),
        ws.length = base + idx.val * L.size →
        (∀ i : Fin K, ws.getD (inF idx i) 0 = x i) →
        ∀ t : Fin M, (evalLinFormWiresFrom ws res.1).getD (res.2 t) 0 = L.evalVec x t) := fun idx =>
    applyLinCirc_spec (base + idx.val * L.size) (inF idx) L hWF c hb fun i =>
      lt_of_lt_of_le (hin idx i) (Nat.le_add_right _ _)
  have h0 := applyLinCirc_spec (base + 0 * L.size) (inF 0) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 0 i) (Nat.le_add_right _ _))
  have h1 := applyLinCirc_spec (base + 1 * L.size) (inF 1) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 1 i) (Nat.le_add_right _ _))
  have h2 := applyLinCirc_spec (base + 2 * L.size) (inF 2) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 2 i) (Nat.le_add_right _ _))
  have h3 := applyLinCirc_spec (base + 3 * L.size) (inF 3) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 3 i) (Nat.le_add_right _ _))
  have h4 := applyLinCirc_spec (base + 4 * L.size) (inF 4) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 4 i) (Nat.le_add_right _ _))
  have h5 := applyLinCirc_spec (base + 5 * L.size) (inF 5) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 5 i) (Nat.le_add_right _ _))
  have h6 := applyLinCirc_spec (base + 6 * L.size) (inF 6) L hWF c hb
    (fun i => lt_of_lt_of_le (hin 6 i) (Nat.le_add_right _ _))
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  have hlen : (strassenSevenGates base inF L).length = 7 * L.size := by
    simp only [strassenSevenGates, List.length_append,
      h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1]; ring
  have hval : linFormGatesValidFrom base (strassenSevenGates base inF L) = true := by
    simp only [strassenSevenGates, linFormGatesValidFrom_append, List.length_append,
      h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using h0.2.2.1
    · simpa using h1.2.2.1
    · simpa [show base + (L.size + L.size) = base + 2 * L.size by ring] using h2.2.2.1
    · simpa [show base + (L.size + L.size + L.size) = base + 3 * L.size by ring] using h3.2.2.1
    · simpa [show base + (L.size + L.size + L.size + L.size) = base + 4 * L.size by ring] using
        h4.2.2.1
    · simpa [show base + (L.size + L.size + L.size + L.size + L.size) =
        base + 5 * L.size by ring] using h5.2.2.1
    · simpa [show base + (L.size + L.size + L.size + L.size + L.size + L.size) =
        base + 6 * L.size by ring] using h6.2.2.1
  have hbnd : ∀ g ∈ strassenSevenGates base inF L, g.SymBounded c := by
    intro g hg
    simp only [strassenSevenGates, List.mem_append] at hg
    rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
    · exact h0.2.2.2.1 g hg
    · exact h1.2.2.2.1 g hg
    · exact h2.2.2.2.1 g hg
    · exact h3.2.2.2.1 g hg
    · exact h4.2.2.2.1 g hg
    · exact h5.2.2.2.1 g hg
    · exact h6.2.2.2.1 g hg
  have hout : ∀ (idx : Fin 7) (t : Fin M),
      (applyLinCirc (base + idx.val * L.size) (inF idx) L).2 t < base + 7 * L.size := by
    intro idx t
    have hi := (hsp idx).2.1 t
    have hl := (hsp idx).1
    have h7 : idx.val < 7 := idx.isLt
    have : idx.val * L.size + L.size ≤ 7 * L.size := by
      have : (idx.val + 1) * L.size ≤ 7 * L.size := Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  have heval : ∀ (ws : List R) (xs : Fin 7 → Fin K → R),
      ws.length = base →
      (∀ idx : Fin 7, ∀ i : Fin K, ws.getD (inF idx i) 0 = xs idx i) →
      ∀ (idx : Fin 7) (t : Fin M),
        (evalLinFormWiresFrom ws (strassenSevenGates base inF L)).getD
          ((applyLinCirc (base + idx.val * L.size) (inF idx) L).2 t) 0 =
          L.evalVec (xs idx) t := by
    intro ws xs hws_len hws_in idx t
    dsimp only [strassenSevenGates]
    let g0 := (applyLinCirc (base + 0 * L.size) (inF 0) L).1
    let g1 := (applyLinCirc (base + 1 * L.size) (inF 1) L).1
    let g2 := (applyLinCirc (base + 2 * L.size) (inF 2) L).1
    let g3 := (applyLinCirc (base + 3 * L.size) (inF 3) L).1
    let g4 := (applyLinCirc (base + 4 * L.size) (inF 4) L).1
    let g5 := (applyLinCirc (base + 5 * L.size) (inF 5) L).1
    let g6 := (applyLinCirc (base + 6 * L.size) (inF 6) L).1
    let w1 := evalLinFormWiresFrom ws g0
    let w2 := evalLinFormWiresFrom w1 g1
    let w3 := evalLinFormWiresFrom w2 g2
    let w4 := evalLinFormWiresFrom w3 g3
    let w5 := evalLinFormWiresFrom w4 g4
    let w6 := evalLinFormWiresFrom w5 g5
    have hw1_len : w1.length = base + 1 * L.size := by
      rw [show w1 = evalLinFormWiresFrom ws g0 from rfl, evalLinFormWiresFrom_length'',
        hws_len, h0.1]; ring
    have hw2_len : w2.length = base + 2 * L.size := by
      rw [show w2 = evalLinFormWiresFrom w1 g1 from rfl, evalLinFormWiresFrom_length'',
        hw1_len, h1.1]; ring
    have hw3_len : w3.length = base + 3 * L.size := by
      rw [show w3 = evalLinFormWiresFrom w2 g2 from rfl, evalLinFormWiresFrom_length'',
        hw2_len, h2.1]; ring
    have hw4_len : w4.length = base + 4 * L.size := by
      rw [show w4 = evalLinFormWiresFrom w3 g3 from rfl, evalLinFormWiresFrom_length'',
        hw3_len, h3.1]; ring
    have hw5_len : w5.length = base + 5 * L.size := by
      rw [show w5 = evalLinFormWiresFrom w4 g4 from rfl, evalLinFormWiresFrom_length'',
        hw4_len, h4.1]; ring
    have hw6_len : w6.length = base + 6 * L.size := by
      rw [show w6 = evalLinFormWiresFrom w5 g5 from rfl, evalLinFormWiresFrom_length'',
        hw5_len, h5.1]; ring
    have hpre : ∀ (k : Fin 7) (i : Fin K) (gs : List (LinFormGate R)),
        (evalLinFormWiresFrom ws gs).getD (inF k i) 0 = xs k i := fun k i gs => by
      rw [evalLinFormWiresFrom_prefix'' ws gs (hws_len.symm ▸ hin k i), hws_in k i]
    fin_cases idx
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 0 * L.size) (inF 0) L).2 t) 0 = L.evalVec (xs 0) t
      rw [show g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 =
        g0 ++ (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6) by simp [List.append_assoc]]
      rw [evalLinFormWiresFrom_append'']
      rw [evalLinFormWiresFrom_prefix'' w1 _
        (by rw [hw1_len]; have := h0.2.1 t; rw [h0.1] at this; omega)]
      exact h0.2.2.2.2 ws (xs 0) (by simpa using hws_len) (hws_in 0) t
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 1 * L.size) (inF 1) L).2 t) 0 = L.evalVec (xs 1) t
      rw [show g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 =
        (g0 ++ g1) ++ (g2 ++ g3 ++ g4 ++ g5 ++ g6) by simp [List.append_assoc]]
      rw [evalLinFormWiresFrom_append'' ws (g0 ++ g1), evalLinFormWiresFrom_append'' ws g0 g1]
      rw [evalLinFormWiresFrom_prefix'' w2 _
        (by rw [hw2_len]; have := h1.2.1 t; rw [h1.1] at this; omega)]
      exact h1.2.2.2.2 w1 (xs 1) hw1_len (fun i => hpre 1 i g0) t
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 2 * L.size) (inF 2) L).2 t) 0 = L.evalVec (xs 2) t
      rw [show g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 =
        (g0 ++ g1 ++ g2) ++ (g3 ++ g4 ++ g5 ++ g6) by simp [List.append_assoc]]
      rw [evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2),
        evalLinFormWiresFrom_append'' ws (g0 ++ g1) g2,
        evalLinFormWiresFrom_append'' ws g0 g1]
      rw [evalLinFormWiresFrom_prefix'' w3 _
        (by rw [hw3_len]; have := h2.2.1 t; rw [h2.1] at this; omega)]
      exact h2.2.2.2.2 w2 (xs 2) hw2_len (fun i => by
        rw [show w2 = evalLinFormWiresFrom ws (g0 ++ g1) from
          (evalLinFormWiresFrom_append'' ws g0 g1).symm]
        exact hpre 2 i _) t
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 3 * L.size) (inF 3) L).2 t) 0 = L.evalVec (xs 3) t
      rw [show g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 =
        (g0 ++ g1 ++ g2 ++ g3) ++ (g4 ++ g5 ++ g6) by simp [List.append_assoc]]
      rw [evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2 ++ g3),
        evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2) g3,
        evalLinFormWiresFrom_append'' ws (g0 ++ g1) g2,
        evalLinFormWiresFrom_append'' ws g0 g1]
      rw [evalLinFormWiresFrom_prefix'' w4 _
        (by rw [hw4_len]; have := h3.2.1 t; rw [h3.1] at this; omega)]
      exact h3.2.2.2.2 w3 (xs 3) hw3_len (fun i => by
        rw [show w3 = evalLinFormWiresFrom ws (g0 ++ g1 ++ g2) by
          simp only [w3, w2, w1, evalLinFormWiresFrom_append'']]
        exact hpre 3 i _) t
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 4 * L.size) (inF 4) L).2 t) 0 = L.evalVec (xs 4) t
      rw [show g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 =
        (g0 ++ g1 ++ g2 ++ g3 ++ g4) ++ (g5 ++ g6) by simp [List.append_assoc]]
      rw [evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2 ++ g3 ++ g4),
        evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2 ++ g3) g4,
        evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2) g3,
        evalLinFormWiresFrom_append'' ws (g0 ++ g1) g2,
        evalLinFormWiresFrom_append'' ws g0 g1]
      rw [evalLinFormWiresFrom_prefix'' w5 _
        (by rw [hw5_len]; have := h4.2.1 t; rw [h4.1] at this; omega)]
      exact h4.2.2.2.2 w4 (xs 4) hw4_len (fun i => by
        rw [show w4 = evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3) by
          simp only [w4, w3, w2, w1, evalLinFormWiresFrom_append'']]
        exact hpre 4 i _) t
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 5 * L.size) (inF 5) L).2 t) 0 = L.evalVec (xs 5) t
      rw [show g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 =
        (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5) ++ g6 by simp [List.append_assoc]]
      rw [evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5),
        evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2 ++ g3 ++ g4) g5,
        evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2 ++ g3) g4,
        evalLinFormWiresFrom_append'' ws (g0 ++ g1 ++ g2) g3,
        evalLinFormWiresFrom_append'' ws (g0 ++ g1) g2,
        evalLinFormWiresFrom_append'' ws g0 g1]
      rw [evalLinFormWiresFrom_prefix'' w6 _
        (by rw [hw6_len]; have := h5.2.1 t; rw [h5.1] at this; omega)]
      exact h5.2.2.2.2 w5 (xs 5) hw5_len (fun i => by
        rw [show w5 = evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4) by
          simp only [w5, w4, w3, w2, w1, evalLinFormWiresFrom_append'']]
        exact hpre 5 i _) t
    · change (evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6)).getD
        ((applyLinCirc (base + 6 * L.size) (inF 6) L).2 t) 0 = L.evalVec (xs 6) t
      simp only [evalLinFormWiresFrom_append'']
      exact h6.2.2.2.2 w6 (xs 6) hw6_len (fun i => by
        rw [show w6 = evalLinFormWiresFrom ws (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5) by
          simp only [w6, w5, w4, w3, w2, w1, evalLinFormWiresFrom_append'']]
        exact hpre 6 i _) t
  exact ⟨hlen, hval, hbnd, hout, heval⟩

private theorem quadWireMap_get {q : Nat}
    (M : Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) ℝ)
    (rb cb : Bool) (p : Fin (2 ^ q * 2 ^ q)) :
    (initWireVals (matToVec M)).getD (quadWireMap q rb cb p) 0 =
      matToVec (quadBlock q rb cb M) p := by
  have hl : (initWireVals (matToVec M)).length = 2 ^ (q + 1) * 2 ^ (q + 1) := by
    simp [initWireVals]
  have hlt : quadWireMap q rb cb p < 2 ^ (q + 1) * 2 ^ (q + 1) := Fin.isLt _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ hlt), Option.getD_some]
  simp only [initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
    matToVec, quadBlock, quadWireMap, Matrix.of_apply]
  have heq : (⟨(finProdFinEquiv _).val, hlt⟩ : Fin (2 ^ (q + 1) * 2 ^ (q + 1))) =
      finProdFinEquiv _ := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

private theorem strassenStep_left_spec {q : Nat} (S : BilinMatMulCirc ℝ (2 ^ q))
    (hWF : S.leftCirc.WellFormed = true) (hbnd : S.leftCirc.AllSymBounded 1) :
    (strassenStep S).leftCirc.size = 5 * (2 ^ q * 2 ^ q) + 7 * S.leftCirc.size ∧
    (strassenStep S).leftCirc.WellFormed = true ∧
    (strassenStep S).leftCirc.AllSymBounded 1 ∧
    ∀ (X : Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) ℝ)
      (idx : Fin 7) (t : Fin S.numMul),
      let A := quadBlock q false false X
      let B := quadBlock q false true X
      let C := quadBlock q true false X
      let D := quadBlock q true true X
      let X7 : Fin 7 → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ := fun k =>
        match k.val with
        | 0 => A + D | 1 => C + D | 2 => A | 3 => D | 4 => A + B | 5 => C - A | _ => B - D
      (strassenStep S).leftCirc.evalVec (matToVec X) (finProdFinEquiv (idx, t)) =
        S.leftCirc.evalVec (matToVec (X7 idx)) t := by
  let H := 2 ^ q * 2 ^ q
  let N := 2 ^ (q + 1) * 2 ^ (q + 1)
  have hw_lt : ∀ (rb cb : Bool) (p : Fin H), quadWireMap q rb cb p < N := fun _ _ _ => Fin.isLt _
  have hL1 := blockPairGates_spec (1 : ℝ) (by simp) N
    (quadWireMap q false false) (quadWireMap q true true)
    (hw_lt false false) (hw_lt true true)
  have hL2 := blockPairGates_spec (1 : ℝ) (by simp) (N + H)
    (quadWireMap q true false) (quadWireMap q true true)
    (fun p => by have := hw_lt true false p; omega) (fun p => by have := hw_lt true true p; omega)
  have hL5 := blockPairGates_spec (1 : ℝ) (by simp) (N + 2 * H)
    (quadWireMap q false false) (quadWireMap q false true)
    (fun p => by have := hw_lt false false p; omega) (fun p => by have := hw_lt false true p; omega)
  have hL6 := blockPairGates_spec (-1 : ℝ) (by simp) (N + 3 * H)
    (quadWireMap q true false) (quadWireMap q false false)
    (fun p => by have := hw_lt true false p; omega) (fun p => by have := hw_lt false false p; omega)
  have hL7 := blockPairGates_spec (-1 : ℝ) (by simp) (N + 4 * H)
    (quadWireMap q false true) (quadWireMap q true true)
    (fun p => by have := hw_lt false true p; omega) (fun p => by have := hw_lt true true p; omega)
  dsimp only at hL1 hL2 hL5 hL6 hL7
  have hinL : ∀ idx : Fin 7, ∀ p : Fin H, strassenInL q idx p < N + 5 * H := fun idx p => by
    have hp := p.isLt
    have h00 := hw_lt false false p
    have h11 := hw_lt true true p
    fin_cases idx <;> dsimp only [strassenInL, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    · change N + p.val < N + 5 * H; omega
    · change N + H + p.val < N + 5 * H; omega
    · exact lt_of_lt_of_le h00 (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le h11 (Nat.le_add_right _ _)
    · change N + 2 * H + p.val < N + 5 * H; omega
    · change N + 3 * H + p.val < N + 5 * H; omega
    · change N + 4 * H + p.val < N + 5 * H; omega
  have h7L := seven_applyLinCirc_spec (N + 5 * H) (strassenInL q) S.leftCirc hWF 1 hbnd hinL
  have hL_sz : (strassenStep S).leftCirc.size = 5 * H + 7 * S.leftCirc.size := by
    simp only [strassenStep, LinFormCirc.size, List.length_append,
      hL1.1, hL2.1, hL5.1, hL6.1, hL7.1]
    have h7len : (strassenSevenGates (N + 5 * H) (strassenInL q) S.leftCirc).length =
        7 * S.leftCirc.size := h7L.1
    rw [h7len]; dsimp only [H, LinFormCirc.size]; ring
  have hWF_L : (strassenStep S).leftCirc.WellFormed = true := by
    simp only [strassenStep, LinFormCirc.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨?_, fun t => decide_eq_true ?_⟩
    · rw [linFormGatesValidFrom_append]
      simp only [linFormGatesValidFrom_append, List.length_append,
        hL1.1, hL2.1, hL5.1, hL6.1, hL7.1, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨hL1.2.1, hL2.2.1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simpa [N, H, show N + (H + H) = N + 2 * H by ring] using hL5.2.1
      · simpa [N, H, show N + (H + H + H) = N + 3 * H by ring] using hL6.2.1
      · simpa [N, H, show N + (H + H + H + H) = N + 4 * H by ring] using hL7.2.1
      · simpa [N, H, show N + (H + H + H + H + H) = N + 5 * H by ring] using h7L.2.1
    · have hlt := h7L.2.2.2.1 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
      have hlen : (strassenStep S).leftCirc.gates.length = 5 * H + 7 * S.leftCirc.size := hL_sz
      change (applyLinCirc (N + 5 * H + (finProdFinEquiv.symm t).1.val * S.leftCirc.size)
        (strassenInL q (finProdFinEquiv.symm t).1) S.leftCirc).2 (finProdFinEquiv.symm t).2 <
        N + (strassenStep S).leftCirc.gates.length
      rw [hlen]; omega
  have hbnd_L : (strassenStep S).leftCirc.AllSymBounded 1 := by
    intro g hg
    simp only [strassenStep, List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact hL1.2.2.1 g hg
    · exact hL2.2.2.1 g hg
    · exact hL5.2.2.1 g hg
    · exact hL6.2.2.1 g hg
    · exact hL7.2.2.1 g hg
    · exact h7L.2.2.1 g hg
  refine ⟨hL_sz, hWF_L, hbnd_L, ?_⟩
  intro X idx t
  dsimp only
  let A := quadBlock q false false X
  let B := quadBlock q false true X
  let C := quadBlock q true false X
  let D := quadBlock q true true X
  let X7 : Fin 7 → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ := fun k =>
    match k.val with
    | 0 => A + D | 1 => C + D | 2 => A | 3 => D | 4 => A + B | 5 => C - A | _ => B - D
  let g1 := blockPairGates (1 : ℝ) (quadWireMap q false false) (quadWireMap q true true)
  let g2 := blockPairGates (1 : ℝ) (quadWireMap q true false) (quadWireMap q true true)
  let g3 := blockPairGates (1 : ℝ) (quadWireMap q false false) (quadWireMap q false true)
  let g4 := blockPairGates (-1 : ℝ) (quadWireMap q true false) (quadWireMap q false false)
  let g5 := blockPairGates (-1 : ℝ) (quadWireMap q false true) (quadWireMap q true true)
  let ws0 := initWireVals (matToVec X)
  let ws1 := evalLinFormWiresFrom ws0 g1
  let ws2 := evalLinFormWiresFrom ws1 g2
  let ws3 := evalLinFormWiresFrom ws2 g3
  let ws4 := evalLinFormWiresFrom ws3 g4
  let ws5 := evalLinFormWiresFrom ws4 g5
  have hlen0 : ws0.length = N := by simp [ws0, initWireVals, N]
  have hlen1 : ws1.length = N + H := by
    rw [show ws1 = evalLinFormWiresFrom ws0 g1 from rfl, evalLinFormWiresFrom_length'', hlen0, hL1.1]
  have hlen2 : ws2.length = N + 2 * H := by
    rw [show ws2 = evalLinFormWiresFrom ws1 g2 from rfl, evalLinFormWiresFrom_length'', hlen1, hL2.1]
    ring
  have hlen3 : ws3.length = N + 3 * H := by
    rw [show ws3 = evalLinFormWiresFrom ws2 g3 from rfl, evalLinFormWiresFrom_length'', hlen2, hL5.1]
    ring
  have hlen4 : ws4.length = N + 4 * H := by
    rw [show ws4 = evalLinFormWiresFrom ws3 g4 from rfl, evalLinFormWiresFrom_length'', hlen3, hL6.1]
    ring
  have hlen5 : ws5.length = N + 5 * H := by
    rw [show ws5 = evalLinFormWiresFrom ws4 g5 from rfl, evalLinFormWiresFrom_length'', hlen4, hL7.1]
    ring
  have hq_pre : ∀ (rb cb : Bool) (p : Fin H) (gs : List (LinFormGate ℝ)),
      (evalLinFormWiresFrom ws0 gs).getD (quadWireMap q rb cb p) 0 =
        matToVec (quadBlock q rb cb X) p := fun rb cb p gs => by
    rw [evalLinFormWiresFrom_prefix'' ws0 gs (hlen0.symm ▸ hw_lt rb cb p)]
    exact quadWireMap_get X rb cb p
  have hws2_eq : ws2 = evalLinFormWiresFrom ws0 (g1 ++ g2) :=
    (evalLinFormWiresFrom_append'' ws0 g1 g2).symm
  have hws3_eq : ws3 = evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3) := by
    rw [evalLinFormWiresFrom_append'', ← hws2_eq]
  have hws4_eq : ws4 = evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3 ++ g4) := by
    rw [evalLinFormWiresFrom_append'', ← hws3_eq]
  have hws5_eq : ws5 = evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3 ++ g4 ++ g5) := by
    rw [evalLinFormWiresFrom_append'', ← hws4_eq]
  have hws5_1 : ws5 = evalLinFormWiresFrom ws1 (g2 ++ g3 ++ g4 ++ g5) := by
    simp only [ws5, ws4, ws3, ws2, evalLinFormWiresFrom_append'']
  have hws5_2 : ws5 = evalLinFormWiresFrom ws2 (g3 ++ g4 ++ g5) := by
    simp only [ws5, ws4, ws3, evalLinFormWiresFrom_append'']
  have hws5_3 : ws5 = evalLinFormWiresFrom ws3 (g4 ++ g5) := by
    simp only [ws5, ws4, evalLinFormWiresFrom_append'']
  have hws5_in : ∀ (k : Fin 7) (p : Fin H), ws5.getD (strassenInL q k p) 0 = matToVec (X7 k) p := by
    intro k p
    have hp := p.isLt
    fin_cases k
    · change ws5.getD (N + p.val) 0 = _
      rw [hws5_1, evalLinFormWiresFrom_prefix'' ws1 _ (by omega)]
      have h := hL1.2.2.2 ws0 (matToVec A) (matToVec D) hlen0
        (quadWireMap_get X false false) (quadWireMap_get X true true) p
      simpa [X7, matToVec] using h
    · change ws5.getD (N + H + p.val) 0 = _
      rw [hws5_2, evalLinFormWiresFrom_prefix'' ws2 _ (by omega)]
      have h := hL2.2.2.2 ws1 (matToVec C) (matToVec D) hlen1
        (fun p' => hq_pre true false p' g1) (fun p' => hq_pre true true p' g1) p
      simpa [X7, matToVec] using h
    · change ws5.getD (quadWireMap q false false p) 0 = _
      rw [hws5_eq]; exact hq_pre false false p _
    · change ws5.getD (quadWireMap q true true p) 0 = _
      rw [hws5_eq]; exact hq_pre true true p _
    · change ws5.getD (N + 2 * H + p.val) 0 = _
      rw [hws5_3, evalLinFormWiresFrom_prefix'' ws3 _ (by omega)]
      have h := hL5.2.2.2 ws2 (matToVec A) (matToVec B) hlen2
        (fun p' => by rw [hws2_eq]; exact hq_pre false false p' _)
        (fun p' => by rw [hws2_eq]; exact hq_pre false true p' _) p
      simpa [X7, matToVec] using h
    · change ws5.getD (N + 3 * H + p.val) 0 = _
      rw [show ws5 = evalLinFormWiresFrom ws4 g5 from rfl,
        evalLinFormWiresFrom_prefix'' ws4 g5 (by omega)]
      have h := hL6.2.2.2 ws3 (matToVec C) (matToVec A) hlen3
        (fun p' => by rw [hws3_eq]; exact hq_pre true false p' _)
        (fun p' => by rw [hws3_eq]; exact hq_pre false false p' _) p
      simpa [X7, matToVec, sub_eq_add_neg] using h
    · change ws5.getD (N + 4 * H + p.val) 0 = _
      have h := hL7.2.2.2 ws4 (matToVec B) (matToVec D) hlen4
        (fun p' => by rw [hws4_eq]; exact hq_pre false true p' _)
        (fun p' => by rw [hws4_eq]; exact hq_pre true true p' _) p
      simpa [X7, matToVec, sub_eq_add_neg] using h
  simp only [strassenStep, LinFormCirc.evalVec, Equiv.symm_apply_apply]
  rw [evalLinFormWiresFrom_append'']
  change (evalLinFormWiresFrom (evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3 ++ g4 ++ g5)) _).getD _ 0 = _
  rw [← hws5_eq]
  exact h7L.2.2.2.2 ws5 (fun k => matToVec (X7 k)) hlen5 hws5_in idx t

private theorem strassenStep_right_spec {q : Nat} (S : BilinMatMulCirc ℝ (2 ^ q))
    (hWF : S.rightCirc.WellFormed = true) (hbnd : S.rightCirc.AllSymBounded 1) :
    (strassenStep S).rightCirc.size = 5 * (2 ^ q * 2 ^ q) + 7 * S.rightCirc.size ∧
    (strassenStep S).rightCirc.WellFormed = true ∧
    (strassenStep S).rightCirc.AllSymBounded 1 ∧
    ∀ (Y : Matrix (Fin (2 ^ (q + 1))) (Fin (2 ^ (q + 1))) ℝ)
      (idx : Fin 7) (t : Fin S.numMul),
      let E := quadBlock q false false Y
      let F := quadBlock q false true Y
      let G := quadBlock q true false Y
      let Hm := quadBlock q true true Y
      let Y7 : Fin 7 → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ := fun k =>
        match k.val with
        | 0 => E + Hm | 1 => E | 2 => F - Hm | 3 => G - E | 4 => Hm | 5 => E + F | _ => G + Hm
      (strassenStep S).rightCirc.evalVec (matToVec Y) (finProdFinEquiv (idx, t)) =
        S.rightCirc.evalVec (matToVec (Y7 idx)) t := by
  let H := 2 ^ q * 2 ^ q
  let N := 2 ^ (q + 1) * 2 ^ (q + 1)
  have hw_lt : ∀ (rb cb : Bool) (p : Fin H), quadWireMap q rb cb p < N := fun _ _ _ => Fin.isLt _
  have hR1 := blockPairGates_spec (1 : ℝ) (by simp) N
    (quadWireMap q false false) (quadWireMap q true true)
    (hw_lt false false) (hw_lt true true)
  have hR3 := blockPairGates_spec (-1 : ℝ) (by simp) (N + H)
    (quadWireMap q false true) (quadWireMap q true true)
    (fun p => by have := hw_lt false true p; omega) (fun p => by have := hw_lt true true p; omega)
  have hR4 := blockPairGates_spec (-1 : ℝ) (by simp) (N + 2 * H)
    (quadWireMap q true false) (quadWireMap q false false)
    (fun p => by have := hw_lt true false p; omega) (fun p => by have := hw_lt false false p; omega)
  have hR6 := blockPairGates_spec (1 : ℝ) (by simp) (N + 3 * H)
    (quadWireMap q false false) (quadWireMap q false true)
    (fun p => by have := hw_lt false false p; omega) (fun p => by have := hw_lt false true p; omega)
  have hR7 := blockPairGates_spec (1 : ℝ) (by simp) (N + 4 * H)
    (quadWireMap q true false) (quadWireMap q true true)
    (fun p => by have := hw_lt true false p; omega) (fun p => by have := hw_lt true true p; omega)
  dsimp only at hR1 hR3 hR4 hR6 hR7
  have hinR : ∀ idx : Fin 7, ∀ p : Fin H, strassenInR q idx p < N + 5 * H := fun idx p => by
    have hp := p.isLt
    have h00 := hw_lt false false p
    have h11 := hw_lt true true p
    fin_cases idx <;> dsimp only [strassenInR, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    · change N + p.val < N + 5 * H; omega
    · exact lt_of_lt_of_le h00 (Nat.le_add_right _ _)
    · change N + H + p.val < N + 5 * H; omega
    · change N + 2 * H + p.val < N + 5 * H; omega
    · exact lt_of_lt_of_le h11 (Nat.le_add_right _ _)
    · change N + 3 * H + p.val < N + 5 * H; omega
    · change N + 4 * H + p.val < N + 5 * H; omega
  have h7R := seven_applyLinCirc_spec (N + 5 * H) (strassenInR q) S.rightCirc hWF 1 hbnd hinR
  have hR_sz : (strassenStep S).rightCirc.size = 5 * H + 7 * S.rightCirc.size := by
    simp only [strassenStep, LinFormCirc.size, List.length_append,
      hR1.1, hR3.1, hR4.1, hR6.1, hR7.1]
    have h7len : (strassenSevenGates (N + 5 * H) (strassenInR q) S.rightCirc).length =
        7 * S.rightCirc.size := h7R.1
    rw [h7len]; dsimp only [H, LinFormCirc.size]; ring
  have hWF_R : (strassenStep S).rightCirc.WellFormed = true := by
    simp only [strassenStep, LinFormCirc.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨?_, fun t => decide_eq_true ?_⟩
    · rw [linFormGatesValidFrom_append]
      simp only [linFormGatesValidFrom_append, List.length_append,
        hR1.1, hR3.1, hR4.1, hR6.1, hR7.1, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨hR1.2.1, hR3.2.1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simpa [N, H, show N + (H + H) = N + 2 * H by ring] using hR4.2.1
      · simpa [N, H, show N + (H + H + H) = N + 3 * H by ring] using hR6.2.1
      · simpa [N, H, show N + (H + H + H + H) = N + 4 * H by ring] using hR7.2.1
      · simpa [N, H, show N + (H + H + H + H + H) = N + 5 * H by ring] using h7R.2.1
    · have hlt := h7R.2.2.2.1 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
      have hlen : (strassenStep S).rightCirc.gates.length = 5 * H + 7 * S.rightCirc.size := hR_sz
      change (applyLinCirc (N + 5 * H + (finProdFinEquiv.symm t).1.val * S.rightCirc.size)
        (strassenInR q (finProdFinEquiv.symm t).1) S.rightCirc).2 (finProdFinEquiv.symm t).2 <
        N + (strassenStep S).rightCirc.gates.length
      rw [hlen]; omega
  have hbnd_R : (strassenStep S).rightCirc.AllSymBounded 1 := by
    intro g hg
    simp only [strassenStep, List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact hR1.2.2.1 g hg
    · exact hR3.2.2.1 g hg
    · exact hR4.2.2.1 g hg
    · exact hR6.2.2.1 g hg
    · exact hR7.2.2.1 g hg
    · exact h7R.2.2.1 g hg
  refine ⟨hR_sz, hWF_R, hbnd_R, ?_⟩
  intro Y idx t
  dsimp only
  let E := quadBlock q false false Y
  let F := quadBlock q false true Y
  let G := quadBlock q true false Y
  let Hm := quadBlock q true true Y
  let Y7 : Fin 7 → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ := fun k =>
    match k.val with
    | 0 => E + Hm | 1 => E | 2 => F - Hm | 3 => G - E | 4 => Hm | 5 => E + F | _ => G + Hm
  let g1 := blockPairGates (1 : ℝ) (quadWireMap q false false) (quadWireMap q true true)
  let g2 := blockPairGates (-1 : ℝ) (quadWireMap q false true) (quadWireMap q true true)
  let g3 := blockPairGates (-1 : ℝ) (quadWireMap q true false) (quadWireMap q false false)
  let g4 := blockPairGates (1 : ℝ) (quadWireMap q false false) (quadWireMap q false true)
  let g5 := blockPairGates (1 : ℝ) (quadWireMap q true false) (quadWireMap q true true)
  let ws0 := initWireVals (matToVec Y)
  let ws1 := evalLinFormWiresFrom ws0 g1
  let ws2 := evalLinFormWiresFrom ws1 g2
  let ws3 := evalLinFormWiresFrom ws2 g3
  let ws4 := evalLinFormWiresFrom ws3 g4
  let ws5 := evalLinFormWiresFrom ws4 g5
  have hlen0 : ws0.length = N := by simp [ws0, initWireVals, N]
  have hlen1 : ws1.length = N + H := by
    rw [show ws1 = evalLinFormWiresFrom ws0 g1 from rfl, evalLinFormWiresFrom_length'', hlen0, hR1.1]
  have hlen2 : ws2.length = N + 2 * H := by
    rw [show ws2 = evalLinFormWiresFrom ws1 g2 from rfl, evalLinFormWiresFrom_length'', hlen1, hR3.1]
    ring
  have hlen3 : ws3.length = N + 3 * H := by
    rw [show ws3 = evalLinFormWiresFrom ws2 g3 from rfl, evalLinFormWiresFrom_length'', hlen2, hR4.1]
    ring
  have hlen4 : ws4.length = N + 4 * H := by
    rw [show ws4 = evalLinFormWiresFrom ws3 g4 from rfl, evalLinFormWiresFrom_length'', hlen3, hR6.1]
    ring
  have hlen5 : ws5.length = N + 5 * H := by
    rw [show ws5 = evalLinFormWiresFrom ws4 g5 from rfl, evalLinFormWiresFrom_length'', hlen4, hR7.1]
    ring
  have hq_pre : ∀ (rb cb : Bool) (p : Fin H) (gs : List (LinFormGate ℝ)),
      (evalLinFormWiresFrom ws0 gs).getD (quadWireMap q rb cb p) 0 =
        matToVec (quadBlock q rb cb Y) p := fun rb cb p gs => by
    rw [evalLinFormWiresFrom_prefix'' ws0 gs (hlen0.symm ▸ hw_lt rb cb p)]
    exact quadWireMap_get Y rb cb p
  have hws2_eq : ws2 = evalLinFormWiresFrom ws0 (g1 ++ g2) :=
    (evalLinFormWiresFrom_append'' ws0 g1 g2).symm
  have hws3_eq : ws3 = evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3) := by
    rw [evalLinFormWiresFrom_append'', ← hws2_eq]
  have hws4_eq : ws4 = evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3 ++ g4) := by
    rw [evalLinFormWiresFrom_append'', ← hws3_eq]
  have hws5_eq : ws5 = evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3 ++ g4 ++ g5) := by
    rw [evalLinFormWiresFrom_append'', ← hws4_eq]
  have hws5_1 : ws5 = evalLinFormWiresFrom ws1 (g2 ++ g3 ++ g4 ++ g5) := by
    simp only [ws5, ws4, ws3, ws2, evalLinFormWiresFrom_append'']
  have hws5_2 : ws5 = evalLinFormWiresFrom ws2 (g3 ++ g4 ++ g5) := by
    simp only [ws5, ws4, ws3, evalLinFormWiresFrom_append'']
  have hws5_3 : ws5 = evalLinFormWiresFrom ws3 (g4 ++ g5) := by
    simp only [ws5, ws4, evalLinFormWiresFrom_append'']
  have hws5_in : ∀ (k : Fin 7) (p : Fin H), ws5.getD (strassenInR q k p) 0 = matToVec (Y7 k) p := by
    intro k p
    have hp := p.isLt
    fin_cases k
    · change ws5.getD (N + p.val) 0 = _
      rw [hws5_1, evalLinFormWiresFrom_prefix'' ws1 _ (by omega)]
      have h := hR1.2.2.2 ws0 (matToVec E) (matToVec Hm) hlen0
        (quadWireMap_get Y false false) (quadWireMap_get Y true true) p
      simpa [Y7, matToVec] using h
    · change ws5.getD (quadWireMap q false false p) 0 = _
      rw [hws5_eq]; exact hq_pre false false p _
    · change ws5.getD (N + H + p.val) 0 = _
      rw [hws5_2, evalLinFormWiresFrom_prefix'' ws2 _ (by omega)]
      have h := hR3.2.2.2 ws1 (matToVec F) (matToVec Hm) hlen1
        (fun p' => hq_pre false true p' g1) (fun p' => hq_pre true true p' g1) p
      simpa [Y7, matToVec, sub_eq_add_neg] using h
    · change ws5.getD (N + 2 * H + p.val) 0 = _
      rw [hws5_3, evalLinFormWiresFrom_prefix'' ws3 _ (by omega)]
      have h := hR4.2.2.2 ws2 (matToVec G) (matToVec E) hlen2
        (fun p' => by rw [hws2_eq]; exact hq_pre true false p' _)
        (fun p' => by rw [hws2_eq]; exact hq_pre false false p' _) p
      simpa [Y7, matToVec, sub_eq_add_neg] using h
    · change ws5.getD (quadWireMap q true true p) 0 = _
      rw [hws5_eq]; exact hq_pre true true p _
    · change ws5.getD (N + 3 * H + p.val) 0 = _
      rw [show ws5 = evalLinFormWiresFrom ws4 g5 from rfl,
        evalLinFormWiresFrom_prefix'' ws4 g5 (by omega)]
      have h := hR6.2.2.2 ws3 (matToVec E) (matToVec F) hlen3
        (fun p' => by rw [hws3_eq]; exact hq_pre false false p' _)
        (fun p' => by rw [hws3_eq]; exact hq_pre false true p' _) p
      simpa [Y7, matToVec] using h
    · change ws5.getD (N + 4 * H + p.val) 0 = _
      have h := hR7.2.2.2 ws4 (matToVec G) (matToVec Hm) hlen4
        (fun p' => by rw [hws4_eq]; exact hq_pre true false p' _)
        (fun p' => by rw [hws4_eq]; exact hq_pre true true p' _) p
      simpa [Y7, matToVec] using h
  simp only [strassenStep, LinFormCirc.evalVec, Equiv.symm_apply_apply]
  rw [evalLinFormWiresFrom_append'']
  change (evalLinFormWiresFrom (evalLinFormWiresFrom ws0 (g1 ++ g2 ++ g3 ++ g4 ++ g5)) _).getD _ 0 = _
  rw [← hws5_eq]
  exact h7R.2.2.2.2 ws5 (fun k => matToVec (Y7 k)) hlen5 hws5_in idx t

private theorem strassenStep_out_spec {q : Nat} (S : BilinMatMulCirc ℝ (2 ^ q))
    (hWF : S.outCirc.WellFormed = true) (hbnd : S.outCirc.AllSymBounded 1) :
    (strassenStep S).outCirc.size = 7 * S.outCirc.size + 8 * (2 ^ q * 2 ^ q) ∧
    (strassenStep S).outCirc.WellFormed = true ∧
    (strassenStep S).outCirc.AllSymBounded 1 ∧
    ∀ (prodAll : Fin (7 * S.numMul) → ℝ)
      (P7 : Fin 7 → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℝ),
      (∀ (idx : Fin 7) (p : Fin (2 ^ q * 2 ^ q)),
        S.outCirc.evalVec (fun t => prodAll (finProdFinEquiv (idx, t))) p = matToVec (P7 idx) p) →
      ∀ i k : Fin (2 ^ (q + 1)),
        let h := 2 ^ q
        let i' : Fin h := ⟨i.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        let k' : Fin h := ⟨k.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        (strassenStep S).outCirc.evalVec prodAll (finProdFinEquiv (i, k)) =
          if i.val < h then
            if k.val < h then (P7 0 + P7 3 - P7 4 + P7 6) i' k'
            else (P7 2 + P7 4) i' k'
          else
            if k.val < h then (P7 1 + P7 3) i' k'
            else (P7 0 - P7 1 + P7 2 + P7 5) i' k' := by
  let h := 2 ^ q
  let H := h * h
  let baseComb := 7 * S.numMul + 7 * S.outCirc.size
  have hinO : ∀ idx : Fin 7, ∀ t : Fin S.numMul, strassenInO S.numMul idx t < 7 * S.numMul :=
    fun _ _ => Fin.isLt _
  have h7O := seven_applyLinCirc_spec (7 * S.numMul) (strassenInO S.numMul) S.outCirc
    hWF 1 hbnd hinO
  have houtP_lt : ∀ idx : Fin 7, ∀ p : Fin H, strassenOutP S idx p < baseComb := fun idx p =>
    h7O.2.2.2.1 idx p
  have hC0 := blockPairGates_spec (1 : ℝ) (by simp) baseComb (strassenOutP S 0) (strassenOutP S 3)
    (houtP_lt 0) (houtP_lt 3)
  have hC1 := blockPairGates_spec (-1 : ℝ) (by simp) (baseComb + H)
    (fun p => baseComb + p.val) (strassenOutP S 4)
    (fun p => by have : p.val < H := p.isLt; omega) (fun p => by have := houtP_lt 4 p; omega)
  have hC2 := blockPairGates_spec (1 : ℝ) (by simp) (baseComb + 2 * H)
    (fun p => baseComb + H + p.val) (strassenOutP S 6)
    (fun p => by have : p.val < H := p.isLt; omega) (fun p => by have := houtP_lt 6 p; omega)
  have hC3 := blockPairGates_spec (1 : ℝ) (by simp) (baseComb + 3 * H)
    (strassenOutP S 2) (strassenOutP S 4)
    (fun p => by have := houtP_lt 2 p; omega) (fun p => by have := houtP_lt 4 p; omega)
  have hC4 := blockPairGates_spec (1 : ℝ) (by simp) (baseComb + 4 * H)
    (strassenOutP S 1) (strassenOutP S 3)
    (fun p => by have := houtP_lt 1 p; omega) (fun p => by have := houtP_lt 3 p; omega)
  have hC5 := blockPairGates_spec (-1 : ℝ) (by simp) (baseComb + 5 * H)
    (strassenOutP S 0) (strassenOutP S 1)
    (fun p => by have := houtP_lt 0 p; omega) (fun p => by have := houtP_lt 1 p; omega)
  have hC6 := blockPairGates_spec (1 : ℝ) (by simp) (baseComb + 6 * H)
    (fun p => baseComb + 5 * H + p.val) (strassenOutP S 2)
    (fun p => by have : p.val < H := p.isLt; omega) (fun p => by have := houtP_lt 2 p; omega)
  have hC7 := blockPairGates_spec (1 : ℝ) (by simp) (baseComb + 7 * H)
    (fun p => baseComb + 6 * H + p.val) (strassenOutP S 5)
    (fun p => by have : p.val < H := p.isLt; omega) (fun p => by have := houtP_lt 5 p; omega)
  dsimp only at hC0 hC1 hC2 hC3 hC4 hC5 hC6 hC7
  have hO_sz : (strassenStep S).outCirc.size = 7 * S.outCirc.size + 8 * H := by
    simp only [strassenStep, LinFormCirc.size, List.length_append, blockPairGates,
      List.length_map, List.length_finRange, h7O.1]
    dsimp only [H, h]; ring
  have hWF_O : (strassenStep S).outCirc.WellFormed = true := by
    simp only [strassenStep, LinFormCirc.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨?_, fun p => decide_eq_true ?_⟩
    · rw [linFormGatesValidFrom_append, h7O.1]
      simp only [linFormGatesValidFrom_append, List.length_append, blockPairGates,
        List.length_map, List.length_finRange, Bool.and_eq_true]
      refine ⟨h7O.2.1, ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · exact hC0.2.1
      · exact hC1.2.1
      · exact Eq.trans (congrArg (fun k => linFormGatesValidFrom k _)
          (by dsimp only [baseComb, H, h]; ring)) hC2.2.1
      · exact Eq.trans (congrArg (fun k => linFormGatesValidFrom k _)
          (by dsimp only [baseComb, H, h]; ring)) hC3.2.1
      · exact Eq.trans (congrArg (fun k => linFormGatesValidFrom k _)
          (by dsimp only [baseComb, H, h]; ring)) hC4.2.1
      · exact Eq.trans (congrArg (fun k => linFormGatesValidFrom k _)
          (by dsimp only [baseComb, H, h]; ring)) hC5.2.1
      · exact Eq.trans (congrArg (fun k => linFormGatesValidFrom k _)
          (by dsimp only [baseComb, H, h]; ring)) hC6.2.1
      · exact Eq.trans (congrArg (fun k => linFormGatesValidFrom k _)
          (by dsimp only [baseComb, H, h]; ring)) hC7.2.1
    · have hlen : (strassenStep S).outCirc.gates.length = 7 * S.outCirc.size + 8 * H := hO_sz
      change _ < 7 * S.numMul + (strassenStep S).outCirc.gates.length
      rw [hlen]
      have hsub_lt : (finProdFinEquiv
        ((⟨(finProdFinEquiv.symm p).1.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin h),
         (⟨(finProdFinEquiv.symm p).2.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin h))).val
        < H := Fin.isLt _
      dsimp only [baseComb, H, h] at hsub_lt ⊢
      split_ifs <;> omega
  have hbnd_O : (strassenStep S).outCirc.AllSymBounded 1 := by
    intro g hg
    simp only [strassenStep, List.mem_append] at hg
    rcases hg with hg | (((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg)
    · exact h7O.2.2.1 g hg
    · exact hC0.2.2.1 g hg
    · exact hC1.2.2.1 g hg
    · exact hC2.2.2.1 g hg
    · exact hC3.2.2.1 g hg
    · exact hC4.2.2.1 g hg
    · exact hC5.2.2.1 g hg
    · exact hC6.2.2.1 g hg
    · exact hC7.2.2.1 g hg
  refine ⟨hO_sz, hWF_O, hbnd_O, ?_⟩
  intro prodAll P7 hP_eval i k
  dsimp only
  let g0 := blockPairGates (1 : ℝ) (strassenOutP S 0) (strassenOutP S 3)
  let g1 := blockPairGates (-1 : ℝ) (fun p => baseComb + p.val) (strassenOutP S 4)
  let g2 := blockPairGates (1 : ℝ) (fun p => baseComb + H + p.val) (strassenOutP S 6)
  let g3 := blockPairGates (1 : ℝ) (strassenOutP S 2) (strassenOutP S 4)
  let g4 := blockPairGates (1 : ℝ) (strassenOutP S 1) (strassenOutP S 3)
  let g5 := blockPairGates (-1 : ℝ) (strassenOutP S 0) (strassenOutP S 1)
  let g6 := blockPairGates (1 : ℝ) (fun p => baseComb + 5 * H + p.val) (strassenOutP S 2)
  let g7 := blockPairGates (1 : ℝ) (fun p => baseComb + 6 * H + p.val) (strassenOutP S 5)
  let wO0 := initWireVals prodAll
  let gsO7 := strassenSevenGates (7 * S.numMul) (strassenInO S.numMul) S.outCirc
  let wO1 := evalLinFormWiresFrom wO0 gsO7
  let wC0 := evalLinFormWiresFrom wO1 g0
  let wC1 := evalLinFormWiresFrom wC0 g1
  let wC2 := evalLinFormWiresFrom wC1 g2
  let wC3 := evalLinFormWiresFrom wC2 g3
  let wC4 := evalLinFormWiresFrom wC3 g4
  let wC5 := evalLinFormWiresFrom wC4 g5
  let wC6 := evalLinFormWiresFrom wC5 g6
  let wC7 := evalLinFormWiresFrom wC6 g7
  have hwO0_len : wO0.length = 7 * S.numMul := by simp [wO0, initWireVals]
  have hwO1_len : wO1.length = baseComb := by
    rw [show wO1 = evalLinFormWiresFrom wO0 gsO7 from rfl,
      evalLinFormWiresFrom_length'', hwO0_len, h7O.1]
  have hwC0_len : wC0.length = baseComb + H := by
    rw [show wC0 = evalLinFormWiresFrom wO1 g0 from rfl,
      evalLinFormWiresFrom_length'', hwO1_len, hC0.1]
  have hwC1_len : wC1.length = baseComb + 2 * H := by
    rw [show wC1 = evalLinFormWiresFrom wC0 g1 from rfl,
      evalLinFormWiresFrom_length'', hwC0_len, hC1.1]; ring
  have hwC2_len : wC2.length = baseComb + 3 * H := by
    rw [show wC2 = evalLinFormWiresFrom wC1 g2 from rfl,
      evalLinFormWiresFrom_length'', hwC1_len, hC2.1]; ring
  have hwC3_len : wC3.length = baseComb + 4 * H := by
    rw [show wC3 = evalLinFormWiresFrom wC2 g3 from rfl,
      evalLinFormWiresFrom_length'', hwC2_len, hC3.1]; ring
  have hwC4_len : wC4.length = baseComb + 5 * H := by
    rw [show wC4 = evalLinFormWiresFrom wC3 g4 from rfl,
      evalLinFormWiresFrom_length'', hwC3_len, hC4.1]; ring
  have hwC5_len : wC5.length = baseComb + 6 * H := by
    rw [show wC5 = evalLinFormWiresFrom wC4 g5 from rfl,
      evalLinFormWiresFrom_length'', hwC4_len, hC5.1]; ring
  have hwC6_len : wC6.length = baseComb + 7 * H := by
    rw [show wC6 = evalLinFormWiresFrom wC5 g6 from rfl,
      evalLinFormWiresFrom_length'', hwC5_len, hC6.1]; ring
  have hwO1_P : ∀ (idx : Fin 7) (p : Fin H),
      wO1.getD (strassenOutP S idx p) 0 = matToVec (P7 idx) p := by
    intro idx p
    have h := h7O.2.2.2.2 wO0 (fun idx' t => prodAll (finProdFinEquiv (idx', t))) hwO0_len
      (fun k' t => by
        have hlt := hinO k' t
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwO0_len.symm ▸ hlt),
          Option.getD_some]
        simp only [wO0, initWireVals, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        have hfin : (⟨strassenInO S.numMul k' t, hlt⟩ : Fin (7 * S.numMul)) =
            finProdFinEquiv (k', t) := Fin.ext rfl
        rw [hfin]) idx p
    exact h.trans (hP_eval idx p)
  have hP_pre : ∀ (idx : Fin 7) (p : Fin H) (gs : List (LinFormGate ℝ)),
      (evalLinFormWiresFrom wO1 gs).getD (strassenOutP S idx p) 0 = matToVec (P7 idx) p :=
    fun idx p gs => by
      rw [evalLinFormWiresFrom_prefix'' wO1 gs (hwO1_len.symm ▸ houtP_lt idx p), hwO1_P idx p]
  have hwC1_eq : wC1 = evalLinFormWiresFrom wO1 (g0 ++ g1) :=
    (evalLinFormWiresFrom_append'' wO1 g0 g1).symm
  have hwC2_eq : wC2 = evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2) := by
    rw [evalLinFormWiresFrom_append'', ← hwC1_eq]
  have hwC3_eq : wC3 = evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2 ++ g3) := by
    rw [evalLinFormWiresFrom_append'', ← hwC2_eq]
  have hwC4_eq : wC4 = evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2 ++ g3 ++ g4) := by
    rw [evalLinFormWiresFrom_append'', ← hwC3_eq]
  have hwC5_eq : wC5 = evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5) := by
    rw [evalLinFormWiresFrom_append'', ← hwC4_eq]
  have hwC6_eq : wC6 = evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6) := by
    rw [evalLinFormWiresFrom_append'', ← hwC5_eq]
  have hwC7_eq : wC7 = evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7) := by
    rw [evalLinFormWiresFrom_append'', ← hwC6_eq]
  have hwC7_2 : wC7 = evalLinFormWiresFrom wC2 (g3 ++ g4 ++ g5 ++ g6 ++ g7) := by
    simp only [wC7, wC6, wC5, wC4, wC3, evalLinFormWiresFrom_append'']
  have hwC7_3 : wC7 = evalLinFormWiresFrom wC3 (g4 ++ g5 ++ g6 ++ g7) := by
    simp only [wC7, wC6, wC5, wC4, evalLinFormWiresFrom_append'']
  have hwC7_4 : wC7 = evalLinFormWiresFrom wC4 (g5 ++ g6 ++ g7) := by
    simp only [wC7, wC6, wC5, evalLinFormWiresFrom_append'']
  have hZ00 : ∀ p : Fin H, wC7.getD (baseComb + 2 * H + p.val) 0 =
      matToVec (P7 0 + P7 3 - P7 4 + P7 6) p := fun p => by
    have hp := p.isLt
    rw [hwC7_2, evalLinFormWiresFrom_prefix'' wC2 _ (by omega)]
    have hc0 := hC0.2.2.2 wO1 (matToVec (P7 0)) (matToVec (P7 3)) hwO1_len (hwO1_P 0) (hwO1_P 3)
    have hc1 := hC1.2.2.2 wC0 (fun q' => matToVec (P7 0) q' + 1 * matToVec (P7 3) q')
      (matToVec (P7 4)) hwC0_len hc0 (fun q' => hP_pre 4 q' g0)
    have hc2 := hC2.2.2.2 wC1
      (fun q' => (matToVec (P7 0) q' + 1 * matToVec (P7 3) q') + (-1) * matToVec (P7 4) q')
      (matToVec (P7 6)) hwC1_len hc1 (fun q' => by rw [hwC1_eq]; exact hP_pre 6 q' _) p
    rw [hc2]; simp only [matToVec, Matrix.add_apply, Matrix.sub_apply]; ring
  have hZ01 : ∀ p : Fin H, wC7.getD (baseComb + 3 * H + p.val) 0 =
      matToVec (P7 2 + P7 4) p := fun p => by
    have hp := p.isLt
    rw [hwC7_3, evalLinFormWiresFrom_prefix'' wC3 _ (by omega)]
    have hc3 := hC3.2.2.2 wC2 (matToVec (P7 2)) (matToVec (P7 4)) hwC2_len
      (fun q' => by rw [hwC2_eq]; exact hP_pre 2 q' _)
      (fun q' => by rw [hwC2_eq]; exact hP_pre 4 q' _) p
    rw [hc3]; simp only [matToVec, Matrix.add_apply]; ring
  have hZ10 : ∀ p : Fin H, wC7.getD (baseComb + 4 * H + p.val) 0 =
      matToVec (P7 1 + P7 3) p := fun p => by
    have hp := p.isLt
    rw [hwC7_4, evalLinFormWiresFrom_prefix'' wC4 _ (by omega)]
    have hc4 := hC4.2.2.2 wC3 (matToVec (P7 1)) (matToVec (P7 3)) hwC3_len
      (fun q' => by rw [hwC3_eq]; exact hP_pre 1 q' _)
      (fun q' => by rw [hwC3_eq]; exact hP_pre 3 q' _) p
    rw [hc4]; simp only [matToVec, Matrix.add_apply]; ring
  have hZ11 : ∀ p : Fin H, wC7.getD (baseComb + 7 * H + p.val) 0 =
      matToVec (P7 0 - P7 1 + P7 2 + P7 5) p := fun p => by
    have hc5 := hC5.2.2.2 wC4 (matToVec (P7 0)) (matToVec (P7 1)) hwC4_len
      (fun q' => by rw [hwC4_eq]; exact hP_pre 0 q' _)
      (fun q' => by rw [hwC4_eq]; exact hP_pre 1 q' _)
    have hc6 := hC6.2.2.2 wC5 (fun q' => matToVec (P7 0) q' + (-1) * matToVec (P7 1) q')
      (matToVec (P7 2)) hwC5_len hc5 (fun q' => by rw [hwC5_eq]; exact hP_pre 2 q' _)
    have hc7 := hC7.2.2.2 wC6
      (fun q' => (matToVec (P7 0) q' + (-1) * matToVec (P7 1) q') + 1 * matToVec (P7 2) q')
      (matToVec (P7 5)) hwC6_len hc6 (fun q' => by rw [hwC6_eq]; exact hP_pre 5 q' _) p
    rw [hc7]; simp only [matToVec, Matrix.add_apply, Matrix.sub_apply]; ring
  let i' : Fin h := ⟨i.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let k' : Fin h := ⟨k.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  simp only [strassenStep, LinFormCirc.evalVec, Equiv.symm_apply_apply]
  rw [evalLinFormWiresFrom_append'']
  change (evalLinFormWiresFrom wO1 (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7)).getD _ 0 = _
  rw [← hwC7_eq]
  by_cases hi : i.val < 2 ^ q <;> by_cases hk : k.val < 2 ^ q
  · simp only [hi, hk, ↓reduceIte]
    rw [hZ00 (finProdFinEquiv (i', k'))]; simp only [matToVec, Equiv.symm_apply_apply]; rfl
  · simp only [hi, hk, ↓reduceIte]
    rw [hZ01 (finProdFinEquiv (i', k'))]; simp only [matToVec, Equiv.symm_apply_apply]; rfl
  · simp only [hi, hk, ↓reduceIte]
    rw [hZ10 (finProdFinEquiv (i', k'))]; simp only [matToVec, Equiv.symm_apply_apply]; rfl
  · simp only [hi, hk, ↓reduceIte]
    rw [hZ11 (finProdFinEquiv (i', k'))]; simp only [matToVec, Equiv.symm_apply_apply]; rfl

private theorem strassenStep_spec {q : Nat} (S : BilinMatMulCirc ℝ (2 ^ q))
    (hSWF_all : S.WellFormed = true) (hSbnd : S.AllSymBounded 1) (hScomp : S.ComputesMatMul) :
    let B := strassenStep S
    B.WellFormed = true ∧
    B.AllSymBounded 1 ∧
    B.ComputesMatMul ∧
    B.numMul = 7 * S.numMul ∧
    B.size = 7 * S.size + 18 * 4 ^ q := by
  dsimp only
  have hSWF := hSWF_all
  simp only [BilinMatMulCirc.WellFormed, Bool.and_eq_true] at hSWF
  have hL := strassenStep_left_spec S hSWF.1.1 hSbnd.1
  have hR := strassenStep_right_spec S hSWF.1.2 hSbnd.2.1
  have hO := strassenStep_out_spec S hSWF.2 hSbnd.2.2
  have hH4 : 2 ^ q * 2 ^ q = 4 ^ q := by rw [← Nat.mul_pow]
  have hWF : (strassenStep S).WellFormed = true := by
    simp [BilinMatMulCirc.WellFormed, hL.2.1, hR.2.1, hO.2.1]
  have hbnd : (strassenStep S).AllSymBounded 1 := ⟨hL.2.2.1, hR.2.2.1, hO.2.2.1⟩
  have hS_eq : (strassenStep S).size = 7 * S.size + 18 * 4 ^ q := by
    rw [← hH4]
    simp only [BilinMatMulCirc.size, hL.1, hR.1, hO.1]
    change _ + _ + 7 * S.numMul + _ = _
    ring
  have hcomp : (strassenStep S).ComputesMatMul := by
    intro X Y
    let h := 2 ^ q
    let A := quadBlock q false false X
    let B := quadBlock q false true X
    let C := quadBlock q true false X
    let D := quadBlock q true true X
    let E := quadBlock q false false Y
    let F := quadBlock q false true Y
    let G := quadBlock q true false Y
    let Hm := quadBlock q true true Y
    let X7 : Fin 7 → Matrix (Fin h) (Fin h) ℝ := fun k =>
      match k.val with
      | 0 => A + D | 1 => C + D | 2 => A | 3 => D | 4 => A + B | 5 => C - A | _ => B - D
    let Y7 : Fin 7 → Matrix (Fin h) (Fin h) ℝ := fun k =>
      match k.val with
      | 0 => E + Hm | 1 => E | 2 => F - Hm | 3 => G - E | 4 => Hm | 5 => E + F | _ => G + Hm
    let P7 : Fin 7 → Matrix (Fin h) (Fin h) ℝ := fun k => X7 k * Y7 k
    let prodAll : Fin (7 * S.numMul) → ℝ := fun u =>
      (strassenStep S).leftCirc.evalVec (matToVec X) u *
      (strassenStep S).rightCirc.evalVec (matToVec Y) u
    have hP_eval : ∀ (idx : Fin 7) (p : Fin (h * h)),
        S.outCirc.evalVec (fun t => prodAll (finProdFinEquiv (idx, t))) p =
          matToVec (P7 idx) p := by
      intro idx p
      have harg : (fun t => prodAll (finProdFinEquiv (idx, t))) =
          (fun t => S.leftCirc.evalVec (matToVec (X7 idx)) t *
            S.rightCirc.evalVec (matToVec (Y7 idx)) t) := by
        funext t
        exact congrArg₂ (· * ·) (hL.2.2.2 X idx t) (hR.2.2.2 Y idx t)
      rw [harg]
      have hc := hScomp (X7 idx) (Y7 idx)
      have hpt := congrArg (fun M : Matrix (Fin h) (Fin h) ℝ =>
        M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) hc
      simp only [BilinMatMulCirc.eval, vecToMat, Matrix.of_apply, Prod.mk.eta,
        Equiv.apply_symm_apply] at hpt
      exact hpt
    have hStr00 : P7 0 + P7 3 - P7 4 + P7 6 = A * E + B * G := by
      change (A + D) * (E + Hm) + D * (G - E) - (A + B) * Hm + (B - D) * (G + Hm) = A * E + B * G
      noncomm_ring
    have hStr01 : P7 2 + P7 4 = A * F + B * Hm := by
      change A * (F - Hm) + (A + B) * Hm = A * F + B * Hm
      noncomm_ring
    have hStr10 : P7 1 + P7 3 = C * E + D * G := by
      change (C + D) * E + D * (G - E) = C * E + D * G
      noncomm_ring
    have hStr11 : P7 0 - P7 1 + P7 2 + P7 5 = C * F + D * Hm := by
      change (A + D) * (E + Hm) - (C + D) * E + A * (F - Hm) + (C - A) * (E + F) = C * F + D * Hm
      noncomm_ring
    ext i k
    have h2 : 2 ^ (q + 1) = h + h := by rw [Nat.pow_succ, Nat.mul_two]
    let i' : Fin h := ⟨i.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let k' : Fin h := ⟨k.val % h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have ho := hO.2.2.2 prodAll P7 hP_eval i k
    change (strassenStep S).outCirc.evalVec prodAll (finProdFinEquiv (i, k)) = (X * Y) i k
    rw [ho]
    by_cases hi : i.val < 2 ^ q <;> by_cases hk : k.val < 2 ^ q
    · simp only [hi, hk, ↓reduceIte, hStr00]
      have hqb := congrArg (fun M : Matrix (Fin h) (Fin h) ℝ => M i' k')
        (quadBlock_mul q false false X Y)
      rw [← hqb]
      simp only [quadBlock, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        i', k', h, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk]
    · simp only [hi, hk, ↓reduceIte, hStr01]
      have hqb := congrArg (fun M : Matrix (Fin h) (Fin h) ℝ => M i' k')
        (quadBlock_mul q false true X Y)
      rw [← hqb]
      have hkm : 2 ^ q + k.val % 2 ^ q = k.val := by
        have hk_lt : k.val < h + h := h2 ▸ k.isLt
        have hk_ge : 2 ^ q ≤ k.val := Nat.le_of_not_lt hk
        rw [Nat.mod_eq_sub_mod hk_ge, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [quadBlock, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        i', k', h, Nat.mod_eq_of_lt hi, hkm]
    · simp only [hi, hk, ↓reduceIte, hStr10]
      have hqb := congrArg (fun M : Matrix (Fin h) (Fin h) ℝ => M i' k')
        (quadBlock_mul q true false X Y)
      rw [← hqb]
      have him : 2 ^ q + i.val % 2 ^ q = i.val := by
        have hi_lt : i.val < h + h := h2 ▸ i.isLt
        have hi_ge : 2 ^ q ≤ i.val := Nat.le_of_not_lt hi
        rw [Nat.mod_eq_sub_mod hi_ge, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [quadBlock, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        i', k', h, him, Nat.mod_eq_of_lt hk]
    · simp only [hi, hk, ↓reduceIte, hStr11]
      have hqb := congrArg (fun M : Matrix (Fin h) (Fin h) ℝ => M i' k')
        (quadBlock_mul q true true X Y)
      rw [← hqb]
      have him : 2 ^ q + i.val % 2 ^ q = i.val := by
        have hi_lt : i.val < h + h := h2 ▸ i.isLt
        have hi_ge : 2 ^ q ≤ i.val := Nat.le_of_not_lt hi
        rw [Nat.mod_eq_sub_mod hi_ge, Nat.mod_eq_of_lt (by omega)]; omega
      have hkm : 2 ^ q + k.val % 2 ^ q = k.val := by
        have hk_lt : k.val < h + h := h2 ▸ k.isLt
        have hk_ge : 2 ^ q ≤ k.val := Nat.le_of_not_lt hk
        rw [Nat.mod_eq_sub_mod hk_ge, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [quadBlock, Matrix.of_apply, ↓reduceIte, i', k', h, him, hkm]
  exact ⟨hWF, hbnd, hcomp, rfl, hS_eq⟩

/-- **Strassen `O(n^{log₂ 7})` Bounded-Coefficient (`c = 1`) Upper Bound
(`strassenMatMulCircuit_spec`):**
For every `q : Nat` (`n = 2 ^ q`), `strassenMatMulCircuit q` is well-formed, uses strictly
`{+1, -1}` unit coefficients (`AllSymBounded 1`), computes `X * Y` on all `n × n` real matrices,
uses exactly `7 ^ q` multiplications, and has total gate count
`size = 7 * 7 ^ q - 6 * 4 ^ q ≤ 7 * 7 ^ q`
(equivalently `(size : ℝ) ≤ 7 * (n : ℝ) ^ (Real.logb 2 7)`). -/
theorem strassenMatMulCircuit_spec :
    ∀ q : Nat,
      let B := strassenMatMulCircuit q
      B.WellFormed = true ∧
      B.AllSymBounded 1 ∧
      B.ComputesMatMul ∧
      B.numMul = 7 ^ q ∧
      B.size + 6 * 4 ^ q = 7 * 7 ^ q ∧
      B.size ≤ 7 * 7 ^ q
  | 0 => by
      refine ⟨by simp [BilinMatMulCirc.WellFormed, strassenMatMulCircuit, LinFormCirc.WellFormed,
          linFormGatesValidFrom],
        ⟨fun g hg => by simp [strassenMatMulCircuit] at hg,
         fun g hg => by simp [strassenMatMulCircuit] at hg,
         fun g hg => by simp [strassenMatMulCircuit] at hg⟩, ?_,
        by simp [strassenMatMulCircuit],
        by simp [strassenMatMulCircuit, BilinMatMulCirc.size, LinFormCirc.size],
        by simp [strassenMatMulCircuit, BilinMatMulCirc.size, LinFormCirc.size]⟩
      intro X Y
      ext i k
      fin_cases i; fin_cases k
      simp [strassenMatMulCircuit, BilinMatMulCirc.eval, vecToMat, LinFormCirc.evalVec,
        evalLinFormWiresFrom, initWireVals, matToVec, Matrix.mul_apply]
      have h1 : (finProdFinEquiv.symm (0 : Fin (2 ^ 0 * 2 ^ 0))).1 = (0 : Fin (2 ^ 0)) :=
        Fin.ext (Nat.lt_one_iff.mp (finProdFinEquiv.symm (0 : Fin (2 ^ 0 * 2 ^ 0))).1.isLt)
      have h2 : (finProdFinEquiv.symm (0 : Fin (2 ^ 0 * 2 ^ 0))).2 = (0 : Fin (2 ^ 0)) :=
        Fin.ext (Nat.lt_one_iff.mp (finProdFinEquiv.symm (0 : Fin (2 ^ 0 * 2 ^ 0))).2.isLt)
      rw [h1, h2]
  | q + 1 => by
      have ih := strassenMatMulCircuit_spec q
      dsimp only at ih
      have hst := strassenStep_spec (strassenMatMulCircuit q) ih.1 ih.2.1 ih.2.2.1
      dsimp only at hst
      refine ⟨hst.1, hst.2.1, hst.2.2.1, ?_, ?_, ?_⟩
      · change (strassenStep (strassenMatMulCircuit q)).numMul = 7 ^ (q + 1)
        rw [hst.2.2.2.1, ih.2.2.2.1, Nat.pow_succ, Nat.mul_comm]
      · change (strassenStep (strassenMatMulCircuit q)).size + 6 * 4 ^ (q + 1) = 7 * 7 ^ (q + 1)
        rw [hst.2.2.2.2]
        have hih := ih.2.2.2.2.1
        have h4p : 4 ^ (q + 1) = 4 * 4 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
        have h7p : 7 ^ (q + 1) = 7 * 7 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · change (strassenStep (strassenMatMulCircuit q)).size ≤ 7 * 7 ^ (q + 1)
        rw [hst.2.2.2.2]
        have hih := ih.2.2.2.2.1
        have h4p : 4 ^ (q + 1) = 4 * 4 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
        have h7p : 7 ^ (q + 1) = 7 * 7 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-- Real-exponent form of Strassen's bounded-coefficient upper bound:
`((strassenMatMulCircuit q).size : ℝ) ≤ 7 * ((2 ^ q : Nat) : ℝ) ^ (Real.logb 2 7)`. -/
theorem strassenMatMulCircuit_rpow_bound (q : Nat) :
    ((strassenMatMulCircuit q).size : ℝ) ≤ 7 * ((2 ^ q : Nat) : ℝ) ^ (Real.logb 2 7) := by
  have hsp := strassenMatMulCircuit_spec q
  have h1 : ((strassenMatMulCircuit q).size : ℝ) ≤ 7 * (7 : ℝ) ^ q := by
    have : (strassenMatMulCircuit q).size ≤ 7 * 7 ^ q := hsp.2.2.2.2.2
    exact_mod_cast this
  have hrpow : ((2 ^ q : Nat) : ℝ) ^ (Real.logb 2 7) = (7 : ℝ) ^ q := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) q,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (q : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  rwa [hrpow]

/-- **Bounded-Coefficient Matrix-Product Complexity Sandwich (`raz03_matmul_sandwich`):**
For every `q ≥ 1` (`n = 2 ^ q`), the unit-bounded (`c = 1`) matrix-product complexity is
unconditionally sandwiched between Raz's `Ω(n² log n)` lower bound and Strassen's `O(n^{log₂ 7})`
and naive `O(n³)` upper bounds (all verified non-vacuous):
1. Lower bound: every well-formed `c`-bounded general arithmetic circuit (`c ≥ 1`) computing
   `n × n` matrix multiplication satisfies `n² * q / (80 * log₂ (2 * c)) ≤ C.size`.
2. Strassen upper bound: `(strassenMatMulCircuit q).toArithCirc` is well-formed, `c = 1` bounded,
   computes `X * Y`, and has size `≤ 7 * n^{log₂ 7}`.
3. Naive upper bound: `(naiveMatMulCircuit n).toArithCirc` is well-formed, `c = 1` bounded,
   computes `X * Y`, and has size `≤ 2 * n³`. -/
theorem raz03_matmul_sandwich {q : Nat} (hq : 1 ≤ q) :
    let n : Nat := 2 ^ q
    (∀ (C : MatMulArithCirc ℝ n) (c : ℝ),
      C.WellFormed = true → 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
      ((n : ℝ) ^ 2) * (q : ℝ) / (80 * Real.logb 2 (2 * c)) ≤ (C.size : ℝ)) ∧
    (∃ C : MatMulArithCirc ℝ n,
      C.WellFormed = true ∧ C.AllSymBounded 1 ∧ C.ComputesMatMul ∧
      (C.size : ℝ) ≤ 7 * (n : ℝ) ^ (Real.logb 2 7)) ∧
    (∃ C : MatMulArithCirc ℝ n,
      C.WellFormed = true ∧ C.AllSymBounded 1 ∧ C.ComputesMatMul ∧
      C.size ≤ 2 * n ^ 3) := by
  dsimp only
  have _ := hq
  let n : Nat := 2 ^ q
  have hn1 : 1 ≤ n := Nat.one_le_pow q 2 (by decide)
  have hstr := strassenMatMulCircuit_spec q
  have hstrA := (strassenMatMulCircuit q).toArithCirc_spec hstr.1 1 hstr.2.1
  have hnai := naiveMatMulCircuit_spec hn1
  have hnaiA := (naiveMatMulCircuit n).toArithCirc_spec hnai.1 1 hnai.2.1
  refine ⟨fun C c hWF hc hb hcomp => (raz03_arith_pow2_lb hq C hWF c hc hb hcomp).2,
    ⟨(strassenMatMulCircuit q).toArithCirc, hstrA.1, hstrA.2.2.1,
      fun X Y => (hstrA.2.2.2 X Y).trans (hstr.2.2.1 X Y), ?_⟩,
    ⟨(naiveMatMulCircuit n).toArithCirc, hnaiA.1, hnaiA.2.2.1,
      fun X Y => (hnaiA.2.2.2 X Y).trans (hnai.2.2.1 X Y), ?_⟩⟩
  · rw [hstrA.2.1]; exact strassenMatMulCircuit_rpow_bound q
  · rw [hnaiA.2.1]; exact hnai.2.2.2.2.2

/-! ## Section 4: Direct Contrast with Morgenstern (1973) -/

/-- **Raz (2003) vs. Morgenstern (1973) Complexity Contrast (`raz03_vs_morgenstern_contrast`):**
Packages the progression from Morgenstern's linear-circuit theorem to Raz's non-linear arithmetic
circuit theorem for `n = 2 ^ q` (`q ≥ 1`):
1. **Morgenstern (1973) Linear Dichotomy:** For `n`-input unit-bounded linear circuits computing
   `sylvesterHad q`, `fastWHTCirc ℝ q` achieves `size = q * n` and every unit-bounded linear
   circuit requires `q * n ≤ 2 * size`.
2. **Morgenstern Bounded vs. Unbounded Scaling Contrast:** With unbounded scalars, `(2^q) • 1`
   is computed in linear size `n` despite determinant `2 ^ (q * n)`, whereas bounded scalars force
   `Ω(n log n)`.
3. **Raz (2003) Non-Linear Lift:** For `2 n²`-input general arithmetic circuits (allowing
   unrestricted fan-in-2 multiplication gates alongside bounded-coefficient linear gates), matrix
   multiplication `X * Y` still requires `Ω_c(n² log n)` size — genuinely superlinear in the input
   dimension `2 n²`, yet achieved in `O(n^{log₂ 7})` by Strassen's unit-bounded circuit. -/
theorem raz03_vs_morgenstern_contrast {q : Nat} (hq : 1 ≤ q) :
    let n : Nat := 2 ^ q
    ((fastWHTCirc ℝ q).size = q * n ∧
     (∀ C : LinFormCirc ℝ n n,
       C.WellFormed = true → C.AllAsymBounded 1 → C.toMatrix = sylvesterHad q →
       q * n ≤ 2 * C.size)) ∧
    ((diagScaleCirc (fun _ : Fin n => ((n : Nat) : ℝ))).size = n ∧
     Matrix.det (diagScaleCirc (fun _ : Fin n => ((n : Nat) : ℝ))).toMatrix = (2 : ℝ) ^ (q * n)) ∧
    (∀ (C : MatMulArithCirc ℝ n) (c : ℝ),
      C.WellFormed = true → 1 ≤ c → C.AllSymBounded c → C.ComputesMatMul →
      ((n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ 80 * (C.size : ℝ) * Real.log (2 * c)) ∧
    ((strassenMatMulCircuit q).size : ℝ) ≤ 7 * (n : ℝ) ^ (Real.logb 2 7) := by
  have hm1 := morgenstern_sylvester_theta_n_log_n (R := ℝ) q
  have hm2 := morgenstern_bounded_vs_unbounded_contrast q
  exact ⟨⟨hm1.1, hm1.2.2⟩, ⟨hm2.2.1, hm2.2.2.1⟩,
    fun C c hWF hc hb hcomp => (raz03_arith_pow2_lb hq C hWF c hc hb hcomp).1,
    strassenMatMulCircuit_rpow_bound q⟩

end PNP.Raz03MatMulN2LogNLowerBoundTheorem
