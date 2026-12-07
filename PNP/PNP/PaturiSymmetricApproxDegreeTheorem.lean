/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.PaturiMinskyPapertSymCore
import PNP.PaturiMarkovChebyshevDegreeLB
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum

/-!
# Paturi's $\Theta(\sqrt{n \cdot m(f)})$ Theorem, Fejér Upper Bound, and Concrete Benchmarks

This module completes Ramamohan Paturi's tight characterization of symmetric approximate
polynomial degree (*STOC 1992*, pp. 468–474, `doi:10.1145/129712.129758`):

1. **Exact Parity Approximate Degree (`parity_approxDeg_eq_n`):**
   For every `0 ≤ ε < 1/2` and `n ≥ 1`, `approxDeg (parityBoolFn n) ε = n` via the
   forward-difference vanishing identity on `(q(X) - 1/2)`.
2. **Paturi's $O(\sqrt{n \cdot m(f)})$ Upper Bound (`paturi_approxDeg_upper_bound`):**
   Constructs an explicit `ε`-approximator of degree `≤ paturiUpperConst ε * √(n · m(f))`
   for every `ε > 0` and symmetric `f : (Fin n → Bool) → Bool`, using a linear combination of
   shifted Fejér localization kernels `toEvenSymPoly (fejerCosSum s) θ_j` on the outer jumps
   `{0, ..., m - 1}` and `{n - m + 1, ..., n}` surrounding the constant middle band.
3. **Two-Sided Characterization & Benchmark Suite:**
   - Combines Module 2 and Section 2 into the two-sided theorem `paturi_symmetric_approxDeg_theta`.
   - Specializes to `OR_n`, `AND_n` (`Θ(√n)`), thresholds `Th^n_k` (`Θ(√(k(n-k+1)))`),
     `EXACT_k^n` (`Θ(√(n · min(k, n-k)))`), and `MAJ_n` (`Θ(n)`).
   - Proves the `O(1)`-vs-`Ω(n)` contrast `paturi_approx_vs_threshold_deg_contrast` between
     sign-representing threshold degree `ptfDeg` and bounded-error approximate degree `approxDeg`.
-/

namespace PNP.PaturiSymApprox

open scoped BigOperators

/-! ## Section 1: Exact `ε`-Approximate Degree `n` for `PARITY_n` -/

/-- For every `0 ≤ ε < 1/2` and `n ≥ 1`, any univariate `ε`-approximator of `parityProfile`
on `{0, ..., n}` has degree at least `n`, hence `univariateApproxDeg parityProfile n ε = n`. -/
theorem parity_univariate_approxDeg_eq_n {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (_hn : 1 ≤ n) : univariateApproxDeg parityProfile n ε = n := by
  apply le_antisymm (univariateApproxDeg_le_n parityProfile n hε0).2
  by_contra hlt
  push Not at hlt
  have hnonempty : {d : ℕ | HasUnivariateApproxDeg parityProfile n ε d}.Nonempty :=
    ⟨n, (univariateApproxDeg_le_n parityProfile n hε0).1⟩
  obtain ⟨q, hq_deg, hq_app⟩ := Nat.sInf_mem hnonempty
  let q' : Polynomial ℝ := q - Polynomial.C (1 / 2 : ℝ)
  have hq'_deg : q'.natDegree < n :=
    lt_of_le_of_lt ((Polynomial.natDegree_sub_C).trans_le hq_deg) hlt
  have hzero := forwardDiff_poly_zero hq'_deg
  have hterm : ∀ j ≤ n, (1 / 2 - ε : ℝ) ≤
      (-1 : ℝ) ^ (j + 1) * (q'.eval (j : ℝ)) := by
    intro j hj
    have happ := hq_app j hj
    simp only [q', Polynomial.eval_sub, Polynomial.eval_C]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · have hp : parityProfile j = false := by simp [parityProfile, hj0]
      simp only [hp, Bool.false_eq_true, ↓reduceIte, sub_zero] at happ
      have hodd : (-1 : ℝ) ^ (j + 1) = -1 := by
        obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
        rw [hk, pow_add, pow_mul]; norm_num
      rw [hodd]
      linarith [(abs_le.mp happ).2]
    · have hp : parityProfile j = true := by simp [parityProfile, hj1]
      simp only [hp, ↓reduceIte] at happ
      have heven : (-1 : ℝ) ^ (j + 1) = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
        rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
        norm_num
      rw [heven, one_mul]
      linarith [(abs_le.mp happ).1]
  have hsign : ∀ j ≤ n, (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n - j)) = (-1 : ℝ) ^ (j + 1) := by
    intro j hj
    rw [← pow_add, show n + 1 + (n - j) = (j + 1) + 2 * (n - j) by omega, pow_add, pow_mul]
    norm_num
  have hmul_zero : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((-1 : ℝ) ^ (j + 1) * q'.eval (j : ℝ)) = 0 := by
    have h1 : (-1 : ℝ) ^ (n + 1) * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q'.eval (j : ℝ) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((-1 : ℝ) ^ (j + 1) * q'.eval (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * q'.eval (j : ℝ))
          = (n.choose j : ℝ) * (((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n - j)) * q'.eval (j : ℝ)) := by
            ring
        _ = (n.choose j : ℝ) * ((-1 : ℝ) ^ (j + 1) * q'.eval (j : ℝ)) := by rw [hsign j hjle]
    rw [← h1, hzero, mul_zero]
  have hpos_sum : (2 : ℝ) ^ n * (1 / 2 - ε) ≤ ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((-1 : ℝ) ^ (j + 1) * q'.eval (j : ℝ)) := by
    have hch : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (1 / 2 - ε) =
        (2 : ℝ) ^ n * (1 / 2 - ε) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    rw [← hch]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
  have hgt : 0 < (2 : ℝ) ^ n * (1 / 2 - ε) := by positivity
  linarith

/-- **Exact `ε`-Approximate Degree of `PARITY_n` (`parity_approxDeg_eq_n`):**
For every `0 ≤ ε < 1/2` and `n ≥ 1`, `approxDeg (parityBoolFn n) ε = n`. -/
theorem parity_approxDeg_eq_n {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) : approxDeg (parityBoolFn n) ε = n := by
  unfold parityBoolFn
  rw [approxDeg_eq_univariateApproxDeg parityProfile n hε0]
  exact parity_univariate_approxDeg_eq_n hε0 hε_lt hn

/-! ## Section 2: Fejér Kernel Construction and Paturi's $O(\sqrt{n \cdot m(f)})$ Upper Bound -/

/-- Explicit integer scale factor `C(ε)` controlling the Fejér kernel degree in Paturi's upper
bound (`C(ε) ≥ 72 / √(min ε (1/2))`). -/
noncomputable def paturiUpperScale (ε : ℝ) : ℕ :=
  Nat.ceil (72 / Real.sqrt (min ε (1 / 2))) + 10

/-- Explicit leading constant `paturiUpperConst ε = 2 * C(ε) + 4` in Paturi's `O(√(n · m(f)))`
upper bound. -/
noncomputable def paturiUpperConst (ε : ℝ) : ℝ :=
  2 * (paturiUpperScale ε : ℝ) + 4

/-- Positivity of `paturiUpperConst ε`. -/
theorem paturiUpperConst_pos (ε : ℝ) : 0 < paturiUpperConst ε := by
  unfold paturiUpperConst; positivity

private theorem paturiUpperScale_ge10 (ε : ℝ) : 10 ≤ paturiUpperScale ε := by
  unfold paturiUpperScale; omega

private theorem paturiUpperScale_sq_mul_ge {ε : ℝ} (hε : 0 < ε) :
    5184 ≤ ε * (paturiUpperScale ε : ℝ) ^ 2 := by
  set ε₀ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hrt_pos : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀_pos
  have hC_ge : 72 / Real.sqrt ε₀ ≤ (paturiUpperScale ε : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [ε₀]; unfold paturiUpperScale; omega :
      Nat.ceil (72 / Real.sqrt ε₀) ≤ paturiUpperScale ε))
  have hsq : (72 / Real.sqrt ε₀) ^ 2 ≤ (paturiUpperScale ε : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hC_ge 2
  rw [div_pow, Real.sq_sqrt hε₀_pos.le] at hsq
  have hmul : (72 : ℝ) ^ 2 ≤ ε₀ * (paturiUpperScale ε : ℝ) ^ 2 := by
    rw [mul_comm]; exact (div_le_iff₀ hε₀_pos).mp hsq
  calc (5184 : ℝ) = (72 : ℝ) ^ 2 := by norm_num
    _ ≤ ε₀ * (paturiUpperScale ε : ℝ) ^ 2 := hmul
    _ ≤ ε * (paturiUpperScale ε : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hε₀_le (sq_nonneg _)

private theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (h N hN).trans (by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity])
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
      rcases eq_or_ne M 0 with rfl | hM0
      · simp; norm_num
      · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
        have ih' := ih hM1
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        rw [show M + 1 + 1 = (M + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
        have hstep : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
          have hid : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) =
              1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [hid]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M ≤ M + 1)) (by positivity)
        push_cast at ih' hstep ⊢
        linarith [ih', hstep]

private theorem arccos_mono_antitone {x y : ℝ} (hx : -1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.arccos y ≤ Real.arccos x := by
  by_contra hlt
  have h1 : Real.arccos x < Real.arccos y := lt_of_not_ge hlt
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi y) h1
  rw [Real.cos_arccos hx (hxy.trans hy), Real.cos_arccos (hx.trans hxy) hy] at hcos
  linarith

private theorem gridVal_mem_Icc {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (1 - 2 * (j : ℝ) / (n : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hj_le : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h2jn : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hnpos]; linarith
  have hnn : 0 ≤ 2 * (j : ℝ) / (n : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

private noncomputable def gridTheta (n j : ℕ) : ℝ :=
  Real.arccos (1 - 2 * (j : ℝ) / (n : ℝ))

private theorem gridTheta_mem_Icc (n j : ℕ) : gridTheta n j ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private theorem gridTheta_le_pi_mul_sqrt {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    gridTheta n k ≤ Real.pi * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
  have hmem := gridVal_mem_Icc hn hk
  have hθ := gridTheta_mem_Icc n k
  have hsin_sq : Real.sin (gridTheta n k / 2) ^ 2 = (k : ℝ) / (n : ℝ) := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (gridTheta n k / 2) = gridTheta n k by ring]
    dsimp [gridTheta]; rw [Real.cos_arccos hmem.1 hmem.2]; ring
  have hsin_nn : 0 ≤ Real.sin (gridTheta n k / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsin_eq : Real.sin (gridTheta n k / 2) = Real.sqrt ((k : ℝ) / (n : ℝ)) := by
    rw [← Real.sqrt_sq hsin_nn, hsin_sq]
  have hmul := Real.mul_le_sin (by linarith [hθ.1]) (by linarith [hθ.2] : gridTheta n k / 2 ≤ Real.pi / 2)
  rw [hsin_eq] at hmul
  calc gridTheta n k = Real.pi * ((2 / Real.pi) * (gridTheta n k / 2)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ Real.pi * Real.sqrt ((k : ℝ) / (n : ℝ)) := by gcongr

private theorem gridTheta_le_pi_div_three {n m j : ℕ} (hn : 1 ≤ n) (hm4 : 4 * m ≤ n) (hj : j ≤ m) :
    gridTheta n j ≤ Real.pi / 3 := by
  have hj_le : j ≤ n := by omega
  have hmem := gridVal_mem_Icc hn hj_le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h4j : (4 * j : ℝ) ≤ n := by exact_mod_cast (by omega : 4 * j ≤ n)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (j : ℝ) / (n : ℝ) := by
    have : 2 * (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
    linarith
  have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact (arccos_mono_antitone (by norm_num) hhalf hmem.2).trans_eq harc

private theorem gridTheta_diff_ge_of_lt {n m j i : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hi : i ≤ 2 * m) (hin : i ≤ n) (hji : j < i) :
    (1 / 3 : ℝ) * ((i : ℝ) - (j : ℝ)) / Real.sqrt ((n : ℝ) * (m : ℝ)) ≤
      gridTheta n i - gridTheta n j := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hj_le : j ≤ n := by omega
  have hmem_i := gridVal_mem_Icc hn hin
  have hmem_j := gridVal_mem_Icc hn hj_le
  have hcos_i : Real.cos (gridTheta n i) = 1 - 2 * (i : ℝ) / (n : ℝ) := Real.cos_arccos hmem_i.1 hmem_i.2
  have hcos_j : Real.cos (gridTheta n j) = 1 - 2 * (j : ℝ) / (n : ℝ) := Real.cos_arccos hmem_j.1 hmem_j.2
  have hθi := gridTheta_mem_Icc n i
  have hθj := gridTheta_mem_Icc n j
  have hθji_lt : gridTheta n j < gridTheta n i := by
    by_contra hle
    have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hθi.1 hθj.2 (not_lt.mp hle)
    rw [hcos_i, hcos_j] at hcos_le
    have hji_r : (j : ℝ) < i := by exact_mod_cast hji
    have : 2 * (j : ℝ) / (n : ℝ) < 2 * (i : ℝ) / (n : ℝ) := by gcongr
    linarith
  have htrig : Real.cos (gridTheta n j) - Real.cos (gridTheta n i) =
      2 * Real.sin ((gridTheta n i + gridTheta n j) / 2) *
        Real.sin ((gridTheta n i - gridTheta n j) / 2) := by
    conv_lhs =>
      rw [show gridTheta n j = (gridTheta n i + gridTheta n j) / 2 - (gridTheta n i - gridTheta n j) / 2 by ring,
        show gridTheta n i = (gridTheta n i + gridTheta n j) / 2 + (gridTheta n i - gridTheta n j) / 2 by ring,
        Real.cos_sub, Real.cos_add]
    ring
  have hdiff_cos : 2 * ((i : ℝ) - (j : ℝ)) / (n : ℝ) =
      2 * Real.sin ((gridTheta n i + gridTheta n j) / 2) *
        Real.sin ((gridTheta n i - gridTheta n j) / 2) := by
    rw [← htrig, hcos_j, hcos_i]; ring
  have hsin1 : 0 ≤ Real.sin ((gridTheta n i + gridTheta n j) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθi.1, hθj.1]) (by linarith [hθi.2, hθj.2])
  have hsin2 : 0 ≤ Real.sin ((gridTheta n i - gridTheta n j) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθi.2, hθj.1])
  have hle1 : Real.sin ((gridTheta n i + gridTheta n j) / 2) ≤ (gridTheta n i + gridTheta n j) / 2 :=
    Real.sin_le (by linarith [hθi.1, hθj.1])
  have hle2 : Real.sin ((gridTheta n i - gridTheta n j) / 2) ≤ (gridTheta n i - gridTheta n j) / 2 :=
    Real.sin_le (by linarith)
  have hprod : 4 * ((i : ℝ) - (j : ℝ)) / (n : ℝ) ≤
      (gridTheta n i + gridTheta n j) * (gridTheta n i - gridTheta n j) := by
    have h1 := (mul_le_mul hle1 hle2 hsin2 (by linarith [hθi.1, hθj.1])).trans_eq (by ring :
      (gridTheta n i + gridTheta n j) / 2 * ((gridTheta n i - gridTheta n j) / 2) =
        (gridTheta n i + gridTheta n j) * (gridTheta n i - gridTheta n j) / 4)
    calc 4 * ((i : ℝ) - (j : ℝ)) / (n : ℝ)
        = 2 * (2 * ((i : ℝ) - (j : ℝ)) / (n : ℝ)) := by ring
      _ = 4 * (Real.sin ((gridTheta n i + gridTheta n j) / 2) *
            Real.sin ((gridTheta n i - gridTheta n j) / 2)) := by rw [hdiff_cos]; ring
      _ ≤ 4 * ((gridTheta n i + gridTheta n j) * (gridTheta n i - gridTheta n j) / 4) := by gcongr
      _ = (gridTheta n i + gridTheta n j) * (gridTheta n i - gridTheta n j) := by ring
  have hsum_le : gridTheta n i + gridTheta n j ≤ 12 * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
    have hrt2 : Real.sqrt ((2 * m : ℕ) / (n : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
      have hid : ((2 * m : ℕ) : ℝ) / (n : ℝ) = 2 * ((m : ℝ) / (n : ℝ)) := by push_cast; ring
      rw [hid, Real.sqrt_mul (by norm_num)]
      have hs2 : Real.sqrt 2 ≤ 3 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
    have hi_le : gridTheta n i ≤ (3 / 2 : ℝ) * Real.pi * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
      (gridTheta_le_pi_mul_sqrt hn hin).trans ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hnpos.le))
        Real.pi_pos.le).trans (by calc Real.pi * Real.sqrt ((2 * m : ℕ) / (n : ℝ))
          ≤ Real.pi * ((3 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by gcongr
          _ = (3 / 2 : ℝ) * Real.pi * Real.sqrt ((m : ℝ) / (n : ℝ)) := by ring))
    have hj_le' : gridTheta n j ≤ (3 / 2 : ℝ) * Real.pi * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
      (gridTheta_le_pi_mul_sqrt hn hj_le).trans ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : j ≤ 2 * m)) hnpos.le))
        Real.pi_pos.le).trans (by calc Real.pi * Real.sqrt ((2 * m : ℕ) / (n : ℝ))
          ≤ Real.pi * ((3 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by gcongr
          _ = (3 / 2 : ℝ) * Real.pi * Real.sqrt ((m : ℝ) / (n : ℝ)) := by ring))
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc gridTheta n i + gridTheta n j
        ≤ (3 : ℝ) * Real.pi * Real.sqrt ((m : ℝ) / (n : ℝ)) := by linarith
      _ ≤ 12 * Real.sqrt ((m : ℝ) / (n : ℝ)) := by gcongr; linarith
  have hprod2 : 4 * ((i : ℝ) - (j : ℝ)) / (n : ℝ) ≤
      12 * Real.sqrt ((m : ℝ) / (n : ℝ)) * (gridTheta n i - gridTheta n j) :=
    hprod.trans (mul_le_mul_of_nonneg_right hsum_le (by linarith))
  have hnm_pos : 0 < Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hnm_eq : (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
    have hid : (n : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) = (n : ℝ) * (m : ℝ) := by field_simp [hnpos.ne']
    conv_lhs => arg 1; rw [← Real.sqrt_sq hnpos.le]
    rw [← Real.sqrt_mul (sq_nonneg _), hid]
  rw [div_le_iff₀ hnm_pos]
  calc (1 / 3 : ℝ) * ((i : ℝ) - (j : ℝ))
      = ((n : ℝ) / 12) * (4 * ((i : ℝ) - (j : ℝ)) / (n : ℝ)) := by field_simp [hnpos.ne']; ring
    _ ≤ ((n : ℝ) / 12) * (12 * Real.sqrt ((m : ℝ) / (n : ℝ)) * (gridTheta n i - gridTheta n j)) := by
        gcongr
    _ = ((n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) * (gridTheta n i - gridTheta n j) := by ring
    _ = (gridTheta n i - gridTheta n j) * Real.sqrt ((n : ℝ) * (m : ℝ)) := by rw [hnm_eq, mul_comm]

private theorem fejer_evenSymPoly_grid_decay {n m s i j : ℕ} (hn : 1 ≤ n) (hm4 : 4 * m ≤ n)
    (hs : 1 ≤ s) (hi : i ≤ n) (hj : j < m) (hij : i ≠ j) :
    (toEvenSymPoly (fejerCosSum s) (gridTheta n j)).eval (1 - 2 * (i : ℝ) / (n : ℝ)) ≤
      72 / ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem_i := gridVal_mem_Icc hn hi
  have hmem_j := gridVal_mem_Icc hn (by omega : j ≤ n)
  have hcos_i : Real.cos (gridTheta n i) = 1 - 2 * (i : ℝ) / (n : ℝ) := Real.cos_arccos hmem_i.1 hmem_i.2
  have hcos_j : Real.cos (gridTheta n j) = 1 - 2 * (j : ℝ) / (n : ℝ) := Real.cos_arccos hmem_j.1 hmem_j.2
  rw [← hcos_i, eval_toEvenSymPoly]
  have hθi := gridTheta_mem_Icc n i
  have hθj := gridTheta_mem_Icc n j
  have hθj_le : gridTheta n j ≤ Real.pi / 3 := gridTheta_le_pi_div_three hn hm4 hj.le
  have hdiff_ne : gridTheta n i ≠ gridTheta n j := by
    intro heq
    have hc := congrArg Real.cos heq
    rw [hcos_i, hcos_j] at hc
    have : (i : ℝ) = (j : ℝ) := by
      have : 2 * (i : ℝ) / (n : ℝ) = 2 * (j : ℝ) / (n : ℝ) := by linarith
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ((div_eq_div_iff hnpos.ne' hnpos.ne').mp this |>
        fun h => mul_right_cancel₀ hnpos.ne' h)
    exact hij (by exact_mod_cast this)
  have hsin_minus : |gridTheta n i - gridTheta n j| / 6 ≤
      |Real.sin ((gridTheta n i - gridTheta n j) / 2)| := by
    have hhalf : |(gridTheta n i - gridTheta n j) / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num), abs_le]
      constructor <;> linarith [hθi.1, hθi.2, hθj.1, hθj_le]
    have h1 := Real.mul_abs_le_abs_sin hhalf
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 / Real.pi) * (|gridTheta n i - gridTheta n j| / 2) =
        |gridTheta n i - gridTheta n j| / Real.pi by ring] at h1
    have hpi6 : |gridTheta n i - gridTheta n j| / 6 ≤ |gridTheta n i - gridTheta n j| / Real.pi := by
      gcongr; linarith [Real.pi_lt_four]
    exact hpi6.trans h1
  have hsin_plus : |gridTheta n i - gridTheta n j| / 6 ≤
      |Real.sin ((gridTheta n i + gridTheta n j) / 2)| := by
    have hsum_bd : (gridTheta n i + gridTheta n j) / 2 ≤ 2 * Real.pi / 3 := by linarith [hθi.2, hθj_le]
    have hdiff_le_sum : |gridTheta n i - gridTheta n j| ≤ gridTheta n i + gridTheta n j :=
      abs_le.mpr ⟨by linarith [hθi.1, hθj.1], by linarith [hθi.1, hθj.1]⟩
    by_cases hle : (gridTheta n i + gridTheta n j) / 2 ≤ Real.pi / 2
    · have h1 := Real.mul_le_sin (by linarith [hθi.1, hθj.1]) hle
      have h2 : |gridTheta n i - gridTheta n j| / 6 ≤
          (2 / Real.pi) * ((gridTheta n i + gridTheta n j) / 2) := by
        rw [show (2 / Real.pi) * ((gridTheta n i + gridTheta n j) / 2) =
          (gridTheta n i + gridTheta n j) / Real.pi by ring]
        calc |gridTheta n i - gridTheta n j| / 6
            ≤ |gridTheta n i - gridTheta n j| / Real.pi := by gcongr; linarith [Real.pi_lt_four]
          _ ≤ (gridTheta n i + gridTheta n j) / Real.pi := by gcongr
      exact (h2.trans h1).trans (le_abs_self _)
    · have hgt : Real.pi / 2 < (gridTheta n i + gridTheta n j) / 2 := lt_of_not_ge hle
      have h1 := Real.mul_le_sin (by linarith [Real.pi_pos] :
        0 ≤ Real.pi - (gridTheta n i + gridTheta n j) / 2) (by linarith)
      rw [Real.sin_pi_sub] at h1
      have h2 : |gridTheta n i - gridTheta n j| / 6 ≤ 2 / 3 := by
        have hlt4 : |gridTheta n i - gridTheta n j| ≤ 4 := by
          rw [abs_le]; constructor <;> linarith [hθi.1, hθi.2, hθj.1, hθj_le, Real.pi_lt_four]
        linarith
      have h3 : (2 / 3 : ℝ) ≤ (2 / Real.pi) * (Real.pi - (gridTheta n i + gridTheta n j) / 2) := by
        calc (2 / 3 : ℝ) = (2 / Real.pi) * (Real.pi / 3) := by field_simp [Real.pi_pos.ne']
          _ ≤ (2 / Real.pi) * (Real.pi - (gridTheta n i + gridTheta n j) / 2) := by gcongr; linarith
      exact (h2.trans (h3.trans h1)).trans (le_abs_self _)
  have hdiff_abs_pos : 0 < |gridTheta n i - gridTheta n j| := abs_pos.mpr (sub_ne_zero.mpr hdiff_ne)
  have hsm_ne : Real.sin ((gridTheta n i - gridTheta n j) / 2) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_minus)
  have hsp_ne : Real.sin ((gridTheta n i + gridTheta n j) / 2) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_plus)
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hdm := (fejer_decay hs hsm_ne).trans (by
    have hsq : ((s : ℝ) * |gridTheta n i - gridTheta n j| / 6) ^ 2 ≤
        ((s : ℝ) * Real.sin ((gridTheta n i - gridTheta n j) / 2)) ^ 2 := by
      calc ((s : ℝ) * |gridTheta n i - gridTheta n j| / 6) ^ 2
          = ((s : ℝ) * (|gridTheta n i - gridTheta n j| / 6)) ^ 2 := by ring
        _ ≤ ((s : ℝ) * |Real.sin ((gridTheta n i - gridTheta n j) / 2)|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsin_minus hs_nn) 2
        _ = ((s : ℝ) * Real.sin ((gridTheta n i - gridTheta n j) / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
    calc 1 / ((s : ℝ) * Real.sin ((gridTheta n i - gridTheta n j) / 2)) ^ 2
        ≤ 1 / ((s : ℝ) * |gridTheta n i - gridTheta n j| / 6) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = 36 / ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := by ring)
  have hdp := (fejer_decay hs hsp_ne).trans (by
    have hsq : ((s : ℝ) * |gridTheta n i - gridTheta n j| / 6) ^ 2 ≤
        ((s : ℝ) * Real.sin ((gridTheta n i + gridTheta n j) / 2)) ^ 2 := by
      calc ((s : ℝ) * |gridTheta n i - gridTheta n j| / 6) ^ 2
          = ((s : ℝ) * (|gridTheta n i - gridTheta n j| / 6)) ^ 2 := by ring
        _ ≤ ((s : ℝ) * |Real.sin ((gridTheta n i + gridTheta n j) / 2)|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsin_plus hs_nn) 2
        _ = ((s : ℝ) * Real.sin ((gridTheta n i + gridTheta n j) / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
    calc 1 / ((s : ℝ) * Real.sin ((gridTheta n i + gridTheta n j) / 2)) ^ 2
        ≤ 1 / ((s : ℝ) * |gridTheta n i - gridTheta n j| / 6) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = 36 / ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := by ring)
  exact (add_le_add hdm hdp).trans_eq (by ring)

private theorem fejerCosSum_support_subset' {s : ℕ} (hs : 1 ≤ s) :
    (fejerCosSum s).support ⊆ Finset.range ((s - 1) + 1) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  by_contra hnk
  have hks : s ≤ k := by rw [Finset.mem_range] at hnk; omega
  have hs0 : s ≠ 0 := by omega
  apply hk
  simp only [fejerCosSum, hs0, ↓reduceIte, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, show (0 : ℕ) ≠ k by omega, ↓reduceIte, zero_add]
  exact Finset.sum_eq_zero fun j hj => by
    have hj_lt : j < s := (Finset.mem_Ico.mp hj).2
    simp [show j ≠ k by omega]

private theorem fejer_prefix_approx {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hm4 : 4 * m ≤ n)
    {ε : ℝ} (hε : 0 < ε) (h : ℕ → Bool) :
    let s := Nat.ceil ((paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) + 1
    ∃ P : Polynomial ℝ, P.natDegree ≤ s - 1 ∧
      (∀ i < m, |P.eval (i : ℝ) - (if h i then 1 else 0)| ≤ ε / 2) ∧
      (∀ i ≤ n, m ≤ i → |P.eval (i : ℝ)| ≤ ε / 2) := by
  intro s
  set C := paturiUpperScale ε
  have hC_ge10 : 10 ≤ C := paturiUpperScale_ge10 ε
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hs_ge : (C : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)) ≤ (s : ℝ) := by
    dsimp [s]; push_cast
    linarith [Nat.le_ceil ((C : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)))]
  let Wj : ℕ → Polynomial ℝ := fun j => toEvenSymPoly (fejerCosSum s) (gridTheta n j)
  let αj : ℕ → ℝ := fun j =>
    (if h j then 1 else 0) / (1 + cosEval (fejerCosSum s) (2 * gridTheta n j))
  let Wsum : Polynomial ℝ := ∑ j ∈ Finset.range m, Polynomial.C (αj j) * Wj j
  let shift : Polynomial ℝ := Polynomial.C 1 - Polynomial.C (2 / (n : ℝ)) * Polynomial.X
  let P : Polynomial ℝ := Wsum.comp shift
  have hshift_deg : shift.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hW_deg : Wsum.natDegree ≤ s - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (natDegree_toEvenSymPoly_le (fejerCosSum_support_subset' hs1) _)
  have hP_deg : P.natDegree ≤ s - 1 :=
    (Polynomial.natDegree_comp_le).trans ((Nat.mul_le_mul_left _ hshift_deg).trans (by simpa using hW_deg))
  have hWj_nonneg : ∀ (j : ℕ) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (Wj j).eval x := by
    intro j x hx
    rw [← Real.cos_arccos hx.1 hx.2]
    dsimp [Wj]
    rw [eval_toEvenSymPoly]
    exact add_nonneg (fejer_nonneg hs1 _) (fejer_nonneg hs1 _)
  have hWj_self : ∀ j ≤ n, (Wj j).eval (1 - 2 * (j : ℝ) / (n : ℝ)) =
      1 + cosEval (fejerCosSum s) (2 * gridTheta n j) := by
    intro j hj
    have hmem := gridVal_mem_Icc hn hj
    have hcos : Real.cos (gridTheta n j) = 1 - 2 * (j : ℝ) / (n : ℝ) := Real.cos_arccos hmem.1 hmem.2
    dsimp [Wj]
    rw [← hcos, eval_toEvenSymPoly, sub_self, fejer_eval_zero hs1, two_mul]
  have hα_nonneg : ∀ j : ℕ, 0 ≤ αj j := fun j => by
    dsimp [αj]
    have hpos : 0 < 1 + cosEval (fejerCosSum s) (2 * gridTheta n j) := by
      linarith [fejer_nonneg hs1 (2 * gridTheta n j)]
    split_ifs <;> positivity
  have hα_le_one : ∀ j : ℕ, αj j ≤ 1 := fun j => by
    dsimp [αj]
    have hge1 : 1 ≤ 1 + cosEval (fejerCosSum s) (2 * gridTheta n j) := by
      linarith [fejer_nonneg hs1 (2 * gridTheta n j)]
    split_ifs
    · exact (div_le_one (by linarith)).mpr hge1
    · norm_num
  have hsum_tail : ∀ i ≤ n,
      ∑ j ∈ Finset.range m, (if j = i then (0 : ℝ) else
        (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) ≤ ε / 2 := by
    intro i hi
    have hC2_err : 2592 / (C : ℝ) ^ 2 ≤ ε / 2 := by
      have h1 := paturiUpperScale_sq_mul_ge hε
      rw [div_le_iff₀ (by positivity)]
      linarith
    by_cases hi2m : i ≤ 2 * m
    · have hterm : ∀ j ∈ Finset.range m,
          (if j = i then (0 : ℝ) else (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) ≤
            648 / (C : ℝ) ^ 2 *
              (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte]
          have hdec := fejer_evenSymPoly_grid_decay hn hm4 hs1 hi hjm (Ne.symm hji)
          have htheta : (1 / 3 : ℝ) * |(i : ℝ) - (j : ℝ)| / Real.sqrt ((n : ℝ) * (m : ℝ)) ≤
              |gridTheta n i - gridTheta n j| := by
            rcases lt_or_gt_of_ne (Ne.symm hji) with hij | hij
            · have hg := gridTheta_diff_ge_of_lt hn hm (by omega : j ≤ 2 * m) (by omega) hij
              have hnn1 : 0 ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hij.le)
              have hnn2 : 0 ≤ gridTheta n j - gridTheta n i := (by positivity : (0 : ℝ) ≤ _).trans hg
              rw [abs_sub_comm (gridTheta n i), abs_sub_comm (i : ℝ),
                abs_of_nonneg hnn1, abs_of_nonneg hnn2]
              exact hg
            · have hg := gridTheta_diff_ge_of_lt hn hm hi2m hi hij
              have hnn1 : 0 ≤ (i : ℝ) - (j : ℝ) := sub_nonneg.mpr (by exact_mod_cast hij.le)
              have hnn2 : 0 ≤ gridTheta n i - gridTheta n j := (by positivity : (0 : ℝ) ≤ _).trans hg
              rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
              exact hg
          have hprod_ge : (1 / 3 : ℝ) * (C : ℝ) * |(i : ℝ) - (j : ℝ)| ≤
              (s : ℝ) * |gridTheta n i - gridTheta n j| := by
            have hnm_pos : 0 < Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
            calc (1 / 3 : ℝ) * (C : ℝ) * |(i : ℝ) - (j : ℝ)|
                = ((C : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) *
                    ((1 / 3 : ℝ) * |(i : ℝ) - (j : ℝ)| / Real.sqrt ((n : ℝ) * (m : ℝ))) := by
                  field_simp [hnm_pos.ne']
              _ ≤ (s : ℝ) * |gridTheta n i - gridTheta n j| :=
                  mul_le_mul hs_ge htheta (by positivity) (by positivity)
          have hsq_ge : (1 / 9 : ℝ) * (C : ℝ) ^ 2 * ((i : ℝ) - (j : ℝ)) ^ 2 ≤
              ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hprod_ge 2
            calc (1 / 9 : ℝ) * (C : ℝ) ^ 2 * ((i : ℝ) - (j : ℝ)) ^ 2
                = ((1 / 3 : ℝ) * (C : ℝ) * |(i : ℝ) - (j : ℝ)|) ^ 2 := by
                  rw [mul_pow, mul_pow, sq_abs]; norm_num
              _ ≤ ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := h1
          have hne_ij : ((i : ℝ) - (j : ℝ)) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hji))
          calc (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))
              ≤ 72 / ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := hdec
            _ ≤ 72 / ((1 / 9 : ℝ) * (C : ℝ) ^ 2 * ((i : ℝ) - (j : ℝ)) ^ 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
            _ = 648 / (C : ℝ) ^ 2 * (1 / ((i : ℝ) - (j : ℝ)) ^ 2) := by
                field_simp [hne_ij]; norm_num
      have hsum_ij : ∑ j ∈ Finset.range m,
          (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2) ≤ 4 := by
        have hle_sum : ∑ j ∈ Finset.range m,
            (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2) ≤
            (∑ k ∈ Finset.Ico 1 (i + 1), (1 : ℝ) / (k : ℝ) ^ 2) +
              ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
          have hsplit : ∑ j ∈ Finset.range m,
              (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2) ≤
              (∑ j ∈ Finset.range i, 1 / ((i : ℝ) - (j : ℝ)) ^ 2) +
                ∑ j ∈ Finset.Ico (i + 1) m, 1 / ((j : ℝ) - (i : ℝ)) ^ 2 := by
            have hleft : ∑ j ∈ Finset.range m,
                (if j < i then 1 / ((i : ℝ) - (j : ℝ)) ^ 2 else 0) ≤
                ∑ j ∈ Finset.range i, 1 / ((i : ℝ) - (j : ℝ)) ^ 2 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            have hright : ∑ j ∈ Finset.range m,
                (if i < j then 1 / ((j : ℝ) - (i : ℝ)) ^ 2 else 0) ≤
                ∑ j ∈ Finset.Ico (i + 1) m, 1 / ((j : ℝ) - (i : ℝ)) ^ 2 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
              exact Finset.mem_Ico.mpr ⟨hj.2, hj.1⟩
            have heq_split : ∀ j : ℕ, (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2) =
                (if j < i then 1 / ((i : ℝ) - (j : ℝ)) ^ 2 else 0) +
                  (if i < j then 1 / ((j : ℝ) - (i : ℝ)) ^ 2 else 0) := fun j => by
              rcases lt_trichotomy j i with h | rfl | h
              · simp [h, h.ne, show ¬(i < j) by omega]
              · simp
              · simp [h.ne', show ¬(j < i) by omega, h]; ring
            simp_rw [heq_split, Finset.sum_add_distrib]
            exact add_le_add hleft hright
          have h1 : ∑ j ∈ Finset.range i, 1 / ((i : ℝ) - (j : ℝ)) ^ 2 =
              ∑ k ∈ Finset.Ico 1 (i + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
            refine Finset.sum_bij (fun j _ => i - j) ?_ ?_ ?_ ?_
            · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro a ha b hb hab
              have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
            · intro k hk; have hk' := Finset.mem_Ico.mp hk
              exact ⟨i - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j hj; have hj' := Finset.mem_range.mp hj
              rw [Nat.cast_sub hj'.le]
          have h2 : ∑ j ∈ Finset.Ico (i + 1) m, 1 / ((j : ℝ) - (i : ℝ)) ^ 2 ≤
              ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
            have hbij : ∑ j ∈ Finset.Ico (i + 1) m, 1 / ((j : ℝ) - (i : ℝ)) ^ 2 =
                ∑ k ∈ Finset.Ico 1 (m - i), (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
              · intro j hj; have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · intro a ha b hb hab
                have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega
              · intro k hk; have hk' := Finset.mem_Ico.mp hk
                exact ⟨i + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; have hj' := Finset.mem_Ico.mp hj
                rw [Nat.cast_sub (by omega : i ≤ j)]
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (by omega)) (fun _ _ _ => by positivity)
          exact hsplit.trans (add_le_add h1.le h2)
        exact hle_sum.trans (by linarith [sum_inv_sq_le_two i, sum_inv_sq_le_two m])
      calc ∑ j ∈ Finset.range m, (if j = i then (0 : ℝ) else (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)))
          ≤ ∑ j ∈ Finset.range m,
              (648 / (C : ℝ) ^ 2 * (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = 648 / (C : ℝ) ^ 2 *
              ∑ j ∈ Finset.range m, (if j = i then (0 : ℝ) else 1 / ((i : ℝ) - (j : ℝ)) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 648 / (C : ℝ) ^ 2 * 4 := by gcongr
        _ = 2592 / (C : ℝ) ^ 2 := by ring
        _ ≤ ε / 2 := hC2_err
    · have hi_gt : 2 * m < i := lt_of_not_ge hi2m
      have hterm : ∀ j ∈ Finset.range m,
          (if j = i then (0 : ℝ) else (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) ≤
            648 / ((C : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hji : j ≠ i := by omega
        simp only [hji, ↓reduceIte]
        have hdec := fejer_evenSymPoly_grid_decay hn hm4 hs1 hi hjm (Ne.symm hji)
        have hm2_le : gridTheta n (2 * m) ≤ gridTheta n i :=
          arccos_mono_antitone (gridVal_mem_Icc hn hi).1
            (by gcongr) (gridVal_mem_Icc hn (by omega : 2 * m ≤ n)).2
        have hgap := gridTheta_diff_ge_of_lt hn hm (j := m) (i := 2 * m) le_rfl (by omega) (by omega)
        have hθjm : gridTheta n j ≤ gridTheta n m :=
          arccos_mono_antitone (gridVal_mem_Icc hn (by omega : m ≤ n)).1
            (by gcongr) (gridVal_mem_Icc hn (by omega : j ≤ n)).2
        have hdiff_ge : (1 / 3 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
            |gridTheta n i - gridTheta n j| := by
          have hid : ((2 * m : ℕ) : ℝ) - (m : ℝ) = (m : ℝ) := by push_cast; ring
          rw [hid] at hgap
          have hmn_rt : (m : ℝ) / Real.sqrt ((n : ℝ) * (m : ℝ)) = Real.sqrt ((m : ℝ) / (n : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.sqrt_sq hmpos.le]
            rw [← Real.sqrt_div (by positivity),
              show (m : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ)) = (m : ℝ) / (n : ℝ) by
                field_simp [hnpos.ne', hmpos.ne']]
          have hge0 : (1 / 3 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ gridTheta n i - gridTheta n j := by
            calc (1 / 3 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))
                = (1 / 3 : ℝ) * (m : ℝ) / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
                  rw [mul_div_assoc, hmn_rt]
              _ ≤ gridTheta n (2 * m) - gridTheta n m := hgap
              _ ≤ gridTheta n i - gridTheta n j := by linarith
          exact hge0.trans (le_abs_self _)
        have hprod_ge : (1 / 3 : ℝ) * (C : ℝ) * (m : ℝ) ≤
            (s : ℝ) * |gridTheta n i - gridTheta n j| := by
          have hrt_id : Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.sqrt ((m : ℝ) / (n : ℝ)) = (m : ℝ) := by
            rw [← Real.sqrt_mul (by positivity),
              show ((n : ℝ) * (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = (m : ℝ) ^ 2 by field_simp [hnpos.ne'],
              Real.sqrt_sq hmpos.le]
          calc (1 / 3 : ℝ) * (C : ℝ) * (m : ℝ)
              = ((C : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) *
                  ((1 / 3 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by
                calc (1 / 3 : ℝ) * (C : ℝ) * (m : ℝ)
                    = (1 / 3 : ℝ) * (C : ℝ) *
                        (Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by rw [hrt_id]
                  _ = _ := by ring
            _ ≤ (s : ℝ) * |gridTheta n i - gridTheta n j| :=
                mul_le_mul hs_ge hdiff_ge (by positivity) (by positivity)
        have hsq_ge : (1 / 9 : ℝ) * (C : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
            ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hprod_ge 2
          calc (1 / 9 : ℝ) * (C : ℝ) ^ 2 * (m : ℝ) ^ 2
              = ((1 / 3 : ℝ) * (C : ℝ) * (m : ℝ)) ^ 2 := by ring
            _ ≤ _ := h1
        calc (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))
            ≤ 72 / ((s : ℝ) * |gridTheta n i - gridTheta n j|) ^ 2 := hdec
          _ ≤ 72 / ((1 / 9 : ℝ) * (C : ℝ) ^ 2 * (m : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
          _ = 648 / ((C : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      calc ∑ j ∈ Finset.range m, (if j = i then (0 : ℝ) else (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)))
          ≤ ∑ _j ∈ Finset.range m, 648 / ((C : ℝ) ^ 2 * (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (m : ℝ) * (648 / ((C : ℝ) ^ 2 * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 648 / ((C : ℝ) ^ 2 * (m : ℝ)) := by field_simp [hmpos.ne']
        _ ≤ 648 / ((C : ℝ) ^ 2 * 1) := by
            gcongr; exact_mod_cast hm
        _ ≤ 2592 / (C : ℝ) ^ 2 := by rw [mul_one]; gcongr; norm_num
        _ ≤ ε / 2 := hC2_err
  have hP_eval : ∀ i ≤ n, P.eval (i : ℝ) =
      ∑ j ∈ Finset.range m, αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)) := fun i _ => by
    dsimp [P, Wsum, shift]
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum,
      show 1 - 2 / (n : ℝ) * (i : ℝ) = 1 - 2 * (i : ℝ) / (n : ℝ) by ring]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨P, hP_deg, ?_, ?_⟩
  · intro i him
    have hi : i ≤ n := by omega
    have hmem := gridVal_mem_Icc hn hi
    rw [hP_eval i hi]
    have hself : αj i * (Wj i).eval (1 - 2 * (i : ℝ) / (n : ℝ)) = if h i then 1 else 0 := by
      rw [hWj_self i hi]
      dsimp [αj]
      have hpos : 0 < 1 + cosEval (fejerCosSum s) (2 * gridTheta n i) := by
        linarith [fejer_nonneg hs1 (2 * gridTheta n i)]
      exact div_mul_cancel₀ _ hpos.ne'
    have hsplit : ∑ j ∈ Finset.range m, αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)) -
        (if h i then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range m,
          (if j = i then (0 : ℝ) else αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) := by
      have him_mem : i ∈ Finset.range m := Finset.mem_range.mpr him
      rw [← Finset.add_sum_erase (Finset.range m)
        (fun j => αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) him_mem,
        hself, add_sub_cancel_left]
      have h0 := Finset.add_sum_erase (Finset.range m)
        (fun j => if j = i then (0 : ℝ) else αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)))
        him_mem
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun j hj =>
        (ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hj).1)).symm
    rw [hsplit]
    have hnn : 0 ≤ ∑ j ∈ Finset.range m,
        (if j = i then (0 : ℝ) else αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) :=
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · norm_num
        · exact mul_nonneg (hα_nonneg j) (hWj_nonneg j _ hmem)
    rw [abs_of_nonneg hnn]
    have hle : ∑ j ∈ Finset.range m,
        (if j = i then (0 : ℝ) else αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) ≤
        ∑ j ∈ Finset.range m, (if j = i then (0 : ℝ) else (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) :=
      Finset.sum_le_sum fun j _ => by
        split_ifs
        · norm_num
        · exact mul_le_of_le_one_left (hWj_nonneg j _ hmem) (hα_le_one j)
    exact hle.trans (hsum_tail i hi)
  · intro i hi him
    have hmem := gridVal_mem_Icc hn hi
    rw [hP_eval i hi]
    have hnn : 0 ≤ ∑ j ∈ Finset.range m, αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hα_nonneg j) (hWj_nonneg j _ hmem)
    rw [abs_of_nonneg hnn]
    have hle : ∑ j ∈ Finset.range m, αj j * (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ)) ≤
        ∑ j ∈ Finset.range m, (if j = i then (0 : ℝ) else (Wj j).eval (1 - 2 * (i : ℝ) / (n : ℝ))) :=
      Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
        simp only [hji, ↓reduceIte]
        exact mul_le_of_le_one_left (hWj_nonneg j _ hmem) (hα_le_one j)
    exact hle.trans (hsum_tail i hi)

/-- **Paturi (1992) Tight Univariate Upper Bound (`paturi_univariate_upper_bound`):**
For every `0 < ε`, `1 ≤ n`, and profile `g : ℕ → Bool`,
`univariateApproxDeg g n ε ≤ paturiUpperConst ε * √(n · jumpRadius g n)`. -/
theorem paturi_univariate_upper_bound {ε : ℝ} (hε : 0 < ε) (g : ℕ → Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    (univariateApproxDeg g n ε : ℝ) ≤
      paturiUpperConst ε * Real.sqrt ((n : ℝ) * (jumpRadius g n : ℝ)) := by
  let m := jumpRadius g n
  have hε0 : 0 ≤ ε := hε.le
  rcases eq_or_ne m 0 with hm0 | hm_ne
  · have hnojump : ¬ ∃ k, HasJump g n k := fun h => by
      have := (jumpRadius_pos_iff_nonconst g n).mpr h; omega
    have hconst : ∀ j ≤ n, g j = g 0 := fun j hj => by
      induction j with
      | zero => rfl
      | succ j ih =>
          have hne : g j = g (j + 1) := by
            by_contra hc; exact hnojump ⟨j, by omega, hc⟩
          rw [← hne, ih (by omega)]
    let q : Polynomial ℝ := Polynomial.C (if g 0 then 1 else 0)
    have hq_app : UnivariateApproxPoly q g n ε := fun j hj => by
      simp only [q, Polynomial.eval_C, hconst j hj, sub_self, abs_zero]
      exact hε0
    have hdeg_le : univariateApproxDeg g n ε ≤ 0 :=
      Nat.sInf_le ⟨q, (Polynomial.natDegree_C _).le, hq_app⟩
    rw [Nat.le_zero.mp hdeg_le, Nat.cast_zero]
    have hCpos := paturiUpperConst_pos ε
    positivity
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    by_cases hcap : (n : ℝ) ≤ paturiUpperConst ε * Real.sqrt ((n : ℝ) * (m : ℝ))
    · have hle_n : (univariateApproxDeg g n ε : ℝ) ≤ (n : ℝ) :=
        by exact_mod_cast (univariateApproxDeg_le_n g n hε0).2
      exact hle_n.trans hcap
    · have hlt_n : paturiUpperConst ε * Real.sqrt ((n : ℝ) * (m : ℝ)) < (n : ℝ) := not_le.mp hcap
      have hm4 : 4 * m ≤ n := by
        by_contra hlt4
        have h4gt : (n : ℝ) < 4 * (m : ℝ) := by exact_mod_cast (by omega : n < 4 * m)
        have hsqrt_gt : (n : ℝ) / 2 < Real.sqrt ((n : ℝ) * (m : ℝ)) := by
          have hsq : ((n : ℝ) / 2) ^ 2 < (n : ℝ) * (m : ℝ) := by nlinarith
          calc (n : ℝ) / 2 = Real.sqrt (((n : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ < Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_lt_sqrt (by positivity) hsq
        have hC_ge2 : 2 ≤ paturiUpperConst ε := by
          unfold paturiUpperConst; linarith [show (0 : ℝ) ≤ paturiUpperScale ε by positivity]
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * (m : ℝ))]
      let c : Bool := g m
      let gL : ℕ → Bool := fun j => g j != c
      let gR : ℕ → Bool := fun j => g (n - j) != c
      obtain ⟨PL, hPL_deg, hPL_near, hPL_far⟩ := fejer_prefix_approx hn hm1 hm4 hε gL
      obtain ⟨PR, hPR_deg, hPR_near, hPR_far⟩ := fejer_prefix_approx hn hm1 hm4 hε gR
      let PR_flip : Polynomial ℝ := PR.comp (Polynomial.C (n : ℝ) - Polynomial.X)
      have hPRf_deg : PR_flip.natDegree ≤ PR.natDegree := by
        have hlin : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) Polynomial.natDegree_X_le)
        exact (Polynomial.natDegree_comp_le).trans (by simpa using Nat.mul_le_mul_left _ hlin)
      let c0 : ℝ := if c then 1 else 0
      let sgn : ℝ := if c then -1 else 1
      let q : Polynomial ℝ := Polynomial.C c0 + Polynomial.C sgn * (PL + PR_flip)
      have hq_deg : q.natDegree ≤
          Nat.ceil ((paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simpa [Nat.add_sub_cancel] using hPL_deg
        · exact hPRf_deg.trans (by simpa [Nat.add_sub_cancel] using hPR_deg)
      have hq_app : UnivariateApproxPoly q g n ε := by
        intro i hi
        have hPRf_eval : PR_flip.eval (i : ℝ) = PR.eval ((n - i : ℕ) : ℝ) := by
          dsimp [PR_flip]; rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
            Polynomial.eval_X, Nat.cast_sub hi]
        have hq_eval : q.eval (i : ℝ) = c0 + sgn * (PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ)) := by
          dsimp [q]; rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_add, hPRf_eval]
        have hsum_err :
            |PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ) - (if g i != c then (1 : ℝ) else 0)| ≤ ε := by
          by_cases him : i < m
          · have h1 := hPL_near i him
            have h2 := hPR_far (n - i) (Nat.sub_le n i) (by omega)
            have hid : PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ) - (if g i != c then (1 : ℝ) else 0) =
                (PL.eval (i : ℝ) - (if gL i then (1 : ℝ) else 0)) + PR.eval ((n - i : ℕ) : ℝ) := by
              dsimp [gL]; ring
            rw [hid]; exact (abs_add_le _ _).trans (by linarith)
          · by_cases hnim : n - i < m
            · have h1 := hPL_far i hi (by omega)
              have h2 := hPR_near (n - i) hnim
              have hgR : gR (n - i) = (g i != c) := by simp [gR, Nat.sub_sub_self hi]
              have hid : PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ) - (if g i != c then (1 : ℝ) else 0) =
                  PL.eval (i : ℝ) + (PR.eval ((n - i : ℕ) : ℝ) - (if gR (n - i) then (1 : ℝ) else 0)) := by
                rw [hgR]; ring
              rw [hid]; exact (abs_add_le _ _).trans (by linarith)
            · have hmid : g i = c := const_on_middle_of_jumpRadius g n i (by omega) (by omega)
              have h1 := hPL_far i hi (by omega)
              have h2 := hPR_far (n - i) (Nat.sub_le n i) (by omega)
              simp only [hmid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
              exact (abs_add_le _ _).trans (by linarith)
        rw [hq_eval]
        cases hc : c <;> cases hgi : g i
        · simp only [c0, sgn, hc, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, sub_zero]
          simpa [hc, hgi] using hsum_err
        · simp only [c0, sgn, hc, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
          simpa [hc, hgi] using hsum_err
        · simp only [c0, sgn, hc, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, sub_zero]
          have hrew : 1 + -(PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ)) =
              -(PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ) - 1) := by ring
          rw [hrew, abs_neg]; simpa [hc, hgi] using hsum_err
        · simp only [c0, sgn, hc, ↓reduceIte, neg_mul, one_mul]
          have hrew : 1 + -(PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ)) - 1 =
              -(PL.eval (i : ℝ) + PR.eval ((n - i : ℕ) : ℝ)) := by ring
          rw [hrew, abs_neg]; simpa [hc, hgi] using hsum_err
      have hdeg_le : (univariateApproxDeg g n ε : ℝ) ≤
          (Nat.ceil ((paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) : ℝ) :=
        Nat.cast_le.mpr (Nat.sInf_le ⟨q, hq_deg, hq_app⟩)
      have hceil_le : (Nat.ceil ((paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) : ℝ) ≤
          paturiUpperConst ε * Real.sqrt ((n : ℝ) * (m : ℝ)) := by
        have h1 : (Nat.ceil ((paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))) : ℝ) <
            (paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hrt1 : 1 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (by nlinarith : 1 ≤ n * m))
        unfold paturiUpperConst
        linarith [show (0 : ℝ) ≤ (paturiUpperScale ε : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)) by positivity]
      exact hdeg_le.trans hceil_le

/-- **Paturi (1992) Tight Symmetric Upper Bound (`paturi_approxDeg_upper_bound`):**
For every `0 < ε`, `1 ≤ n`, and symmetric `f : (Fin n → Bool) → Bool`,
`approxDeg f ε ≤ paturiUpperConst ε * √(n · jumpRadius (symProfile f) n)`. -/
theorem paturi_approxDeg_upper_bound {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsSymmetric f) :
    (approxDeg f ε : ℝ) ≤
      paturiUpperConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) := by
  have heq : f = evalSym (symProfile f) := funext (evalSym_symProfile hf)
  conv_lhs => rw [heq, approxDeg_eq_univariateApproxDeg (symProfile f) n hε.le]
  exact paturi_univariate_upper_bound hε (symProfile f) hn

/-! ## Section 3: Paturi's $\Theta(\sqrt{n \cdot m(f)})$ Characterization, Benchmarks & PTF Contrast -/

/-- Agreement of `jumpRadius (symProfile (evalSym g)) n` with `jumpRadius g n`. -/
theorem jumpRadius_symProfile_evalSym (g : ℕ → Bool) (n : ℕ) :
    jumpRadius (symProfile (evalSym g (n := n))) n = jumpRadius g n := by
  unfold jumpRadius
  refine Finset.sup_congr rfl fun k hk => ?_
  have hklt : k < n := Finset.mem_range.mp hk
  have hk0 : symProfile (evalSym g (n := n)) k = g k := by
    simp [symProfile, evalSym, hammingWeight_stdWord_of_le hklt.le]
  have hk1 : symProfile (evalSym g (n := n)) (k + 1) = g (k + 1) := by
    simp [symProfile, evalSym, hammingWeight_stdWord_of_le hklt]
  rw [hk0, hk1]

/-- **Paturi (1992) Two-Sided Characterization (`paturi_symmetric_approxDeg_theta`):**
For every `0 < ε < 1/2`, `1 ≤ n`, and non-constant symmetric `f : (Fin n → Bool) → Bool`,
`paturiLowerConst ε * √(n · m(f)) ≤ approxDeg f ε ≤ paturiUpperConst ε * √(n · m(f))`. -/
theorem paturi_symmetric_approxDeg_theta {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool} (hf : IsSymmetric f)
    (hpos : 0 < jumpRadius (symProfile f) n) :
    paturiLowerConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) ≤
        (approxDeg f ε : ℝ) ∧
      (approxDeg f ε : ℝ) ≤
        paturiUpperConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) :=
  ⟨paturi_symmetric_lower_bound hε.le hε_lt hn hf hpos,
   paturi_approxDeg_upper_bound hε hn hf⟩

/-- Two-sided `Θ(√n)` characterization for `OR_n` (`1 ≤ n`, `0 < ε < 1/2`). -/
theorem orBoolFn_approxDeg_theta {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    paturiLowerConst ε * Real.sqrt (n : ℝ) ≤ (approxDeg (orBoolFn n) ε : ℝ) ∧
      (approxDeg (orBoolFn n) ε : ℝ) ≤ paturiUpperConst ε * Real.sqrt (n : ℝ) := by
  have hm : jumpRadius (symProfile (evalSym orProfile (n := n))) n = 1 :=
    (jumpRadius_symProfile_evalSym orProfile n).trans (jumpRadius_or hn)
  have h := paturi_symmetric_approxDeg_theta hε hε_lt hn (evalSym_isSymmetric orProfile) (by omega)
  rw [hm] at h
  simpa [orBoolFn] using h

/-- Exact vs. `1/3`-approximate polynomial degree gap for `OR_n`: `exactDeg (orBoolFn n) = n`
while `approxDeg (orBoolFn n) (1/3) ≤ paturiUpperConst (1/3) * √n`. -/
theorem orBoolFn_exact_vs_approx_gap {n : ℕ} (hn : 1 ≤ n) :
    exactDeg (orBoolFn n) = n ∧
      (approxDeg (orBoolFn n) (1 / 3) : ℝ) ≤ paturiUpperConst (1 / 3) * Real.sqrt (n : ℝ) :=
  ⟨exactDeg_or hn, (orBoolFn_approxDeg_theta (by norm_num) (by norm_num) hn).2⟩

/-- Two-sided `Θ(√n)` characterization for `AND_n` (`1 ≤ n`, `0 < ε < 1/2`). -/
theorem andBoolFn_approxDeg_theta {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    paturiLowerConst ε * Real.sqrt (n : ℝ) ≤ (approxDeg (andBoolFn n) ε : ℝ) ∧
      (approxDeg (andBoolFn n) ε : ℝ) ≤ paturiUpperConst ε * Real.sqrt (n : ℝ) := by
  have hm : jumpRadius (symProfile (evalSym (andProfile n) (n := n))) n = 1 :=
    (jumpRadius_symProfile_evalSym (andProfile n) n).trans (jumpRadius_and hn)
  have h := paturi_symmetric_approxDeg_theta hε hε_lt hn
    (evalSym_isSymmetric (andProfile n)) (by omega)
  rw [hm] at h
  simpa [andBoolFn] using h

/-- Exact vs. `1/3`-approximate polynomial degree gap for `AND_n`: `exactDeg (andBoolFn n) = n`
while `approxDeg (andBoolFn n) (1/3) ≤ paturiUpperConst (1/3) * √n`. -/
theorem andBoolFn_exact_vs_approx_gap {n : ℕ} (hn : 1 ≤ n) :
    exactDeg (andBoolFn n) = n ∧
      (approxDeg (andBoolFn n) (1 / 3) : ℝ) ≤ paturiUpperConst (1 / 3) * Real.sqrt (n : ℝ) :=
  ⟨exactDeg_and hn, (andBoolFn_approxDeg_theta (by norm_num) (by norm_num) hn).2⟩

/-- Two-sided `Θ(√(n · min(k, n - k + 1)))` and `Θ(√(k · (n - k + 1)))` characterization for
`Th^n_k` (`1 ≤ k ≤ n`, `0 < ε < 1/2`). -/
theorem thresholdBoolFn_approxDeg_theta {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    paturiLowerConst ε * Real.sqrt ((n : ℝ) * ((min k (n - k + 1) : ℕ) : ℝ)) ≤
        (approxDeg (thresholdBoolFn n k) ε : ℝ) ∧
      (approxDeg (thresholdBoolFn n k) ε : ℝ) ≤
        paturiUpperConst ε * Real.sqrt ((n : ℝ) * ((min k (n - k + 1) : ℕ) : ℝ)) ∧
      (paturiLowerConst ε / Real.sqrt 2) * Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) ≤
        (approxDeg (thresholdBoolFn n k) ε : ℝ) ∧
      (approxDeg (thresholdBoolFn n k) ε : ℝ) ≤
        paturiUpperConst ε * Real.sqrt (2 * ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ))) := by
  have hm : jumpRadius (symProfile (evalSym (thresholdProfile k) (n := n))) n = min k (n - k + 1) :=
    (jumpRadius_symProfile_evalSym (thresholdProfile k) n).trans (jumpRadius_threshold hk1 hkn)
  have hn : 1 ≤ n := hk1.trans hkn
  have h := paturi_symmetric_approxDeg_theta hε hε_lt hn
    (evalSym_isSymmetric (thresholdProfile k)) (by rw [hm]; exact lt_min hk1 (by omega))
  rw [hm] at h
  have hnat_lo : k * (n - k + 1) ≤ n * min k (n - k + 1) * 2 := by
    rcases le_total k (n - k + 1) with hle | hle
    · rw [min_eq_left hle]; nlinarith [show n - k + 1 ≤ n + 1 by omega]
    · rw [min_eq_right hle]; nlinarith
  have hnat_hi : n * min k (n - k + 1) ≤ 2 * (k * (n - k + 1)) := by
    rcases le_total k (n - k + 1) with hle | hle
    · rw [min_eq_left hle]; nlinarith [show n ≤ 2 * (n - k + 1) by omega]
    · rw [min_eq_right hle]; nlinarith [show n ≤ 2 * k by omega]
  have hrt_lo : Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) / Real.sqrt 2 ≤
      Real.sqrt ((n : ℝ) * ((min k (n - k + 1) : ℕ) : ℝ)) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul (by positivity) 2]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hnat_lo)
  have hrt_hi : Real.sqrt ((n : ℝ) * ((min k (n - k + 1) : ℕ) : ℝ)) ≤
      Real.sqrt (2 * ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hnat_hi)
  refine ⟨h.1, h.2, ?_, h.2.trans (mul_le_mul_of_nonneg_left hrt_hi (paturiUpperConst_pos ε).le)⟩
  calc (paturiLowerConst ε / Real.sqrt 2) * Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ))
      = paturiLowerConst ε * (Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) / Real.sqrt 2) := by ring
    _ ≤ paturiLowerConst ε * Real.sqrt ((n : ℝ) * ((min k (n - k + 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrt_lo (paturiLowerConst_pos ε).le
    _ ≤ (approxDeg (thresholdBoolFn n k) ε : ℝ) := h.1

/-- Two-sided `Θ(√(n · min(k, n - k)))` characterization for `EXACT_k^n` (`1 ≤ k ≤ n - 1`,
`0 < ε < 1/2`). -/
theorem exactBoolFn_approxDeg_theta {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    paturiLowerConst ε * Real.sqrt ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ)) ≤
        (approxDeg (exactBoolFn n k) ε : ℝ) ∧
      (approxDeg (exactBoolFn n k) ε : ℝ) ≤
        paturiUpperConst ε * Real.sqrt (2 * ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ))) := by
  have hm : jumpRadius (symProfile (evalSym (exactProfile k) (n := n))) n = jumpRadius (exactProfile k) n :=
    jumpRadius_symProfile_evalSym (exactProfile k) n
  obtain ⟨hlo, hhi⟩ := jumpRadius_exact_bounds hk1 hkn
  have hn : 1 ≤ n := by omega
  have hm_pos : 0 < jumpRadius (symProfile (evalSym (exactProfile k) (n := n))) n := by
    rw [hm]; exact lt_of_lt_of_le (lt_min hk1 (by omega)) hlo
  have h := paturi_symmetric_approxDeg_theta hε hε_lt hn (evalSym_isSymmetric (exactProfile k)) hm_pos
  rw [hm] at h
  have hmin1 : 1 ≤ min k (n - k) := by omega
  have h2_ge : min k (n - k) + 1 ≤ 2 * min k (n - k) := by omega
  have hrt_lo : Real.sqrt ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ)) ≤
      Real.sqrt ((n : ℝ) * (jumpRadius (exactProfile k) n : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlo) (Nat.cast_nonneg _))
  have hrt_hi : Real.sqrt ((n : ℝ) * (jumpRadius (exactProfile k) n : ℝ)) ≤
      Real.sqrt (2 * ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ))) :=
    Real.sqrt_le_sqrt (by
      have hmul : n * jumpRadius (exactProfile k) n ≤ 2 * (n * min k (n - k)) := by
        calc n * jumpRadius (exactProfile k) n ≤ n * (min k (n - k) + 1) := Nat.mul_le_mul_left n hhi
          _ ≤ n * (2 * min k (n - k)) := Nat.mul_le_mul_left n h2_ge
          _ = 2 * (n * min k (n - k)) := by ring
      exact_mod_cast hmul)
  exact ⟨(mul_le_mul_of_nonneg_left hrt_lo (paturiLowerConst_pos ε).le).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_left hrt_hi (paturiUpperConst_pos ε).le)⟩

/-- Two-sided `Θ(n)` characterization for `MAJ_n` (`1 ≤ n`, `0 < ε < 1/2`):
`(paturiLowerConst ε / √2) · n ≤ approxDeg (majorityBoolFn n) ε ≤ n`. -/
theorem majorityBoolFn_approxDeg_theta {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (paturiLowerConst ε / Real.sqrt 2) * (n : ℝ) ≤ (approxDeg (majorityBoolFn n) ε : ℝ) ∧
      (approxDeg (majorityBoolFn n) ε : ℝ) ≤ (n : ℝ) := by
  have hm : jumpRadius (symProfile (evalSym (majorityProfile n) (n := n))) n = (n + 1) / 2 :=
    (jumpRadius_symProfile_evalSym (majorityProfile n) n).trans (jumpRadius_majority hn)
  have h := paturi_symmetric_approxDeg_theta hε hε_lt hn
    (evalSym_isSymmetric (majorityProfile n)) (by rw [hm]; omega)
  rw [hm] at h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2m : n ≤ 2 * ((n + 1) / 2) := by omega
  have hrt : (n : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hnpos.le).symm
      _ ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) * 2) := by
          apply Real.sqrt_le_sqrt
          have hmul : n * n ≤ n * ((n + 1) / 2) * 2 := by
            calc n * n ≤ n * (2 * ((n + 1) / 2)) := Nat.mul_le_mul_left n h2m
              _ = n * ((n + 1) / 2) * 2 := by ring
          rw [sq]; exact_mod_cast hmul
      _ = Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) * Real.sqrt 2 :=
          Real.sqrt_mul (by positivity) 2
  have hlb : (paturiLowerConst ε / Real.sqrt 2) * (n : ℝ) ≤ (approxDeg (majorityBoolFn n) ε : ℝ) := by
    calc (paturiLowerConst ε / Real.sqrt 2) * (n : ℝ)
        = paturiLowerConst ε * ((n : ℝ) / Real.sqrt 2) := by ring
      _ ≤ paturiLowerConst ε * Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrt (paturiLowerConst_pos ε).le
      _ ≤ (approxDeg (majorityBoolFn n) ε : ℝ) := h.1
  exact ⟨hlb, by exact_mod_cast (approxDeg_le_n (majorityBoolFn n) hε.le).2⟩

/-- **Sign-Degree (`PTF`) vs. Bounded-Error Approximate Degree Separation (`paturi_approx_vs_threshold_deg_contrast`):**
Unconditionally demonstrates the `O(1)` vs. `Ω(n)` separation between polynomial threshold
(sign-representing) degree `ptfDeg` and `1/3`-approximate degree `approxDeg`:
1. Every threshold function `Th^n_k` (`1 ≤ k ≤ n`) satisfies `ptfDeg = 1` while `approxDeg = Θ(√(k(n-k+1)))`.
2. Majority `MAJ_n` (`1 ≤ n`) satisfies `ptfDeg = 1` while `approxDeg (MAJ_n) (1/3) = Θ(n)`.
3. `EXACT_k^n` (`1 ≤ k ≤ n - 1`) satisfies `ptfDeg ≤ 2` while `approxDeg = Θ(√(n · min(k, n - k)))`. -/
theorem paturi_approx_vs_threshold_deg_contrast {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (ptfDeg (thresholdBoolFn n k) = 1 ∧
      (paturiLowerConst (1 / 3) / Real.sqrt 2) * Real.sqrt ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) ≤
        (approxDeg (thresholdBoolFn n k) (1 / 3) : ℝ)) ∧
    (ptfDeg (majorityBoolFn n) = 1 ∧
      (paturiLowerConst (1 / 3) / Real.sqrt 2) * (n : ℝ) ≤
        (approxDeg (majorityBoolFn n) (1 / 3) : ℝ) ∧
      (approxDeg (majorityBoolFn n) (1 / 3) : ℝ) ≤ (n : ℝ)) ∧
    (ptfDeg (exactBoolFn n k) ≤ 2 ∧
      (k + 1 ≤ n → paturiLowerConst (1 / 3) * Real.sqrt ((n : ℝ) * ((min k (n - k) : ℕ) : ℝ)) ≤
        (approxDeg (exactBoolFn n k) (1 / 3) : ℝ))) :=
  ⟨⟨ptfDeg_threshold_eq_one hk1 hkn,
      (thresholdBoolFn_approxDeg_theta (by norm_num) (by norm_num) hk1 hkn).2.2.1⟩,
   ⟨ptfDeg_majority_eq_one hn, majorityBoolFn_approxDeg_theta (by norm_num) (by norm_num) hn⟩,
   ⟨(ptfDeg_exact_le_two n k).2,
      fun hlt => (exactBoolFn_approxDeg_theta (by norm_num) (by norm_num) hk1 hlt).1⟩⟩

end PNP.PaturiSymApprox
