/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACN08KwikClusterAndTriangleLPGapCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chawla–Makarychev–Schramm–Yaroslavtsev (2015): `< 2.06` Pairwise-LP Rounding & `k`-Partite `3`-Approx

This module formalizes the sign-dependent LP-pivot rounding theory of Shuchi Chawla, Konstantin
Makarychev, Tselil Schramm, and Grigory Yaroslavtsev, *"Near Optimal LP Rounding Algorithm for
Correlation Clustering on Complete and Complete k-Partite Graphs"*, *STOC 2015*, pp. 219–228,
`doi:10.1145/2746539.2746604`:

1. **Pure-Integer `4`-Variable Polynomial Reflection Engine (`Section 1`):**
   - Implements sorted sparse integer polynomials `IPoly4` over `ℕ⁴` with exact additive,
     multiplicative, and arbitrary-degree barycentric homogenization operations (`ipHomog`),
     requiring zero rational arithmetic or `gcd` during kernel `decide` checking.
   - Proves unconditional soundness (`evalIPoly4_homog`, `evalIPoly4_nonneg`): whenever a polynomial
     homogenized against a sum-to-`1` linear form has all nonnegative integer coefficients, its
     real evaluation is universally `≥ 0` over the entire continuous simplex!

2. **Sign-Dependent Piecewise-Quadratic `< 2.06`-Approximation (`Section 2`):**
   - Defines `cmsyRule` with `a = 19/100`, `b = 5095/10000`, `f^-(x) = x`, and
     `f^+(x) = 0` on `[0, a)`, `((x - a) / (b - a))²` on `[a, b]`, and `1` on `(b, 1]`.
   - Proves the `2`-vertex edge bound (`≤ 2000/1019 < 206/100`) and the universal continuous
     triangle charge bound `triAlgCost ≤ (206 / 100) * triLPCost` across all four sign patterns
     `(-, -, -)`, `(+, -, -)`, `(+, +, -)` (via affine endpoint reduction and `17` exact integer
     simplices), and `(+, +, +)` (via algebraic cases plus `9` exact integer simplices).
   - Applies `ACN08KwikClusterAndTriangleLPGapCore.lpPivotExp_le_alpha_mul_lp` to establish the
     global theorem **`lpPivotExp G cmsyRule x Finset.univ ≤ (206 / 100) * pairwiseLPVal G x`**
     (`cmsy15_lp_pivot_206_approx`), together with exact rational bottleneck witnesses
     (`840563 / 408321 < 206 / 100` on `(+, +, -)` at `(1/2, 1/2, 1)` and
     `181476000 / 88195391 < 206 / 100` on `(+, +, +)` at `(11/100, 4/10, 1019/2000)`).

3. **Complete `k`-Partite Signed Graphs & `3`-Approximation (`Section 3`):**
   - Formalizes complete `k`-partite signed graphs (`CompleteKPartiteGraph n k`) where intra-part
     pairs carry no edge (`EdgeSign3.zero`) and inter-part pairs are labeled `+` or `-`.
   - Establishes the global `k`-partite LP-pivot charging theorem (`kpLpPivotExp_le_alpha_mul_lp`)
     and instantiates the `CMSY '15` Theorem 1.2 rounding rule (`f^+(x) = 1_{x ≥ 1/3}`,
     `f^-(x) = 1`, `f^0(z) = min 1 ((3 / 2) * z)`) to prove
     **`kpLpPivotExp G cmsyKPartiteRule x Finset.univ ≤ 3 * kpPairwiseLPVal G x`**
     (`cmsy15_kPartite_three_approx`).

## External Lean 4 Prior-Art Attribution

We acknowledge and credit `https://github.com/google-deepmind/formal-papers`
(`PaperLib/Optimization/Combinatorial/CorrelationClustering/{Basic,Preclustering,Rounding,Pillars}.lean`),
which formalizes the exponential-size Cluster LP (`1.485`-approximation). This module is strictly
complementary, formalizing the `O(n³)` pairwise triangle-LP `< 2.06`-approximation and complete
`k`-partite `3`-approximation of `CMSY '15`.
-/

set_option autoImplicit false

namespace PNP.CMSY15PiecewiseLPRounding206Core

open Classical
open PNP.BBC04CorrelationClustNPAndPTASCore
open PNP.ACN08KwikClusterAndTriangleLPGapCore

private theorem ite_of_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Section 1: Pure-Integer `4`-Variable Polynomial Reflection Engine (`IPoly4`) -/

/-- Exponent `4`-tuple `(e0, e1, e2, e3)` for a `4`-variable integer polynomial. -/
abbrev Exp4 := ℕ × ℕ × ℕ × ℕ

/-- Strict lexicographic order on `Exp4` used to keep sparse polynomials sorted. -/
def expLt (a b : Exp4) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 != b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
  else decide (a.2.2.2 < b.2.2.2)

/-- Componentwise addition of `4`-variable exponent tuples. -/
def expAdd (a b : Exp4) : Exp4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

/-- Total degree `e0 + e1 + e2 + e3` of an exponent tuple. -/
def expDeg (a : Exp4) : ℕ :=
  a.1 + a.2.1 + a.2.2.1 + a.2.2.2

/-- Sparse integer `4`-variable polynomial represented as a sorted association list. -/
abbrev IPoly4 := List (Exp4 × ℤ)

/-- Evaluate a single monomial `t0^e0 * t1^e1 * t2^e2 * t3^e3` over `ℝ`. -/
def evalMono4 (e : Exp4) (t0 t1 t2 t3 : ℝ) : ℝ :=
  t0 ^ e.1 * t1 ^ e.2.1 * t2 ^ e.2.2.1 * t3 ^ e.2.2.2

/-- Evaluate a sparse integer polynomial `p : IPoly4` at `(t0, t1, t2, t3) ∈ ℝ⁴`. -/
def evalIPoly4 (p : IPoly4) (t0 t1 t2 t3 : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (e, c) :: rest => (c : ℝ) * evalMono4 e t0 t1 t2 t3 + evalIPoly4 rest t0 t1 t2 t3

/-- Insert `(e, c)` into a sorted `IPoly4`, combining coefficients on matching exponents. -/
def ipInsert (e : Exp4) (c : ℤ) (p : IPoly4) : IPoly4 :=
  if c == 0 then p
  else match p with
  | [] => [(e, c)]
  | (e', c') :: rest =>
    if e == e' then
      let s := c + c'
      if s == 0 then rest else (e, s) :: rest
    else if expLt e e' then (e, c) :: (e', c') :: rest
    else (e', c') :: ipInsert e c rest

/-- Constant integer polynomial `c`. -/
def ipConst (c : ℤ) : IPoly4 :=
  if c == 0 then [] else [((0, 0, 0, 0), c)]

/-- Homogeneous linear polynomial `c0*t0 + c1*t1 + c2*t2 + c3*t3`. -/
def ipLin (c0 c1 c2 c3 : ℤ) : IPoly4 :=
  ipInsert (1, 0, 0, 0) c0
    (ipInsert (0, 1, 0, 0) c1
      (ipInsert (0, 0, 1, 0) c2
        (ipInsert (0, 0, 0, 1) c3 [])))

/-- Addition of two sparse `IPoly4` polynomials. -/
def ipAdd (p q : IPoly4) : IPoly4 :=
  p.foldl (fun acc ec => ipInsert ec.1 ec.2 acc) q

/-- Scalar multiplication of an `IPoly4` by an integer `k`. -/
def ipScale (k : ℤ) (p : IPoly4) : IPoly4 :=
  if k == 0 then [] else p.map fun ec => (ec.1, k * ec.2)

/-- Subtraction `p - q` of two `IPoly4` polynomials. -/
def ipSub (p q : IPoly4) : IPoly4 :=
  ipAdd p (ipScale (-1) q)

/-- Multiplication of two `IPoly4` polynomials. -/
def ipMul (p q : IPoly4) : IPoly4 :=
  p.foldl (fun acc ec =>
    q.foldl (fun acc2 fd => ipInsert (expAdd ec.1 fd.1) (ec.2 * fd.2) acc2) acc) []

/-- Natural-number power `p ^ k` of an `IPoly4`. -/
def ipPow (p : IPoly4) : ℕ → IPoly4
  | 0 => ipConst 1
  | k + 1 => ipMul p (ipPow p k)

/-- Homogenize `p` to degree `D` using a unit-valued linear form `lin` (e.g., `t0 + t1 + t2 + t3`
or `t0 + t1 + t2`). -/
def ipHomog (lin : IPoly4) (D : ℕ) (p : IPoly4) : IPoly4 :=
  p.foldl (fun acc ec => ipAdd acc (ipMul [(ec.1, ec.2)] (ipPow lin (D - expDeg ec.1)))) []

/-- Decidable check that every coefficient of `p` is nonnegative (`≥ 0`). -/
def ipAllNonneg (p : IPoly4) : Bool :=
  p.all fun ec => decide (0 ≤ ec.2)

/-- `evalMono4` is multiplicative with respect to `expAdd`. -/
theorem evalMono4_expAdd (a b : Exp4) (t0 t1 t2 t3 : ℝ) :
    evalMono4 (expAdd a b) t0 t1 t2 t3 =
      evalMono4 a t0 t1 t2 t3 * evalMono4 b t0 t1 t2 t3 := by
  unfold evalMono4 expAdd
  simp only [pow_add]
  ring

/-- `evalMono4` is nonnegative whenever all four coordinates are nonnegative. -/
theorem evalMono4_nonneg (e : Exp4) {t0 t1 t2 t3 : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) :
    0 ≤ evalMono4 e t0 t1 t2 t3 :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h1 _))
    (pow_nonneg h2 _)) (pow_nonneg h3 _)
/-- Soundness of `ipInsert`. -/
theorem evalIPoly4_insert (e : Exp4) (c : ℤ) (p : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipInsert e c p) t0 t1 t2 t3 =
      (c : ℝ) * evalMono4 e t0 t1 t2 t3 + evalIPoly4 p t0 t1 t2 t3 := by
  by_cases hc : c = 0
  · subst hc; cases p <;> simp [ipInsert]
  · induction p with
    | nil =>
      simp [ipInsert, hc, evalIPoly4]
    | cons hd tl ih =>
      rcases hd with ⟨e', c'⟩
      unfold ipInsert
      simp only [hc, beq_iff_eq, ↓reduceIte]
      by_cases hee : e = e'
      · subst hee; simp only [↓reduceIte]
        by_cases hs : c + c' = 0
        · simp only [hs, ↓reduceIte, evalIPoly4]
          have hsR : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs
          have hzero : (c : ℝ) * evalMono4 e t0 t1 t2 t3 +
              (c' : ℝ) * evalMono4 e t0 t1 t2 t3 = 0 := by
            rw [← add_mul, hsR, zero_mul]
          linarith
        · simp only [hs, ↓reduceIte, evalIPoly4, Int.cast_add]; ring
      · simp only [hee, ↓reduceIte]
        by_cases hlt : expLt e e' = true
        · simp only [hlt, ↓reduceIte, evalIPoly4]
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalIPoly4]
          rw [ih]; ring

/-- Soundness of `ipConst`. -/
theorem evalIPoly4_const (c : ℤ) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipConst c) t0 t1 t2 t3 = (c : ℝ) := by
  unfold ipConst
  by_cases hc : c = 0
  · subst hc; simp [evalIPoly4]
  · simp [hc, evalIPoly4, evalMono4]

/-- Soundness of `ipLin`. -/
theorem evalIPoly4_lin (c0 c1 c2 c3 : ℤ) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipLin c0 c1 c2 c3) t0 t1 t2 t3 =
      (c0 : ℝ) * t0 + (c1 : ℝ) * t1 + (c2 : ℝ) * t2 + (c3 : ℝ) * t3 := by
  unfold ipLin
  rw [evalIPoly4_insert, evalIPoly4_insert, evalIPoly4_insert, evalIPoly4_insert]
  simp only [evalIPoly4, evalMono4, pow_one, pow_zero, mul_one, one_mul, add_zero]
  ring

/-- Helper for `List.foldl` addition into an accumulator. -/
private theorem evalIPoly4_foldl_insert (p acc : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (p.foldl (fun a ec => ipInsert ec.1 ec.2 a) acc) t0 t1 t2 t3 =
      evalIPoly4 p t0 t1 t2 t3 + evalIPoly4 acc t0 t1 t2 t3 := by
  induction p generalizing acc with
  | nil => simp [evalIPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.foldl_cons, evalIPoly4]
    rw [ih, evalIPoly4_insert]
    ring

/-- Soundness of `ipAdd`. -/
theorem evalIPoly4_add (p q : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipAdd p q) t0 t1 t2 t3 =
      evalIPoly4 p t0 t1 t2 t3 + evalIPoly4 q t0 t1 t2 t3 :=
  evalIPoly4_foldl_insert p q t0 t1 t2 t3

/-- Soundness of `ipScale`. -/
theorem evalIPoly4_scale (k : ℤ) (p : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipScale k p) t0 t1 t2 t3 = (k : ℝ) * evalIPoly4 p t0 t1 t2 t3 := by
  unfold ipScale
  by_cases hk : k = 0
  · subst hk; simp [evalIPoly4]
  · simp only [hk, beq_iff_eq, ↓reduceIte]
    induction p with
    | nil => simp [evalIPoly4]
    | cons hd tl ih =>
      rcases hd with ⟨e, c⟩
      simp only [List.map_cons, evalIPoly4, Int.cast_mul]
      rw [ih]; ring

/-- Soundness of `ipSub`. -/
theorem evalIPoly4_sub (p q : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipSub p q) t0 t1 t2 t3 =
      evalIPoly4 p t0 t1 t2 t3 - evalIPoly4 q t0 t1 t2 t3 := by
  unfold ipSub
  rw [evalIPoly4_add, evalIPoly4_scale]
  norm_num; ring

/-- Inner loop helper for `ipMul`. -/
private theorem evalIPoly4_foldl_mul_inner (e : Exp4) (c : ℤ) (q acc : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4
      (q.foldl (fun a fd => ipInsert (expAdd e fd.1) (c * fd.2) a) acc) t0 t1 t2 t3 =
      (c : ℝ) * evalMono4 e t0 t1 t2 t3 * evalIPoly4 q t0 t1 t2 t3 +
        evalIPoly4 acc t0 t1 t2 t3 := by
  induction q generalizing acc with
  | nil => simp [evalIPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨f, d⟩
    simp only [List.foldl_cons, evalIPoly4]
    rw [ih, evalIPoly4_insert, evalMono4_expAdd, Int.cast_mul]
    ring

/-- Outer loop helper for `ipMul`. -/
private theorem evalIPoly4_foldl_mul (p q acc : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4
      (p.foldl (fun a ec =>
        q.foldl (fun a2 fd => ipInsert (expAdd ec.1 fd.1) (ec.2 * fd.2) a2) a) acc)
      t0 t1 t2 t3 =
      evalIPoly4 p t0 t1 t2 t3 * evalIPoly4 q t0 t1 t2 t3 + evalIPoly4 acc t0 t1 t2 t3 := by
  induction p generalizing acc with
  | nil => simp [evalIPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.foldl_cons, evalIPoly4]
    rw [ih, evalIPoly4_foldl_mul_inner]
    ring

/-- Soundness of `ipMul`. -/
theorem evalIPoly4_mul (p q : IPoly4) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipMul p q) t0 t1 t2 t3 =
      evalIPoly4 p t0 t1 t2 t3 * evalIPoly4 q t0 t1 t2 t3 := by
  unfold ipMul
  rw [evalIPoly4_foldl_mul]
  simp [evalIPoly4]

/-- Soundness of `ipPow`. -/
theorem evalIPoly4_pow (p : IPoly4) (k : ℕ) (t0 t1 t2 t3 : ℝ) :
    evalIPoly4 (ipPow p k) t0 t1 t2 t3 = (evalIPoly4 p t0 t1 t2 t3) ^ k := by
  induction k with
  | zero => simp [ipPow, evalIPoly4_const]
  | succ k ih => rw [ipPow, evalIPoly4_mul, ih, pow_succ']

/-- Unconditional soundness of `ipHomog`: whenever `evalIPoly4 lin t0 t1 t2 t3 = 1`,
homogenization preserves evaluation identically for every polynomial `p` and degree `D`. -/
theorem evalIPoly4_homog (lin : IPoly4) (D : ℕ) (p : IPoly4) {t0 t1 t2 t3 : ℝ}
    (hlin : evalIPoly4 lin t0 t1 t2 t3 = 1) :
    evalIPoly4 (ipHomog lin D p) t0 t1 t2 t3 = evalIPoly4 p t0 t1 t2 t3 := by
  have hfold : ∀ (q acc : IPoly4),
      evalIPoly4
        (q.foldl (fun a ec => ipAdd a (ipMul [(ec.1, ec.2)] (ipPow lin (D - expDeg ec.1)))) acc)
        t0 t1 t2 t3 =
      evalIPoly4 q t0 t1 t2 t3 + evalIPoly4 acc t0 t1 t2 t3 := by
    intro q acc
    induction q generalizing acc with
    | nil => simp [evalIPoly4]
    | cons hd tl ih =>
      rcases hd with ⟨e, c⟩
      simp only [List.foldl_cons, evalIPoly4]
      rw [ih, evalIPoly4_add, evalIPoly4_mul, evalIPoly4_pow, hlin, one_pow, mul_one]
      simp only [evalIPoly4, add_zero]
      ring
  unfold ipHomog
  rw [hfold p [], evalIPoly4, add_zero]

/-- **Kernel-Checkable Nonnegativity Theorem (`evalIPoly4_nonneg`):**
If `ipAllNonneg p = true` (discharged by `decide`), then `evalIPoly4 p t0 t1 t2 t3 ≥ 0` for all
real `t0, t1, t2, t3 ≥ 0`. -/
theorem evalIPoly4_nonneg (p : IPoly4) (hpos : ipAllNonneg p = true)
    {t0 t1 t2 t3 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) :
    0 ≤ evalIPoly4 p t0 t1 t2 t3 := by
  induction p with
  | nil => simp [evalIPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [ipAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    simp only [evalIPoly4]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hpos.1
    exact add_nonneg (mul_nonneg hc (evalMono4_nonneg e h0 h1 h2 h3)) (ih hpos.2)

/-- Combined reflection certificate for a `3`-vertex (`2`-simplex) real point `t0 + t1 + t2 = 1`. -/
theorem evalIPoly4_nonneg_of_homog3 (p : IPoly4) (D : ℕ)
    (hcert : ipAllNonneg (ipHomog (ipLin 1 1 1 0) D p) = true)
    {t0 t1 t2 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1) :
    0 ≤ evalIPoly4 p t0 t1 t2 0 := by
  have hlin : evalIPoly4 (ipLin 1 1 1 0) t0 t1 t2 0 = 1 := by
    rw [evalIPoly4_lin]; push_cast; linarith
  rw [← evalIPoly4_homog (ipLin 1 1 1 0) D p hlin]
  exact evalIPoly4_nonneg _ hcert h0 h1 h2 (le_refl 0)

/-- Combined reflection certificate for a `4`-vertex (`3`-simplex) real point
`t0 + t1 + t2 + t3 = 1`. -/
theorem evalIPoly4_nonneg_of_homog4 (p : IPoly4) (D : ℕ)
    (hcert : ipAllNonneg (ipHomog (ipLin 1 1 1 1) D p) = true)
    {t0 t1 t2 t3 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
    (hsum : t0 + t1 + t2 + t3 = 1) :
    0 ≤ evalIPoly4 p t0 t1 t2 t3 := by
  have hlin : evalIPoly4 (ipLin 1 1 1 1) t0 t1 t2 t3 = 1 := by
    rw [evalIPoly4_lin]; push_cast; linarith
  rw [← evalIPoly4_homog (ipLin 1 1 1 1) D p hlin]
  exact evalIPoly4_nonneg _ hcert h0 h1 h2 h3

/-- Generic `4`-way midpoint subdivision of a `2`-simplex: any barycentric point `(t0, t1, t2)`
lies in one of the four half-scale sub-triangles `[v0, m01, m02]`, `[m01, v1, m12]`,
`[m02, m12, v2]`, or `[m01, m12, m02]`. -/
theorem tri_sub4 {P : ℝ → ℝ → Prop} {x0 y0 x1 y1 x2 y2 X Y : ℝ}
    {t0 t1 t2 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : X = x0 * t0 + x1 * t1 + x2 * t2) (hY : Y = y0 * t0 + y1 * t1 + y2 * t2)
    (hA : ∀ s0 s1 s2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → s0 + s1 + s2 = 1 →
      P (x0 * s0 + ((x0 + x1) / 2) * s1 + ((x0 + x2) / 2) * s2)
        (y0 * s0 + ((y0 + y1) / 2) * s1 + ((y0 + y2) / 2) * s2))
    (hB : ∀ s0 s1 s2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → s0 + s1 + s2 = 1 →
      P (((x0 + x1) / 2) * s0 + x1 * s1 + ((x1 + x2) / 2) * s2)
        (((y0 + y1) / 2) * s0 + y1 * s1 + ((y1 + y2) / 2) * s2))
    (hC : ∀ s0 s1 s2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → s0 + s1 + s2 = 1 →
      P (((x0 + x2) / 2) * s0 + ((x1 + x2) / 2) * s1 + x2 * s2)
        (((y0 + y2) / 2) * s0 + ((y1 + y2) / 2) * s1 + y2 * s2))
    (hD : ∀ s0 s1 s2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → s0 + s1 + s2 = 1 →
      P (((x0 + x1) / 2) * s0 + ((x1 + x2) / 2) * s1 + ((x0 + x2) / 2) * s2)
        (((y0 + y1) / 2) * s0 + ((y1 + y2) / 2) * s1 + ((y0 + y2) / 2) * s2)) :
    P X Y := by
  have ht0 : t0 = 1 - t1 - t2 := by linarith
  by_cases c0 : 1 / 2 ≤ t0
  · have hx : X = x0 * (2 * t0 - 1) + ((x0 + x1) / 2) * (2 * t1) + ((x0 + x2) / 2) * (2 * t2) := by
      rw [hX, ht0]; ring
    have hy : Y = y0 * (2 * t0 - 1) + ((y0 + y1) / 2) * (2 * t1) + ((y0 + y2) / 2) * (2 * t2) := by
      rw [hY, ht0]; ring
    rw [hx, hy]
    exact hA (2 * t0 - 1) (2 * t1) (2 * t2) (by linarith) (by linarith) (by linarith) (by linarith)
  · by_cases c1 : 1 / 2 ≤ t1
    · have hx : X = ((x0 + x1) / 2) * (2 * t0) + x1 * (2 * t1 - 1) + ((x1 + x2) / 2) * (2 * t2) := by
        rw [hX, ht0]; ring
      have hy : Y = ((y0 + y1) / 2) * (2 * t0) + y1 * (2 * t1 - 1) + ((y1 + y2) / 2) * (2 * t2) := by
        rw [hY, ht0]; ring
      rw [hx, hy]
      exact hB (2 * t0) (2 * t1 - 1) (2 * t2) (by linarith) (by linarith) (by linarith) (by linarith)
    · by_cases c2 : 1 / 2 ≤ t2
      · have hx : X = ((x0 + x2) / 2) * (2 * t0) + ((x1 + x2) / 2) * (2 * t1) + x2 * (2 * t2 - 1) := by
          rw [hX, ht0]; ring
        have hy : Y = ((y0 + y2) / 2) * (2 * t0) + ((y1 + y2) / 2) * (2 * t1) + y2 * (2 * t2 - 1) := by
          rw [hY, ht0]; ring
        rw [hx, hy]
        exact hC (2 * t0) (2 * t1) (2 * t2 - 1) (by linarith) (by linarith) (by linarith) (by linarith)
      · have hx : X = ((x0 + x1) / 2) * (1 - 2 * t2) + ((x1 + x2) / 2) * (1 - 2 * t0) +
            ((x0 + x2) / 2) * (1 - 2 * t1) := by rw [hX, ht0]; ring
        have hy : Y = ((y0 + y1) / 2) * (1 - 2 * t2) + ((y1 + y2) / 2) * (1 - 2 * t0) +
            ((y0 + y2) / 2) * (1 - 2 * t1) := by rw [hY, ht0]; ring
        rw [hx, hy]
        exact hD (1 - 2 * t2) (1 - 2 * t0) (1 - 2 * t1) (by linarith) (by linarith)
          (by linarith) (by linarith)
/-! ## Section 2: `CMSY '15` Piecewise-Quadratic Rule & Global `< 2.06` Approximation -/

/-- `CMSY '15` lower threshold `a = 0.19 = 19 / 100`. -/
noncomputable def cmsyA : ℝ := 19 / 100

/-- `CMSY '15` upper threshold `b = 0.5095 = 5095 / 10000`. -/
noncomputable def cmsyB : ℝ := 5095 / 10000

/-- `CMSY '15` transition width `c = b - a = 1278 / 4000`. -/
noncomputable def cmsyC : ℝ := 1278 / 4000

/-- `CMSY '15` target approximation ratio `2.06 = 103 / 50`. -/
noncomputable def cmsyAlpha : ℝ := 103 / 50

/-- `CMSY '15` piecewise-quadratic `+`-edge separation probability `f^+(t)`:
`0` on `[0, a)`, `((t - a) / (b - a))²` on `[a, b]`, and `1` on `(b, 1]`. -/
noncomputable def cmsyFPlus (t : ℝ) : ℝ :=
  if t < cmsyA then 0
  else if cmsyB < t then 1
  else ((t - cmsyA) / cmsyC) ^ 2


private theorem real_mul_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  le_trans (mul_le_of_le_one_right ha0 hb1) ha1

private theorem cmsyFPlus_eq_zero {t : ℝ} (h : t < cmsyA) : cmsyFPlus t = 0 := by
  unfold cmsyFPlus; simp [h]

private theorem cmsyFPlus_eq_one {t : ℝ} (ha : cmsyA ≤ t) (hb : cmsyB < t) : cmsyFPlus t = 1 := by
  unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr ha), ite_of_pos hb]

private theorem cmsyFPlus_eq_sq {t : ℝ} (ha : cmsyA ≤ t) (hb : t ≤ cmsyB) :
    cmsyFPlus t = ((t - cmsyA) / cmsyC) ^ 2 := by
  unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr ha), ite_of_neg (not_lt.mpr hb)]

/-- `cmsyFPlus` always lies in `[0, 1]`. -/
theorem cmsyFPlus_mem (t : ℝ) : 0 ≤ cmsyFPlus t ∧ cmsyFPlus t ≤ 1 := by
  unfold cmsyFPlus cmsyA cmsyB cmsyC
  split_ifs with h1 h2
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl 1⟩
  · push Not at h1 h2
    have h0 : 0 ≤ (t - 19 / 100) / (1278 / 4000) := by linarith
    have h1' : (t - 19 / 100) / (1278 / 4000) ≤ 1 := by linarith
    exact ⟨sq_nonneg _, by rw [sq]; exact real_mul_le_one h0 h1' h1'⟩

/-- `CMSY '15` sign-dependent `EdgeRoundingRule`: `f^+(t) = cmsyFPlus t`, `f^-(t) = t`. -/
noncomputable def cmsyRule : EdgeRoundingRule where
  sep s t := if s then cmsyFPlus t else t
  sep_mem s t h0 h1 := by
    cases s
    · simpa using And.intro h0 h1
    · simpa using cmsyFPlus_mem t

/-- Sharp `2`-vertex upper bound on `f^+(t)`: for all `t ≥ 0`,
`cmsyFPlus t ≤ (2000 / 1019) * t` (and hence `≤ 2 * t` and `≤ (103 / 50) * t`). -/
theorem cmsyFPlus_le_invB_mul {t : ℝ} (ht : 0 ≤ t) :
    cmsyFPlus t ≤ (2000 / 1019 : ℝ) * t := by
  unfold cmsyFPlus cmsyA cmsyB cmsyC
  split_ifs with h1 h2
  · linarith
  · linarith
  · push Not at h1 h2
    have hu0 : 0 ≤ (t - 19 / 100) / (1278 / 4000) := by linarith
    have hu1 : (t - 19 / 100) / (1278 / 4000) ≤ 1 := by linarith
    have hsq : ((t - 19 / 100) / (1278 / 4000)) ^ 2 ≤ (t - 19 / 100) / (1278 / 4000) := by
      rw [sq]; exact mul_le_of_le_one_right hu0 hu1
    linarith

/-- **`CMSY '15` `2`-Vertex Edge Bound (`cmsy15_2vtx_bound`):**
For every edge sign `s` and `t ∈ [0, 1]`,
`pivotEdgeAlg s (cmsyRule.sep s t) ≤ (103 / 50) * pivotEdgeLP s t`. -/
theorem cmsy15_2vtx_bound (s : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    pivotEdgeAlg s (cmsyRule.sep s t) ≤ cmsyAlpha * pivotEdgeLP s t := by
  cases s
  · simp only [pivotEdgeAlg, pivotEdgeLP, cmsyRule, cmsyAlpha, Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp only [pivotEdgeAlg, pivotEdgeLP, cmsyRule, cmsyAlpha, ↓reduceIte]
    have h := cmsyFPlus_le_invB_mul h0
    linarith

/-- **`CMSY '15` `(-, -, -)` Triangle Bound (`cmsy15_tri_mmm`):**
Even `triAlgCost ≤ triLPCost ≤ (103/50) * triLPCost` for all `x, y, z ∈ [0, 1]`. -/
theorem cmsy15_tri_mmm {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    triAlgCost false false false (cmsyRule.sep false x) (cmsyRule.sep false y) (cmsyRule.sep false z) ≤
      cmsyAlpha * triLPCost false false false x y z
        (cmsyRule.sep false x) (cmsyRule.sep false y) (cmsyRule.sep false z) := by
  simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, cmsyRule, cmsyAlpha,
    Bool.false_eq_true, ↓reduceIte]
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hz' : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hd1 : 0 ≤ (1 - x) * z * (1 - y) := mul_nonneg (mul_nonneg hx' hz0) hy'
  have hd2 : 0 ≤ (1 - y) * x * (1 - z) := mul_nonneg (mul_nonneg hy' hx0) hz'
  have hd3 : 0 ≤ (1 - z) * y * (1 - x) := mul_nonneg (mul_nonneg hz' hy0) hx'
  have hid : (1 - x) * (1 - y * z) + (1 - y) * (1 - x * z) + (1 - z) * (1 - x * y) -
      ((1 - x) * (1 - y) + (1 - x) * (1 - z) + (1 - y) * (1 - z)) =
      (1 - x) * z * (1 - y) + (1 - y) * x * (1 - z) + (1 - z) * y * (1 - x) := by ring
  have halg : 0 ≤ (1 - x) * (1 - y) + (1 - x) * (1 - z) + (1 - y) * (1 - z) :=
    add_nonneg (add_nonneg (mul_nonneg hx' hy') (mul_nonneg hx' hz')) (mul_nonneg hy' hz')
  linarith

/-- **`CMSY '15` `(+, -, -)` Triangle Bound (`cmsy15_tri_pmm`):**
Exact algebraic factorization `2 * lp - alg = (2x - p0)(1 - yz) + (2 + 3p0)(1 - y)(1 - z) ≥ 0`
proves `alg ≤ 2 * lp ≤ (103/50) * lp` without even needing the triangle inequality! -/
theorem cmsy15_tri_pmm {x y z : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    triAlgCost true false false (cmsyRule.sep true x) (cmsyRule.sep false y) (cmsyRule.sep false z) ≤
      cmsyAlpha * triLPCost true false false x y z
        (cmsyRule.sep true x) (cmsyRule.sep false y) (cmsyRule.sep false z) := by
  simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, cmsyRule, cmsyAlpha,
    Bool.false_eq_true, ↓reduceIte]
  set p0 := cmsyFPlus x
  have hp0 := cmsyFPlus_mem x
  have h2x : p0 ≤ 2 * x := by have h := cmsyFPlus_le_invB_mul hx0; linarith
  have hyz1 : 0 ≤ 1 - y * z := sub_nonneg.mpr (real_mul_le_one hy0 hy1 hz1)
  have hid : 2 * (x * (1 - y * z) + (1 - y) * (1 - p0 * z) + (1 - z) * (1 - p0 * y)) -
      ((y * (1 - z) + (1 - y) * z) + (1 - p0) * (1 - z) + (1 - p0) * (1 - y)) =
      (2 * x - p0) * (1 - y * z) + (2 + 3 * p0) * (1 - y) * (1 - z) := by ring
  have h1 : 0 ≤ (2 * x - p0) * (1 - y * z) := mul_nonneg (by linarith) hyz1
  have h2 : 0 ≤ (2 + 3 * p0) * (1 - y) * (1 - z) :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)
  have hpy : 0 ≤ 1 - p0 * y := sub_nonneg.mpr (real_mul_le_one hp0.1 hp0.2 hy1)
  have hpz : 0 ≤ 1 - p0 * z := sub_nonneg.mpr (by rw [mul_comm]; exact real_mul_le_one hz0 hz1 hp0.2)
  have hlp : 0 ≤ x * (1 - y * z) + (1 - y) * (1 - p0 * z) + (1 - z) * (1 - p0 * y) :=
    add_nonneg (add_nonneg (mul_nonneg hx0 hyz1) (mul_nonneg (sub_nonneg.mpr hy1) hpz))
      (mul_nonneg (sub_nonneg.mpr hz1) hpy)
  linarith
/-! ### Integer Polynomial Margin Builders for `(+, +, -)` and `(+, +, +)` -/

/-- Exact integer scaling constants: `S = 4000`, `A = 760`, `B = 2038`, `C = 1278`, `C2 = 1278²`. -/
def cmsyS : ℤ := 4000
/-- Integer numerator `A = 4000 * (19 / 100) = 760`. -/
def cmsyAi : ℤ := 760
/-- Integer numerator `B = 4000 * (5095 / 10000) = 2038`. -/
def cmsyBi : ℤ := 2038
/-- Integer width `C = B - A = 1278`. -/
def cmsyCi : ℤ := 1278
/-- Integer denominator `C² = 1278² = 1633284` for `f^+`. -/
def cmsyC2 : ℤ := 1278 * 1278

/-- Cleared-denominator integer polynomial for `50 * S² * C²² * ((103/50) * lp - alg)` on
`(+, +, -)` given scaled coordinates `X = S*x, Y = S*y, Z = S*z` and `Q0 = C²*p0, Q1 = C²*p1`. -/
def ppmMarginPoly (Q0 Q1 X Y Z : IPoly4) : IPoly4 :=
  let SC2 := ipConst (cmsyS * cmsyC2)
  let C2p := ipConst cmsyC2
  let C2sq := ipConst (cmsyC2 * cmsyC2)
  let Sp := ipConst cmsyS
  let SmZ := ipSub Sp Z
  let lp := ipAdd
    (ipAdd
      (ipScale cmsyC2 (ipMul X (ipSub SC2 (ipMul Q1 Z))))
      (ipScale cmsyC2 (ipMul Y (ipSub SC2 (ipMul Q0 Z)))))
    (ipScale cmsyS (ipMul SmZ (ipSub C2sq (ipMul Q0 Q1))))
  let alg := ipAdd
    (ipAdd
      (ipScale (cmsyS * cmsyC2) (ipAdd (ipMul Q1 SmZ) (ipMul (ipSub C2p Q1) Z)))
      (ipScale (cmsyS * cmsyC2) (ipAdd (ipMul Q0 SmZ) (ipMul (ipSub C2p Q0) Z))))
    (ipScale (cmsyS * cmsyS) (ipMul (ipSub C2p Q0) (ipSub C2p Q1)))
  ipSub (ipScale 103 lp) (ipScale 50 alg)

/-- Exact real evaluation bridge for `ppmMarginPoly`. -/
theorem evalIPoly4_ppmMarginPoly (Q0 Q1 X Y Z : IPoly4) {t0 t1 t2 t3 x y z p0 p1 : ℝ}
    (hX : evalIPoly4 X t0 t1 t2 t3 = 4000 * x)
    (hY : evalIPoly4 Y t0 t1 t2 t3 = 4000 * y)
    (hZ : evalIPoly4 Z t0 t1 t2 t3 = 4000 * z)
    (hQ0 : evalIPoly4 Q0 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p0)
    (hQ1 : evalIPoly4 Q1 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p1) :
    evalIPoly4 (ppmMarginPoly Q0 Q1 X Y Z) t0 t1 t2 t3 =
      (50 * 4000 ^ 2 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true false x y z p0 p1 z -
          triAlgCost true true false p0 p1 z) := by
  unfold ppmMarginPoly cmsyS cmsyC2 cmsyAlpha triLPCost triAlgCost pivotEdgeLP pivotOppCost
  simp only [evalIPoly4_sub, evalIPoly4_add, evalIPoly4_scale, evalIPoly4_mul, evalIPoly4_const,
    hX, hY, hZ, hQ0, hQ1, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring

/-- Helper constructing the `ppmMarginPoly` over a 2D integer triangle `[(x0,y0),(x1,y1),(x2,y2)]`
for mode `q0m, q1m ∈ {0=L, 1=M, 2=H}` and `zm ∈ {0=y-x, 1=x+y, 2=4000}`. -/
def ppmTriPoly (x0 y0 x1 y1 x2 y2 : ℤ) (q0m q1m zm : ℕ) : IPoly4 :=
  let X := ipLin x0 x1 x2 0
  let Y := ipLin y0 y1 y2 0
  let Z := match zm with
    | 0 => ipSub Y X
    | 1 => ipAdd X Y
    | _ => ipConst cmsyS
  let mkQ (m : ℕ) (v0 v1 v2 : ℤ) : IPoly4 :=
    match m with
    | 0 => ipConst 0
    | 1 => let U := ipLin (v0 - cmsyAi) (v1 - cmsyAi) (v2 - cmsyAi) 0; ipMul U U
    | _ => ipConst cmsyC2
  ppmMarginPoly (mkQ q0m x0 x1 x2) (mkQ q1m y0 y1 y2) X Y Z

/-- Check that `ppmTriPoly` has all nonnegative coefficients after degree-`5` homogenization. -/
def checkPpmTri (x0 y0 x1 y1 x2 y2 : ℤ) (q0m q1m zm : ℕ) : Bool :=
  ipAllNonneg (ipHomog (ipLin 1 1 1 0) 5 (ppmTriPoly x0 y0 x1 y1 x2 y2 q0m q1m zm))


private theorem cmsy_sq_scale (v : ℝ) :
    (1278 * 1278 : ℝ) * ((v - cmsyA) / cmsyC) ^ 2 = (4000 * v - 760) ^ 2 := by
  unfold cmsyA cmsyC; ring

private inductive NP : Type
  | nil : NP
  | cons (e0 e1 e2 e3 p n : ℕ) (tl : NP) : NP

private def npLt4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) : Bool :=
  if Nat.beq a0 b0 then
    if Nat.beq a1 b1 then
      if Nat.beq a2 b2 then Nat.blt a3 b3 else Nat.blt a2 b2
    else Nat.blt a1 b1
  else Nat.blt a0 b0

private def npEq4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) : Bool :=
  Nat.beq a0 b0 && Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3

private def npMergeAux (e0 e1 e2 e3 p1 n1 : ℕ) (mergeTail : NP → NP) : NP → NP
  | .nil => .cons e0 e1 e2 e3 p1 n1 (mergeTail .nil)
  | .cons f0 f1 f2 f3 p2 n2 ys =>
    if npEq4 e0 e1 e2 e3 f0 f1 f2 f3 then
      .cons e0 e1 e2 e3 (p1 + p2) (n1 + n2) (mergeTail ys)
    else if npLt4 e0 e1 e2 e3 f0 f1 f2 f3 then
      .cons e0 e1 e2 e3 p1 n1 (mergeTail (.cons f0 f1 f2 f3 p2 n2 ys))
    else
      .cons f0 f1 f2 f3 p2 n2 (npMergeAux e0 e1 e2 e3 p1 n1 mergeTail ys)

private def npMerge : NP → NP → NP
  | .nil, ys => ys
  | .cons e0 e1 e2 e3 p1 n1 xs, ys => npMergeAux e0 e1 e2 e3 p1 n1 (npMerge xs) ys

private def npNeg : NP → NP
  | .nil => .nil
  | .cons e0 e1 e2 e3 p n xs => .cons e0 e1 e2 e3 n p (npNeg xs)

private def npSub (xs ys : NP) : NP := npMerge xs (npNeg ys)

private def npScale (k : ℕ) : NP → NP
  | .nil => .nil
  | .cons e0 e1 e2 e3 p n xs => .cons e0 e1 e2 e3 (k * p) (k * n) (npScale k xs)

private def npMulTerm (e0 e1 e2 e3 p1 n1 : ℕ) : NP → NP
  | .nil => .nil
  | .cons f0 f1 f2 f3 p2 n2 ys =>
    .cons (e0 + f0) (e1 + f1) (e2 + f2) (e3 + f3)
      (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) (npMulTerm e0 e1 e2 e3 p1 n1 ys)

private def npMulAcc (ys : NP) : NP → NP → NP
  | .nil, acc => acc
  | .cons e0 e1 e2 e3 p n xs, acc =>
    npMulAcc ys xs (npMerge acc (npMulTerm e0 e1 e2 e3 p n ys))

private def npMul (xs ys : NP) : NP :=
  match ys with
  | .nil => .nil
  | _ => npMulAcc ys xs .nil

private def npAllNonneg : NP → Bool
  | .nil => true
  | .cons _ _ _ _ p n xs => Nat.ble n p && npAllNonneg xs

private def npTerm (e0 e1 e2 e3 c : ℕ) (tl : NP) : NP :=
  if Nat.beq c 0 then tl else .cons e0 e1 e2 e3 c 0 tl

private def npLin (c0 c1 c2 c3 : ℕ) : NP :=
  npTerm 0 0 0 1 c3 (npTerm 0 0 1 0 c2 (npTerm 0 1 0 0 c1 (npTerm 1 0 0 0 c0 .nil)))

private def evalNP (p : NP) (t0 t1 t2 t3 : ℝ) : ℝ :=
  match p with
  | .nil => 0
  | .cons e0 e1 e2 e3 p n xs =>
    ((p : ℝ) - (n : ℝ)) * (t0 ^ e0 * t1 ^ e1 * t2 ^ e2 * t3 ^ e3) + evalNP xs t0 t1 t2 t3

private theorem evalNP_mergeAux (e0 e1 e2 e3 p1 n1 : ℕ) (mergeTail : NP → NP)
    (tailSum : ℝ) (t0 t1 t2 t3 : ℝ)
    (hTail : ∀ zs, evalNP (mergeTail zs) t0 t1 t2 t3 = tailSum + evalNP zs t0 t1 t2 t3)
    (ys : NP) :
    evalNP (npMergeAux e0 e1 e2 e3 p1 n1 mergeTail ys) t0 t1 t2 t3 =
      ((p1 : ℝ) - (n1 : ℝ)) * (t0 ^ e0 * t1 ^ e1 * t2 ^ e2 * t3 ^ e3) +
        tailSum + evalNP ys t0 t1 t2 t3 := by
  induction ys with
  | nil => simp only [npMergeAux, evalNP, hTail, add_zero]
  | cons f0 f1 f2 f3 p2 n2 ys ih =>
    unfold npMergeAux
    split_ifs with heq hlt
    · simp only [npEq4, Bool.and_eq_true, Nat.beq_eq] at heq
      rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [evalNP, hTail, Nat.cast_add]; ring
    · simp only [evalNP, hTail]; ring
    · simp only [evalNP] at ih ⊢; rw [ih]; ring

private theorem evalNP_merge (xs ys : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npMerge xs ys) t0 t1 t2 t3 =
      evalNP xs t0 t1 t2 t3 + evalNP ys t0 t1 t2 t3 := by
  induction xs generalizing ys with
  | nil => simp [npMerge, evalNP]
  | cons e0 e1 e2 e3 p1 n1 xs ih =>
    simp only [npMerge, evalNP]
    rw [evalNP_mergeAux e0 e1 e2 e3 p1 n1 (npMerge xs) (evalNP xs t0 t1 t2 t3) t0 t1 t2 t3 ih ys]

private theorem evalNP_neg (xs : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npNeg xs) t0 t1 t2 t3 = -evalNP xs t0 t1 t2 t3 := by
  induction xs with
  | nil => simp [npNeg, evalNP]
  | cons e0 e1 e2 e3 p n xs ih => simp only [npNeg, evalNP, ih]; ring

private theorem evalNP_sub (xs ys : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npSub xs ys) t0 t1 t2 t3 =
      evalNP xs t0 t1 t2 t3 - evalNP ys t0 t1 t2 t3 := by
  simp only [npSub, evalNP_merge, evalNP_neg, sub_eq_add_neg]

private theorem evalNP_scale (k : ℕ) (xs : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npScale k xs) t0 t1 t2 t3 = (k : ℝ) * evalNP xs t0 t1 t2 t3 := by
  induction xs with
  | nil => simp [npScale, evalNP]
  | cons e0 e1 e2 e3 p n xs ih => simp only [npScale, evalNP, ih, Nat.cast_mul]; ring

private theorem evalNP_mulTerm (e0 e1 e2 e3 p1 n1 : ℕ) (ys : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npMulTerm e0 e1 e2 e3 p1 n1 ys) t0 t1 t2 t3 =
      ((p1 : ℝ) - (n1 : ℝ)) * (t0 ^ e0 * t1 ^ e1 * t2 ^ e2 * t3 ^ e3) *
        evalNP ys t0 t1 t2 t3 := by
  induction ys with
  | nil => simp [npMulTerm, evalNP]
  | cons f0 f1 f2 f3 p2 n2 ys ih =>
    simp only [npMulTerm, evalNP, ih, Nat.cast_add, Nat.cast_mul, pow_add]; ring

private theorem evalNP_mulAcc (ys xs acc : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npMulAcc ys xs acc) t0 t1 t2 t3 =
      evalNP xs t0 t1 t2 t3 * evalNP ys t0 t1 t2 t3 + evalNP acc t0 t1 t2 t3 := by
  induction xs generalizing acc with
  | nil => simp [npMulAcc, evalNP]
  | cons e0 e1 e2 e3 p n xs ih =>
    simp only [npMulAcc, evalNP]
    rw [ih, evalNP_merge, evalNP_mulTerm]; ring

private theorem evalNP_mul (xs ys : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npMul xs ys) t0 t1 t2 t3 =
      evalNP xs t0 t1 t2 t3 * evalNP ys t0 t1 t2 t3 := by
  cases ys with
  | nil => simp [npMul, evalNP]
  | cons => simp only [npMul, evalNP_mulAcc, evalNP, add_zero]

private theorem evalNP_term (e0 e1 e2 e3 c : ℕ) (tl : NP) (t0 t1 t2 t3 : ℝ) :
    evalNP (npTerm e0 e1 e2 e3 c tl) t0 t1 t2 t3 =
      (c : ℝ) * (t0 ^ e0 * t1 ^ e1 * t2 ^ e2 * t3 ^ e3) + evalNP tl t0 t1 t2 t3 := by
  unfold npTerm
  by_cases hc : Nat.beq c 0 = true
  · simp only [hc, ↓reduceIte]
    have hc0 : c = 0 := Nat.beq_eq.mp hc
    subst hc0; simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalNP, Nat.cast_zero, sub_zero]

private theorem evalNP_lin (c0 c1 c2 c3 : ℕ) (t0 t1 t2 t3 : ℝ) :
    evalNP (npLin c0 c1 c2 c3) t0 t1 t2 t3 =
      (c0 : ℝ) * t0 + (c1 : ℝ) * t1 + (c2 : ℝ) * t2 + (c3 : ℝ) * t3 := by
  unfold npLin
  simp only [evalNP_term, evalNP, pow_zero, pow_one, mul_one, one_mul, add_zero]; ring

private theorem evalNP_nonneg (xs : NP) (hpos : npAllNonneg xs = true)
    {t0 t1 t2 t3 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) :
    0 ≤ evalNP xs t0 t1 t2 t3 := by
  induction xs with
  | nil => simp [evalNP]
  | cons e0 e1 e2 e3 p n xs ih =>
    simp only [npAllNonneg, Bool.and_eq_true, Nat.ble_eq] at hpos
    simp only [evalNP]
    have hpn : (0 : ℝ) ≤ (p : ℝ) - (n : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpos.1)
    have hm : 0 ≤ t0 ^ e0 * t1 ^ e1 * t2 ^ e2 * t3 ^ e3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h1 _))
        (pow_nonneg h2 _)) (pow_nonneg h3 _)
    exact add_nonneg (mul_nonneg hpn hm) (ih hpos.2)

private def ppmNP (q0 q1 x y z l : NP) : NP :=
  let c2 : ℕ := 1278 * 1278
  let l2 := npMul l l
  let l3 := npMul l l2
  let c2l2 := npScale c2 l2
  let c2l4 := npMul c2l2 c2l2
  let smZ := npSub (npScale 4000 l) z
  let lp :=
    npMerge
      (npScale c2 (npMul l (npSub (npScale (4000 * c2) (npMul (npMerge x y) l3))
        (npMul z (npMerge (npMul x q1) (npMul y q0))))))
      (npScale 4000 (npMul smZ (npSub c2l4 (npMul q0 q1))))
  let sumQ := npMerge q0 q1
  let alg :=
    npMerge
      (npScale (4000 * c2) (npMul l2 (npMerge (npMul sumQ (npSub (npScale 4000 l) (npScale 2 z)))
        (npScale 2 (npMul c2l2 z)))))
      (npScale (4000 * 4000) (npMul l (npMul (npSub c2l2 q0) (npSub c2l2 q1))))
  npSub (npScale 103 lp) (npScale 50 alg)

private theorem ppmNP_correct (q0 q1 xP yP zP lP : NP) {t0 t1 t2 t3 x y z p0 p1 : ℝ}
    (hL : evalNP lP t0 t1 t2 t3 = 1)
    (hX : evalNP xP t0 t1 t2 t3 = 4000 * x)
    (hY : evalNP yP t0 t1 t2 t3 = 4000 * y)
    (hZ : evalNP zP t0 t1 t2 t3 = 4000 * z)
    (hQ0 : evalNP q0 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p0)
    (hQ1 : evalNP q1 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p1) :
    evalNP (ppmNP q0 q1 xP yP zP lP) t0 t1 t2 t3 =
      (50 * 4000 ^ 2 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true false x y z p0 p1 z -
          triAlgCost true true false p0 p1 z) := by
  unfold ppmNP
  simp only [evalNP_sub, evalNP_scale, evalNP_merge, evalNP_mul, hL, hX, hY, hZ, hQ0, hQ1,
    Nat.cast_ofNat, Nat.cast_mul]
  unfold cmsyAlpha triLPCost triAlgCost pivotEdgeLP pivotOppCost
  simp only [Bool.false_eq_true, ↓reduceIte]; ring

private def ppmMkQ (m v0 v1 v2 : ℕ) (l : NP) : NP :=
  match m with
  | 0 => .nil
  | 1 => let u := npLin (v0 - 760) (v1 - 760) (v2 - 760) 0; npMul u u
  | _ => npScale (1278 * 1278) (npMul l l)

private def ppmMkQOk (m v0 v1 v2 : ℕ) : Bool :=
  match m with
  | 1 => Nat.ble 760 v0 && Nat.ble 760 v1 && Nat.ble 760 v2
  | _ => true

private def ppmZ (zm : ℕ) (x y l : NP) : NP :=
  match zm with | 0 => npSub y x | 1 => npMerge x y | _ => npScale 4000 l

private def checkPpmTriNP (x0 y0 x1 y1 x2 y2 q0m q1m zm : ℕ) : Bool :=
  let l := npLin 1 1 1 0
  let x := npLin x0 x1 x2 0
  let y := npLin y0 y1 y2 0
  ppmMkQOk q0m x0 x1 x2 && ppmMkQOk q1m y0 y1 y2 &&
    npAllNonneg (ppmNP (ppmMkQ q0m x0 x1 x2 l) (ppmMkQ q1m y0 y1 y2 l) x y (ppmZ zm x y l) l)

private noncomputable def modeProb (m : ℕ) (v : ℝ) : ℝ :=
  match m with | 0 => 0 | 1 => ((v - cmsyA) / cmsyC) ^ 2 | _ => 1

private noncomputable def modeZ (zm : ℕ) (x y : ℝ) : ℝ :=
  match zm with | 0 => y - x | 1 => x + y | _ => 1

private theorem evalNP_ppmMkQ (m v0 v1 v2 : ℕ) (l : NP) {t0 t1 t2 v : ℝ}
    (hsum : t0 + t1 + t2 = 1) (hL : evalNP l t0 t1 t2 0 = 1)
    (hok : ppmMkQOk m v0 v1 v2 = true)
    (hv : 4000 * v = (v0 : ℝ) * t0 + (v1 : ℝ) * t1 + (v2 : ℝ) * t2) :
    evalNP (ppmMkQ m v0 v1 v2 l) t0 t1 t2 0 = (1278 * 1278 : ℝ) * modeProb m v := by
  rcases m with _ | _ | _
  · simp [ppmMkQ, modeProb, evalNP]
  · simp only [ppmMkQOk, Bool.and_eq_true, Nat.ble_eq] at hok
    simp only [ppmMkQ, modeProb, evalNP_mul, evalNP_lin, Nat.cast_sub hok.1.1,
      Nat.cast_sub hok.1.2, Nat.cast_sub hok.2, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
    have hlin : ((v0 : ℝ) - 760) * t0 + ((v1 : ℝ) - 760) * t1 +
        ((v2 : ℝ) - 760) * t2 = 4000 * v - 760 := by linarith
    rw [hlin, ← sq, ← cmsy_sq_scale v]
  · simp only [ppmMkQ, modeProb, evalNP_scale, evalNP_mul, hL]
    norm_num

private theorem ppm_tri_of_np (x0 y0 x1 y1 x2 y2 q0m q1m zm : ℕ)
    (hcert : checkPpmTriNP x0 y0 x1 y1 x2 y2 q0m q1m zm = true)
    {t0 t1 t2 x y : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = (x0 : ℝ) * t0 + (x1 : ℝ) * t1 + (x2 : ℝ) * t2)
    (hY : 4000 * y = (y0 : ℝ) * t0 + (y1 : ℝ) * t1 + (y2 : ℝ) * t2) :
    triAlgCost true true false (modeProb q0m x) (modeProb q1m y) (modeZ zm x y) ≤
      cmsyAlpha * triLPCost true true false x y (modeZ zm x y)
        (modeProb q0m x) (modeProb q1m y) (modeZ zm x y) := by
  simp only [checkPpmTriNP, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hq0ok, hq1ok⟩, hnn⟩
  let l := npLin 1 1 1 0
  let xP := npLin x0 x1 x2 0
  let yP := npLin y0 y1 y2 0
  have hL : evalNP l t0 t1 t2 0 = 1 := by
    dsimp only [l]; rw [evalNP_lin]; push_cast; linarith
  have hXP : evalNP xP t0 t1 t2 0 = 4000 * x := by
    dsimp only [xP]; rw [evalNP_lin, hX]; ring
  have hYP : evalNP yP t0 t1 t2 0 = 4000 * y := by
    dsimp only [yP]; rw [evalNP_lin, hY]; ring
  have hZP : evalNP (ppmZ zm xP yP l) t0 t1 t2 0 = 4000 * modeZ zm x y := by
    rcases zm with _ | _ | _
    · simp only [ppmZ, modeZ, evalNP_sub, hXP, hYP]; ring
    · simp only [ppmZ, modeZ, evalNP_merge, hXP, hYP]; ring
    · simp only [ppmZ, modeZ, evalNP_scale, hL]; norm_num
  have hQ0 := evalNP_ppmMkQ q0m x0 x1 x2 l hsum hL hq0ok hX
  have hQ1 := evalNP_ppmMkQ q1m y0 y1 y2 l hsum hL hq1ok hY
  have hpos := evalNP_nonneg _ hnn h0 h1 h2 (le_refl 0)
  rw [ppmNP_correct _ _ xP yP (ppmZ zm xP yP l) l hL hXP hYP hZP hQ0 hQ1] at hpos
  have hsc : (0 : ℝ) < 50 * 4000 ^ 2 * (1278 * 1278) ^ 2 := by norm_num
  linarith [nonneg_of_mul_nonneg_right hpos hsc]

private theorem ppm_cert_01 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 760 * t1 + 2038 * t2) :
    triAlgCost true true false 0 (((y - cmsyA) / cmsyC) ^ 2) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        0 (((y - cmsyA) / cmsyC) ^ 2) (y - x) :=
  ppm_tri_of_np 0 760 760 760 760 2038 0 1 0 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_02 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 0 * t2)
    (hY : 4000 * y = 760 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false 0 (((y - cmsyA) / cmsyC) ^ 2) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        0 (((y - cmsyA) / cmsyC) ^ 2) (y - x) :=
  ppm_tri_of_np 0 760 760 2038 0 2038 0 1 0 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_03 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 760 * t1 + 2038 * t2) :
    triAlgCost true true false 0 (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        0 (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 0 760 760 760 760 2038 0 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_04 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 0 * t2)
    (hY : 4000 * y = 760 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false 0 (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        0 (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 0 760 760 2038 0 2038 0 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_05 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 2038 * t1 + 2038 * t2)
    (hY : 4000 * y = 2038 * t0 + 2038 * t1 + 4000 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) 1 (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (((x - cmsyA) / cmsyC) ^ 2) 1 (y - x) :=
  ppm_tri_of_np 760 2038 2038 2038 2038 4000 1 2 0 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_06 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 2038 * t1 + 760 * t2)
    (hY : 4000 * y = 2038 * t0 + 4000 * t1 + 4000 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) 1 (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (((x - cmsyA) / cmsyC) ^ 2) 1 (y - x) :=
  ppm_tri_of_np 760 2038 2038 4000 760 4000 1 2 0 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_07 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1962 * t1 + 760 * t2)
    (hY : 4000 * y = 2038 * t0 + 2038 * t1 + 3240 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) 1 (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) 1 (x + y) :=
  ppm_tri_of_np 760 2038 1962 2038 760 3240 1 2 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_08 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 2038 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (y - x) :=
  ppm_tri_of_np 760 760 2038 2038 760 2038 1 1 0 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_09 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1962 * t0 + 2000 * t1 + 2038 * t2)
    (hY : 4000 * y = 2038 * t0 + 2000 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true false x y 1
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 :=
  ppm_tri_of_np 1962 2038 2000 2000 2038 2038 1 1 2 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_10 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1361 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 1399 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 760 760 1361 1399 760 1399 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_11 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1361 * t0 + 1962 * t1 + 1361 * t2)
    (hY : 4000 * y = 1399 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 1361 1399 1962 2038 1361 2038 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_12 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1361 * t1 + 760 * t2)
    (hY : 4000 * y = 1399 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 760 1399 1361 2038 760 2038 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_13 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1361 * t0 + 1361 * t1 + 760 * t2)
    (hY : 4000 * y = 1399 * t0 + 2038 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 1361 1399 1361 2038 760 1399 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_14 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1380 * t1 + 1361 * t2)
    (hY : 4000 * y = 760 * t0 + 1380 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 760 760 1380 1380 1361 1399 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_15 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1380 * t0 + 2000 * t1 + 1981 * t2)
    (hY : 4000 * y = 1380 * t0 + 2000 * t1 + 2019 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 1380 1380 2000 2000 1981 2019 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_16 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1361 * t0 + 1981 * t1 + 1962 * t2)
    (hY : 4000 * y = 1399 * t0 + 2019 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 1361 1399 1981 2019 1962 2038 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem ppm_cert_17 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1380 * t0 + 1981 * t1 + 1361 * t2)
    (hY : 4000 * y = 1380 * t0 + 2019 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) :=
  ppm_tri_of_np 1380 1380 1981 2019 1361 1399 1 1 1 (by decide) h0 h1 h2 hsum
    (by simpa using hX) (by simpa using hY)

private theorem bary3_sum {a0 a1 a2 D : ℝ} (hD : D ≠ 0) (hs : a0 + a1 + a2 = D) :
    a0 / D + a1 / D + a2 / D = 1 := by
  rw [← add_div, ← add_div, hs, div_self hD]

private theorem bary4_sum {a0 a1 a2 a3 D : ℝ} (hD : D ≠ 0) (hs : a0 + a1 + a2 + a3 = D) :
    a0 / D + a1 / D + a2 / D + a3 / D = 1 := by
  rw [← add_div, ← add_div, ← add_div, hs, div_self hD]

private theorem cmsy15_tri_ppm_from_endpoints {u v w : ℝ} (hw1 : w ≤ 1) (hlo : v - u ≤ w)
    (hhi : w ≤ u + v) :
    let F : ℝ → ℝ := fun t =>
      cmsyAlpha * triLPCost true true false u v t (cmsyFPlus u) (cmsyFPlus v) t -
        triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) t
    0 ≤ F (v - u) → 0 ≤ F (min 1 (u + v)) → 0 ≤ F w := by
  intro F hFl hFh
  have hF_aff : ∀ t : ℝ, F t = F (v - u) + (t - (v - u)) * (F 1 - F 0) := fun t => by
    dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hw_hi : w ≤ min 1 (u + v) := le_min hw1 hhi
  by_cases hspan : min 1 (u + v) = v - u
  · exact (le_antisymm (hspan ▸ hw_hi) hlo) ▸ hFl
  · have hlen : 0 < min 1 (u + v) - (v - u) :=
      sub_pos.mpr (lt_of_le_of_ne (le_trans hlo hw_hi) (Ne.symm hspan))
    have hconv : F w * (min 1 (u + v) - (v - u)) =
        F (v - u) * (min 1 (u + v) - w) + F (min 1 (u + v)) * (w - (v - u)) := by
      rw [hF_aff w, hF_aff (min 1 (u + v))]; ring
    have hnn : 0 ≤ F w * (min 1 (u + v) - (v - u)) := by
      rw [hconv]
      exact add_nonneg (mul_nonneg hFl (sub_nonneg.mpr hw_hi))
        (mul_nonneg hFh (sub_nonneg.mpr hlo))
    exact nonneg_of_mul_nonneg_left hnn hlen

private theorem cmsy15_tri_ppm_lm {u v w : ℝ} (hu0 : 0 ≤ u) (huA : u < cmsyA)
    (hvA : cmsyA ≤ v) (hvB : v ≤ cmsyB) (hw1 : w ≤ 1) (hlo : v - u ≤ w) (hhi : w ≤ u + v) :
    triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) w ≤
      cmsyAlpha * triLPCost true true false u v w (cmsyFPlus u) (cmsyFPlus v) w := by
  let F : ℝ → ℝ := fun t =>
    cmsyAlpha * triLPCost true true false u v t (cmsyFPlus u) (cmsyFPlus v) t -
      triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) t
  suffices hF : 0 ≤ F w by dsimp only [F] at hF; linarith
  have hfu := cmsyFPlus_eq_zero huA
  have hfv := cmsyFPlus_eq_sq hvA hvB
  have huv1 : u + v ≤ 1 := by unfold cmsyA at huA; unfold cmsyB at hvB; linarith
  apply cmsy15_tri_ppm_from_endpoints hw1 hlo hhi
  · set X := 4000 * u; set Y := 4000 * v
    have hXa : X ≤ 760 := by unfold cmsyA at huA; linarith
    have hYa : 760 ≤ Y := by unfold cmsyA at hvA; linarith
    have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
    dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
    by_cases hdiag : 760 * Y - 1278 * X ≤ 577600
    · exact ppm_cert_01
        (t0 := (971280 - 1278 * X) / 971280)
        (t1 := (1278 * X - 760 * Y + 577600) / 971280)
        (t2 := (760 * Y - 577600) / 971280)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)
    · exact ppm_cert_02
        (t0 := (1548880 - 760 * Y) / 971280)
        (t1 := (1278 * X) / 971280)
        (t2 := (760 * Y - 1278 * X - 577600) / 971280)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)
  · rw [min_eq_right huv1]
    set X := 4000 * u; set Y := 4000 * v
    have hXa : X ≤ 760 := by unfold cmsyA at huA; linarith
    have hYa : 760 ≤ Y := by unfold cmsyA at hvA; linarith
    have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
    dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
    by_cases hdiag : 760 * Y - 1278 * X ≤ 577600
    · exact ppm_cert_03
        (t0 := (971280 - 1278 * X) / 971280)
        (t1 := (1278 * X - 760 * Y + 577600) / 971280)
        (t2 := (760 * Y - 577600) / 971280)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)
    · exact ppm_cert_04
        (t0 := (1548880 - 760 * Y) / 971280)
        (t1 := (1278 * X) / 971280)
        (t2 := (760 * Y - 1278 * X - 577600) / 971280)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)

private theorem cmsy15_tri_ppm_mh {u v w : ℝ} (huv : u ≤ v) (huA : cmsyA ≤ u) (huB : u ≤ cmsyB)
    (hvB : cmsyB < v) (hv1 : v ≤ 1) (hw1 : w ≤ 1) (hlo : v - u ≤ w) (hhi : w ≤ u + v) :
    triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) w ≤
      cmsyAlpha * triLPCost true true false u v w (cmsyFPlus u) (cmsyFPlus v) w := by
  let F : ℝ → ℝ := fun t =>
    cmsyAlpha * triLPCost true true false u v t (cmsyFPlus u) (cmsyFPlus v) t -
      triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) t
  suffices hF : 0 ≤ F w by dsimp only [F] at hF; linarith
  have hfu := cmsyFPlus_eq_sq huA huB
  have hfv := cmsyFPlus_eq_one (le_trans huA huv) hvB
  apply cmsy15_tri_ppm_from_endpoints hw1 hlo hhi
  · set X := 4000 * u; set Y := 4000 * v
    have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
    have hXb : X ≤ 2038 := by unfold cmsyB at huB; linarith
    have hYb : 2038 ≤ Y := by unfold cmsyB at hvB; linarith
    dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
    by_cases hdiag : 1278 * Y - 1962 * X ≤ 1113444
    · exact ppm_cert_05
        (t0 := (3998556 - 1962 * X) / 2507436)
        (t1 := (1962 * X - 1278 * Y + 1113444) / 2507436)
        (t2 := (1278 * Y - 2604564) / 2507436)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)
    · exact ppm_cert_06
        (t0 := (5112000 - 1278 * Y) / 2507436)
        (t1 := (1962 * X - 1491120) / 2507436)
        (t2 := (1278 * Y - 1962 * X - 1113444) / 2507436)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)
  · by_cases hsum1 : 1 ≤ u + v
    · rw [min_eq_left hsum1]
      dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
      rw [hfv]; unfold cmsyB at hvB; unfold cmsyAlpha
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1u : 0 ≤ 1 - cmsyFPlus u := sub_nonneg.mpr (cmsyFPlus_mem u).2
      have hbv : (5095 / 10000 : ℝ) * (1 - cmsyFPlus u) ≤ v * (1 - cmsyFPlus u) :=
        mul_le_mul_of_nonneg_right (by linarith) h1u
      linarith
    · push Not at hsum1; rw [min_eq_right (le_of_lt hsum1)]
      set X := 4000 * u; set Y := 4000 * v
      have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
      have hYb : 2038 ≤ Y := by unfold cmsyB at hvB; linarith
      dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
      exact ppm_cert_07
        (t0 := (4808000 - 1202 * X - 1202 * Y) / 1444804)
        (t1 := (1202 * X - 913520) / 1444804)
        (t2 := (1202 * Y - 2449676) / 1444804)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)

private theorem cmsy15_tri_ppm_mm {u v w : ℝ} (huv : u ≤ v) (huA : cmsyA ≤ u) (hvB : v ≤ cmsyB)
    (hw1 : w ≤ 1) (hlo : v - u ≤ w) (hhi : w ≤ u + v) :
    triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) w ≤
      cmsyAlpha * triLPCost true true false u v w (cmsyFPlus u) (cmsyFPlus v) w := by
  let F : ℝ → ℝ := fun t =>
    cmsyAlpha * triLPCost true true false u v t (cmsyFPlus u) (cmsyFPlus v) t -
      triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) t
  suffices hF : 0 ≤ F w by dsimp only [F] at hF; linarith
  have hfu := cmsyFPlus_eq_sq huA (le_trans huv hvB)
  have hfv := cmsyFPlus_eq_sq (le_trans huA huv) hvB
  apply cmsy15_tri_ppm_from_endpoints hw1 hlo hhi
  · set X := 4000 * u; set Y := 4000 * v
    have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
    have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
    dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
    exact ppm_cert_08
      (t0 := (2604564 - 1278 * Y) / 1633284)
      (t1 := (1278 * X - 971280) / 1633284)
      (t2 := (1278 * Y - 1278 * X) / 1633284)
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
      (by dsimp [X]; ring) (by dsimp [Y]; ring)
  · set X := 4000 * u; set Y := 4000 * v
    have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
    have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
    by_cases hsum1 : 1 ≤ u + v
    · rw [min_eq_left hsum1]
      dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
      exact ppm_cert_09
        (t0 := (38 * Y - 38 * X) / 2888)
        (t1 := (154888 - 76 * Y) / 2888)
        (t2 := (38 * X + 38 * Y - 152000) / 2888)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [X]; ring) (by dsimp [Y]; ring)
    · push Not at hsum1; rw [min_eq_right (le_of_lt hsum1)]
      dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
      let P : ℝ → ℝ → Prop := fun X' Y' =>
        triAlgCost true true false (((X' / 4000 - cmsyA) / cmsyC) ^ 2)
            (((Y' / 4000 - cmsyA) / cmsyC) ^ 2) (X' / 4000 + Y' / 4000) ≤
          cmsyAlpha * triLPCost true true false (X' / 4000) (Y' / 4000)
            (X' / 4000 + Y' / 4000) (((X' / 4000 - cmsyA) / cmsyC) ^ 2)
            (((Y' / 4000 - cmsyA) / cmsyC) ^ 2) (X' / 4000 + Y' / 4000)
      suffices hP : P X Y by
        have hx' : X / 4000 = u := by dsimp [X]; ring
        have hy' : Y / 4000 = v := by dsimp [Y]; ring
        simpa only [P, hx', hy'] using hP
      by_cases hsplit : 1278 * X - 1202 * Y ≤ 57760
      · refine tri_sub4 (P := P) (x0 := 760) (y0 := 760) (x1 := 1962) (y1 := 2038)
          (x2 := 760) (y2 := 2038)
          (t0 := (2449676 - 1202 * Y) / 1536156)
          (t1 := (1278 * X - 971280) / 1536156)
          (t2 := (1202 * Y - 1278 * X + 57760) / 1536156)
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
          (by ring) (by ring)
          (fun s0 s1 s2 a b c d => ppm_cert_10 a b c d (by ring) (by ring))
          (fun s0 s1 s2 a b c d => ppm_cert_11 a b c d (by ring) (by ring))
          (fun s0 s1 s2 a b c d => ppm_cert_12 a b c d (by ring) (by ring))
          (fun s0 s1 s2 a b c d => ppm_cert_13 a b c d (by ring) (by ring))
      · refine tri_sub4 (P := P) (x0 := 760) (y0 := 760) (x1 := 2000) (y1 := 2000)
          (x2 := 1962) (y2 := 2038)
          (t0 := (152000 - 38 * X - 38 * Y) / 94240)
          (t1 := (1278 * X - 1202 * Y - 57760) / 94240)
          (t2 := (1240 * Y - 1240 * X) / 94240)
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
          (by ring) (by ring)
          (fun s0 s1 s2 a b c d => ppm_cert_14 a b c d (by ring) (by ring))
          (fun s0 s1 s2 a b c d => ppm_cert_15 a b c d (by ring) (by ring))
          (fun s0 s1 s2 a b c d => ppm_cert_16 a b c d (by ring) (by ring))
          (fun s0 s1 s2 a b c d => ppm_cert_17 a b c d (by ring) (by ring))

private theorem cmsy15_tri_ppm_ord (u v w : ℝ) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1)
    (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hlo : v - u ≤ w) (hhi : w ≤ u + v) :
    triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) w ≤
      cmsyAlpha * triLPCost true true false u v w (cmsyFPlus u) (cmsyFPlus v) w := by
  by_cases huA : u < cmsyA
  · have hfu := cmsyFPlus_eq_zero huA
    by_cases hvA : v < cmsyA
    · have hfv := cmsyFPlus_eq_zero hvA
      unfold triLPCost triAlgCost pivotEdgeLP pivotOppCost cmsyAlpha
      rw [hfu, hfv]; unfold cmsyA at huA hvA
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · push Not at hvA
      by_cases hvB : cmsyB < v
      · have hfv := cmsyFPlus_eq_one hvA hvB
        unfold triLPCost triAlgCost pivotEdgeLP pivotOppCost cmsyAlpha
        rw [hfu, hfv]; unfold cmsyB at hvB
        simp only [Bool.false_eq_true, ↓reduceIte]
        have huw : 0 ≤ u * (1 - w) := mul_nonneg hu0 (sub_nonneg.mpr hw1)
        linarith
      · push Not at hvB
        exact cmsy15_tri_ppm_lm hu0 huA hvA hvB hw1 hlo hhi
  · push Not at huA
    by_cases huB : cmsyB < u
    · have hfu := cmsyFPlus_eq_one huA huB
      have hfv := cmsyFPlus_eq_one (le_trans huA huv) (lt_of_lt_of_le huB huv)
      unfold triLPCost triAlgCost pivotEdgeLP pivotOppCost cmsyAlpha
      rw [hfu, hfv]; unfold cmsyB at huB
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h2b : 2 * (5095 / 10000 : ℝ) * (1 - w) ≤ (u + v) * (1 - w) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hw1)
      linarith
    · push Not at huB
      by_cases hvB : cmsyB < v
      · exact cmsy15_tri_ppm_mh huv huA huB hvB hv1 hw1 hlo hhi
      · push Not at hvB
        exact cmsy15_tri_ppm_mm huv huA hvB hw1 hlo hhi

/-- **`CMSY '15` `(+, +, -)` Triangle Bound (`cmsy15_tri_ppm`):**
For every metric triple `(x, y, z) ∈ [0, 1]³`,
`triAlgCost true true false (f^+(x)) (f^+(y)) z ≤ (103/50) * triLPCost true true false x y z (f^+(x)) (f^+(y)) z`. -/
theorem cmsy15_tri_ppm {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (htx : x ≤ y + z) (hty : y ≤ x + z) (htz : z ≤ x + y) :
    triAlgCost true true false (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep false z) ≤
      cmsyAlpha * triLPCost true true false x y z
        (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep false z) := by
  simp only [cmsyRule, ↓reduceIte, Bool.false_eq_true]
  rcases le_total x y with hxy | hyx
  · exact cmsy15_tri_ppm_ord x y z hx0 hxy hy1 hz0 hz1 (by linarith) htz
  · have h := cmsy15_tri_ppm_ord y x z hy0 hyx hx1 hz0 hz1 (by linarith) (by linarith)
    unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    linarith
/-- Cleared-denominator integer polynomial for `50 * S * C²² * ((103/50) * lp - alg)` on
`(+, +, +)` given `X = S*x, Y = S*y, Z = S*z` and `Q0 = C²*p0, Q1 = C²*p1, Q2 = C²*p2`. -/
def pppMarginPoly (Q0 Q1 Q2 X Y Z : IPoly4) : IPoly4 :=
  let C2sq := ipConst (cmsyC2 * cmsyC2)
  let lp := ipAdd
    (ipAdd (ipMul X (ipSub C2sq (ipMul Q1 Q2))) (ipMul Y (ipSub C2sq (ipMul Q0 Q2))))
    (ipMul Z (ipSub C2sq (ipMul Q0 Q1)))
  let sumQ := ipAdd (ipAdd Q0 Q1) Q2
  let sumQQ := ipAdd (ipAdd (ipMul Q0 Q1) (ipMul Q0 Q2)) (ipMul Q1 Q2)
  let alg := ipScale (2 * cmsyS) (ipSub (ipScale cmsyC2 sumQ) sumQQ)
  ipSub (ipScale 103 lp) (ipScale 50 alg)

/-- Exact real evaluation bridge for `pppMarginPoly`. -/
theorem evalIPoly4_pppMarginPoly (Q0 Q1 Q2 X Y Z : IPoly4)
    {t0 t1 t2 t3 x y z p0 p1 p2 : ℝ}
    (hX : evalIPoly4 X t0 t1 t2 t3 = 4000 * x)
    (hY : evalIPoly4 Y t0 t1 t2 t3 = 4000 * y)
    (hZ : evalIPoly4 Z t0 t1 t2 t3 = 4000 * z)
    (hQ0 : evalIPoly4 Q0 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p0)
    (hQ1 : evalIPoly4 Q1 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p1)
    (hQ2 : evalIPoly4 Q2 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p2) :
    evalIPoly4 (pppMarginPoly Q0 Q1 Q2 X Y Z) t0 t1 t2 t3 =
      (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true true x y z p0 p1 p2 -
          triAlgCost true true true p0 p1 p2) := by
  unfold pppMarginPoly cmsyS cmsyC2 cmsyAlpha triLPCost triAlgCost pivotEdgeLP pivotOppCost
  simp only [evalIPoly4_sub, evalIPoly4_add, evalIPoly4_scale, evalIPoly4_mul, evalIPoly4_const,
    hX, hY, hZ, hQ0, hQ1, hQ2, ↓reduceIte]
  norm_num; ring

/-- Polynomial builder for `MMH` (`z = b`) over `(U, V)` triangle `[(u0,v0),(u1,v1),(u2,v2)]`. -/
def pppMmhPoly (u0 v0 u1 v1 u2 v2 : ℤ) : IPoly4 :=
  let U := ipLin u0 u1 u2 0
  let V := ipLin v0 v1 v2 0
  let X := ipLin (cmsyAi + u0) (cmsyAi + u1) (cmsyAi + u2) 0
  let Y := ipLin (cmsyAi + v0) (cmsyAi + v1) (cmsyAi + v2) 0
  pppMarginPoly (ipMul U U) (ipMul V V) (ipConst cmsyC2) X Y (ipConst cmsyBi)

/-- Polynomial builder for `LMM` (`x = z - y`) over `(V, W)` triangle `[(v0,w0),(v1,w1),(v2,w2)]`. -/
def pppLmmPoly (v0 w0 v1 w1 v2 w2 : ℤ) : IPoly4 :=
  let V := ipLin v0 v1 v2 0
  let W := ipLin w0 w1 w2 0
  let X := ipSub W V
  let Y := ipLin (cmsyAi + v0) (cmsyAi + v1) (cmsyAi + v2) 0
  let Z := ipLin (cmsyAi + w0) (cmsyAi + w1) (cmsyAi + w2) 0
  pppMarginPoly (ipConst 0) (ipMul V V) (ipMul W W) X Y Z

/-- Polynomial builder for `MMM` over `(U, V, W)` tetrahedron with vertex `0 = (0, 0, 0)`. -/
def pppMmmPoly (u1 v1 w1 u2 v2 w2 u3 v3 w3 : ℤ) : IPoly4 :=
  let U := ipLin 0 u1 u2 u3
  let V := ipLin 0 v1 v2 v3
  let W := ipLin 0 w1 w2 w3
  let X := ipLin cmsyAi (cmsyAi + u1) (cmsyAi + u2) (cmsyAi + u3)
  let Y := ipLin cmsyAi (cmsyAi + v1) (cmsyAi + v2) (cmsyAi + v3)
  let Z := ipLin cmsyAi (cmsyAi + w1) (cmsyAi + w2) (cmsyAi + w3)
  pppMarginPoly (ipMul U U) (ipMul V V) (ipMul W W) X Y Z

/-- Universal homogeneous `(+, +, +)` degree-4 bridge for `MMH` (`z = b`, `p2 = 1`). -/

private def pppMmhNP (q0 q1 x y l : NP) : NP :=
  let c2 : ℕ := 1278 * 1278
  let l2 := npMul l l
  let c2l2 := npScale c2 l2
  let c2l4 := npMul c2l2 c2l2
  let lp :=
    npMerge
      (npScale c2 (npMul l (npMerge (npMul x (npSub c2l2 q1)) (npMul y (npSub c2l2 q0)))))
      (npScale 2038 (npSub c2l4 (npMul q0 q1)))
  let alg :=
    npScale 4000
      (npMerge
        (npMul c2l2 (npSub (npScale 2 c2l2) (npMerge q0 q1)))
        (npMerge (npMul q0 (npSub c2l2 q1)) (npMul (npSub c2l2 q0) q1)))
  npSub (npScale 103 lp) (npScale 50 alg)

private theorem pppMmhNP_correct (q0 q1 xP yP lP : NP) {t0 t1 t2 x y p0 p1 : ℝ}
    (hL : evalNP lP t0 t1 t2 0 = 1)
    (hX : evalNP xP t0 t1 t2 0 = 4000 * x)
    (hY : evalNP yP t0 t1 t2 0 = 4000 * y)
    (hQ0 : evalNP q0 t0 t1 t2 0 = (1278 * 1278 : ℝ) * p0)
    (hQ1 : evalNP q1 t0 t1 t2 0 = (1278 * 1278 : ℝ) * p1) :
    evalNP (pppMmhNP q0 q1 xP yP lP) t0 t1 t2 0 =
      (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true true x y cmsyB p0 p1 1 -
          triAlgCost true true true p0 p1 1) := by
  unfold pppMmhNP
  simp only [evalNP_sub, evalNP_scale, evalNP_merge, evalNP_mul, hL, hX, hY, hQ0, hQ1,
    Nat.cast_ofNat, Nat.cast_mul]
  unfold cmsyAlpha cmsyB triLPCost triAlgCost pivotEdgeLP pivotOppCost
  simp only [↓reduceIte]; ring

private def checkPppMmhNP (u0 u1 u2 v0 v1 v2 : ℕ) : Bool :=
  let l := npLin 1 1 1 0
  let x := npLin (760 + u0) (760 + u1) (760 + u2) 0
  let y := npLin (760 + v0) (760 + v1) (760 + v2) 0
  let q0 := let u := npLin u0 u1 u2 0; npMul u u
  let q1 := let v := npLin v0 v1 v2 0; npMul v v
  npAllNonneg (pppMmhNP q0 q1 x y l)

private theorem ppp_mmh_of_np (u0 u1 u2 v0 v1 v2 : ℕ)
    (hcert : checkPppMmhNP u0 u1 u2 v0 v1 v2 = true)
    {t0 t1 t2 x y : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hU : 4000 * x - 760 = (u0 : ℝ) * t0 + (u1 : ℝ) * t1 + (u2 : ℝ) * t2)
    (hV : 4000 * y - 760 = (v0 : ℝ) * t0 + (v1 : ℝ) * t1 + (v2 : ℝ) * t2) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true true x y cmsyB
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 := by
  dsimp only [checkPppMmhNP] at hcert
  let l := npLin 1 1 1 0
  let xP := npLin (760 + u0) (760 + u1) (760 + u2) 0
  let yP := npLin (760 + v0) (760 + v1) (760 + v2) 0
  let q0 := let u := npLin u0 u1 u2 0; npMul u u
  let q1 := let v := npLin v0 v1 v2 0; npMul v v
  have hL : evalNP l t0 t1 t2 0 = 1 := by dsimp only [l]; rw [evalNP_lin]; push_cast; linarith
  have hXP : evalNP xP t0 t1 t2 0 = 4000 * x := by
    dsimp only [xP]; rw [evalNP_lin]; push_cast; linarith
  have hYP : evalNP yP t0 t1 t2 0 = 4000 * y := by
    dsimp only [yP]; rw [evalNP_lin]; push_cast; linarith
  have hQ0 : evalNP q0 t0 t1 t2 0 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q0]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]; push_cast; simp only [zero_mul]; rw [← hU]; ring
  have hQ1 : evalNP q1 t0 t1 t2 0 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q1]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]; push_cast; simp only [zero_mul]; rw [← hV]; ring
  have hpos := evalNP_nonneg _ hcert h0 h1 h2 (le_refl 0)
  rw [pppMmhNP_correct q0 q1 xP yP l hL hXP hYP hQ0 hQ1] at hpos
  have hsc : (0 : ℝ) < 50 * 4000 * (1278 * 1278) ^ 2 := by norm_num
  linarith [nonneg_of_mul_nonneg_right hpos hsc]

private def pppNP (q0 q1 q2 x y z l : NP) : NP :=
  let c2 : ℕ := 1278 * 1278
  let l2 := npMul l l
  let c2l2 := npScale c2 l2
  let c2l4 := npMul c2l2 c2l2
  let lp :=
    npSub
      (npMul (npMerge (npMerge x y) z) c2l4)
      (npMerge (npMerge (npMul x (npMul q1 q2)) (npMul y (npMul q0 q2))) (npMul z (npMul q0 q1)))
  let sumQ := npMerge (npMerge q0 q1) q2
  let sumQQ := npMerge (npMerge (npMul q0 q1) (npMul q0 q2)) (npMul q1 q2)
  let alg := npMul (npScale (2 * 4000) l) (npSub (npMul c2l2 sumQ) sumQQ)
  npSub (npScale 103 lp) (npScale 50 alg)

private theorem pppNP_correct (q0 q1 q2 xP yP zP lP : NP) {t0 t1 t2 t3 x y z p0 p1 p2 : ℝ}
    (hL : evalNP lP t0 t1 t2 t3 = 1)
    (hX : evalNP xP t0 t1 t2 t3 = 4000 * x)
    (hY : evalNP yP t0 t1 t2 t3 = 4000 * y)
    (hZ : evalNP zP t0 t1 t2 t3 = 4000 * z)
    (hQ0 : evalNP q0 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p0)
    (hQ1 : evalNP q1 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p1)
    (hQ2 : evalNP q2 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * p2) :
    evalNP (pppNP q0 q1 q2 xP yP zP lP) t0 t1 t2 t3 =
      (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true true x y z p0 p1 p2 -
          triAlgCost true true true p0 p1 p2) := by
  unfold pppNP
  simp only [evalNP_sub, evalNP_scale, evalNP_merge, evalNP_mul, hL, hX, hY, hZ, hQ0, hQ1, hQ2,
    Nat.cast_ofNat, Nat.cast_mul]
  unfold cmsyAlpha triLPCost triAlgCost pivotEdgeLP pivotOppCost
  simp only [↓reduceIte]; ring

private def checkPppLmmNP (v0 v1 v2 w0 w1 w2 : ℕ) : Bool :=
  let l := npLin 1 1 1 0
  let y := npLin (760 + v0) (760 + v1) (760 + v2) 0
  let z := npLin (760 + w0) (760 + w1) (760 + w2) 0
  let q1 := let v := npLin v0 v1 v2 0; npMul v v
  let q2 := let w := npLin w0 w1 w2 0; npMul w w
  npAllNonneg (pppNP .nil q1 q2 (npSub z y) y z l)

private theorem ppp_lmm_of_np (v0 v1 v2 w0 w1 w2 : ℕ)
    (hcert : checkPppLmmNP v0 v1 v2 w0 w1 w2 = true)
    {t0 t1 t2 y z : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = (v0 : ℝ) * t0 + (v1 : ℝ) * t1 + (v2 : ℝ) * t2)
    (hW : 4000 * z - 760 = (w0 : ℝ) * t0 + (w1 : ℝ) * t1 + (w2 : ℝ) * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) := by
  dsimp only [checkPppLmmNP] at hcert
  let l := npLin 1 1 1 0
  let yP := npLin (760 + v0) (760 + v1) (760 + v2) 0
  let zP := npLin (760 + w0) (760 + w1) (760 + w2) 0
  let q1 := let v := npLin v0 v1 v2 0; npMul v v
  let q2 := let w := npLin w0 w1 w2 0; npMul w w
  have hL : evalNP l t0 t1 t2 0 = 1 := by dsimp only [l]; rw [evalNP_lin]; push_cast; linarith
  have hYP : evalNP yP t0 t1 t2 0 = 4000 * y := by
    dsimp only [yP]; rw [evalNP_lin]; push_cast; linarith
  have hZP : evalNP zP t0 t1 t2 0 = 4000 * z := by
    dsimp only [zP]; rw [evalNP_lin]; push_cast; linarith
  have hXP : evalNP (npSub zP yP) t0 t1 t2 0 = 4000 * (z - y) := by
    rw [evalNP_sub, hZP, hYP]; ring
  have hQ0 : evalNP .nil t0 t1 t2 0 = (1278 * 1278 : ℝ) * 0 := by simp [evalNP]
  have hQ1 : evalNP q1 t0 t1 t2 0 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q1]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]; push_cast; simp only [zero_mul]; rw [← hV]; ring
  have hQ2 : evalNP q2 t0 t1 t2 0 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q2]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]; push_cast; simp only [zero_mul]; rw [← hW]; ring
  have hpos := evalNP_nonneg _ hcert h0 h1 h2 (le_refl 0)
  rw [pppNP_correct .nil q1 q2 (npSub zP yP) yP zP l hL hXP hYP hZP hQ0 hQ1 hQ2] at hpos
  have hsc : (0 : ℝ) < 50 * 4000 * (1278 * 1278) ^ 2 := by norm_num
  linarith [nonneg_of_mul_nonneg_right hpos hsc]

private def checkPppMmmNP (u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℕ) : Bool :=
  let l := npLin 1 1 1 1
  let x := npLin 760 (760 + u1) (760 + u2) (760 + u3)
  let y := npLin 760 (760 + v1) (760 + v2) (760 + v3)
  let z := npLin 760 (760 + w1) (760 + w2) (760 + w3)
  let q0 := let u := npLin 0 u1 u2 u3; npMul u u
  let q1 := let v := npLin 0 v1 v2 v3; npMul v v
  let q2 := let w := npLin 0 w1 w2 w3; npMul w w
  npAllNonneg (pppNP q0 q1 q2 x y z l)

private theorem ppp_mmm_of_np (u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℕ)
    (hcert : checkPppMmmNP u1 u2 u3 v1 v2 v3 w1 w2 w3 = true)
    {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = (u1 : ℝ) * t1 + (u2 : ℝ) * t2 + (u3 : ℝ) * t3)
    (hV : 4000 * y - 760 = (v1 : ℝ) * t1 + (v2 : ℝ) * t2 + (v3 : ℝ) * t3)
    (hW : 4000 * z - 760 = (w1 : ℝ) * t1 + (w2 : ℝ) * t2 + (w3 : ℝ) * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) := by
  dsimp only [checkPppMmmNP] at hcert
  let l := npLin 1 1 1 1
  let xP := npLin 760 (760 + u1) (760 + u2) (760 + u3)
  let yP := npLin 760 (760 + v1) (760 + v2) (760 + v3)
  let zP := npLin 760 (760 + w1) (760 + w2) (760 + w3)
  let q0 := let u := npLin 0 u1 u2 u3; npMul u u
  let q1 := let v := npLin 0 v1 v2 v3; npMul v v
  let q2 := let w := npLin 0 w1 w2 w3; npMul w w
  have hL : evalNP l t0 t1 t2 t3 = 1 := by dsimp only [l]; rw [evalNP_lin]; push_cast; linarith
  have hXP : evalNP xP t0 t1 t2 t3 = 4000 * x := by
    dsimp only [xP]; rw [evalNP_lin]; push_cast; linarith
  have hYP : evalNP yP t0 t1 t2 t3 = 4000 * y := by
    dsimp only [yP]; rw [evalNP_lin]; push_cast; linarith
  have hZP : evalNP zP t0 t1 t2 t3 = 4000 * z := by
    dsimp only [zP]; rw [evalNP_lin]; push_cast; linarith
  have hQ0 : evalNP q0 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q0]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]
    push_cast; simp only [zero_mul, zero_add]; rw [← hU]; ring
  have hQ1 : evalNP q1 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q1]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]
    push_cast; simp only [zero_mul, zero_add]; rw [← hV]; ring
  have hQ2 : evalNP q2 t0 t1 t2 t3 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [q2]; rw [evalNP_mul, evalNP_lin, cmsy_sq_scale]
    push_cast; simp only [zero_mul, zero_add]; rw [← hW]; ring
  have hpos := evalNP_nonneg _ hcert h0 h1 h2 h3
  rw [pppNP_correct q0 q1 q2 xP yP zP l hL hXP hYP hZP hQ0 hQ1 hQ2] at hpos
  have hsc : (0 : ℝ) < 50 * 4000 * (1278 * 1278) ^ 2 := by norm_num
  linarith [nonneg_of_mul_nonneg_right hpos hsc]


private theorem ppp_mmh_cert_01 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hU : 4000 * x - 760 = 0 * t0 + 259 * t1 + 1278 * t2)
    (hV : 4000 * y - 760 = 518 * t0 + 259 * t1 + 1278 * t2) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true true x y cmsyB
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 :=
  ppp_mmh_of_np 0 259 1278 518 259 1278 (by decide) h0 h1 h2 hsum
    (by simpa using hU) (by simpa using hV)

private theorem ppp_mmh_cert_02 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hU : 4000 * x - 760 = 0 * t0 + 1278 * t1 + 0 * t2)
    (hV : 4000 * y - 760 = 518 * t0 + 1278 * t1 + 1278 * t2) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true true x y cmsyB
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 :=
  ppp_mmh_of_np 0 1278 0 518 1278 1278 (by decide) h0 h1 h2 hsum
    (by simpa using hU) (by simpa using hV)

private theorem ppp_lmm_cert_01 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 0 * t0 + 518 * t1 + 0 * t2)
    (hW : 4000 * z - 760 = 0 * t0 + 1278 * t1 + 760 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_lmm_of_np 0 518 0 0 1278 760 (by decide) h0 h1 h2 hsum
    (by simpa using hV) (by simpa using hW)

private theorem ppp_lmm_cert_02 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 0 * t0 + 852 * t1 + 518 * t2)
    (hW : 4000 * z - 760 = 0 * t0 + 852 * t1 + 1278 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_lmm_of_np 0 852 518 0 852 1278 (by decide) h0 h1 h2 hsum
    (by simpa using hV) (by simpa using hW)

private theorem ppp_lmm_cert_03 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 518 * t0 + 852 * t1 + 852 * t2)
    (hW : 4000 * z - 760 = 1278 * t0 + 852 * t1 + 1278 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_lmm_of_np 518 852 852 1278 852 1278 (by decide) h0 h1 h2 hsum
    (by simpa using hV) (by simpa using hW)

private theorem ppp_lmm_cert_04 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 852 * t0 + 1278 * t1 + 852 * t2)
    (hW : 4000 * z - 760 = 852 * t0 + 1278 * t1 + 1278 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_lmm_of_np 852 1278 852 852 1278 1278 (by decide) h0 h1 h2 hsum
    (by simpa using hV) (by simpa using hW)

private theorem ppp_mmm_cert_01 {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = 0 * t1 + 259 * t2 + 0 * t3)
    (hV : 4000 * y - 760 = 0 * t1 + 259 * t2 + 518 * t3)
    (hW : 4000 * z - 760 = 760 * t1 + 1278 * t2 + 1278 * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_mmm_of_np 0 259 0 0 259 518 760 1278 1278 (by decide) h0 h1 h2 h3 hsum
    (by simpa using hU) (by simpa using hV) (by simpa using hW)

private theorem ppp_mmm_cert_02 {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = 0 * t1 + 1278 * t2 + 0 * t3)
    (hV : 4000 * y - 760 = 518 * t1 + 1278 * t2 + 1278 * t3)
    (hW : 4000 * z - 760 = 1278 * t1 + 1278 * t2 + 1278 * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_mmm_of_np 0 1278 0 518 1278 1278 1278 1278 1278 (by decide) h0 h1 h2 h3 hsum
    (by simpa using hU) (by simpa using hV) (by simpa using hW)

private theorem ppp_mmm_cert_03 {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = 0 * t1 + 259 * t2 + 1278 * t3)
    (hV : 4000 * y - 760 = 518 * t1 + 259 * t2 + 1278 * t3)
    (hW : 4000 * z - 760 = 1278 * t1 + 1278 * t2 + 1278 * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) :=
  ppp_mmm_of_np 0 259 1278 518 259 1278 1278 1278 1278 (by decide) h0 h1 h2 h3 hsum
    (by simpa using hU) (by simpa using hV) (by simpa using hW)


private theorem cmsy15_tri_ppp_lmm {a b c : ℝ} (haA : a < cmsyA) (hbA : cmsyA ≤ b) (hbc : b ≤ c)
    (hcB : c ≤ cmsyB) (htri : c ≤ a + b) :
    triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
      cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
  have hfa := cmsyFPlus_eq_zero haA
  have hfb := cmsyFPlus_eq_sq hbA (le_trans hbc hcB)
  have hfc := cmsyFPlus_eq_sq (le_trans hbA hbc) hcB
  rw [hfa, hfb, hfc]
  have hmono : triLPCost true true true (c - b) b c 0
      (((b - cmsyA) / cmsyC) ^ 2) (((c - cmsyA) / cmsyC) ^ 2) ≤
      triLPCost true true true a b c 0
      (((b - cmsyA) / cmsyC) ^ 2) (((c - cmsyA) / cmsyC) ^ 2) := by
    unfold triLPCost pivotEdgeLP; simp only [↓reduceIte]
    have hb' := cmsyFPlus_mem b; have hc' := cmsyFPlus_mem c
    rw [hfb] at hb'; rw [hfc] at hc'
    have h1 : 0 ≤ 1 - ((b - cmsyA) / cmsyC) ^ 2 * ((c - cmsyA) / cmsyC) ^ 2 :=
      sub_nonneg.mpr (real_mul_le_one hb'.1 hb'.2 hc'.2)
    have hmul : (c - b) * (1 - ((b - cmsyA) / cmsyC) ^ 2 * ((c - cmsyA) / cmsyC) ^ 2) ≤
        a * (1 - ((b - cmsyA) / cmsyC) ^ 2 * ((c - cmsyA) / cmsyC) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h1
    linarith
  suffices hred : triAlgCost true true true 0 (((b - cmsyA) / cmsyC) ^ 2)
      (((c - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (c - b) b c 0
        (((b - cmsyA) / cmsyC) ^ 2) (((c - cmsyA) / cmsyC) ^ 2) by
    unfold cmsyAlpha at hred ⊢; linarith
  set V := 4000 * b - 760; set W := 4000 * c - 760
  have hV0 : 0 ≤ V := by unfold cmsyA at hbA; linarith
  have hVW : V ≤ W := by linarith
  have hW1 : W ≤ 1278 := by unfold cmsyB at hcB; linarith
  have hWV : W - V ≤ 760 := by unfold cmsyA at haA; linarith
  by_cases c1 : 1278 * V ≤ 518 * W
  · exact ppp_lmm_cert_01
      (t0 := (518 * V - 518 * W + 393680) / 393680)
      (t1 := (760 * V) / 393680)
      (t2 := (518 * W - 1278 * V) / 393680)
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
      (by dsimp [V]; ring) (by dsimp [W]; ring)
  · by_cases c2 : 426 * V + 334 * W ≤ 647520
    · exact ppp_lmm_cert_02
        (t0 := (647520 - 426 * V - 334 * W) / 647520)
        (t1 := (1278 * V - 518 * W) / 647520)
        (t2 := (852 * W - 852 * V) / 647520)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
        (by dsimp [V]; ring) (by dsimp [W]; ring)
    · by_cases c3 : V ≤ 852
      · exact ppp_lmm_cert_03
          (t0 := (362952 - 426 * V) / 142284)
          (t1 := (426852 - 334 * W) / 142284)
          (t2 := (426 * V + 334 * W - 647520) / 142284)
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
          (by dsimp [V]; ring) (by dsimp [W]; ring)
      · exact ppp_lmm_cert_04
          (t0 := (544428 - 426 * W) / 181476)
          (t1 := (426 * V - 362952) / 181476)
          (t2 := (426 * W - 426 * V) / 181476)
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
          (by dsimp [V]; ring) (by dsimp [W]; ring)

private theorem cmsy15_tri_ppp_mmh {a b c : ℝ} (haA : cmsyA ≤ a) (hab : a ≤ b) (hbB : b ≤ cmsyB)
    (hcB : cmsyB < c) (htri : c ≤ a + b) :
    triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
      cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
  have hfa := cmsyFPlus_eq_sq haA (le_trans hab hbB)
  have hfb := cmsyFPlus_eq_sq (le_trans haA hab) hbB
  have hfc := cmsyFPlus_eq_one (le_trans (le_trans haA hab) (le_trans (le_of_le_of_eq hbB rfl) (le_of_lt hcB))) hcB
  rw [hfa, hfb, hfc]
  have hmono : triLPCost true true true a b cmsyB
      (((a - cmsyA) / cmsyC) ^ 2) (((b - cmsyA) / cmsyC) ^ 2) 1 ≤
      triLPCost true true true a b c
      (((a - cmsyA) / cmsyC) ^ 2) (((b - cmsyA) / cmsyC) ^ 2) 1 := by
    unfold triLPCost pivotEdgeLP; simp only [↓reduceIte]
    have ha' := cmsyFPlus_mem a; have hb' := cmsyFPlus_mem b
    rw [hfa] at ha'; rw [hfb] at hb'
    have h1 : 0 ≤ 1 - ((a - cmsyA) / cmsyC) ^ 2 * ((b - cmsyA) / cmsyC) ^ 2 :=
      sub_nonneg.mpr (real_mul_le_one ha'.1 ha'.2 hb'.2)
    have hmul : cmsyB * (1 - ((a - cmsyA) / cmsyC) ^ 2 * ((b - cmsyA) / cmsyC) ^ 2) ≤
        c * (1 - ((a - cmsyA) / cmsyC) ^ 2 * ((b - cmsyA) / cmsyC) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_of_lt hcB) h1
    linarith
  suffices hred : triAlgCost true true true (((a - cmsyA) / cmsyC) ^ 2)
      (((b - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true true a b cmsyB
        (((a - cmsyA) / cmsyC) ^ 2) (((b - cmsyA) / cmsyC) ^ 2) 1 by
    unfold cmsyAlpha at hred ⊢; linarith
  set U := 4000 * a - 760; set V := 4000 * b - 760
  have hU0 : 0 ≤ U := by unfold cmsyA at haA; linarith
  have hUV : U ≤ V := by linarith
  have hV1 : V ≤ 1278 := by unfold cmsyB at hbB; linarith
  have hUVsum : 518 ≤ U + V := by unfold cmsyB at hcB; linarith
  by_cases hsp : 1278 * V - 760 * U ≤ 662004
  · exact ppp_mmh_cert_01
      (t0 := (1019 * V - 1019 * U) / 527842)
      (t1 := (760 * U - 1278 * V + 662004) / 527842)
      (t2 := (259 * U + 259 * V - 134162) / 527842)
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
      (by dsimp [U]; ring) (by dsimp [V]; ring)
  · exact ppp_mmh_cert_02
      (t0 := (1633284 - 1278 * V) / 971280)
      (t1 := (760 * U) / 971280)
      (t2 := (1278 * V - 760 * U - 662004) / 971280)
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num)) (bary3_sum (by norm_num) (by linarith))
      (by dsimp [U]; ring) (by dsimp [V]; ring)

private theorem cmsy15_tri_ppp_mmm {a b c : ℝ} (haA : cmsyA ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcB : c ≤ cmsyB) (htri : c ≤ a + b) :
    triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
      cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
  have hbB := le_trans hbc hcB
  have haB := le_trans hab hbB
  have hbA := le_trans haA hab
  have hcA := le_trans hbA hbc
  rw [cmsyFPlus_eq_sq haA haB, cmsyFPlus_eq_sq hbA hbB, cmsyFPlus_eq_sq hcA hcB]
  set U := 4000 * a - 760; set V := 4000 * b - 760; set W := 4000 * c - 760
  have hU0 : 0 ≤ U := by unfold cmsyA at haA; linarith
  have hUV : U ≤ V := by linarith
  have hVW : V ≤ W := by linarith
  have hW1 : W ≤ 1278 := by unfold cmsyB at hcB; linarith
  have htr : W ≤ U + V + 760 := by linarith
  by_cases h1 : 639 * (U + V) ≤ 259 * W
  · exact ppp_mmm_cert_01
      (t0 := (196840 + 259 * U + 259 * V - 259 * W) / 196840)
      (t1 := (259 * W - 639 * U - 639 * V) / 196840)
      (t2 := (760 * U) / 196840)
      (t3 := (380 * V - 380 * U) / 196840)
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
      (bary4_sum (by norm_num) (by linarith))
      (by dsimp [U]; ring) (by dsimp [V]; ring) (by dsimp [W]; ring)
  · by_cases h2 : 259 * W ≤ 639 * V - 380 * U
    · exact ppp_mmm_cert_02
        (t0 := (485640 - 380 * W) / 485640)
        (t1 := (639 * W - 639 * V) / 485640)
        (t2 := (380 * U) / 485640)
        (t3 := (639 * V - 380 * U - 259 * W) / 485640)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (bary4_sum (by norm_num) (by linarith))
        (by dsimp [U]; ring) (by dsimp [V]; ring) (by dsimp [W]; ring)
    · exact ppp_mmm_cert_03
        (t0 := (337291038 - 263921 * W) / 337291038)
        (t1 := (651141 * V - 651141 * U) / 337291038)
        (t2 := (485640 * U - 816642 * V + 331002 * W) / 337291038)
        (t3 := (165501 * U + 165501 * V - 67081 * W) / 337291038)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
        (bary4_sum (by norm_num) (by linarith))
        (by dsimp [U]; ring) (by dsimp [V]; ring) (by dsimp [W]; ring)

private theorem cmsy15_tri_ppp_ord (a b c : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (_hc1 : c ≤ 1) (htri : c ≤ a + b) :
    triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
      cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
  by_cases haA : a < cmsyA
  · have hfa := cmsyFPlus_eq_zero haA
    by_cases hbA : b < cmsyA
    · have hfb := cmsyFPlus_eq_zero hbA
      by_cases hcA : c < cmsyA
      · have hfc := cmsyFPlus_eq_zero hcA
        unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
        rw [hfa, hfb, hfc]; simp only [↓reduceIte]; linarith
      · push Not at hcA
        by_cases hcB : cmsyB < c
        · unfold cmsyA at haA hbA; unfold cmsyB at hcB; linarith
        · unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
          rw [hfa, hfb]; simp only [↓reduceIte]
          have hfc := cmsyFPlus_le_invB_mul (by linarith : 0 ≤ c)
          linarith
    · push Not at hbA
      by_cases hbB : cmsyB < b
      · have hfb := cmsyFPlus_eq_one hbA hbB
        have hfc := cmsyFPlus_eq_one (le_trans hbA hbc) (lt_of_lt_of_le hbB hbc)
        unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
        rw [hfa, hfb, hfc]; unfold cmsyB at hbB; simp only [↓reduceIte]; linarith
      · push Not at hbB
        have hfb := cmsyFPlus_eq_sq hbA hbB
        by_cases hcB : cmsyB < c
        · have hfc := cmsyFPlus_eq_one (le_trans hbA hbc) hcB
          unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
          rw [hfa, hfb, hfc]; simp only [↓reduceIte]
          set u := (b - cmsyA) / cmsyC
          have hu0 : 0 ≤ u := by dsimp [u]; unfold cmsyA at hbA; unfold cmsyA cmsyC; linarith
          have hu1 : u ≤ 1 := by dsimp [u]; unfold cmsyB at hbB; unfold cmsyA cmsyC; linarith
          have h1u2 : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr (by rw [sq]; exact real_mul_le_one hu0 hu1 hu1)
          have hlp_ge : (cmsyB - b) * (1 - u ^ 2) + b + cmsyB ≤ a * (1 - u ^ 2) + b + c := by
            have hba : cmsyB - b ≤ a := by unfold cmsyB at hcB ⊢; linarith
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hba h1u2) (le_refl b))
              (le_of_lt hcB)
          have hcub : (cmsyB - b) * (1 - u ^ 2) + b + cmsyB =
              cmsyA + cmsyB + cmsyC * (23 / 27 + (u - 2 / 3) ^ 2 * (u + 1 / 3)) := by
            have hb_eq : b = cmsyA + cmsyC * u := by dsimp [u]; unfold cmsyC; ring
            have hcb_eq : cmsyB - cmsyA = cmsyC := by unfold cmsyA cmsyB cmsyC; norm_num
            rw [hb_eq]
            have : cmsyB - (cmsyA + cmsyC * u) = cmsyC * (1 - u) := by linarith
            rw [this]; ring
          have hsq : 0 ≤ (u - 2 / 3) ^ 2 * (u + 1 / 3) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          unfold cmsyA cmsyB cmsyC at hcub
          unfold cmsyB at hlp_ge
          linarith
        · push Not at hcB
          exact cmsy15_tri_ppp_lmm haA hbA hbc hcB htri
  · push Not at haA
    by_cases haB : cmsyB < a
    · have hfa := cmsyFPlus_eq_one haA haB
      have hfb := cmsyFPlus_eq_one (le_trans haA hab) (lt_of_lt_of_le haB hab)
      have hfc := cmsyFPlus_eq_one (le_trans haA (le_trans hab hbc))
        (lt_of_lt_of_le haB (le_trans hab hbc))
      unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
      rw [hfa, hfb, hfc]; simp only [↓reduceIte]; linarith
    · push Not at haB
      by_cases hbB : cmsyB < b
      · have hfb := cmsyFPlus_eq_one (le_trans haA hab) hbB
        have hfc := cmsyFPlus_eq_one (le_trans haA (le_trans hab hbc))
          (lt_of_lt_of_le hbB hbc)
        unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
        rw [hfb, hfc]; simp only [↓reduceIte]
        have h1a : 0 ≤ 1 - cmsyFPlus a := sub_nonneg.mpr (cmsyFPlus_mem a).2
        have hbc_ge : (2 * (5095 / 10000 : ℝ)) * (1 - cmsyFPlus a) ≤ (b + c) * (1 - cmsyFPlus a) :=
          mul_le_mul_of_nonneg_right (by unfold cmsyB at hbB; linarith) h1a
        linarith
      · push Not at hbB
        by_cases hcB : cmsyB < c
        · exact cmsy15_tri_ppp_mmh haA hab hbB hcB htri
        · push Not at hcB
          exact cmsy15_tri_ppp_mmm haA hab hbc hcB htri

/-- **`CMSY '15` `(+, +, +)` Triangle Bound (`cmsy15_tri_ppp`):**
For every metric triple `(x, y, z) ∈ [0, 1]³`,
`triAlgCost true true true (f^+(x)) (f^+(y)) (f^+(z)) ≤ (103/50) * triLPCost ...`. -/
theorem cmsy15_tri_ppp {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (htx : x ≤ y + z) (hty : y ≤ x + z) (htz : z ≤ x + y) :
    triAlgCost true true true (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep true z) ≤
      cmsyAlpha * triLPCost true true true x y z
        (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep true z) := by
  simp only [cmsyRule, ↓reduceIte]
  have hswap01 : ∀ {a b c : ℝ},
      triAlgCost true true true (cmsyFPlus b) (cmsyFPlus a) (cmsyFPlus c) ≤
        cmsyAlpha * triLPCost true true true b a c (cmsyFPlus b) (cmsyFPlus a) (cmsyFPlus c) →
      triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
        cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
    intro a b c h
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  have hswap12 : ∀ {a b c : ℝ},
      triAlgCost true true true (cmsyFPlus a) (cmsyFPlus c) (cmsyFPlus b) ≤
        cmsyAlpha * triLPCost true true true a c b (cmsyFPlus a) (cmsyFPlus c) (cmsyFPlus b) →
      triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
        cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
    intro a b c h
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  have hle_bc : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → a ≤ c → b ≤ 1 → c ≤ 1 →
      a ≤ b + c → b ≤ a + c → c ≤ a + b →
      triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
        cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
    intro a b c ha0 hab hac hb1 hc1 _ hty' htz'
    rcases le_total b c with hbc | hcb
    · exact cmsy15_tri_ppp_ord a b c ha0 hab hbc hc1 htz'
    · exact hswap12 (cmsy15_tri_ppp_ord a c b ha0 hac hcb hb1 hty')
  rcases le_total x y with hxy | hyx
  · rcases le_total x z with hxz | hzx
    · exact hle_bc x y z hx0 hxy hxz hy1 hz1 htx hty htz
    · exact hswap12 (hswap01 (hle_bc z x y hz0 hzx (le_trans hzx hxy) hx1 hy1
        (by linarith) (by linarith) (by linarith)))
  · rcases le_total y z with hyz | hzy
    · exact hswap01 (hle_bc y x z hy0 hyx hyz hx1 hz1 hty htx (by linarith))
    · exact hswap01 (hswap12 (hswap01 (hle_bc z y x hz0 hzy (le_trans hzy hyx) hy1 hx1
        (by linarith) (by linarith) (by linarith))))
/-- **Master `CMSY '15` Triangle Charge Bound (`cmsy15_triangle_charge_bound`):**
For ALL `8` ordered sign patterns `(s0, s1, s2)` and ALL metric triples `(t0, t1, t2) ∈ [0, 1]³`,
`triAlgCost ≤ (206 / 100) * triLPCost`. -/
theorem cmsy15_triangle_charge_bound (s0 s1 s2 : Bool) (t0 t1 t2 : ℝ)
    (h0l : 0 ≤ t0) (h0u : t0 ≤ 1) (h1l : 0 ≤ t1) (h1u : t1 ≤ 1) (h2l : 0 ≤ t2) (h2u : t2 ≤ 1)
    (ht0 : t0 ≤ t1 + t2) (ht1 : t1 ≤ t0 + t2) (ht2 : t2 ≤ t0 + t1) :
    triAlgCost s0 s1 s2 (cmsyRule.sep s0 t0) (cmsyRule.sep s1 t1) (cmsyRule.sep s2 t2) ≤
      cmsyAlpha * triLPCost s0 s1 s2 t0 t1 t2
        (cmsyRule.sep s0 t0) (cmsyRule.sep s1 t1) (cmsyRule.sep s2 t2) := by
  cases s0 <;> cases s1 <;> cases s2
  · exact cmsy15_tri_mmm h0l h0u h1l h1u h2l h2u
  · have h := cmsy15_tri_pmm h2l h0l h0u h1l h1u
    unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
  · have h := cmsy15_tri_pmm h1l h0l h0u h2l h2u
    unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
  · have h := cmsy15_tri_ppm h1l h1u h2l h2u h0l h0u (by linarith) (by linarith) (by linarith)
    unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
  · exact cmsy15_tri_pmm h0l h1l h1u h2l h2u
  · have h := cmsy15_tri_ppm h0l h0u h2l h2u h1l h1u (by linarith) (by linarith) (by linarith)
    unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
  · exact cmsy15_tri_ppm h0l h0u h1l h1u h2l h2u ht0 ht1 ht2
  · exact cmsy15_tri_ppp h0l h0u h1l h1u h2l h2u ht0 ht1 ht2

/-- **`CMSY '15` Global `< 2.06`-Approximation Theorem (`cmsy15_lp_pivot_206_approx`):**
For every complete `{+, -}` signed graph `G` and every feasible pairwise triangle-LP solution `x`,
the sign-dependent piecewise-quadratic LP-pivot algorithm satisfies
**`lpPivotExp G cmsyRule x Finset.univ ≤ (206 / 100) * pairwiseLPVal G x`**! -/
theorem cmsy15_lp_pivot_206_approx {n : ℕ} (G : SignedCompleteGraph n)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) :
    lpPivotExp G cmsyRule x Finset.univ ≤ (206 / 100 : ℝ) * pairwiseLPVal G x := by
  have h := lpPivotExp_le_alpha_mul_lp G cmsyRule (by unfold cmsyAlpha; norm_num)
    cmsy15_2vtx_bound cmsy15_triangle_charge_bound hx Finset.univ
  have ha : cmsyAlpha = (206 / 100 : ℝ) := by unfold cmsyAlpha; norm_num
  rwa [ha] at h

/-- **Certified Exact Rational Witnesses (`witness_cmsy15_206_bounds`):**
1. `(+, +, -)` at `(1/2, 1/2, 1)`: exact triangle charge ratio **`840563 / 408321 < 206 / 100`**
   (strictly below `2.06`, beating `ACN '08`'s `5/2` bottleneck at the exact same triple!);
2. `(+, +, +)` at `(11/100, 4/10, 1019/2000)`: exact ratio **`181476000 / 88195391 < 206 / 100`**;
3. `2`-vertex at `b = 5095/10000`: exact ratio **`2000 / 1019 < 206 / 100`**. -/
theorem witness_cmsy15_206_bounds :
    (triAlgCost true true false (cmsyRule.sep true (1 / 2)) (cmsyRule.sep true (1 / 2)) 1 /
      triLPCost true true false (1 / 2) (1 / 2) 1
        (cmsyRule.sep true (1 / 2)) (cmsyRule.sep true (1 / 2)) 1 = (840563 / 408321 : ℝ)) ∧
    ((840563 / 408321 : ℝ) < 206 / 100) ∧
    (triAlgCost true true true (cmsyRule.sep true (11 / 100)) (cmsyRule.sep true (4 / 10))
        (cmsyRule.sep true (1019 / 2000)) /
      triLPCost true true true (11 / 100) (4 / 10) (1019 / 2000)
        (cmsyRule.sep true (11 / 100)) (cmsyRule.sep true (4 / 10))
        (cmsyRule.sep true (1019 / 2000)) = (181476000 / 88195391 : ℝ)) ∧
    ((181476000 / 88195391 : ℝ) < 206 / 100) ∧
    (pivotEdgeAlg true (cmsyRule.sep true cmsyB) / pivotEdgeLP true cmsyB = (2000 / 1019 : ℝ)) ∧
    ((2000 / 1019 : ℝ) < 206 / 100) := by
  have hf1 : cmsyFPlus (1 / 2) = 384400 / 408321 := by
    unfold cmsyFPlus cmsyA cmsyB cmsyC; norm_num
  have hf2 : cmsyFPlus (11 / 100) = 0 := by unfold cmsyFPlus cmsyA; norm_num
  have hf3 : cmsyFPlus (4 / 10) = 4900 / 11342.25 := by
    unfold cmsyFPlus cmsyA cmsyB cmsyC; norm_num
  have hf4 : cmsyFPlus (1019 / 2000) = 1 := by
    unfold cmsyFPlus cmsyA cmsyB cmsyC; norm_num
  have hfb : cmsyFPlus cmsyB = 1 := by unfold cmsyFPlus cmsyA cmsyB cmsyC; norm_num
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyRule
    simp only [↓reduceIte, Bool.false_eq_true, hf1]; norm_num
  · unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyRule
    simp only [↓reduceIte, hf2, hf3, hf4]; norm_num
  · unfold pivotEdgeAlg pivotEdgeLP cmsyRule
    simp only [↓reduceIte, hfb]; unfold cmsyB; norm_num

/-! ## Section 3: Complete `k`-Partite Signed Graphs & `CMSY '15` `3`-Approximation -/

/-- Three-way edge type in a complete `k`-partite signed graph: `+`, `-`, or `0` (intra-part,
missing edge with zero objective cost). -/
inductive EdgeSign3
  | plus
  | minus
  | zero
  deriving DecidableEq, Repr

/-- A complete `k`-partite signed graph on `Fin n`: vertices are partitioned into `k` parts via
`part : Fin n → Fin k`; pairs in distinct parts carry a symmetric `+`/`-` label, while pairs in
the same part carry no edge (`EdgeSign3.zero`). -/
structure CompleteKPartiteGraph (n k : ℕ) where
  -- Part assignment `Fin n → Fin k`.
  part : Fin n → Fin k
  -- Symmetric `+`-edge predicate (only active across distinct parts).
  plus : Fin n → Fin n → Bool
  -- Symmetry of `plus`.
  plus_symm : ∀ u v : Fin n, plus u v = plus v u
  -- Zero diagonal (`plus u u = false`).
  plus_irrefl : ∀ u : Fin n, plus u u = false

/-- Edge sign of unordered pair `{u, v}` in a complete `k`-partite graph `G`. -/
def CompleteKPartiteGraph.edgeSign {n k : ℕ} (G : CompleteKPartiteGraph n k) (u v : Fin n) :
    EdgeSign3 :=
  if G.part u = G.part v then .zero
  else if G.plus u v then .plus
  else .minus

/-- `edgeSign` is symmetric. -/
theorem CompleteKPartiteGraph.edgeSign_symm {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (u v : Fin n) : G.edgeSign u v = G.edgeSign v u := by
  unfold CompleteKPartiteGraph.edgeSign
  by_cases h : G.part u = G.part v
  · rw [ite_of_pos h, ite_of_pos h.symm]
  · simp [h, Ne.symm h, G.plus_symm]

/-- Transitivity invariant of complete `k`-partite graphs: if `(a, b)` and `(a, c)` are both
intra-part (`.zero`), then `(b, c)` is also intra-part (`.zero`)! -/
theorem CompleteKPartiteGraph.zero_trans {n k : ℕ} (G : CompleteKPartiteGraph n k)
    {a b c : Fin n} (h1 : G.edgeSign a b = .zero) (h2 : G.edgeSign a c = .zero) :
    G.edgeSign b c = .zero := by
  unfold CompleteKPartiteGraph.edgeSign at h1 h2 ⊢
  have hp1 : G.part a = G.part b := by by_contra h; simp [h] at h1; split_ifs at h1
  have hp2 : G.part a = G.part c := by by_contra h; simp [h] at h2; split_ifs at h2
  simp [hp1.symm.trans hp2]

/-- Per-edge LP cost for a `3`-way edge sign (`+ ↦ t`, `- ↦ 1 - t`, `0 ↦ 0`). -/
def kpEdgeLP (s : EdgeSign3) (t : ℝ) : ℝ :=
  match s with
  | .plus => t
  | .minus => 1 - t
  | .zero => 0

/-- Per-edge expected algorithm cost when one endpoint is pivot (`+ ↦ p`, `- ↦ 1 - p`, `0 ↦ 0`). -/
def kpEdgeAlg (s : EdgeSign3) (p : ℝ) : ℝ :=
  match s with
  | .plus => p
  | .minus => 1 - p
  | .zero => 0

/-- Expected algorithm cost on edge `(i, j)` of sign `s` when third vertex `u` is pivot. -/
def kpOppCost (s : EdgeSign3) (p1 p2 : ℝ) : ℝ :=
  match s with
  | .plus => p1 * (1 - p2) + (1 - p1) * p2
  | .minus => (1 - p1) * (1 - p2)
  | .zero => 0

/-- Triangle expected algorithm cost across the `3` pivots in a `k`-partite graph. -/
def kpTriAlg (s0 s1 s2 : EdgeSign3) (p0 p1 p2 : ℝ) : ℝ :=
  kpOppCost s0 p1 p2 + kpOppCost s1 p0 p2 + kpOppCost s2 p0 p1

/-- Triangle expected LP cost removed across the `3` pivots in a `k`-partite graph. -/
def kpTriLP (s0 s1 s2 : EdgeSign3) (t0 t1 t2 p0 p1 p2 : ℝ) : ℝ :=
  kpEdgeLP s0 t0 * (1 - p1 * p2) +
  kpEdgeLP s1 t1 * (1 - p0 * p2) +
  kpEdgeLP s2 t2 * (1 - p0 * p1)

/-- Sign-dependent edge rounding rule for complete `k`-partite graphs (`+`, `-`, and `0`). -/
structure KPEdgeRoundingRule where
  -- Separation probability `sep s t ∈ [0, 1]` for sign `s : EdgeSign3` and LP value `t ∈ [0, 1]`.
  sep : EdgeSign3 → ℝ → ℝ
  -- Range invariant `sep s t ∈ [0, 1]` on `[0, 1]`.
  sep_mem : ∀ (s : EdgeSign3) (t : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ sep s t ∧ sep s t ≤ 1

/-- Pairwise LP budget on subset `S` of a complete `k`-partite graph `G`. -/
def kpLPBudget {n k : ℕ} (G : CompleteKPartiteGraph n k) (x : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ unorderedPairsIn S, kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)

/-- Full pairwise LP objective on a complete `k`-partite graph `G`. -/
def kpPairwiseLPVal {n k : ℕ} (G : CompleteKPartiteGraph n k) (x : Fin n → Fin n → ℝ) : ℝ :=
  kpLPBudget G x Finset.univ

/-- One-step disagreement cost of carving cluster `C` from active subset `S` in a `k`-partite
graph `G` (intra-part `.zero` pairs incur `0` cost). -/
def kpStepDisagreeCost {n k : ℕ} (G : CompleteKPartiteGraph n k) (S : Finset (Fin n))
    (C : Finset (Fin n)) : ℝ :=
  ∑ e ∈ unorderedPairsIn S,
    if (G.edgeSign e.1 e.2 = .minus ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
       (G.edgeSign e.1 e.2 = .plus ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))
    then (1 : ℝ) else 0

/-- Exact recursive expected disagreement of `k`-partite LP-pivot rounding on subset `S`. -/
noncomputable def kpLpPivotExp {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (rule : KPEdgeRoundingRule) (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if h : S.Nonempty then
    (1 / (S.card : ℝ)) *
      ∑ u ∈ S.attach,
        ∑ A ∈ (S.erase u.1).powerset,
          prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
            (kpStepDisagreeCost G S (insert u.1 A) + kpLpPivotExp G rule x ((S.erase u.1) \ A))
  else 0
termination_by S.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (Finset.card_erase_lt_of_mem u.2)

/-- Valid `k`-partite triangle sign triple: never contains exactly `2` `.zero` edges. -/
def IsKPartiteTriSigns (s0 s1 s2 : EdgeSign3) : Prop :=
  (s0 = .zero → s1 = .zero → s2 = .zero) ∧
  (s0 = .zero → s2 = .zero → s1 = .zero) ∧
  (s1 = .zero → s2 = .zero → s0 = .zero)

/-- Every three vertices of a complete `k`-partite graph satisfy `IsKPartiteTriSigns`. -/
theorem CompleteKPartiteGraph.tri_signs_valid {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (a b c : Fin n) :
    IsKPartiteTriSigns (G.edgeSign a b) (G.edgeSign a c) (G.edgeSign b c) :=
  ⟨fun h1 h2 => G.zero_trans h1 h2,
   fun h1 h2 => G.zero_trans (G.edgeSign_symm a b ▸ h1) h2,
   fun h1 h2 => G.zero_trans (G.edgeSign_symm a c ▸ h1) (G.edgeSign_symm b c ▸ h2)⟩


private theorem kpLPBudget_diff {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (u : Fin n) (A : Finset (Fin n)) :
    kpLPBudget G x S - kpLPBudget G x ((S.erase u) \ A) =
      ∑ e ∈ unorderedPairsIn S,
        if e.1 ∈ insert u A ∨ e.2 ∈ insert u A then
          kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
        else 0 := by
  unfold kpLPBudget
  have hsub : unorderedPairsIn ((S.erase u) \ A) ⊆ unorderedPairsIn S := by
    intro e he; simp only [unorderedPairsIn, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_erase] at he ⊢
    exact ⟨he.1, he.2.1.1.2, he.2.2.1.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, unorderedPairsIn, Finset.mem_erase,
    Finset.mem_insert]
  constructor
  · rintro ⟨⟨heU, h1, h2⟩, hnot⟩
    refine ⟨⟨heU, h1, h2⟩, ?_⟩
    by_contra hnor; push Not at hnor
    exact hnot ⟨heU, ⟨⟨hnor.1.1, h1⟩, hnor.1.2⟩, ⟨⟨hnor.2.1, h2⟩, hnor.2.2⟩⟩
  · rintro ⟨⟨heU, h1, h2⟩, hor⟩
    refine ⟨⟨heU, h1, h2⟩, fun h => ?_⟩
    rcases hor with (h1 | h1A) | (h2 | h2A)
    · exact h.2.1.1.1 h1
    · exact h.2.1.2 h1A
    · exact h.2.2.1.1 h2
    · exact h.2.2.2 h2A

private theorem kpLpPivotExp_u_exp {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (rule : KPEdgeRoundingRule) (α : ℝ) {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x)
    (S : Finset (Fin n)) (u : {v // v ∈ S}) :
    ∑ A ∈ (S.erase u.1).powerset,
      prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
        (kpStepDisagreeCost G S (insert u.1 A) -
          α * (kpLPBudget G x S - kpLPBudget G x ((S.erase u.1) \ A))) =
    ∑ e ∈ unorderedPairsIn S,
      if u.1 = e.1 ∨ u.1 = e.2 then
        kpEdgeAlg (G.edgeSign e.1 e.2) (rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2)) -
          α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
      else
        kpOppCost (G.edgeSign e.1 e.2)
            (rule.sep (G.edgeSign u.1 e.1) (x u.1 e.1))
            (rule.sep (G.edgeSign u.1 e.2) (x u.1 e.2)) -
          α * (kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) *
            (1 - rule.sep (G.edgeSign u.1 e.1) (x u.1 e.1) *
              rule.sep (G.edgeSign u.1 e.2) (x u.1 e.2))) := by
  let p : Fin n → ℝ := fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)
  have hrew : ∀ A ∈ (S.erase u.1).powerset,
      prodProb (S.erase u.1) p A *
        (kpStepDisagreeCost G S (insert u.1 A) -
          α * (kpLPBudget G x S - kpLPBudget G x ((S.erase u.1) \ A))) =
      ∑ e ∈ unorderedPairsIn S,
        prodProb (S.erase u.1) p A *
          ((if (G.edgeSign e.1 e.2 = .minus ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
               (G.edgeSign e.1 e.2 = .plus ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                 (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) -
            α * (if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then
              kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) else 0)) := by
    intro A _
    rw [kpLPBudget_diff G x S u.1 A, kpStepDisagreeCost, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1S : e.1 ∈ S := (Finset.mem_filter.mp he).2.1
  have h2S : e.2 ∈ S := (Finset.mem_filter.mp he).2.2
  have h12 : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  by_cases hu_inc : u.1 = e.1 ∨ u.1 = e.2
  · rw [ite_of_pos hu_inc]
    rcases hu_inc with hu1 | hu2
    · have hb_er : e.2 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu1.symm ▸ h12.symm, h2S⟩
      have hp_eq : p e.2 = rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2) := by
        dsimp only [p]; rw [hu1]
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← hp_eq]
        have hrew1 : ∀ A : Finset (Fin n),
            (if (G.edgeSign e.1 e.2 = .minus ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
                (G.edgeSign e.1 e.2 = .plus ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                  (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) =
            match G.edgeSign e.1 e.2 with
            | .plus => if e.2 ∉ A then 1 else 0
            | .minus => if e.2 ∈ A then 1 else 0
            | .zero => 0 := fun A => by
          rw [hu1]
          cases G.edgeSign e.1 e.2 <;> by_cases hbA : e.2 ∈ A <;> simp [hbA, h12.symm]
        simp_rw [hrew1]
        cases G.edgeSign e.1 e.2
        · simp only [kpEdgeAlg, mul_ite, mul_one, mul_zero]; exact sum_prodProb_notMem hb_er p
        · simp only [kpEdgeAlg, mul_ite, mul_one, mul_zero]; exact sum_prodProb_mem hb_er p
        · simp [kpEdgeAlg]
      · have : ∀ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) p A *
              (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then
                kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) else 0) =
            prodProb (S.erase u.1) p A *
              (α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)) := fun A _ => by simp [hu1]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
    · have ha_er : e.1 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu2.symm ▸ h12, h1S⟩
      have hp_eq : p e.1 = rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2) := by
        dsimp only [p]; rw [hu2, G.edgeSign_symm, hx.symm]
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← hp_eq]
        have hrew2 : ∀ A : Finset (Fin n),
            (if (G.edgeSign e.1 e.2 = .minus ∧ e.1 ∈ insert u.1 A ∧ e.2 ∈ insert u.1 A) ∨
                (G.edgeSign e.1 e.2 = .plus ∧ ((e.1 ∈ insert u.1 A ∧ e.2 ∉ insert u.1 A) ∨
                  (e.1 ∉ insert u.1 A ∧ e.2 ∈ insert u.1 A))) then (1 : ℝ) else 0) =
            match G.edgeSign e.1 e.2 with
            | .plus => if e.1 ∉ A then 1 else 0
            | .minus => if e.1 ∈ A then 1 else 0
            | .zero => 0 := fun A => by
          rw [hu2]
          cases G.edgeSign e.1 e.2 <;> by_cases haA : e.1 ∈ A <;> simp [haA, h12]
        simp_rw [hrew2]
        cases G.edgeSign e.1 e.2
        · simp only [kpEdgeAlg, mul_ite, mul_one, mul_zero]; exact sum_prodProb_notMem ha_er p
        · simp only [kpEdgeAlg, mul_ite, mul_one, mul_zero]; exact sum_prodProb_mem ha_er p
        · simp [kpEdgeAlg]
      · have : ∀ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) p A *
              (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then
                kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) else 0) =
            prodProb (S.erase u.1) p A *
              (α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)) := fun A _ => by simp [hu2]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
  · rw [ite_of_neg hu_inc]
    push Not at hu_inc
    have h1er : e.1 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu_inc.1.symm, h1S⟩
    have h2er : e.2 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hu_inc.2.symm, h2S⟩
    have h1mem : ∀ A : Finset (Fin n), e.1 ∈ insert u.1 A ↔ e.1 ∈ A := fun A => by
      simp [hu_inc.1.symm]
    have h2mem : ∀ A : Finset (Fin n), e.2 ∈ insert u.1 A ↔ e.2 ∈ A := fun A => by
      simp [hu_inc.2.symm]
    have hmarg := sum_prodProb_pair_marginals h1er h2er h12 p
    have hpair := sum_prodProb_mem_pair h1er h2er h12 p
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    congr 1
    · cases hs : G.edgeSign e.1 e.2
      · simp only [kpOppCost]
        trans ∑ A ∈ (S.erase u.1).powerset,
          ((if e.1 ∈ A ∧ e.2 ∉ A then prodProb (S.erase u.1) p A else 0) +
           (if e.1 ∉ A ∧ e.2 ∈ A then prodProb (S.erase u.1) p A else 0))
        · refine Finset.sum_congr rfl fun A _ => ?_
          simp only [h1mem, h2mem]
          by_cases a : e.1 ∈ A <;> by_cases b : e.2 ∈ A <;> simp [a, b]
        · rw [Finset.sum_add_distrib, hmarg.1, hmarg.2.1]; ring
      · simp only [kpOppCost]
        refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) hpair
        exact (show _ =
          (if e.1 ∈ A ∧ e.2 ∈ A then prodProb (S.erase u.1) p A else 0) by
          simp only [h1mem, h2mem]
          by_cases a : e.1 ∈ A <;> by_cases b : e.2 ∈ A <;> simp [a, b])
      · simp [kpOppCost]
    · have hlp_t : ∀ A : Finset (Fin n),
          prodProb (S.erase u.1) p A *
            (α * if e.1 ∈ insert u.1 A ∨ e.2 ∈ insert u.1 A then
              kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) else 0) =
          α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) *
            (if e.1 ∈ A ∨ e.2 ∈ A then prodProb (S.erase u.1) p A else 0) := fun A => by
        simp only [h1mem, h2mem]; split_ifs <;> ring
      simp_rw [hlp_t, ← Finset.mul_sum, hmarg.2.2]; ring

private theorem kpLpPivotExp_part3_nonpos {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (rule : KPEdgeRoundingRule) (α : ℝ)
    (h3vtx : ∀ (s0 s1 s2 : EdgeSign3) (t0 t1 t2 : ℝ),
      IsKPartiteTriSigns s0 s1 s2 →
      0 ≤ t0 → t0 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
      t0 ≤ t1 + t2 → t1 ≤ t0 + t2 → t2 ≤ t0 + t1 →
      kpTriAlg s0 s1 s2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2) ≤
        α * kpTriLP s0 s1 s2 t0 t1 t2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2))
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) (S : Finset (Fin n)) :
    ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
      (if ¬ (u = e.1 ∨ u = e.2) then
        kpOppCost (G.edgeSign e.1 e.2)
            (rule.sep (G.edgeSign u e.1) (x u e.1))
            (rule.sep (G.edgeSign u e.2) (x u e.2)) -
          α * (kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) *
            (1 - rule.sep (G.edgeSign u e.1) (x u e.1) *
              rule.sep (G.edgeSign u e.2) (x u e.2)))
      else 0) ≤ 0 := by
  let f3 : Fin n × (Fin n × Fin n) → ℝ := fun q =>
    kpOppCost (G.edgeSign q.2.1 q.2.2)
        (rule.sep (G.edgeSign q.1 q.2.1) (x q.1 q.2.1))
        (rule.sep (G.edgeSign q.1 q.2.2) (x q.1 q.2.2)) -
      α * (kpEdgeLP (G.edgeSign q.2.1 q.2.2) (x q.2.1 q.2.2) *
        (1 - rule.sep (G.edgeSign q.1 q.2.1) (x q.1 q.2.1) *
          rule.sep (G.edgeSign q.1 q.2.2) (x q.1 q.2.2)))
  let Q := (S ×ˢ unorderedPairsIn S).filter fun q => ¬ (q.1 = q.2.1 ∨ q.1 = q.2.2)
  have hQ_eq :
      ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
        (if ¬ (u = e.1 ∨ u = e.2) then f3 (u, e) else 0) = ∑ q ∈ Q, f3 q := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hQ_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.powersetCard 3)
    (g := fun q : Fin n × (Fin n × Fin n) => ({q.1, q.2.1, q.2.2} : Finset (Fin n)))]
  · refine Finset.sum_nonpos fun T hT => ?_
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
    have hsort : ∃ a' b' c' : Fin n, a' < b' ∧ b' < c' ∧
        ({a, b, c} : Finset (Fin n)) = {a', b', c'} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
        rcases lt_or_gt_of_ne hac with h3 | h3
      · exact ⟨a, b, c, h1, h2, rfl⟩
      · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
      · exact ⟨a, c, b, h3, h2, by rw [Finset.pair_comm c b]⟩
      · exact ⟨c, a, b, h3, h1, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by
        rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
      · exact ⟨b, a, c, h1, h3, by rw [Finset.insert_comm a b]⟩
      · exact ⟨b, c, a, h2, h3, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by
        rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
      · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
      · exact ⟨c, b, a, h2, h1, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by
        rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
    obtain ⟨a', b', c', hab', hbc', hTeq⟩ := hsort
    have hac' : a' < c' := lt_trans hab' hbc'
    rw [hTeq] at hTS ⊢
    have hfib_eq : Q.filter (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin n)) = {a', b', c'}) =
        {(c', (a', b')), (b', (a', c')), (a', (b', c'))} := by
      ext q
      simp only [Q, Finset.mem_filter, Finset.mem_product, unorderedPairsIn, unorderedPairs,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hlt, _, _⟩, hneq⟩, hset⟩
        have hm1 : q.1 ∈ ({a', b', c'} : Finset (Fin n)) := hset ▸ by simp
        have hm2 : q.2.1 ∈ ({a', b', c'} : Finset (Fin n)) := hset ▸ by simp
        have hm3 : q.2.2 ∈ ({a', b', c'} : Finset (Fin n)) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
          rcases hm3 with h3 | h3 | h3
        all_goals (rw [h2, h3] at hlt; rw [h1, h2, h3] at hneq)
        all_goals first
          | exact absurd (Or.inl rfl) hneq
          | exact absurd (Or.inr rfl) hneq
          | exact absurd hlt (lt_irrefl _)
          | exact absurd (lt_trans hlt hab') (lt_irrefl _)
          | exact absurd (lt_trans hlt hbc') (lt_irrefl _)
          | exact absurd (lt_trans hlt hac') (lt_irrefl _)
          | (left; exact Prod.ext h1 (Prod.ext h2 h3))
          | (right; left; exact Prod.ext h1 (Prod.ext h2 h3))
          | (right; right; exact Prod.ext h1 (Prod.ext h2 h3))
      · rintro (rfl | rfl | rfl)
        · refine ⟨⟨⟨hTS (by simp), hab', hTS (by simp), hTS (by simp)⟩, ?_⟩,
            by rw [Finset.insert_comm c' a', Finset.pair_comm c' b']⟩
          rintro (h | h) <;> [exact absurd h (ne_of_gt hac'); exact absurd h (ne_of_gt hbc')]
        · refine ⟨⟨⟨hTS (by simp), hac', hTS (by simp), hTS (by simp)⟩, ?_⟩,
            by rw [Finset.insert_comm b' a']⟩
          rintro (h | h) <;> [exact absurd h (ne_of_gt hab'); exact absurd h (ne_of_lt hbc')]
        · refine ⟨⟨⟨hTS (by simp), hbc', hTS (by simp), hTS (by simp)⟩, ?_⟩, rfl⟩
          rintro (h | h) <;> [exact absurd h (ne_of_lt hab'); exact absurd h (ne_of_lt hac')]
    rw [hfib_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have htri := h3vtx (G.edgeSign a' b') (G.edgeSign a' c') (G.edgeSign b' c')
        (x a' b') (x a' c') (x b' c') (G.tri_signs_valid a' b' c')
        (hx.nonneg _ _) (hx.le_one _ _) (hx.nonneg _ _) (hx.le_one _ _)
        (hx.nonneg _ _) (hx.le_one _ _)
        (by rw [hx.symm b' c']; exact hx.tri a' c' b')
        (hx.tri a' b' c')
        (by rw [hx.symm a' b']; exact hx.tri b' a' c')
      unfold kpTriAlg kpTriLP at htri
      dsimp only [f3]
      rw [G.edgeSign_symm c' a', G.edgeSign_symm c' b', G.edgeSign_symm b' a',
        hx.symm c' a', hx.symm c' b', hx.symm b' a']
      linarith
    · simp [ne_of_gt hab']
    · simp [ne_of_gt hbc', ne_of_gt hac']
  · intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_product, unorderedPairsIn,
      unorderedPairs, Finset.mem_univ, true_and] at hq
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> [exact hq.1.1; exact hq.1.2.2.1; exact hq.1.2.2.2]
    · have hne12 : q.2.1 ≠ q.2.2 := ne_of_lt hq.1.2.1
      push Not at hq
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne12]
      · simp [hq.2.1, hq.2.2]

/-- **Master Complete `k`-Partite LP-Pivot Charging Theorem (`kpLpPivotExp_le_alpha_mul_lp`):**
Any `KPEdgeRoundingRule` satisfying the `2`-vertex bound and the `3`-vertex triangle charge bound
on all valid `k`-partite sign triples (`IsKPartiteTriSigns`) achieves global ratio `≤ α`. -/
theorem kpLpPivotExp_le_alpha_mul_lp {n k : ℕ} (G : CompleteKPartiteGraph n k)
    (rule : KPEdgeRoundingRule) {α : ℝ} (_hα : 0 ≤ α)
    (h2vtx : ∀ (s : EdgeSign3) (t : ℝ), 0 ≤ t → t ≤ 1 →
      kpEdgeAlg s (rule.sep s t) ≤ α * kpEdgeLP s t)
    (h3vtx : ∀ (s0 s1 s2 : EdgeSign3) (t0 t1 t2 : ℝ),
      IsKPartiteTriSigns s0 s1 s2 →
      0 ≤ t0 → t0 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
      t0 ≤ t1 + t2 → t1 ≤ t0 + t2 → t2 ≤ t0 + t1 →
      kpTriAlg s0 s1 s2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2) ≤
        α * kpTriLP s0 s1 s2 t0 t1 t2 (rule.sep s0 t0) (rule.sep s1 t1) (rule.sep s2 t2))
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) (S : Finset (Fin n)) :
    kpLpPivotExp G rule x S ≤ α * kpLPBudget G x S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_cases hne : S.Nonempty
    · rw [kpLpPivotExp, dite_eq_left_of_eq_true (eq_true hne)]
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hprob_nn : ∀ (u : Fin n) (A : Finset (Fin n)),
          0 ≤ prodProb (S.erase u) (fun v => rule.sep (G.edgeSign u v) (x u v)) A := by
        intro u A
        unfold prodProb
        refine mul_nonneg (Finset.prod_nonneg fun v _ => ?_) (Finset.prod_nonneg fun v _ => ?_)
        · linarith [(rule.sep_mem (G.edgeSign u v) (x u v) (hx.nonneg u v) (hx.le_one u v)).2]
        · exact (rule.sep_mem (G.edgeSign u v) (x u v) (hx.nonneg u v) (hx.le_one u v)).1
      have hstep_ih :
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
              (kpStepDisagreeCost G S (insert u.1 A) + kpLpPivotExp G rule x ((S.erase u.1) \ A)) ≤
          (S.card : ℝ) * (α * kpLPBudget G x S) +
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
              (kpStepDisagreeCost G S (insert u.1 A) -
                α * (kpLPBudget G x S - kpLPBudget G x ((S.erase u.1) \ A))) := by
        have hsum_norm : (S.card : ℝ) * (α * kpLPBudget G x S) =
            ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
              prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
                (α * kpLPBudget G x S) := by
          have hinner : ∀ u : {v // v ∈ S},
              ∑ A ∈ (S.erase u.1).powerset,
                prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
                  (α * kpLPBudget G x S) = α * kpLPBudget G x S := fun u => by
            rw [← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
          simp_rw [hinner, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        rw [hsum_norm, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun A _ => ?_
        have hlt : ((S.erase u.1) \ A).card < m :=
          hn ▸ lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_erase_lt_of_mem u.2)
        have hrec := ih _ hlt _ rfl
        have hmul := mul_le_mul_of_nonneg_left hrec (hprob_nn u.1 A)
        linarith
      have hnonpos :
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
              (kpStepDisagreeCost G S (insert u.1 A) -
                α * (kpLPBudget G x S - kpLPBudget G x ((S.erase u.1) \ A))) ≤ 0 := by
        simp_rw [kpLpPivotExp_u_exp G rule α hx S]
        rw [Finset.sum_attach S (fun u => ∑ e ∈ unorderedPairsIn S,
          if u = e.1 ∨ u = e.2 then
            kpEdgeAlg (G.edgeSign e.1 e.2) (rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2)) -
              α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
          else
            kpOppCost (G.edgeSign e.1 e.2)
                (rule.sep (G.edgeSign u e.1) (x u e.1))
                (rule.sep (G.edgeSign u e.2) (x u e.2)) -
              α * (kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) *
                (1 - rule.sep (G.edgeSign u e.1) (x u e.1) *
                  rule.sep (G.edgeSign u e.2) (x u e.2))))]
        have hsplit :
            ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              (if u = e.1 ∨ u = e.2 then
                kpEdgeAlg (G.edgeSign e.1 e.2) (rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2)) -
                  α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
              else
                kpOppCost (G.edgeSign e.1 e.2)
                    (rule.sep (G.edgeSign u e.1) (x u e.1))
                    (rule.sep (G.edgeSign u e.2) (x u e.2)) -
                  α * (kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) *
                    (1 - rule.sep (G.edgeSign u e.1) (x u e.1) *
                      rule.sep (G.edgeSign u e.2) (x u e.2)))) =
            (∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              if u = e.1 ∨ u = e.2 then
                kpEdgeAlg (G.edgeSign e.1 e.2) (rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2)) -
                  α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
              else 0) +
            (∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              if ¬ (u = e.1 ∨ u = e.2) then
                kpOppCost (G.edgeSign e.1 e.2)
                    (rule.sep (G.edgeSign u e.1) (x u e.1))
                    (rule.sep (G.edgeSign u e.2) (x u e.2)) -
                  α * (kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2) *
                    (1 - rule.sep (G.edgeSign u e.1) (x u e.1) *
                      rule.sep (G.edgeSign u e.2) (x u e.2)))
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [hsplit]
        have hpart2 :
            ∑ u ∈ S, ∑ e ∈ unorderedPairsIn S,
              (if u = e.1 ∨ u = e.2 then
                kpEdgeAlg (G.edgeSign e.1 e.2) (rule.sep (G.edgeSign e.1 e.2) (x e.1 e.2)) -
                  α * kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
              else 0) ≤ 0 := by
          refine Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun e _ => ?_
          split_ifs
          · linarith [h2vtx (G.edgeSign e.1 e.2) (x e.1 e.2) (hx.nonneg _ _) (hx.le_one _ _)]
          · exact le_refl 0
        exact add_nonpos hpart2 (kpLpPivotExp_part3_nonpos G rule α h3vtx hx S)
      have hsum_le : ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
          prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
            (kpStepDisagreeCost G S (insert u.1 A) + kpLpPivotExp G rule x ((S.erase u.1) \ A)) ≤
          (S.card : ℝ) * (α * kpLPBudget G x S) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hSpos.le)
      have hcancel : (1 / (S.card : ℝ)) * ((S.card : ℝ) * (α * kpLPBudget G x S)) =
          α * kpLPBudget G x S := by
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
      linarith
    · rw [kpLpPivotExp, dite_eq_right_of_eq_false (eq_false hne)]
      have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have : unorderedPairsIn (∅ : Finset (Fin n)) = ∅ := by ext e; simp [unorderedPairsIn]
      rw [kpLPBudget, this, Finset.sum_empty, mul_zero]

/-- **`CMSY '15` Theorem 1.2 Complete `k`-Partite Rounding Rule (`cmsyKPartiteRule`):**
- `+`-edge: `f^+(t) = 0` if `t < 1/3`, else `1`;
- `-`-edge: `f^-(t) = 1`;
- `0`-edge (intra-part): `f^0(t) = min 1 ((3 / 2) * t)`. -/
noncomputable def cmsyKPartiteRule : KPEdgeRoundingRule where
  sep s t := match s with
    | .plus => if t < 1 / 3 then 0 else 1
    | .minus => 1
    | .zero => min 1 ((3 / 2 : ℝ) * t)
  sep_mem s t h0 _ := by
    cases s
    · split_ifs <;> norm_num
    · norm_num
    · exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

/-- `2`-vertex bound (`≤ 3`) for `cmsyKPartiteRule`. -/
theorem cmsy15_kPartite_2vtx (s : EdgeSign3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    kpEdgeAlg s (cmsyKPartiteRule.sep s t) ≤ 3 * kpEdgeLP s t := by
  cases s
  · simp only [kpEdgeAlg, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  · simp only [kpEdgeAlg, kpEdgeLP, cmsyKPartiteRule]; linarith
  · simp only [kpEdgeAlg, kpEdgeLP]; norm_num

private theorem kpOppCost_symm (s : EdgeSign3) (p1 p2 : ℝ) :
    kpOppCost s p1 p2 = kpOppCost s p2 p1 := by
  cases s <;> simp only [kpOppCost] <;> ring

private theorem kpTri_swap01 {s0 s1 s2 : EdgeSign3} {t0 t1 t2 : ℝ}
    (h : kpTriAlg s1 s0 s2 (cmsyKPartiteRule.sep s1 t1) (cmsyKPartiteRule.sep s0 t0)
        (cmsyKPartiteRule.sep s2 t2) ≤
      3 * kpTriLP s1 s0 s2 t1 t0 t2 (cmsyKPartiteRule.sep s1 t1) (cmsyKPartiteRule.sep s0 t0)
        (cmsyKPartiteRule.sep s2 t2)) :
    kpTriAlg s0 s1 s2 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s1 t1)
        (cmsyKPartiteRule.sep s2 t2) ≤
      3 * kpTriLP s0 s1 s2 t0 t1 t2 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s1 t1)
        (cmsyKPartiteRule.sep s2 t2) := by
  simp only [kpTriAlg, kpTriLP] at h ⊢
  rw [kpOppCost_symm s2, mul_comm (cmsyKPartiteRule.sep s1 t1) (cmsyKPartiteRule.sep s0 t0)] at h
  linarith

private theorem kpTri_swap12 {s0 s1 s2 : EdgeSign3} {t0 t1 t2 : ℝ}
    (h : kpTriAlg s0 s2 s1 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s2 t2)
        (cmsyKPartiteRule.sep s1 t1) ≤
      3 * kpTriLP s0 s2 s1 t0 t2 t1 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s2 t2)
        (cmsyKPartiteRule.sep s1 t1)) :
    kpTriAlg s0 s1 s2 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s1 t1)
        (cmsyKPartiteRule.sep s2 t2) ≤
      3 * kpTriLP s0 s1 s2 t0 t1 t2 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s1 t1)
        (cmsyKPartiteRule.sep s2 t2) := by
  simp only [kpTriAlg, kpTriLP] at h ⊢
  rw [kpOppCost_symm s0, mul_comm (cmsyKPartiteRule.sep s2 t2) (cmsyKPartiteRule.sep s1 t1)] at h
  linarith

/-- `3`-vertex triangle charge bound (`≤ 3`) for `cmsyKPartiteRule` across all valid complete
`k`-partite triple patterns (`+++`, `++-`, `+--`, `---`, `++0`, `+-0`, `--0`, `000`). -/
theorem cmsy15_kPartite_tri (s0 s1 s2 : EdgeSign3) (t0 t1 t2 : ℝ)
    (hvalid : IsKPartiteTriSigns s0 s1 s2)
    (h0l : 0 ≤ t0) (h0u : t0 ≤ 1) (h1l : 0 ≤ t1) (h1u : t1 ≤ 1) (h2l : 0 ≤ t2) (h2u : t2 ≤ 1)
    (ht0 : t0 ≤ t1 + t2) (ht1 : t1 ≤ t0 + t2) (ht2 : t2 ≤ t0 + t1) :
    kpTriAlg s0 s1 s2 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s1 t1)
        (cmsyKPartiteRule.sep s2 t2) ≤
      3 * kpTriLP s0 s1 s2 t0 t1 t2 (cmsyKPartiteRule.sep s0 t0) (cmsyKPartiteRule.sep s1 t1)
        (cmsyKPartiteRule.sep s2 t2) := by
  have hppm : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → c ≤ 1 → c ≤ a + b →
      kpTriAlg .plus .plus .minus (cmsyKPartiteRule.sep .plus a) (cmsyKPartiteRule.sep .plus b) 1 ≤
        3 * kpTriLP .plus .plus .minus a b c
          (cmsyKPartiteRule.sep .plus a) (cmsyKPartiteRule.sep .plus b) 1 := by
    intro a b c _ _ _ _
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  have hpmm : ∀ a b c : ℝ, b ≤ 1 → c ≤ 1 →
      kpTriAlg .plus .minus .minus (cmsyKPartiteRule.sep .plus a) 1 1 ≤
        3 * kpTriLP .plus .minus .minus a b c (cmsyKPartiteRule.sep .plus a) 1 1 := by
    intro a b c _ _
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  have hpp0 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → c ≤ a + b →
      kpTriAlg .plus .plus .zero (cmsyKPartiteRule.sep .plus a) (cmsyKPartiteRule.sep .plus b)
          (min 1 ((3 / 2 : ℝ) * c)) ≤
        3 * kpTriLP .plus .plus .zero a b c (cmsyKPartiteRule.sep .plus a)
          (cmsyKPartiteRule.sep .plus b) (min 1 ((3 / 2 : ℝ) * c)) := by
    intro a b c ha0 hb0 hc0 hcab
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    set q := min (1 : ℝ) ((3 / 2 : ℝ) * c)
    have hq0 : 0 ≤ q := le_min zero_le_one (by linarith)
    have hq1 : q ≤ 1 := min_le_left _ _
    have hq32 : q ≤ (3 / 2 : ℝ) * c := min_le_right _ _
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    split_ifs with hb ha
    · linarith
    · simp only [zero_mul, one_mul]
      have h1 : 0 ≤ b * (1 - q) := mul_nonneg hb0 h1q
      linarith
    · simp only [zero_mul, one_mul]
      have h1 : 0 ≤ a * (1 - q) := mul_nonneg ha0 h1q
      linarith
    · simp only [one_mul]
      have h1 : (2 / 3 : ℝ) * (1 - q) ≤ (a + b) * (1 - q) :=
        mul_le_mul_of_nonneg_right (by linarith) h1q
      linarith
  have hpm0 : ∀ a b c : ℝ, 0 ≤ a → b ≤ 1 → 0 ≤ c → b ≤ a + c →
      kpTriAlg .plus .minus .zero (cmsyKPartiteRule.sep .plus a) 1 (min 1 ((3 / 2 : ℝ) * c)) ≤
        3 * kpTriLP .plus .minus .zero a b c (cmsyKPartiteRule.sep .plus a) 1
          (min 1 ((3 / 2 : ℝ) * c)) := by
    intro a b c ha0 hb1 hc0 hbac
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    set q := min (1 : ℝ) ((3 / 2 : ℝ) * c)
    have hq1 : q ≤ 1 := min_le_left _ _
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    split_ifs with ha
    · simp only [zero_mul, one_mul]
      by_cases hc23 : (2 / 3 : ℝ) ≤ c
      · have hqeq : q = 1 := min_eq_left (by linarith)
        rw [hqeq]; linarith
      · have hqeq : q = (3 / 2 : ℝ) * c := min_eq_right (by linarith)
        rw [hqeq]
        have h92 : (9 / 2 : ℝ) * a * c ≤ 1 := by
          have : (9 / 2 : ℝ) * a * c ≤ (9 / 2) * (1 / 3) * (2 / 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith) hc0
              (by norm_num)
          linarith
        have hstep : 2 * (1 - (3 / 2 : ℝ) * c) ≤ 3 * a * (1 - (3 / 2 : ℝ) * c) + 3 * (1 - a - c) := by
          linarith
        linarith
    · simp only [one_mul]
      have h1 : (1 / 3 : ℝ) * (1 - q) ≤ (a + (1 - b)) * (1 - q) :=
        mul_le_mul_of_nonneg_right (by linarith) h1q
      linarith
  have hmm0 : ∀ a b c : ℝ, a ≤ 1 → b ≤ 1 → 0 ≤ c →
      kpTriAlg .minus .minus .zero 1 1 (min 1 ((3 / 2 : ℝ) * c)) ≤
        3 * kpTriLP .minus .minus .zero a b c 1 1 (min 1 ((3 / 2 : ℝ) * c)) := by
    intro a b c ha1 hb1 hc0
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP]
    have h1q : 0 ≤ 1 - min (1 : ℝ) ((3 / 2 : ℝ) * c) := sub_nonneg.mpr (min_le_left _ _)
    have h1 : 0 ≤ ((1 - a) + (1 - b)) * (1 - min (1 : ℝ) ((3 / 2 : ℝ) * c)) :=
      mul_nonneg (by linarith) h1q
    linarith
  cases s0 <;> cases s1 <;> cases s2
  · simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  · exact hppm t0 t1 t2 h0l h1l h2u ht2
  · exact hpp0 t0 t1 t2 h0l h1l h2l ht2
  · exact kpTri_swap12 (hppm t0 t2 t1 h0l h2l h1u ht1)
  · exact hpmm t0 t1 t2 h1u h2u
  · exact hpm0 t0 t1 t2 h0l h1u h2l ht1
  · exact kpTri_swap12 (hpp0 t0 t2 t1 h0l h2l h1l ht1)
  · exact kpTri_swap12 (hpm0 t0 t2 t1 h0l h2u h1l ht2)
  · exact absurd (hvalid.2.2 rfl rfl) (by decide)
  · exact kpTri_swap01 (kpTri_swap12 (hppm t1 t2 t0 h1l h2l h0u ht0))
  · exact kpTri_swap01 (hpmm t1 t0 t2 h0u h2u)
  · exact kpTri_swap01 (hpm0 t1 t0 t2 h1l h0u h2l ht0)
  · exact kpTri_swap12 (kpTri_swap01 (hpmm t2 t0 t1 h0u h1u))
  · simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]; linarith
  · exact hmm0 t0 t1 t2 h0u h1u h2l
  · exact kpTri_swap12 (kpTri_swap01 (hpm0 t2 t0 t1 h2l h0u h1l (by linarith)))
  · exact kpTri_swap12 (hmm0 t0 t2 t1 h0u h2u h1l)
  · exact absurd (hvalid.2.2 rfl rfl) (by decide)
  · exact kpTri_swap01 (kpTri_swap12 (hpp0 t1 t2 t0 h1l h2l h0l ht0))
  · exact kpTri_swap01 (kpTri_swap12 (hpm0 t1 t2 t0 h1l h2u h0l (by linarith)))
  · exact absurd (hvalid.2.1 rfl rfl) (by decide)
  · exact kpTri_swap12 (kpTri_swap01 (kpTri_swap12 (hpm0 t2 t1 t0 h2l h1u h0l (by linarith))))
  · exact kpTri_swap01 (kpTri_swap12 (hmm0 t1 t2 t0 h1u h2u h0l))
  · exact absurd (hvalid.2.1 rfl rfl) (by decide)
  · exact absurd (hvalid.1 rfl rfl) (by decide)
  · exact absurd (hvalid.1 rfl rfl) (by decide)
  · simp [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP]

/-- **`CMSY '15` Theorem 1.2 Global Complete `k`-Partite `3`-Approximation
(`cmsy15_kPartite_three_approx`):**
For every complete `k`-partite signed graph `G` and every feasible pairwise metric LP solution `x`,
`kpLpPivotExp G cmsyKPartiteRule x Finset.univ ≤ 3 * kpPairwiseLPVal G x`! -/
theorem cmsy15_kPartite_three_approx {n k : ℕ} (G : CompleteKPartiteGraph n k)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) :
    kpLpPivotExp G cmsyKPartiteRule x Finset.univ ≤ 3 * kpPairwiseLPVal G x :=
  kpLpPivotExp_le_alpha_mul_lp G cmsyKPartiteRule (by norm_num)
    cmsy15_kPartite_2vtx cmsy15_kPartite_tri hx Finset.univ

end PNP.CMSY15PiecewiseLPRounding206Core
