/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACN08KwikClusterAndTriangleLPGapCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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
    0 ≤ evalMono4 e t0 t1 t2 t3 := by
  unfold evalMono4; positivity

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
  · convert hA (2 * t0 - 1) (2 * t1) (2 * t2) (by linarith) (by linarith) (by linarith)
      (by linarith) using 1
    · rw [hX, ht0]; ring
    · rw [hY, ht0]; ring
  · by_cases c1 : 1 / 2 ≤ t1
    · convert hB (2 * t0) (2 * t1 - 1) (2 * t2) (by linarith) (by linarith) (by linarith)
        (by linarith) using 1
      · rw [hX, ht0]; ring
      · rw [hY, ht0]; ring
    · by_cases c2 : 1 / 2 ≤ t2
      · convert hC (2 * t0) (2 * t1) (2 * t2 - 1) (by linarith) (by linarith) (by linarith)
          (by linarith) using 1
        · rw [hX, ht0]; ring
        · rw [hY, ht0]; ring
      · convert hD (1 - 2 * t2) (1 - 2 * t0) (1 - 2 * t1) (by linarith) (by linarith)
          (by linarith) (by linarith) using 1
        · rw [hX, ht0]; ring
        · rw [hY, ht0]; ring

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

/-- `cmsyFPlus` always lies in `[0, 1]`. -/
theorem cmsyFPlus_mem (t : ℝ) : 0 ≤ cmsyFPlus t ∧ cmsyFPlus t ≤ 1 := by
  unfold cmsyFPlus cmsyA cmsyB cmsyC
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    have h0 : 0 ≤ (t - 19 / 100) / (1278 / 4000) := by linarith
    have h1' : (t - 19 / 100) / (1278 / 4000) ≤ 1 := by linarith
    exact ⟨sq_nonneg _, by nlinarith⟩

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
      nlinarith
    have hlin : (t - 19 / 100) / (1278 / 4000) ≤ (2000 / 1019 : ℝ) * t := by linarith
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
  have h1 : (1 - x) * (1 - y) + (1 - x) * (1 - z) + (1 - y) * (1 - z) ≤
      (1 - x) * (1 - y * z) + (1 - y) * (1 - x * z) + (1 - z) * (1 - x * y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1),
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hz1),
      mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hz1)]
  have hlp : 0 ≤ (1 - x) * (1 - y * z) + (1 - y) * (1 - x * z) + (1 - z) * (1 - x * y) := by
    nlinarith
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
  have h2x : p0 ≤ 2 * x := by
    have h := cmsyFPlus_le_invB_mul hx0
    linarith
  have hid : 2 * (x * (1 - y * z) + (1 - y) * (1 - p0 * z) + (1 - z) * (1 - p0 * y)) -
      ((y * (1 - z) + (1 - y) * z) + (1 - p0) * (1 - z) + (1 - p0) * (1 - y)) =
      (2 * x - p0) * (1 - y * z) + (2 + 3 * p0) * (1 - y) * (1 - z) := by ring
  have h1 : 0 ≤ (2 * x - p0) * (1 - y * z) := mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ (2 + 3 * p0) * (1 - y) * (1 - z) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hlp : 0 ≤ x * (1 - y * z) + (1 - y) * (1 - p0 * z) + (1 - z) * (1 - p0 * y) := by
    have hpy : p0 * y ≤ 1 := by nlinarith
    have hpz : p0 * z ≤ 1 := by nlinarith
    nlinarith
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

/-- Fast nonnegative `3`-variable polynomial evaluator over `ℕ` coefficients (zero `positivity` overhead). -/
private def evalNN3 (ps : List (ℕ × ℕ × ℕ × ℕ)) (t0 t1 t2 : ℝ) : ℝ :=
  match ps with
  | [] => 0
  | (c, a, b, d) :: tl => (c : ℝ) * t0 ^ a * t1 ^ b * t2 ^ d + evalNN3 tl t0 t1 t2

private theorem evalNN3_nonneg (ps : List (ℕ × ℕ × ℕ × ℕ)) {t0 t1 t2 : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) : 0 ≤ evalNN3 ps t0 t1 t2 := by
  induction ps with
  | nil => simp [evalNN3]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b, d⟩
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c)
      (pow_nonneg h0 a)) (pow_nonneg h1 b)) (pow_nonneg h2 d)) ih

/-- Fast nonnegative `4`-variable polynomial evaluator over `ℕ` coefficients (zero `positivity` overhead). -/
private def evalNN4 (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (t0 t1 t2 t3 : ℝ) : ℝ :=
  match ps with
  | [] => 0
  | (c, a, b, d, e) :: tl =>
    (c : ℝ) * t0 ^ a * t1 ^ b * t2 ^ d * t3 ^ e + evalNN4 tl t0 t1 t2 t3

private theorem evalNN4_nonneg (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) {t0 t1 t2 t3 : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) : 0 ≤ evalNN4 ps t0 t1 t2 t3 := by
  induction ps with
  | nil => simp [evalNN4]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b, d, e⟩
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg c)
      (pow_nonneg h0 a)) (pow_nonneg h1 b)) (pow_nonneg h2 d)) (pow_nonneg h3 e)) ih

/-- Universal homogeneous `(+, +, -)` bridge: reduces any simplex bound to one fast `ring` check. -/
private theorem ppm_homog_bridge {L X Y Z Q0 Q1 x y z p0 p1 : ℝ}
    (hL : L = 1) (hX : X = 4000 * x) (hY : Y = 4000 * y) (hZ : Z = 4000 * z)
    (hQ0 : Q0 = (1278 * 1278 : ℝ) * p0) (hQ1 : Q1 = (1278 * 1278 : ℝ) * p1)
    (hnn : 0 ≤
      103 * ((1278 * 1278) * L * X * (4000 * (1278 * 1278) * L ^ 3 - Q1 * Z) +
             (1278 * 1278) * L * Y * (4000 * (1278 * 1278) * L ^ 3 - Q0 * Z) +
             4000 * (4000 * L - Z) * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q1)) -
      50 * (4000 * (1278 * 1278) * L ^ 2 * (Q1 * (4000 * L - Z) + ((1278 * 1278) * L ^ 2 - Q1) * Z) +
            4000 * (1278 * 1278) * L ^ 2 * (Q0 * (4000 * L - Z) + ((1278 * 1278) * L ^ 2 - Q0) * Z) +
            4000 ^ 2 * L * ((1278 * 1278) * L ^ 2 - Q0) * ((1278 * 1278) * L ^ 2 - Q1))) :
    triAlgCost true true false p0 p1 z ≤
      cmsyAlpha * triLPCost true true false x y z p0 p1 z := by
  have heq :
      103 * ((1278 * 1278) * L * X * (4000 * (1278 * 1278) * L ^ 3 - Q1 * Z) +
             (1278 * 1278) * L * Y * (4000 * (1278 * 1278) * L ^ 3 - Q0 * Z) +
             4000 * (4000 * L - Z) * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q1)) -
      50 * (4000 * (1278 * 1278) * L ^ 2 * (Q1 * (4000 * L - Z) + ((1278 * 1278) * L ^ 2 - Q1) * Z) +
            4000 * (1278 * 1278) * L ^ 2 * (Q0 * (4000 * L - Z) + ((1278 * 1278) * L ^ 2 - Q0) * Z) +
            4000 ^ 2 * L * ((1278 * 1278) * L ^ 2 - Q0) * ((1278 * 1278) * L ^ 2 - Q1)) =
      (50 * 4000 ^ 2 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true false x y z p0 p1 z -
          triAlgCost true true false p0 p1 z) := by
    rw [hL, hX, hY, hZ, hQ0, hQ1]
    simp only [triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, cmsyAlpha,
      Bool.false_eq_true, ↓reduceIte]
    ring
  rw [heq] at hnn
  have hsc : (0 : ℝ) < (50 * 4000 ^ 2 * (1278 * 1278) ^ 2 : ℝ) := by norm_num
  have hsub := nonneg_of_mul_nonneg_right hnn hsc
  linarith

private theorem ppm_cert_01 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 760 * t1 + 2038 * t2) :
    triAlgCost true true false (0) (((y - cmsyA) / cmsyC) ^ 2) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (0) (((y - cmsyA) / cmsyC) ^ 2) (y - x) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 0 * t0 + 760 * t1 + 760 * t2
  let Y : ℝ := 760 * t0 + 760 * t1 + 2038 * t2
  let Z : ℝ := Y - X
  let Q0 : ℝ := 0
  let Q1 : ℝ := (0 * t0 + 0 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (0) := by
    dsimp only [Q0, L]
    ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 0 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(3665833857187685832960, 0, 0, 5), (16402417875525661585920, 0, 1, 4),
     (32241769959162702792960, 0, 2, 3), (33872328853232025600000, 0, 3, 2),
     (18299850045140160000000, 0, 4, 1), (3932707132732861440000, 0, 5, 0),
     (14840018933718929276160, 1, 0, 4), (56128821381326770479360, 1, 1, 3),
     (87380095897744181683200, 1, 2, 2), (63273305424880650240000, 1, 3, 1),
     (17182011974744309760000, 1, 4, 0), (24045755404491402163200, 2, 0, 3),
     (73301909218119621043200, 2, 1, 2), (80020816003800990720000, 2, 2, 1),
     (29400976571648624640000, 2, 3, 0), (19794142173607464960000, 3, 0, 2),
     (43421115913520670720000, 3, 1, 1), (24437929193808629760000, 3, 2, 0),
     (8373755289460170240000, 4, 0, 1), (9737440907984317440000, 4, 1, 0), (1451183443812864000000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_02 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 0 * t2)
    (hY : 4000 * y = 760 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (0) (((y - cmsyA) / cmsyC) ^ 2) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (0) (((y - cmsyA) / cmsyC) ^ 2) (y - x) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 0 * t0 + 760 * t1 + 0 * t2
  let Y : ℝ := 760 * t0 + 2038 * t1 + 2038 * t2
  let Z : ℝ := Y - X
  let Q0 : ℝ := 0
  let Q1 : ℝ := (0 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (0) := by
    dsimp only [Q0, L]
    ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1278 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(2262138897708288000000, 0, 0, 5), (12555685465693503356160, 0, 1, 4),
     (27760056868018467901440, 0, 2, 3), (30567446786977263567360, 0, 3, 2),
     (16766770344131696855040, 0, 4, 1), (3665833857187685832960, 0, 5, 0), (6961412343702297600000, 1, 0, 4),
     (35565551982498487599360, 1, 1, 3), (65086885867609011674880, 1, 2, 2),
     (51322765162531750951680, 1, 3, 1), (14840018933718929276160, 1, 4, 0),
     (10126272707194176000000, 2, 0, 3), (44298300818879754163200, 2, 1, 2),
     (58217783516176980326400, 2, 2, 1), (24045755404491402163200, 2, 3, 0),
     (9868047417927475200000, 3, 0, 2), (29662189591534940160000, 3, 1, 1),
     (19794142173607464960000, 3, 2, 0), (5892231600540172800000, 4, 0, 1), (8373755289460170240000, 4, 1, 0),
     (1451183443812864000000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_03 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 760 * t1 + 2038 * t2) :
    triAlgCost true true false (0) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (0) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 0 * t0 + 760 * t1 + 760 * t2
  let Y : ℝ := 760 * t0 + 760 * t1 + 2038 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := 0
  let Q1 : ℝ := (0 * t0 + 0 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (0) := by
    dsimp only [Q0, L]
    ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 0 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(1677857657508443439360, 0, 0, 5), (3853530990857091525120, 0, 1, 4), (3230487360417025532160, 0, 2, 3),
     (2252040368213990246400, 0, 3, 2), (1837454331063052800000, 0, 4, 1), (640227989917440000000, 0, 5, 0),
     (4596516213384270562560, 1, 0, 4), (9301982798134081532160, 1, 1, 3), (11287010321101094169600, 1, 2, 2),
     (10593639139833907200000, 1, 3, 1), (4012095403482624000000, 1, 4, 0), (5912791455389721523200, 2, 0, 3),
     (15659195555232883123200, 2, 1, 2), (20756191433123404800000, 2, 2, 1),
     (9646101714756096000000, 2, 3, 0), (6624225602345779200000, 3, 0, 2), (17081282770997299200000, 3, 1, 1),
     (11268012622546944000000, 3, 2, 0), (5081276146644748800000, 4, 0, 1), (6444961765168896000000, 4, 1, 0),
     (1451183443812864000000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_04 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 0 * t0 + 760 * t1 + 0 * t2)
    (hY : 4000 * y = 760 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (0) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (0) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 0 * t0 + 760 * t1 + 0 * t2
  let Y : ℝ := 760 * t0 + 2038 * t1 + 2038 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := 0
  let Q1 : ℝ := (0 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (0) := by
    dsimp only [Q0, L]
    ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1278 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(2262138897708288000000, 0, 0, 5), (10885117230668929916160, 0, 1, 4),
     (20760375963265505187840, 0, 2, 3), (19591813482865816066560, 0, 3, 2),
     (9132273510069396234240, 0, 4, 1), (1677857657508443439360, 0, 5, 0), (6961412343702297600000, 1, 0, 4),
     (25639457226818497839360, 1, 1, 3), (34991193635914373441280, 1, 2, 2),
     (20909664966182443764480, 1, 3, 1), (4596516213384270562560, 1, 4, 0),
     (10126272707194176000000, 2, 0, 3), (26165336869778073523200, 2, 1, 2),
     (21951855617973619046400, 2, 2, 1), (5912791455389721523200, 2, 3, 0), (9868047417927475200000, 3, 0, 2),
     (16492273020273254400000, 3, 1, 1), (6624225602345779200000, 3, 2, 0), (5892231600540172800000, 4, 0, 1),
     (5081276146644748800000, 4, 1, 0), (1451183443812864000000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_05 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 2038 * t1 + 2038 * t2)
    (hY : 4000 * y = 2038 * t0 + 2038 * t1 + 4000 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (1) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (((x - cmsyA) / cmsyC) ^ 2) (1) (y - x) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 2038 * t1 + 2038 * t2
  let Y : ℝ := 2038 * t0 + 2038 * t1 + 4000 * t2
  let Z : ℝ := Y - X
  let Q0 : ℝ := (0 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  let Q1 : ℝ := (1278 * 1278) * L ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1278 * t1 + 1278 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (1) := by
    dsimp only [Q1, L]
    rw [hsum]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(1206458247362291808192, 0, 0, 5), (6095097602622359904960, 0, 1, 4), (11258117333428045537728, 0, 2, 3),
     (9268348858172895265344, 0, 3, 2), (3110444889739634496384, 0, 4, 1), (211574009734716672000, 0, 5, 0),
     (13496463459687964712256, 1, 0, 4), (54193407942301615904256, 1, 1, 3),
     (80543752465338583439040, 1, 2, 2), (52493134942524178014336, 1, 3, 1),
     (12646326959799245767296, 1, 4, 0), (36219907883469435747840, 2, 0, 3),
     (110722546396829170370880, 2, 1, 2), (112785369143250033498240, 2, 2, 1),
     (38282730629890298875200, 2, 3, 0), (40810828408187629397184, 3, 0, 2),
     (83949438684697042366656, 3, 1, 1), (43138610276509412969472, 3, 2, 0),
     (20546759594231552386368, 4, 0, 1), (20956466453871329022528, 4, 1, 0),
     (3665833857187685832960, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_06 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 2038 * t1 + 760 * t2)
    (hY : 4000 * y = 2038 * t0 + 4000 * t1 + 4000 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (1) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (((x - cmsyA) / cmsyC) ^ 2) (1) (y - x) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 2038 * t1 + 760 * t2
  let Y : ℝ := 2038 * t0 + 4000 * t1 + 4000 * t2
  let Z : ℝ := Y - X
  let Q0 : ℝ := (0 * t0 + 1278 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (1278 * 1278) * L ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1278 * t1 + 0 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (1) := by
    dsimp only [Q1, L]
    rw [hsum]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(3256126997547909196800, 0, 0, 5), (18218977725909768814080, 0, 1, 4),
     (37690315058328290269632, 0, 2, 3), (34954663176481202692416, 0, 3, 2),
     (13433657093877063848256, 0, 4, 1), (1206458247362291808192, 0, 5, 0),
     (16690341847379322620160, 1, 0, 4), (75203692771960858828608, 1, 1, 3),
     (117249149128282685936640, 1, 2, 2), (72232261663389114440448, 1, 3, 1),
     (13496463459687964712256, 1, 4, 0), (34200097414038198512640, 2, 0, 3),
     (116297211960423963601344, 2, 1, 2), (120369662478142025064192, 2, 2, 1),
     (36219907883469435747840, 2, 3, 0), (35019511133317751784960, 3, 0, 2),
     (79859256508604425973184, 3, 1, 1), (40810828408187629397184, 3, 2, 0),
     (17919462426298652528640, 4, 0, 1), (20546759594231552386368, 4, 1, 0),
     (3665833857187685832960, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_07 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1962 * t1 + 760 * t2)
    (hY : 4000 * y = 2038 * t0 + 2038 * t1 + 3240 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (1) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (1) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 1962 * t1 + 760 * t2
  let Y : ℝ := 2038 * t0 + 2038 * t1 + 3240 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (0 * t0 + 1202 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (1278 * 1278) * L ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1202 * t1 + 0 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (1) := by
    dsimp only [Q1, L]
    rw [hsum]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(1426854780196001280000, 0, 0, 5), (5813206125651363456000, 0, 1, 4), (7722080111536441344000, 0, 2, 3),
     (3724168724204895360000, 0, 3, 2), (400647715425914112000, 0, 4, 1), (12207757302097920000, 0, 5, 0),
     (7385276778292448559360, 1, 0, 4), (24653816878341479666112, 1, 1, 3),
     (25675200301346828606016, 1, 2, 2), (8916122252792597330304, 1, 3, 1), (509462051494799831040, 1, 4, 0),
     (15272559311209781437440, 2, 0, 3), (39082213881116258262336, 2, 1, 2),
     (27832990756950439531200, 2, 2, 1), (4840784017453808321472, 2, 3, 0),
     (15774565065834665756160, 3, 0, 2), (27455801629813531350336, 3, 1, 1),
     (9879870567140052269184, 3, 2, 0), (8138285410229775037440, 4, 0, 1), (7214198501387389298112, 4, 1, 0),
     (1677857657508443439360, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_08 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 2038 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (y - x) ≤
      cmsyAlpha * triLPCost true true false x y (y - x)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (y - x) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 2038 * t1 + 760 * t2
  let Y : ℝ := 760 * t0 + 2038 * t1 + 2038 * t2
  let Z : ℝ := Y - X
  let Q0 : ℝ := (0 * t0 + 1278 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (0 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1278 * t1 + 0 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 1278 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(3665833857187685832960, 0, 0, 5), (20956466453871329022528, 0, 1, 4),
     (43138610276509412969472, 0, 2, 3), (38282730629890298875200, 0, 3, 2),
     (12646326959799245767296, 0, 4, 1), (211574009734716672000, 0, 5, 0), (16402417875525661585920, 1, 0, 4),
     (79658790305108245904448, 1, 1, 3), (136225162850970823383744, 1, 2, 2),
     (97338770084533631193216, 1, 3, 1), (24369979663145392128000, 1, 4, 0),
     (32241769959162702792960, 2, 0, 3), (120665765490612479377920, 2, 1, 2),
     (145703033446715821969920, 2, 2, 1), (56182225572287073792000, 2, 3, 0),
     (33872328853232025600000, 3, 0, 2), (84436169677199612928000, 3, 1, 1),
     (50563840823967587328000, 3, 2, 0), (18299850045140160000000, 4, 0, 1),
     (22472728037824050432000, 4, 1, 0), (3932707132732861440000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_09 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1962 * t0 + 2000 * t1 + 2038 * t2)
    (hY : 4000 * y = 2038 * t0 + 2000 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (1) ≤
      cmsyAlpha * triLPCost true true false x y (1)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (1) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 1962 * t0 + 2000 * t1 + 2038 * t2
  let Y : ℝ := 2038 * t0 + 2000 * t1 + 2038 * t2
  let Z : ℝ := 4000 * L
  let Q0 : ℝ := (1202 * t0 + 1240 * t1 + 1278 * t2) ^ 2
  let Q1 : ℝ := (1278 * t0 + 1240 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (1202 : ℝ) * t0 + 1240 * t1 + 1278 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (1278 : ℝ) * t0 + 1240 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, L]; rw [hsum]) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(12581865993613824000, 0, 1, 4), (37626070128779520000, 0, 2, 3), (37685267121005568000, 0, 3, 2),
     (12818119721327872000, 0, 4, 1), (177056735488000000, 0, 5, 0), (12581865993613824000, 1, 0, 4),
     (75252140257559040000, 1, 1, 3), (113055801363016704000, 1, 2, 2), (51272478885311488000, 1, 3, 1),
     (885283677440000000, 1, 4, 0), (49953355282939392000, 2, 0, 3), (149739404129146368000, 2, 1, 2),
     (113297404615346944000, 2, 2, 1), (13802936030289920000, 2, 3, 0), (74368869887135232000, 3, 0, 2),
     (124049851460070912000, 3, 1, 1), (37867673381109760000, 3, 2, 0), (49205137899907584000, 4, 0, 1),
     (36980721594869760000, 4, 1, 0), (12207757302097920000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_10 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1361 * t1 + 760 * t2)
    (hY : 4000 * y = 760 * t0 + 1399 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 1361 * t1 + 760 * t2
  let Y : ℝ := 760 * t0 + 1399 * t1 + 1399 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (0 * t0 + 601 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (0 * t0 + 639 * t1 + 639 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 601 * t1 + 0 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 639 * t1 + 639 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(421612459311782610720, 0, 0, 5), (1506584868002676605052, 0, 1, 4), (1881488654078745128184, 0, 2, 3),
     (948332642766421962492, 0, 3, 2), (170476498748401907040, 0, 4, 1), (18660101369831078400, 0, 5, 0),
     (1726349005635782783040, 1, 0, 4), (4446231164434647273852, 1, 1, 3), (3652287985113039417852, 1, 2, 2),
     (1076078334014576187840, 1, 3, 1), (143672507700401260800, 1, 4, 0), (3426701793826464133920, 2, 0, 3),
     (6498532842225237792000, 2, 1, 2), (3644694405698578099200, 2, 2, 1), (686931188343934233600, 2, 3, 0),
     (4001034397910150361600, 3, 0, 2), (5436888649551091123200, 3, 1, 1), (1724345271918939571200, 3, 2, 0),
     (2519297140325126400000, 4, 0, 1), (1878002103757824000000, 4, 1, 0), (640227989917440000000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_11 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1361 * t0 + 1962 * t1 + 1361 * t2)
    (hY : 4000 * y = 1399 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 1361 * t0 + 1962 * t1 + 1361 * t2
  let Y : ℝ := 1399 * t0 + 2038 * t1 + 2038 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (601 * t0 + 1202 * t1 + 601 * t2) ^ 2
  let Q1 : ℝ := (639 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (601 : ℝ) * t0 + 1202 * t1 + 601 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (639 : ℝ) * t0 + 1278 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(754199392258955971224, 0, 0, 5), (2724698667532412982816, 0, 1, 4), (3447634062686406927480, 0, 2, 3),
     (1750177449113496711408, 0, 3, 2), (285250419002644715520, 0, 4, 1), (12207757302097920000, 0, 5, 0),
     (2177172567819186478380, 1, 0, 4), (5697094120742714567436, 1, 1, 3), (4677548330246419781856, 1, 2, 2),
     (1276709916705814137600, 1, 3, 1), (119083139382922444800, 1, 4, 0), (2174531254018998924528, 2, 0, 3),
     (3613396942261327603500, 2, 1, 2), (1753524175735430421120, 2, 2, 1), (441909782921521843200, 2, 3, 0),
     (853002474986093377212, 3, 0, 2), (683929995048935542080, 3, 1, 1), (283955181533967283200, 3, 2, 0),
     (120104497897156038240, 4, 0, 1), (42928505997909523200, 4, 1, 0), (18660101369831078400, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_12 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1361 * t1 + 760 * t2)
    (hY : 4000 * y = 1399 * t0 + 2038 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 1361 * t1 + 760 * t2
  let Y : ℝ := 1399 * t0 + 2038 * t1 + 2038 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (0 * t0 + 601 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (639 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 601 * t1 + 0 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (639 : ℝ) * t0 + 1278 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(1677857657508443439360, 0, 0, 5), (7801743394464803247456, 0, 1, 4), (13878810286943510963808, 0, 2, 3),
     (11818020412785341913912, 0, 3, 2), (4817295255057146729424, 0, 4, 1), (754199392258955971224, 0, 5, 0),
     (6121409639199654360960, 1, 0, 4), (22187229129553448550960, 1, 1, 3),
     (28929494855925115008048, 1, 2, 2), (16087146227152874169732, 1, 3, 1),
     (3223470861581553351684, 1, 4, 0), (8855796974732456506560, 2, 0, 3), (23105349248244443294616, 2, 1, 2),
     (19399261697782911666072, 2, 2, 1), (5276960719699344979068, 2, 3, 0), (6480408121211506298400, 3, 0, 2),
     (10608161672081604866724, 3, 1, 1), (4199027326055963383500, 3, 2, 0), (2489775587482043324160, 4, 0, 1),
     (1888298158925806875612, 4, 1, 0), (421612459311782610720, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_13 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1361 * t0 + 1361 * t1 + 760 * t2)
    (hY : 4000 * y = 1399 * t0 + 2038 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 1361 * t0 + 1361 * t1 + 760 * t2
  let Y : ℝ := 1399 * t0 + 2038 * t1 + 1399 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (601 * t0 + 601 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (639 * t0 + 1278 * t1 + 639 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (601 : ℝ) * t0 + 601 * t1 + 0 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (639 : ℝ) * t0 + 1278 * t1 + 639 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(421612459311782610720, 0, 0, 5), (1888298158925806875612, 0, 1, 4), (4199027326055963383500, 0, 2, 3),
     (5276960719699344979068, 0, 3, 2), (3223470861581553351684, 0, 4, 1), (754199392258955971224, 0, 5, 0),
     (1506584868002676605052, 1, 0, 4), (5343085615733549402724, 1, 1, 3), (9028702439483013421632, 1, 2, 2),
     (7360658658572029195140, 1, 3, 1), (2177172567819186478380, 1, 4, 0), (1881488654078745128184, 2, 0, 3),
     (4837175905422461854176, 2, 1, 2), (5469204244753949301720, 2, 2, 1), (2174531254018998924528, 2, 3, 0),
     (948332642766421962492, 3, 0, 2), (1502492946511875365304, 3, 1, 1), (853002474986093377212, 3, 2, 0),
     (170476498748401907040, 4, 0, 1), (120104497897156038240, 4, 1, 0), (18660101369831078400, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_14 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 760 * t0 + 1380 * t1 + 1361 * t2)
    (hY : 4000 * y = 760 * t0 + 1380 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 1380 * t1 + 1361 * t2
  let Y : ℝ := 760 * t0 + 1380 * t1 + 1399 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (0 * t0 + 620 * t1 + 601 * t2) ^ 2
  let Q1 : ℝ := (0 * t0 + 620 * t1 + 639 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 620 * t1 + 601 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (0 : ℝ) * t0 + 620 * t1 + 639 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(18660101369831078400, 0, 0, 5), (90063678059824435200, 0, 1, 4), (175271429594882515200, 0, 2, 3),
     (172033917464781638400, 0, 3, 2), (85207580699865600000, 0, 4, 1), (17041516139973120000, 0, 5, 0),
     (143672507700401260800, 1, 0, 4), (567693451271863641600, 1, 1, 3), (844542647723714220800, 1, 2, 2),
     (560695922087782400000, 1, 3, 1), (140173980521945600000, 1, 4, 0), (686931188343934233600, 2, 0, 3),
     (2056163802051792153600, 2, 1, 2), (2053848920561786880000, 2, 2, 1), (684616306853928960000, 2, 3, 0),
     (1724345271918939571200, 3, 0, 2), (3447537221911080960000, 3, 1, 1), (1723768610955540480000, 3, 2, 0),
     (1878002103757824000000, 4, 0, 1), (1878002103757824000000, 4, 1, 0), (640227989917440000000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_15 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1380 * t0 + 2000 * t1 + 1981 * t2)
    (hY : 4000 * y = 1380 * t0 + 2000 * t1 + 2019 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 1380 * t0 + 2000 * t1 + 1981 * t2
  let Y : ℝ := 1380 * t0 + 2000 * t1 + 2019 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (620 * t0 + 1240 * t1 + 1221 * t2) ^ 2
  let Q1 : ℝ := (620 * t0 + 1240 * t1 + 1259 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (620 : ℝ) * t0 + 1240 * t1 + 1221 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (620 : ℝ) * t0 + 1240 * t1 + 1259 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(3185044647540480000, 0, 0, 5), (9909455927197440000, 0, 1, 4), (10794843861437440000, 0, 2, 3),
     (4778659523732480000, 0, 3, 2), (885283677440000000, 0, 4, 1), (177056735488000000, 0, 5, 0),
     (83821981745655571200, 1, 0, 4), (319798818518496102400, 1, 1, 3), (464208435972848051200, 1, 2, 2),
     (304309026713600000000, 1, 3, 1), (76077256678400000000, 1, 4, 0), (389288760637450489600, 2, 0, 3),
     (1155438738315827449600, 2, 1, 2), (1149224966517565440000, 2, 2, 1), (383074988839188480000, 2, 3, 0),
     (246503864342339398400, 3, 0, 2), (489770216554577920000, 3, 1, 1), (244885108277288960000, 3, 2, 0),
     (30241180877785600000, 4, 0, 1), (30241180877785600000, 4, 1, 0), (17041516139973120000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_16 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1361 * t0 + 1981 * t1 + 1962 * t2)
    (hY : 4000 * y = 1399 * t0 + 2019 * t1 + 2038 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 1361 * t0 + 1981 * t1 + 1962 * t2
  let Y : ℝ := 1399 * t0 + 2019 * t1 + 2038 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (601 * t0 + 1221 * t1 + 1202 * t2) ^ 2
  let Q1 : ℝ := (639 * t0 + 1259 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (601 : ℝ) * t0 + 1221 * t1 + 1202 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (639 : ℝ) * t0 + 1259 * t1 + 1278 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(12207757302097920000, 0, 0, 5), (49009754052679680000, 0, 1, 4), (76967033195392000000, 0, 2, 3),
     (58920982345477120000, 0, 3, 2), (21940990548207360000, 0, 4, 1), (3185044647540480000, 0, 5, 0),
     (119083139382922444800, 1, 0, 4), (439347260636751974400, 1, 1, 3), (611281239307349785600, 1, 2, 2),
     (380855037944873267200, 1, 3, 1), (89837749056160531200, 1, 4, 0), (441909782921521843200, 2, 0, 3),
     (1285395172019060428800, 2, 1, 2), (1251270041486397817600, 2, 2, 1), (407785335729629152000, 2, 3, 0),
     (283955181533967283200, 3, 0, 2), (549012312283028313600, 3, 1, 1), (266674861802956588800, 3, 2, 0),
     (42928505997909523200, 4, 0, 1), (39691677208578566400, 4, 1, 0), (18660101369831078400, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppm_cert_17 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hX : 4000 * x = 1380 * t0 + 1981 * t1 + 1361 * t2)
    (hY : 4000 * y = 1380 * t0 + 2019 * t1 + 1399 * t2) :
    triAlgCost true true false (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) ≤
      cmsyAlpha * triLPCost true true false x y (x + y)
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) (x + y) := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 1380 * t0 + 1981 * t1 + 1361 * t2
  let Y : ℝ := 1380 * t0 + 2019 * t1 + 1399 * t2
  let Z : ℝ := X + Y
  let Q0 : ℝ := (620 * t0 + 1221 * t1 + 601 * t2) ^ 2
  let Q1 : ℝ := (620 * t0 + 1259 * t1 + 639 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * (((x - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q0, L]
    unfold cmsyA cmsyC; have h : (620 : ℝ) * t0 + 1221 * t1 + 601 * t2 = 4000 * x - 760 := by linarith
    rw [h]; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * (((y - cmsyA) / cmsyC) ^ 2) := by
    dsimp only [Q1, L]
    unfold cmsyA cmsyC; have h : (620 : ℝ) * t0 + 1259 * t1 + 639 * t2 = 4000 * y - 760 := by linarith
    rw [h]; ring
  refine ppm_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum hX.symm hY.symm
    (by dsimp only [Z, X, Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(18660101369831078400, 0, 0, 5), (39691677208578566400, 0, 1, 4), (266674861802956588800, 0, 2, 3),
     (407785335729629152000, 0, 3, 2), (89837749056160531200, 0, 4, 1), (3185044647540480000, 0, 5, 0),
     (90063678059824435200, 1, 0, 4), (143104120157199129600, 1, 1, 3), (772110551111359404800, 1, 2, 2),
     (794066629739027161600, 1, 3, 1), (83821981745655571200, 1, 4, 0), (175271429594882515200, 2, 0, 3),
     (197373393455278240000, 2, 1, 2), (751939136623542214400, 2, 2, 1), (389288760637450489600, 2, 3, 0),
     (172033917464781638400, 3, 0, 2), (124202235641243276800, 3, 1, 1), (246503864342339398400, 3, 2, 0),
     (85207580699865600000, 4, 0, 1), (30241180877785600000, 4, 1, 0), (17041516139973120000, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

/-- **`CMSY '15` `(+, +, -)` Triangle Bound (`cmsy15_tri_ppm`):**
For every metric triple `(x, y, z) ∈ [0, 1]³`,
`triAlgCost true true false (f^+(x)) (f^+(y)) z ≤ (103/50) * triLPCost true true false x y z (f^+(x)) (f^+(y)) z`. -/
theorem cmsy15_tri_ppm {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (htx : x ≤ y + z) (hty : y ≤ x + z) (htz : z ≤ x + y) :
    triAlgCost true true false (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep false z) ≤
      cmsyAlpha * triLPCost true true false x y z
        (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep false z) := by
  -- WLOG `x ≤ y` by symmetry of the two `+`-edges!
  have hord : ∀ u v w : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 → v - u ≤ w → w ≤ u + v →
      triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) w ≤
        cmsyAlpha * triLPCost true true false u v w (cmsyFPlus u) (cmsyFPlus v) w := by
    intro u v w hu0 huv hv1 hw0 hw1 hlo hhi
    -- Because `cmsyAlpha * lp - alg` is affine in `w`, check endpoints `w = v - u` and `w = min 1 (u + v)`!
    let F : ℝ → ℝ := fun t =>
      cmsyAlpha * triLPCost true true false u v t (cmsyFPlus u) (cmsyFPlus v) t -
        triAlgCost true true false (cmsyFPlus u) (cmsyFPlus v) t
    have hF_aff : ∀ t : ℝ, F t = F (v - u) + (t - (v - u)) * (F 1 - F 0) := fun t => by
      dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hfrom_endpoints : 0 ≤ F (v - u) → 0 ≤ F (min 1 (u + v)) → 0 ≤ F w := by
      intro hFl hFh
      have hw_hi : w ≤ min 1 (u + v) := le_min hw1 hhi
      by_cases hspan : min 1 (u + v) = v - u
      · have hweq : w = v - u := le_antisymm (hspan ▸ hw_hi) hlo
        exact hweq ▸ hFl
      · have hgt : v - u < min 1 (u + v) := lt_of_le_of_ne (le_trans hlo hw_hi) (Ne.symm hspan)
        have hlen : 0 < min 1 (u + v) - (v - u) := sub_pos.mpr hgt
        have hconv : F w * (min 1 (u + v) - (v - u)) =
            F (v - u) * (min 1 (u + v) - w) + F (min 1 (u + v)) * (w - (v - u)) := by
          rw [hF_aff w, hF_aff (min 1 (u + v))]; ring
        have hnn : 0 ≤ F w * (min 1 (u + v) - (v - u)) := by
          rw [hconv]
          exact add_nonneg (mul_nonneg hFl (sub_nonneg.mpr hw_hi))
            (mul_nonneg hFh (sub_nonneg.mpr hlo))
        exact nonneg_of_mul_nonneg_left hnn hlen
    suffices hF : 0 ≤ F w by dsimp only [F] at hF; linarith
    -- Case split on which of the 3 pieces `[0, a)`, `[a, b]`, `(b, 1]` contain `u ≤ v`!
    by_cases huA : u < cmsyA
    · have hfu : cmsyFPlus u = 0 := by unfold cmsyFPlus; simp [huA]
      by_cases hvA : v < cmsyA
      · -- Case LL (`u ≤ v < a`): `p0 = p1 = 0`, `alg = 1 + 2w ≤ 1.76 ≤ 2.06 * 1 ≤ 2.06 * lp`!
        have hfv : cmsyFPlus v = 0 := by unfold cmsyFPlus; simp [hvA]
        dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
        rw [hfu, hfv]; unfold cmsyA at huA hvA; unfold cmsyAlpha
        simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · by_cases hvB : cmsyB < v
        · -- Case LH (`u < a`, `v > b`): `p0 = 0, p1 = 1`, `alg = 1`, `lp ≥ v > b > 50/103`!
          have hfv : cmsyFPlus v = 1 := by
            unfold cmsyFPlus; rw [ite_of_neg hvA, ite_of_pos hvB]
          dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
          rw [hfu, hfv]; unfold cmsyB at hvB; unfold cmsyAlpha
          simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
        · -- Case LM (`0 ≤ u < a ≤ v ≤ b`): `u + v < a + b < 1` so `min 1 (u + v) = u + v`!
          push Not at hvA hvB
          have hfv : cmsyFPlus v = ((v - cmsyA) / cmsyC) ^ 2 := by
            unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hvA), ite_of_neg (not_lt.mpr hvB)]
          have huv1 : u + v ≤ 1 := by unfold cmsyA at huA; unfold cmsyB at hvB; linarith
          apply hfrom_endpoints
          · -- LM lower (`w = v - u`)
            set X := 4000 * u; set Y := 4000 * v
            have hX0 : 0 ≤ X := by linarith
            have hXa : X ≤ 760 := by unfold cmsyA at huA; linarith
            have hYa : 760 ≤ Y := by unfold cmsyA at hvA; linarith
            have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
            dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
            by_cases hdiag : 760 * Y - 1278 * X ≤ 577600
            · exact ppm_cert_01
                (t0 := (971280 - 1278 * X) / 971280)
                (t1 := (1278 * X - 760 * Y + 577600) / 971280)
                (t2 := (760 * Y - 577600) / 971280)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
            · exact ppm_cert_02
                (t0 := (1548880 - 760 * Y) / 971280)
                (t1 := (1278 * X) / 971280)
                (t2 := (760 * Y - 1278 * X - 577600) / 971280)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
          · -- LM upper (`w = u + v`)
            rw [min_eq_right huv1]
            set X := 4000 * u; set Y := 4000 * v
            have hX0 : 0 ≤ X := by linarith
            have hXa : X ≤ 760 := by unfold cmsyA at huA; linarith
            have hYa : 760 ≤ Y := by unfold cmsyA at hvA; linarith
            have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
            dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
            by_cases hdiag : 760 * Y - 1278 * X ≤ 577600
            · exact ppm_cert_03
                (t0 := (971280 - 1278 * X) / 971280)
                (t1 := (1278 * X - 760 * Y + 577600) / 971280)
                (t2 := (760 * Y - 577600) / 971280)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
            · exact ppm_cert_04
                (t0 := (1548880 - 760 * Y) / 971280)
                (t1 := (1278 * X) / 971280)
                (t2 := (760 * Y - 1278 * X - 577600) / 971280)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
    · push Not at huA
      by_cases huB : cmsyB < u
      · -- Case HH (`b < u ≤ v ≤ 1`): `p0 = p1 = 1`, `alg = 2(1-w)`, `lp = (u+v)(1-w) ≥ 2b(1-w)`!
        have hvB : cmsyB < v := lt_of_lt_of_le huB huv
        have hfu : cmsyFPlus u = 1 := by unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr huA), ite_of_pos huB]
        have hfv : cmsyFPlus v = 1 := by
          unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr (le_trans huA huv)), ite_of_pos hvB]
        dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
        rw [hfu, hfv]; unfold cmsyB at huB hvB; unfold cmsyAlpha
        simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
      · push Not at huB
        have hfu : cmsyFPlus u = ((u - cmsyA) / cmsyC) ^ 2 := by
          unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr huA), ite_of_neg (not_lt.mpr huB)]
        by_cases hvB : cmsyB < v
        · -- Case MH (`a ≤ u ≤ b < v ≤ 1`)
          have hfv : cmsyFPlus v = 1 := by
            unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr (le_trans huA huv)), ite_of_pos hvB]
          apply hfrom_endpoints
          · -- MH lower (`w = v - u`)
            set X := 4000 * u; set Y := 4000 * v
            have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
            have hXb : X ≤ 2038 := by unfold cmsyB at huB; linarith
            have hYb : 2038 ≤ Y := by unfold cmsyB at hvB; linarith
            have hY1 : Y ≤ 4000 := by linarith
            dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
            by_cases hdiag : 1278 * Y - 1962 * X ≤ 1113444
            · exact ppm_cert_05
                (t0 := (3998556 - 1962 * X) / 2507436)
                (t1 := (1962 * X - 1278 * Y + 1113444) / 2507436)
                (t2 := (1278 * Y - 2604564) / 2507436)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
            · exact ppm_cert_06
                (t0 := (5112000 - 1278 * Y) / 2507436)
                (t1 := (1962 * X - 1491120) / 2507436)
                (t2 := (1278 * Y - 1962 * X - 1113444) / 2507436)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
          · -- MH upper (`w = min 1 (u + v)`)
            by_cases hsum1 : 1 ≤ u + v
            · rw [min_eq_left hsum1]
              dsimp only [F, triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost]
              rw [hfv]; unfold cmsyB at hvB; unfold cmsyAlpha
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hle1 := (cmsyFPlus_mem u).2
              nlinarith
            · push Not at hsum1; rw [min_eq_right (le_of_lt hsum1)]
              set X := 4000 * u; set Y := 4000 * v
              have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
              have hYb : 2038 ≤ Y := by unfold cmsyB at hvB; linarith
              have hXY : X + Y ≤ 4000 := by linarith
              dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
              exact ppm_cert_07
                (t0 := (4808000 - 1202 * X - 1202 * Y) / 1444804)
                (t1 := (1202 * X - 913520) / 1444804)
                (t2 := (1202 * Y - 2449676) / 1444804)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
        · -- Case MM (`a ≤ u ≤ v ≤ b`)
          push Not at hvB
          have hvA : cmsyA ≤ v := le_trans huA huv
          have hfv : cmsyFPlus v = ((v - cmsyA) / cmsyC) ^ 2 := by
            unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hvA), ite_of_neg (not_lt.mpr hvB)]
          apply hfrom_endpoints
          · -- MM lower (`w = v - u`)
            set X := 4000 * u; set Y := 4000 * v
            have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
            have hXY : X ≤ Y := by linarith
            have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
            dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
            exact ppm_cert_08
              (t0 := (2604564 - 1278 * Y) / 1633284)
              (t1 := (1278 * X - 971280) / 1633284)
              (t2 := (1278 * Y - 1278 * X) / 1633284)
              (by linarith) (by linarith) (by linarith) (by ring)
              (by dsimp [X]; ring) (by dsimp [Y]; ring)
          · -- MM upper (`w = min 1 (u + v)`)
            set X := 4000 * u; set Y := 4000 * v
            have hXa : 760 ≤ X := by unfold cmsyA at huA; linarith
            have hXY : X ≤ Y := by linarith
            have hYb : Y ≤ 2038 := by unfold cmsyB at hvB; linarith
            by_cases hsum1 : 1 ≤ u + v
            · rw [min_eq_left hsum1]
              have hXY1 : 4000 ≤ X + Y := by linarith
              dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
              exact ppm_cert_09
                (t0 := (38 * Y - 38 * X) / 2888)
                (t1 := (154888 - 76 * Y) / 2888)
                (t2 := (38 * X + 38 * Y - 152000) / 2888)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [X]; ring) (by dsimp [Y]; ring)
            · push Not at hsum1; rw [min_eq_right (le_of_lt hsum1)]
              have hXY1 : X + Y ≤ 4000 := by linarith
              dsimp only [F]; rw [hfu, hfv]; apply sub_nonneg.mpr
              -- Apply `tri_sub4` on `TA` or `TB` depending on `1278 * X - 1202 * Y ≤ 57760`!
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
                  (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)
                  (fun s0 s1 s2 a b c d => ppm_cert_10 a b c d (by ring) (by ring))
                  (fun s0 s1 s2 a b c d => ppm_cert_11 a b c d (by ring) (by ring))
                  (fun s0 s1 s2 a b c d => ppm_cert_12 a b c d (by ring) (by ring))
                  (fun s0 s1 s2 a b c d => ppm_cert_13 a b c d (by ring) (by ring))
              · refine tri_sub4 (P := P) (x0 := 760) (y0 := 760) (x1 := 2000) (y1 := 2000)
                  (x2 := 1962) (y2 := 2038)
                  (t0 := (152000 - 38 * X - 38 * Y) / 94240)
                  (t1 := (1278 * X - 1202 * Y - 57760) / 94240)
                  (t2 := (1240 * Y - 1240 * X) / 94240)
                  (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)
                  (fun s0 s1 s2 a b c d => ppm_cert_14 a b c d (by ring) (by ring))
                  (fun s0 s1 s2 a b c d => ppm_cert_15 a b c d (by ring) (by ring))
                  (fun s0 s1 s2 a b c d => ppm_cert_16 a b c d (by ring) (by ring))
                  (fun s0 s1 s2 a b c d => ppm_cert_17 a b c d (by ring) (by ring))
  simp only [cmsyRule, ↓reduceIte, Bool.false_eq_true]
  rcases le_total x y with hxy | hyx
  · exact hord x y z hx0 hxy hy1 hz0 hz1 (by linarith) htz
  · have h := hord y x z hy0 hyx hx1 hz0 hz1 (by linarith) (by linarith)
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
private theorem ppp_mmh_homog_bridge {L X Y Q0 Q1 x y p0 p1 : ℝ}
    (hL : L = 1) (hX : X = 4000 * x) (hY : Y = 4000 * y)
    (hQ0 : Q0 = (1278 * 1278 : ℝ) * p0) (hQ1 : Q1 = (1278 * 1278 : ℝ) * p1)
    (hnn : 0 ≤
      103 * ((1278 * 1278) * L * X * ((1278 * 1278) * L ^ 2 - Q1) +
             (1278 * 1278) * L * Y * ((1278 * 1278) * L ^ 2 - Q0) +
             2038 * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q1)) -
      50 * (4000 * (1278 * 1278) * L ^ 2 * ((1278 * 1278) * L ^ 2 - Q1) +
            4000 * (1278 * 1278) * L ^ 2 * ((1278 * 1278) * L ^ 2 - Q0) +
            4000 * (Q0 * ((1278 * 1278) * L ^ 2 - Q1) + ((1278 * 1278) * L ^ 2 - Q0) * Q1))) :
    triAlgCost true true true p0 p1 1 ≤
      cmsyAlpha * triLPCost true true true x y cmsyB p0 p1 1 := by
  have heq :
      103 * ((1278 * 1278) * L * X * ((1278 * 1278) * L ^ 2 - Q1) +
             (1278 * 1278) * L * Y * ((1278 * 1278) * L ^ 2 - Q0) +
             2038 * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q1)) -
      50 * (4000 * (1278 * 1278) * L ^ 2 * ((1278 * 1278) * L ^ 2 - Q1) +
            4000 * (1278 * 1278) * L ^ 2 * ((1278 * 1278) * L ^ 2 - Q0) +
            4000 * (Q0 * ((1278 * 1278) * L ^ 2 - Q1) + ((1278 * 1278) * L ^ 2 - Q0) * Q1)) =
      (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true true x y cmsyB p0 p1 1 -
          triAlgCost true true true p0 p1 1) := by
    rw [hL, hX, hY, hQ0, hQ1]
    simp only [triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, cmsyAlpha, cmsyB, ↓reduceIte]
    ring
  rw [heq] at hnn
  have hsc : (0 : ℝ) < (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) := by norm_num
  have hsub := nonneg_of_mul_nonneg_right hnn hsc
  linarith

/-- Universal homogeneous `(+, +, +)` degree-5 bridge for `LMM` and `MMM` simplices. -/
private theorem ppp_homog_bridge {L X Y Z Q0 Q1 Q2 x y z p0 p1 p2 : ℝ}
    (hL : L = 1) (hX : X = 4000 * x) (hY : Y = 4000 * y) (hZ : Z = 4000 * z)
    (hQ0 : Q0 = (1278 * 1278 : ℝ) * p0) (hQ1 : Q1 = (1278 * 1278 : ℝ) * p1)
    (hQ2 : Q2 = (1278 * 1278 : ℝ) * p2)
    (hnn : 0 ≤
      103 * (X * ((1278 * 1278) ^ 2 * L ^ 4 - Q1 * Q2) +
             Y * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q2) +
             Z * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q1)) -
      50 * 4000 * L *
        ((Q1 * ((1278 * 1278) * L ^ 2 - Q2) + ((1278 * 1278) * L ^ 2 - Q1) * Q2) +
         (Q0 * ((1278 * 1278) * L ^ 2 - Q2) + ((1278 * 1278) * L ^ 2 - Q0) * Q2) +
         (Q0 * ((1278 * 1278) * L ^ 2 - Q1) + ((1278 * 1278) * L ^ 2 - Q0) * Q1))) :
    triAlgCost true true true p0 p1 p2 ≤
      cmsyAlpha * triLPCost true true true x y z p0 p1 p2 := by
  have heq :
      103 * (X * ((1278 * 1278) ^ 2 * L ^ 4 - Q1 * Q2) +
             Y * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q2) +
             Z * ((1278 * 1278) ^ 2 * L ^ 4 - Q0 * Q1)) -
      50 * 4000 * L *
        ((Q1 * ((1278 * 1278) * L ^ 2 - Q2) + ((1278 * 1278) * L ^ 2 - Q1) * Q2) +
         (Q0 * ((1278 * 1278) * L ^ 2 - Q2) + ((1278 * 1278) * L ^ 2 - Q0) * Q2) +
         (Q0 * ((1278 * 1278) * L ^ 2 - Q1) + ((1278 * 1278) * L ^ 2 - Q0) * Q1)) =
      (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) *
        (cmsyAlpha * triLPCost true true true x y z p0 p1 p2 -
          triAlgCost true true true p0 p1 p2) := by
    rw [hL, hX, hY, hZ, hQ0, hQ1, hQ2]
    simp only [triLPCost, triAlgCost, pivotEdgeLP, pivotOppCost, cmsyAlpha, ↓reduceIte]
    ring
  rw [heq] at hnn
  have hsc : (0 : ℝ) < (50 * 4000 * (1278 * 1278) ^ 2 : ℝ) := by norm_num
  have hsub := nonneg_of_mul_nonneg_right hnn hsc
  linarith

private theorem ppp_mmh_cert_01 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hU : 4000 * x - 760 = 0 * t0 + 259 * t1 + 1278 * t2)
    (hV : 4000 * y - 760 = 518 * t0 + 259 * t1 + 1278 * t2) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true true x y cmsyB
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 1019 * t1 + 2038 * t2
  let Y : ℝ := 1278 * t0 + 1019 * t1 + 2038 * t2
  let Q0 : ℝ := (0 * t0 + 259 * t1 + 1278 * t2) ^ 2
  let Q1 : ℝ := (518 * t0 + 259 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q0]; rw [← hU]; unfold cmsyA cmsyC; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  refine ppp_mmh_homog_bridge (L := L) (X := X) (Y := Y) hsum (by dsimp only [X]; linarith)
    (by dsimp only [Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(168696334835427456, 0, 1, 3), (835358838203882016, 0, 2, 2), (492463198368062712, 0, 3, 1),
     (30750197247301758, 0, 4, 0), (168696334835427456, 1, 0, 3), (1670717676407764032, 1, 1, 2),
     (1477389595104188136, 1, 2, 1), (123000788989207032, 1, 3, 0), (805397486832452160, 2, 0, 2),
     (1460890645882594416, 2, 1, 1), (171482973283457232, 2, 2, 0), (475964249146468992, 3, 0, 1),
     (96964368588500400, 3, 1, 0), (18587347541546688, 4, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppp_mmh_cert_02 {t0 t1 t2 x y : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hU : 4000 * x - 760 = 0 * t0 + 1278 * t1 + 0 * t2)
    (hV : 4000 * y - 760 = 518 * t0 + 1278 * t1 + 1278 * t2) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 ≤
      cmsyAlpha * triLPCost true true true x y cmsyB
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2) 1 := by
  let L : ℝ := t0 + t1 + t2
  let X : ℝ := 760 * t0 + 2038 * t1 + 760 * t2
  let Y : ℝ := 1278 * t0 + 2038 * t1 + 2038 * t2
  let Q0 : ℝ := (0 * t0 + 1278 * t1 + 0 * t2) ^ 2
  let Q1 : ℝ := (518 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q0]; rw [← hU]; unfold cmsyA cmsyC; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  refine ppp_mmh_homog_bridge (L := L) (X := X) (Y := Y) hsum (by dsimp only [X]; linarith)
    (by dsimp only [Y]; linarith) hQ0 hQ1 ?_
  refine (evalNN3_nonneg
    [(52893502433679168, 0, 0, 4), (211574009734716672, 0, 1, 3), (264467512168395840, 0, 2, 2),
     (105787004867358336, 0, 3, 1), (251116019992536192, 1, 0, 3), (1170990118733751936, 1, 1, 2),
     (1088570433576643200, 1, 2, 1), (168696334835427456, 1, 3, 0), (362138880225581568, 2, 0, 2),
     (1435380358145504256, 2, 1, 1), (805397486832452160, 2, 2, 0), (182503710208271232, 3, 0, 1),
     (475964249146468992, 3, 1, 0), (18587347541546688, 4, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Q0, Q1]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppp_lmm_cert_01 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 0 * t0 + 518 * t1 + 0 * t2)
    (hW : 4000 * z - 760 = 0 * t0 + 1278 * t1 + 760 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2
  let Y : ℝ := 760 * t0 + 1278 * t1 + 760 * t2
  let Z : ℝ := 760 * t0 + 2038 * t1 + 1520 * t2
  let X : ℝ := Z - Y
  let Q0 : ℝ := 0
  let Q1 : ℝ := (0 * t0 + 518 * t1 + 0 * t2) ^ 2
  let Q2 : ℝ := (0 * t0 + 1278 * t1 + 760 * t2) ^ 2
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) (Q0 := Q0) hsum
    (by dsimp only [X, Y, Z]; linarith) (by dsimp only [Y]; linarith)
    (by dsimp only [Z]; linarith) (by dsimp only [Q0]; ring) hQ1 hQ2 ?_
  refine (evalNN3_nonneg
    [(457930182152286720, 0, 0, 5), (2059913949449226048, 0, 1, 4), (3359615973410164992, 0, 2, 3),
     (2366635052388386688, 0, 3, 2), (627590193816707712, 0, 4, 1), (18587347541546688, 0, 5, 0),
     (2626716722725290240, 1, 0, 4), (10102312041748330752, 1, 1, 3), (13556831055414850816, 1, 2, 2),
     (7398099910341870336, 1, 3, 1), (1345663281540460032, 1, 4, 0), (5550211134018293760, 2, 0, 3),
     (16815390622469635968, 2, 1, 2), (15928349532445990656, 2, 2, 1), (4663170043994648448, 2, 3, 0),
     (5469634887226007040, 3, 0, 2), (11563500917491183872, 3, 1, 1), (5743266593452376832, 3, 2, 0),
     (2505852352536860160, 4, 0, 1), (2790508387320652608, 4, 1, 0), (417642058756143360, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppp_lmm_cert_02 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 0 * t0 + 852 * t1 + 518 * t2)
    (hW : 4000 * z - 760 = 0 * t0 + 852 * t1 + 1278 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2
  let Y : ℝ := 760 * t0 + 1612 * t1 + 1278 * t2
  let Z : ℝ := 760 * t0 + 1612 * t1 + 2038 * t2
  let X : ℝ := Z - Y
  let Q0 : ℝ := 0
  let Q1 : ℝ := (0 * t0 + 852 * t1 + 518 * t2) ^ 2
  let Q2 : ℝ := (0 * t0 + 852 * t1 + 1278 * t2) ^ 2
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) (Q0 := Q0) hsum
    (by dsimp only [X, Y, Z]; linarith) (by dsimp only [Y]; linarith)
    (by dsimp only [Z]; linarith) (by dsimp only [Q0]; ring) hQ1 hQ2 ?_
  refine (evalNN3_nonneg
    [(18587347541546688, 0, 0, 5), (466271882689405824, 0, 1, 4), (1462211502137629056, 0, 2, 3),
     (1744581326678313984, 0, 3, 2), (876599125383479616, 0, 4, 1), (148129523680367232, 0, 5, 0),
     (1345663281540460032, 1, 0, 4), (6011358118642992384, 1, 1, 3), (9327419969214216960, 1, 2, 2),
     (5979949361256496896, 1, 3, 1), (1326322123807212288, 1, 4, 0), (4663170043994648448, 2, 0, 3),
     (14040820689249673728, 2, 1, 2), (13517805874009802112, 2, 2, 1), (4140155228754776832, 2, 3, 0),
     (5743266593452376832, 3, 0, 2), (11035437976966705920, 3, 1, 1), (5100729592679129088, 3, 2, 0),
     (2790508387320652608, 4, 0, 1), (2556409022807340672, 4, 1, 0), (417642058756143360, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppp_lmm_cert_03 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 518 * t0 + 852 * t1 + 852 * t2)
    (hW : 4000 * z - 760 = 1278 * t0 + 852 * t1 + 1278 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2
  let Y : ℝ := 1278 * t0 + 1612 * t1 + 1612 * t2
  let Z : ℝ := 2038 * t0 + 1612 * t1 + 2038 * t2
  let X : ℝ := Z - Y
  let Q0 : ℝ := 0
  let Q1 : ℝ := (518 * t0 + 852 * t1 + 852 * t2) ^ 2
  let Q2 : ℝ := (1278 * t0 + 852 * t1 + 1278 * t2) ^ 2
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) (Q0 := Q0) hsum
    (by dsimp only [X, Y, Z]; linarith) (by dsimp only [Y]; linarith)
    (by dsimp only [Z]; linarith) (by dsimp only [Q0]; ring) hQ1 hQ2 ?_
  refine (evalNN3_nonneg
    [(871421430720960, 0, 0, 5), (252163673890556544, 0, 1, 4), (893611785545160192, 0, 2, 3),
     (1182347758821901824, 0, 3, 2), (688157749416944448, 0, 4, 1), (148129523680367232, 0, 5, 0),
     (4357107153604800, 1, 0, 4), (1215750289541330304, 1, 1, 3), (3287999838936590208, 1, 2, 2),
     (2953205781932344320, 1, 3, 1), (876599125383479616, 1, 4, 0), (32698275291992736, 2, 0, 3),
     (2149638953265673344, 2, 1, 2), (3859385393250817920, 2, 2, 1), (1744581326678313984, 2, 3, 0),
     (74398262387601600, 3, 0, 2), (1652324220304305408, 3, 1, 1), (1462211502137629056, 3, 2, 0),
     (63773020360039392, 4, 0, 1), (466271882689405824, 4, 1, 0), (18587347541546688, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppp_lmm_cert_04 {t0 t1 t2 y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (hsum : t0 + t1 + t2 = 1)
    (hV : 4000 * y - 760 = 852 * t0 + 1278 * t1 + 852 * t2)
    (hW : 4000 * z - 760 = 852 * t0 + 1278 * t1 + 1278 * t2) :
    triAlgCost true true true 0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true (z - y) y z
        0 (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2
  let Y : ℝ := 1612 * t0 + 2038 * t1 + 1612 * t2
  let Z : ℝ := 1612 * t0 + 2038 * t1 + 2038 * t2
  let X : ℝ := Z - Y
  let Q0 : ℝ := 0
  let Q1 : ℝ := (852 * t0 + 1278 * t1 + 852 * t2) ^ 2
  let Q2 : ℝ := (852 * t0 + 1278 * t1 + 1278 * t2) ^ 2
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) (Q0 := Q0) hsum
    (by dsimp only [X, Y, Z]; linarith) (by dsimp only [Y]; linarith)
    (by dsimp only [Z]; linarith) (by dsimp only [Q0]; ring) hQ1 hQ2 ?_
  refine (evalNN3_nonneg
    [(871421430720960, 0, 0, 5), (4357107153604800, 0, 1, 4), (47730775059428256, 0, 2, 3),
     (138769416814605120, 0, 3, 2), (147417829911739872, 0, 4, 1), (52893502433679168, 0, 5, 0),
     (252163673890556544, 1, 0, 4), (744514806235584384, 1, 1, 3), (745566044786930304, 1, 2, 2),
     (283583060096986368, 1, 3, 1), (30368147655083904, 1, 4, 0), (893611785545160192, 2, 0, 3),
     (1906427963041849728, 2, 1, 2), (1073816468052082560, 2, 2, 1), (66780521777943936, 2, 3, 0),
     (1182347758821901824, 3, 0, 2), (1614080629659018240, 3, 1, 1), (388986718575320064, 3, 2, 0),
     (688157749416944448, 4, 0, 1), (447810365699148096, 4, 1, 0), (148129523680367232, 5, 0, 0)]
    h0 h1 h2).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN3, Nat.cast_ofNat]; ring

private theorem ppp_mmm_cert_01 {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = 0 * t1 + 259 * t2 + 0 * t3)
    (hV : 4000 * y - 760 = 0 * t1 + 259 * t2 + 518 * t3)
    (hW : 4000 * z - 760 = 760 * t1 + 1278 * t2 + 1278 * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2 + t3
  let X : ℝ := 760 * t0 + 760 * t1 + 1019 * t2 + 760 * t3
  let Y : ℝ := 760 * t0 + 760 * t1 + 1019 * t2 + 1278 * t3
  let Z : ℝ := 760 * t0 + 1520 * t1 + 2038 * t2 + 2038 * t3
  let Q0 : ℝ := (0 * t1 + 259 * t2 + 0 * t3) ^ 2
  let Q1 : ℝ := (0 * t1 + 259 * t2 + 518 * t3) ^ 2
  let Q2 : ℝ := (760 * t1 + 1278 * t2 + 1278 * t3) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q0]; rw [← hU]; unfold cmsyA cmsyC; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum (by dsimp only [X]; linarith)
    (by dsimp only [Y]; linarith) (by dsimp only [Z]; linarith) hQ0 hQ1 hQ2 ?_
  refine (evalNN4_nonneg
    [(18587347541546688, 0, 0, 0, 5), (115551716130047088, 0, 0, 1, 4), (268447341871957632, 0, 0, 2, 3),
     (294483762272664264, 0, 0, 3, 2), (153750986236508790, 0, 0, 4, 1), (30750197247301758, 0, 0, 5, 0),
     (627590193816707712, 0, 1, 0, 4), (2713669493125275648, 0, 1, 1, 3), (4278194741766237632, 0, 1, 2, 2),
     (2921359995203599808, 0, 1, 3, 1), (730339998800899952, 0, 1, 4, 0), (2366635052388386688, 0, 2, 0, 3),
     (7404116496575790464, 0, 2, 1, 2), (7556222166281105664, 0, 2, 2, 1), (2518740722093701888, 0, 2, 3, 0),
     (3359615973410164992, 0, 3, 0, 2), (6844670231277801984, 0, 3, 1, 1), (3422335115638900992, 0, 3, 2, 0),
     (2059913949449226048, 0, 4, 0, 1), (2059913949449226048, 0, 4, 1, 0), (457930182152286720, 0, 5, 0, 0),
     (1520178156026399232, 1, 0, 0, 4), (6465618215810529408, 1, 0, 1, 3), (10089123695979466272, 1, 0, 2, 2),
     (6856314588074201568, 1, 0, 3, 1), (1714078647018550392, 1, 0, 4, 0), (8192581715306393856, 1, 1, 0, 3),
     (25461851581129344768, 1, 1, 1, 2), (25903904798734426368, 1, 1, 2, 1),
     (8634634932911475456, 1, 1, 3, 0), (14797625088672208896, 1, 2, 0, 2),
     (30071287898614689792, 1, 2, 1, 1), (15035643949307344896, 1, 2, 2, 0),
     (10937596159260617472, 1, 3, 0, 1), (10937596159260617472, 1, 3, 1, 0),
     (2835537752103361920, 1, 4, 0, 0), (5498454161506935168, 2, 0, 0, 3), (17021261639740005504, 2, 0, 1, 2),
     (17284211217349605504, 2, 0, 2, 1), (5761403739116535168, 2, 0, 3, 0),
     (18434201884982850816, 2, 1, 0, 2), (37394302925184901632, 2, 1, 1, 1),
     (18697151462592450816, 2, 1, 2, 0), (19321242975006496128, 2, 2, 0, 1),
     (19321242975006496128, 2, 2, 1, 0), (6385495251530580480, 2, 3, 0, 0), (6996192769720806912, 3, 0, 0, 2),
     (14167685257848013824, 3, 0, 1, 1), (7083842628924006912, 3, 0, 2, 0),
     (14069353270028044032, 3, 1, 0, 1), (14069353270028044032, 3, 1, 1, 0),
     (6722561063494437120, 3, 2, 0, 0), (3625792504832939328, 4, 0, 0, 1), (3625792504832939328, 4, 0, 1, 0),
     (3341136470049146880, 4, 1, 0, 0), (626463088134215040, 5, 0, 0, 0)]
    h0 h1 h2 h3).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN4, Nat.cast_ofNat]; ring

private theorem ppp_mmm_cert_02 {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = 0 * t1 + 1278 * t2 + 0 * t3)
    (hV : 4000 * y - 760 = 518 * t1 + 1278 * t2 + 1278 * t3)
    (hW : 4000 * z - 760 = 1278 * t1 + 1278 * t2 + 1278 * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2 + t3
  let X : ℝ := 760 * t0 + 760 * t1 + 2038 * t2 + 760 * t3
  let Y : ℝ := 760 * t0 + 1278 * t1 + 2038 * t2 + 2038 * t3
  let Z : ℝ := 760 * t0 + 2038 * t1 + 2038 * t2 + 2038 * t3
  let Q0 : ℝ := (0 * t1 + 1278 * t2 + 0 * t3) ^ 2
  let Q1 : ℝ := (518 * t1 + 1278 * t2 + 1278 * t3) ^ 2
  let Q2 : ℝ := (1278 * t1 + 1278 * t2 + 1278 * t3) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q0]; rw [← hU]; unfold cmsyA cmsyC; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum (by dsimp only [X]; linarith)
    (by dsimp only [Y]; linarith) (by dsimp only [Z]; linarith) hQ0 hQ1 hQ2 ?_
  refine (evalNN4_nonneg
    [(52893502433679168, 0, 0, 0, 5), (264467512168395840, 0, 0, 1, 4), (476041521903112512, 0, 0, 2, 3),
     (370254517035754176, 0, 0, 3, 2), (105787004867358336, 0, 0, 4, 1), (304009522426215360, 0, 1, 0, 4),
     (1633680148461004800, 0, 1, 1, 3), (2524028064478790976, 0, 1, 2, 2), (1363053773279428992, 0, 1, 3, 1),
     (168696334835427456, 0, 1, 4, 0), (613254900218117760, 0, 2, 0, 3), (2968509357104837760, 0, 2, 1, 2),
     (3329348278554599616, 0, 2, 2, 1), (974093821667879616, 0, 2, 3, 0), (544642590433852800, 0, 3, 0, 2),
     (2093848317500244480, 0, 3, 1, 1), (1281361735978921152, 0, 3, 2, 0), (201091057749817920, 0, 4, 0, 1),
     (494551596688015680, 0, 4, 1, 0), (18587347541546688, 0, 5, 0, 0), (397453536140746752, 1, 0, 0, 4),
     (2994410331642858624, 1, 0, 1, 3), (5113821069465552000, 1, 0, 2, 2), (2834225288565515136, 1, 0, 3, 1),
     (317361014602075008, 1, 0, 4, 0), (3541094800318591488, 1, 1, 0, 3), (14837072962195389312, 1, 1, 1, 2),
     (15060746279017808640, 1, 1, 2, 1), (3764768117141010816, 1, 1, 3, 0), (7410007148241341952, 1, 2, 0, 2),
     (19033802857722298752, 1, 2, 1, 1), (9421874943892352640, 1, 2, 2, 0), (5786544040089896448, 1, 3, 0, 1),
     (7191140227169768064, 1, 3, 1, 0), (1520178156026399232, 1, 4, 0, 0), (4076139543407365248, 2, 0, 0, 3),
     (14335312910841903168, 2, 0, 1, 2), (13241067241874510592, 2, 0, 2, 1),
     (2981893874439972672, 2, 0, 3, 0), (14782795054401665664, 2, 1, 0, 2),
     (33779378670042946176, 2, 1, 1, 1), (15795443666054080512, 2, 1, 2, 0),
     (16205109672501235584, 2, 2, 0, 1), (18312003953121043008, 2, 2, 1, 0),
     (5498454161506935168, 2, 3, 0, 0), (6939729955777093632, 3, 0, 0, 2), (15284056098634058880, 3, 0, 1, 1),
     (7277279492994565248, 3, 0, 2, 0), (14313276660857900544, 3, 1, 0, 1),
     (15717872847937772160, 3, 1, 1, 0), (6996192769720806912, 3, 2, 0, 0), (3834613534211011008, 4, 0, 0, 1),
     (4185762580980978912, 4, 0, 1, 0), (3625792504832939328, 4, 1, 0, 0), (626463088134215040, 5, 0, 0, 0)]
    h0 h1 h2 h3).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN4, Nat.cast_ofNat]; ring

private theorem ppp_mmm_cert_03 {t0 t1 t2 t3 x y z : ℝ}
    (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (hsum : t0 + t1 + t2 + t3 = 1)
    (hU : 4000 * x - 760 = 0 * t1 + 259 * t2 + 1278 * t3)
    (hV : 4000 * y - 760 = 518 * t1 + 259 * t2 + 1278 * t3)
    (hW : 4000 * z - 760 = 1278 * t1 + 1278 * t2 + 1278 * t3) :
    triAlgCost true true true (((x - cmsyA) / cmsyC) ^ 2)
        (((y - cmsyA) / cmsyC) ^ 2) (((z - cmsyA) / cmsyC) ^ 2) ≤
      cmsyAlpha * triLPCost true true true x y z
        (((x - cmsyA) / cmsyC) ^ 2) (((y - cmsyA) / cmsyC) ^ 2)
        (((z - cmsyA) / cmsyC) ^ 2) := by
  let L : ℝ := t0 + t1 + t2 + t3
  let X : ℝ := 760 * t0 + 760 * t1 + 1019 * t2 + 2038 * t3
  let Y : ℝ := 760 * t0 + 1278 * t1 + 1019 * t2 + 2038 * t3
  let Z : ℝ := 760 * t0 + 2038 * t1 + 2038 * t2 + 2038 * t3
  let Q0 : ℝ := (0 * t1 + 259 * t2 + 1278 * t3) ^ 2
  let Q1 : ℝ := (518 * t1 + 259 * t2 + 1278 * t3) ^ 2
  let Q2 : ℝ := (1278 * t1 + 1278 * t2 + 1278 * t3) ^ 2
  have hQ0 : Q0 = (1278 * 1278 : ℝ) * ((x - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q0]; rw [← hU]; unfold cmsyA cmsyC; ring
  have hQ1 : Q1 = (1278 * 1278 : ℝ) * ((y - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q1]; rw [← hV]; unfold cmsyA cmsyC; ring
  have hQ2 : Q2 = (1278 * 1278 : ℝ) * ((z - cmsyA) / cmsyC) ^ 2 := by
    dsimp only [Q2]; rw [← hW]; unfold cmsyA cmsyC; ring
  refine ppp_homog_bridge (L := L) (X := X) (Y := Y) (Z := Z) hsum (by dsimp only [X]; linarith)
    (by dsimp only [Y]; linarith) (by dsimp only [Z]; linarith) hQ0 hQ1 hQ2 ?_
  refine (evalNN4_nonneg
    [(168696334835427456, 0, 0, 1, 4), (1004055173039309472, 0, 0, 2, 3), (1327822036571944728, 0, 0, 3, 2),
     (523213395615364470, 0, 0, 4, 1), (30750197247301758, 0, 0, 5, 0), (168696334835427456, 0, 1, 0, 4),
     (2008110346078618944, 0, 1, 1, 3), (3983466109715834184, 0, 1, 2, 2), (2092853582461457880, 0, 1, 3, 1),
     (153750986236508790, 0, 1, 4, 0), (974093821667879616, 0, 2, 0, 3), (3937005809122810608, 0, 2, 1, 2),
     (3109763214270239784, 0, 2, 2, 1), (294483762272664264, 0, 2, 3, 0), (1281361735978921152, 0, 3, 0, 2),
     (2033819263617563808, 0, 3, 1, 1), (268447341871957632, 0, 3, 2, 0), (494551596688015680, 0, 4, 0, 1),
     (115551716130047088, 0, 4, 1, 0), (18587347541546688, 0, 5, 0, 0), (317361014602075008, 1, 0, 0, 4),
     (3764768117141010816, 1, 0, 1, 3), (9684824521501952640, 1, 0, 2, 2), (7604619631824775104, 1, 0, 3, 1),
     (1714078647018550392, 1, 0, 4, 0), (3764768117141010816, 1, 1, 0, 3), (19369649043003905280, 1, 1, 1, 2),
     (22813858895474325312, 1, 1, 2, 1), (6856314588074201568, 1, 1, 3, 0), (9421874943892352640, 1, 2, 0, 2),
     (22400379490819318272, 1, 2, 1, 1), (10089123695979466272, 1, 2, 2, 0),
     (7191140227169768064, 1, 3, 0, 1), (6465618215810529408, 1, 3, 1, 0), (1520178156026399232, 1, 4, 0, 0),
     (2981893874439972672, 2, 0, 0, 3), (15795443666054080512, 2, 0, 1, 2),
     (18574953530730643008, 2, 0, 2, 1), (5761403739116535168, 2, 0, 3, 0),
     (15795443666054080512, 2, 1, 0, 2), (37149907061461286016, 2, 1, 1, 1),
     (17284211217349605504, 2, 1, 2, 0), (18312003953121043008, 2, 2, 0, 1),
     (17021261639740005504, 2, 2, 1, 0), (5498454161506935168, 2, 3, 0, 0), (7277279492994565248, 3, 0, 0, 2),
     (15717872847937772160, 3, 0, 1, 1), (7083842628924006912, 3, 0, 2, 0),
     (15717872847937772160, 3, 1, 0, 1), (14167685257848013824, 3, 1, 1, 0),
     (6996192769720806912, 3, 2, 0, 0), (4185762580980978912, 4, 0, 0, 1), (3625792504832939328, 4, 0, 1, 0),
     (3625792504832939328, 4, 1, 0, 0), (626463088134215040, 5, 0, 0, 0)]
    h0 h1 h2 h3).trans_eq ?_
  dsimp only [L, X, Y, Z, Q0, Q1, Q2]
  simp only [evalNN4, Nat.cast_ofNat]; ring

/-- **`CMSY '15` `(+, +, +)` Triangle Bound (`cmsy15_tri_ppp`):**
For every metric triple `(x, y, z) ∈ [0, 1]³`,
`triAlgCost true true true (f^+(x)) (f^+(y)) (f^+(z)) ≤ (103/50) * triLPCost ...`. -/
theorem cmsy15_tri_ppp {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (htx : x ≤ y + z) (hty : y ≤ x + z) (htz : z ≤ x + y) :
    triAlgCost true true true (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep true z) ≤
      cmsyAlpha * triLPCost true true true x y z
        (cmsyRule.sep true x) (cmsyRule.sep true y) (cmsyRule.sep true z) := by
  -- WLOG `x ≤ y ≤ z` by full S_3 symmetry of `(+, +, +)`!
  have hord : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 → c ≤ a + b →
      triAlgCost true true true (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) ≤
        cmsyAlpha * triLPCost true true true a b c (cmsyFPlus a) (cmsyFPlus b) (cmsyFPlus c) := by
    intro a b c ha0 hab hbc hc1 htri
    by_cases haA : a < cmsyA
    · have hfa : cmsyFPlus a = 0 := by unfold cmsyFPlus; simp [haA]
      by_cases hbA : b < cmsyA
      · have hfb : cmsyFPlus b = 0 := by unfold cmsyFPlus; simp [hbA]
        by_cases hcA : c < cmsyA
        · -- LLL: `p0 = p1 = p2 = 0`, `alg = 0`!
          have hfc : cmsyFPlus c = 0 := by unfold cmsyFPlus; simp [hcA]
          unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
          rw [hfa, hfb, hfc]; simp only [↓reduceIte]; linarith
        · by_cases hcB : cmsyB < c
          · -- LLH: IMPOSSIBLE since `c ≤ a + b < 2a = 0.38 < 0.5095 = b`!
            unfold cmsyA at haA hbA; unfold cmsyB at hcB; linarith
          · -- LLM: `p0 = p1 = 0`, `alg = 2 * fc`, `lp = a + b + c ≥ 2 * c`!
            unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
            rw [hfa, hfb]; simp only [↓reduceIte]
            have hfc := cmsyFPlus_le_invB_mul (by linarith : 0 ≤ c)
            linarith
      · push Not at hbA
        by_cases hbB : cmsyB < b
        · -- LHH: `p0 = 0, p1 = p2 = 1`, `alg = 2`, `lp = b + c ≥ 2 * cmsyB`!
          have hfb : cmsyFPlus b = 1 := by unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hbA), ite_of_pos hbB]
          have hfc : cmsyFPlus c = 1 := by
            unfold cmsyFPlus
            rw [ite_of_neg (not_lt.mpr (le_trans hbA hbc)), ite_of_pos (lt_of_lt_of_le hbB hbc)]
          unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
          rw [hfa, hfb, hfc]; unfold cmsyB at hbB; simp only [↓reduceIte]; linarith
        · push Not at hbB
          have hfb : cmsyFPlus b = ((b - cmsyA) / cmsyC) ^ 2 := by
            unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hbA), ite_of_neg (not_lt.mpr hbB)]
          by_cases hcB : cmsyB < c
          · -- LMH: `p0 = 0, p1 = fb, p2 = 1`, `alg = 2`, `lp = a*(1-fb) + b + c`!
            -- Elementary cubic lower bound: `1 - u^2 + u^3 = 23/27 + (u - 2/3)^2 * (u + 1/3) ≥ 23/27`!
            have hfc : cmsyFPlus c = 1 := by
              unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr (le_trans hbA hbc)), ite_of_pos hcB]
            unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
            rw [hfa, hfb, hfc]; simp only [↓reduceIte]
            set u := (b - cmsyA) / cmsyC
            have hu0 : 0 ≤ u := by dsimp [u]; unfold cmsyA at hbA; unfold cmsyA cmsyC; linarith
            have hu1 : u ≤ 1 := by dsimp [u]; unfold cmsyB at hbB; unfold cmsyA cmsyC; linarith
            have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
            have hlp_ge : (cmsyB - b) * (1 - u ^ 2) + b + cmsyB ≤ a * (1 - u ^ 2) + b + c := by
              nlinarith
            have hcub : (cmsyB - b) * (1 - u ^ 2) + b + cmsyB =
                cmsyA + cmsyB + cmsyC * (23 / 27 + (u - 2 / 3) ^ 2 * (u + 1 / 3)) := by
              have hb_eq : b = cmsyA + cmsyC * u := by dsimp [u]; unfold cmsyC; ring
              have hcb_eq : cmsyB - cmsyA = cmsyC := by unfold cmsyA cmsyB cmsyC; norm_num
              rw [hb_eq]
              have : cmsyB - (cmsyA + cmsyC * u) = cmsyC * (1 - u) := by linarith
              rw [this]; ring
            have hsq : 0 ≤ (u - 2 / 3) ^ 2 * (u + 1 / 3) :=
              mul_nonneg (sq_nonneg _) (by linarith)
            unfold cmsyB at hlp_ge
            unfold cmsyA cmsyB cmsyC at hcub
            nlinarith
          · -- LMM: `p0 = 0`, `alg` independent of `a`, `lp` increasing in `a ≥ c - b`!
            push Not at hcB
            have hcA : cmsyA ≤ c := le_trans hbA hbc
            have hfc : cmsyFPlus c = ((c - cmsyA) / cmsyC) ^ 2 := by
              unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hcA), ite_of_neg (not_lt.mpr hcB)]
            rw [hfa, hfb, hfc]
            have hmono : triLPCost true true true (c - b) b c 0
                (((b - cmsyA) / cmsyC) ^ 2) (((c - cmsyA) / cmsyC) ^ 2) ≤
                triLPCost true true true a b c 0
                (((b - cmsyA) / cmsyC) ^ 2) (((c - cmsyA) / cmsyC) ^ 2) := by
              unfold triLPCost pivotEdgeLP; simp only [↓reduceIte]
              have h1 : 0 ≤ 1 - ((b - cmsyA) / cmsyC) ^ 2 * ((c - cmsyA) / cmsyC) ^ 2 := by
                have hb' := cmsyFPlus_mem b; have hc' := cmsyFPlus_mem c
                rw [hfb] at hb'; rw [hfc] at hc'; nlinarith
              nlinarith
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
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [V]; ring) (by dsimp [W]; ring)
            · by_cases c2 : 426 * V + 334 * W ≤ 647520
              · exact ppp_lmm_cert_02
                  (t0 := (647520 - 426 * V - 334 * W) / 647520)
                  (t1 := (1278 * V - 518 * W) / 647520)
                  (t2 := (852 * W - 852 * V) / 647520)
                  (by linarith) (by linarith) (by linarith) (by ring)
                  (by dsimp [V]; ring) (by dsimp [W]; ring)
              · by_cases c3 : V ≤ 852
                · exact ppp_lmm_cert_03
                    (t0 := (362952 - 426 * V) / 142284)
                    (t1 := (426852 - 334 * W) / 142284)
                    (t2 := (426 * V + 334 * W - 647520) / 142284)
                    (by linarith) (by linarith) (by linarith) (by ring)
                    (by dsimp [V]; ring) (by dsimp [W]; ring)
                · exact ppp_lmm_cert_04
                    (t0 := (544428 - 426 * W) / 181476)
                    (t1 := (426 * V - 362952) / 181476)
                    (t2 := (426 * W - 426 * V) / 181476)
                    (by linarith) (by linarith) (by linarith) (by ring)
                    (by dsimp [V]; ring) (by dsimp [W]; ring)
    · push Not at haA
      by_cases haB : cmsyB < a
      · -- HHH: `p0 = p1 = p2 = 1`, `alg = 0`!
        have hfa : cmsyFPlus a = 1 := by unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr haA), ite_of_pos haB]
        have hfb : cmsyFPlus b = 1 := by
          unfold cmsyFPlus
          rw [ite_of_neg (not_lt.mpr (le_trans haA hab)), ite_of_pos (lt_of_lt_of_le haB hab)]
        have hfc : cmsyFPlus c = 1 := by
          unfold cmsyFPlus
          rw [ite_of_neg (not_lt.mpr (le_trans haA (le_trans hab hbc))),
            ite_of_pos (lt_of_lt_of_le haB (le_trans hab hbc))]
        unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
        rw [hfa, hfb, hfc]; simp only [↓reduceIte]; linarith
      · push Not at haB
        have hfa : cmsyFPlus a = ((a - cmsyA) / cmsyC) ^ 2 := by
          unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr haA), ite_of_neg (not_lt.mpr haB)]
        by_cases hbB : cmsyB < b
        · -- MHH: `p1 = p2 = 1`, `alg = 2*(1 - fa)`, `lp = (b + c)*(1 - fa) ≥ 2*cmsyB*(1 - fa)`!
          have hfb : cmsyFPlus b = 1 := by
            unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr (le_trans haA hab)), ite_of_pos hbB]
          have hfc : cmsyFPlus c = 1 := by
            unfold cmsyFPlus
            rw [ite_of_neg (not_lt.mpr (le_trans haA (le_trans hab hbc))),
              ite_of_pos (lt_of_lt_of_le hbB hbc)]
          unfold triAlgCost triLPCost pivotOppCost pivotEdgeLP cmsyAlpha
          rw [hfb, hfc]; simp only [↓reduceIte]
          have hle1 := (cmsyFPlus_mem a).2
          unfold cmsyB at hbB; nlinarith
        · push Not at hbB
          have hbA : cmsyA ≤ b := le_trans haA hab
          have hfb : cmsyFPlus b = ((b - cmsyA) / cmsyC) ^ 2 := by
            unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hbA), ite_of_neg (not_lt.mpr hbB)]
          by_cases hcB : cmsyB < c
          · -- MMH: `p2 = 1`, `alg` independent of `c`, `lp` increasing in `c ≥ cmsyB`!
            have hfc : cmsyFPlus c = 1 := by
              unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr (le_trans hbA hbc)), ite_of_pos hcB]
            rw [hfa, hfb, hfc]
            have hmono : triLPCost true true true a b cmsyB
                (((a - cmsyA) / cmsyC) ^ 2) (((b - cmsyA) / cmsyC) ^ 2) 1 ≤
                triLPCost true true true a b c
                (((a - cmsyA) / cmsyC) ^ 2) (((b - cmsyA) / cmsyC) ^ 2) 1 := by
              unfold triLPCost pivotEdgeLP; simp only [↓reduceIte]
              have h1 : 0 ≤ 1 - ((a - cmsyA) / cmsyC) ^ 2 * ((b - cmsyA) / cmsyC) ^ 2 := by
                have ha' := cmsyFPlus_mem a; have hb' := cmsyFPlus_mem b
                rw [hfa] at ha'; rw [hfb] at hb'; nlinarith
              nlinarith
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
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [U]; ring) (by dsimp [V]; ring)
            · exact ppp_mmh_cert_02
                (t0 := (1633284 - 1278 * V) / 971280)
                (t1 := (760 * U) / 971280)
                (t2 := (1278 * V - 760 * U - 662004) / 971280)
                (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [U]; ring) (by dsimp [V]; ring)
          · -- MMM (`a ≤ b ≤ c`, all in `[cmsyA, cmsyB]`): 3 tetrahedra!
            push Not at hcB
            have hcA : cmsyA ≤ c := le_trans hbA hbc
            have hfc : cmsyFPlus c = ((c - cmsyA) / cmsyC) ^ 2 := by
              unfold cmsyFPlus; rw [ite_of_neg (not_lt.mpr hcA), ite_of_neg (not_lt.mpr hcB)]
            rw [hfa, hfb, hfc]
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
                (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
                (by dsimp [U]; ring) (by dsimp [V]; ring)
                (by dsimp [W]; ring)
            · by_cases h2 : 259 * W ≤ 639 * V - 380 * U
              · exact ppp_mmm_cert_02
                  (t0 := (485640 - 380 * W) / 485640)
                  (t1 := (639 * W - 639 * V) / 485640)
                  (t2 := (380 * U) / 485640)
                  (t3 := (639 * V - 380 * U - 259 * W) / 485640)
                  (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
                  (by dsimp [U]; ring) (by dsimp [V]; ring)
                  (by dsimp [W]; ring)
              · exact ppp_mmm_cert_03
                  (t0 := (337291038 - 263921 * W) / 337291038)
                  (t1 := (651141 * V - 651141 * U) / 337291038)
                  (t2 := (485640 * U - 816642 * V + 331002 * W) / 337291038)
                  (t3 := (165501 * U + 165501 * V - 67081 * W) / 337291038)
                  (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
                  (by dsimp [U]; ring) (by dsimp [V]; ring)
                  (by dsimp [W]; ring)
  simp only [cmsyRule, ↓reduceIte]
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · exact hord x y z hx0 hxy hyz hz1 htz
  · have h := hord x y z hx0 hxy hyz hz1 htz; exact h
  · have h := hord x z y hx0 hxz hzy hy1 hty
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  · have h := hord z x y hz0 hzx hxy hy1 (by linarith)
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  · have h := hord y x z hy0 hyx hxz hz1 (by linarith)
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  · have h := hord y z x hy0 hyz hzx hx1 (by linarith)
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  · have h := hord z y x hz0 hzy hyx hx1 (by linarith)
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith
  · have h := hord z y x hz0 hzy hyx hx1 (by linarith)
    simp only [triAlgCost, triLPCost, pivotOppCost, pivotEdgeLP, ↓reduceIte] at h ⊢; linarith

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
      have hprob_nn : ∀ (u : Fin n) (A : Finset (Fin n)), A ⊆ S.erase u →
          0 ≤ prodProb (S.erase u) (fun v => rule.sep (G.edgeSign u v) (x u v)) A := by
        intro u A _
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
        refine Finset.sum_le_sum fun A hA => ?_
        have hlt : ((S.erase u.1) \ A).card < m :=
          hn ▸ lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_erase_lt_of_mem u.2)
        have hrec := ih _ hlt _ rfl
        have hnn := hprob_nn u.1 A (Finset.mem_powerset.mp hA)
        nlinarith
      have hdiff_budget : ∀ (u : Fin n) (A : Finset (Fin n)), A ⊆ S.erase u →
          kpLPBudget G x S - kpLPBudget G x ((S.erase u) \ A) =
            ∑ e ∈ unorderedPairsIn S,
              if e.1 ∈ insert u A ∨ e.2 ∈ insert u A then
                kpEdgeLP (G.edgeSign e.1 e.2) (x e.1 e.2)
              else 0 := by
        intro u A _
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
      have hexp_u : ∀ (u : {v // v ∈ S}),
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
        intro u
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
          intro A hA
          rw [hdiff_budget u.1 A (Finset.mem_powerset.mp hA), kpStepDisagreeCost, Finset.mul_sum,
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
            have hb_mem : ∀ A : Finset (Fin n), e.2 ∈ insert u.1 A ↔ e.2 ∈ A := fun A => by
              rw [hu1]; simp [h12.symm]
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
      have hnonpos :
          ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
            prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
              (kpStepDisagreeCost G S (insert u.1 A) -
                α * (kpLPBudget G x S - kpLPBudget G x ((S.erase u.1) \ A))) ≤ 0 := by
        simp_rw [hexp_u]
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
        have hpart3 :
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
              · exact ⟨a, c, b, h3, h2, by ext z; simp; tauto⟩
              · exact ⟨c, a, b, h3, h1, by ext z; simp; tauto⟩
              · exact ⟨b, a, c, h1, h3, by ext z; simp; tauto⟩
              · exact ⟨b, c, a, h2, h3, by ext z; simp; tauto⟩
              · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
              · exact ⟨c, b, a, h2, h1, by ext z; simp; tauto⟩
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
                    by ext z; simp; tauto⟩
                  rintro (h | h) <;> [exact absurd h (ne_of_gt hac'); exact absurd h (ne_of_gt hbc')]
                · refine ⟨⟨⟨hTS (by simp), hac', hTS (by simp), hTS (by simp)⟩, ?_⟩,
                    by ext z; simp; tauto⟩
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
        linarith
      calc (1 / (S.card : ℝ)) * ∑ u ∈ S.attach, ∑ A ∈ (S.erase u.1).powerset,
              prodProb (S.erase u.1) (fun v => rule.sep (G.edgeSign u.1 v) (x u.1 v)) A *
                (kpStepDisagreeCost G S (insert u.1 A) + kpLpPivotExp G rule x ((S.erase u.1) \ A))
          ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) * (α * kpLPBudget G x S) + 0) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = α * kpLPBudget G x S := by field_simp [hSpos.ne']; ring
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
  -- Helper for canonical `(+, +, -)`
  have hppm : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → c ≤ a + b →
      kpTriAlg .plus .plus .minus (cmsyKPartiteRule.sep .plus a) (cmsyKPartiteRule.sep .plus b) 1 ≤
        3 * kpTriLP .plus .plus .minus a b c
          (cmsyKPartiteRule.sep .plus a) (cmsyKPartiteRule.sep .plus b) 1 := by
    intro a b c ha0 _ hb0 _ _ hc1 hcab
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  -- Helper for canonical `(+, -, -)`
  have hpmm : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      kpTriAlg .plus .minus .minus (cmsyKPartiteRule.sep .plus a) 1 1 ≤
        3 * kpTriLP .plus .minus .minus a b c (cmsyKPartiteRule.sep .plus a) 1 1 := by
    intro a b c _ _ _ hb1 _ hc1
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  -- Helper for canonical `(+, +, 0)`
  have hpp0 : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      a ≤ b + c → b ≤ a + c → c ≤ a + b →
      kpTriAlg .plus .plus .zero (cmsyKPartiteRule.sep .plus a) (cmsyKPartiteRule.sep .plus b)
          (min 1 ((3 / 2 : ℝ) * c)) ≤
        3 * kpTriLP .plus .plus .zero a b c (cmsyKPartiteRule.sep .plus a)
          (cmsyKPartiteRule.sep .plus b) (min 1 ((3 / 2 : ℝ) * c)) := by
    intro a b c ha0 _ hb0 _ hc0 _ _ _ hcab
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    set q := min (1 : ℝ) ((3 / 2 : ℝ) * c)
    have hq0 : 0 ≤ q := le_min (by norm_num) (by linarith)
    have hq1 : q ≤ 1 := min_le_left _ _
    have hq32 : q ≤ (3 / 2 : ℝ) * c := min_le_right _ _
    split_ifs with ha hb
    · -- `a < 1/3, b < 1/3`: `alg = 2*q`, `lp = a + b`! Wait: `q ≤ 3c/2 ≤ 3(a+b)/2`, so `2q ≤ 3(a+b)`!
      linarith
    · -- `a < 1/3, b ≥ 1/3`: `alg = 1 - q + q = 1`, `lp = a*(1-q) + b ≥ b ≥ 1/3`!
      nlinarith
    · -- `a ≥ 1/3, b < 1/3`: symmetric!
      nlinarith
    · -- `a ≥ 1/3, b ≥ 1/3`: `alg = 2*(1-q)`, `lp = (a+b)*(1-q) ≥ (2/3)*(1-q)`!
      nlinarith
  -- Helper for canonical `(+, -, 0)`
  have hpm0 : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      b ≤ a + c →
      kpTriAlg .plus .minus .zero (cmsyKPartiteRule.sep .plus a) 1 (min 1 ((3 / 2 : ℝ) * c)) ≤
        3 * kpTriLP .plus .minus .zero a b c (cmsyKPartiteRule.sep .plus a) 1
          (min 1 ((3 / 2 : ℝ) * c)) := by
    intro a b c ha0 _ _ hb1 hc0 _ hbac
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    set q := min (1 : ℝ) ((3 / 2 : ℝ) * c)
    have hq0 : 0 ≤ q := le_min (by norm_num) (by linarith)
    have hq1 : q ≤ 1 := min_le_left _ _
    split_ifs with ha
    · -- `a < 1/3`: `alg = 2*(1-q)`, `lp = a*(1-q) + (1-b)`!
      -- If `q = 1`: `alg = 0 ≤ 3*lp`! If `q = 3c/2`: `3*(a + 1 - b) - 2*(1 - 3c/2) ≥ ...`
      by_cases hc23 : (2 / 3 : ℝ) ≤ c
      · have hqeq : q = 1 := min_eq_left (by linarith)
        rw [hqeq]; linarith
      · have hqeq : q = (3 / 2 : ℝ) * c := min_eq_right (by linarith)
        rw [hqeq]
        have hmul : 0 ≤ 3 * a * (1 - (3 / 2 : ℝ) * c) :=
          mul_nonneg (by linarith) (by linarith)
        -- `3*a*(1-q) + 3*(1-b) - 2*(1-q)`: use `1 - b ≥ 1 - a - c` and `a < 1/3`!
        have hstep : 2 * (1 - (3 / 2 : ℝ) * c) ≤ 3 * a * (1 - (3 / 2 : ℝ) * c) + 3 * (1 - a - c) := by
          have : 3 * a * (1 - (3 / 2 : ℝ) * c) + 3 * (1 - a - c) - 2 * (1 - (3 / 2 : ℝ) * c) =
              1 - (9 / 2 : ℝ) * a * c := by ring
          nlinarith
        linarith
    · -- `a ≥ 1/3`: `alg = 1 - q`, `lp = (a + 1 - b)*(1 - q) ≥ (1/3)*(1 - q)`!
      nlinarith
  -- Helper for canonical `(-, -, 0)`
  have hmm0 : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      kpTriAlg .minus .minus .zero 1 1 (min 1 ((3 / 2 : ℝ) * c)) ≤
        3 * kpTriLP .minus .minus .zero a b c 1 1 (min 1 ((3 / 2 : ℝ) * c)) := by
    intro a b c _ ha1 _ hb1 hc0 _
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP]
    have hq1 : min (1 : ℝ) ((3 / 2 : ℝ) * c) ≤ 1 := min_le_left _ _
    nlinarith
  cases s0 <;> cases s1 <;> cases s2
  · -- `(+, +, +)`
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]
    split_ifs <;> linarith
  · exact hppm t0 t1 t2 h0l h0u h1l h1u h2l h2u ht2
  · exact hpp0 t0 t1 t2 h0l h0u h1l h1u h2l h2u ht0 ht1 ht2
  · have h := hppm t0 t2 t1 h0l h0u h2l h2u h1l h1u ht1
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · exact hpmm t0 t1 t2 h0l h0u h1l h1u h2l h2u
  · exact hpm0 t0 t1 t2 h0l h0u h1l h1u h2l h2u ht1
  · have h := hpp0 t0 t2 t1 h0l h0u h2l h2u h1l h1u (by linarith) (by linarith) (by linarith)
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hpm0 t0 t2 t1 h0l h0u h2l h2u h1l h1u ht2
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · exact absurd (hvalid.2.2 rfl rfl) (by decide)
  · have h := hppm t1 t2 t0 h1l h1u h2l h2u h0l h0u ht0
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hpmm t1 t0 t2 h1l h1u h0l h0u h2l h2u
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hpm0 t1 t0 t2 h1l h1u h0l h0u h2l h2u ht0
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hpmm t2 t0 t1 h2l h2u h0l h0u h1l h1u
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · -- `(-, -, -)`: `alg = 0 ≤ 3 * lp`!
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]; linarith
  · exact hmm0 t0 t1 t2 h0l h0u h1l h1u h2l h2u
  · have h := hpm0 t2 t0 t1 h2l h2u h0l h0u h1l h1u (by linarith)
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hmm0 t0 t2 t1 h0l h0u h2l h2u h1l h1u
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP] at h
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]; linarith
  · exact absurd (hvalid.2.2 rfl rfl) (by decide)
  · have h := hpp0 t1 t2 t0 h1l h1u h2l h2u h0l h0u (by linarith) (by linarith) (by linarith)
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hpm0 t1 t2 t0 h1l h1u h2l h2u h0l h0u (by linarith)
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · exact absurd (hvalid.2.1 rfl rfl) (by decide)
  · have h := hpm0 t2 t1 t0 h2l h2u h1l h1u h0l h0u (by linarith)
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule] at h ⊢; linarith
  · have h := hmm0 t1 t2 t0 h1l h1u h2l h2u h0l h0u
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP] at h
    simp only [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP, cmsyKPartiteRule]; linarith
  · exact absurd (hvalid.2.1 rfl rfl) (by decide)
  · exact absurd (hvalid.1 rfl rfl) (by decide)
  · exact absurd (hvalid.1 rfl rfl) (by decide)
  · -- `(0, 0, 0)`: `0 ≤ 0`!
    simp [kpTriAlg, kpTriLP, kpOppCost, kpEdgeLP]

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
