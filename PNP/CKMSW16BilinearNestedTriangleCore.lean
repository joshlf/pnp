/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CKMSW16StochasticNMFAndPolytopeCore
import PNP.KS86Chan96OutputSensitiveHullCore

/-!
# Bilinear Nested-Triangle Uniqueness (`Lemmas 5–6`, `Prop. 16`) & Farkas Proofs (`Types 2–3`)

This module formalizes Sections 4.1–4.4 and Appendix A (`Proposition 16`) of Dmitry Chistikov,
Stefan Kiefer, Ines Marušić, Mahsa Shirmohammadi, and James Worrell, *"Nonnegative Matrix
Factorization Requires Irrationality"* (*SIAGA* **1**(1):285–307, 2017,
`doi:10.1137/16M1078835`; `arXiv:1605.06848v2`) with zero external geometry black boxes:

1. **Planar Orientation Bridge to `KS86Chan96OutputSensitiveHullCore` (`Section 1`):**
   - Defines `det3 a b c := -PNP.KS86Chan96OutputSensitiveHullCore.direction a b c` matching
     `orientDet a b c` (`∆` in Section 2.2), and proves public triangle-containment,
     `3 × 4` / `4 × 3` bilinear determinant expansion, and barycentric uniqueness lemmas.
2. **Self-Contained Bilinear Nested-Triangle Proof of `Lemma 5` on `P₀` (`Section 2`):**
   - Eliminates the external supporting-polygon theorem of Aggarwal et al. (1989) AND avoids the
     `u = 5 / 8` pole of Equation (9) by decomposing any `q₃ ∈ P₀` with `det3 (u, 0) q₃ r₁ ≥ 0`
     into `conv{(u, 0), (1, 0), q₃ˢ(u)}` and any `q₂ ∈ P₀` with `det3 q₂ (u, 0) r₃ ≥ 0` into
     `conv{(u, 0), (0, 0), (0, 1), q₂ᴿ(u)}` on `0 ≤ u ≤ 2 - √2` with strictly positive
     denominators `3 - 4u > 0` and `20 - 11u > 0`.
   - Evaluates all `3 × 4 = 12` vertex-pair determinants explicitly, proving both `2 - √2 ≤ u`
     (`Lemma 5`) and strict vertex uniqueness `{q₂, q₃} = {q₂*, q₃*}` at `u = 2 - √2`.
3. **Self-Contained Bilinear Nested-Triangle Proof of `Lemma 6` on `P₁` (`Section 3`):**
   - Dually decomposes `q₅ ∈ P₁` into `conv{(u, 0), (1, 0), (9/4, 1/2), q₅ˢ(u)}` and `q₄ ∈ P₁`
     into `conv{(u, 0), (0, 0), q₄ᴿ(u)}` on `2 - √2 ≤ u ≤ 1` with positive denominators
     `15 - 4u > 0` and `6u - 1 > 0`, evaluating all `4 × 3 = 12` pairs to prove both
     `u ≤ 2 - √2` (`Lemma 6`) and `{q₄, q₅} = {q₄*, q₅*}` at `u = 2 - √2`.
4. **`Proposition 4(1)–(3)` and Full `Proposition 16` Uniqueness (`Section 4`):**
   - Proves `Proposition 4(1)` (every Type-1 NMF contains irrational column `W_{:,0}`).
   - Proves Appendix A `Proposition 16` for BOTH factors `(L, R)`: since `ker(W) ≠ 0` (`rank(W) < 5`),
     uniqueness of the right factor `R = [H' | H_ε]` is derived cleanly via row-1/row-2 support
     restriction to the affinely independent triples `{q₁*, q₂*, q₃*} ⊂ P₀` and `{q₁*, q₄*, q₅*} ⊂ P₁`.
   - Proves `Proposition 4(2)` and `Proposition 4(3)` via exact 1-line rational Farkas certificates:
     `29(x + 2y - 2) + 3(17x - 6y) + 40(2 - 2x - y) = 22 > 0` (Type 2) and
     `(1 - x + 2z) + (7x - 2z) = 1 + 6x ≥ 1 > 0` (Type 3).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.CKMSW16StochasticNMFAndPolytopeCore
open PNP.KS86Chan96OutputSensitiveHullCore

namespace PNP.CKMSW16BilinearNestedTriangleCore

/-! ## Section 1: Orientation Bridge to `KS86` & Bilinear Determinant Algebra -/

/-- Anti-clockwise planar orientation determinant anchored directly to
`PNP.KS86Chan96OutputSensitiveHullCore.direction`:
`det3 a b c = -direction a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)`. -/
def det3 (a b c : ℝ × ℝ) : ℝ := -direction a b c

/-- Exact identity between `det3` and `orientDet`. -/
theorem det3_eq_orientDet (a b c : ℝ × ℝ) : det3 a b c = orientDet a b c := by
  simp only [det3, direction_apply, orientDet]; ring

/-- Explicit coordinate formula for `det3 a b c`. -/
theorem det3_apply (a b c : ℝ × ℝ) :
    det3 a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) :=
  det3_eq_orientDet a b c

/-- Swapping the last two arguments negates `det3`. -/
theorem det3_swap_bc (a b c : ℝ × ℝ) : det3 a c b = -det3 a b c := by
  rw [det3, det3, direction_swap]

/-- Swapping the first two arguments negates `det3`. -/
theorem det3_swap_ab (a b c : ℝ × ℝ) : det3 b a c = -det3 a b c := by
  rw [det3, det3, direction_swap_ab]

/-- Cyclic permutation preserves `det3`. -/
theorem det3_cycle (a b c : ℝ × ℝ) : det3 b c a = det3 a b c := by
  rw [det3, det3, direction_cycle]

/-- Repeated vertices yield zero determinant. -/
theorem det3_self_ab (a c : ℝ × ℝ) : det3 a a c = 0 := by
  simp only [det3_apply]; ring

/-- Membership in the closed convex hull of a triangle `{a, b, c} ⊆ ℝ²`. -/
def InTriangle (a b c p : ℝ × ℝ) : Prop :=
  ∃ w0 w1 w2 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧
    w0 * a.1 + w1 * b.1 + w2 * c.1 = p.1 ∧
    w0 * a.2 + w1 * b.2 + w2 * c.2 = p.2

/-- Swapping the second and third vertices preserves triangle membership. -/
theorem inTriangle_swap_bc {a b c p : ℝ × ℝ} (h : InTriangle a b c p) : InTriangle a c b p := by
  rcases h with ⟨w0, w1, w2, hw0, hw1, hw2, hsum, hx, hy⟩
  exact ⟨w0, w2, w1, hw0, hw2, hw1, by linarith, by linarith, by linarith⟩

/-- Any point in an anti-clockwise triangle `△ a b c` (`0 ≤ det3 a b c`) lies to the left of (or on)
all three directed edges `a → b`, `b → c`, and `c → a`. -/
theorem det3_tri_edges_nonneg {a b c p : ℝ × ℝ} (hpos : 0 ≤ det3 a b c)
    (hp : InTriangle a b c p) :
    0 ≤ det3 a b p ∧ 0 ≤ det3 b c p ∧ 0 ≤ det3 c a p := by
  rcases hp with ⟨w0, w1, w2, hw0, hw1, hw2, hsum, hx, hy⟩
  have h1 : det3 a b p = w2 * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx, ← hy]
    have hw0' : w0 = 1 - w1 - w2 := by linarith
    rw [hw0']; ring
  have h2 : det3 b c p = w0 * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx, ← hy]
    have hw0' : w1 = 1 - w0 - w2 := by linarith
    rw [hw0']; ring
  have h3 : det3 c a p = w1 * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx, ← hy]
    have hw0' : w0 = 1 - w1 - w2 := by linarith
    rw [hw0']; ring
  exact ⟨h1 ▸ mul_nonneg hw2 hpos, h2 ▸ mul_nonneg hw0 hpos, h3 ▸ mul_nonneg hw1 hpos⟩

/-- **Uniqueness of affine barycentric coordinates** in any non-degenerate triangle (`det3 a b c ≠ 0`):
used in Proposition 16 to establish right-factor uniqueness `R = [H' | H_ε]` despite `ker(W) ≠ 0`. -/
theorem unique_barycentric_of_det3_ne_zero {a b c p : ℝ × ℝ} (hne : det3 a b c ≠ 0)
    {w0 w1 w2 w0' w1' w2' : ℝ}
    (hs : w0 + w1 + w2 = 1) (hx : w0 * a.1 + w1 * b.1 + w2 * c.1 = p.1)
    (hy : w0 * a.2 + w1 * b.2 + w2 * c.2 = p.2)
    (hs' : w0' + w1' + w2' = 1) (hx' : w0' * a.1 + w1' * b.1 + w2' * c.1 = p.1)
    (hy' : w0' * a.2 + w1' * b.2 + w2' * c.2 = p.2) :
    w0 = w0' ∧ w1 = w1' ∧ w2 = w2' := by
  have hb0 : det3 b c p = w0 * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx, ← hy]
    have : w1 = 1 - w0 - w2 := by linarith
    rw [this]; ring
  have hb0' : det3 b c p = w0' * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx', ← hy']
    have : w1' = 1 - w0' - w2' := by linarith
    rw [this]; ring
  have hb1 : det3 c a p = w1 * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx, ← hy]
    have : w0 = 1 - w1 - w2 := by linarith
    rw [this]; ring
  have hb1' : det3 c a p = w1' * det3 a b c := by
    rw [det3_apply, det3_apply, ← hx', ← hy']
    have : w0' = 1 - w1' - w2' := by linarith
    rw [this]; ring
  have hw0 : w0 = w0' := mul_right_cancel₀ hne (hb0.symm.trans hb0')
  have hw1 : w1 = w1' := mul_right_cancel₀ hne (hb1.symm.trans hb1')
  exact ⟨hw0, hw1, by linarith⟩

/-- Bilinear `3 × 4` expansion of `det3 p q r` when `p` is an affine combination of `p0, p1, p2`
and `q` is an affine combination of `q0, q1, q2, q3`. -/
theorem det3_bilinear_3x4 (p0 p1 p2 q0 q1 q2 q3 p q r : ℝ × ℝ)
    {l0 l1 l2 m0 m1 m2 m3 : ℝ}
    (hl : l0 + l1 + l2 = 1) (hm : m0 + m1 + m2 + m3 = 1)
    (hpx : l0 * p0.1 + l1 * p1.1 + l2 * p2.1 = p.1)
    (hpy : l0 * p0.2 + l1 * p1.2 + l2 * p2.2 = p.2)
    (hqx : m0 * q0.1 + m1 * q1.1 + m2 * q2.1 + m3 * q3.1 = q.1)
    (hqy : m0 * q0.2 + m1 * q1.2 + m2 * q2.2 + m3 * q3.2 = q.2) :
    det3 p q r =
      l0 * m0 * det3 p0 q0 r + l0 * m1 * det3 p0 q1 r +
      l0 * m2 * det3 p0 q2 r + l0 * m3 * det3 p0 q3 r +
      l1 * m0 * det3 p1 q0 r + l1 * m1 * det3 p1 q1 r +
      l1 * m2 * det3 p1 q2 r + l1 * m3 * det3 p1 q3 r +
      l2 * m0 * det3 p2 q0 r + l2 * m1 * det3 p2 q1 r +
      l2 * m2 * det3 p2 q2 r + l2 * m3 * det3 p2 q3 r := by
  simp only [det3_apply]
  rw [← hpx, ← hpy, ← hqx, ← hqy]
  have hl0 : l0 = 1 - l1 - l2 := by linarith
  have hm0 : m0 = 1 - m1 - m2 - m3 := by linarith
  rw [hl0, hm0]
  ring

/-- Bilinear `4 × 3` expansion of `det3 p q r` when `p` is an affine combination of `p0, p1, p2, p3`
and `q` is an affine combination of `q0, q1, q2`. -/
theorem det3_bilinear_4x3 (p0 p1 p2 p3 q0 q1 q2 p q r : ℝ × ℝ)
    {l0 l1 l2 l3 m0 m1 m2 : ℝ}
    (hl : l0 + l1 + l2 + l3 = 1) (hm : m0 + m1 + m2 = 1)
    (hpx : l0 * p0.1 + l1 * p1.1 + l2 * p2.1 + l3 * p3.1 = p.1)
    (hpy : l0 * p0.2 + l1 * p1.2 + l2 * p2.2 + l3 * p3.2 = p.2)
    (hqx : m0 * q0.1 + m1 * q1.1 + m2 * q2.1 = q.1)
    (hqy : m0 * q0.2 + m1 * q1.2 + m2 * q2.2 = q.2) :
    det3 p q r =
      l0 * m0 * det3 p0 q0 r + l0 * m1 * det3 p0 q1 r + l0 * m2 * det3 p0 q2 r +
      l1 * m0 * det3 p1 q0 r + l1 * m1 * det3 p1 q1 r + l1 * m2 * det3 p1 q2 r +
      l2 * m0 * det3 p2 q0 r + l2 * m1 * det3 p2 q1 r + l2 * m2 * det3 p2 q2 r +
      l3 * m0 * det3 p3 q0 r + l3 * m1 * det3 p3 q1 r + l3 * m2 * det3 p3 q2 r := by
  simp only [det3_apply]
  rw [← hpx, ← hpy, ← hqx, ← hqy]
  have hl0 : l0 = 1 - l1 - l2 - l3 := by linarith
  have hm0 : m0 = 1 - m1 - m2 := by linarith
  rw [hl0, hm0]
  ring

/-! ## Section 2: `0`-BB Bilinear Nested-Triangle Theorem on `P₀` (`Lemma 5` & `Prop. 16` Half 1) -/

/-- The unique irrational abscissa `u* = 2 - √2` of `q₁*`. -/
noncomputable def uStar : ℝ := 2 - Real.sqrt 2

/-- Rational bounds `23 / 40 < u* < 3 / 5` on `u* = 2 - √2`. -/
theorem uStar_bounds : (23 / 40 : ℝ) < uStar ∧ uStar < (3 / 5 : ℝ) := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  unfold uStar
  constructor <;> linarith

/-- Quadratic defining identity `(u*)^2 - 4 u* + 2 = 0`. -/
theorem uStar_quad : uStar ^ 2 - 4 * uStar + 2 = 0 := by
  unfold uStar
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- Sign of `u^2 - 4u + 2` on `[0, u*)`: strictly positive. -/
theorem quad_pos_of_lt_uStar {u : ℝ} (hu : u < uStar) : 0 < u ^ 2 - 4 * u + 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold uStar at hu
  have h1 : Real.sqrt 2 < 2 - u := by linarith
  nlinarith

/-- Sign of `u^2 - 4u + 2` on `(u*, 1]`: strictly negative. -/
theorem quad_neg_of_gt_uStar {u : ℝ} (hu : uStar < u) (hu1 : u ≤ 1) : u ^ 2 - 4 * u + 2 < 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold uStar at hu
  have h1 : 2 - u < Real.sqrt 2 := by linarith
  have h2 : 0 < 2 - u := by linarith
  nlinarith

/-- Planar coordinates of `q₁*` in `P₀` (and `P₁`). -/
noncomputable def q1Star2d : ℝ × ℝ := (uStar, 0)

/-- Planar coordinates of `q₂*` in `P₀`. -/
noncomputable def q2Star2d : ℝ × ℝ := ((3 - Real.sqrt 2) / 7, (11 + Real.sqrt 2) / 14)

/-- Planar coordinates of `q₃*` in `P₀`. -/
noncomputable def q3Star2d : ℝ × ℝ := (1, (3 + Real.sqrt 2) / 14)

/-- Planar coordinates of `q₄*` in `P₁`. -/
noncomputable def q4Star2d : ℝ × ℝ := (0, (10 + Real.sqrt 2) / 14)

/-- Planar coordinates of `q₅*` in `P₁`. -/
noncomputable def q5Star2d : ℝ × ℝ := ((26 + 7 * Real.sqrt 2) / 17, (12 - 2 * Real.sqrt 2) / 17)

/-- Supporting boundary point `q₃ˢ(u)` on the right edge `x = 1` of `P₀` collinear with `(u, 0)`
and `r₁ = (3/4, 1/8)` (well-defined with positive denominator `3 - 4u > 0` for `u ≤ u*`). -/
noncomputable def q3S (u : ℝ) : ℝ × ℝ := (1, (1 - u) / (2 * (3 - 4 * u)))

/-- Supporting boundary point `q₂ᴿ(u)` on the top edge `x + 2y = 2` of `P₀` collinear with `(u, 0)`
and `r₃ = (3/11, 17/22)` (positive denominator `20 - 11u > 0` for `u ≤ u*`). -/
noncomputable def q2R (u : ℝ) : ℝ × ℝ :=
  ((6 - 5 * u) / (20 - 11 * u), 17 * (2 - u) / (2 * (20 - 11 * u)))

/-- At `u = u*`, `q3S u* = q3Star2d`. -/
theorem q3S_uStar : q3S uStar = q3Star2d := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd : 2 * (3 - 4 * uStar) ≠ 0 := by linarith [uStar_bounds.2]
  ext
  · rfl
  · simp only [q3S, q3Star2d]
    rw [div_eq_div_iff hd (by norm_num)]
    unfold uStar
    nlinarith

/-- At `u = u*`, `q2R u* = q2Star2d`. -/
theorem q2R_uStar : q2R uStar = q2Star2d := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd : 20 - 11 * uStar ≠ 0 := by linarith [uStar_bounds.2]
  have hd2 : 2 * (20 - 11 * uStar) ≠ 0 := by linarith [uStar_bounds.2]
  ext
  · simp only [q2R, q2Star2d]
    rw [div_eq_div_iff hd (by norm_num)]
    unfold uStar
    nlinarith
  · simp only [q2R, q2Star2d]
    rw [div_eq_div_iff hd2 (by norm_num)]
    unfold uStar
    nlinarith

/-- Explicit convex decomposition in `P₀`: for `0 ≤ u ≤ u*`, every `q₃ ∈ P₀` with
`det3 (u, 0) q₃ r₁ ≥ 0` lies in `conv{(u, 0), (1, 0), q3S u}`. -/
theorem q3_decomp_P0 {u : ℝ} (_hu0 : 0 ≤ u) (hu : u ≤ uStar) {q3 : ℝ × ℝ}
    (hq3 : q3 ∈ polyP0) (hdet : 0 ≤ det3 (u, 0) q3 r1_2d) :
    ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
      l0 * u + l1 * 1 + l2 * (q3S u).1 = q3.1 ∧
      l0 * 0 + l1 * 0 + l2 * (q3S u).2 = q3.2 := by
  rcases hq3 with ⟨hx0, hy0, hx1, _⟩
  have hu35 : u < 3 / 5 := lt_of_le_of_lt hu uStar_bounds.2
  have h1u : 0 < 1 - u := by linarith
  have h34u : 0 < 3 - 4 * u := by linarith
  rw [det3_apply] at hdet
  simp only [r1_2d] at hdet
  let l0 : ℝ := (1 - q3.1) / (1 - u)
  let l1 : ℝ := (q3.1 - u - 2 * (3 - 4 * u) * q3.2) / (1 - u)
  let l2 : ℝ := 2 * (3 - 4 * u) * q3.2 / (1 - u)
  refine ⟨l0, l1, l2, div_nonneg (by linarith) h1u.le, div_nonneg (by linarith) h1u.le,
    div_nonneg (by nlinarith) h1u.le, ?_, ?_, ?_⟩
  · dsimp only [l0, l1, l2]; grind
  · dsimp only [l0, l1, l2, q3S]; grind
  · dsimp only [l0, l1, l2, q3S]; grind

/-- Explicit convex decomposition in `P₀`: for `0 ≤ u ≤ u*`, every `q₂ ∈ P₀` with
`det3 q₂ (u, 0) r₃ ≥ 0` lies in `conv{(u, 0), (0, 0), (0, 1), q2R u}` with weight `m₁ = 0` on
`(0, 0)` whenever `u = 0`. -/
theorem q2_decomp_P0 {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ uStar) {q2 : ℝ × ℝ}
    (hq2 : q2 ∈ polyP0) (hdet : 0 ≤ det3 q2 (u, 0) r3_2d) :
    ∃ m0 m1 m2 m3 : ℝ, 0 ≤ m0 ∧ 0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ m3 ∧
      (u = 0 → m1 = 0) ∧ m0 + m1 + m2 + m3 = 1 ∧
      m0 * u + m1 * 0 + m2 * 0 + m3 * (q2R u).1 = q2.1 ∧
      m0 * 0 + m1 * 0 + m2 * 1 + m3 * (q2R u).2 = q2.2 := by
  rcases hq2 with ⟨hx0, hy0, hx1, hxy⟩
  have hu35 : u < 3 / 5 := lt_of_le_of_lt hu uStar_bounds.2
  by_cases hsplit : q2.1 + u * q2.2 ≤ u
  · by_cases hu_eq : u = 0
    · subst hu_eq
      have hq2x : q2.1 = 0 := by linarith
      have hq2y1 : q2.2 ≤ 1 := by linarith
      refine ⟨1 - q2.2, 0, q2.2, 0, by linarith, le_rfl, hy0, le_rfl, fun _ => rfl,
        by ring, ?_, ?_⟩ <;> simp [hq2x]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
      refine ⟨q2.1 / u, (u - q2.1 - u * q2.2) / u, q2.2, 0,
        div_nonneg hx0 hu_pos.le, div_nonneg (by linarith) hu_pos.le, hy0, le_rfl,
        fun h => absurd h hu_eq, ?_, ?_, ?_⟩
      · grind
      · grind
      · ring
  · push Not at hsplit
    have h65 : 0 < 6 - 5 * u := by linarith
    have h2u : 0 < 2 - u := by linarith
    have h20 : 0 < 20 - 11 * u := by linarith
    have hprod : (6 - 5 * u) * (2 - u) ≠ 0 := mul_ne_zero h65.ne' h2u.ne'
    have h2_20 : 2 * (20 - 11 * u) ≠ 0 := mul_ne_zero (by norm_num) h20.ne'
    have hdet_eq : det3 q2 (u, 0) r3_2d = (3 / 11 - u) * q2.2 - (17 / 22) * (q2.1 - u) := by
      rw [det3_apply]; simp only [r3_2d]; ring
    let m0 : ℝ := (2 - q2.1 - 2 * q2.2) / (2 - u)
    let m2 : ℝ := 22 * det3 q2 (u, 0) r3_2d / (6 - 5 * u)
    let m3 : ℝ := 2 * (20 - 11 * u) * (q2.1 + u * q2.2 - u) / ((6 - 5 * u) * (2 - u))
    have hm0' : m0 * (2 - u) = 2 - q2.1 - 2 * q2.2 := div_mul_cancel₀ _ h2u.ne'
    have hm2' : m2 * (6 - 5 * u) = 22 * det3 q2 (u, 0) r3_2d := div_mul_cancel₀ _ h65.ne'
    have hm3' : m3 * ((6 - 5 * u) * (2 - u)) = 2 * (20 - 11 * u) * (q2.1 + u * q2.2 - u) :=
      div_mul_cancel₀ _ hprod
    have hxR' : (q2R u).1 * (20 - 11 * u) = 6 - 5 * u := div_mul_cancel₀ _ h20.ne'
    have hyR' : (q2R u).2 * (2 * (20 - 11 * u)) = 17 * (2 - u) := div_mul_cancel₀ _ h2_20
    refine ⟨m0, 0, m2, m3,
      div_nonneg (by linarith) h2u.le, le_rfl,
      div_nonneg (by linarith) h65.le,
      div_nonneg (by nlinarith) (mul_nonneg h65.le h2u.le), fun _ => rfl, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hprod
      calc
        (m0 + 0 + m2 + m3) * ((6 - 5 * u) * (2 - u))
            = (m0 * (2 - u)) * (6 - 5 * u) + (m2 * (6 - 5 * u)) * (2 - u) +
                m3 * ((6 - 5 * u) * (2 - u)) := by ring
        _ = (2 - q2.1 - 2 * q2.2) * (6 - 5 * u) + (22 * det3 q2 (u, 0) r3_2d) * (2 - u) +
              2 * (20 - 11 * u) * (q2.1 + u * q2.2 - u) := by rw [hm0', hm2', hm3']
        _ = 1 * ((6 - 5 * u) * (2 - u)) := by rw [hdet_eq]; ring
    · apply mul_right_cancel₀ (mul_ne_zero hprod h20.ne')
      calc
        (m0 * u + 0 * 0 + m2 * 0 + m3 * (q2R u).1) * (((6 - 5 * u) * (2 - u)) * (20 - 11 * u))
            = (m0 * (2 - u)) * u * (6 - 5 * u) * (20 - 11 * u) +
                (m3 * ((6 - 5 * u) * (2 - u))) * ((q2R u).1 * (20 - 11 * u)) := by ring
        _ = (2 - q2.1 - 2 * q2.2) * u * (6 - 5 * u) * (20 - 11 * u) +
              (2 * (20 - 11 * u) * (q2.1 + u * q2.2 - u)) * (6 - 5 * u) := by rw [hm0', hm3', hxR']
        _ = q2.1 * (((6 - 5 * u) * (2 - u)) * (20 - 11 * u)) := by ring
    · apply mul_right_cancel₀ (mul_ne_zero hprod h2_20)
      calc
        (m0 * 0 + 0 * 0 + m2 * 1 + m3 * (q2R u).2) *
              (((6 - 5 * u) * (2 - u)) * (2 * (20 - 11 * u)))
            = (m2 * (6 - 5 * u)) * (2 - u) * (2 * (20 - 11 * u)) +
                (m3 * ((6 - 5 * u) * (2 - u))) * ((q2R u).2 * (2 * (20 - 11 * u))) := by ring
        _ = (22 * det3 q2 (u, 0) r3_2d) * (2 - u) * (2 * (20 - 11 * u)) +
              (2 * (20 - 11 * u) * (q2.1 + u * q2.2 - u)) * (17 * (2 - u)) := by
              rw [hm2', hm3', hyR']
        _ = q2.2 * (((6 - 5 * u) * (2 - u)) * (2 * (20 - 11 * u))) := by rw [hdet_eq]; ring

/-- Exact closed-form evaluation of the critical `(q3S u, q2R u)` determinant on `P₀`,
eliminating the `u = 5 / 8` pole via strictly positive denominators `3 - 4u > 0` and `20 - 11u > 0`. -/
theorem det3_q3S_q2R_r2 (u : ℝ) (h34 : 3 - 4 * u ≠ 0) (h20 : 20 - 11 * u ≠ 0) :
    det3 (q3S u) (q2R u) r2_2d =
      -(15 / 8) * (u ^ 2 - 4 * u + 2) / ((3 - 4 * u) * (20 - 11 * u)) := by
  simp only [det3_apply, q3S, q2R, r2_2d]
  grind

private theorem nonpos_sum11_eq_zero
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℝ}
    (h1 : a1 ≤ 0) (h2 : a2 ≤ 0) (h3 : a3 ≤ 0) (h4 : a4 ≤ 0) (h5 : a5 ≤ 0)
    (h6 : a6 ≤ 0) (h7 : a7 ≤ 0) (h8 : a8 ≤ 0) (h9 : a9 ≤ 0) (h10 : a10 ≤ 0) (h11 : a11 ≤ 0)
    (hs : 0 ≤ a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧
    a6 = 0 ∧ a7 = 0 ∧ a8 = 0 ∧ a9 = 0 ∧ a10 = 0 ∧ a11 = 0 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem p0_pair_signs {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ uStar) :
    det3 (u, 0) (0, 0) r2_2d = -(1 / 2) * u ∧
    det3 (u, 0) (0, 1) r2_2d < 0 ∧
    det3 (u, 0) (q2R u) r2_2d < 0 ∧
    det3 (1, 0) (u, 0) r2_2d < 0 ∧
    det3 (1, 0) (0, 0) r2_2d < 0 ∧
    det3 (1, 0) (0, 1) r2_2d < 0 ∧
    det3 (1, 0) (q2R u) r2_2d < 0 ∧
    det3 (q3S u) (u, 0) r2_2d < 0 ∧
    det3 (q3S u) (0, 0) r2_2d < 0 ∧
    det3 (q3S u) (0, 1) r2_2d < 0 ∧
    det3 (q3S u) (q2R u) r2_2d ≤ 0 := by
  have hu35 : u < 3 / 5 := lt_of_le_of_lt hu uStar_bounds.2
  have h34 : 0 < 3 - 4 * u := by linarith
  have h20 : 0 < 20 - 11 * u := by linarith
  have hq_nn : 0 ≤ u ^ 2 - 4 * u + 2 := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [uStar_quad]
    · exact (quad_pos_of_lt_uStar hlt).le
  refine ⟨by simp [det3_apply, r2_2d]; ring,
    by simp [det3_apply, r2_2d]; linarith, ?_,
    by simp [det3_apply, r2_2d]; linarith,
    by simp [det3_apply, r2_2d],
    by simp [det3_apply, r2_2d]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : det3 (u, 0) (q2R u) r2_2d = -(3 / 8) * (2 - u) * (13 - 8 * u) / (20 - 11 * u) := by
      simp only [det3_apply, q2R, r2_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by nlinarith) h20
  · have heq : det3 (1, 0) (q2R u) r2_2d = (-22 + 7 * u) / (8 * (20 - 11 * u)) := by
      simp only [det3_apply, q2R, r2_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · have heq : det3 (q3S u) (u, 0) r2_2d = -(3 / 8) * (1 - u) := by
      simp only [det3_apply, q3S, r2_2d]; grind
    rw [heq]; linarith
  · have heq : det3 (q3S u) (0, 0) r2_2d = (-9 + 13 * u) / (8 * (3 - 4 * u)) := by
      simp only [det3_apply, q3S, r2_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · have heq : det3 (q3S u) (0, 1) r2_2d = (-3 + 5 * u) / (8 * (3 - 4 * u)) := by
      simp only [det3_apply, q3S, r2_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [det3_q3S_q2R_r2 u h34.ne' h20.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_nonneg h34.le h20.le)

/-- **Self-contained `0`-BB Lemma 5 + `P₀` uniqueness (oriented):**
for any `0 ≤ u ≤ 1` and `q₂, q₃ ∈ P₀` with anti-clockwise `det3 (u, 0) q₃ q₂ > 0` containing
`r₁, r₂, r₃`, we must have `2 - √2 ≤ u`, and equality `u = 2 - √2` forces `q₃ = q₃*` and `q₂ = q₂*`. -/
theorem lemma5_nested_triangle_P0_oriented {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {q2 q3 : ℝ × ℝ} (hq2 : q2 ∈ polyP0) (hq3 : q3 ∈ polyP0)
    (hccw : 0 < det3 (u, 0) q3 q2)
    (hr1 : InTriangle (u, 0) q3 q2 r1_2d)
    (hr2 : InTriangle (u, 0) q3 q2 r2_2d)
    (hr3 : InTriangle (u, 0) q3 q2 r3_2d) :
    uStar ≤ u ∧ (u = uStar → q3 = q3Star2d ∧ q2 = q2Star2d) := by
  have hstep : ∀ (hu : u ≤ uStar), u = uStar ∧ q3 = q3Star2d ∧ q2 = q2Star2d := by
    intro hu
    have hu35 : u < 3 / 5 := lt_of_le_of_lt hu uStar_bounds.2
    have h34 : 0 < 3 - 4 * u := by linarith
    have h20 : 0 < 20 - 11 * u := by linarith
    have he1 : 0 ≤ det3 (u, 0) q3 r1_2d := (det3_tri_edges_nonneg hccw.le hr1).1
    have he2 : 0 ≤ det3 q3 q2 r2_2d := (det3_tri_edges_nonneg hccw.le hr2).2.1
    have he3 : 0 ≤ det3 q2 (u, 0) r3_2d := (det3_tri_edges_nonneg hccw.le hr3).2.2
    rcases q3_decomp_P0 hu0 hu hq3 he1 with ⟨l0, l1, l2, hl0, hl1, hl2, hl, hpx, hpy⟩
    rcases q2_decomp_P0 hu0 hu hq2 he3 with ⟨m0, m1, m2, m3, hm0, hm1, hm2, hm3, hm1_0, hm, hqx, hqy⟩
    have hbil := det3_bilinear_3x4 (u, 0) (1, 0) (q3S u) (u, 0) (0, 0) (0, 1) (q2R u) q3 q2 r2_2d
      hl hm hpx hpy hqx hqy
    rw [det3_self_ab, mul_zero, zero_add] at hbil
    rcases p0_pair_signs hu0 hu with ⟨d01, d02, d03, d10, d11, d12, d13, d20, d21, d22, d23_le⟩
    have h01_le : det3 (u, 0) (0, 0) r2_2d ≤ 0 := by rw [d01]; linarith
    rcases nonpos_sum11_eq_zero
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 hm1) h01_le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 hm2) d02.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 hm3) d03.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm0) d10.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm1) d11.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm2) d12.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm3) d13.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm0) d20.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm1) d21.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm2) d22.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm3) d23_le)
      (by linarith) with ⟨z01, z02, z03, z10, z11, z12, z13, z20, z21, z22, z23⟩
    have hl1_eq : l1 = 0 := by
      have p0 : l1 * m0 = 0 := (mul_eq_zero.mp z10).resolve_right d10.ne
      have p1 : l1 * m1 = 0 := (mul_eq_zero.mp z11).resolve_right d11.ne
      have p2 : l1 * m2 = 0 := (mul_eq_zero.mp z12).resolve_right d12.ne
      have p3 : l1 * m3 = 0 := (mul_eq_zero.mp z13).resolve_right d13.ne
      have : l1 * (m0 + m1 + m2 + m3) = 0 := by linarith
      rwa [hm, mul_one] at this
    have hm2_eq : m2 = 0 := by
      have p0 : l0 * m2 = 0 := (mul_eq_zero.mp z02).resolve_right d02.ne
      have p1 : l1 * m2 = 0 := (mul_eq_zero.mp z12).resolve_right d12.ne
      have p2 : l2 * m2 = 0 := (mul_eq_zero.mp z22).resolve_right d22.ne
      have : (l0 + l1 + l2) * m2 = 0 := by linarith
      rwa [hl, one_mul] at this
    have hm1_eq : m1 = 0 := by
      by_cases hu_eq : u = 0
      · exact hm1_0 hu_eq
      · have d01_lt : det3 (u, 0) (0, 0) r2_2d < 0 := by
          rw [d01]; have : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq); linarith
        have p0 : l0 * m1 = 0 := (mul_eq_zero.mp z01).resolve_right d01_lt.ne
        have p1 : l1 * m1 = 0 := (mul_eq_zero.mp z11).resolve_right d11.ne
        have p2 : l2 * m1 = 0 := (mul_eq_zero.mp z21).resolve_right d21.ne
        have : (l0 + l1 + l2) * m1 = 0 := by linarith
        rwa [hl, one_mul] at this
    have hl0m3 : l0 * m3 = 0 := (mul_eq_zero.mp z03).resolve_right d03.ne
    have hl2m0 : l2 * m0 = 0 := (mul_eq_zero.mp z20).resolve_right d20.ne
    have hl2_eq1 : l2 = 1 := by
      rcases mul_eq_zero.mp hl2m0 with hl20 | hm00
      · exfalso
        have hl01 : l0 = 1 := by linarith
        have hq3_eq : q3 = (u, 0) := by
          ext
          · rw [← hpx, hl01, hl1_eq, hl20]; ring
          · rw [← hpy, hl01, hl1_eq, hl20]; ring
        rw [hq3_eq, det3_self_ab] at hccw
        linarith
      · have hm31 : m3 = 1 := by linarith
        have hl00 : l0 = 0 := by rwa [hm31, mul_one] at hl0m3
        linarith
    have hm3_eq1 : m3 = 1 := by
      have hm00 : m0 = 0 := by rwa [hl2_eq1, one_mul] at hl2m0
      linarith
    have hd23_zero : det3 (q3S u) (q2R u) r2_2d = 0 := by
      rwa [hl2_eq1, hm3_eq1, one_mul, one_mul] at z23
    have hu_eq : u = uStar := by
      by_contra hne
      have hlt : u < uStar := lt_of_le_of_ne hu hne
      have hqp := quad_pos_of_lt_uStar hlt
      have hneg : det3 (q3S u) (q2R u) r2_2d < 0 := by
        rw [det3_q3S_q2R_r2 u h34.ne' h20.ne']
        exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos h34 h20)
      linarith
    have hq3_eq : q3 = q3Star2d := by
      have hl00 : l0 = 0 := by linarith
      rw [← q3S_uStar, ← hu_eq]
      ext
      · rw [← hpx, hl00, hl1_eq, hl2_eq1]; ring
      · rw [← hpy, hl00, hl1_eq, hl2_eq1]; ring
    have hq2_eq : q2 = q2Star2d := by
      have hm00 : m0 = 0 := by linarith
      rw [← q2R_uStar, ← hu_eq]
      ext
      · rw [← hqx, hm00, hm1_eq, hm2_eq, hm3_eq1]; ring
      · rw [← hqy, hm00, hm1_eq, hm2_eq, hm3_eq1]; ring
    exact ⟨hu_eq, hq3_eq, hq2_eq⟩
  refine ⟨?_, fun hu => (hstep hu.le).2⟩
  by_contra hlt
  push Not at hlt
  have heq := (hstep hlt.le).1
  linarith

/-- **Unoriented `0`-BB Lemma 5 + `P₀` vertex uniqueness:**
handles both orientations of `(u, 0), q₂, q₃` (non-degeneracy comes automatically from
`det3 r₁ r₂ r₃ = 63 / 352 ≠ 0`). -/
theorem lemma5_nested_triangle_P0 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {q2 q3 : ℝ × ℝ} (hq2 : q2 ∈ polyP0) (hq3 : q3 ∈ polyP0)
    (hne : det3 (u, 0) q2 q3 ≠ 0)
    (hr1 : InTriangle (u, 0) q2 q3 r1_2d)
    (hr2 : InTriangle (u, 0) q2 q3 r2_2d)
    (hr3 : InTriangle (u, 0) q2 q3 r3_2d) :
    uStar ≤ u ∧
      (u = uStar → (q2 = q2Star2d ∧ q3 = q3Star2d) ∨ (q2 = q3Star2d ∧ q3 = q2Star2d)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hccw : 0 < det3 (u, 0) q3 q2 := by rw [det3_swap_bc]; linarith
    rcases lemma5_nested_triangle_P0_oriented hu0 hu1 hq2 hq3 hccw
      (inTriangle_swap_bc hr1) (inTriangle_swap_bc hr2) (inTriangle_swap_bc hr3) with ⟨hge, huniq⟩
    exact ⟨hge, fun hu => Or.inl ⟨(huniq hu).2, (huniq hu).1⟩⟩
  · rcases lemma5_nested_triangle_P0_oriented hu0 hu1 hq3 hq2 hgt hr1 hr2 hr3 with ⟨hge, huniq⟩
    exact ⟨hge, fun hu => Or.inr ⟨(huniq hu).1, (huniq hu).2⟩⟩

/-! ## Section 3: `0`-BB Bilinear Nested-Triangle Theorem on `P₁` (`Lemma 6` & `Prop. 16` Half 2) -/

/-- Supporting boundary point `q₅ˢ(u)` on the upper edge `2x + 7z = 8` of `P₁` collinear with
`(u, 0)` and `r₄ = (2, 1/2)` (positive denominator `15 - 4u > 0` on `[u*, 1]`). -/
noncomputable def q5S (u : ℝ) : ℝ × ℝ := ((32 - 9 * u) / (15 - 4 * u), 2 * (4 - u) / (15 - 4 * u))

/-- Supporting boundary point `q₄ᴿ(u)` on the left edge `x = 0` of `P₁` collinear with `(u, 0)`
and `r₆ = (1/6, 7/12)` (positive denominator `6u - 1 > 0` on `[u*, 1]`). -/
noncomputable def q4R (u : ℝ) : ℝ × ℝ := (0, 7 * u / (2 * (6 * u - 1)))

/-- At `u = u*`, `q5S u* = q5Star2d`. -/
theorem q5S_uStar : q5S uStar = q5Star2d := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd : 15 - 4 * uStar ≠ 0 := by linarith [uStar_bounds.2]
  ext
  · simp only [q5S, q5Star2d]
    rw [div_eq_div_iff hd (by norm_num)]
    unfold uStar
    nlinarith
  · simp only [q5S, q5Star2d]
    rw [div_eq_div_iff hd (by norm_num)]
    unfold uStar
    nlinarith

/-- At `u = u*`, `q4R u* = q4Star2d`. -/
theorem q4R_uStar : q4R uStar = q4Star2d := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd : 2 * (6 * uStar - 1) ≠ 0 := by linarith [uStar_bounds.1]
  ext
  · rfl
  · simp only [q4R, q4Star2d]
    rw [div_eq_div_iff hd (by norm_num)]
    unfold uStar
    nlinarith

/-- Explicit convex decomposition in `P₁`: for `u* ≤ u ≤ 1`, every `q₅ ∈ P₁` with
`det3 (u, 0) q₅ r₄ ≥ 0` lies in `conv{(u, 0), (1, 0), (9/4, 1/2), q5S u}` with weight `l₁ = 0` on
`(1, 0)` whenever `u = 1`. -/
theorem q5_decomp_P1 {u : ℝ} (hu : uStar ≤ u) (hu1 : u ≤ 1) {q5 : ℝ × ℝ}
    (hq5 : q5 ∈ polyP1) (hdet : 0 ≤ det3 (u, 0) q5 r4_2d) :
    ∃ l0 l1 l2 l3 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      (u = 1 → l1 = 0) ∧ l0 + l1 + l2 + l3 = 1 ∧
      l0 * u + l1 * 1 + l2 * (9 / 4 : ℝ) + l3 * (q5S u).1 = q5.1 ∧
      l0 * 0 + l1 * 0 + l2 * (1 / 2 : ℝ) + l3 * (q5S u).2 = q5.2 := by
  rcases hq5 with ⟨hx0, hz0, h1, h2⟩
  have h15 : 0 < 15 - 4 * u := by linarith
  have h4u : 0 < 4 - u := by linarith
  by_cases hsplit : (9 / 4 - u) * q5.2 - (1 / 2) * (q5.1 - u) ≤ 0
  · by_cases hu_eq : u = 1
    · subst hu_eq
      have heq_edge : 2 * q5.1 - 5 * q5.2 = 2 := by linarith
      have hz_le : q5.2 ≤ 1 / 2 := by linarith
      refine ⟨1 - 2 * q5.2, 0, 2 * q5.2, 0, by linarith, le_rfl, by linarith, le_rfl,
        fun _ => rfl, by ring, by linarith, by ring⟩
    · have h1u : 0 < 1 - u := lt_of_le_of_ne (by linarith) (fun h => hu_eq (by linarith))
      let l0 : ℝ := (2 - 2 * q5.1 + 5 * q5.2) / (2 * (1 - u))
      let l1 : ℝ := (2 * (q5.1 - u) - (9 - 4 * u) * q5.2) / (2 * (1 - u))
      let l2 : ℝ := 2 * q5.2
      refine ⟨l0, l1, l2, 0,
        div_nonneg (by linarith) (by linarith),
        div_nonneg (by linarith) (by linarith),
        by linarith, le_rfl, fun h => absurd h hu_eq, ?_, ?_, ?_⟩
      · dsimp only [l0, l1, l2]; grind
      · dsimp only [l0, l1, l2]; grind
      · dsimp only [l0, l1, l2]; ring
  · push Not at hsplit
    let D : ℝ := (4 - u) / (2 * (15 - 4 * u))
    have hD : 0 < D := by dsimp only [D]; positivity
    have hdet_eq : det3 (u, 0) q5 r4_2d = (q5.1 - u) * (1 / 2) - q5.2 * (2 - u) := by
      rw [det3_apply]; simp only [r4_2d]; ring
    let l0 : ℝ := ((8 - 2 * q5.1 - 7 * q5.2) / (4 * (15 - 4 * u))) / D
    let l2 : ℝ := ((4 * (4 - u) / (15 - 4 * u)) * det3 (u, 0) q5 r4_2d) / D
    let l3 : ℝ := ((9 / 4 - u) * q5.2 - (1 / 2) * (q5.1 - u)) / D
    refine ⟨l0, 0, l2, l3,
      div_nonneg (div_nonneg (by linarith) (by linarith)) hD.le, le_rfl,
      div_nonneg (mul_nonneg (by positivity) hdet) hD.le,
      div_nonneg hsplit.le hD.le, fun _ => rfl, ?_, ?_, ?_⟩
    · dsimp only [l0, l2, l3, D]; rw [hdet_eq]; grind
    · dsimp only [l0, l2, l3, D, q5S]; rw [hdet_eq]; grind
    · dsimp only [l0, l2, l3, D, q5S]; rw [hdet_eq]; grind

/-- Explicit convex decomposition in `P₁`: for `u* ≤ u ≤ 1`, every `q₄ ∈ P₁` with
`det3 q₄ (u, 0) r₆ ≥ 0` lies in `conv{(u, 0), (0, 0), q4R u}`. -/
theorem q4_decomp_P1 {u : ℝ} (hu : uStar ≤ u) {q4 : ℝ × ℝ}
    (hq4 : q4 ∈ polyP1) (hdet : 0 ≤ det3 q4 (u, 0) r6_2d) :
    ∃ m0 m1 m2 : ℝ, 0 ≤ m0 ∧ 0 ≤ m1 ∧ 0 ≤ m2 ∧ m0 + m1 + m2 = 1 ∧
      m0 * u + m1 * 0 + m2 * (q4R u).1 = q4.1 ∧
      m0 * 0 + m1 * 0 + m2 * (q4R u).2 = q4.2 := by
  rcases hq4 with ⟨hx0, hz0, _, _⟩
  have hu23 : 23 / 40 < u := lt_of_lt_of_le uStar_bounds.1 hu
  have hu_pos : 0 < u := by linarith
  have h6u : 0 < 6 * u - 1 := by linarith
  have hdet_eq : det3 q4 (u, 0) r6_2d = (1 / 6 - u) * q4.2 - (7 / 12) * (q4.1 - u) := by
    rw [det3_apply]; simp only [r6_2d]; ring
  let m0 : ℝ := q4.1 / u
  let m1 : ℝ := (7 * (u - q4.1) - 2 * (6 * u - 1) * q4.2) / (7 * u)
  let m2 : ℝ := 2 * (6 * u - 1) * q4.2 / (7 * u)
  refine ⟨m0, m1, m2,
    div_nonneg hx0 hu_pos.le,
    div_nonneg (by linarith) (by linarith),
    div_nonneg (by nlinarith) (by linarith), ?_, ?_, ?_⟩
  · dsimp only [m0, m1, m2]; grind
  · dsimp only [m0, m1, m2, q4R]; grind
  · dsimp only [m0, m1, m2, q4R]; grind

/-- Exact closed-form evaluation of the critical `(q5S u, q4R u)` determinant on `P₁`,
with strictly positive denominators `15 - 4u > 0` and `6u - 1 > 0` on `[u*, 1]`. -/
theorem det3_q5S_q4R_r5 (u : ℝ) (h15 : 15 - 4 * u ≠ 0) (h6u : 6 * u - 1 ≠ 0) :
    det3 (q5S u) (q4R u) r5_2d =
      10 * (u ^ 2 - 4 * u + 2) / ((15 - 4 * u) * (6 * u - 1)) := by
  simp only [det3_apply, q5S, q4R, r5_2d]
  grind

private theorem p1_pair_signs {u : ℝ} (hu : uStar ≤ u) (hu1 : u ≤ 1) :
    det3 (u, 0) (0, 0) r5_2d < 0 ∧
    det3 (u, 0) (q4R u) r5_2d < 0 ∧
    det3 (1, 0) (u, 0) r5_2d = -(3 / 4) * (1 - u) ∧
    det3 (1, 0) (0, 0) r5_2d < 0 ∧
    det3 (1, 0) (q4R u) r5_2d < 0 ∧
    det3 (9 / 4, 1 / 2) (u, 0) r5_2d < 0 ∧
    det3 (9 / 4, 1 / 2) (0, 0) r5_2d < 0 ∧
    det3 (9 / 4, 1 / 2) (q4R u) r5_2d < 0 ∧
    det3 (q5S u) (u, 0) r5_2d < 0 ∧
    det3 (q5S u) (0, 0) r5_2d < 0 ∧
    det3 (q5S u) (q4R u) r5_2d ≤ 0 := by
  have hu23 : 23 / 40 < u := lt_of_lt_of_le uStar_bounds.1 hu
  have h15 : 0 < 15 - 4 * u := by linarith
  have h6u : 0 < 6 * u - 1 := by linarith
  have hq_np : u ^ 2 - 4 * u + 2 ≤ 0 := by
    rcases eq_or_lt_of_le hu with rfl | hgt
    · rw [uStar_quad]
    · exact (quad_neg_of_gt_uStar hgt hu1).le
  refine ⟨by simp [det3_apply, r5_2d]; linarith, ?_,
    by simp [det3_apply, r5_2d]; ring,
    by simp [det3_apply, r5_2d], ?_,
    by simp [det3_apply, r5_2d]; linarith,
    by simp [det3_apply, r5_2d]; norm_num, ?_, ?_, ?_, ?_⟩
  · have heq : det3 (u, 0) (q4R u) r5_2d = -(u * (1 + u)) / (6 * u - 1) := by
      simp only [det3_apply, q4R, r5_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by nlinarith) h6u
  · have heq : det3 (1, 0) (q4R u) r5_2d = (3 - 11 * u) / (4 * (6 * u - 1)) := by
      simp only [det3_apply, q4R, r5_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · have heq : det3 (9 / 4, 1 / 2) (q4R u) r5_2d = (23 - 40 * u) / (16 * (6 * u - 1)) := by
      simp only [det3_apply, q4R, r5_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · have heq : det3 (q5S u) (u, 0) r5_2d = -((4 - u) * (5 - u)) / (15 - 4 * u) := by
      simp only [det3_apply, q5S, r5_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by nlinarith) h15
  · have heq : det3 (q5S u) (0, 0) r5_2d = (-80 + 23 * u) / (4 * (15 - 4 * u)) := by
      simp only [det3_apply, q5S, r5_2d]; grind
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [det3_q5S_q4R_r5 u h15.ne' h6u.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_nonneg h15.le h6u.le)

/-- **Self-contained `0`-BB Lemma 6 + `P₁` uniqueness (oriented):**
for any `0 ≤ u ≤ 1` and `q₄, q₅ ∈ P₁` with anti-clockwise `det3 (u, 0) q₅ q₄ > 0` containing
`r₄, r₅, r₆`, we must have `u ≤ 2 - √2`, and equality `u = 2 - √2` forces `q₅ = q₅*` and `q₄ = q₄*`. -/
theorem lemma6_nested_triangle_P1_oriented {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {q4 q5 : ℝ × ℝ} (hq4 : q4 ∈ polyP1) (hq5 : q5 ∈ polyP1)
    (hccw : 0 < det3 (u, 0) q5 q4)
    (hr4 : InTriangle (u, 0) q5 q4 r4_2d)
    (hr5 : InTriangle (u, 0) q5 q4 r5_2d)
    (hr6 : InTriangle (u, 0) q5 q4 r6_2d) :
    u ≤ uStar ∧ (u = uStar → q5 = q5Star2d ∧ q4 = q4Star2d) := by
  have hstep : ∀ (hu : uStar ≤ u), u = uStar ∧ q5 = q5Star2d ∧ q4 = q4Star2d := by
    intro hu
    have hu23 : 23 / 40 < u := lt_of_lt_of_le uStar_bounds.1 hu
    have h15 : 0 < 15 - 4 * u := by linarith
    have h6u : 0 < 6 * u - 1 := by linarith
    have he4 : 0 ≤ det3 (u, 0) q5 r4_2d := (det3_tri_edges_nonneg hccw.le hr4).1
    have he5 : 0 ≤ det3 q5 q4 r5_2d := (det3_tri_edges_nonneg hccw.le hr5).2.1
    have he6 : 0 ≤ det3 q4 (u, 0) r6_2d := (det3_tri_edges_nonneg hccw.le hr6).2.2
    rcases q5_decomp_P1 hu hu1 hq5 he4 with
      ⟨l0, l1, l2, l3, hl0, hl1, hl2, hl3, hl1_1, hl, hpx, hpy⟩
    rcases q4_decomp_P1 hu hq4 he6 with ⟨m0, m1, m2, hm0, hm1, hm2, hm, hqx, hqy⟩
    have hbil := det3_bilinear_4x3 (u, 0) (1, 0) (9 / 4, 1 / 2) (q5S u) (u, 0) (0, 0) (q4R u)
      q5 q4 r5_2d hl hm hpx hpy hqx hqy
    rw [det3_self_ab, mul_zero, zero_add] at hbil
    rcases p1_pair_signs hu hu1 with ⟨d01, d02, d10, d11, d12, d20, d21, d22, d30, d31, d32_le⟩
    have d10_le : det3 (1, 0) (u, 0) r5_2d ≤ 0 := by rw [d10]; linarith
    rcases nonpos_sum11_eq_zero
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 hm1) d01.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 hm2) d02.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm0) d10_le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm1) d11.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl1 hm2) d12.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm0) d20.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm1) d21.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 hm2) d22.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl3 hm0) d30.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl3 hm1) d31.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl3 hm2) d32_le)
      (by linarith only [hbil, he5]) with ⟨z01, z02, z10, z11, z12, z20, z21, z22, z30, z31, z32⟩
    have hm1_eq : m1 = 0 := by
      have p0 : l0 * m1 = 0 := (mul_eq_zero.mp z01).resolve_right d01.ne
      have p1 : l1 * m1 = 0 := (mul_eq_zero.mp z11).resolve_right d11.ne
      have p2 : l2 * m1 = 0 := (mul_eq_zero.mp z21).resolve_right d21.ne
      have p3 : l3 * m1 = 0 := (mul_eq_zero.mp z31).resolve_right d31.ne
      have : (l0 + l1 + l2 + l3) * m1 = 0 := by linarith only [p0, p1, p2, p3]
      rwa [hl, one_mul] at this
    have hl2_eq : l2 = 0 := by
      have p0 : l2 * m0 = 0 := (mul_eq_zero.mp z20).resolve_right d20.ne
      have p1 : l2 * m1 = 0 := (mul_eq_zero.mp z21).resolve_right d21.ne
      have p2 : l2 * m2 = 0 := (mul_eq_zero.mp z22).resolve_right d22.ne
      have : l2 * (m0 + m1 + m2) = 0 := by linarith only [p0, p1, p2]
      rwa [hm, mul_one] at this
    have hl1_eq : l1 = 0 := by
      by_cases hu_eq : u = 1
      · exact hl1_1 hu_eq
      · have d10_lt : det3 (1, 0) (u, 0) r5_2d < 0 := by
          rw [d10]; have : u < 1 := lt_of_le_of_ne hu1 hu_eq; linarith only [this]
        have p0 : l1 * m0 = 0 := (mul_eq_zero.mp z10).resolve_right d10_lt.ne
        have p1 : l1 * m1 = 0 := (mul_eq_zero.mp z11).resolve_right d11.ne
        have p2 : l1 * m2 = 0 := (mul_eq_zero.mp z12).resolve_right d12.ne
        have : l1 * (m0 + m1 + m2) = 0 := by linarith only [p0, p1, p2]
        rwa [hm, mul_one] at this
    have hl0m2 : l0 * m2 = 0 := (mul_eq_zero.mp z02).resolve_right d02.ne
    have hl3m0 : l3 * m0 = 0 := (mul_eq_zero.mp z30).resolve_right d30.ne
    have hl3_eq1 : l3 = 1 := by
      rcases mul_eq_zero.mp hl3m0 with hl30 | hm00
      · exfalso
        have hl01 : l0 = 1 := by linarith only [hl, hl1_eq, hl2_eq, hl30]
        have hq5_eq : q5 = (u, 0) := by
          ext
          · rw [← hpx, hl01, hl1_eq, hl2_eq, hl30]; ring
          · rw [← hpy, hl01, hl1_eq, hl2_eq, hl30]; ring
        rw [hq5_eq, det3_self_ab] at hccw
        exact lt_irrefl 0 hccw
      · have hm21 : m2 = 1 := by linarith only [hm, hm00, hm1_eq]
        have hl00 : l0 = 0 := by rwa [hm21, mul_one] at hl0m2
        linarith only [hl, hl00, hl1_eq, hl2_eq]
    have hm2_eq1 : m2 = 1 := by
      have hm00 : m0 = 0 := by rwa [hl3_eq1, one_mul] at hl3m0
      linarith only [hm, hm00, hm1_eq]
    have hd32_zero : det3 (q5S u) (q4R u) r5_2d = 0 := by
      rwa [hl3_eq1, hm2_eq1, one_mul, one_mul] at z32
    have hu_eq : u = uStar := by
      by_contra hne
      have hgt : uStar < u := lt_of_le_of_ne hu (Ne.symm hne)
      have hqn := quad_neg_of_gt_uStar hgt hu1
      have hneg : det3 (q5S u) (q4R u) r5_2d < 0 := by
        rw [det3_q5S_q4R_r5 u h15.ne' h6u.ne']
        exact div_neg_of_neg_of_pos (by linarith only [hqn]) (mul_pos h15 h6u)
      exact hneg.ne hd32_zero
    have hq5_eq : q5 = q5Star2d := by
      have hl00 : l0 = 0 := by linarith only [hl, hl1_eq, hl2_eq, hl3_eq1]
      rw [← q5S_uStar, ← hu_eq]
      ext
      · rw [← hpx, hl00, hl1_eq, hl2_eq, hl3_eq1]; ring
      · rw [← hpy, hl00, hl1_eq, hl2_eq, hl3_eq1]; ring
    have hq4_eq : q4 = q4Star2d := by
      have hm00 : m0 = 0 := by linarith only [hm, hm1_eq, hm2_eq1]
      rw [← q4R_uStar, ← hu_eq]
      ext
      · rw [← hqx, hm00, hm1_eq, hm2_eq1]; ring
      · rw [← hqy, hm00, hm1_eq, hm2_eq1]; ring
    exact ⟨hu_eq, hq5_eq, hq4_eq⟩
  refine ⟨?_, fun hu => (hstep hu.ge).2⟩
  by_contra hgt
  push Not at hgt
  have heq := (hstep hgt.le).1
  linarith only [hgt, heq]

/-- **Unoriented `0`-BB Lemma 6 + `P₁` vertex uniqueness.** -/
theorem lemma6_nested_triangle_P1 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {q4 q5 : ℝ × ℝ} (hq4 : q4 ∈ polyP1) (hq5 : q5 ∈ polyP1)
    (hne : det3 (u, 0) q4 q5 ≠ 0)
    (hr4 : InTriangle (u, 0) q4 q5 r4_2d)
    (hr5 : InTriangle (u, 0) q4 q5 r5_2d)
    (hr6 : InTriangle (u, 0) q4 q5 r6_2d) :
    u ≤ uStar ∧
      (u = uStar → (q4 = q4Star2d ∧ q5 = q5Star2d) ∨ (q4 = q5Star2d ∧ q5 = q4Star2d)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hccw : 0 < det3 (u, 0) q5 q4 := by rw [det3_swap_bc]; linarith
    rcases lemma6_nested_triangle_P1_oriented hu0 hu1 hq4 hq5 hccw
      (inTriangle_swap_bc hr4) (inTriangle_swap_bc hr5) (inTriangle_swap_bc hr6) with ⟨hle, huniq⟩
    exact ⟨hle, fun hu => Or.inl ⟨(huniq hu).2, (huniq hu).1⟩⟩
  · rcases lemma6_nested_triangle_P1_oriented hu0 hu1 hq5 hq4 hgt hr4 hr5 hr6 with ⟨hle, huniq⟩
    exact ⟨hle, fun hu => Or.inr ⟨(huniq hu).1, (huniq hu).2⟩⟩

/-! ## Section 4: `Proposition 4(1)–(3)` and Full `Proposition 16` Uniqueness -/

/-- Column-support permutation helper: for a Type-1 matrix `L : Matrix (Fin 6) (Fin 5) ℝ`
(`k = 1, k₁ = 2, k₂ = 2`), produces a permutation `τ : Equiv.Perm (Fin 5)` placing the unique
`colSet0` column at index `0`, the two `colSet1` columns at `{1, 2}`, and the two `colSet2`
columns at `{3, 4}`. -/
private theorem exists_type1_perm {L : Matrix (Fin 6) (Fin 5) ℝ}
    (hk0 : (colSet0 L).card = 1) (hk1 : (colSet1 L).card = 2) (hk2 : (colSet2 L).card = 2) :
    ∃ τ : Equiv.Perm (Fin 5),
      τ 0 ∈ colSet0 L ∧ τ 1 ∈ colSet1 L ∧ τ 2 ∈ colSet1 L ∧
      τ 3 ∈ colSet2 L ∧ τ 4 ∈ colSet2 L := by
  classical
  rcases Finset.card_eq_one.mp hk0 with ⟨a0, ha0⟩
  rcases Finset.card_eq_two.mp hk1 with ⟨a1, a2, h12, ha12⟩
  rcases Finset.card_eq_two.mp hk2 with ⟨a3, a4, h34, ha34⟩
  have hmem0 : a0 ∈ colSet0 L := by rw [ha0]; simp
  have hmem1 : a1 ∈ colSet1 L := by rw [ha12]; simp
  have hmem2 : a2 ∈ colSet1 L := by rw [ha12]; simp
  have hmem3 : a3 ∈ colSet2 L := by rw [ha34]; simp
  have hmem4 : a4 ∈ colSet2 L := by rw [ha34]; simp
  have h01 : a0 ≠ a1 := fun h => by
    subst h
    have h0 := (Finset.mem_filter.mp hmem0).2.1
    have h1 := (Finset.mem_filter.mp hmem1).2.1
    linarith
  have h02 : a0 ≠ a2 := fun h => by
    subst h
    have h0 := (Finset.mem_filter.mp hmem0).2.1
    have h1 := (Finset.mem_filter.mp hmem2).2.1
    linarith
  have h03 : a0 ≠ a3 := fun h => by
    subst h
    have h0 := (Finset.mem_filter.mp hmem0).2.2
    have h1 := (Finset.mem_filter.mp hmem3).2.2
    linarith
  have h04 : a0 ≠ a4 := fun h => by
    subst h
    have h0 := (Finset.mem_filter.mp hmem0).2.2
    have h1 := (Finset.mem_filter.mp hmem4).2.2
    linarith
  have h13 : a1 ≠ a3 := fun h => by
    subst h
    have h1 := (Finset.mem_filter.mp hmem1).2.1
    have h3 := (Finset.mem_filter.mp hmem3).2.1
    linarith
  have h14 : a1 ≠ a4 := fun h => by
    subst h
    have h1 := (Finset.mem_filter.mp hmem1).2.1
    have h4 := (Finset.mem_filter.mp hmem4).2.1
    linarith
  have h23 : a2 ≠ a3 := fun h => by
    subst h
    have h2 := (Finset.mem_filter.mp hmem2).2.1
    have h3 := (Finset.mem_filter.mp hmem3).2.1
    linarith
  have h24 : a2 ≠ a4 := fun h => by
    subst h
    have h2 := (Finset.mem_filter.mp hmem2).2.1
    have h4 := (Finset.mem_filter.mp hmem4).2.1
    linarith
  let f : Fin 5 → Fin 5 := ![a0, a1, a2, a3, a4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    all_goals first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
      exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14 |
      exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34 |
      exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
      exact absurd hij.symm h04 | exact absurd hij.symm h12 | exact absurd hij.symm h13 |
      exact absurd hij.symm h14 | exact absurd hij.symm h23 | exact absurd hij.symm h24 |
      exact absurd hij.symm h34
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨τ, hmem0, hmem1, hmem2, hmem3, hmem4⟩

/-- **Left-factor uniqueness for Type-1 NMFs of `M'` (strengthening Proposition 4(1) & Prop. 16):**
in ANY Type-1 stochastic NMF `M' = L * R'`, the columns of `L` are a permutation of the columns
of `matW` (`∃ σ : Equiv.Perm (Fin 5), ∀ i j, L i j = matW i (σ j)`). -/
theorem prop16_type1_unique_L_of_M' {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R' : Matrix (Fin 5) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR' : IsStochasticMat R')
    (hmul : L * R' = matM'Real)
    (hk0 : (colSet0 L).card = 1) (hk1 : (colSet1 L).card = 2) (hk2 : (colSet2 L).card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j, L i j = matW i (σ j) := by
  classical
  rcases exists_type1_perm hk0 hk1 hk2 with ⟨τ, hτ0, hτ1, hτ2, hτ3, hτ4⟩
  let L' : Matrix (Fin 6) (Fin 5) ℝ := fun i j => L i (τ j)
  let R0_full : Matrix (Fin 5) (Fin 6) ℝ := fun j c => R' (τ j) c
  have hL'_stoch : IsStochasticMat L' := ⟨fun i j => hL.1 i (τ j), fun j => hL.2 (τ j)⟩
  have hmul' : L' * R0_full = matM'Real := by
    ext i c
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hmul i) c
    rw [Matrix.mul_apply] at h
    rw [← h]
    exact Fintype.sum_equiv τ (fun j => L' i j * R0_full j c) (fun j => L i j * R' j c)
      (fun _ => rfl)
  -- Columns 3, 4 have positive row 1, so R0_full 3 c = R0_full 4 c = 0 for c ∈ {0, 1, 2}.
  have hL'0 : L' 0 0 = 0 ∧ L' 1 0 = 0 := (Finset.mem_filter.mp hτ0).2
  have hL'1 : 0 < L' 0 1 ∧ L' 1 1 = 0 := (Finset.mem_filter.mp hτ1).2
  have hL'2 : 0 < L' 0 2 ∧ L' 1 2 = 0 := (Finset.mem_filter.mp hτ2).2
  have hL'3 : L' 0 3 = 0 ∧ 0 < L' 1 3 := (Finset.mem_filter.mp hτ3).2
  have hL'4 : L' 0 4 = 0 ∧ 0 < L' 1 4 := (Finset.mem_filter.mp hτ4).2
  have hR_zero_34 : ∀ c : Fin 3, R0_full 3 ⟨c.val, by omega⟩ = 0 ∧
      R0_full 4 ⟨c.val, by omega⟩ = 0 := fun c => by
    have hM1 : matM'Real 1 ⟨c.val, by omega⟩ = 0 := by
      fin_cases c <;> simp [matM'Real, ratMatToReal, matM']
    have hsum : (∑ j : Fin 5, L' 1 j * R0_full j ⟨c.val, by omega⟩) = 0 := by
      rw [← Matrix.mul_apply, hmul', hM1]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hL'_stoch.1 1 j) (hR'.1 (τ j) _)).mp hsum
    exact ⟨(mul_eq_zero.mp (hall 3 (Finset.mem_univ 3))).resolve_left hL'3.2.ne',
      (mul_eq_zero.mp (hall 4 (Finset.mem_univ 4))).resolve_left hL'4.2.ne'⟩
  have hR_zero_12 : ∀ c : Fin 3, R0_full 1 ⟨c.val + 3, by omega⟩ = 0 ∧
      R0_full 2 ⟨c.val + 3, by omega⟩ = 0 := fun c => by
    have hM0 : matM'Real 0 ⟨c.val + 3, by omega⟩ = 0 := by
      fin_cases c <;> simp [matM'Real, ratMatToReal, matM']
    have hsum : (∑ j : Fin 5, L' 0 j * R0_full j ⟨c.val + 3, by omega⟩) = 0 := by
      rw [← Matrix.mul_apply, hmul', hM0]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hL'_stoch.1 0 j) (hR'.1 (τ j) _)).mp hsum
    exact ⟨(mul_eq_zero.mp (hall 1 (Finset.mem_univ 1))).resolve_left hL'1.1.ne',
      (mul_eq_zero.mp (hall 2 (Finset.mem_univ 2))).resolve_left hL'2.1.ne'⟩
  -- Build the 3-column submatrices for P₀ ({0, 1, 2}) and P₁ ({0, 3, 4}):
  let L0 : Matrix (Fin 6) (Fin 3) ℝ := fun i k => L' i ⟨k.val, by omega⟩
  let R0 : Matrix (Fin 3) (Fin 3) ℝ := fun k c => R0_full ⟨k.val, by omega⟩ ⟨c.val, by omega⟩
  have hL0 : IsStochasticMat L0 := ⟨fun i k => hL'_stoch.1 i _, fun k => hL'_stoch.2 _⟩
  have hR0 : IsStochasticMat R0 := by
    refine ⟨fun k c => hR'.1 _ _, fun c => ?_⟩
    have hs := hR'.2 ⟨c.val, by omega⟩
    have hs' : (∑ j : Fin 5, R0_full j ⟨c.val, by omega⟩) = 1 := by
      rw [Fintype.sum_equiv τ (fun j => R0_full j ⟨c.val, by omega⟩)
        (fun j => R' j ⟨c.val, by omega⟩) (fun _ => rfl)]
      exact hs
    rcases hR_zero_34 c with ⟨hz3, hz4⟩
    simp only [Fin.sum_univ_five] at hs'
    simp only [Fin.sum_univ_three]
    change R0_full 0 ⟨c.val, by omega⟩ + R0_full 1 ⟨c.val, by omega⟩ +
      R0_full 2 ⟨c.val, by omega⟩ = 1
    linarith
  have hcov0 : ∀ i : Fin 6, ∀ c : Fin 3, (L0 * R0) i c = matM'Real i ⟨c.val, by omega⟩ := by
    intro i c
    have h := congrFun (congrFun hmul' i) ⟨c.val, by omega⟩
    rw [Matrix.mul_apply, Fin.sum_univ_five] at h
    rcases hR_zero_34 c with ⟨hz3, hz4⟩
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    change L' i 0 * R0_full 0 ⟨c.val, by omega⟩ + L' i 1 * R0_full 1 ⟨c.val, by omega⟩ +
      L' i 2 * R0_full 2 ⟨c.val, by omega⟩ = _
    rw [hz3, hz4, mul_zero, mul_zero, add_zero, add_zero] at h
    exact h
  let idx1 : Fin 3 → Fin 5 := ![0, 3, 4]
  let L1 : Matrix (Fin 6) (Fin 3) ℝ := fun i k => L' i (idx1 k)
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := fun k c => R0_full (idx1 k) ⟨c.val + 3, by omega⟩
  have hL1 : IsStochasticMat L1 := ⟨fun i k => hL'_stoch.1 i _, fun k => hL'_stoch.2 _⟩
  have hR1 : IsStochasticMat R1 := by
    refine ⟨fun k c => hR'.1 _ _, fun c => ?_⟩
    have hs := hR'.2 ⟨c.val + 3, by omega⟩
    have hs' : (∑ j : Fin 5, R0_full j ⟨c.val + 3, by omega⟩) = 1 := by
      rw [Fintype.sum_equiv τ (fun j => R0_full j ⟨c.val + 3, by omega⟩)
        (fun j => R' j ⟨c.val + 3, by omega⟩) (fun _ => rfl)]
      exact hs
    rcases hR_zero_12 c with ⟨hz1, hz2⟩
    simp only [Fin.sum_univ_five] at hs'
    simp only [Fin.sum_univ_three]
    change R0_full 0 ⟨c.val + 3, by omega⟩ + R0_full 3 ⟨c.val + 3, by omega⟩ +
      R0_full 4 ⟨c.val + 3, by omega⟩ = 1
    linarith
  have hcov1 : ∀ i : Fin 6, ∀ c : Fin 3, (L1 * R1) i c = matM'Real i ⟨c.val + 3, by omega⟩ := by
    intro i c
    have h := congrFun (congrFun hmul' i) ⟨c.val + 3, by omega⟩
    rw [Matrix.mul_apply, Fin.sum_univ_five] at h
    rcases hR_zero_12 c with ⟨hz1, hz2⟩
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    change L' i 0 * R0_full 0 ⟨c.val + 3, by omega⟩ + L' i 3 * R0_full 3 ⟨c.val + 3, by omega⟩ +
      L' i 4 * R0_full 4 ⟨c.val + 3, by omega⟩ = _
    rw [hz1, hz2, mul_zero, mul_zero] at h
    linarith
  -- Apply affine-span inversion on P₀ and P₁:
  rcases affineSpan_P0_of_cover L0 R0 hL0 hR0 hcov0 with ⟨_, hdet0_ne, hL0_aff, hpts0⟩
  rcases affineSpan_P1_of_cover L1 R1 hL1 hR1 hcov1 with ⟨_, hdet1_ne, hL1_aff, hpts1⟩
  let u : ℝ := (11 / 4 : ℝ) * L' 4 0
  have hq0_P0 : proj0 (fun i => L0 i 0) = (u, 0) := by
    ext <;> simp [proj0, L0, u, hL'0.1]
  have hq0_P1 : proj1 (fun i => L1 i 0) = (u, 0) := by
    ext <;> simp [proj1, L1, idx1, u, hL'0.2]
  have hu_bounds : 0 ≤ u ∧ u ≤ 1 := by
    have hmem := (hL0_aff 0).2
    rw [hq0_P0] at hmem
    exact ⟨hmem.1, hmem.2.2.1⟩
  let q2 := proj0 (fun i => L0 i 1)
  let q3 := proj0 (fun i => L0 i 2)
  let q4 := proj1 (fun i => L1 i 1)
  let q5 := proj1 (fun i => L1 i 2)
  have htri0 : ∀ c : Fin 3, InTriangle (u, 0) q2 q3 ((![r1_2d, r2_2d, r3_2d] : Fin 3 → ℝ × ℝ) c) :=
    fun c => by
      refine ⟨R0 0 c, R0 1 c, R0 2 c, hR0.1 0 c, hR0.1 1 c, hR0.1 2 c, ?_, ?_, ?_⟩
      · simpa [Fin.sum_univ_three] using hR0.2 c
      · have hx := (hpts0 c).1
        simp only [Fin.sum_univ_three] at hx
        simpa [hq0_P0, q2, q3] using hx
      · have hy := (hpts0 c).2
        simp only [Fin.sum_univ_three] at hy
        simpa [hq0_P0, q2, q3] using hy
  have htri1 : ∀ c : Fin 3, InTriangle (u, 0) q4 q5 ((![r4_2d, r5_2d, r6_2d] : Fin 3 → ℝ × ℝ) c) :=
    fun c => by
      refine ⟨R1 0 c, R1 1 c, R1 2 c, hR1.1 0 c, hR1.1 1 c, hR1.1 2 c, ?_, ?_, ?_⟩
      · simpa [Fin.sum_univ_three] using hR1.2 c
      · have hx := (hpts1 c).1
        simp only [Fin.sum_univ_three] at hx
        simpa [hq0_P1, q4, q5] using hx
      · have hy := (hpts1 c).2
        simp only [Fin.sum_univ_three] at hy
        simpa [hq0_P1, q4, q5] using hy
  have hdet0_ne' : det3 (u, 0) q2 q3 ≠ 0 := by
    rw [det3_eq_orientDet, ← hq0_P0]; exact hdet0_ne
  have hdet1_ne' : det3 (u, 0) q4 q5 ≠ 0 := by
    rw [det3_eq_orientDet, ← hq0_P1]; exact hdet1_ne
  rcases lemma5_nested_triangle_P0 hu_bounds.1 hu_bounds.2 (hL0_aff 1).2 (hL0_aff 2).2 hdet0_ne'
    (htri0 0) (htri0 1) (htri0 2) with ⟨hu_ge, huniq0⟩
  rcases lemma6_nested_triangle_P1 hu_bounds.1 hu_bounds.2 (hL1_aff 1).2 (hL1_aff 2).2 hdet1_ne'
    (htri1 0) (htri1 1) (htri1 2) with ⟨hu_le, huniq1⟩
  have hu_eq : u = uStar := le_antisymm hu_le hu_ge
  have hq23 := huniq0 hu_eq
  have hq45 := huniq1 hu_eq
  -- Helper matching affF (qStar2d) = matW columns:
  have hW0 : affF ![uStar, 0, 0] = fun i => matW i 0 := by
    funext i
    rw [← affF_qStarPts 0 i]
    congr 1; funext t; fin_cases t <;> (simp [qStarPts, qStarPtsQ2, Q2.eval, uStar]; try ring)
  have hW1 : affF ![q2Star2d.1, q2Star2d.2, 0] = fun i => matW i 1 := by
    funext i
    rw [← affF_qStarPts 1 i]
    congr 1; funext t; fin_cases t <;> (simp [qStarPts, qStarPtsQ2, Q2.eval, q2Star2d]; try ring)
  have hW2 : affF ![q3Star2d.1, q3Star2d.2, 0] = fun i => matW i 2 := by
    funext i
    rw [← affF_qStarPts 2 i]
    congr 1; funext t; fin_cases t <;> (simp [qStarPts, qStarPtsQ2, Q2.eval, q3Star2d]; try ring)
  have hW3 : affF ![q4Star2d.1, 0, q4Star2d.2] = fun i => matW i 3 := by
    funext i
    rw [← affF_qStarPts 3 i]
    congr 1; funext t; fin_cases t <;> (simp [qStarPts, qStarPtsQ2, Q2.eval, q4Star2d]; try ring)
  have hW4 : affF ![q5Star2d.1, 0, q5Star2d.2] = fun i => matW i 4 := by
    funext i
    rw [← affF_qStarPts 4 i]
    congr 1; funext t; fin_cases t <;> (simp [qStarPts, qStarPtsQ2, Q2.eval, q5Star2d]; try ring)
  have hcol0 : ∀ i, L' i 0 = matW i 0 := fun i => by
    have h := congrFun (hL0_aff 0).1 i
    rw [hq0_P0, hu_eq] at h
    exact h.trans (congrFun hW0 i)
  -- Construct optional swaps on (1, 2) and (3, 4):
  have hex_pi : ∃ π : Equiv.Perm (Fin 5), ∀ i j, L' i j = matW i (π j) := by
    rcases hq23 with ⟨hq2s, hq3s⟩ | ⟨hq2s, hq3s⟩ <;>
    rcases hq45 with ⟨hq4s, hq5s⟩ | ⟨hq4s, hq5s⟩
    · refine ⟨1, fun i j => ?_⟩
      fin_cases j
      · exact hcol0 i
      · exact (congrFun (hL0_aff 1).1 i).trans
          (by rw [show proj0 (fun i => L0 i 1) = q2Star2d from hq2s]; exact congrFun hW1 i)
      · exact (congrFun (hL0_aff 2).1 i).trans
          (by rw [show proj0 (fun i => L0 i 2) = q3Star2d from hq3s]; exact congrFun hW2 i)
      · exact (congrFun (hL1_aff 1).1 i).trans
          (by rw [show proj1 (fun i => L1 i 1) = q4Star2d from hq4s]; exact congrFun hW3 i)
      · exact (congrFun (hL1_aff 2).1 i).trans
          (by rw [show proj1 (fun i => L1 i 2) = q5Star2d from hq5s]; exact congrFun hW4 i)
    · refine ⟨Equiv.swap 3 4, fun i j => ?_⟩
      fin_cases j
      · exact hcol0 i
      · exact (congrFun (hL0_aff 1).1 i).trans
          (by rw [show proj0 (fun i => L0 i 1) = q2Star2d from hq2s]; exact congrFun hW1 i)
      · exact (congrFun (hL0_aff 2).1 i).trans
          (by rw [show proj0 (fun i => L0 i 2) = q3Star2d from hq3s]; exact congrFun hW2 i)
      · exact (congrFun (hL1_aff 1).1 i).trans
          (by rw [show proj1 (fun i => L1 i 1) = q5Star2d from hq4s]; exact congrFun hW4 i)
      · exact (congrFun (hL1_aff 2).1 i).trans
          (by rw [show proj1 (fun i => L1 i 2) = q4Star2d from hq5s]; exact congrFun hW3 i)
    · refine ⟨Equiv.swap 1 2, fun i j => ?_⟩
      fin_cases j
      · exact hcol0 i
      · exact (congrFun (hL0_aff 1).1 i).trans
          (by rw [show proj0 (fun i => L0 i 1) = q3Star2d from hq2s]; exact congrFun hW2 i)
      · exact (congrFun (hL0_aff 2).1 i).trans
          (by rw [show proj0 (fun i => L0 i 2) = q2Star2d from hq3s]; exact congrFun hW1 i)
      · exact (congrFun (hL1_aff 1).1 i).trans
          (by rw [show proj1 (fun i => L1 i 1) = q4Star2d from hq4s]; exact congrFun hW3 i)
      · exact (congrFun (hL1_aff 2).1 i).trans
          (by rw [show proj1 (fun i => L1 i 2) = q5Star2d from hq5s]; exact congrFun hW4 i)
    · refine ⟨Equiv.swap 1 2 * Equiv.swap 3 4, fun i j => ?_⟩
      fin_cases j
      · exact hcol0 i
      · exact (congrFun (hL0_aff 1).1 i).trans
          (by rw [show proj0 (fun i => L0 i 1) = q3Star2d from hq2s]; exact congrFun hW2 i)
      · exact (congrFun (hL0_aff 2).1 i).trans
          (by rw [show proj0 (fun i => L0 i 2) = q2Star2d from hq3s]; exact congrFun hW1 i)
      · exact (congrFun (hL1_aff 1).1 i).trans
          (by rw [show proj1 (fun i => L1 i 1) = q5Star2d from hq4s]; exact congrFun hW4 i)
      · exact (congrFun (hL1_aff 2).1 i).trans
          (by rw [show proj1 (fun i => L1 i 2) = q4Star2d from hq5s]; exact congrFun hW3 i)
  rcases hex_pi with ⟨π, hπ⟩
  refine ⟨τ.symm.trans π, fun i j => ?_⟩
  have h := hπ i (τ.symm j)
  simpa [L'] using h

/-- **Proposition 4(1) (Section 4.2):** if `M' = L * R'` (or `M = L * R`) is a Type-1 stochastic
NMF, then `W_{:,0}` is a column of `L`, and consequently `L` is not rational (`¬ IsRatMat L`). -/
theorem prop4_part1_type1_irrational {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R' : Matrix (Fin 5) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR' : IsStochasticMat R')
    (hmul : L * R' = matM'Real)
    (hk0 : (colSet0 L).card = 1) (hk1 : (colSet1 L).card = 2) (hk2 : (colSet2 L).card = 2) :
    (∃ j0 : Fin 5, ∀ i, L i j0 = matW i 0) ∧ ¬ IsRatMat L := by
  rcases prop16_type1_unique_L_of_M' hL hR' hmul hk0 hk1 hk2 with ⟨σ, hσ⟩
  refine ⟨⟨σ.symm 0, fun i => by simpa using hσ i (σ.symm 0)⟩, fun hrat => ?_⟩
  rcases hrat 2 (σ.symm 0) with ⟨q, hq⟩
  have h2 := hσ 2 (σ.symm 0)
  simp only [Equiv.apply_symm_apply] at h2
  rw [h2] at hq
  exact matW_col0_irrational ⟨q, hq⟩

/-- Non-degeneracy of the optimal triangles `△ q₁* q₂* q₃*` in `P₀` and `△ q₁* q₄* q₅*` in `P₁`. -/
theorem det3_qStar_ne_zero :
    det3 q1Star2d q2Star2d q3Star2d ≠ 0 ∧ det3 q1Star2d q4Star2d q5Star2d ≠ 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_lo := sqrt_two_bounds.1
  have hs_hi := sqrt_two_bounds.2
  constructor
  · intro h0
    simp only [det3_apply, q1Star2d, q2Star2d, q3Star2d, uStar] at h0
    nlinarith
  · intro h0
    simp only [det3_apply, q1Star2d, q4Star2d, q5Star2d, uStar] at h0
    nlinarith

/-- **Appendix A `Proposition 16` (Full Uniqueness of BOTH `L` and `R`, via row-1/row-2 support
restriction `[CKMSW16-P2-1]`):**
In every Type-1 stochastic NMF `M = L * R`, there is a permutation `σ : Equiv.Perm (Fin 5)` such
that `L i j = matW i (σ j)` AND `R j c = matH (σ j) c` for all `i, j, c`. Because `ker(W) ≠ 0`,
uniqueness of `R` is established by restricting each column `c` of `M` (which has either row 0 or
row 1 zero) to the affinely independent triple `{0, 1, 2}` in `P₀` or `{0, 3, 4}` in `P₁`. -/
theorem prop16_type1_unique_L_and_R {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 11) ℝ} (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hmul : L * R = matMReal)
    (hk0 : (colSet0 L).card = 1) (hk1 : (colSet1 L).card = 2) (hk2 : (colSet2 L).card = 2) :
    ∃ σ : Equiv.Perm (Fin 5),
      (∀ i j, L i j = matW i (σ j)) ∧ (∀ j c, R j c = matH (σ j) c) := by
  rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
  rcases prop16_type1_unique_L_of_M' hL hR' hmul' hk0 hk1 hk2 with ⟨σ, hσ⟩
  refine ⟨σ, hσ, fun j c => ?_⟩
  let R' : Matrix (Fin 5) (Fin 11) ℝ := fun k col => R (σ.symm k) col
  have hR'_nn : IsNonnegMat R' := fun k col => hR.1 (σ.symm k) col
  have hR'_sum : ∀ col : Fin 11, (∑ k : Fin 5, R' k col) = 1 := fun col => by
    rw [Fintype.sum_equiv σ.symm (fun k => R (σ.symm k) col) (fun k => R k col) (fun _ => rfl)]
    exact hR.2 col
  have hWR' : matW * R' = matMReal := by
    ext i col
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hmul i) col
    rw [Matrix.mul_apply] at h
    rw [← h]
    symm
    refine Fintype.sum_equiv σ (fun t => L i t * R t col) (fun k => matW i k * R' k col) ?_
    intro t
    simp [hσ i t, R']
  -- Positive entries of W on rows 0 and 1:
  have hW_pos : 0 < matW 0 1 ∧ 0 < matW 0 2 ∧ 0 < matW 1 3 ∧ 0 < matW 1 4 := by
    have hs := sqrt_two_bounds.1
    have hs2 := sqrt_two_bounds.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [matW, matWQ2, Q2.eval] <;> norm_num <;> linarith
  have hproj0_W :
      proj0 (fun i => matW i 0) = q1Star2d ∧
      proj0 (fun i => matW i 1) = q2Star2d ∧
      proj0 (fun i => matW i 2) = q3Star2d := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;>
      simp [proj0, matW, matWQ2, Q2.eval, q1Star2d, q2Star2d, q3Star2d, uStar] <;> ring
  have hproj1_W :
      proj1 (fun i => matW i 0) = q1Star2d ∧
      proj1 (fun i => matW i 3) = q4Star2d ∧
      proj1 (fun i => matW i 4) = q5Star2d := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;>
      simp [proj1, matW, matWQ2, Q2.eval, q1Star2d, q4Star2d, q5Star2d, uStar] <;> ring
  -- Show R' k c = matH k c for all k : Fin 5 by splitting on matMReal 0 c = 0 ∨ matMReal 1 c = 0:
  have hcol_eq : ∀ k : Fin 5, R' k c = matH k c := by
    rcases matMReal_row0_or_row1_zero c with hM0 | hM1
    · -- Row 0 = 0 forces weights on cols 1, 2 to be 0 in both R' and matH:
      have hzR : R' 1 c = 0 ∧ R' 2 c = 0 := by
        have hsum : (∑ t : Fin 5, matW 0 t * R' t c) = 0 := by
          rw [← Matrix.mul_apply, hWR', hM0]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
          mul_nonneg (matW_stochastic.1 0 t) (hR'_nn t c)).mp hsum
        exact ⟨(mul_eq_zero.mp (hall 1 (Finset.mem_univ 1))).resolve_left hW_pos.1.ne',
          (mul_eq_zero.mp (hall 2 (Finset.mem_univ 2))).resolve_left hW_pos.2.1.ne'⟩
      have hzH : matH 1 c = 0 ∧ matH 2 c = 0 := by
        have hsum : (∑ t : Fin 5, matW 0 t * matH t c) = 0 := by
          rw [← Matrix.mul_apply, matW_mul_matH_eq_matM, hM0]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
          mul_nonneg (matW_stochastic.1 0 t) (matH_stochastic.1 t c)).mp hsum
        exact ⟨(mul_eq_zero.mp (hall 1 (Finset.mem_univ 1))).resolve_left hW_pos.1.ne',
          (mul_eq_zero.mp (hall 2 (Finset.mem_univ 2))).resolve_left hW_pos.2.1.ne'⟩
      have hsR : R' 0 c + R' 3 c + R' 4 c = 1 := by
        have hs := hR'_sum c; simp only [Fin.sum_univ_five] at hs; linarith [hzR.1, hzR.2]
      have hsH : matH 0 c + matH 3 c + matH 4 c = 1 := by
        have hs := matH_stochastic.2 c; simp only [Fin.sum_univ_five] at hs; linarith [hzH.1, hzH.2]
      have hRx : R' 0 c * q1Star2d.1 + R' 3 c * q4Star2d.1 + R' 4 c * q5Star2d.1 =
          (proj1 (fun i => matMReal i c)).1 := by
        have h4 := congrFun (congrFun hWR' 4) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzR.1, hzR.2] at h4
        have hx0 := congrArg Prod.fst hproj1_W.1
        have hx3 := congrArg Prod.fst hproj1_W.2.1
        have hx4 := congrArg Prod.fst hproj1_W.2.2
        simp only [proj1] at hx0 hx3 hx4 ⊢
        rw [← hx0, ← hx3, ← hx4, ← h4]; ring
      have hRy : R' 0 c * q1Star2d.2 + R' 3 c * q4Star2d.2 + R' 4 c * q5Star2d.2 =
          (proj1 (fun i => matMReal i c)).2 := by
        have h1 := congrFun (congrFun hWR' 1) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzR.1, hzR.2] at h1
        have hy0 := congrArg Prod.snd hproj1_W.1
        have hy3 := congrArg Prod.snd hproj1_W.2.1
        have hy4 := congrArg Prod.snd hproj1_W.2.2
        simp only [proj1] at hy0 hy3 hy4 ⊢
        rw [← hy0, ← hy3, ← hy4, ← h1]; ring
      have hHx : matH 0 c * q1Star2d.1 + matH 3 c * q4Star2d.1 + matH 4 c * q5Star2d.1 =
          (proj1 (fun i => matMReal i c)).1 := by
        have h4 := congrFun (congrFun matW_mul_matH_eq_matM 4) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzH.1, hzH.2] at h4
        have hx0 := congrArg Prod.fst hproj1_W.1
        have hx3 := congrArg Prod.fst hproj1_W.2.1
        have hx4 := congrArg Prod.fst hproj1_W.2.2
        simp only [proj1] at hx0 hx3 hx4 ⊢
        rw [← hx0, ← hx3, ← hx4, ← h4]; ring
      have hHy : matH 0 c * q1Star2d.2 + matH 3 c * q4Star2d.2 + matH 4 c * q5Star2d.2 =
          (proj1 (fun i => matMReal i c)).2 := by
        have h1 := congrFun (congrFun matW_mul_matH_eq_matM 1) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzH.1, hzH.2] at h1
        have hy0 := congrArg Prod.snd hproj1_W.1
        have hy3 := congrArg Prod.snd hproj1_W.2.1
        have hy4 := congrArg Prod.snd hproj1_W.2.2
        simp only [proj1] at hy0 hy3 hy4 ⊢
        rw [← hy0, ← hy3, ← hy4, ← h1]; ring
      rcases unique_barycentric_of_det3_ne_zero det3_qStar_ne_zero.2 hsR hRx hRy hsH hHx hHy with
        ⟨e0, e3, e4⟩
      intro k
      fin_cases k
      · exact e0
      · exact hzR.1.trans hzH.1.symm
      · exact hzR.2.trans hzH.2.symm
      · exact e3
      · exact e4
    · -- Row 1 = 0 forces weights on cols 3, 4 to be 0 in both R' and matH:
      have hzR : R' 3 c = 0 ∧ R' 4 c = 0 := by
        have hsum : (∑ t : Fin 5, matW 1 t * R' t c) = 0 := by
          rw [← Matrix.mul_apply, hWR', hM1]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
          mul_nonneg (matW_stochastic.1 1 t) (hR'_nn t c)).mp hsum
        exact ⟨(mul_eq_zero.mp (hall 3 (Finset.mem_univ 3))).resolve_left hW_pos.2.2.1.ne',
          (mul_eq_zero.mp (hall 4 (Finset.mem_univ 4))).resolve_left hW_pos.2.2.2.ne'⟩
      have hzH : matH 3 c = 0 ∧ matH 4 c = 0 := by
        have hsum : (∑ t : Fin 5, matW 1 t * matH t c) = 0 := by
          rw [← Matrix.mul_apply, matW_mul_matH_eq_matM, hM1]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
          mul_nonneg (matW_stochastic.1 1 t) (matH_stochastic.1 t c)).mp hsum
        exact ⟨(mul_eq_zero.mp (hall 3 (Finset.mem_univ 3))).resolve_left hW_pos.2.2.1.ne',
          (mul_eq_zero.mp (hall 4 (Finset.mem_univ 4))).resolve_left hW_pos.2.2.2.ne'⟩
      have hsR : R' 0 c + R' 1 c + R' 2 c = 1 := by
        have hs := hR'_sum c; simp only [Fin.sum_univ_five] at hs; linarith [hzR.1, hzR.2]
      have hsH : matH 0 c + matH 1 c + matH 2 c = 1 := by
        have hs := matH_stochastic.2 c; simp only [Fin.sum_univ_five] at hs; linarith [hzH.1, hzH.2]
      have hRx : R' 0 c * q1Star2d.1 + R' 1 c * q2Star2d.1 + R' 2 c * q3Star2d.1 =
          (proj0 (fun i => matMReal i c)).1 := by
        have h4 := congrFun (congrFun hWR' 4) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzR.1, hzR.2] at h4
        have hx0 := congrArg Prod.fst hproj0_W.1
        have hx1 := congrArg Prod.fst hproj0_W.2.1
        have hx2 := congrArg Prod.fst hproj0_W.2.2
        simp only [proj0] at hx0 hx1 hx2 ⊢
        rw [← hx0, ← hx1, ← hx2, ← h4]; ring
      have hRy : R' 0 c * q1Star2d.2 + R' 1 c * q2Star2d.2 + R' 2 c * q3Star2d.2 =
          (proj0 (fun i => matMReal i c)).2 := by
        have h0 := congrFun (congrFun hWR' 0) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzR.1, hzR.2] at h0
        have hy0 := congrArg Prod.snd hproj0_W.1
        have hy1 := congrArg Prod.snd hproj0_W.2.1
        have hy2 := congrArg Prod.snd hproj0_W.2.2
        simp only [proj0] at hy0 hy1 hy2 ⊢
        rw [← hy0, ← hy1, ← hy2, ← h0]; ring
      have hHx : matH 0 c * q1Star2d.1 + matH 1 c * q2Star2d.1 + matH 2 c * q3Star2d.1 =
          (proj0 (fun i => matMReal i c)).1 := by
        have h4 := congrFun (congrFun matW_mul_matH_eq_matM 4) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzH.1, hzH.2] at h4
        have hx0 := congrArg Prod.fst hproj0_W.1
        have hx1 := congrArg Prod.fst hproj0_W.2.1
        have hx2 := congrArg Prod.fst hproj0_W.2.2
        simp only [proj0] at hx0 hx1 hx2 ⊢
        rw [← hx0, ← hx1, ← hx2, ← h4]; ring
      have hHy : matH 0 c * q1Star2d.2 + matH 1 c * q2Star2d.2 + matH 2 c * q3Star2d.2 =
          (proj0 (fun i => matMReal i c)).2 := by
        have h0 := congrFun (congrFun matW_mul_matH_eq_matM 0) c
        rw [Matrix.mul_apply, Fin.sum_univ_five, hzH.1, hzH.2] at h0
        have hy0 := congrArg Prod.snd hproj0_W.1
        have hy1 := congrArg Prod.snd hproj0_W.2.1
        have hy2 := congrArg Prod.snd hproj0_W.2.2
        simp only [proj0] at hy0 hy1 hy2 ⊢
        rw [← hy0, ← hy1, ← hy2, ← h0]; ring
      rcases unique_barycentric_of_det3_ne_zero det3_qStar_ne_zero.1 hsR hRx hRy hsH hHx hHy with
        ⟨e0, e1, e2⟩
      intro k
      fin_cases k
      · exact e0
      · exact e1
      · exact e2
      · exact hzR.1.trans hzH.1.symm
      · exact hzR.2.trans hzH.2.symm
  simpa [R'] using hcol_eq (σ j)

/-- **1-Line Exact Farkas Certificate for Type 2 (Section 4.3):**
`29(x + 2y - 2) + 3(17x - 6y) + 40(2 - 2x - y) = 22 > 0`, proving no `q₃ ∈ P₀` admits a triangle
`△ (0,0) (1,0) q₃` containing both `r₂ = (3/4, 1/2)` and `r₃ = (3/11, 17/22)`. -/
theorem type2_farkas_refutation {q3 : ℝ × ℝ} (hq3 : q3 ∈ polyP0)
    (hr2 : InTriangle (0, 0) (1, 0) q3 r2_2d)
    (hr3 : InTriangle (0, 0) (1, 0) q3 r3_2d) : False := by
  have hy_pos : 0 < q3.2 := by
    rcases hr2 with ⟨_, _, w2, _, _, hw2, _, _, hy⟩
    simp only [r2_2d] at hy
    by_contra hle
    push Not at hle
    have hq3y : q3.2 = 0 := le_antisymm hle hq3.2.1
    rw [hq3y] at hy
    linarith
  have hccw : 0 ≤ det3 (0, 0) (1, 0) q3 := by simp [det3_apply]; linarith
  have he2 : 0 ≤ det3 (1, 0) q3 r2_2d := (det3_tri_edges_nonneg hccw hr2).2.1
  have he3 : 0 ≤ det3 q3 (0, 0) r3_2d := (det3_tri_edges_nonneg hccw hr3).2.2
  simp only [det3_apply, r2_2d, r3_2d] at he2 he3
  have hfarkas :
      29 * (q3.1 + 2 * q3.2 - 2) + 3 * (17 * q3.1 - 6 * q3.2) +
        40 * (2 - 2 * q3.1 - q3.2) = 22 := by ring
  linarith [hq3.2.2.2]

/-- **Proposition 4(2) (Section 4.3):** `M'` (and hence `M`) has no Type-2 stochastic NMF
(`k = 2, k₁ = 1`). -/
theorem prop4_part2_no_type2 {d : ℕ} {L : Matrix (Fin 6) (Fin d) ℝ}
    {R' : Matrix (Fin d) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR' : IsStochasticMat R')
    (hmul : L * R' = matM'Real)
    (hk0 : (colSet0 L).card = 2) (hk1 : (colSet1 L).card = 1) : False := by
  classical
  rcases Finset.card_eq_two.mp hk0 with ⟨a0, a1, h01, ha01⟩
  rcases Finset.card_eq_one.mp hk1 with ⟨a2, ha2⟩
  have hmem0 : a0 ∈ colSet0 L := by rw [ha01]; simp
  have hmem1 : a1 ∈ colSet0 L := by rw [ha01]; simp
  have hmem2 : a2 ∈ colSet1 L := by rw [ha2]; simp
  have h02 : a0 ≠ a2 := fun h => by
    subst h
    linarith [(Finset.mem_filter.mp hmem0).2.1, (Finset.mem_filter.mp hmem2).2.1]
  have h12 : a1 ≠ a2 := fun h => by
    subst h
    linarith [(Finset.mem_filter.mp hmem1).2.1, (Finset.mem_filter.mp hmem2).2.1]
  let idx : Fin 3 → Fin d := ![a0, a1, a2]
  have hsupp : ∀ (c : Fin 3) (j : Fin d), j ≠ a0 → j ≠ a1 → j ≠ a2 →
      R' j ⟨c.val, by omega⟩ = 0 := fun c j hj0 hj1 hj2 => by
    have hnot : j ∉ colSet0 L ∪ colSet1 L := by
      simp [ha01, ha2, hj0, hj1, hj2]
    have hL1pos : 0 < L 1 j := by
      rcases eq_or_lt_of_le (hL.1 1 j) with h10 | h1pos
      · exfalso
        rcases eq_or_lt_of_le (hL.1 0 j) with h00 | h0pos
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h00.symm, h10.symm⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h0pos, h10.symm⟩))
      · exact h1pos
    have hM1 : matM'Real 1 ⟨c.val, by omega⟩ = 0 := by
      fin_cases c <;> simp [matM'Real, ratMatToReal, matM']
    have hsum : (∑ t : Fin d, L 1 t * R' t ⟨c.val, by omega⟩) = 0 := by
      rw [← Matrix.mul_apply, hmul, hM1]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hL.1 1 t) (hR'.1 t _)).mp hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hL1pos.ne'
  let L0 : Matrix (Fin 6) (Fin 3) ℝ := fun i k => L i (idx k)
  let R0 : Matrix (Fin 3) (Fin 3) ℝ := fun k c => R' (idx k) ⟨c.val, by omega⟩
  have hsum_red : ∀ (f : Fin d → ℝ) (c : Fin 3),
      (∑ k : Fin 3, f (idx k) * R' (idx k) ⟨c.val, by omega⟩) =
        ∑ j : Fin d, f j * R' j ⟨c.val, by omega⟩ := fun f c => by
    let S : Finset (Fin d) := {a0, a1, a2}
    have hsub : (∑ j ∈ S, f j * R' j ⟨c.val, by omega⟩) =
        ∑ j : Fin d, f j * R' j ⟨c.val, by omega⟩ := by
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hsupp c j hj.1 hj.2.1 hj.2.2, mul_zero]
    rw [← hsub]
    simp only [Fin.sum_univ_three, S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, h01, h02, h12, or_self, not_false_eq_true]
    change f a0 * R' a0 ⟨c.val, by omega⟩ + f a1 * R' a1 ⟨c.val, by omega⟩ +
      f a2 * R' a2 ⟨c.val, by omega⟩ = _
    ring
  have hL0 : IsStochasticMat L0 := ⟨fun i k => hL.1 i (idx k), fun k => hL.2 (idx k)⟩
  have hR0 : IsStochasticMat R0 := by
    refine ⟨fun k c => hR'.1 _ _, fun c => ?_⟩
    have hs := hsum_red (fun _ => 1) c
    simpa [R0, hR'.2 ⟨c.val, by omega⟩] using hs
  have hcov0 : ∀ i : Fin 6, ∀ c : Fin 3, (L0 * R0) i c = matM'Real i ⟨c.val, by omega⟩ := by
    intro i c
    rw [Matrix.mul_apply]
    have hs := hsum_red (fun j => L i j) c
    have hm := congrFun (congrFun hmul i) ⟨c.val, by omega⟩
    rw [Matrix.mul_apply] at hm
    exact hs.trans hm
  rcases affineSpan_P0_of_cover L0 R0 hL0 hR0 hcov0 with ⟨_, _, hL0_aff, hpts0⟩
  have hq0_y : (proj0 (fun i => L0 i 0)).2 = 0 := by
    simp [proj0, L0, idx, (Finset.mem_filter.mp hmem0).2.1]
  have hq1_y : (proj0 (fun i => L0 i 1)).2 = 0 := by
    simp [proj0, L0, idx, (Finset.mem_filter.mp hmem1).2.1]
  have hq0_x : 0 ≤ (proj0 (fun i => L0 i 0)).1 ∧ (proj0 (fun i => L0 i 0)).1 ≤ 1 :=
    ⟨(hL0_aff 0).2.1, (hL0_aff 0).2.2.2.1⟩
  have hq1_x : 0 ≤ (proj0 (fun i => L0 i 1)).1 ∧ (proj0 (fun i => L0 i 1)).1 ≤ 1 :=
    ⟨(hL0_aff 1).2.1, (hL0_aff 1).2.2.2.1⟩
  -- Every convex combination of (x0, 0), (x1, 0), q3 with x0, x1 ∈ [0, 1] lies in △ (0,0) (1,0) q3!
  have hlift : ∀ c : Fin 3, InTriangle (0, 0) (1, 0) (proj0 (fun i => L0 i 2))
      ((![r1_2d, r2_2d, r3_2d] : Fin 3 → ℝ × ℝ) c) := fun c => by
    let u0 := (proj0 (fun i => L0 i 0)).1
    let u1 := (proj0 (fun i => L0 i 1)).1
    let w0 : ℝ := R0 0 c * (1 - u0) + R0 1 c * (1 - u1)
    let w1 : ℝ := R0 0 c * u0 + R0 1 c * u1
    let w2 : ℝ := R0 2 c
    have hx := (hpts0 c).1; have hy := (hpts0 c).2; have hs := hR0.2 c
    simp only [Fin.sum_univ_three] at hx hy hs
    refine ⟨w0, w1, w2,
      add_nonneg (mul_nonneg (hR0.1 0 c) (by linarith [hq0_x.2]))
        (mul_nonneg (hR0.1 1 c) (by linarith [hq1_x.2])),
      add_nonneg (mul_nonneg (hR0.1 0 c) hq0_x.1) (mul_nonneg (hR0.1 1 c) hq1_x.1),
      hR0.1 2 c, by dsimp only [w0, w1, w2]; linarith, ?_, ?_⟩
    · dsimp only [w0, w1, w2, u0, u1]; linarith
    · dsimp only [w0, w1, w2]; rw [hq0_y, hq1_y] at hy; linarith
  exact type2_farkas_refutation (hL0_aff 2).2 (hlift 1) (hlift 2)

/-- **1-Line Exact Farkas Certificate for Type 3 (Section 4.4):**
`(1 - x + 2z) + (7x - 2z) = 1 + 6x ≥ 1 > 0`, proving no `q₃ ∈ P₁` admits a triangle
`△ (0,0) (1,0) q₃` containing both `r₄ = (2, 1/2)` and `r₆ = (1/6, 7/12)`. -/
theorem type3_farkas_refutation {q3 : ℝ × ℝ} (hq3 : q3 ∈ polyP1)
    (hr4 : InTriangle (0, 0) (1, 0) q3 r4_2d)
    (hr6 : InTriangle (0, 0) (1, 0) q3 r6_2d) : False := by
  have hz_pos : 0 < q3.2 := by
    rcases hr4 with ⟨_, _, w2, _, _, hw2, _, _, hy⟩
    simp only [r4_2d] at hy
    by_contra hle
    push Not at hle
    have hq3z : q3.2 = 0 := le_antisymm hle hq3.2.1
    rw [hq3z] at hy
    linarith
  have hccw : 0 ≤ det3 (0, 0) (1, 0) q3 := by simp [det3_apply]; linarith
  have he4 : 0 ≤ det3 (1, 0) q3 r4_2d := (det3_tri_edges_nonneg hccw hr4).2.1
  have he6 : 0 ≤ det3 q3 (0, 0) r6_2d := (det3_tri_edges_nonneg hccw hr6).2.2
  simp only [det3_apply, r4_2d, r6_2d] at he4 he6
  have hfarkas : (1 - q3.1 + 2 * q3.2) + (7 * q3.1 - 2 * q3.2) = 1 + 6 * q3.1 := by ring
  linarith [hq3.1]

/-- **Proposition 4(3) (Section 4.4):** `M'` (and hence `M`) has no Type-3 stochastic NMF
(`k = 2, k₂ = 1`). -/
theorem prop4_part3_no_type3 {d : ℕ} {L : Matrix (Fin 6) (Fin d) ℝ}
    {R' : Matrix (Fin d) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR' : IsStochasticMat R')
    (hmul : L * R' = matM'Real)
    (hk0 : (colSet0 L).card = 2) (hk2 : (colSet2 L).card = 1) : False := by
  classical
  rcases Finset.card_eq_two.mp hk0 with ⟨a0, a1, h01, ha01⟩
  rcases Finset.card_eq_one.mp hk2 with ⟨a2, ha2⟩
  have hmem0 : a0 ∈ colSet0 L := by rw [ha01]; simp
  have hmem1 : a1 ∈ colSet0 L := by rw [ha01]; simp
  have hmem2 : a2 ∈ colSet2 L := by rw [ha2]; simp
  have h02 : a0 ≠ a2 := fun h => by
    subst h
    linarith [(Finset.mem_filter.mp hmem0).2.2, (Finset.mem_filter.mp hmem2).2.2]
  have h12 : a1 ≠ a2 := fun h => by
    subst h
    linarith [(Finset.mem_filter.mp hmem1).2.2, (Finset.mem_filter.mp hmem2).2.2]
  let idx : Fin 3 → Fin d := ![a0, a1, a2]
  have hsupp : ∀ (c : Fin 3) (j : Fin d), j ≠ a0 → j ≠ a1 → j ≠ a2 →
      R' j ⟨c.val + 3, by omega⟩ = 0 := fun c j hj0 hj1 hj2 => by
    have hnot : j ∉ colSet0 L ∪ colSet2 L := by
      simp [ha01, ha2, hj0, hj1, hj2]
    have hL0pos : 0 < L 0 j := by
      rcases eq_or_lt_of_le (hL.1 0 j) with h00 | h0pos
      · exfalso
        rcases eq_or_lt_of_le (hL.1 1 j) with h10 | h1pos
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h00.symm, h10.symm⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h00.symm, h1pos⟩))
      · exact h0pos
    have hM0 : matM'Real 0 ⟨c.val + 3, by omega⟩ = 0 := by
      fin_cases c <;> simp [matM'Real, ratMatToReal, matM']
    have hsum : (∑ t : Fin d, L 0 t * R' t ⟨c.val + 3, by omega⟩) = 0 := by
      rw [← Matrix.mul_apply, hmul, hM0]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hL.1 0 t) (hR'.1 t _)).mp hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hL0pos.ne'
  let L1 : Matrix (Fin 6) (Fin 3) ℝ := fun i k => L i (idx k)
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := fun k c => R' (idx k) ⟨c.val + 3, by omega⟩
  have hsum_red : ∀ (f : Fin d → ℝ) (c : Fin 3),
      (∑ k : Fin 3, f (idx k) * R' (idx k) ⟨c.val + 3, by omega⟩) =
        ∑ j : Fin d, f j * R' j ⟨c.val + 3, by omega⟩ := fun f c => by
    let S : Finset (Fin d) := {a0, a1, a2}
    have hsub : (∑ j ∈ S, f j * R' j ⟨c.val + 3, by omega⟩) =
        ∑ j : Fin d, f j * R' j ⟨c.val + 3, by omega⟩ := by
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hsupp c j hj.1 hj.2.1 hj.2.2, mul_zero]
    rw [← hsub]
    simp only [Fin.sum_univ_three, S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, h01, h02, h12, or_self, not_false_eq_true]
    change f a0 * R' a0 ⟨c.val + 3, by omega⟩ + f a1 * R' a1 ⟨c.val + 3, by omega⟩ +
      f a2 * R' a2 ⟨c.val + 3, by omega⟩ = _
    ring
  have hL1 : IsStochasticMat L1 := ⟨fun i k => hL.1 i (idx k), fun k => hL.2 (idx k)⟩
  have hR1 : IsStochasticMat R1 := by
    refine ⟨fun k c => hR'.1 _ _, fun c => ?_⟩
    have hs := hsum_red (fun _ => 1) c
    simpa [R1, hR'.2 ⟨c.val + 3, by omega⟩] using hs
  have hcov1 : ∀ i : Fin 6, ∀ c : Fin 3, (L1 * R1) i c = matM'Real i ⟨c.val + 3, by omega⟩ := by
    intro i c
    rw [Matrix.mul_apply]
    have hs := hsum_red (fun j => L i j) c
    have hm := congrFun (congrFun hmul i) ⟨c.val + 3, by omega⟩
    rw [Matrix.mul_apply] at hm
    exact hs.trans hm
  rcases affineSpan_P1_of_cover L1 R1 hL1 hR1 hcov1 with ⟨_, _, hL1_aff, hpts1⟩
  have hq0_z : (proj1 (fun i => L1 i 0)).2 = 0 := by
    simp [proj1, L1, idx, (Finset.mem_filter.mp hmem0).2.2]
  have hq1_z : (proj1 (fun i => L1 i 1)).2 = 0 := by
    simp [proj1, L1, idx, (Finset.mem_filter.mp hmem1).2.2]
  have hq0_x : 0 ≤ (proj1 (fun i => L1 i 0)).1 ∧ (proj1 (fun i => L1 i 0)).1 ≤ 1 := by
    rcases (hL1_aff 0).2 with ⟨h1, _, h3, _⟩
    rw [hq0_z] at h3
    exact ⟨h1, by linarith⟩
  have hq1_x : 0 ≤ (proj1 (fun i => L1 i 1)).1 ∧ (proj1 (fun i => L1 i 1)).1 ≤ 1 := by
    rcases (hL1_aff 1).2 with ⟨h1, _, h3, _⟩
    rw [hq1_z] at h3
    exact ⟨h1, by linarith⟩
  have hlift : ∀ c : Fin 3, InTriangle (0, 0) (1, 0) (proj1 (fun i => L1 i 2))
      ((![r4_2d, r5_2d, r6_2d] : Fin 3 → ℝ × ℝ) c) := fun c => by
    let u0 := (proj1 (fun i => L1 i 0)).1
    let u1 := (proj1 (fun i => L1 i 1)).1
    let w0 : ℝ := R1 0 c * (1 - u0) + R1 1 c * (1 - u1)
    let w1 : ℝ := R1 0 c * u0 + R1 1 c * u1
    let w2 : ℝ := R1 2 c
    have hx := (hpts1 c).1; have hy := (hpts1 c).2; have hs := hR1.2 c
    simp only [Fin.sum_univ_three] at hx hy hs
    refine ⟨w0, w1, w2,
      add_nonneg (mul_nonneg (hR1.1 0 c) (by linarith [hq0_x.2]))
        (mul_nonneg (hR1.1 1 c) (by linarith [hq1_x.2])),
      add_nonneg (mul_nonneg (hR1.1 0 c) hq0_x.1) (mul_nonneg (hR1.1 1 c) hq1_x.1),
      hR1.1 2 c, by dsimp only [w0, w1, w2]; linarith, ?_, ?_⟩
    · dsimp only [w0, w1, w2, u0, u1]; linarith
    · dsimp only [w0, w1, w2]; rw [hq0_z, hq1_z] at hy; linarith
  exact type3_farkas_refutation (hL1_aff 2).2 (hlift 0) (hlift 2)

end PNP.CKMSW16BilinearNestedTriangleCore
