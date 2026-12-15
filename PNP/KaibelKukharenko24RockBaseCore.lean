/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import Mathlib.Analysis.Convex.Extreme

/-!
# Rock Extensions, Squared-Norm Concentration over `ℚ`, and General Linear-Diameter Core

This module formalizes Sections 2 and 3 (batch disjoint-facet lifting) of
Volker Kaibel and Kirill Kukharenko, *Rock Extensions with Linear Diameters*,
*SIAM J. Discrete Math.* **38**(4) (2024), `doi:10.1137/23m1585878` (`arXiv:2307.05246v3`),
entirely over `ℚ` with zero `Real` imports:

1. **Squared-Norm Balls, Polyhedral Bases, and Non-Degeneracy (`Section 1`):**
   - Exact rational squared Euclidean norm `sqNorm`, squared distance `sqDist`, and open
     balls `sqBall r o = {x | sqDist x o < r ^ 2}` via rational Cauchy–Schwarz
     (`dotProduct_sq_le_sqNorm_mul`).
   - Basic solutions `basicSol`, extreme-point / feasible-basis equivalence, non-degenerate and
     totally non-degenerate systems (`IsNonDegenerateSystem`, `IsTotallyNonDegenerateSystem`),
     simplex-containment (`IsSimplexContaining`), and Proposition 2.4.
2. **Polytope Graphs, Rock Extensions, and Linear Diameters (`Section 2`):**
   - Exposed `1`-dimensional faces (`PolyEdge`), graph walks (`IsPolyWalk`), simplicity
     (`IsSimplePolytope`), rock extensions (`rockPolyhedron`), and rationalized
     `ϵ`-concentration (`IsEpsConcentratedSq`).
   - Batch disjoint-facet lifting (`PairwiseDisjointFacets`, `batch_rock_extension`,
     `rock_add_strictly_redundant`), inductive single-row insertion (`rockExtension_insert_row`),
     Theorem 2.7 (`theorem2_7`), and Corollary 2.8 (`corollary2_8`, `diam ≤ 2 (m - d)`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.KaibelKukharenko24RockBaseCore

open PNP.RationalPolyhedronBitSizeCore

/-! ## Section 1: Squared-Norm Balls, Polyhedral Bases, and Non-Degeneracy -/

section GeometryPrimitives

/-- Squared Euclidean norm `‖x‖₂² = x ⬝ᵥ x` over `ℚ^d`. -/
def sqNorm {d : ℕ} (x : Fin d → ℚ) : ℚ := x ⬝ᵥ x

/-- Squared Euclidean distance `‖x - y‖₂²` over `ℚ^d`. -/
def sqDist {d : ℕ} (x y : Fin d → ℚ) : ℚ := sqNorm (x - y)

/-- Open Euclidean ball of rational radius `r` around `o` over `ℚ^d`, expressed without
square roots as `{x | sqDist x o < r ^ 2}`. -/
def sqBall {d : ℕ} (r : ℚ) (o : Fin d → ℚ) : Set (Fin d → ℚ) := {x | sqDist x o < r ^ 2}

/-- Rational `ℓ₁` norm `∑ i, |x i|` on `ℚ^d`. -/
def l1Norm {d : ℕ} (x : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, |x i|

/-- Open halfspace `α ⬝ᵥ x < β`. -/
def halfspaceLt {d : ℕ} (α : Fin d → ℚ) (β : ℚ) : Set (Fin d → ℚ) := {x | α ⬝ᵥ x < β}

/-- Closed halfspace `α ⬝ᵥ x ≤ β`. -/
def halfspaceLe {d : ℕ} (α : Fin d → ℚ) (β : ℚ) : Set (Fin d → ℚ) := {x | α ⬝ᵥ x ≤ β}

/-- Hyperplane `α ⬝ᵥ x = β`. -/
def hyperplane {d : ℕ} (α : Fin d → ℚ) (β : ℚ) : Set (Fin d → ℚ) := {x | α ⬝ᵥ x = β}

/-- Polyhedron `{x : Fin d → ℚ | A *ᵥ x ≤ b}`. -/
def polyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Set (Fin d → ℚ) := {x | A *ᵥ x ≤ b}

/-- `sqNorm x` is always nonnegative. -/
theorem sqNorm_nonneg {d : ℕ} (x : Fin d → ℚ) : 0 ≤ sqNorm x := by
  unfold sqNorm dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `sqDist x y` is always nonnegative. -/
theorem sqDist_nonneg {d : ℕ} (x y : Fin d → ℚ) : 0 ≤ sqDist x y := sqNorm_nonneg (x - y)

/-- `sqNorm x = 0` iff `x = 0`. -/
theorem sqNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℚ) : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : x i * x i = 0 := by
      have hge : 0 ≤ x i * x i := mul_self_nonneg (x i)
      have hle : x i * x i ≤ sqNorm x := by
        unfold sqNorm dotProduct; exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      linarith
    exact mul_self_eq_zero.mp hi
  · intro h; subst h; simp [sqNorm]

/-- `sqDist x y = sqDist y x`. -/
theorem sqDist_comm {d : ℕ} (x y : Fin d → ℚ) : sqDist x y = sqDist y x := by
  unfold sqDist sqNorm dotProduct; refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.sub_apply]; ring

/-- Center `o` lies in `sqBall r o` whenever `0 < r`. -/
theorem mem_sqBall_self {d : ℕ} {r : ℚ} (hr : 0 < r) (o : Fin d → ℚ) : o ∈ sqBall r o := by
  change sqDist o o < r ^ 2; have h0 : sqDist o o = 0 := (by simp [sqDist, sqNorm]); rw [h0]; exact pow_pos hr 2

/-- Monotonicity of `sqBall` in positive radius. -/
theorem sqBall_mono {d : ℕ} {r₁ r₂ : ℚ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (o : Fin d → ℚ) :
    sqBall r₁ o ⊆ sqBall r₂ o := by
  intro x hx; change sqDist x o < r₂ ^ 2; have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := (by nlinarith); exact lt_of_lt_of_le hx hsq

/-- `l1Norm x` is always nonnegative. -/
theorem l1Norm_nonneg {d : ℕ} (x : Fin d → ℚ) : 0 ≤ l1Norm x := Finset.sum_nonneg fun i _ => abs_nonneg (x i)

/-- **Cauchy–Schwarz over `ℚ`:** `(u ⬝ᵥ v)^2 ≤ sqNorm u * sqNorm v`. -/
theorem dotProduct_sq_le_sqNorm_mul {d : ℕ} (u v : Fin d → ℚ) : (u ⬝ᵥ v) ^ 2 ≤ sqNorm u * sqNorm v := by
  have hsum : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2 = 2 * (sqNorm u * sqNorm v - (u ⬝ᵥ v) ^ 2) := by
    have h1 : ∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) -
            2 * (u i * v i) * (u j * v j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
    rw [h1]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i : Fin d, ∑ j : Fin d, (u i * u i) * (v j * v j) = sqNorm u * sqNorm v := by
      unfold sqNorm dotProduct; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.mul_sum]
    have hb : ∑ i : Fin d, ∑ j : Fin d, (u j * u j) * (v i * v i) = sqNorm u * sqNorm v := by
      rw [Finset.sum_comm]; unfold sqNorm dotProduct; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    have hc : ∑ i : Fin d, ∑ j : Fin d, 2 * (u i * v i) * (u j * v j) = 2 * (u ⬝ᵥ v) ^ 2 := by
      unfold dotProduct; rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [ha, hb, hc]; ring
  linarith

/-- Squared triangle inequality: `sqNorm (u + v) ≤ 2 * sqNorm u + 2 * sqNorm v`. -/
theorem sqNorm_add_le {d : ℕ} (u v : Fin d → ℚ) : sqNorm (u + v) ≤ 2 * sqNorm u + 2 * sqNorm v := by
  have hnonneg : 0 ≤ sqNorm (u - v) := sqNorm_nonneg (u - v)
  have hid : sqNorm (u + v) + sqNorm (u - v) = 2 * sqNorm u + 2 * sqNorm v := by
    unfold sqNorm dotProduct; simp only [Pi.add_apply, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Squared triangle inequality for distance: `sqDist a c ≤ 2 * sqDist a b + 2 * sqDist b c`. -/
theorem sqDist_triangle_le {d : ℕ} (a b c : Fin d → ℚ) : sqDist a c ≤ 2 * sqDist a b + 2 * sqDist b c := by
  have h : a - c = (a - b) + (b - c) := (by ext i; simp); unfold sqDist; rw [h]; exact sqNorm_add_le (a - b) (b - c)

/-- `sqNorm u ≤ (l1Norm u) ^ 2`. -/
theorem sqNorm_le_l1Norm_sq {d : ℕ} (u : Fin d → ℚ) : sqNorm u ≤ (l1Norm u) ^ 2 := by
  unfold sqNorm l1Norm dotProduct; rw [sq, Finset.sum_mul]
  have h1 : ∀ i : Fin d, u i * u i ≤ |u i| * ∑ j : Fin d, |u j| := fun i => by
    have hle : |u i| ≤ ∑ j : Fin d, |u j| := Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)
    have hmul : |u i| * |u i| ≤ |u i| * ∑ j : Fin d, |u j| := mul_le_mul_of_nonneg_left hle (abs_nonneg (u i))
    simpa [abs_mul_abs_self] using hmul
  exact Finset.sum_le_sum fun i _ => h1 i

/-- `(l1Norm u) ^ 2 ≤ d * sqNorm u`. -/
theorem l1Norm_sq_le_dim_mul_sqNorm {d : ℕ} (u : Fin d → ℚ) : (l1Norm u) ^ 2 ≤ (d : ℚ) * sqNorm u := by
  have hcs := dotProduct_sq_le_sqNorm_mul (fun _ : Fin d => (1 : ℚ)) (fun i => |u i|)
  have hdot : (fun _ : Fin d => (1 : ℚ)) ⬝ᵥ (fun i => |u i|) = l1Norm u := by simp [dotProduct, l1Norm]
  have hone : sqNorm (fun _ : Fin d => (1 : ℚ)) = (d : ℚ) := by simp [sqNorm, dotProduct]
  have habs : sqNorm (fun i => |u i|) = sqNorm u := by
    unfold sqNorm dotProduct; refine Finset.sum_congr rfl fun i _ => by simp [abs_mul_abs_self]
  rw [hdot, hone, habs] at hcs; exact hcs

/-- Dot product splitting for `Fin.snoc`. -/
theorem dotProduct_snoc {d : ℕ} (a : Fin d → ℚ) (az : ℚ) (x : Fin d → ℚ) (z : ℚ) :
    Fin.snoc a az ⬝ᵥ Fin.snoc x z = a ⬝ᵥ x + az * z := by
  unfold dotProduct; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- `sqNorm (Fin.snoc x z) = sqNorm x + z ^ 2`. -/
theorem sqNorm_snoc {d : ℕ} (x : Fin d → ℚ) (z : ℚ) : sqNorm (Fin.snoc x z) = sqNorm x + z ^ 2 := by
  unfold sqNorm; rw [dotProduct_snoc]; ring

/-- `sqNorm (t • u) = t ^ 2 * sqNorm u`. -/
theorem sqNorm_smul {d : ℕ} (t : ℚ) (u : Fin d → ℚ) : sqNorm (t • u) = t ^ 2 * sqNorm u := by
  unfold sqNorm dotProduct; simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i : Fin d, (t * u i) * (t * u i)
      = ∑ i : Fin d, t ^ 2 * (u i * u i) := Finset.sum_congr rfl fun i _ => by ring
    _ = t ^ 2 * ∑ i : Fin d, u i * u i := by rw [← Finset.mul_sum]

/-- `sqDist (Fin.snoc x z) (Fin.snoc o h) = sqDist x o + (z - h) ^ 2`. -/
theorem sqDist_snoc {d : ℕ} (x o : Fin d → ℚ) (z h : ℚ) :
    sqDist (Fin.snoc x z) (Fin.snoc o h) = sqDist x o + (z - h) ^ 2 := by
  unfold sqDist
  have hsub : (Fin.snoc x z - Fin.snoc o h : Fin (d + 1) → ℚ) = Fin.snoc (α := fun _ => ℚ) (x - o) (z - h) := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  rw [hsub, sqNorm_snoc]

/-- Any `v : Fin (d + 1) → ℚ` decomposes as `Fin.snoc (Fin.init v) (v (Fin.last d))`. -/
theorem snoc_init_last {d : ℕ} (v : Fin (d + 1) → ℚ) : Fin.snoc (Fin.init v) (v (Fin.last d)) = v := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp [Fin.init]

/-- Each coordinate difference squared is at most `sqDist`. -/
theorem coord_sub_sq_le_sqDist {d : ℕ} (x o : Fin d → ℚ) (i : Fin d) : (x i - o i) ^ 2 ≤ sqDist x o := by
  unfold sqDist sqNorm dotProduct
  have hle : (x - o) i * (x - o) i ≤ ∑ j : Fin d, (x - o) j * (x - o) j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  simpa [sq] using hle

/-- Squared-norm criterion for `sqBall r o ⊆ halfspaceLt α β`. -/
theorem sqBall_subset_halfspaceLt_of_sq {d : ℕ} {r : ℚ} (_hr : 0 < r) (o α : Fin d → ℚ) (β : ℚ) (ho : α ⬝ᵥ o < β)
    (hsq : sqNorm α * r ^ 2 ≤ (β - α ⬝ᵥ o) ^ 2) :
    sqBall r o ⊆ halfspaceLt α β := by
  intro x hx; change sqDist x o < r ^ 2 at hx; change α ⬝ᵥ x < β; have hdiff_pos : 0 < β - α ⬝ᵥ o := sub_pos.mpr ho
  have hdot_eq : α ⬝ᵥ x - α ⬝ᵥ o = α ⬝ᵥ (x - o) := by rw [dotProduct_sub]
  by_cases hα : α = 0
  · subst hα; simp only [zero_dotProduct] at ho ⊢; exact ho
  · have hα_pos : 0 < sqNorm α := by
      have hne : sqNorm α ≠ 0 := fun hz => hα ((sqNorm_eq_zero_iff α).mp hz)
      exact lt_of_le_of_ne (sqNorm_nonneg α) hne.symm
    have hcs : (α ⬝ᵥ (x - o)) ^ 2 ≤ sqNorm α * sqDist x o := dotProduct_sq_le_sqNorm_mul α (x - o)
    have hlt_sq : (α ⬝ᵥ (x - o)) ^ 2 < (β - α ⬝ᵥ o) ^ 2 :=
      lt_of_le_of_lt hcs (lt_of_lt_of_le (mul_lt_mul_of_pos_left hx hα_pos) hsq)
    have hlt_abs : α ⬝ᵥ (x - o) < β - α ⬝ᵥ o := by
      by_contra hge; push Not at hge; have : (β - α ⬝ᵥ o) ^ 2 ≤ (α ⬝ᵥ (x - o)) ^ 2 := (by nlinarith); linarith
    linarith

/-- Converse: if `sqBall r o ⊆ polyhedron A b` with `0 < r` and `A i ≠ 0`, then
`A i ⬝ᵥ o < b i` and `sqNorm (A i) * r ^ 2 ≤ (b i - A i ⬝ᵥ o) ^ 2`. -/
theorem sqBall_subset_polyhedron_row_bounds {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {b : Fin m → ℚ} {r : ℚ} (hr : 0 < r) {o : Fin d → ℚ}
    (hball : sqBall r o ⊆ polyhedron A b) (i : Fin m) (hAi : A i ≠ 0) :
    A i ⬝ᵥ o < b i ∧ sqNorm (A i) * r ^ 2 ≤ (b i - A i ⬝ᵥ o) ^ 2 := by
  have hAi_pos : 0 < sqNorm (A i) :=
    lt_of_le_of_ne (sqNorm_nonneg _) fun hz => hAi ((sqNorm_eq_zero_iff _).mp hz.symm)
  have hball_pt : ∀ t : ℚ, t ^ 2 * sqNorm (A i) < r ^ 2 → o + t • A i ∈ sqBall r o := fun t ht => by
    change sqDist (o + t • A i) o < r ^ 2; rwa [sqDist, show o + t • A i - o = t • A i by ext j; simp, sqNorm_smul]
  have ho_le : A i ⬝ᵥ o ≤ b i := hball (mem_sqBall_self hr o) i
  have hstrict : A i ⬝ᵥ o < b i := by
    by_contra hle; have heq : A i ⬝ᵥ o = b i := le_antisymm ho_le (not_lt.mp hle)
    let den : ℚ := 2 * (1 + l1Norm (A i)); let t : ℚ := r / den
    have hpos1 : 0 < 1 + l1Norm (A i) := by linarith [l1Norm_nonneg (A i)]
    have hsq_le : sqNorm (A i) ≤ (1 + l1Norm (A i)) ^ 2 := by nlinarith [sqNorm_le_l1Norm_sq (A i), l1Norm_nonneg (A i)]
    have ht_ball : t ^ 2 * sqNorm (A i) < r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg t)
      have h2 : t ^ 2 * (1 + l1Norm (A i)) ^ 2 = r ^ 2 / 4 := by
        dsimp only [t, den]; field_simp [ne_of_gt hpos1]; norm_num
      linarith [pow_pos hr 2]
    have hmem := hball (hball_pt t ht_ball) i; change A i ⬝ᵥ (o + t • A i) ≤ b i at hmem
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, heq] at hmem; unfold sqNorm at hAi_pos
    linarith [mul_pos (div_pos hr (by linarith : 0 < den)) hAi_pos]
  refine ⟨hstrict, ?_⟩; by_contra hgt; push Not at hgt
  let s : ℚ := b i - A i ⬝ᵥ o; have hs_pos : 0 < s := sub_pos.mpr hstrict
  let B : ℚ := 2 * sqNorm (A i) * (s + sqNorm (A i) * r + 1)
  have hB_pos : 0 < B := mul_pos (by positivity) (by nlinarith [mul_nonneg hAi_pos.le hr.le])
  let eps : ℚ := min ((sqNorm (A i) * r ^ 2 - s ^ 2) / B) (r / 2)
  have heps_pos : 0 < eps := lt_min (div_pos (sub_pos.mpr hgt) hB_pos) (half_pos hr)
  let t : ℚ := s / sqNorm (A i) + eps
  have hmul : eps * B ≤ sqNorm (A i) * r ^ 2 - s ^ 2 := (le_div_iff₀ hB_pos).mp (min_le_left _ _)
  have hbound : 2 * sqNorm (A i) * s + sqNorm (A i) ^ 2 * eps < B := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_trans (min_le_right _ _) (by linarith) : eps ≤ r) (sq_nonneg (sqNorm (A i)))
    dsimp only [B]; nlinarith
  have hsq_lt : (s + sqNorm (A i) * eps) ^ 2 < sqNorm (A i) * r ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hbound heps_pos]
  have hid : sqNorm (A i) * (t ^ 2 * sqNorm (A i)) = (s + sqNorm (A i) * eps) ^ 2 := by
    dsimp only [t]; field_simp [ne_of_gt hAi_pos]
  have hmem := hball (hball_pt t (lt_of_mul_lt_mul_left (hid ▸ hsq_lt) hAi_pos.le)) i
  change A i ⬝ᵥ (o + t • A i) ≤ b i at hmem; rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hmem
  have hval : t * sqNorm (A i) = s + eps * sqNorm (A i) := by dsimp only [t]; field_simp [ne_of_gt hAi_pos]
  dsimp only [s] at hval; unfold sqNorm at hAi_pos hval; linarith [mul_pos heps_pos hAi_pos]

/-- Active inequality indices of `x` in `A *ᵥ x ≤ b`. -/
def activeSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (x : Fin d → ℚ) : Finset (Fin m) :=
  Finset.univ.filter fun i => A i ⬝ᵥ x = b i

/-- A `d`-element subset `U : Finset (Fin m)` is a basis of `A` when its rows are linearly
independent over `ℚ`. -/
def IsBasis {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (U : Finset (Fin m)) : Prop :=
  U.card = d ∧ LinearIndependent ℚ (fun u : U => A u.1)

/-- Canonical `d × d` submatrix of `A` on a `d`-element row set `U`. -/
noncomputable def basisMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hcard : U.card = d) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun r : Fin d => A ((U.orderIsoOfFin hcard r).1)

/-- Row `r` of `basisMatrix A U hcard` is row `(U.orderIsoOfFin hcard r).1` of `A`. -/
theorem basisMatrix_row {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hcard : U.card = d) (r : Fin d) :
    basisMatrix A U hcard r = A ((U.orderIsoOfFin hcard r).1) := rfl

/-- `basisMatrix A U hcard` is invertible iff `IsBasis A U`. -/
theorem basisMatrix_det_ne_zero_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hcard : U.card = d) :
    (basisMatrix A U hcard).det ≠ 0 ↔ IsBasis A U := by
  have he : LinearIndependent ℚ (fun r : Fin d => (basisMatrix A U hcard) r) ↔
      LinearIndependent ℚ (fun u : U => A u.1) := by
    let e := U.orderIsoOfFin hcard; constructor
    · intro h
      have hcomp : (fun u : U => A u.1) = (fun r : Fin d => (basisMatrix A U hcard) r) ∘ e.symm := by
        ext u j; change A u.1 j = basisMatrix A U hcard (e.symm u) j
        rw [basisMatrix_row, show e (e.symm u) = u from e.apply_symm_apply u]
      rw [hcomp]; exact h.comp _ e.symm.injective
    · intro h
      have hcomp : (fun r : Fin d => (basisMatrix A U hcard) r) = (fun u : U => A u.1) ∘ fun r => e r := by
        ext r j; rfl
      rw [hcomp]; exact h.comp _ e.injective
  have hunit : LinearIndependent ℚ (basisMatrix A U hcard).row ↔ (basisMatrix A U hcard).det ≠ 0 := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hdet; exact ⟨hcard, he.mp (hunit.mpr hdet)⟩
  · intro hB; exact hunit.mp (he.mpr hB.2)

/-- If the `basisMatrix` on a `d`-element row set `U` has trivial kernel, then `U` is a basis. -/
theorem isBasis_of_ker_eq_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (U : Finset (Fin m)) (hcard : U.card = d)
    (hker : ∀ v : Fin d → ℚ, basisMatrix A U hcard *ᵥ v = 0 → v = 0) :
    IsBasis A U := by
  let M := basisMatrix A U hcard
  have hM_inj : Function.Injective M.mulVecLin := by rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; exact hker
  have hrange : LinearMap.range M.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_; rw [LinearMap.finrank_range_of_inj hM_inj, Module.finrank_fin_fun]
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp hrange
  choose col hcol using fun j : Fin d => hsurj (Pi.single j 1)
  let N : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => col j i
  have hMN : M * N = 1 := by
    ext i j; change M i ⬝ᵥ (fun k => N k j) = (1 : Matrix (Fin d) (Fin d) ℚ) i j; have hci := congrFun (hcol j) i
    simpa [N, Matrix.mulVec, Matrix.one_apply, Pi.single_apply, eq_comm] using hci
  have hdet_mul : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  have hdet : M.det ≠ 0 := fun h => by rw [h, zero_mul] at hdet_mul; norm_num at hdet_mul
  exact (basisMatrix_det_ne_zero_iff A U hcard).mp hdet

/-- The unique basic solution `A_U⁻¹ b_U` associated with a basis `U` of `A`. -/
noncomputable def basicSol {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) : Fin d → ℚ :=
  (basisMatrix A U hU.1)⁻¹ *ᵥ (fun r : Fin d => b (U.orderIsoOfFin hU.1 r).1)

/-- `basicSol A b U hU` satisfies equality on all rows in `U`. -/
theorem basicSol_eq_on {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) :
    ∀ i ∈ U, A i ⬝ᵥ basicSol A b U hU = b i := by
  intro i hi; let e := U.orderIsoOfFin hU.1; let r := e.symm ⟨i, hi⟩
  have hdet : IsUnit (basisMatrix A U hU.1).det :=
    isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  have hmul : basisMatrix A U hU.1 *ᵥ basicSol A b U hU = fun k : Fin d => b (e k).1 := by
    unfold basicSol; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hr := congrFun hmul r; have hir : (e r).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hrow : (basisMatrix A U hU.1) r = A i := by rw [basisMatrix_row, hir]
  change (basisMatrix A U hU.1) r ⬝ᵥ basicSol A b U hU = b (e r).1 at hr; rwa [hrow, hir] at hr

/-- Any vector satisfying `∀ i ∈ U, A i ⬝ᵥ x = b i` equals `basicSol A b U hU`. -/
theorem eq_basicSol_of_forall_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) {x : Fin d → ℚ} (hx : ∀ i ∈ U, A i ⬝ᵥ x = b i) :
    x = basicSol A b U hU := by
  let e := U.orderIsoOfFin hU.1
  have hdet : IsUnit (basisMatrix A U hU.1).det :=
    isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  have hmul : basisMatrix A U hU.1 *ᵥ x = fun r : Fin d => b (e r).1 := by
    ext r; change (basisMatrix A U hU.1) r ⬝ᵥ x = b (e r).1; rw [basisMatrix_row]; exact hx (e r).1 (e r).2
  have hinv := congrArg ((basisMatrix A U hU.1)⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv; exact hinv

/-- Boundedness predicate for a set `P ⊆ ℚ^d` via squared norm. -/
def IsBoundedPoly {d : ℕ} (P : Set (Fin d → ℚ)) : Prop := ∃ R : ℚ, ∀ x ∈ P, sqNorm x ≤ R

/-- Non-degenerate system of linear inequalities (Definition 2.1): feasible, nonzero row
normals, and every basic solution of `H(A, b)` satisfies equality on no row outside its basis. -/
def IsNonDegenerateSystem {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Prop :=
  (∃ x0, A *ᵥ x0 ≤ b) ∧ (∀ i : Fin m, A i ≠ 0) ∧
  (∀ (U : Finset (Fin m)) (hU : IsBasis A U),
    ∀ i : Fin m, i ∉ U → A i ⬝ᵥ basicSol A b U hU ≠ b i)

/-- Totally non-degenerate system of linear inequalities (Definition 2.1): feasible, nonzero
row normals, every `k ≤ d` hyperplanes have linearly independent normals, and every `> d`
hyperplanes have empty intersection. -/
def IsTotallyNonDegenerateSystem {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) : Prop :=
  (∃ x0, A *ᵥ x0 ≤ b) ∧ (∀ i : Fin m, A i ≠ 0) ∧
  (∀ K : Finset (Fin m), K.card ≤ d → LinearIndependent ℚ (fun k : K => A k.1)) ∧
  (∀ K : Finset (Fin m), d < K.card → ¬ ∃ x : Fin d → ℚ, ∀ k ∈ K, A k ⬝ᵥ x = b k)

/-- Every totally non-degenerate system is non-degenerate. -/
theorem isNonDegenerateSystem_of_totally {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {b : Fin m → ℚ} (ht : IsTotallyNonDegenerateSystem A b) :
    IsNonDegenerateSystem A b := by
  refine ⟨ht.1, ht.2.1, fun U hU i hi heq => ?_⟩; let K := insert i U
  have hcard : d < K.card := by rw [Finset.card_insert_of_notMem hi, hU.1]; omega
  refine ht.2.2.2 K hcard ⟨basicSol A b U hU, fun k hk => ?_⟩; rcases Finset.mem_insert.mp hk with rfl | hkU
  · exact heq
  · exact basicSol_eq_on A b U hU k hkU

/-- Simplex-containing system (Definition 2.3): non-degenerate with a `(d + 1)`-row subsystem `I`
defining a bounded polyhedron `P_I`. -/
def IsSimplexContaining {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Prop :=
  IsNonDegenerateSystem A b ∧ ∃ I : Finset (Fin m), I.card = d + 1 ∧
    IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i}

/-- Simple H-system: every extreme point of `P = {x | A *ᵥ x ≤ b}` has active set of
cardinality `d` forming a basis of `A`. -/
def IsSimpleHSystem {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Prop :=
  ∀ v ∈ (polyhedron A b).extremePoints ℚ, IsBasis A (activeSet A b v)

/-- If `P = polyhedron A b` is bounded and nonempty with `x0 ∈ P`, any vector in the recession
cone (`A *ᵥ u ≤ 0`) is `0`. -/
theorem ker_eq_zero_of_bounded {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (polyhedron A b)) {x0 : Fin d → ℚ} (hx0 : x0 ∈ polyhedron A b)
    {u : Fin d → ℚ} (hu : A *ᵥ u ≤ 0) : u = 0 := by
  rcases hbnd with ⟨R, hR⟩; by_contra hne
  have hu_pos : 0 < sqNorm u := lt_of_le_of_ne (sqNorm_nonneg u) fun h => hne ((sqNorm_eq_zero_iff u).mp h.symm)
  let t : ℚ := (|R| + 2 * |x0 ⬝ᵥ u| + 1) / sqNorm u + 1
  have ht_pos : 0 < t := by have := div_nonneg (by positivity : 0 ≤ |R| + 2 * |x0 ⬝ᵥ u| + 1) hu_pos.le; linarith
  have hmem : x0 + t • u ∈ polyhedron A b := fun i => by
    change A i ⬝ᵥ (x0 + t • u) ≤ b i; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [show A i ⬝ᵥ x0 ≤ b i from hx0 i,
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (show A i ⬝ᵥ u ≤ 0 from hu i)]
  have hleR := hR (x0 + t • u) hmem
  have hexp : sqNorm (x0 + t • u) = sqNorm x0 + 2 * t * (x0 ⬝ᵥ u) + t ^ 2 * sqNorm u := by
    unfold sqNorm; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm u x0]; ring
  have htu : |R| + 2 * |x0 ⬝ᵥ u| + 1 < t * sqNorm u := by
    have heq := div_mul_cancel₀ (|R| + 2 * |x0 ⬝ᵥ u| + 1) hu_pos.ne'; dsimp only [t]; nlinarith
  have ht1 : 1 ≤ t := by have := div_nonneg (by positivity : 0 ≤ |R| + 2 * |x0 ⬝ᵥ u| + 1) hu_pos.le; linarith
  have hquad : t * (t * sqNorm u + 2 * (x0 ⬝ᵥ u)) > t * (|R| + 1) :=
    mul_lt_mul_of_pos_left (by linarith [neg_abs_le (x0 ⬝ᵥ u)]) ht_pos
  have heq_q : 2 * t * (x0 ⬝ᵥ u) + t ^ 2 * sqNorm u = t * (t * sqNorm u + 2 * (x0 ⬝ᵥ u)) := by ring
  have htR : |R| + 1 ≤ t * (|R| + 1) := le_mul_of_one_le_left (by positivity) ht1
  linarith [sqNorm_nonneg x0, le_abs_self R]

/-- Any polyhedron with zero recession cone (`∀ u, A *ᵥ u ≤ 0 → u = 0`) is bounded. -/
theorem isBoundedPoly_of_recession_zero {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} (hm : 0 < m)
    (hrec : ∀ u : Fin d → ℚ, A *ᵥ u ≤ 0 → u = 0) :
    IsBoundedPoly (polyhedron A b) := by
  classical
  let φ : ℕ := max (2 * d + 2) (Finset.univ.sup fun i : Fin m => ineqBitSize (A i) (b i))
  have hφ : ∀ i : Fin m, ineqBitSize (A i) (b i) ≤ φ := fun i =>
    le_trans (Finset.le_sup (f := fun j : Fin m => ineqBitSize (A j) (b j)) (Finset.mem_univ i)) (le_max_right _ _)
  obtain ⟨k, l, x, y, hEq, _, _, hy_rec⟩ := polyhedron_hrep_to_vrep_bounded hm A b φ hφ
  have hy0 : ∀ j : Fin l, intVecToRat (y j) = 0 := fun j => hrec _ (hy_rec j)
  by_cases hk : k = 0
  · subst hk; refine ⟨0, fun z hz => ?_⟩; change z ∈ {z | A *ᵥ z ≤ b} at hz; rw [hEq] at hz
    rcases hz with ⟨_, hxPart, _, _, _⟩; simp [Set.range_eq_empty] at hxPart
  · let Rk : ℚ := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ (fun i : Fin k => sqNorm (x i))
    refine ⟨Rk, fun z hz => ?_⟩; change z ∈ {z | A *ᵥ z ≤ b} at hz; rw [hEq] at hz
    rcases hz with ⟨xPart, hxPart, yPart, hyPart, hz_eq⟩
    have hyPart0 : yPart = 0 := by
      change yPart ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) at hyPart
      rw [PointedCone.mem_hull_set] at hyPart; rcases hyPart with ⟨fc, hsupp, _, hy_eq⟩; rw [← hy_eq, Finsupp.sum]
      exact Finset.sum_eq_zero fun u hu => by
        rcases hsupp hu with ⟨j, rfl⟩; change fc (intVecToRat (y j)) • intVecToRat (y j) = 0; rw [hy0 j, smul_zero]
    rw [hyPart0] at hz_eq; change xPart + 0 = z at hz_eq; rw [add_zero] at hz_eq; rw [← hz_eq]
    rw [convexHull_range_eq_exists_affineCombination] at hxPart; rcases hxPart with ⟨s, μ, hμ_nn, hμ_sum, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
    have hdot_le : ∀ i j : Fin k, x i ⬝ᵥ x j ≤ Rk := fun i j => by
      have hi : sqNorm (x i) ≤ Rk := Finset.le_sup' (fun t : Fin k => sqNorm (x t)) (Finset.mem_univ i)
      have hj : sqNorm (x j) ≤ Rk := Finset.le_sup' (fun t : Fin k => sqNorm (x t)) (Finset.mem_univ j)
      have hid : sqNorm (x i - x j) = sqNorm (x i) - 2 * (x i ⬝ᵥ x j) + sqNorm (x j) := by
        unfold sqNorm; rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (x j) (x i)]; ring
      linarith [sqNorm_nonneg (x i - x j)]
    unfold sqNorm; rw [sum_dotProduct]
    calc ∑ i ∈ s, (μ i • x i) ⬝ᵥ ∑ j ∈ s, μ j • x j
        = ∑ i ∈ s, ∑ j ∈ s, μ i * μ j * (x i ⬝ᵥ x j) := Finset.sum_congr rfl fun i _ => by
          rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, μ i * μ j * Rk := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hdot_le i j) (mul_nonneg (hμ_nn i hi) (hμ_nn j hj))
      _ = Rk := by
          have hfac : ∑ i ∈ s, ∑ j ∈ s, μ i * μ j * Rk = (∑ i ∈ s, μ i) * (∑ j ∈ s, μ j) * Rk := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]
          rw [hfac, hμ_sum, one_mul, one_mul]

/-- Step `t > 0` keeping `x ± t • dir ∈ polyhedron A b` when `S`-rows vanish on `dir`
and all rows outside `S` are strict at `x`. -/
theorem exists_step_of_strict_rows {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {b : Fin m → ℚ} (S : Finset (Fin m)) {x dir : Fin d → ℚ}
    (hx_S : ∀ i ∈ S, A i ⬝ᵥ x ≤ b i) (hdir_S : ∀ i ∈ S, A i ⬝ᵥ dir = 0) (hx_out : ∀ i ∉ S, A i ⬝ᵥ x < b i) :
    ∃ t : ℚ, 0 < t ∧ (x + t • dir ∈ polyhedron A b) ∧ (x - t • dir ∈ polyhedron A b) := by
  classical
  let nonS : Finset (Fin m) := Finset.univ.filter fun i => i ∉ S
  obtain ⟨t, ht_pos, ht_bnd⟩ : ∃ t : ℚ, 0 < t ∧ ∀ i ∈ nonS, t * |A i ⬝ᵥ dir| ≤ b i - A i ⬝ᵥ x := by
    by_cases hne : nonS.Nonempty
    · let ratio (i : Fin m) : ℚ := (b i - A i ⬝ᵥ x) / (1 + |A i ⬝ᵥ dir|)
      obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image nonS ratio hne
      have hr0_pos : 0 < ratio i0 := div_pos (sub_pos.mpr (hx_out i0 (Finset.mem_filter.mp hi0).2)) (by positivity)
      refine ⟨ratio i0, hr0_pos, fun i hi => ?_⟩; have hden_pos : 0 < 1 + |A i ⬝ᵥ dir| := (by positivity)
      have hmul := mul_le_mul_of_nonneg_right (hmin i hi) hden_pos.le; rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
      linarith [mul_le_mul_of_nonneg_left (by linarith : |A i ⬝ᵥ dir| ≤ 1 + |A i ⬝ᵥ dir|) hr0_pos.le]
    · exact ⟨1, one_pos, fun i hi => absurd ⟨i, hi⟩ hne⟩
  refine ⟨t, ht_pos, fun i => ?_, fun i => ?_⟩
  · change A i ⬝ᵥ (x + t • dir) ≤ b i; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    if hi : i ∈ S then rw [hdir_S i hi, mul_zero, add_zero]; exact hx_S i hi
    else linarith [ht_bnd i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      mul_le_mul_of_nonneg_left (le_abs_self (A i ⬝ᵥ dir)) ht_pos.le]
  · change A i ⬝ᵥ (x - t • dir) ≤ b i; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    if hi : i ∈ S then rw [hdir_S i hi, mul_zero, sub_zero]; exact hx_S i hi
    else linarith [ht_bnd i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      mul_le_mul_of_nonneg_left (neg_le_abs (A i ⬝ᵥ dir)) ht_pos.le]

/-- Dimension-1 kernel characterization for `(d - 1)` linearly independent rows of `A`. -/
theorem exists_smul_of_perp_rows {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (K : Finset (Fin m)) (hK_card : K.card = d - 1)
    (hK_li : LinearIndependent ℚ (fun k : K => A k.1)) :
    (∃ dir0 : Fin d → ℚ, dir0 ≠ 0 ∧ ∀ k ∈ K, A k ⬝ᵥ dir0 = 0) ∧
    (∀ dir : Fin d → ℚ, dir ≠ 0 → (∀ k ∈ K, A k ⬝ᵥ dir = 0) →
      ∀ v : Fin d → ℚ, (∀ k ∈ K, A k ⬝ᵥ v = 0) → ∃ c : ℚ, v = c • dir) := by
  classical
  let eK := K.orderIsoOfFin hK_card; let MK : Matrix (Fin (d - 1)) (Fin d) ℚ := Matrix.of fun r => A (eK r).1
  have hMK_injT : Function.Injective MKᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hlin : ∑ k : K, w (eK.symm k) • A k.1 = 0 := by
      ext j; have hj := congrFun hw j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← Equiv.sum_comp eK.toEquiv (fun k : K => w (eK.symm k) * A k.1 j)]
      simpa [MK, Matrix.of_apply, mul_comm] using hj
    have hw0 := Fintype.linearIndependent_iff.mp hK_li (fun k => w (eK.symm k)) hlin; ext r; simpa using hw0 (eK r)
  have hker_dim : Module.finrank ℚ (LinearMap.ker MK.mulVecLin) = 1 := by
    have hrank : Module.finrank ℚ (LinearMap.range MK.mulVecLin) = d - 1 := by
      have h1 : MK.rank = MKᵀ.rank := (Matrix.rank_transpose MK).symm
      have h2 : MKᵀ.rank = d - 1 := by
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hMK_injT, Module.finrank_fin_fun]
      exact h1.trans h2
    have hrn := LinearMap.finrank_range_add_finrank_ker MK.mulVecLin; rw [hrank, Module.finrank_fin_fun] at hrn; omega
  have hmem_ker : ∀ u : Fin d → ℚ, (∀ k ∈ K, A k ⬝ᵥ u = 0) → u ∈ LinearMap.ker MK.mulVecLin :=
    fun u hu => by ext r; exact hu (eK r).1 (eK r).2
  constructor
  · have hne_bot : LinearMap.ker MK.mulVecLin ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_dim; omega
    obtain ⟨dir0, hmem0, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨dir0, hne0, fun k hk => by
      have h0 := congrFun hmem0 (eK.symm ⟨k, hk⟩); change A (eK (eK.symm ⟨k, hk⟩)).1 ⬝ᵥ dir0 = 0 at h0
      rwa [show (eK (eK.symm ⟨k, hk⟩)).1 = k from congrArg Subtype.val (eK.apply_symm_apply _)] at h0⟩
  · intro dir hdir_ne hdir_K v hv_K
    have hspan : Submodule.span ℚ {dir} = LinearMap.ker MK.mulVecLin := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem_ker dir hdir_K)))
      (by rw [finrank_span_singleton hdir_ne, hker_dim])
    exact Submodule.mem_span_singleton.mp (hspan ▸ hmem_ker v hv_K) |>.imp fun c h => h.symm

/-- Adjoining a row not orthogonal to `dir` yields a `d`-basis `insert j K`. -/
theorem isBasis_insert_of_dot_ne_zero {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (K : Finset (Fin m)) (hK_card : K.card = d - 1)
    (hK_li : LinearIndependent ℚ (fun k : K => A k.1))
    {dir : Fin d → ℚ} (hdir_ne : dir ≠ 0) (hdir_K : ∀ k ∈ K, A k ⬝ᵥ dir = 0) (j : Fin m) (hj_dot : A j ⬝ᵥ dir ≠ 0) :
    IsBasis A (insert j K) := by
  have hj_not_K : j ∉ K := fun hj => hj_dot (hdir_K j hj)
  have hcard : (insert j K).card = d := by rw [Finset.card_insert_of_notMem hj_not_K, hK_card]; omega
  refine isBasis_of_ker_eq_zero A (insert j K) hcard fun v hv => ?_
  have hv_all : ∀ r ∈ insert j K, A r ⬝ᵥ v = 0 := fun r hr => by
    let s := ((insert j K).orderIsoOfFin hcard).symm ⟨r, hr⟩; have hs := congrFun hv s
    change basisMatrix A (insert j K) hcard s ⬝ᵥ v = 0 at hs; rw [basisMatrix_row] at hs
    have heq : ((insert j K).orderIsoOfFin hcard s).1 = r :=
      congrArg Subtype.val (((insert j K).orderIsoOfFin hcard).apply_symm_apply ⟨r, hr⟩)
    rwa [heq] at hs
  obtain ⟨c, rfl⟩ := (exists_smul_of_perp_rows hd A K hK_card hK_li).2 dir hdir_ne hdir_K
    v fun k hk => hv_all k (Finset.mem_insert_of_mem hk)
  have hj0 := hv_all j (Finset.mem_insert_self _ _); rw [dotProduct_smul, smul_eq_mul] at hj0
  rcases mul_eq_zero.mp hj0 with rfl | hd0
  · rw [zero_smul]
  · exact absurd hd0 hj_dot

/-- Private helper: if the active rows of `A` at `x` span `ℚ^d`, extract a basis `U ⊆ activeSet A b x`. -/
private theorem extract_basis_of_activeSet_span_top {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} {x : Fin d → ℚ}
    (hspan : Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1) = ⊤) :
    ∃ U ⊆ activeSet A b x, IsBasis A U := by
  classical
  obtain ⟨bset, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range fun i : activeSet A b x => A i.1)
  have hb_fin : bset.Finite := Set.Finite.subset (Set.finite_range _) hb_sub
  have hpre : ∀ w : bset, ∃ i ∈ activeSet A b x, A i = w.1 := fun w => by
    rcases hb_sub w.2 with ⟨⟨i, hi⟩, hAi⟩; exact ⟨i, hi, hAi⟩
  choose f hf_mem hf_eq using hpre
  let U : Finset (Fin m) := hb_fin.toFinset.attach.image fun w => f ⟨w.1, hb_fin.mem_toFinset.mp w.2⟩
  have hU_sub : U ⊆ activeSet A b x := fun i hi => by
    rcases Finset.mem_image.mp hi with ⟨⟨w, hw⟩, _, rfl⟩; exact hf_mem ⟨w, hb_fin.mem_toFinset.mp hw⟩
  have hU_range : Set.range (fun u : U => A u.1) = bset := by
    ext y; constructor
    · rintro ⟨⟨i, hi⟩, hAi⟩; rcases Finset.mem_image.mp hi with ⟨⟨w, hw⟩, _, rfl⟩
      change A (f ⟨w, hb_fin.mem_toFinset.mp hw⟩) = y at hAi
      rw [hf_eq ⟨w, hb_fin.mem_toFinset.mp hw⟩] at hAi; exact hAi ▸ hb_fin.mem_toFinset.mp hw
    · intro hy; exact ⟨⟨f ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hb_fin.mem_toFinset.mpr hy⟩,
        Finset.mem_attach _ _, rfl⟩⟩, hf_eq ⟨y, hy⟩⟩
  have hU_li : LinearIndependent ℚ (fun u : U => A u.1) := by
    have hinj : Function.Injective (fun u : U => A u.1) := fun ⟨i1, hi1⟩ ⟨i2, hi2⟩ heq => by
      rcases Finset.mem_image.mp hi1 with ⟨⟨w1, hw1⟩, _, rfl⟩; rcases Finset.mem_image.mp hi2 with ⟨⟨w2, hw2⟩, _, rfl⟩
      dsimp only at heq; rw [hf_eq ⟨w1, hb_fin.mem_toFinset.mp hw1⟩, hf_eq ⟨w2, hb_fin.mem_toFinset.mp hw2⟩] at heq
      subst heq; rfl
    exact hb_li.comp (fun u : U => ⟨A u.1, hU_range ▸ ⟨u, rfl⟩⟩) fun _ _ hab => hinj (congrArg Subtype.val hab)
  have hU_card : U.card = d := by
    have hfin := Module.finrank_eq_card_basis (Module.Basis.mk hU_li (by rw [hU_range, hb_span, hspan]))
    rw [Module.finrank_fin_fun, Fintype.card_coe] at hfin; exact hfin.symm
  exact ⟨U, hU_sub, hU_card, hU_li⟩

/-- If rows in `S` fail to span `ℚ^d`, there exists a nonzero vector orthogonal to `S`. -/
theorem exists_perp_of_span_ne_top {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (S : Finset (Fin m))
    (hne : Submodule.span ℚ (Set.range fun i : S => A i.1) ≠ ⊤) :
    ∃ dir : Fin d → ℚ, dir ≠ 0 ∧ ∀ i ∈ S, A i ⬝ᵥ dir = 0 := by
  classical
  let Aact : Matrix (Fin S.card) (Fin d) ℚ := Matrix.of fun r => A ((S.orderIsoOfFin rfl r).1)
  have hker : ∃ dir : Fin d → ℚ, dir ≠ 0 ∧ Aact *ᵥ dir = 0 := by
    by_contra hno; push Not at hno
    have hinj : LinearMap.ker Aact.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro dir hdir; by_contra hdn; exact hno dir hdn hdir
    have hrn := LinearMap.finrank_range_add_finrank_ker Aact.mulVecLin
    rw [hinj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    have hrankT : Module.finrank ℚ (LinearMap.range Aactᵀ.mulVecLin) = d := by
      change Aactᵀ.rank = d; rw [Matrix.rank_transpose Aact]; exact hrn
    have htopT := Submodule.eq_top_of_finrank_eq (by rw [hrankT, Module.finrank_fin_fun])
    refine hne (top_unique fun w _ => ?_); obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp htopT w
    have hcomb : w = ∑ k : Fin S.card, y k • Aact k := by
      ext j; have hj := congrFun hy j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomb]; exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨S.orderIsoOfFin rfl k, rfl⟩)
  rcases hker with ⟨dir, hdir0, hAact⟩; refine ⟨dir, hdir0, fun i hi => ?_⟩; let e := S.orderIsoOfFin rfl
  have hk := congrFun hAact (e.symm ⟨i, hi⟩); change Aact (e.symm ⟨i, hi⟩) ⬝ᵥ dir = 0 at hk
  rwa [show Aact (e.symm ⟨i, hi⟩) = A i by
    change A (e (e.symm ⟨i, hi⟩)).1 = A i; rw [e.apply_symm_apply]] at hk

/-- Any extreme point `v` of `polyhedron A b` contains a basis `U ⊆ activeSet A b v`. -/
theorem exists_basis_subset_activeSet_of_extremePoint {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} {v : Fin d → ℚ} (hv : v ∈ (polyhedron A b).extremePoints ℚ) :
    ∃ U ⊆ activeSet A b v, IsBasis A U := by
  classical
  have hRtop : Submodule.span ℚ (Set.range fun i : activeSet A b v => A i.1) = ⊤ := by
    by_contra hne; obtain ⟨dir, hdir0, hdir_act⟩ := exists_perp_of_span_ne_top A (activeSet A b v) hne
    obtain ⟨t, ht_pos, hplus, hminus⟩ := exists_step_of_strict_rows (activeSet A b v)
      (fun i _ => hv.1 i) hdir_act fun i hi =>
        lt_of_le_of_ne (hv.1 i) fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    have hmid : v ∈ openSegment ℚ (v + t • dir) (v - t • dir) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp; ring⟩
    have htd : t • dir = 0 := by simpa using show (v + t • dir) - v = 0 by rw [hv.2 hplus hminus hmid, sub_self]
    rcases smul_eq_zero.mp htd with h0 | h0
    · exact absurd h0 (ne_of_gt ht_pos)
    · exact hdir0 h0
  exact extract_basis_of_activeSet_span_top hRtop

/-- Conversely, every feasible basic solution `v = basicSol A b U hU` of `polyhedron A b`
is an extreme point of `polyhedron A b`. -/
theorem basicSol_mem_extremePoints {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    {U : Finset (Fin m)} (hU : IsBasis A U) (hfeas : basicSol A b U hU ∈ polyhedron A b) :
    basicSol A b U hU ∈ (polyhedron A b).extremePoints ℚ := by
  refine ⟨hfeas, fun p₁ hp₁ p₂ hp₂ ⟨a, c, ha, hc, hac, hcomb⟩ => ?_⟩
  have hact_p₁ : ∀ i ∈ U, A i ⬝ᵥ p₁ = b i := by
    intro i hi; have h1 : A i ⬝ᵥ p₁ ≤ b i := hp₁ i; have h2 : A i ⬝ᵥ p₂ ≤ b i := hp₂ i
    have hsum : a * (A i ⬝ᵥ p₁) + c * (A i ⬝ᵥ p₂) = b i := by
      have hv_eq := basicSol_eq_on A b U hU i hi; have := congrArg (A i ⬝ᵥ ·) hcomb
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this; linarith
    have hslack1 : 0 ≤ a * (b i - A i ⬝ᵥ p₁) := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr h1)
    have hslack2 : 0 ≤ c * (b i - A i ⬝ᵥ p₂) := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr h2)
    have hzero : a * (b i - A i ⬝ᵥ p₁) + c * (b i - A i ⬝ᵥ p₂) = 0 := by
      have : a * b i + c * b i = b i := (by rw [← add_mul, hac, one_mul]); linarith
    have ha0 : a * (b i - A i ⬝ᵥ p₁) = 0 := (by linarith); rcases mul_eq_zero.mp ha0 with h | h
    · linarith
    · linarith
  exact eq_basicSol_of_forall_eq A b U hU hact_p₁

/-- Every non-degenerate system is a simple H-system (`IsSimpleHSystem`). -/
theorem isSimpleHSystem_of_isNonDegenerate {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {b : Fin m → ℚ} (hnd : IsNonDegenerateSystem A b) : IsSimpleHSystem A b := by
  intro v hv; obtain ⟨U, hU_sub, hU⟩ := exists_basis_subset_activeSet_of_extremePoint hv
  have hv_eq : v = basicSol A b U hU :=
    eq_basicSol_of_forall_eq A b U hU fun i hi => (Finset.mem_filter.mp (hU_sub hi)).2
  have hact_eq : activeSet A b v = U := by
    apply Finset.Subset.antisymm
    · intro i hi
      by_contra hnot; have heq := (Finset.mem_filter.mp hi).2; rw [hv_eq] at heq; exact hnd.2.2 U hU i hnot heq
    · exact hU_sub
  rwa [hact_eq]

/-- Helper: given any `x0 ∈ polyhedron A b` (bounded) and linear objective `c`, there exists
an extreme point `v` of `polyhedron A b` with `c ⬝ᵥ v ≤ c ⬝ᵥ x0`. -/
theorem exists_extremePoint_le_obj_of_bounded {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {b : Fin m → ℚ} (hbnd : IsBoundedPoly (polyhedron A b))
    {x0 : Fin d → ℚ} (hx0 : x0 ∈ polyhedron A b) (c : Fin d → ℚ) :
    ∃ v ∈ (polyhedron A b).extremePoints ℚ, c ⬝ᵥ v ≤ c ⬝ᵥ x0 := by
  classical
  let rankAct (x : Fin d → ℚ) : ℕ := Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1))
  have hmain : ∀ (k : ℕ) (x : Fin d → ℚ), x ∈ polyhedron A b → c ⬝ᵥ x ≤ c ⬝ᵥ x0 →
      d - rankAct x ≤ k → ∃ v ∈ (polyhedron A b).extremePoints ℚ, c ⬝ᵥ v ≤ c ⬝ᵥ x0 := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hxP hcx hdiff
      by_cases hfull : rankAct x = d
      · have hRtop : Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [show Module.finrank ℚ _ = rankAct x from rfl, hfull, Module.finrank_fin_fun])
        obtain ⟨U, hU_sub, hU⟩ := extract_basis_of_activeSet_span_top hRtop
        have hx_eq := eq_basicSol_of_forall_eq A b U hU fun i hi => (Finset.mem_filter.mp (hU_sub hi)).2
        exact ⟨x, hx_eq ▸ basicSol_mem_extremePoints hU (hx_eq ▸ hxP), hcx⟩
      · have hRne : Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1) ≠ ⊤ := fun htop =>
          hfull (by change Module.finrank ℚ _ = d; rw [htop, finrank_top, Module.finrank_fin_fun])
        obtain ⟨dir0, hdir0, hact0⟩ := exists_perp_of_span_ne_top A (activeSet A b x) hRne
        let dir : Fin d → ℚ := if c ⬝ᵥ dir0 ≤ 0 then dir0 else -dir0
        have hdir_ne : dir ≠ 0 := by dsimp only [dir]; split_ifs; exact hdir0; exact neg_ne_zero.mpr hdir0
        have hdir_c : c ⬝ᵥ dir ≤ 0 := by dsimp only [dir]; split_ifs with h; exact h; rw [dotProduct_neg]; linarith
        have hdir_act : ∀ i ∈ activeSet A b x, A i ⬝ᵥ dir = 0 := fun i hi => by
          dsimp only [dir]; split_ifs; exact hact0 i hi; rw [dotProduct_neg, hact0 i hi, neg_zero]
        have hex_pos : ∃ i : Fin m, 0 < A i ⬝ᵥ dir := by
          by_contra hno; push Not at hno; exact hdir_ne (ker_eq_zero_of_bounded hbnd hxP fun i => hno i)
        rcases hex_pos with ⟨i0, hi0_pos⟩; let posRows := Finset.univ.filter fun i : Fin m => 0 < A i ⬝ᵥ dir
        let ratio (i : Fin m) : ℚ := (b i - A i ⬝ᵥ x) / (A i ⬝ᵥ dir)
        obtain ⟨i1, hi1_mem, hi1_min⟩ :=
          Finset.exists_min_image posRows ratio ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_pos⟩⟩
        have hi1_pos : 0 < A i1 ⬝ᵥ dir := (Finset.mem_filter.mp hi1_mem).2
        let t := ratio i1; have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hxP i1)) hi1_pos.le
        let x' := x + t • dir
        have hx'P : x' ∈ polyhedron A b := fun i => by
          change A i ⬝ᵥ (x + t • dir) ≤ b i; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          by_cases hdi : 0 < A i ⬝ᵥ dir
          · have hmul := mul_le_mul_of_nonneg_right (hi1_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩)) hdi.le
            rw [div_mul_cancel₀ _ hdi.ne'] at hmul; linarith
          · linarith [show A i ⬝ᵥ x ≤ b i from hxP i, mul_nonpos_of_nonneg_of_nonpos ht_nn (not_lt.mp hdi)]
        have hcx' : c ⬝ᵥ x' ≤ c ⬝ᵥ x0 := by
          change c ⬝ᵥ (x + t • dir) ≤ c ⬝ᵥ x0; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith [mul_nonpos_of_nonneg_of_nonpos ht_nn hdir_c]
        have hact_sub : activeSet A b x ⊆ activeSet A b x' := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdir_act i hi, mul_zero, add_zero]
          exact (Finset.mem_filter.mp hi).2⟩
        have hi1_act' : i1 ∈ activeSet A b x' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
            show t * (A i1 ⬝ᵥ dir) = b i1 - A i1 ⬝ᵥ x from div_mul_cancel₀ _ hi1_pos.ne']; ring⟩
        have hAi1_not : A i1 ∉ Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1) := fun hm => by
          rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hm with ⟨coeff, hc⟩
          have hsum : coeff.sum (fun i a => a • A i.1) ⬝ᵥ dir = 0 := by
            rw [Finsupp.sum, sum_dotProduct]; exact Finset.sum_eq_zero fun i _ => by
              rw [smul_dotProduct, smul_eq_mul, hdir_act i.1 i.2, mul_zero]
          rw [hc] at hsum; linarith
        let R0 := Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1)
        let R1 := Submodule.span ℚ (Set.range fun i : activeSet A b x' => A i.1)
        have hrank_lt' : rankAct x < rankAct x' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
          (Submodule.span_le.mpr fun _ ⟨⟨i, hi⟩, h⟩ => h ▸ Submodule.subset_span ⟨⟨i, hact_sub hi⟩, rfl⟩)
          fun heq => hAi1_not (by
            have hi : A i1 ∈ R1 := Submodule.subset_span ⟨⟨i1, hi1_act'⟩, rfl⟩
            dsimp only [R0, R1] at heq hi ⊢; rwa [heq]))
        have hrank_le : rankAct x ≤ d := by
          simpa [rankAct] using Submodule.finrank_le (Submodule.span ℚ (Set.range fun i : activeSet A b x => A i.1))
        exact ih (k - 1) (by omega) x' hx'P hcx' (by omega)
  exact hmain d x0 hx0 (le_refl _) (Nat.sub_le d _)

/-- Existence of a basis of `A` whenever `P = polyhedron A b` is nonempty and bounded. -/
theorem exists_basis_of_bounded {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (polyhedron A b)) {x0 : Fin d → ℚ} (hx0 : x0 ∈ polyhedron A b) :
    ∃ U : Finset (Fin m), IsBasis A U := by
  obtain ⟨v, hv, _⟩ := exists_extremePoint_le_obj_of_bounded hbnd hx0 0
  obtain ⟨U, _, hU⟩ := exists_basis_subset_activeSet_of_extremePoint hv; exact ⟨U, hU⟩

/-- **Dual Basis Ray:** For a basis `U` of `A` and index `k ∈ U`, the unique vector `r`
satisfying `A k ⬝ᵥ r = -1` and `A j ⬝ᵥ r = 0` for all `j ∈ U \ {k}`. -/
noncomputable def dualBasisRay {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) (k : U) : Fin d → ℚ :=
  (basisMatrix A U hU.1)⁻¹ *ᵥ Pi.single ((U.orderIsoOfFin hU.1).symm k) (-1 : ℚ)

/-- Characterization of `dualBasisRay`: `A j ⬝ᵥ dualBasisRay A U hU k = if j = k then -1 else 0`. -/
theorem dualBasisRay_dot {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (U : Finset (Fin m)) (hU : IsBasis A U) (k j : U) :
    A j.1 ⬝ᵥ dualBasisRay A U hU k = if j = k then -1 else 0 := by
  let e := U.orderIsoOfFin hU.1; let M := basisMatrix A U hU.1
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  have hmul : M *ᵥ dualBasisRay A U hU k = Pi.single (e.symm k) (-1 : ℚ) := by
    unfold dualBasisRay; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mulVec]
  have hj := congrFun hmul (e.symm j)
  have hrow : M (e.symm j) = A j.1 := by
    change basisMatrix A U hU.1 (e.symm j) = A j.1
    rw [basisMatrix_row, show e (e.symm j) = j from e.apply_symm_apply j]
  change M (e.symm j) ⬝ᵥ dualBasisRay A U hU k = _ at hj; rw [hrow] at hj; rw [hj, Pi.single_apply]
  have heq : (e.symm j = e.symm k) ↔ j = k := e.symm.injective.eq_iff; simp [heq]

/-- `dualBasisRay` is always nonzero. -/
theorem dualBasisRay_ne_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) (k : U) :
    dualBasisRay A U hU k ≠ 0 := fun h0 => by
  have := dualBasisRay_dot A U hU k k; simp only [ite_true, h0, dotProduct_zero] at this
  norm_num at this

/-- Every vector `u : Fin d → ℚ` decomposes along the dual basis rays of a basis `U`:
`u = ∑ k : U, (-(A k.1 ⬝ᵥ u)) • dualBasisRay A U hU k`. -/
theorem eq_sum_dualBasisRay {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) (u : Fin d → ℚ) :
    u = ∑ k : U, (-(A k.1 ⬝ᵥ u)) • dualBasisRay A U hU k := by
  let e := U.orderIsoOfFin hU.1; let M := basisMatrix A U hU.1
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  let rhs : Fin d → ℚ := ∑ k : U, (-(A k.1 ⬝ᵥ u)) • dualBasisRay A U hU k
  have hEq : M *ᵥ u = M *ᵥ rhs := by
    ext r; have hrow : M r = A (e r).1 := basisMatrix_row A U hU.1 r; change M r ⬝ᵥ u = M r ⬝ᵥ rhs; rw [hrow]
    have hrhs : A (e r).1 ⬝ᵥ rhs = A (e r).1 ⬝ᵥ u := by
      simp only [rhs, dotProduct_sum, dotProduct_smul, smul_eq_mul, dualBasisRay_dot]; rw [Finset.sum_eq_single (e r)]
      · simp
      · intro k _ hkne; have hne : e r ≠ k := Ne.symm hkne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact hrhs.symm
  have hinv := congrArg (M⁻¹ *ᵥ ·) hEq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet,
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv
  exact hinv

/-- **Basis-Row Exchange Lemma:** Swapping `k ∈ U` out of basis `U` and inserting `j1 ∉ U`
with `A j1 ⬝ᵥ dualBasisRay A U hU k ≠ 0` yields a valid basis `insert j1 (U.erase k)`. -/
theorem isBasis_insert_erase_of_dualBasisRay_ne_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) (k : U) {j1 : Fin m} (hj1 : j1 ∉ U)
    (hne : A j1 ⬝ᵥ dualBasisRay A U hU k ≠ 0) :
    IsBasis A (insert j1 (U.erase k.1)) := by
  classical
  let U' : Finset (Fin m) := insert j1 (U.erase k.1)
  have hj1_er : j1 ∉ U.erase k.1 := fun h => hj1 (Finset.mem_of_mem_erase h)
  have hcard : U'.card = d := by
    have hUcard : U.card = d := hU.1; have : 0 < U.card := Finset.card_pos.mpr ⟨k.1, k.2⟩
    rw [Finset.card_insert_of_notMem hj1_er, Finset.card_erase_of_mem k.2, hUcard]; omega
  refine ⟨hcard, Fintype.linearIndependent_iff.mpr fun w hw => ?_⟩
  have hdot : (∑ u : U', w u • A u.1) ⬝ᵥ dualBasisRay A U hU k = 0 := by rw [hw, zero_dotProduct]
  rw [sum_dotProduct, Finset.sum_eq_single ⟨j1, Finset.mem_insert_self _ _⟩] at hdot
  · rw [smul_dotProduct, smul_eq_mul] at hdot
    have hw_j1 : w ⟨j1, Finset.mem_insert_self _ _⟩ = 0 := (mul_eq_zero.mp hdot).resolve_right hne
    let w0 : U → ℚ := fun u => if h : u.1 ∈ U.erase k.1 then w ⟨u.1, Finset.mem_insert_of_mem h⟩ else 0
    let gU : Fin m → Fin d → ℚ := fun u => if h : u ∈ U.erase k.1 then w ⟨u, Finset.mem_insert_of_mem h⟩ • A u else 0
    let gU' : Fin m → Fin d → ℚ := fun u => if h : u ∈ U' then w ⟨u, h⟩ • A u else 0
    have hcoe_U : ∑ u : U, w0 u • A u.1 = ∑ u ∈ U.erase k.1, gU' u := by
      have h1 : ∑ u : U, w0 u • A u.1 = ∑ u ∈ U, gU u := by
        rw [← Finset.sum_coe_sort U gU]
        exact Finset.sum_congr rfl fun u _ => by dsimp only [w0, gU]; split_ifs <;> simp
      have hk0 : gU k.1 = 0 := by dsimp only [gU]; split_ifs with h; exact absurd h (Finset.notMem_erase _ _); rfl
      rw [h1, ← Finset.add_sum_erase U _ k.2, hk0, zero_add]
      exact Finset.sum_congr rfl fun u hu => by
        have hu1 : u ∈ U' := Finset.mem_insert_of_mem hu; dsimp only [gU, gU']; simp [hu, hu1]
    have hcoe_U' : ∑ u : U', w u • A u.1 = ∑ u ∈ U.erase k.1, gU' u := by
      have h1 : ∑ u : U', w u • A u.1 = ∑ u ∈ U', gU' u := by
        rw [← Finset.sum_coe_sort U' gU']; exact Finset.sum_congr rfl fun u _ => by simp [gU', u.2]
      have hj1_t : gU' j1 = 0 := by have hm : j1 ∈ U' := Finset.mem_insert_self _ _; simp [gU', hm, hw_j1]
      dsimp only [U'] at h1 ⊢; rw [h1, Finset.sum_insert hj1_er, hj1_t, zero_add]
    have hw0_zero := Fintype.linearIndependent_iff.mp hU.2 w0 (by rw [hcoe_U, ← hcoe_U', hw])
    intro u; rcases Finset.mem_insert.mp u.2 with heq | hu_er
    · rw [show u = ⟨j1, Finset.mem_insert_self _ _⟩ from Subtype.ext heq, hw_j1]
    · have h0 := hw0_zero ⟨u.1, Finset.mem_of_mem_erase hu_er⟩; dsimp only [w0] at h0; split_ifs at h0; exact h0
  · intro u _ hune; have hu_er := (Finset.mem_insert.mp u.2).resolve_left fun h => hune (Subtype.ext h)
    rw [smul_dotProduct, smul_eq_mul, dualBasisRay_dot A U hU k ⟨u.1, Finset.mem_of_mem_erase hu_er⟩]
    split_ifs with he
    · exact absurd he fun heq => (Finset.mem_erase.mp hu_er).1 (congrArg Subtype.val heq)
    · exact mul_zero _
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Ray exit helper for a bounded polyhedron `P = polyhedron A b`: starting from a feasible
point `u` and moving along `dir ≠ 0` with `A i ⬝ᵥ dir ≤ 0` for active rows, some `t > 0` hits
an inactive row `j1` with `0 < A j1 ⬝ᵥ dir` while staying in `P`. -/
theorem ray_exit_of_bounded_le {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (polyhedron A b)) {u dir : Fin d → ℚ} (hu : u ∈ polyhedron A b)
    (hdir_ne : dir ≠ 0) (hdir_le : ∀ i ∈ activeSet A b u, A i ⬝ᵥ dir ≤ 0) :
    ∃ (t : ℚ) (j1 : Fin m), 0 < t ∧ 0 < A j1 ⬝ᵥ dir ∧ j1 ∉ activeSet A b u ∧
      u + t • dir ∈ polyhedron A b ∧ A j1 ⬝ᵥ (u + t • dir) = b j1 ∧
      ∀ i ∈ activeSet A b u, A i ⬝ᵥ dir = 0 → A i ⬝ᵥ (u + t • dir) = b i := by
  classical
  let posRows : Finset (Fin m) := Finset.univ.filter fun j => 0 < A j ⬝ᵥ dir
  have hpos_ne : posRows.Nonempty := by
    by_contra hno
    exact hdir_ne (ker_eq_zero_of_bounded hbnd hu fun j => by
      by_contra hpos; push Not at hpos; exact hno ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
  let ratio (j : Fin m) : ℚ := (b j - A j ⬝ᵥ u) / (A j ⬝ᵥ dir)
  obtain ⟨j1, hj1_mem, hj1_min⟩ := Finset.exists_min_image posRows ratio hpos_ne
  have hj1_pos : 0 < A j1 ⬝ᵥ dir := (Finset.mem_filter.mp hj1_mem).2
  have hj1_not_act : j1 ∉ activeSet A b u := fun hm => by linarith [hdir_le j1 hm]
  have hstrict : A j1 ⬝ᵥ u < b j1 :=
    lt_of_le_of_ne (hu j1) fun heq => hj1_not_act (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
  let t : ℚ := ratio j1; have ht_pos : 0 < t := div_pos (sub_pos.mpr hstrict) hj1_pos
  refine ⟨t, j1, ht_pos, hj1_pos, hj1_not_act, fun j => ?_, ?_, fun i hi hi0 => ?_⟩
  · change A j ⬝ᵥ (u + t • dir) ≤ b j; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hdj : 0 < A j ⬝ᵥ dir
    · have hmul := mul_le_mul_of_nonneg_right (hj1_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩)) hdj.le
      rw [div_mul_cancel₀ _ (ne_of_gt hdj)] at hmul; linarith
    · linarith [show A j ⬝ᵥ u ≤ b j from hu j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hdj)]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
      show t * (A j1 ⬝ᵥ dir) = b j1 - A j1 ⬝ᵥ u from div_mul_cancel₀ _ (ne_of_gt hj1_pos)]; ring
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hi0, (Finset.mem_filter.mp hi).2, mul_zero, add_zero]

/-- Ray exit helper for a bounded polyhedron `P = polyhedron A b` along a vector orthogonal to
all active rows at `u`. -/
theorem ray_exit_of_bounded {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (polyhedron A b)) {u dir : Fin d → ℚ} (hu : u ∈ polyhedron A b)
    (hdir_ne : dir ≠ 0) (hdir_act : ∀ i ∈ activeSet A b u, A i ⬝ᵥ dir = 0) :
    ∃ (t : ℚ) (j1 : Fin m), 0 < t ∧ 0 < A j1 ⬝ᵥ dir ∧ j1 ∉ activeSet A b u ∧
      u + t • dir ∈ polyhedron A b ∧ A j1 ⬝ᵥ (u + t • dir) = b j1 ∧
      ∀ i ∈ activeSet A b u, A i ⬝ᵥ (u + t • dir) = b i :=
  let ⟨t, j1, ht, hj, hna, hm, he, ha⟩ := ray_exit_of_bounded_le hbnd hu hdir_ne fun i hi => (hdir_act i hi).le
  ⟨t, j1, ht, hj, hna, hm, he, fun i hi => ha i hi (hdir_act i hi)⟩

/-- **Step Along a Dual Basis Ray:** For a bounded `IsSimpleHSystem A b`, stepping from a
feasible basis `U` (`v = basicSol A b U hU`) along `dualBasisRay A U hU k` hits a unique
adjacent feasible basic solution `w = v + t • ray` (`t > 0`) on a new basis `insert j1 (U.erase k)`
with `activeSet w = insert j1 (U.erase k)` (when `IsNonDegenerateSystem`) or at least `U.erase k ⊆ activeSet w`
and `j1 ∈ activeSet w`. -/
theorem step_along_dualBasisRay {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hnd : IsNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (U : Finset (Fin m)) (hU : IsBasis A U) (hfeas : basicSol A b U hU ∈ polyhedron A b) (k : U) :
    ∃ (t : ℚ) (j1 : Fin m), 0 < t ∧ j1 ∉ U ∧
      0 < A j1 ⬝ᵥ dualBasisRay A U hU k ∧ let w := basicSol A b U hU + t • dualBasisRay A U hU k
      let U' := insert j1 (U.erase k.1)
      ∃ hU' : IsBasis A U', w = basicSol A b U' hU' ∧ w ∈ polyhedron A b ∧ w ≠ basicSol A b U hU := by
  classical
  let v := basicSol A b U hU; let ray := dualBasisRay A U hU k
  have hact_v : activeSet A b v = U := Finset.Subset.antisymm
    (fun i hi => by by_contra hni; exact hnd.2.2 U hU i hni (Finset.mem_filter.mp hi).2)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, basicSol_eq_on A b U hU i hi⟩)
  obtain ⟨t, j1, ht_pos, hj1_pos, hj1_not_act, hwP, hj1_eq, hact_eq⟩ :=
    ray_exit_of_bounded_le hbnd hfeas (dualBasisRay_ne_zero A U hU k) fun i hi => by
      rw [hact_v] at hi; rw [dualBasisRay_dot A U hU k ⟨i, hi⟩]; split_ifs <;> norm_num
  have hj1_not_U : j1 ∉ U := hact_v ▸ hj1_not_act
  have hU' := isBasis_insert_erase_of_dualBasisRay_ne_zero A U hU k hj1_not_U (ne_of_gt hj1_pos)
  refine ⟨t, j1, ht_pos, hj1_not_U, hj1_pos, hU', eq_basicSol_of_forall_eq A b _ hU' fun i hi =>
    (Finset.mem_insert.mp hi).elim (fun h => h ▸ hj1_eq) fun hi_er => by
      have hiU : i ∈ U := Finset.mem_of_mem_erase hi_er
      refine hact_eq i (by show i ∈ activeSet A b v; rw [hact_v]; exact hiU) ?_
      rw [dualBasisRay_dot A U hU k ⟨i, hiU⟩]
      split_ifs with he; exact absurd he fun heq => (Finset.mem_erase.mp hi_er).1 (congrArg Subtype.val heq); rfl,
    hwP, fun h => by
      have htd : t • ray = 0 := by simpa using show (v + t • ray) - v = 0 by rw [h, sub_self]
      rcases smul_eq_zero.mp htd with h0 | h0
      · exact absurd h0 (ne_of_gt ht_pos)
      · exact dualBasisRay_ne_zero A U hU k h0⟩

/-- **Proposition 2.4:** Every bounded, totally non-degenerate system `Ax ≤ b` with `1 ≤ d` and
a strictly interior point `o` (`∀ i, A i ⬝ᵥ o < b i`) is simplex-containing. -/
theorem prop2_4_totallyNonDegenerate_simplexContaining {m d : ℕ} (_hd : 1 ≤ d)
    {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (ht : IsTotallyNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    {o : Fin d → ℚ} (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) :
    IsSimplexContaining A b := by
  classical
  have hnd := isNonDegenerateSystem_of_totally ht; refine ⟨hnd, ?_⟩
  have hoP : o ∈ polyhedron A b := fun i => le_of_lt (ho i)
  obtain ⟨v_init, hv_init, _⟩ := exists_extremePoint_le_obj_of_bounded hbnd hoP 0
  obtain ⟨U_init, _, hU_init⟩ := exists_basis_subset_activeSet_of_extremePoint hv_init
  have hm_pos : 0 < m := by
    by_contra h0; obtain rfl : m = 0 := by omega
    have := hU_init.1; rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)] at this; omega
  let i0 : Fin m := ⟨0, hm_pos⟩
  let bases : Finset (Finset (Fin m)) :=
    (Finset.univ.powersetCard d).filter fun U => ∃ hU : IsBasis A U, basicSol A b U hU ∈ polyhedron A b
  let baseVal (U : Finset (Fin m)) : ℚ :=
    if h : ∃ hU : IsBasis A U, basicSol A b U hU ∈ polyhedron A b then A i0 ⬝ᵥ basicSol A b U h.1 else 0
  obtain ⟨v0, hv0, hv0_le⟩ := exists_extremePoint_le_obj_of_bounded hbnd hoP (A i0)
  obtain ⟨U0, hU0_sub, hU0⟩ := exists_basis_subset_activeSet_of_extremePoint hv0
  have hv0_eq : v0 = basicSol A b U0 hU0 :=
    eq_basicSol_of_forall_eq A b U0 hU0 fun i hi => (Finset.mem_filter.mp (hU0_sub hi)).2
  obtain ⟨Umin, hUmin_mem, hUmin_min⟩ := Finset.exists_min_image bases baseVal
    ⟨U0, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU0.1⟩, hU0, hv0_eq ▸ hv0.1⟩⟩
  rcases (Finset.mem_filter.mp hUmin_mem).2 with ⟨hUmin, hUmin_feas⟩; let vmin : Fin d → ℚ := basicSol A b Umin hUmin
  have hbase_eq : ∀ U (hU : IsBasis A U),
      basicSol A b U hU ∈ polyhedron A b → baseVal U = A i0 ⬝ᵥ basicSol A b U hU := fun U hU hf => by
    dsimp only [baseVal]; split_ifs with h; rfl; exact absurd ⟨hU, hf⟩ h
  have hmin_all : ∀ U (hU : IsBasis A U),
      basicSol A b U hU ∈ polyhedron A b → A i0 ⬝ᵥ vmin ≤ A i0 ⬝ᵥ basicSol A b U hU := fun U hU hf => by
    have hle := hUmin_min U (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU.1⟩, hU, hf⟩)
    rwa [hbase_eq Umin hUmin hUmin_feas, hbase_eq U hU hf] at hle
  have hi0_strict : A i0 ⬝ᵥ vmin < b i0 := by
    have hle := hv0_eq ▸ hmin_all U0 hU0 (hv0_eq ▸ hv0.1); linarith [lt_of_le_of_lt hv0_le (ho i0)]
  have hi0_not_mem : i0 ∉ Umin := fun hm =>
    ne_of_lt hi0_strict (basicSol_eq_on A b Umin hUmin i0 hm)
  have hray_pos_i0 : ∀ k : Umin, 0 < A i0 ⬝ᵥ dualBasisRay A Umin hUmin k := fun k => by
    obtain ⟨t, _, ht_pos, _, _, hU', hw_eq, hwP, _⟩ := step_along_dualBasisRay hnd hbnd Umin hUmin hUmin_feas k
    have hle := hmin_all _ hU' (hw_eq ▸ hwP); rw [← hw_eq] at hle
    change A i0 ⬝ᵥ vmin ≤ A i0 ⬝ᵥ (vmin + t • dualBasisRay A Umin hUmin k) at hle
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle; refine lt_of_le_of_ne (by nlinarith) fun heq0 => ?_
    let K : Finset (Fin m) := insert i0 (Umin.erase k.1)
    have hK_card : K.card = d := by
      rw [Finset.card_insert_of_notMem fun h => hi0_not_mem (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem k.2, hUmin.1]; omega
    let M := basisMatrix A K hK_card
    have hM_mul : M *ᵥ dualBasisRay A Umin hUmin k = 0 := by
      ext r; change M r ⬝ᵥ dualBasisRay A Umin hUmin k = 0; dsimp only [M]; rw [basisMatrix_row A K hK_card r]
      rcases Finset.mem_insert.mp (K.orderIsoOfFin hK_card r).2 with h0 | hm
      · rw [h0]; exact heq0.symm
      · rw [dualBasisRay_dot A Umin hUmin k ⟨_, Finset.mem_of_mem_erase hm⟩]
        split_ifs with heq; exact absurd heq fun h => (Finset.mem_erase.mp hm).1 (congrArg Subtype.val h); rfl
    have hzero := congrArg (M⁻¹ *ᵥ ·) hM_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      ((basisMatrix_det_ne_zero_iff A K hK_card).mpr ⟨hK_card, ht.2.2.1 K hK_card.le⟩)),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hzero
    exact dualBasisRay_ne_zero A Umin hUmin k hzero
  let I : Finset (Fin m) := insert i0 Umin
  have hI_card : I.card = d + 1 := by rw [Finset.card_insert_of_notMem hi0_not_mem, hUmin.1]
  refine ⟨I, hI_card, ?_⟩; let eI := I.orderIsoOfFin hI_card
  let AI : Matrix (Fin (d + 1)) (Fin d) ℚ := Matrix.of fun r => A (eI r).1
  let bI : Fin (d + 1) → ℚ := fun r => b (eI r).1
  have hrow_I : ∀ (i : Fin m) (hi : i ∈ I), AI (eI.symm ⟨i, hi⟩) = A i := fun i hi => by
    change A (eI (eI.symm ⟨i, hi⟩)).1 = A i; rw [eI.apply_symm_apply ⟨i, hi⟩]
  have hPI_eq : {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i} = polyhedron AI bI := by
    ext x; refine ⟨fun hx r => hx (eI r).1 (eI r).2, fun hx i hi => ?_⟩; have hr := hx (eI.symm ⟨i, hi⟩)
    have hb : bI (eI.symm ⟨i, hi⟩) = b i := by change b (eI (eI.symm ⟨i, hi⟩)).1 = b i; rw [eI.apply_symm_apply]
    change AI (eI.symm ⟨i, hi⟩) ⬝ᵥ x ≤ bI (eI.symm ⟨i, hi⟩) at hr; rwa [hrow_I i hi, hb] at hr
  rw [hPI_eq]; refine isBoundedPoly_of_recession_zero (by omega : 0 < d + 1) fun u hu => ?_
  by_contra hu_ne; have hu_eq := eq_sum_dualBasisRay A Umin hUmin u
  have hall_nn : ∀ k : Umin, 0 ≤ -(A k.1 ⬝ᵥ u) := fun k => by
    have hle := hu (eI.symm ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
    change AI (eI.symm ⟨k.1, _⟩) ⬝ᵥ u ≤ 0 at hle; rw [hrow_I k.1 _] at hle; linarith
  obtain ⟨k0, hk0⟩ : ∃ k : Umin, 0 < -(A k.1 ⬝ᵥ u) := by
    by_contra hno; push Not at hno; apply hu_ne; rw [hu_eq]
    exact Finset.sum_eq_zero fun k _ => by rw [le_antisymm (hno k) (hall_nn k), zero_smul]
  have hAi0_pos : 0 < A i0 ⬝ᵥ u := by
    rw [hu_eq, dotProduct_sum]; have hle_sum := Finset.single_le_sum
      (f := fun k : Umin => A i0 ⬝ᵥ ((-(A k.1 ⬝ᵥ u)) • dualBasisRay A Umin hUmin k))
      (fun k _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (hall_nn k) (hray_pos_i0 k).le)
      (Finset.mem_univ k0)
    rw [dotProduct_smul, smul_eq_mul] at hle_sum; exact lt_of_lt_of_le (mul_pos hk0 (hray_pos_i0 k0)) hle_sum
  have hle_i0 := hu (eI.symm ⟨i0, Finset.mem_insert_self i0 Umin⟩)
  change AI (eI.symm ⟨i0, _⟩) ⬝ᵥ u ≤ 0 at hle_i0; rw [hrow_I i0 _] at hle_i0; linarith

end GeometryPrimitives

/-! ## Section 2: Polytope Graphs, Rock Extensions, and Linear Diameters (`Theorem 2.7`) -/

section RockExtensions

/-- Exposed `1`-dimensional face (edge) between two distinct extreme points `u ≠ v` of `P`. -/
def PolyEdge {d : ℕ} (P : Set (Fin d → ℚ)) (u v : Fin d → ℚ) : Prop :=
  u ∈ P.extremePoints ℚ ∧ v ∈ P.extremePoints ℚ ∧ u ≠ v ∧
    ∃ (α : Fin d → ℚ) (β : ℚ), (∀ x ∈ P, α ⬝ᵥ x ≤ β) ∧
      {x ∈ P | α ⬝ᵥ x = β} = segment ℚ u v

/-- Symmetry of `PolyEdge`. -/
theorem PolyEdge.symm {d : ℕ} {P : Set (Fin d → ℚ)} {u v : Fin d → ℚ}
    (h : PolyEdge P u v) : PolyEdge P v u := by
  rcases h with ⟨hu, hv, hne, α, β, hle, hface⟩; exact ⟨hv, hu, hne.symm, α, β, hle, by rw [hface, segment_symm]⟩

/-- A valid finite walk in the vertex-edge graph of `P` from `u` to `v`. -/
def IsPolyWalk {d : ℕ} (P : Set (Fin d → ℚ)) (u v : Fin d → ℚ)
    (p : List (Fin d → ℚ)) : Prop :=
  p ≠ [] ∧ p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain (PolyEdge P)

/-- A strictly `z`-increasing walk in the vertex-edge graph of a `(d + 1)`-polytope `Q`
from `u` to `v`. -/
def IsZIncreasingWalk {d : ℕ} (Q : Set (Fin (d + 1) → ℚ)) (u v : Fin (d + 1) → ℚ)
    (p : List (Fin (d + 1) → ℚ)) : Prop :=
  p ≠ [] ∧ p.head? = some u ∧ p.getLast? = some v ∧
    p.IsChain (fun a b => PolyEdge Q a b ∧ a (Fin.last d) < b (Fin.last d))

/-- Every `z`-increasing walk is a valid polytope walk. -/
theorem IsZIncreasingWalk.isPolyWalk {d : ℕ} {Q : Set (Fin (d + 1) → ℚ)}
    {u v : Fin (d + 1) → ℚ} {p : List (Fin (d + 1) → ℚ)}
    (hp : IsZIncreasingWalk Q u v p) : IsPolyWalk Q u v p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.imp fun {_ _} h => h.1⟩

/-- Reversing a polytope walk reverses its endpoints. -/
theorem IsPolyWalk.reverse {d : ℕ} {P : Set (Fin d → ℚ)} {u v : Fin d → ℚ}
    {p : List (Fin d → ℚ)} (hp : IsPolyWalk P u v p) :
    IsPolyWalk P v u p.reverse := by
  rcases hp with ⟨hne, hhead, hlast, hch⟩; refine ⟨by simp [hne], ?_, ?_, ?_⟩
  · simpa [List.head?_reverse] using hlast
  · simpa [List.getLast?_reverse] using hhead
  · exact List.isChain_reverse.mpr (hch.imp fun {_ _} h => h.symm)

/-- Concatenating two walks meeting at `t` produces a walk of edge-length at most the sum. -/
theorem IsPolyWalk.append {d : ℕ} {P : Set (Fin d → ℚ)} {u t v : Fin d → ℚ}
    {p q : List (Fin d → ℚ)} (hp : IsPolyWalk P u t p) (hq : IsPolyWalk P t v q) :
    ∃ r : List (Fin d → ℚ), IsPolyWalk P u v r ∧ r.length - 1 ≤ (p.length - 1) + (q.length - 1) := by
  rcases hp with ⟨hp_ne, hp_head, hp_last, hp_ch⟩; rcases hq with ⟨hq_ne, hq_head, hq_last, hq_ch⟩
  cases q with
  | nil => exact absurd rfl hq_ne
  | cons q0 qt =>
    simp only [List.head?_cons, Option.some.injEq] at hq_head; subst hq_head
    refine ⟨p ++ qt, ⟨by simp [hp_ne], ?_, ?_, ?_⟩, ?_⟩
    · cases p with | nil => exact absurd rfl hp_ne | cons _ _ => simpa using hp_head
    · cases qt with
      | nil => simp only [List.append_nil]; simp at hq_last; rwa [← hq_last]
      | cons _ _ => rwa [List.getLast?_append_of_ne_nil _ (by simp)]
    · refine hp_ch.append hq_ch.tail fun a ha b hb => ?_
      rw [hp_last, Option.mem_def, Option.some.injEq] at ha
      cases qt with
      | nil => simp at hb
      | cons q1 qt' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact (List.isChain_cons_cons.mp hq_ch).1
    · simp only [List.length_append, List.length_cons]
      have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne; omega

/-- Diameter bound on a polytope `P`: every pair of extreme points is connected by a walk of
at most `diam` edges. -/
def PolyDiamLe {d : ℕ} (P : Set (Fin d → ℚ)) (diam : ℕ) : Prop :=
  ∀ u ∈ P.extremePoints ℚ, ∀ v ∈ P.extremePoints ℚ,
    ∃ p : List (Fin d → ℚ), IsPolyWalk P u v p ∧ p.length - 1 ≤ diam

/-- Simplicity of a `d`-polytope: full-dimensional, bounded, and every extreme point has
exactly `d` neighbors in `PolyEdge P`. -/
def IsSimplePolytope {d : ℕ} (P : Set (Fin d → ℚ)) : Prop :=
  (∃ (o : Fin d → ℚ) (r : ℚ), 0 < r ∧ sqBall r o ⊆ P) ∧ IsBoundedPoly P ∧ ∀ v ∈ P.extremePoints ℚ,
    ∃ adj : Fin d → (Fin d → ℚ), Function.Injective adj ∧ {w | PolyEdge P v w} = Set.range adj

/-- Diameter at most `2 * L` follows from `z`-increasing walks of length `≤ L` to a common
top vertex `top`. -/
theorem polyDiamLe_of_zIncreasing_to_top {d : ℕ} {Q : Set (Fin (d + 1) → ℚ)} {top : Fin (d + 1) → ℚ} {L : ℕ}
    (hwalk : ∀ v ∈ Q.extremePoints ℚ,
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v top p ∧ p.length - 1 ≤ L) :
    PolyDiamLe Q (2 * L) := by
  intro u hu v hv; obtain ⟨pu, hpu, hlu⟩ := hwalk u hu; obtain ⟨pv, hpv, hlv⟩ := hwalk v hv
  obtain ⟨r, hr, hlr⟩ := hpu.isPolyWalk.append hpv.isPolyWalk.reverse; refine ⟨r, hr, ?_⟩
  simp only [List.length_reverse] at hlr; omega

/-- Helper: `d - 1` linearly independent active rows shared by two distinct extreme points
`u ≠ v` of `polyhedron A b` expose `segment ℚ u v` as a `1`-dimensional face (`PolyEdge`). -/
theorem polyEdge_of_shared_rows {m d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    {u v : Fin d → ℚ} (hu : u ∈ (polyhedron A b).extremePoints ℚ)
    (hv : v ∈ (polyhedron A b).extremePoints ℚ) (hne : u ≠ v) (K : Finset (Fin m)) (hK_card : K.card = d - 1)
    (hK_li : LinearIndependent ℚ (fun k : K => A k.1))
    (hKu : ∀ k ∈ K, A k ⬝ᵥ u = b k) (hKv : ∀ k ∈ K, A k ⬝ᵥ v = b k) :
    PolyEdge (polyhedron A b) u v := by
  classical
  let α : Fin d → ℚ := fun j => ∑ k ∈ K, A k j
  have hsum_dot (y : Fin d → ℚ) : α ⬝ᵥ y = ∑ k ∈ K, A k ⬝ᵥ y := by
    simp only [α, dotProduct, Finset.sum_mul]; exact Finset.sum_comm
  refine ⟨hu, hv, hne, α, ∑ k ∈ K, b k, fun x hx => (hsum_dot x).symm ▸ Finset.sum_le_sum fun k _ => hx k, ?_⟩
  ext x; constructor
  · rintro ⟨hxP, hsum_eq⟩
    have hact_K : ∀ k ∈ K, A k ⬝ᵥ x = b k := fun k hk => by
      have hdiff0 : ∑ k ∈ K, (b k - A k ⬝ᵥ x) = 0 := by rw [Finset.sum_sub_distrib, ← hsum_dot x, hsum_eq, sub_self]
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        sub_nonneg.mpr (show A r ⬝ᵥ x ≤ b r from hxP r)).mp hdiff0 k hk]
    obtain ⟨t, ht_eq⟩ := (exists_smul_of_perp_rows hd A K hK_card hK_li).2 (v - u)
      (sub_ne_zero.mpr hne.symm) (fun k hk => by rw [dotProduct_sub, hKv k hk, hKu k hk, sub_self])
      (x - u) (fun k hk => by rw [dotProduct_sub, hact_K k hk, hKu k hk, sub_self])
    have hx_eq : x = (1 - t) • u + t • v := funext fun j => by
      have := congrFun ht_eq j; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply] at this ⊢; linarith
    have ht_ge0 : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      refine hne (hu.2 hv.1 hxP ⟨(-t) / (1 - t), 1 / (1 - t), div_pos (by linarith) (by linarith),
        div_pos one_pos (by linarith), by field_simp [show 1 - t ≠ 0 by linarith]; ring, funext fun j => by
          have := congrFun hx_eq j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
          field_simp [show 1 - t ≠ 0 by linarith]; linarith⟩).symm
    have ht_le1 : t ≤ 1 := by
      by_contra hgt; push Not at hgt
      refine hne (hv.2 hu.1 hxP ⟨(t - 1) / t, 1 / t, div_pos (by linarith) (by linarith),
        div_pos one_pos (by linarith), by field_simp [show t ≠ 0 by linarith]; ring, funext fun j => by
          have := congrFun hx_eq j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
          field_simp [show t ≠ 0 by linarith]; linarith⟩)
    exact ⟨1 - t, t, by linarith, ht_ge0, by ring, hx_eq.symm⟩
  · rintro ⟨a, c, ha, hc, hac, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · change A i ⬝ᵥ (a • u + c • v) ≤ b i
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hm1 := mul_le_mul_of_nonneg_left (show A i ⬝ᵥ u ≤ b i from hu.1 i) ha
      have hm2 := mul_le_mul_of_nonneg_left (show A i ⬝ᵥ v ≤ b i from hv.1 i) hc
      linarith [show a * b i + c * b i = b i by rw [← add_mul, hac, one_mul]]
    · change α ⬝ᵥ (a • u + c • v) = ∑ k ∈ K, b k
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsum_dot u, hsum_dot v,
        Finset.sum_congr rfl fun k hk => hKu k hk, Finset.sum_congr rfl fun k hk => hKv k hk, ← add_mul, hac, one_mul]

/-- Helper: in a bounded simple H-system (`IsSimpleHSystem A b`), every `PolyEdge` from `u`
shares `d - 1` active rows `activeSet A b u \ {k}` for a unique `k ∈ activeSet A b u`. -/
theorem polyEdge_activeSet_shared {m d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hsimp : IsSimpleHSystem A b) {u v : Fin d → ℚ} (hedge : PolyEdge (polyhedron A b) u v) :
    ∃ k ∈ activeSet A b u, activeSet A b u ∩ activeSet A b v = (activeSet A b u).erase k := by
  classical
  rcases hedge with ⟨hu, hv, hne, α, β, hle, hface⟩; let U := activeSet A b u; let V := activeSet A b v
  let W := U ∩ V; have hU : IsBasis A U := hsimp u hu; have hW_sub : W ⊆ U := Finset.inter_subset_left
  have hW_lt : W.card < U.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW_sub, fun heq => ?_⟩)
    have hUV : U ⊆ V := heq ▸ Finset.inter_subset_right
    have hv_eq : v = basicSol A b U hU :=
      eq_basicSol_of_forall_eq A b U hU fun i hi => (Finset.mem_filter.mp (hUV hi)).2
    have hu_eq : u = basicSol A b U hU := eq_basicSol_of_forall_eq A b U hU fun i hi => (Finset.mem_filter.mp hi).2
    exact hne (hu_eq.trans hv_eq.symm)
  have hW_ge : d - 1 ≤ W.card := by
    by_contra hlt; push Not at hlt; obtain ⟨y, hy_nn, hAy, _⟩ := (farkas_affine_iff A b α β ⟨u, hu.1⟩).mp hle
    let mid : Fin d → ℚ := (1 / 2 : ℚ) • u + (1 / 2 : ℚ) • v
    have hmid_face : mid ∈ polyhedron A b ∧ α ⬝ᵥ mid = β := show mid ∈ {x ∈ polyhedron A b | α ⬝ᵥ x = β} from by
      rw [hface]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_lt : ∀ i : Fin m, i ∉ W → A i ⬝ᵥ mid < b i := fun i hiW => by
      have hlt_uv : A i ⬝ᵥ u < b i ∨ A i ⬝ᵥ v < b i := by
        by_contra hb; push Not at hb
        exact hiW (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hu.1 i) hb.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hv.1 i) hb.2⟩⟩)
      change A i ⬝ᵥ ((1 / 2 : ℚ) • u + (1 / 2 : ℚ) • v) < b i
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : A i ⬝ᵥ u ≤ b i := hu.1 i; have h2 : A i ⬝ᵥ v ≤ b i := hv.1 i; rcases hlt_uv with h | h <;> linarith
    have hy_zero_out : ∀ i : Fin m, i ∉ W → y i = 0 := fun i hiW => by
      have htrans (w : Fin d → ℚ) : y ⬝ᵥ (A *ᵥ w) = α ⬝ᵥ w := by
        rw [← hAy]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
      have hsum0 : ∑ j : Fin m, y j * (b j - A j ⬝ᵥ mid) = 0 := by
        have hle_b : y ⬝ᵥ (A *ᵥ mid) ≤ y ⬝ᵥ b :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmid_face.1 j) (hy_nn j)
        have hid : ∑ j : Fin m, y j * (b j - A j ⬝ᵥ mid) = y ⬝ᵥ b - y ⬝ᵥ (A *ᵥ mid) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
        linarith [htrans mid, hmid_face.2]
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hy_nn j) (sub_nonneg.mpr (hmid_face.1 j))).mp hsum0 i (Finset.mem_univ i)) with h0 | h0
      · exact h0
      · change b i - A i ⬝ᵥ mid = 0 at h0; linarith [hmid_lt i hiW]
    let eW := W.orderIsoOfFin rfl; let MW : Matrix (Fin W.card) (Fin d) ℚ := Matrix.of fun r => A (eW r).1
    have hker_dim : 2 ≤ Module.finrank ℚ (LinearMap.ker MW.mulVecLin) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker MW.mulVecLin
      have hr_le := Submodule.finrank_le (LinearMap.range MW.mulVecLin); rw [Module.finrank_fin_fun] at hrn hr_le; omega
    obtain ⟨dir, hdir_ker, hdir_not_span⟩ :
        ∃ dir : Fin d → ℚ, dir ∈ LinearMap.ker MW.mulVecLin ∧ dir ∉ Submodule.span ℚ {v - u} := by
      by_contra hno; push Not at hno
      have hfin := Submodule.finrank_mono (fun x hx => hno x hx : LinearMap.ker MW.mulVecLin ≤ _)
      have hsp : Module.finrank ℚ (Submodule.span ℚ ({v - u} : Set (Fin d → ℚ))) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℚ) ({v - u} : Set (Fin d → ℚ))
      omega
    have hdir_W : ∀ i ∈ W, A i ⬝ᵥ dir = 0 := fun i hi => by
      have h0 := congrFun hdir_ker (eW.symm ⟨i, hi⟩)
      have hrow : MW (eW.symm ⟨i, hi⟩) = A i := by change A (eW (eW.symm ⟨i, hi⟩)).1 = A i; rw [eW.apply_symm_apply]
      change MW (eW.symm ⟨i, hi⟩) ⬝ᵥ dir = 0 at h0; rwa [hrow] at h0
    have hdir_α : α ⬝ᵥ dir = 0 := by
      rw [← hAy]; have htr : (Aᵀ *ᵥ y) ⬝ᵥ dir = ∑ i : Fin m, y i * (A i ⬝ᵥ dir) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [htr]; exact Finset.sum_eq_zero fun i _ =>
        if hi : i ∈ W then by rw [hdir_W i hi, mul_zero] else by rw [hy_zero_out i hi, zero_mul]
    obtain ⟨t, ht_pos, htP, _⟩ := exists_step_of_strict_rows W (fun i _ => hmid_face.1 i) hdir_W hmid_lt
    have ht_face : mid + t • dir ∈ {x ∈ polyhedron A b | α ⬝ᵥ x = β} :=
      ⟨htP, by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hmid_face.2, hdir_α, mul_zero, add_zero]⟩
    rw [hface] at ht_face; rcases ht_face with ⟨a, c, _, _, hac, hcomb⟩
    apply hdir_not_span; rw [Submodule.mem_span_singleton]; refine ⟨(c - 1 / 2) / t, ?_⟩
    have hsub_u : t • dir = (c - 1 / 2) • (v - u) := by
      have h1 : mid + t • dir = (1 - c) • u + c • v := by rw [← show a = 1 - c by linarith]; exact hcomb.symm
      ext j; have hj := congrFun h1 j; simp only [mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj ⊢
      linarith
    rw [div_eq_mul_inv, mul_comm _ t⁻¹, ← smul_smul, ← hsub_u, smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
  have hW_card : W.card = d - 1 := by have := hU.1; omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hW_sub, hU.1, hW_card]; omega)
  have hk_sd : k ∈ U \ W := hk_eq ▸ Finset.mem_singleton_self k
  refine ⟨k, (Finset.mem_sdiff.mp hk_sd).1, Finset.ext fun i => ⟨fun hi => Finset.mem_erase.mpr
    ⟨fun h => (Finset.mem_sdiff.mp hk_sd).2 (h ▸ hi), hW_sub hi⟩, fun hi => by
    by_contra hiW; exact (Finset.mem_erase.mp hi).1 ((Finset.mem_singleton.mp
      (hk_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hi, hiW⟩)))⟩⟩

/-- Step from an extreme point `u` along the dual basis ray of active row `k` in a bounded
simple H-system (`IsSimpleHSystem A b`), producing the unique adjacent extreme point `w`. -/
theorem step_simpleHSystem {m d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (polyhedron A b)) (hsimp : IsSimpleHSystem A b)
    {u : Fin d → ℚ} (hu : u ∈ (polyhedron A b).extremePoints ℚ) (k : activeSet A b u) :
    ∃ (t : ℚ) (w : Fin d → ℚ), 0 < t ∧
      w = u + t • dualBasisRay A (activeSet A b u) (hsimp u hu) k ∧
      w ∈ (polyhedron A b).extremePoints ℚ ∧ PolyEdge (polyhedron A b) u w ∧
      (∀ w' ∈ (polyhedron A b).extremePoints ℚ, w' ≠ u →
        (activeSet A b u).erase k.1 ⊆ activeSet A b w' → w' = w) := by
  classical
  let U := activeSet A b u; have hU : IsBasis A U := hsimp u hu; let ray := dualBasisRay A U hU k
  obtain ⟨t, j1, ht_pos, hj1_pos, hj1_not_U, hwP, hj1_eq, hact_eq⟩ :=
    ray_exit_of_bounded_le hbnd hu.1 (dualBasisRay_ne_zero A U hU k) fun i hi => by
      rw [dualBasisRay_dot A U hU k ⟨i, hi⟩]; split_ifs <;> norm_num
  let w : Fin d → ℚ := u + t • ray
  have hU' := isBasis_insert_erase_of_dualBasisRay_ne_zero A U hU k hj1_not_U (ne_of_gt hj1_pos)
  have hw_eq : w = basicSol A b (insert j1 (U.erase k.1)) hU' := eq_basicSol_of_forall_eq A b _ hU' fun i hi =>
    (Finset.mem_insert.mp hi).elim (fun h => h ▸ hj1_eq) fun hi_er => hact_eq i (Finset.mem_of_mem_erase hi_er)
      (by rw [dualBasisRay_dot A U hU k ⟨i, Finset.mem_of_mem_erase hi_er⟩]
          split_ifs with he; exact absurd he fun heq => (Finset.mem_erase.mp hi_er).1 (congrArg Subtype.val heq); rfl)
  have hw_ext : w ∈ (polyhedron A b).extremePoints ℚ := hw_eq ▸ basicSol_mem_extremePoints hU' (hw_eq ▸ hwP)
  have hw_ne : u ≠ w := fun h => by
    have h0 : t • ray = 0 := by simpa [w] using show w - u = 0 by rw [← h, sub_self]
    rcases smul_eq_zero.mp h0 with ht0 | hr0; exact absurd ht0 ht_pos.ne'; exact dualBasisRay_ne_zero A U hU k hr0
  have hK_li : LinearIndependent ℚ (fun i : U.erase k.1 => A i.1) :=
    hU.2.comp (fun i : U.erase k.1 => ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
      fun _ _ hab => Subtype.ext (congrArg (fun x : U => x.1) hab)
  have hedge : PolyEdge (polyhedron A b) u w :=
    polyEdge_of_shared_rows hd hu hw_ext hw_ne (U.erase k.1) (by rw [Finset.card_erase_of_mem k.2, hU.1]) hK_li
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2)
      fun i hi => hact_eq i (Finset.mem_of_mem_erase hi) (by
        rw [dualBasisRay_dot A U hU k ⟨i, Finset.mem_of_mem_erase hi⟩]
        split_ifs with he; exact absurd he fun heq => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val heq); rfl)
  refine ⟨t, w, ht_pos, rfl, hw_ext, hedge, fun w' hw' hne' hsub' => ?_⟩; let s : ℚ := -(A k.1 ⬝ᵥ (w' - u))
  have hw'_eq_ray : w' = u + s • ray := by
    have hsum_k : w' - u = s • ray := by
      rw [eq_sum_dualBasisRay A U hU (w' - u)]
      refine Finset.sum_eq_single k (fun j _ hjk => ?_) (fun hnot => absurd (Finset.mem_univ _) hnot)
      have hj_er : j.1 ∈ U.erase k.1 := Finset.mem_erase.mpr ⟨fun h => hjk (Subtype.ext h), j.2⟩
      rw [show -(A j.1 ⬝ᵥ (w' - u)) = 0 by
        rw [dotProduct_sub, (Finset.mem_filter.mp (hsub' hj_er)).2, (Finset.mem_filter.mp j.2).2, sub_self, neg_zero],
        zero_smul]
    ext c; have := congrFun hsum_k c
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
  have hs_pos : 0 < s := by
    have hk_le : A k.1 ⬝ᵥ w' ≤ b k.1 := hw'.1 k.1
    have hnn : 0 ≤ s := by dsimp only [s]; rw [dotProduct_sub, (Finset.mem_filter.mp k.2).2]; linarith
    exact lt_of_le_of_ne hnn (Ne.symm fun h0 => hne' (by rw [hw'_eq_ray, h0, zero_smul, add_zero]))
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exfalso; refine hne' (hw'.2 hu.1 hwP ⟨1 - s / t, s / t, sub_pos.mpr ((div_lt_one ht_pos).mpr hlt),
      div_pos hs_pos ht_pos, by ring, funext fun c => by
        have h1 := congrFun hw'_eq_ray c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [h1]; change (1 - s / t) * u c + s / t * (u c + t * ray c) = u c + s * ray c
        field_simp [ne_of_gt ht_pos]; ring⟩).symm
  · rw [hw'_eq_ray, heq]
  · exfalso; refine hw_ne (hw_ext.2 hu.1 hw'.1 ⟨1 - t / s, t / s, sub_pos.mpr ((div_lt_one hs_pos).mpr hgt),
      div_pos ht_pos hs_pos, by ring, funext fun c => by
        have h1 := congrFun hw'_eq_ray c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w] at h1 ⊢
        rw [h1]; field_simp [ne_of_gt hs_pos]; ring⟩)

/-- In a bounded simple H-system (`IsSimpleHSystem A b`, `1 ≤ d`), every extreme point `u` has
exact degree `d` in `PolyEdge (polyhedron A b)`, parameterized by `k ∈ activeSet A b u`. -/
theorem isSimplePolytope_of_simpleHSystem {m d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hball : ∃ (o : Fin d → ℚ) (r : ℚ), 0 < r ∧ sqBall r o ⊆ polyhedron A b)
    (hbnd : IsBoundedPoly (polyhedron A b)) (hsimp : IsSimpleHSystem A b) :
    IsSimplePolytope (polyhedron A b) := by
  classical
  refine ⟨hball, hbnd, fun u hu => ?_⟩; let U := activeSet A b u; have hU : IsBasis A U := hsimp u hu
  choose t_fn adj_fn ht_fn hadj_fn _ hedge_fn huniq_fn using fun k : U => step_simpleHSystem hd hbnd hsimp hu k
  let eU := U.orderIsoOfFin hU.1; let adj : Fin d → (Fin d → ℚ) := fun r => adj_fn (eU r)
  refine ⟨adj, fun {r₁ r₂} heq => by_contra fun hne_r => by
    have he_ne : eU r₁ ≠ eU r₂ := fun h => hne_r (eU.injective h)
    have hlt : A (eU r₂).1 ⬝ᵥ adj r₁ = b (eU r₂).1 := by
      dsimp only [adj]; rw [hadj_fn (eU r₁), dotProduct_add, dotProduct_smul, smul_eq_mul,
        (Finset.mem_filter.mp (eU r₂).2).2, dualBasisRay_dot A U hU (eU r₁) (eU r₂)]
      split_ifs with h; exact absurd h.symm he_ne; simp
    have hlt2 : A (eU r₂).1 ⬝ᵥ adj r₂ < b (eU r₂).1 := by
      dsimp only [adj]; rw [hadj_fn (eU r₂), dotProduct_add, dotProduct_smul, smul_eq_mul,
        (Finset.mem_filter.mp (eU r₂).2).2, dualBasisRay_dot A U hU (eU r₂) (eU r₂)]
      simp only [ite_true]; linarith [ht_fn (eU r₂)]
    rw [heq] at hlt; linarith, by
    ext w; constructor
    · intro hw_edge
      obtain ⟨k, hkU, hk_inter⟩ := polyEdge_activeSet_shared hd hsimp hw_edge
      have huniq := huniq_fn ⟨k, hkU⟩ w hw_edge.2.1 hw_edge.2.2.1.symm
        (by rw [← hk_inter]; exact Finset.inter_subset_right)
      exact ⟨eU.symm ⟨k, hkU⟩, by dsimp only [adj]; rw [eU.apply_symm_apply ⟨k, hkU⟩]; exact huniq.symm⟩
    · rintro ⟨r, rfl⟩; exact hedge_fn (eU r)⟩

/-- Rock matrix for `A x + a z ≤ b, z ≥ 0` in `ℚ^{(m+1)×(d+1)}`. -/
def rockMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ) : Matrix (Fin (m + 1)) (Fin (d + 1)) ℚ :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (d + 1) → ℚ)
    (fun i => Fin.snoc (A i) (a i)) (Fin.snoc (0 : Fin d → ℚ) (-1)))

/-- Right-hand side for `A x + a z ≤ b, z ≥ 0`. -/
def rockRhs {m : ℕ} (b : Fin m → ℚ) : Fin (m + 1) → ℚ := Fin.snoc b 0

/-- Rock extension polyhedron `Q = {(x, z) | A *ᵥ x + z • a ≤ b ∧ 0 ≤ z}` (Definition 2.5). -/
def rockPolyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ)
    (b : Fin m → ℚ) : Set (Fin (d + 1) → ℚ) :=
  polyhedron (rockMatrix A a) (rockRhs b)

/-- Cast-succ row of `rockMatrix A a` is `(A i, a i)`. -/
@[simp] theorem rockMatrix_castSucc {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ)
    (i : Fin m) : rockMatrix A a i.castSucc = Fin.snoc (A i) (a i) := by
  ext j; simp only [rockMatrix, Matrix.of_apply, Fin.snoc_castSucc]

/-- Last row of `rockMatrix A a` is `(0, -1)`. -/
@[simp] theorem rockMatrix_last {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ) :
    rockMatrix A a (Fin.last m) = Fin.snoc (0 : Fin d → ℚ) (-1) := by
  ext j; simp only [rockMatrix, Matrix.of_apply, Fin.snoc_last]

/-- Membership equivalence for `rockPolyhedron`: `(x, z) ∈ Q ↔ (∀ i, A i ⬝ᵥ x + a i * z ≤ b i) ∧ 0 ≤ z`. -/
theorem mem_rockPolyhedron_snoc_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} {x : Fin d → ℚ} {z : ℚ} :
    Fin.snoc x z ∈ rockPolyhedron A a b ↔
      (∀ i : Fin m, A i ⬝ᵥ x + a i * z ≤ b i) ∧ 0 ≤ z :=
  ⟨fun h => ⟨fun i => by
    have hi := h i.castSucc; change rockMatrix A a i.castSucc ⬝ᵥ Fin.snoc x z ≤ rockRhs b i.castSucc at hi
    rw [rockMatrix_castSucc, dotProduct_snoc] at hi; simpa [rockRhs] using hi, by
    have hl := h (Fin.last m); change rockMatrix A a (Fin.last m) ⬝ᵥ Fin.snoc x z ≤ rockRhs b (Fin.last m) at hl
    rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add] at hl
    simp only [rockRhs, Fin.snoc_last] at hl; linarith⟩,
   fun ⟨hAx, hz⟩ => Fin.lastCases (by
     change rockMatrix A a (Fin.last m) ⬝ᵥ Fin.snoc x z ≤ rockRhs b (Fin.last m)
     rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add]; simp only [rockRhs, Fin.snoc_last]; linarith)
     fun i => by
       change rockMatrix A a i.castSucc ⬝ᵥ Fin.snoc x z ≤ rockRhs b i.castSucc
       rw [rockMatrix_castSucc, dotProduct_snoc]; simpa [rockRhs] using hAx i⟩

/-- Projection `Fin.init v` of any point `v ∈ rockPolyhedron A a b` lies in `polyhedron A b`
when `∀ i, 0 ≤ a i`. -/
theorem init_mem_polyhedron_of_mem_rockPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (ha : ∀ i, 0 ≤ a i) {v : Fin (d + 1) → ℚ}
    (hv : v ∈ rockPolyhedron A a b) : Fin.init v ∈ polyhedron A b := by
  have hv' : Fin.snoc (Fin.init v) (v (Fin.last d)) ∈ rockPolyhedron A a b := by rwa [snoc_init_last]
  obtain ⟨hAx, hz⟩ := mem_rockPolyhedron_snoc_iff.mp hv'; intro i; have h1 := hAx i; have h2 := mul_nonneg (ha i) hz
  change A i ⬝ᵥ Fin.init v ≤ b i; linarith

/-- Any `x ∈ polyhedron A b` embeds as the base point `Fin.snoc x 0 ∈ rockPolyhedron A a b`. -/
theorem snoc_zero_mem_rockPolyhedron {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} {x : Fin d → ℚ} (hx : x ∈ polyhedron A b) :
    Fin.snoc x 0 ∈ rockPolyhedron A a b :=
  mem_rockPolyhedron_snoc_iff.mpr ⟨fun i => by
    have hi : A i ⬝ᵥ x ≤ b i := hx i
    linarith, le_refl 0⟩

/-- Rationalized `ϵ`-concentration (Definition 2.6 over `ℚ`): `(o, h)` is the unique top
vertex, `sqBall ϵ o ⊆ P`, and every non-base extreme point lies in `sqBall ϵ (o, h)`. -/
def IsEpsConcentratedSq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (a : Fin m → ℚ) (ϵ : ℚ) (o : Fin d → ℚ) (h : ℚ) : Prop :=
  0 < ϵ ∧ 0 < h ∧ sqBall ϵ o ⊆ polyhedron A b ∧ Fin.snoc o h ∈ (rockPolyhedron A a b).extremePoints ℚ ∧
  (∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v ≠ Fin.snoc o h → v (Fin.last d) < h) ∧
  (∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
    v ∈ sqBall ϵ (Fin.snoc o h))

/-- Explicit rational slope formula `(slack - (μ / (2 * d)) * (l1Norm row + slack)) / (1 - μ^2)`. -/
def aHatRow {d : ℕ} (row : Fin d → ℚ) (slack μ : ℚ) : ℚ :=
  (slack - (μ / (2 * (d : ℚ))) * (l1Norm row + slack)) / (1 - μ ^ 2)

/-- **Ball Containment for `aHatRow` (0-Real Eq. (6) Lower Bound):**
Whenever `1 ≤ d`, `0 < slack`, `0 < μ ≤ 1 / (4 * d)`, and `μ < 2 * d * slack / (l1Norm row + slack)`:
1. `0 < aHatRow row slack μ < slack`, and
2. `sqBall (μ / (4 * d)) (o, 1) ⊆ halfspaceLt (row, aHatRow row slack μ) (slack + row ⬝ᵥ o)`. -/
theorem rockRow_ball_lt {d : ℕ} (hd : 1 ≤ d) (o row : Fin d → ℚ) (slack μ : ℚ)
    (hslack : 0 < slack) (hμ_pos : 0 < μ) (hμ_4d : μ ≤ 1 / (4 * (d : ℚ)))
    (hμ_2d : μ < 2 * (d : ℚ) * slack / (l1Norm row + slack)) :
    let a := aHatRow row slack μ
    let μ' := μ / (4 * (d : ℚ))
    0 < a ∧ a < slack ∧
    sqBall μ' (Fin.snoc o 1) ⊆ halfspaceLt (Fin.snoc row a) (slack + row ⬝ᵥ o) := by
  intro a μ'
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd; have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hμ_le_quarter : μ ≤ 1 / 4 :=
    le_trans hμ_4d (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  have h1m_pos : 0 < 1 - μ ^ 2 := by nlinarith
  have hl1_nn : 0 ≤ l1Norm row := l1Norm_nonneg row; have hden_pos : 0 < l1Norm row + slack := by linarith
  have hμ'_pos : 0 < μ' := div_pos hμ_pos (by positivity)
  have ha_pos : 0 < a := by
    dsimp only [a, aHatRow]; refine div_pos ?_ h1m_pos; have hmul := (lt_div_iff₀ hden_pos).mp hμ_2d
    have hdiv : μ * (l1Norm row + slack) / (2 * (d : ℚ)) < slack := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith [show (μ / (2 * (d : ℚ))) * l1Norm row + slack * (μ / (2 * (d : ℚ))) =
      μ * (l1Norm row + slack) / (2 * (d : ℚ)) by ring]
  have hslack_sub_ge : μ' * (l1Norm row + slack) ≤ slack - a := by
    have hμsq : μ ^ 2 ≤ μ / (4 * (d : ℚ)) := by
      have := mul_le_mul_of_nonneg_left hμ_4d hμ_pos.le
      rw [show μ * (1 / (4 * (d : ℚ))) = μ / (4 * (d : ℚ)) by ring] at this; rwa [sq]
    have h1 : (μ / (4 * (d : ℚ))) * l1Norm row ≤ (μ / (2 * (d : ℚ))) * l1Norm row :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hμ_pos.le (by positivity) (by nlinarith)) hl1_nn
    have h2 : μ / (4 * (d : ℚ)) ≤ μ / (2 * (d : ℚ)) - μ ^ 2 := by
      have hid : μ / (2 * (d : ℚ)) - μ / (4 * (d : ℚ)) = μ / (4 * (d : ℚ)) := by field_simp [ne_of_gt hd_pos]; ring
      linarith only [hid, hμsq]
    have h3 : (μ / (4 * (d : ℚ))) * slack ≤ slack * (μ / (2 * (d : ℚ)) - μ ^ 2) := by
      rw [mul_comm _ slack]; exact mul_le_mul_of_nonneg_left h2 hslack.le
    have hnum_ge : μ' * (l1Norm row + slack) ≤ (μ / (2 * (d : ℚ))) * l1Norm row + slack * (μ / (2 * (d : ℚ)) - μ ^ 2) :=
      by dsimp only [μ']; rw [mul_add]; exact add_le_add h1 h3
    have hdiff_eq : slack - a =
        ((μ / (2 * (d : ℚ))) * l1Norm row + slack * (μ / (2 * (d : ℚ)) - μ ^ 2)) / (1 - μ ^ 2) := by
      dsimp only [a, aHatRow]; field_simp [ne_of_gt h1m_pos, ne_of_gt hd_pos]; ring
    rw [hdiff_eq]; refine le_trans hnum_ge ((le_div_iff₀ h1m_pos).mpr ?_)
    exact mul_le_of_le_one_right (le_trans (mul_nonneg hμ'_pos.le hden_pos.le) hnum_ge) (sub_le_self _ (sq_nonneg μ))
  have ha_lt_slack : a < slack := by linarith only [hslack_sub_ge, mul_pos hμ'_pos hden_pos]
  refine ⟨ha_pos, ha_lt_slack, sqBall_subset_halfspaceLt_of_sq hμ'_pos (Fin.snoc o 1)
    (Fin.snoc row a) (slack + row ⬝ᵥ o) (by rw [dotProduct_snoc]; linarith only [ha_lt_slack]) ?_⟩
  rw [dotProduct_snoc, sqNorm_snoc, show slack + row ⬝ᵥ o - (row ⬝ᵥ o + a * 1) = slack - a by ring]
  have hnorm_le : sqNorm row + a ^ 2 ≤ (l1Norm row + slack) ^ 2 := by
    have h1 := sqNorm_le_l1Norm_sq row
    have h2 : a ^ 2 ≤ slack ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self ha_pos.le ha_lt_slack.le
    have h3 := mul_nonneg hl1_nn hslack.le
    have hexp : (l1Norm row + slack) ^ 2 = l1Norm row ^ 2 + 2 * (l1Norm row * slack) + slack ^ 2 := by ring
    nlinarith only [h1, h2, h3, hexp]
  have hmul : (sqNorm row + a ^ 2) * μ' ^ 2 ≤ (μ' * (l1Norm row + slack)) ^ 2 := by
    rw [show (μ' * (l1Norm row + slack)) ^ 2 = (l1Norm row + slack) ^ 2 * μ' ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg μ')
  exact le_trans hmul (by rw [sq, sq]; exact mul_self_le_mul_self (mul_nonneg hμ'_pos.le hden_pos.le) hslack_sub_ge)

private theorem rockRow_cut_num_sq {d : ℕ} (hd : 1 ≤ d) (o row : Fin d → ℚ)
    (w : Fin (d + 1) → ℚ) (slack μ M₁ : ℚ) (hslack : 0 < slack) (hμ_pos : 0 < μ)
    (hμ_4d : μ ≤ 1 / (4 * (d : ℚ))) (hM1_nn : 0 ≤ M₁) (hslack_sq : slack ^ 2 ≤ sqNorm row * M₁)
    (ha_pos : 0 < aHatRow row slack μ) (ha_lt : aHatRow row slack μ < slack)
    (hw_ball : w ∈ sqBall (μ / (4 * (d : ℚ))) (Fin.snoc o 1)) :
    (slack + row ⬝ᵥ o - Fin.snoc row (aHatRow row slack μ) ⬝ᵥ w) ^ 2 ≤
      (3 / 2 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row := by
  let a := aHatRow row slack μ; let μ' := μ / (4 * (d : ℚ)); let α : Fin (d + 1) → ℚ := Fin.snoc row a
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd; have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hμ_le_quarter : μ ≤ 1 / 4 :=
    le_trans hμ_4d (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [h1d]))
  have h1m_pos : 0 < 1 - μ ^ 2 := by nlinarith only [hμ_pos, hμ_le_quarter]
  have hslack_sub_le : slack - a ≤ (8 * μ / (15 * (d : ℚ))) * (l1Norm row + slack) := by
    have hdiff : slack - a = ((μ / (2 * (d : ℚ))) * l1Norm row + slack * (μ / (2 * (d : ℚ)) - μ ^ 2)) / (1 - μ ^ 2) :=
      by dsimp only [a, aHatRow]; field_simp [ne_of_gt h1m_pos, ne_of_gt hd_pos]; ring
    have hnum_le : (μ / (2 * (d : ℚ))) * l1Norm row + slack * (μ / (2 * (d : ℚ)) - μ ^ 2) ≤
        (μ / (2 * (d : ℚ))) * (l1Norm row + slack) := by nlinarith only [mul_nonneg hslack.le (sq_nonneg μ)]
    have h8_nn : 0 ≤ (8 * μ / (15 * (d : ℚ))) * (l1Norm row + slack) :=
      mul_nonneg (div_nonneg (by linarith only [hμ_pos]) (by positivity)) (add_nonneg (l1Norm_nonneg row) hslack.le)
    have h15 : (μ / (2 * (d : ℚ))) * (l1Norm row + slack) =
        (8 * μ / (15 * (d : ℚ))) * (l1Norm row + slack) * (15 / 16) := by field_simp [ne_of_gt hd_pos]; ring
    rw [hdiff, div_le_iff₀ h1m_pos]
    exact le_trans hnum_le (by
      rw [h15]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hμ_pos, hμ_le_quarter]) h8_nn)
  have hdecomp : slack + row ⬝ᵥ o - α ⬝ᵥ w = (slack - a) - α ⬝ᵥ (w - Fin.snoc o 1) := by
    rw [dotProduct_sub]; simp only [α, dotProduct_snoc]; ring
  have hcomb_sq : (l1Norm row + slack) ^ 2 ≤ 2 * ((d : ℚ) + M₁) * sqNorm row := by
    have hsum : (l1Norm row + slack) ^ 2 ≤ 2 * (l1Norm row) ^ 2 + 2 * slack ^ 2 := by
      linarith only [sq_nonneg (l1Norm row - slack),
        show (l1Norm row + slack) ^ 2 + (l1Norm row - slack) ^ 2 = 2 * (l1Norm row) ^ 2 + 2 * slack ^ 2 by ring]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (l1Norm_sq_le_dim_mul_sqNorm row) (by norm_num : (0 : ℚ) ≤ 2))
      (mul_le_mul_of_nonneg_left hslack_sq (by norm_num : (0 : ℚ) ≤ 2))
    rw [show 2 * ((d : ℚ) * sqNorm row) + 2 * (sqNorm row * M₁) = 2 * ((d : ℚ) + M₁) * sqNorm row by ring] at h1
    exact le_trans hsum h1
  have hterm1 : 2 * (slack - a) ^ 2 ≤ (256 / 225 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row := by
    have hsa_sq : (slack - a) ^ 2 ≤ (8 * μ / (15 * (d : ℚ))) ^ 2 * (l1Norm row + slack) ^ 2 := by
      rw [← mul_pow, sq, sq]; exact mul_self_le_mul_self (sub_nonneg.mpr ha_lt.le) hslack_sub_le
    have hdim : ((d : ℚ) + M₁) / (d : ℚ) ^ 2 ≤ 1 + M₁ := by
      rw [add_div]; exact add_le_add ((div_le_one (sq_pos_of_pos hd_pos)).mpr (by nlinarith only [h1d]))
        (div_le_self hM1_nn (one_le_pow₀ h1d))
    have h1 := mul_le_mul_of_nonneg_left (le_trans hsa_sq (mul_le_mul_of_nonneg_left hcomb_sq (sq_nonneg _)))
      (by norm_num : (0 : ℚ) ≤ 2)
    rw [show 2 * ((8 * μ / (15 * (d : ℚ))) ^ 2 * (2 * ((d : ℚ) + M₁) * sqNorm row)) =
        (256 / 225 : ℚ) * μ ^ 2 * (((d : ℚ) + M₁) / (d : ℚ) ^ 2) * sqNorm row by
      field_simp [ne_of_gt hd_pos]; ring] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 256 / 225) (sq_nonneg μ))) (sqNorm_nonneg row))
  have hα_sq : sqNorm α ≤ (1 + M₁) * sqNorm row := by
    simp only [α, sqNorm_snoc]; rw [show (1 + M₁) * sqNorm row = sqNorm row + sqNorm row * M₁ by ring]
    exact add_le_add le_rfl (le_trans (by rw [sq, sq]; exact mul_self_le_mul_self ha_pos.le ha_lt.le) hslack_sq)
  have hnn : 0 ≤ μ ^ 2 * (1 + M₁) * sqNorm row :=
    mul_nonneg (mul_nonneg (sq_nonneg μ) (by linarith only [hM1_nn])) (sqNorm_nonneg row)
  have hterm2 : 2 * (α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 ≤ (1 / 8 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row := by
    have hball_w : sqNorm (w - Fin.snoc o 1) ≤ μ' ^ 2 := by
      have hw' : sqDist w (Fin.snoc o 1) < μ' ^ 2 := hw_ball; unfold sqDist at hw'; exact hw'.le
    have h1 : 2 * (α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 ≤ 2 * (sqNorm α * μ' ^ 2) := mul_le_mul_of_nonneg_left
      (le_trans (dotProduct_sq_le_sqNorm_mul α _) (mul_le_mul_of_nonneg_left hball_w (sqNorm_nonneg α))) (by norm_num)
    have h2 : 2 * (sqNorm α * μ' ^ 2) ≤ (1 / (8 * (d : ℚ) ^ 2)) * (μ ^ 2 * (1 + M₁) * sqNorm row) := by
      rw [show (1 / (8 * (d : ℚ) ^ 2)) * (μ ^ 2 * (1 + M₁) * sqNorm row) = 2 * ((1 + M₁) * sqNorm row * μ' ^ 2) by
        dsimp only [μ']; field_simp [ne_of_gt hd_pos]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_sq (sq_nonneg μ')) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by nlinarith only [h1d]) : (1 : ℚ) / (8 * (d : ℚ) ^ 2) ≤ 1 / 8) hnn
    rw [show (1 / 8 : ℚ) * (μ ^ 2 * (1 + M₁) * sqNorm row) = (1 / 8 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row by ring] at h3
    exact le_trans h1 (le_trans h2 h3)
  have hadd := mul_le_mul_of_nonneg_right (by norm_num : (256 / 225 : ℚ) + 1 / 8 ≤ 3 / 2) hnn
  rw [show ((256 / 225 : ℚ) + 1 / 8) * (μ ^ 2 * (1 + M₁) * sqNorm row) =
      (256 / 225 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row + (1 / 8 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row by ring,
    show (3 / 2 : ℚ) * (μ ^ 2 * (1 + M₁) * sqNorm row) = (3 / 2 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row by ring] at hadd
  have hsq2 : ((slack - a) - α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 ≤
      2 * (slack - a) ^ 2 + 2 * (α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 := by
    linarith only [sq_nonneg ((slack - a) + α ⬝ᵥ (w - Fin.snoc o 1)),
      show ((slack - a) - α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 + ((slack - a) + α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 =
        2 * (slack - a) ^ 2 + 2 * (α ⬝ᵥ (w - Fin.snoc o 1)) ^ 2 by ring]
  rw [hdecomp]; exact le_trans hsq2 (le_trans (add_le_add hterm1 hterm2) hadd)

/-- **Rational Cauchy–Schwarz Concentration Bound (Replacing `Real.sqrt` / `Claim 2.9`):**
If `u_x` is cut off (`row ⬝ᵥ u_x > slack + row ⬝ᵥ o`) with `sqDist u_x o ≤ M_1` and
`row ⬝ᵥ u_x - (slack + row ⬝ᵥ o) ≥ δ_gap > 0`, while `w ∈ sqBall μ' (o, 1)`, then the
intersection `y` of `row ⬝ x + a z = slack + row ⬝ o` with segment `[(u_x, 0), w]` satisfies
`sqDist y (o, 1) < (7 * (1 + M_1)^2 * sqNorm row / δ_gap^2 + 1) * μ^2`. -/
theorem rockRow_new_vertex_sqDist {d : ℕ} (hd : 1 ≤ d) (o row u_x : Fin d → ℚ)
    (w : Fin (d + 1) → ℚ) (slack μ M₁ δ_gap : ℚ) (hslack : 0 < slack) (hμ_pos : 0 < μ)
    (hμ_4d : μ ≤ 1 / (4 * (d : ℚ))) (hμ_2d : μ < 2 * (d : ℚ) * slack / (l1Norm row + slack))
    (hM1 : sqDist u_x o ≤ M₁) (hδ_pos : 0 < δ_gap) (hcut : slack + row ⬝ᵥ o + δ_gap ≤ row ⬝ᵥ u_x)
    (hw_ball : w ∈ sqBall (μ / (4 * (d : ℚ))) (Fin.snoc o 1))
    {y : Fin (d + 1) → ℚ} (hy_seg : y ∈ openSegment ℚ (Fin.snoc u_x 0) w)
    (hy_eq : Fin.snoc row (aHatRow row slack μ) ⬝ᵥ y = slack + row ⬝ᵥ o) :
    sqDist y (Fin.snoc o 1) < (7 * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 + 1) * μ ^ 2 := by
  let a := aHatRow row slack μ; let μ' := μ / (4 * (d : ℚ))
  let β := slack + row ⬝ᵥ o; let α : Fin (d + 1) → ℚ := Fin.snoc row a
  have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hμ_le_quarter : μ ≤ 1 / 4 :=
    le_trans hμ_4d (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [h1d]))
  obtain ⟨ha_pos, ha_lt, hball_lt⟩ := rockRow_ball_lt hd o row slack μ hslack hμ_pos hμ_4d hμ_2d
  rcases hy_seg with ⟨c1, s, _, _, hsum1, hy_comb⟩
  have hu_val : α ⬝ᵥ Fin.snoc u_x 0 = row ⬝ᵥ u_x := by simp [α, dotProduct_snoc]
  have hnum_pos : 0 < β - α ⬝ᵥ w := sub_pos.mpr (hball_lt hw_ball)
  have hdiff_u : δ_gap ≤ α ⬝ᵥ Fin.snoc u_x 0 - β := by rw [hu_val]; linarith only [hcut]
  have hden_pos : δ_gap < (α ⬝ᵥ Fin.snoc u_x 0 - β) + (β - α ⬝ᵥ w) := by linarith only [hdiff_u, hnum_pos]
  have hc1_eq : c1 = (β - α ⬝ᵥ w) / ((α ⬝ᵥ Fin.snoc u_x 0 - β) + (β - α ⬝ᵥ w)) := by
    have hdot := congrArg (α ⬝ᵥ ·) hy_comb
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hy_eq,
      show s = 1 - c1 by linarith only [hsum1]] at hdot
    exact eq_div_of_mul_eq (by linarith only [hden_pos, hδ_pos]) (by linarith only [hdot])
  have hM1_nn : 0 ≤ M₁ := le_trans (sqDist_nonneg u_x o) hM1
  have hslack_sq : slack ^ 2 ≤ sqNorm row * M₁ :=
    le_trans (by nlinarith only [hslack.le,
        show slack ≤ row ⬝ᵥ (u_x - o) by rw [dotProduct_sub]; linarith only [hcut, hδ_pos]])
      (le_trans (dotProduct_sq_le_sqNorm_mul row (u_x - o)) (mul_le_mul_of_nonneg_left hM1 (sqNorm_nonneg row)))
  have hnum_sq := rockRow_cut_num_sq hd o row w slack μ M₁ hslack hμ_pos hμ_4d hM1_nn hslack_sq ha_pos ha_lt hw_ball
  have hc1_sq : c1 ^ 2 < (3 / 2 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row / δ_gap ^ 2 := by
    have h1 : c1 ^ 2 < (β - α ⬝ᵥ w) ^ 2 / δ_gap ^ 2 := by
      rw [hc1_eq, div_pow]; exact div_lt_div_of_pos_left (pow_pos hnum_pos 2) (sq_pos_of_pos hδ_pos)
        (by rw [sq, sq]; exact mul_self_lt_mul_self hδ_pos.le hden_pos)
    linarith only [h1, div_le_div_of_nonneg_right hnum_sq (sq_nonneg δ_gap)]
  have huw_sq : sqDist (Fin.snoc u_x 0) w < (17 / 8 : ℚ) * (1 + M₁) := by
    have hμ'_sq : μ' ^ 2 ≤ 1 / 16 := by
      rw [sq]; exact le_trans (mul_self_le_mul_self (div_pos hμ_pos (by positivity)).le
        (le_trans (div_le_self hμ_pos.le (by linarith only [h1d])) hμ_le_quarter)) (by norm_num)
    linarith only [sqDist_triangle_le (Fin.snoc u_x 0) (Fin.snoc o 1) w,
      show sqDist (Fin.snoc u_x 0) (Fin.snoc o 1) = sqDist u_x o + 1 by rw [sqDist_snoc]; ring,
      show sqDist (Fin.snoc o 1) w < μ' ^ 2 by rw [sqDist_comm]; exact hw_ball, hμ'_sq, hM1, hM1_nn]
  have hyw_sq : sqDist y w < (7 / 2 : ℚ) * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 * μ ^ 2 := by
    have hy_sub : y - w = c1 • (Fin.snoc u_x 0 - w) := funext fun j => by
      have hj := congrFun hy_comb j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj, show s = 1 - c1 by linarith]; ring
    rw [show sqDist y w = c1 ^ 2 * sqDist (Fin.snoc u_x 0) w by unfold sqDist; rw [hy_sub, sqNorm_smul]]
    have hsn_pos : 0 < sqNorm row := lt_of_le_of_ne (sqNorm_nonneg row) (Ne.symm fun h0 => by
      simp only [(sqNorm_eq_zero_iff row).mp h0, zero_dotProduct] at hcut; linarith)
    have huw_pos : 0 < sqDist (Fin.snoc u_x 0) w := lt_of_le_of_ne (sqDist_nonneg _ _) (Ne.symm fun h0 => by
      rw [sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp h0)] at hdiff_u; linarith)
    have hnn_rhs : 0 ≤ (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 * μ ^ 2 := by positivity
    calc c1 ^ 2 * sqDist (Fin.snoc u_x 0) w
      _ < ((3 / 2 : ℚ) * μ ^ 2 * (1 + M₁) * sqNorm row / δ_gap ^ 2) * ((17 / 8 : ℚ) * (1 + M₁)) :=
        lt_trans (mul_lt_mul_of_pos_right hc1_sq huw_pos) (mul_lt_mul_of_pos_left huw_sq (by positivity))
      _ = ((3 / 2 : ℚ) * (17 / 8 : ℚ)) * ((1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 * μ ^ 2) := by ring
      _ ≤ (7 / 2 : ℚ) * ((1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 * μ ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn_rhs
      _ = (7 / 2 : ℚ) * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 * μ ^ 2 := by ring
  have hw_sq : 2 * sqDist w (Fin.snoc o 1) < μ ^ 2 := by
    have h1 : 2 * μ' ^ 2 ≤ μ ^ 2 := by
      rw [show 2 * μ' ^ 2 = μ ^ 2 / (8 * (d : ℚ) ^ 2) by dsimp only [μ']; ring]
      exact div_le_self (sq_nonneg μ) (by linarith [one_le_pow₀ h1d (n := 2)])
    have hbw : sqDist w (Fin.snoc o 1) < μ' ^ 2 := hw_ball; linarith
  have hexp : 2 * ((7 / 2 : ℚ) * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 * μ ^ 2) + μ ^ 2 =
      (7 * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 + 1) * μ ^ 2 := by ring
  linarith [sqDist_triangle_le y w (Fin.snoc o 1), hyw_sq, hw_sq]

/-- Transport `LinearIndependent` across two row matrices agreeing on embedded subsets. -/
theorem linearIndependent_map_of_eq {m₁ m₂ k d : ℕ} {A₁ : Matrix (Fin m₁) (Fin d) ℚ}
    {A₂ : Matrix (Fin m₂) (Fin d) ℚ} (f₁ : Fin k ↪ Fin m₁) (f₂ : Fin k ↪ Fin m₂)
    (heq : ∀ i, A₂ (f₂ i) = A₁ (f₁ i)) {S : Finset (Fin k)} (hli : LinearIndependent ℚ (fun u : S.map f₁ => A₁ u.1)) :
    LinearIndependent ℚ (fun u : S.map f₂ => A₂ u.1) := by
  classical
  have hli_S : LinearIndependent ℚ (fun x : S => A₁ (f₁ x.1)) :=
    hli.comp (fun x : S => ⟨f₁ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
      fun a b h => Subtype.ext (f₁.injective (congrArg Subtype.val h))
  have hli_S2 : LinearIndependent ℚ (fun x : S => A₂ (f₂ x.1)) := by
    have hfun : (fun x : S => A₂ (f₂ x.1)) = (fun x : S => A₁ (f₁ x.1)) := funext fun x => heq x.1; rwa [hfun]
  rw [Fintype.linearIndependent_iff]; intro c hc ⟨r, hr⟩; rcases Finset.mem_map.mp hr with ⟨i, hiS, rfl⟩
  let g (m : Fin m₂) : Fin d → ℚ := if hm : m ∈ S.map f₂ then c ⟨m, hm⟩ • A₂ m else 0
  have hsum : ∑ x : S, c ⟨f₂ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ • A₂ (f₂ x.1) = 0 := by
    have h1 : ∑ x : S, c ⟨f₂ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ • A₂ (f₂ x.1) = ∑ x ∈ S, g (f₂ x) := by
      rw [← Finset.sum_coe_sort S (fun x => g (f₂ x))]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [g, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩, dite_true]
    have h2 : ∑ x ∈ S, g (f₂ x) = ∑ m ∈ S.map f₂, g m := (Finset.sum_map S f₂ g).symm
    have h3 : ∑ m ∈ S.map f₂, g m = ∑ u : S.map f₂, c u • A₂ u.1 := by
      rw [← Finset.sum_coe_sort (S.map f₂) g]; refine Finset.sum_congr rfl fun u _ => ?_
      simp only [g, u.2, dite_true]
    rw [h1, h2, h3, hc]
  exact Fintype.linearIndependent_iff.mp hli_S2
    (fun x : S => c ⟨f₂ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩) hsum ⟨i, hiS⟩

/-- Every `z = 0` extreme point of a bounded simple H-system rock polyhedron has a `z`-increasing
edge to a `z > 0` extreme point, obtained by dropping the `z ≥ 0` inequality. -/
theorem rock_z0_to_zpos_edge {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (rockPolyhedron A a b)) (hsimp : IsSimpleHSystem (rockMatrix A a) (rockRhs b))
    {u : Fin (d + 1) → ℚ} (hu : u ∈ (rockPolyhedron A a b).extremePoints ℚ) (hz0 : u (Fin.last d) = 0) :
    ∃ w ∈ (rockPolyhedron A a b).extremePoints ℚ,
      0 < w (Fin.last d) ∧ PolyEdge (rockPolyhedron A a b) u w := by
  have hk_mem : Fin.last m ∈ activeSet (rockMatrix A a) (rockRhs b) u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [rockMatrix_last, ← snoc_init_last u, hz0, dotProduct_snoc, zero_dotProduct, zero_add]; simp [rockRhs]
  obtain ⟨t, w, ht_pos, hw_eq, hw_ext, hedge, _⟩ :=
    step_simpleHSystem (by omega : 1 ≤ d + 1) hbnd hsimp hu ⟨Fin.last m, hk_mem⟩
  let U := activeSet (rockMatrix A a) (rockRhs b) u; let hU := hsimp u hu
  let ray := dualBasisRay (rockMatrix A a) U hU ⟨Fin.last m, hk_mem⟩
  have hray_dot : rockMatrix A a (Fin.last m) ⬝ᵥ ray = -1 := by
    have h := dualBasisRay_dot (rockMatrix A a) U hU ⟨Fin.last m, hk_mem⟩ ⟨Fin.last m, hk_mem⟩
    simp only [ite_true] at h; exact h
  rw [rockMatrix_last, ← snoc_init_last ray, dotProduct_snoc, zero_dotProduct, zero_add] at hray_dot
  have hray_last : ray (Fin.last d) = 1 := (by linarith); refine ⟨w, hw_ext, ?_, hedge⟩
  have hw_eq' : w = u + t • ray := hw_eq; rw [hw_eq', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz0, hray_last]
  linarith

/-- If `Fin.snoc u_x 0` is an extreme point of `rockPolyhedron A a b`, then `u_x` is an extreme
point of `polyhedron A b`. -/
theorem extremePoints_z0_init {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    {u_x : Fin d → ℚ} (hu : Fin.snoc u_x 0 ∈ (rockPolyhedron A a b).extremePoints ℚ) :
    u_x ∈ (polyhedron A b).extremePoints ℚ := by
  refine ⟨fun i => by have h := (mem_rockPolyhedron_snoc_iff.mp hu.1).1 i; change A i ⬝ᵥ u_x ≤ b i; linarith,
    fun x₁ hx₁ x₂ hx₂ ⟨c, s, hc, hs, hcs, hcomb⟩ => ?_⟩
  have hsnoc : Fin.snoc u_x 0 ∈ openSegment ℚ (Fin.snoc x₁ 0) (Fin.snoc x₂ 0) := by
    refine ⟨c, s, hc, hs, hcs, ?_⟩; ext j; refine Fin.lastCases ?_ ?_ j
    · simp
    · intro k
      have hk := congrFun hcomb k
      simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      exact hk
  have heq := hu.2 (snoc_zero_mem_rockPolyhedron hx₁) (snoc_zero_mem_rockPolyhedron hx₂) hsnoc
  have hinit := congrArg Fin.init heq; simpa using hinit

/-- Pre-composing a non-degenerate system by an injective row map preserves non-degeneracy. -/
theorem isNonDegenerateSystem_comp {m k d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    (hnd : IsNonDegenerateSystem A b) {f : Fin k → Fin m} (hf : Function.Injective f) :
    IsNonDegenerateSystem (Matrix.of fun r => A (f r)) (fun r => b (f r)) := by
  classical
  let A' : Matrix (Fin k) (Fin d) ℚ := Matrix.of fun r => A (f r); let b' : Fin k → ℚ := fun r => b (f r)
  refine ⟨⟨hnd.1.choose, fun r => hnd.1.choose_spec (f r)⟩, fun r => hnd.2.1 (f r), ?_⟩; intro U hU r hr
  let fEmb : Fin k ↪ Fin m := ⟨f, hf⟩; let Um : Finset (Fin m) := U.map fEmb
  have hUm_card : Um.card = d := by rw [Finset.card_map, hU.1]
  have hUm_li : LinearIndependent ℚ (fun j : Um => A j.1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨j, hj⟩; rcases Finset.mem_map.mp hj with ⟨i, hiU, rfl⟩
    have hlin := Fintype.linearIndependent_iff.mp hU.2
      (fun u => c ⟨f u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_
    · exact hlin ⟨i, hiU⟩
    · rw [← hc]
      refine Finset.sum_bij (fun u _ => ⟨f u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))
        (fun y _ => by
          rcases Finset.mem_map.mp y.2 with ⟨u, hu, hu_eq⟩
          exact ⟨⟨u, hu⟩, Finset.mem_univ _, Subtype.ext hu_eq⟩)
        (fun _ _ => rfl)
  have hUm : IsBasis A Um := ⟨hUm_card, hUm_li⟩
  have hsol : basicSol A' b' U hU = basicSol A b Um hUm := by
    refine (eq_basicSol_of_forall_eq A' b' U hU fun i hi => ?_).symm
    exact basicSol_eq_on A b Um hUm (f i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [hsol]
  have hfr_not : f r ∉ Um := fun hm => by
    rcases Finset.mem_map.mp hm with ⟨i, hiU, hfi⟩; exact hr (hf hfi ▸ hiU)
  exact hnd.2.2 Um hUm (f r) hfr_not

/-- Lifting any `d`-basis `U` of `A` with the base hyperplane `z = 0` (`Fin.last m`) yields a
`(d + 1)`-basis of `rockMatrix A a`. -/
theorem rock_insert_last_isBasis {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ)
    {U : Finset (Fin m)} (hU : IsBasis A U) :
    IsBasis (rockMatrix A a) (insert (Fin.last m) (U.map Fin.castSuccEmb)) := by
  let S := insert (Fin.last m) (U.map Fin.castSuccEmb)
  have hlast_not : Fin.last m ∉ U.map Fin.castSuccEmb := fun h => by
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  have hS_card : S.card = d + 1 := by rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map, hU.1]
  refine isBasis_of_ker_eq_zero (rockMatrix A a) S hS_card fun v hv => ?_; let eS := S.orderIsoOfFin hS_card
  have hv_last : v (Fin.last d) = 0 := by
    have hm : Fin.last m ∈ S := Finset.mem_insert_self _ _; have h0 := congrFun hv (eS.symm ⟨Fin.last m, hm⟩)
    change basisMatrix (rockMatrix A a) S hS_card (eS.symm ⟨Fin.last m, hm⟩) ⬝ᵥ v = 0 at h0
    rw [basisMatrix_row, congrArg Subtype.val (eS.apply_symm_apply ⟨Fin.last m, hm⟩),
      rockMatrix_last, ← snoc_init_last v, dotProduct_snoc, zero_dotProduct, zero_add] at h0; linarith
  have hv_init : Fin.init v = 0 := by
    have hdetU := isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
    have hmulU : basisMatrix A U hU.1 *ᵥ Fin.init v = 0 := funext fun r => by
      let i := (U.orderIsoOfFin hU.1 r).1
      have hiS : i.castSucc ∈ S := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, (U.orderIsoOfFin hU.1 r).2, rfl⟩)
      have h0 := congrFun hv (eS.symm ⟨i.castSucc, hiS⟩)
      change basisMatrix (rockMatrix A a) S hS_card (eS.symm ⟨i.castSucc, hiS⟩) ⬝ᵥ v = 0 at h0
      rw [basisMatrix_row, congrArg Subtype.val (eS.apply_symm_apply ⟨i.castSucc, hiS⟩),
        rockMatrix_castSucc, ← snoc_init_last v, hv_last, dotProduct_snoc, mul_zero, add_zero] at h0
      change (basisMatrix A U hU.1) r ⬝ᵥ Fin.init v = 0; rwa [basisMatrix_row]
    have hinv := congrArg ((basisMatrix A U hU.1)⁻¹ *ᵥ ·) hmulU
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  rw [← snoc_init_last v, hv_init, hv_last]; ext j; refine Fin.lastCases (by simp) (fun i => by simp) j

/-- Active set of a `z = 0` extreme point of `rockPolyhedron A a b` is a `(d + 1)`-basis whenever
`IsNonDegenerateSystem A b`. -/
theorem activeSet_rock_z0_isBasis {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    (hnd : IsNonDegenerateSystem A b) {v : Fin (d + 1) → ℚ}
    (hv : v ∈ (rockPolyhedron A a b).extremePoints ℚ) (hz0 : v (Fin.last d) = 0) :
    IsBasis (rockMatrix A a) (activeSet (rockMatrix A a) (rockRhs b) v) := by
  have hvx : Fin.init v ∈ (polyhedron A b).extremePoints ℚ :=
    extremePoints_z0_init ((by rw [← hz0, snoc_init_last] : v = Fin.snoc (Fin.init v) 0) ▸ hv)
  have hUx := isSimpleHSystem_of_isNonDegenerate hnd (Fin.init v) hvx; let Ux := activeSet A b (Fin.init v)
  have hact_v : activeSet (rockMatrix A a) (rockRhs b) v = insert (Fin.last m) (Ux.map Fin.castSuccEmb) := by
    apply Finset.Subset.antisymm
    · intro r hr; revert hr; refine Fin.lastCases (fun _ => Finset.mem_insert_self _ _) (fun i hri => ?_) r
      have heq := (Finset.mem_filter.mp hri).2
      rw [rockMatrix_castSucc, ← snoc_init_last v, hz0, dotProduct_snoc, mul_zero, add_zero] at heq
      simp only [rockRhs, Fin.snoc_castSucc] at heq
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩)
    · intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrm
      · rw [rockMatrix_last, ← snoc_init_last v, hz0, dotProduct_snoc, zero_dotProduct, zero_add]; simp [rockRhs]
      · rcases Finset.mem_map.mp hrm with ⟨i, hiU, rfl⟩
        rw [Fin.castSuccEmb_apply, rockMatrix_castSucc, ← snoc_init_last v, hz0, dotProduct_snoc, mul_zero, add_zero]
        simp only [rockRhs, Fin.snoc_castSucc]; exact (Finset.mem_filter.mp hiU).2
  rw [hact_v]; exact rock_insert_last_isBasis A a hUx

/-- Base simplex rock construction (`d + 1` rows defining a bounded simplex containing `o` in its
strict interior): bounded, simple H-system, `(o, 1)` is the sole non-base extreme point. -/
theorem simplex_base_rock {d : ℕ} (_hd : 1 ≤ d)
    (A0 : Matrix (Fin (d + 1)) (Fin d) ℚ) (b0 : Fin (d + 1) → ℚ) (o : Fin d → ℚ)
    (ho : ∀ i : Fin (d + 1), A0 i ⬝ᵥ o < b0 i) (hbnd0 : IsBoundedPoly (polyhedron A0 b0)) :
    let a0 : Fin (d + 1) → ℚ := fun i => b0 i - A0 i ⬝ᵥ o; let Q0 := rockPolyhedron A0 a0 b0
    IsBoundedPoly Q0 ∧ IsSimpleHSystem (rockMatrix A0 a0) (rockRhs b0) ∧ Fin.snoc o 1 ∈ Q0.extremePoints ℚ ∧
    (∀ v ∈ Q0.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) = 0) ∧
    (∀ v ∈ Q0.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q0 v (Fin.snoc o 1) p ∧ p.length - 1 ≤ 0) := by
  classical
  intro a0 Q0; have hoP : o ∈ polyhedron A0 b0 := fun i => le_of_lt (ho i)
  have ha0_pos : ∀ i, 0 < a0 i := fun i => sub_pos.mpr (ho i)
  have hz_le1 : ∀ v ∈ Q0, v (Fin.last d) ≤ 1 ∧ (v (Fin.last d) = 1 → v = Fin.snoc o 1) := fun v hv => by
    have hv' := mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv)
    if hgt : 1 ≤ v (Fin.last d) then
      have hle0 : A0 *ᵥ (Fin.init v - o) ≤ 0 := fun i => by
        change A0 i ⬝ᵥ (Fin.init v - o) ≤ 0; rw [dotProduct_sub]; have h1 := hv'.1 i
        have h2 := mul_nonpos_of_nonneg_of_nonpos (ha0_pos i).le (by linarith : 1 - v (Fin.last d) ≤ 0)
        dsimp only [a0] at h1 h2; linarith
      have hx0 := ker_eq_zero_of_bounded hbnd0 hoP hle0
      have h0 : A0 0 ⬝ᵥ (Fin.init v - o) = 0 := by rw [hx0, dotProduct_zero]
      rw [dotProduct_sub] at h0; have h1 := hv'.1 0; dsimp only [a0] at h1
      have hz1 : v (Fin.last d) ≤ 1 := by by_contra hm; linarith [mul_pos (ha0_pos 0) (sub_pos.mpr (not_le.mp hm))]
      exact ⟨hz1, fun _ => by rw [← snoc_init_last v, sub_eq_zero.mp hx0, le_antisymm hz1 hgt]⟩
    else exact ⟨le_of_not_ge hgt, fun heq => absurd heq.ge hgt⟩
  have hslice : ∀ (v : Fin (d + 1) → ℚ), v (Fin.last d) < 1 →
      (∀ i, A0 i ⬝ᵥ Fin.init v + a0 i * v (Fin.last d) ≤ b0 i) →
      ((1 / (1 - v (Fin.last d))) • (Fin.init v - v (Fin.last d) • o)) ∈ polyhedron A0 b0 := fun v hz_lt hv_s i => by
    change A0 i ⬝ᵥ ((1 / (1 - v (Fin.last d))) • (Fin.init v - v (Fin.last d) • o)) ≤ b0 i
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      one_div, ← div_eq_inv_mul, div_le_iff₀ (sub_pos.mpr hz_lt)]
    have h1 := hv_s i; dsimp only [a0] at h1; linarith
  have hbnd_Q0 : IsBoundedPoly Q0 := by
    rcases hbnd0 with ⟨R0, hR0⟩; have hR0_nn : 0 ≤ R0 := le_trans (sqNorm_nonneg o) (hR0 o hoP)
    refine ⟨2 * R0 + 2 * sqNorm o + 1, fun v hv => ?_⟩
    have hv_snoc := mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv); rw [← snoc_init_last v, sqNorm_snoc]
    rcases eq_or_lt_of_le (hz_le1 v hv).1 with h1 | hlt1
    · rw [show Fin.init v = o by simpa using congrArg Fin.init ((hz_le1 v hv).2 h1), h1]; linarith [sqNorm_nonneg o]
    · let z := v (Fin.last d); let x' := (1 / (1 - z)) • (Fin.init v - z • o)
      have hx_comb : Fin.init v = (1 - z) • x' + z • o := funext fun j => by
        simp only [x', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [show 1 - z ≠ 0 by linarith]; ring
      have h1 : sqNorm ((1 - z) • x') ≤ sqNorm x' := by
        rw [sqNorm_smul]; exact mul_le_of_le_one_left (sqNorm_nonneg x') (by nlinarith [hv_snoc.2])
      have h2 : sqNorm (z • o) ≤ sqNorm o := by
        rw [sqNorm_smul]; exact mul_le_of_le_one_left (sqNorm_nonneg o) (by nlinarith [hv_snoc.2, hlt1])
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [hv_snoc.2, hlt1]
      have htri := sqNorm_add_le ((1 - z) • x') (z • o); rw [← hx_comb] at htri
      linarith [hR0 x' (hslice v hlt1 hv_snoc.1), sqNorm_nonneg o, show v (Fin.last d) ^ 2 = z ^ 2 from rfl]
  let topSet : Finset (Fin (d + 2)) := Finset.univ.image Fin.castSucc
  have htop_basis : IsBasis (rockMatrix A0 a0) topSet := by
    have hcard : topSet.card = d + 1 := by
      rw [Finset.card_image_of_injective _ (@Fin.castSucc_injective (d + 1)), Finset.card_fin]
    refine isBasis_of_ker_eq_zero (rockMatrix A0 a0) topSet hcard fun v hv => ?_
    have hv_row : ∀ i : Fin (d + 1), rockMatrix A0 a0 i.castSucc ⬝ᵥ v = 0 := fun i => by
      let r := (topSet.orderIsoOfFin hcard).symm ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have h0 := congrFun hv r; change basisMatrix (rockMatrix A0 a0) topSet hcard r ⬝ᵥ v = 0 at h0
      rwa [basisMatrix_row, show (topSet.orderIsoOfFin hcard r).1 = i.castSucc from
        congrArg Subtype.val ((topSet.orderIsoOfFin hcard).apply_symm_apply _)] at h0
    rw [← snoc_init_last v] at hv_row ⊢; simp only [rockMatrix_castSucc, dotProduct_snoc] at hv_row
    if hz : v (Fin.last d) = 0 then
      have hle : A0 *ᵥ Fin.init v ≤ 0 := fun i => by
        have := hv_row i; rw [hz, mul_zero, add_zero] at this; change A0 i ⬝ᵥ Fin.init v ≤ 0; linarith
      rw [ker_eq_zero_of_bounded hbnd0 hoP hle, hz]; ext j; exact Fin.lastCases (by simp) (fun i => by simp) j
    else
      let y := o - (v (Fin.last d))⁻¹ • Fin.init v
      have hy_eq : ∀ i, A0 i ⬝ᵥ y = b0 i := fun i => by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; have := hv_row i
        dsimp only [a0] at this; field_simp; linarith
      have hoy := ker_eq_zero_of_bounded hbnd0 hoP fun i => by
        change A0 i ⬝ᵥ (o - y) ≤ 0; rw [dotProduct_sub, hy_eq i]; exact le_of_lt (sub_neg.mpr (ho i))
      have h0 : A0 0 ⬝ᵥ (o - y) = 0 := by rw [hoy, dotProduct_zero]
      rw [dotProduct_sub, hy_eq 0] at h0; linarith [ho 0]
  have htop_mem : Fin.snoc o 1 ∈ Q0 :=
    mem_rockPolyhedron_snoc_iff.mpr ⟨fun i => by dsimp only [a0]; linarith, zero_le_one⟩
  have htop_ext : Fin.snoc o 1 ∈ Q0.extremePoints ℚ := by
    have heq : Fin.snoc o 1 = basicSol (rockMatrix A0 a0) (rockRhs b0) topSet htop_basis :=
      eq_basicSol_of_forall_eq _ _ _ htop_basis fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
        rw [rockMatrix_castSucc, dotProduct_snoc]; simp only [rockRhs, Fin.snoc_castSucc, a0]; ring
    rw [heq]; exact basicSol_mem_extremePoints htop_basis (heq ▸ htop_mem)
  have hv_dichotomy : ∀ v ∈ Q0.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) = 0 := fun v hv hne => by
    by_contra hz_ne; have hv_snoc := mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv.1)
    have hz_pos : 0 < v (Fin.last d) := lt_of_le_of_ne hv_snoc.2 (Ne.symm hz_ne)
    have hz_lt1 : v (Fin.last d) < 1 := lt_of_le_of_ne (hz_le1 v hv.1).1 fun heq => hne ((hz_le1 v hv.1).2 heq)
    let z := v (Fin.last d); let x' := (1 / (1 - z)) • (Fin.init v - z • o)
    have hmid : v ∈ openSegment ℚ (Fin.snoc x' 0) (Fin.snoc o 1) :=
      ⟨1 - z, z, sub_pos.mpr hz_lt1, hz_pos, by ring, funext fun j => Fin.lastCases (by simp [z]) (fun k => by
        have hinit := congrFun (snoc_init_last v) k.castSucc; rw [Fin.snoc_castSucc] at hinit
        simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x', Pi.sub_apply]
        field_simp [show 1 - z ≠ 0 by linarith]; rw [hinit]; ring) j⟩
    have hz0' := congrFun (hv.2 (snoc_zero_mem_rockPolyhedron (hslice v hz_lt1 hv_snoc.1)) htop_mem hmid) (Fin.last d)
    simp at hz0'; exact hz_ne hz0'.symm
  have hsimp_Q0 : IsSimpleHSystem (rockMatrix A0 a0) (rockRhs b0) := fun v hv => by
    by_cases htop : v = Fin.snoc o 1
    · subst htop
      rw [show activeSet (rockMatrix A0 a0) (rockRhs b0) (Fin.snoc o 1) = topSet from Finset.Subset.antisymm
        (fun r hr => Fin.lastCases (fun hr => by
          have heq := (Finset.mem_filter.mp hr).2
          rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add] at heq
          simp only [rockRhs, Fin.snoc_last] at heq; linarith)
          (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) r hr)
        (fun r hr => by rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                        rw [rockMatrix_castSucc, dotProduct_snoc]; simp only [rockRhs, Fin.snoc_castSucc, a0]; ring)]
      exact htop_basis
    · have hz0 := hv_dichotomy v hv htop
      have hvx : Fin.init v ∈ (polyhedron A0 b0).extremePoints ℚ :=
        extremePoints_z0_init ((by rw [← hz0, snoc_init_last] : v = Fin.snoc (Fin.init v) 0) ▸ hv)
      obtain ⟨U, hU_sub, hU⟩ := exists_basis_subset_activeSet_of_extremePoint hvx
      have hact_x_eq : activeSet A0 b0 (Fin.init v) = U := Finset.Subset.antisymm (fun i hi => by
        by_contra hiU
        have hall : ∀ j : Fin (d + 1), A0 j ⬝ᵥ Fin.init v = b0 j := fun j =>
          if hj : j ∈ activeSet A0 b0 (Fin.init v) then (Finset.mem_filter.mp hj).2 else by
            have hle := Finset.card_le_univ (activeSet A0 b0 (Fin.init v)); rw [Fintype.card_fin] at hle
            have hle_c := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hi, hU_sub⟩)
            rw [Finset.card_insert_of_notMem hiU, hU.1] at hle_c
            exact absurd ((Finset.eq_univ_of_card (activeSet A0 b0 (Fin.init v))
              (by rw [Fintype.card_fin]; omega)) ▸ Finset.mem_univ j) hj
        have hoy := ker_eq_zero_of_bounded hbnd0 hoP fun j => by
          change A0 j ⬝ᵥ (o - Fin.init v) ≤ 0; rw [dotProduct_sub, hall j]; exact le_of_lt (sub_neg.mpr (ho j))
        have h0 : A0 0 ⬝ᵥ (o - Fin.init v) = 0 := by rw [hoy, dotProduct_zero]
        rw [dotProduct_sub, hall 0] at h0; linarith [ho 0]) hU_sub
      rw [show activeSet (rockMatrix A0 a0) (rockRhs b0) v = insert (Fin.last (d + 1)) (U.map Fin.castSuccEmb) from
        Finset.Subset.antisymm (fun r hr => by
          revert hr; refine Fin.lastCases (fun _ => Finset.mem_insert_self _ _) (fun i hri => by
            have heq := (Finset.mem_filter.mp hri).2
            rw [rockMatrix_castSucc, ← snoc_init_last v, hz0, dotProduct_snoc, mul_zero, add_zero] at heq
            simp only [rockRhs, Fin.snoc_castSucc] at heq
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨i, hact_x_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩)) r)
          fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases Finset.mem_insert.mp hr with rfl | hrm
            · rw [rockMatrix_last, ← snoc_init_last v, hz0, dotProduct_snoc, zero_dotProduct, zero_add]; simp [rockRhs]
            · rcases Finset.mem_map.mp hrm with ⟨i, hiU, rfl⟩
              rw [Fin.castSuccEmb_apply, rockMatrix_castSucc, ← snoc_init_last v, hz0,
                dotProduct_snoc, mul_zero, add_zero]
              simp only [rockRhs, Fin.snoc_castSucc]; exact (Finset.mem_filter.mp (hU_sub hiU)).2⟩]
      exact rock_insert_last_isBasis A0 a0 hU
  refine ⟨hbnd_Q0, hsimp_Q0, htop_ext, hv_dichotomy, fun v hv hz_ne => ?_⟩
  have hveq : v = Fin.snoc o 1 := by by_contra hne; exact hz_ne (hv_dichotomy v hv hne)
  subst hveq; exact ⟨[Fin.snoc o 1], ⟨by simp, rfl, rfl, List.isChain_singleton _⟩, by simp⟩

/-- Every polyhedron `{x | A *ᵥ x ≤ b}` is convex over `ℚ`. -/
theorem convex_polyhedron {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : Convex ℚ (polyhedron A b) := by
  intro x hx y hy a c ha hc hac i; change A i ⬝ᵥ (a • x + c • y) ≤ b i
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (show A i ⬝ᵥ x ≤ b i from hx i) ha
  have h2 := mul_le_mul_of_nonneg_left (show A i ⬝ᵥ y ≤ b i from hy i) hc
  have hb : a * b i + c * b i = b i := (by rw [← add_mul, hac, one_mul]); linarith

/-- Any edge `PolyEdge P_sup u v` whose segment lies inside a convex subset `P_sub ⊆ P_sup` is
also an edge `PolyEdge P_sub u v`. -/
theorem polyEdge_mono {d : ℕ} {P_sub P_sup : Set (Fin d → ℚ)} (hconv : Convex ℚ P_sub)
    (hsub : P_sub ⊆ P_sup) {u v : Fin d → ℚ} (hedge : PolyEdge P_sup u v)
    (hu : u ∈ P_sub) (hv : v ∈ P_sub) : PolyEdge P_sub u v := by
  rcases hedge with ⟨hu_sup, hv_sup, hne, γ, θ, hγ_le, hγ_face⟩
  refine ⟨⟨hu, fun p₁ hp₁ p₂ hp₂ hm => hu_sup.2 (hsub hp₁) (hsub hp₂) hm⟩,
    ⟨hv, fun p₁ hp₁ p₂ hp₂ hm => hv_sup.2 (hsub hp₁) (hsub hp₂) hm⟩, hne,
    γ, θ, fun z hz => hγ_le z (hsub hz), ?_⟩
  ext z; constructor
  · rintro ⟨hz_sub, hz_eq⟩; rw [← hγ_face]; exact ⟨hsub hz_sub, hz_eq⟩
  · intro hz_seg
    have hz_sup : z ∈ {p ∈ P_sup | γ ⬝ᵥ p = θ} := by rw [hγ_face]; exact hz_seg
    rcases hz_seg with ⟨c, s, hc, hs, hcs, rfl⟩; exact ⟨hconv hu hv hc hs hcs, hz_sup.2⟩

/-- Any `z`-increasing walk in `Q_sup` whose vertices all lie in a convex subset `Q_sub ⊆ Q_sup`
remains a valid `z`-increasing walk in `Q_sub`. -/
theorem polyEdge_zWalk_mono {d : ℕ} {Q_sub Q_sup : Set (Fin (d + 1) → ℚ)}
    (hconv : Convex ℚ Q_sub) (hsub : Q_sub ⊆ Q_sup) {u v : Fin (d + 1) → ℚ}
    {p : List (Fin (d + 1) → ℚ)} (hp : IsZIncreasingWalk Q_sup u v p)
    (hp_sub : ∀ w ∈ p, w ∈ Q_sub) : IsZIncreasingWalk Q_sub u v p := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  have go : ∀ {l : List (Fin (d + 1) → ℚ)}, (∀ w ∈ l, w ∈ Q_sub) →
      l.IsChain (fun a b => PolyEdge Q_sup a b ∧ a (Fin.last d) < b (Fin.last d)) →
      l.IsChain (fun a b => PolyEdge Q_sub a b ∧ a (Fin.last d) < b (Fin.last d)) := by
    intro l hl hch; induction l with
    | nil => simp
    | cons x xs ih => cases xs with
      | nil => exact List.isChain_singleton _
      | cons y ys =>
        rcases List.isChain_cons_cons.mp hch with ⟨⟨hedge, hlt_z⟩, hrest⟩
        exact List.isChain_cons_cons.mpr ⟨⟨polyEdge_mono hconv hsub hedge
          (hl x List.mem_cons_self) (hl y (List.mem_cons_of_mem _ List.mem_cons_self)), hlt_z⟩,
          ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hrest⟩
  exact go hp_sub hp.2.2.2

/-- Reindexing rows of `(A, b)` by an equivalence `e : Fin n ≃ Fin m` leaves `polyhedron`
unchanged. -/
theorem polyhedron_reindex {m n d : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    polyhedron (Matrix.of fun i => A (e i)) (fun i => b (e i)) = polyhedron A b := by
  ext x; constructor
  · intro hx i; have h := hx (e.symm i); change A (e (e.symm i)) ⬝ᵥ x ≤ b (e (e.symm i)) at h
    rwa [e.apply_symm_apply] at h
  · intro hx i; exact hx (e i)

/-- Reindexing rows of `(A, a, b)` by an equivalence `e : Fin n ≃ Fin m` leaves `rockPolyhedron`
unchanged. -/
theorem rockPolyhedron_reindex {m n d : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ) :
    rockPolyhedron (Matrix.of fun i => A (e i)) (fun i => a (e i)) (fun i => b (e i)) =
      rockPolyhedron A a b := by
  ext v; rw [← snoc_init_last v, mem_rockPolyhedron_snoc_iff, mem_rockPolyhedron_snoc_iff]; constructor
  · rintro ⟨hAx, hz⟩; refine ⟨fun i => ?_, hz⟩
    have h := hAx (e.symm i); change A (e (e.symm i)) ⬝ᵥ Fin.init v + a (e (e.symm i)) * _ ≤ _ at h
    rwa [e.apply_symm_apply] at h
  · rintro ⟨hAx, hz⟩; exact ⟨fun i => hAx (e i), hz⟩

/-- Transport `IsSimpleHSystem` across row reindexing `e : Fin n ≃ Fin m` for `rockMatrix`. -/
theorem isSimpleHSystem_rock_reindex {m n d : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ)
    (hsimp : IsSimpleHSystem
      (rockMatrix (Matrix.of fun i => A (e i)) (fun i => a (e i)))
      (rockRhs fun i => b (e i))) :
    IsSimpleHSystem (rockMatrix A a) (rockRhs b) := by
  intro v hv
  have hB := hsimp v (by
    change v ∈ (rockPolyhedron (Matrix.of fun i => A (e i)) (fun i => a (e i)) (fun i => b (e i))).extremePoints ℚ
    rw [rockPolyhedron_reindex e A a b]; exact hv)
  let g : Fin (n + 1) ≃ Fin (m + 1) :=
    ⟨Fin.lastCases (Fin.last m) (fun r => (e r).castSucc),
     Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc),
     Fin.lastCases (by simp) (fun j => by simp), Fin.lastCases (by simp) (fun j => by simp)⟩
  have hrow : ∀ s, rockMatrix A a (g s) = rockMatrix (Matrix.of fun i => A (e i)) (fun i => a (e i)) s :=
    Fin.lastCases (by ext j; dsimp only [g]; rw [Equiv.coe_fn_mk, Fin.lastCases_last, rockMatrix_last, rockMatrix_last])
      fun r => by
        ext j; dsimp only [g]
        rw [Equiv.coe_fn_mk, Fin.lastCases_castSucc, rockMatrix_castSucc, rockMatrix_castSucc]; rfl
  have hrhs : ∀ s, rockRhs b (g s) = rockRhs (fun i => b (e i)) s :=
    Fin.lastCases (by dsimp only [g]; rw [Equiv.coe_fn_mk, Fin.lastCases_last]; simp [rockRhs])
      fun r => by dsimp only [g]; rw [Equiv.coe_fn_mk, Fin.lastCases_castSucc]; simp [rockRhs]
  let act1 := activeSet (rockMatrix (Matrix.of fun i => A (e i)) (fun i => a (e i)))
    (rockRhs fun i => b (e i)) v
  have hact_eq : activeSet (rockMatrix A a) (rockRhs b) v = act1.map g.toEmbedding := Finset.ext fun r =>
    ⟨fun hr => Finset.mem_map.mpr ⟨g.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hrow (g.symm r), ← hrhs (g.symm r), g.apply_symm_apply r]
        exact (Finset.mem_filter.mp hr).2⟩, g.apply_symm_apply r⟩,
     fun hr => by
       rcases Finset.mem_map.mp hr with ⟨s, hs, rfl⟩; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
       change rockMatrix A a (g s) ⬝ᵥ v = rockRhs b (g s); rw [hrow s, hrhs s]; exact (Finset.mem_filter.mp hs).2⟩
  rw [hact_eq]; refine ⟨by rw [Finset.card_map]; exact hB.1, ?_⟩
  have hli0 : LinearIndependent ℚ (fun u : act1.map (Function.Embedding.refl _) =>
      rockMatrix (Matrix.of fun i => A (e i)) (fun i => a (e i)) u.1) := by
    have hcomp : (fun u : act1.map (Function.Embedding.refl _) =>
          rockMatrix (Matrix.of fun i => A (e i)) (fun i => a (e i)) u.1) =
        (fun u : act1 => rockMatrix (Matrix.of fun i => A (e i)) (fun i => a (e i)) u.1) ∘
        fun u => ⟨u.1, by simpa using u.2⟩ := rfl
    rw [hcomp]; exact hB.2.comp _ fun a b h => Subtype.ext (congrArg (fun x : act1 => x.1) h)
  exact linearIndependent_map_of_eq (Function.Embedding.refl _) g.toEmbedding hrow hli0

/-- Any bounded simple rock polyhedron whose `z > 0` extreme points reach `top` by a
`z`-increasing walk of length `≤ L` has graph diameter at most `2 * (L + 1)`. -/
theorem polyDiamLe_z0_to_top {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (rockPolyhedron A a b)) (hsimp : IsSimpleHSystem (rockMatrix A a) (rockRhs b))
    {top : Fin (d + 1) → ℚ} {L : ℕ}
    (hwalk : ∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v top p ∧ p.length - 1 ≤ L) :
    PolyDiamLe (rockPolyhedron A a b) (2 * (L + 1)) := by
  refine polyDiamLe_of_zIncreasing_to_top (top := top) fun v hv => ?_
  if hzn : v (Fin.last d) = 0 then
    obtain ⟨w, hw_ext, hw_zpos, hedge⟩ := rock_z0_to_zpos_edge hbnd hsimp hv hzn
    obtain ⟨pw, ⟨hpw_ne, hpw_head, hpw_last, hpw_ch⟩, hpw_len⟩ := hwalk w hw_ext (ne_of_gt hw_zpos)
    cases pw with
    | nil => exact absurd rfl hpw_ne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hpw_head; subst hpw_head
      exact ⟨v :: x :: xs, ⟨List.cons_ne_nil _ _, rfl, hpw_last,
        List.isChain_cons_cons.mpr ⟨⟨hedge, by rw [hzn]; exact hw_zpos⟩, hpw_ch⟩⟩,
        by simp only [List.length_cons] at hpw_len ⊢; omega⟩
  else obtain ⟨p, hp, hlen⟩ := hwalk v hv hzn; exact ⟨p, hp, by omega⟩

-- Helper: any extreme point of `Q_cur ∩ {α ≤ rhs}` strictly below `rhs` is an extreme point of `Q_cur`.
private theorem rockRow_strict_extremePoint {d : ℕ} {Q_cur Q_next : Set (Fin (d + 1) → ℚ)}
    {α : Fin (d + 1) → ℚ} {rhs : ℚ} (hconv_cur : Convex ℚ Q_cur) (hQ_sub : Q_next ⊆ Q_cur)
    (hQ_mem : ∀ v, v ∈ Q_next ↔ v ∈ Q_cur ∧ α ⬝ᵥ v ≤ rhs)
    {u' : Fin (d + 1) → ℚ} (hu' : u' ∈ Q_next.extremePoints ℚ) (hα_lt : α ⬝ᵥ u' < rhs) :
    u' ∈ Q_cur.extremePoints ℚ := by
  refine ⟨hQ_sub hu'.1, fun p₁ hp₁ p₂ hp₂ ⟨c, s, hc, hs, hcs, hcomb⟩ => ?_⟩
  let M_gap : ℚ := 1 + |α ⬝ᵥ p₁ - rhs| + |α ⬝ᵥ p₂ - rhs|
  let ε : ℚ := min (1 / 2) ((rhs - α ⬝ᵥ u') / (2 * M_gap))
  have hM_pos : 0 < M_gap := by dsimp only [M_gap]; positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hα_lt) (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hq_mem : ∀ p ∈ Q_cur, |α ⬝ᵥ p - rhs| ≤ M_gap → (1 - ε) • u' + ε • p ∈ Q_next := fun p hp hp_M => by
    refine (hQ_mem _).mpr ⟨hconv_cur (hQ_sub hu'.1) hp (by linarith) (le_of_lt hε_pos) (by ring), ?_⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hε_gap : ε * M_gap ≤ (rhs - α ⬝ᵥ u') / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((rhs - α ⬝ᵥ u') / (2 * M_gap))) hM_pos.le
      have hid : ((rhs - α ⬝ᵥ u') / (2 * M_gap)) * M_gap = (rhs - α ⬝ᵥ u') / 2 := by field_simp [ne_of_gt hM_pos]
      linarith
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (α ⬝ᵥ p - rhs)) hε_pos.le
    have h2 := mul_le_mul_of_nonneg_left hp_M hε_pos.le
    have h3 : (rhs - α ⬝ᵥ u') / 2 ≤ (1 - ε) * (rhs - α ⬝ᵥ u') := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℚ) ≤ 1 - ε) (sub_pos.mpr hα_lt).le]
    have hid : (1 - ε) * (α ⬝ᵥ u') + ε * (α ⬝ᵥ p) - rhs = ε * (α ⬝ᵥ p - rhs) - (1 - ε) * (rhs - α ⬝ᵥ u') := by ring
    linarith
  have hq1 := hq_mem p₁ hp₁ (by dsimp only [M_gap]; linarith [abs_nonneg (α ⬝ᵥ p₁ - rhs), abs_nonneg (α ⬝ᵥ p₂ - rhs)])
  have hq2 := hq_mem p₂ hp₂ (by dsimp only [M_gap]; linarith [abs_nonneg (α ⬝ᵥ p₁ - rhs), abs_nonneg (α ⬝ᵥ p₂ - rhs)])
  have heq_q1 := hu'.2 hq1 hq2 ⟨c, s, hc, hs, hcs, funext fun j => by
    have hj := congrFun hcomb j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    calc c * ((1 - ε) * u' j + ε * p₁ j) + s * ((1 - ε) * u' j + ε * p₂ j)
      _ = (c + s) * (1 - ε) * u' j + ε * (c * p₁ j + s * p₂ j) := by ring
      _ = (1 : ℚ) * (1 - ε) * u' j + ε * u' j := by rw [hcs, hj]
      _ = u' j := by ring⟩
  ext j; have hj := congrFun heq_q1 j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  rcases mul_eq_zero.mp (by linarith : ε * (p₁ j - u' j) = 0) with h0 | h0
  · exact absurd h0 (ne_of_gt hε_pos)
  · linarith

-- Helper: restrict an old `PolyEdge Q_cur u_old w_old` to `PolyEdge Q_next u' w_old` at `α ⬝ᵥ u' = rhs`.
private theorem polyEdge_restrict_cut {d : ℕ} {Q_cur Q_next : Set (Fin (d + 1) → ℚ)}
    {α : Fin (d + 1) → ℚ} {rhs : ℚ} (hconv_next : Convex ℚ Q_next) (hQ_sub : Q_next ⊆ Q_cur)
    (hQ_mem : ∀ v, v ∈ Q_next ↔ v ∈ Q_cur ∧ α ⬝ᵥ v ≤ rhs) {u_old w_old u' : Fin (d + 1) → ℚ}
    (hedge : PolyEdge Q_cur u_old w_old) (hu'_ext : u' ∈ Q_next.extremePoints ℚ)
    (hw_ext : w_old ∈ Q_cur.extremePoints ℚ) (hu'_seg : u' ∈ openSegment ℚ u_old w_old)
    (hα_u' : α ⬝ᵥ u' = rhs) (hα_w : α ⬝ᵥ w_old < rhs) (hα_u : rhs < α ⬝ᵥ u_old) :
    PolyEdge Q_next u' w_old := by
  have hw_next : w_old ∈ Q_next.extremePoints ℚ :=
    ⟨(hQ_mem _).mpr ⟨hw_ext.1, le_of_lt hα_w⟩, fun p₁ hp₁ p₂ hp₂ hm => hw_ext.2 (hQ_sub hp₁) (hQ_sub hp₂) hm⟩
  rcases hedge with ⟨_, _, _, γ, θ, hγ_le, hγ_face⟩
  have hγ_u' : γ ⬝ᵥ u' = θ :=
    ((by rw [hγ_face]; exact openSegment_subset_segment ℚ u_old w_old hu'_seg : u' ∈ {p ∈ Q_cur | γ ⬝ᵥ p = θ})).2
  have hγ_w : γ ⬝ᵥ w_old = θ :=
    ((by rw [hγ_face]; exact right_mem_segment ℚ u_old w_old : w_old ∈ {p ∈ Q_cur | γ ⬝ᵥ p = θ})).2
  refine ⟨hu'_ext, hw_next, fun h => by rw [h] at hα_u'; linarith, γ, θ, fun z hz => hγ_le z (hQ_sub hz), ?_⟩
  ext z; constructor
  · rintro ⟨hz_next, hz_eq⟩
    have hz_seg : z ∈ segment ℚ u_old w_old := by rw [← hγ_face]; exact ⟨hQ_sub hz_next, hz_eq⟩
    rcases hz_seg with ⟨t0, t, ht0, ht, htsum, rfl⟩; rcases hu'_seg with ⟨c_u, s_u, hc_u, hs_u, hcs_u, hcomb_u⟩
    have hts_le : s_u ≤ t := by
      have hαz := ((hQ_mem _).mp hz_next).2
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show t0 = 1 - t by linarith] at hαz
      have hα_c := congrArg (α ⬝ᵥ ·) hcomb_u
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hα_u',
        show c_u = 1 - s_u by linarith] at hα_c
      have hdiff : (t - s_u) * (α ⬝ᵥ w_old - α ⬝ᵥ u_old) ≤ 0 := (by linarith); by_contra hlt; push Not at hlt
      exact absurd hdiff (not_le_of_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (by linarith)))
    have hc_pos : 0 < 1 - s_u := by linarith
    refine ⟨(1 - t) / (1 - s_u), (t - s_u) / (1 - s_u), div_nonneg (by linarith) hc_pos.le,
      div_nonneg (by linarith) hc_pos.le, by field_simp [ne_of_gt hc_pos]; ring, funext fun j => by
        have hj := congrFun hcomb_u j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [← hj, show t0 = 1 - t by linarith, show c_u = 1 - s_u by linarith]; field_simp [ne_of_gt hc_pos]; ring⟩
  · rintro ⟨a, c, ha, hc, hac, rfl⟩
    refine ⟨hconv_next hu'_ext.1 hw_next.1 ha hc hac, ?_⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hγ_u', hγ_w, ← add_mul, hac, one_mul]

/-- For `0 < v (Fin.last d)`, the active set of `rockMatrix A a` consists solely of lifted rows. -/
theorem activeSet_rockMatrix_zpos {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℚ}
    {a b : Fin k → ℚ} {v : Fin (d + 1) → ℚ} (hz : 0 < v (Fin.last d)) :
    activeSet (rockMatrix A a) (rockRhs b) v =
      (Finset.univ.filter fun i : Fin k =>
        rockMatrix A a i.castSucc ⬝ᵥ v = rockRhs b i.castSucc).map Fin.castSuccEmb := by
  ext r; refine Fin.lastCases ?_ (fun i => by simp [activeSet]) r
  simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castSuccEmb_apply]
  refine ⟨fun heq => ?_, fun ⟨i, _, hi⟩ => absurd hi (Fin.castSucc_ne_last i)⟩
  rw [rockMatrix_last, ← snoc_init_last v, dotProduct_snoc, zero_dotProduct, zero_add] at heq
  simp only [rockRhs, Fin.snoc_last] at heq; linarith

-- Helper: row, RHS, and membership transport identities when adjoining one row to a rock system.
private theorem rock_snoc_rows {k d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ) (a_cur b_cur : Fin k → ℚ)
    (row : Fin d → ℚ) (a_new rhs : ℚ) :
    let A_next := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row); let a_next := Fin.snoc a_cur a_new
    let b_next := Fin.snoc b_cur rhs; let embCur : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb
    let embNext : Fin k ↪ Fin (k + 2) := embCur.trans Fin.castSuccEmb
    (∀ i, rockMatrix A_next a_next (embNext i) = rockMatrix A_cur a_cur (embCur i)) ∧
    (∀ i, rockRhs b_next (embNext i) = rockRhs b_cur (embCur i)) ∧
    (rockMatrix A_next a_next (Fin.last k).castSucc = Fin.snoc row a_new) ∧
    (rockRhs b_next (Fin.last k).castSucc = rhs) ∧ (∀ i, embNext i ≠ (Fin.last k).castSucc) ∧
    (∀ v, v ∈ rockPolyhedron A_next a_next b_next ↔
      v ∈ rockPolyhedron A_cur a_cur b_cur ∧ Fin.snoc row a_new ⬝ᵥ v ≤ rhs) := by
  intro A_next a_next b_next embCur embNext
  have hsn : (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row) = Fin.snoc (fun r => A_cur r) row := rfl
  have hA_c : ∀ i : Fin k, A_next i.castSucc = A_cur i := fun i => funext fun j => by
    change (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row) i.castSucc j = A_cur i j; rw [hsn, Fin.snoc_castSucc]
  have hA_l : A_next (Fin.last k) = row := funext fun j => by
    change (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row) (Fin.last k) j = row j; rw [hsn, Fin.snoc_last]
  refine ⟨fun i => funext fun _ => by simp only [embNext, Function.Embedding.trans_apply, embCur,
      Fin.castSuccEmb_apply, rockMatrix_castSucc, hA_c i, a_next, Fin.snoc_castSucc],
    fun i => by simp only [embNext, Function.Embedding.trans_apply, embCur, Fin.castSuccEmb_apply,
      rockRhs, Fin.snoc_castSucc, b_next],
    funext fun _ => by simp only [rockMatrix_castSucc, hA_l, a_next, Fin.snoc_last],
    by simp only [rockRhs, Fin.snoc_castSucc, b_next, Fin.snoc_last],
    fun i hi => Fin.castSucc_ne_last i (Fin.castSucc_inj.mp hi), fun v => ?_⟩
  rw [← snoc_init_last v, mem_rockPolyhedron_snoc_iff, mem_rockPolyhedron_snoc_iff]
  refine ⟨fun ⟨hAx, hz⟩ => ⟨⟨fun i => by
    have hi := hAx i.castSucc
    rwa [hA_c i, show a_next i.castSucc = a_cur i from Fin.snoc_castSucc _ _ i,
      show b_next i.castSucc = b_cur i from Fin.snoc_castSucc _ _ i] at hi, hz⟩, by
    have hl := hAx (Fin.last k)
    rwa [hA_l, show a_next (Fin.last k) = a_new from Fin.snoc_last _ _,
      show b_next (Fin.last k) = rhs from Fin.snoc_last _ _, ← dotProduct_snoc] at hl⟩,
    fun ⟨⟨hAx, hz⟩, hα⟩ => ⟨Fin.lastCases (by
      rw [hA_l, show a_next (Fin.last k) = a_new from Fin.snoc_last _ _,
        show b_next (Fin.last k) = rhs from Fin.snoc_last _ _, ← dotProduct_snoc]; exact hα)
      (fun i => by
        rw [hA_c i, show a_next i.castSucc = a_cur i from Fin.snoc_castSucc _ _ i,
          show b_next i.castSucc = b_cur i from Fin.snoc_castSucc _ _ i]; exact hAx i), hz⟩⟩

-- Helper: decompose a `z > 0` boundary extreme point `u'` (`α ⬝ᵥ u' = rhs`) of `Q_next` onto an
-- old edge `[u_old, w_old]` of `Q_cur`, proving simplicity of `Q_next` at `u'`.
private theorem rockRow_boundary_split {k d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ) (a_cur b_cur : Fin k → ℚ)
    (row : Fin d → ℚ) (a_new rhs : ℚ) (hbnd_cur : IsBoundedPoly (rockPolyhedron A_cur a_cur b_cur))
    (hsimp_cur : IsSimpleHSystem (rockMatrix A_cur a_cur) (rockRhs b_cur))
    (hconc_lt : ∀ w ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ,
      w (Fin.last d) ≠ 0 → Fin.snoc row a_new ⬝ᵥ w < rhs)
    {u' : Fin (d + 1) → ℚ}
    (hu' : u' ∈ (rockPolyhedron (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row))
      (Fin.snoc a_cur a_new) (Fin.snoc b_cur rhs)).extremePoints ℚ)
    (hzu_pos : 0 < u' (Fin.last d)) (hα_eq : Fin.snoc row a_new ⬝ᵥ u' = rhs) :
    let A_next := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row); let a_next := Fin.snoc a_cur a_new
    let b_next := Fin.snoc b_cur rhs
    ∃ u_old w_old : Fin (d + 1) → ℚ,
      u_old ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ ∧
      w_old ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ ∧
      Fin.snoc row a_new ⬝ᵥ w_old < rhs ∧ rhs < Fin.snoc row a_new ⬝ᵥ u_old ∧ u' ∈ openSegment ℚ u_old w_old ∧
      PolyEdge (rockPolyhedron A_cur a_cur b_cur) u_old w_old ∧ IsBasis (rockMatrix A_next a_next)
        (activeSet (rockMatrix A_next a_next) (rockRhs b_next) u') := by
  classical
  intro A_next a_next b_next
  let α : Fin (d + 1) → ℚ := Fin.snoc row a_new; let Q_cur := rockPolyhedron A_cur a_cur b_cur
  let embCur : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb
  let embNext : Fin k ↪ Fin (k + 2) := embCur.trans Fin.castSuccEmb
  obtain ⟨hrow_emb, hrhs_emb, hrow_new, hrhs_new, hnew_not_emb, hQ_mem⟩ :=
    rock_snoc_rows A_cur a_cur b_cur row a_new rhs
  have hQ_sub : rockPolyhedron A_next a_next b_next ⊆ Q_cur := fun v hv => (hQ_mem v).mp hv |>.1
  let actTop : Finset (Fin k) :=
    Finset.univ.filter fun i => rockMatrix A_cur a_cur (embCur i) ⬝ᵥ u' = rockRhs b_cur (embCur i)
  have hact_cur_eq : activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u' = actTop.map embCur :=
    activeSet_rockMatrix_zpos hzu_pos
  have hact_next_eq : activeSet (rockMatrix A_next a_next) (rockRhs b_next) u' =
      insert (Fin.last k).castSucc (actTop.map embNext) := by
    rw [activeSet_rockMatrix_zpos hzu_pos]; refine Finset.Subset.antisymm (fun r hr => ?_) (fun r hr => ?_)
    · rcases Finset.mem_map.mp hr with ⟨i1, hi1, rfl⟩
      refine Fin.lastCases (fun _ => Finset.mem_insert_self _ _) (fun i hi => Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)) i1 (Finset.mem_filter.mp hi1).2
      change rockMatrix A_next a_next (embNext i) ⬝ᵥ u' = rockRhs b_next (embNext i) at hi
      rwa [hrow_emb i, hrhs_emb i] at hi
    · rcases Finset.mem_insert.mp hr with rfl | hrm
      · exact Finset.mem_map.mpr ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rwa [hrow_new, hrhs_new]⟩, rfl⟩
      · rcases Finset.mem_map.mp hrm with ⟨i, hi, rfl⟩
        refine Finset.mem_map.mpr ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change rockMatrix A_next a_next (embNext i) ⬝ᵥ u' = rockRhs b_next (embNext i)
        rw [hrow_emb i, hrhs_emb i]; exact (Finset.mem_filter.mp hi).2
  obtain ⟨B_next, hB_sub, hB_next⟩ := exists_basis_subset_activeSet_of_extremePoint hu'; rw [hact_next_eq] at hB_sub
  have hno_cur_basis : ∀ S : Finset (Fin (k + 1)),
      S ⊆ activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u' → ¬ IsBasis (rockMatrix A_cur a_cur) S := by
    intro S hS_sub hS
    have hu'_eq := eq_basicSol_of_forall_eq _ _ S hS fun r hr => (Finset.mem_filter.mp (hS_sub hr)).2
    exact ne_of_lt (hconc_lt u' (hu'_eq ▸ basicSol_mem_extremePoints hS (hu'_eq ▸ hQ_sub hu'.1)) hzu_pos.ne') hα_eq
  let K0 : Finset (Fin k) := Finset.univ.filter fun i => embNext i ∈ B_next
  have hact_map : ∀ {S : Finset (Fin k)}, S.map embNext ⊆ insert (Fin.last k).castSucc (actTop.map embNext) →
      S.map embCur ⊆ activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u' := fun hS r hr => by
    rw [hact_cur_eq]; rcases Finset.mem_map.mp hr with ⟨i, hi, rfl⟩
    rcases Finset.mem_insert.mp (hS (Finset.mem_map.mpr ⟨i, hi, rfl⟩)) with heq | hrm
    · exact absurd heq (hnew_not_emb i)
    · rcases Finset.mem_map.mp hrm with ⟨j, hj, hij⟩; exact Finset.mem_map.mpr ⟨j, hj, by rw [embNext.injective hij]⟩
  have hlast_in_B : (Fin.last k).castSucc ∈ B_next := by
    by_contra hnot
    have hKf_next : K0.map embNext = B_next := Finset.ext fun r =>
      ⟨fun hr => by rcases Finset.mem_map.mp hr with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2,
       fun hrB => (Finset.mem_insert.mp (hB_sub hrB)).elim (fun heq => absurd (heq ▸ hrB) hnot)
         fun hrm => by rcases Finset.mem_map.mp hrm with ⟨i, _, rfl⟩
                       exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrB⟩, rfl⟩⟩
    exact hno_cur_basis _ (hact_map (hKf_next.symm ▸ hB_sub))
      ⟨by rw [Finset.card_map, ← Finset.card_map embNext, hKf_next, hB_next.1],
        linearIndependent_map_of_eq embNext embCur (fun i => (hrow_emb i).symm) (hKf_next ▸ hB_next.2)⟩
  have hB_eq : B_next = insert (Fin.last k).castSucc (K0.map embNext) := Finset.ext fun r =>
    ⟨fun hrB => (Finset.mem_insert.mp (hB_sub hrB)).elim (fun heq => heq ▸ Finset.mem_insert_self _ _) fun hrm => by
        rcases Finset.mem_map.mp hrm with ⟨i, _, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrB⟩, rfl⟩),
     fun hr => (Finset.mem_insert.mp hr).elim (fun heq => heq ▸ hlast_in_B) fun hrm => by
        rcases Finset.mem_map.mp hrm with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2⟩
  have hlast_not_K0 : (Fin.last k).castSucc ∉ K0.map embNext := fun hm => by
    rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩; exact hnew_not_emb i hi
  let K : Finset (Fin (k + 1)) := K0.map embCur
  have hK_card : K.card = d := by
    have := hB_next.1; rw [hB_eq, Finset.card_insert_of_notMem hlast_not_K0, Finset.card_map] at this
    rw [Finset.card_map]; omega
  have hK_sub_act : K ⊆ activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u' :=
    hact_map fun r hr => hB_sub (hB_eq ▸ Finset.mem_insert_of_mem hr)
  have hK_li : LinearIndependent ℚ (fun r : K => rockMatrix A_cur a_cur r.1) :=
    linearIndependent_map_of_eq embNext embCur (fun i => (hrow_emb i).symm)
      (hB_next.2.comp (fun r : K0.map embNext => ⟨r.1, hB_eq ▸ Finset.mem_insert_of_mem r.2⟩)
        fun _ _ h => Subtype.ext (congrArg (fun x : B_next => x.1) h))
  obtain ⟨dir0, hdir0_ne, hdir0_K⟩ :=
    (exists_smul_of_perp_rows (by omega : 1 ≤ d + 1) (rockMatrix A_cur a_cur) K (by rw [hK_card]; omega) hK_li).1
  have hdir0_α : α ⬝ᵥ dir0 ≠ 0 := fun h0 => by
    have hdetB := isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff _ B_next hB_next.1).mpr hB_next)
    have hmulB : basisMatrix (rockMatrix A_next a_next) B_next hB_next.1 *ᵥ dir0 = 0 := funext fun r => by
      change basisMatrix (rockMatrix A_next a_next) B_next hB_next.1 r ⬝ᵥ dir0 = 0; rw [basisMatrix_row]
      have hr_mem : (B_next.orderIsoOfFin hB_next.1 r).1 ∈ insert (Fin.last k).castSucc (K0.map embNext) := by
        rw [← hB_eq]; exact (B_next.orderIsoOfFin hB_next.1 r).2
      rcases Finset.mem_insert.mp hr_mem with heq | hrm
      · rw [heq, hrow_new]; exact h0
      · rcases Finset.mem_map.mp hrm with ⟨i, hi, heq⟩
        rw [← heq, hrow_emb i]; exact hdir0_K (embCur i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    have hzero := congrArg ((basisMatrix (rockMatrix A_next a_next) B_next hB_next.1)⁻¹ *ᵥ ·) hmulB
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mulVec, Matrix.mulVec_zero] at hzero
    exact hdir0_ne hzero
  let dir : Fin (d + 1) → ℚ := if 0 < α ⬝ᵥ dir0 then dir0 else -dir0
  have hdir_K : ∀ r ∈ K, rockMatrix A_cur a_cur r ⬝ᵥ dir = 0 := fun r hr => by
    dsimp only [dir]; split_ifs; exact hdir0_K r hr; rw [dotProduct_neg, hdir0_K r hr, neg_zero]
  have hdir_ne : dir ≠ 0 := by dsimp only [dir]; split_ifs; exact hdir0_ne; exact neg_ne_zero.mpr hdir0_ne
  have hdir_α : 0 < α ⬝ᵥ dir := by
    dsimp only [dir]; split_ifs with h; exact h
    rw [dotProduct_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hdir0_α)
  have hbasis_of_not_ker : ∀ r_new, rockMatrix A_cur a_cur r_new ⬝ᵥ dir ≠ 0 →
      IsBasis (rockMatrix A_cur a_cur) (insert r_new K) := fun r_new hr_ne =>
    isBasis_insert_of_dot_ne_zero (by omega : 1 ≤ d + 1) _ K (by rw [hK_card]; omega) hK_li hdir_ne hdir_K r_new hr_ne
  have hdir_act : ∀ r ∈ activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u',
      rockMatrix A_cur a_cur r ⬝ᵥ dir = 0 := fun r hr => by
    by_contra hne; exact hno_cur_basis _ (Finset.insert_subset_iff.mpr ⟨hr, hK_sub_act⟩) (hbasis_of_not_ker r hne)
  obtain ⟨t_pos, j_pos, ht_pos, hj_pos_dot, _, hu_old_mem, hu_old_j, hu_old_act⟩ :=
    ray_exit_of_bounded hbnd_cur (hQ_sub hu'.1) hdir_ne hdir_act
  obtain ⟨t_neg, j_neg, ht_neg, hj_neg_dot, _, hw_old_mem, hw_old_j, hw_old_act⟩ :=
    ray_exit_of_bounded hbnd_cur (hQ_sub hu'.1) (neg_ne_zero.mpr hdir_ne)
      fun r hr => by rw [dotProduct_neg, hdir_act r hr, neg_zero]
  let u_old := u' + t_pos • dir; let w_old := u' + t_neg • (-dir)
  have hu_old_ext : u_old ∈ Q_cur.extremePoints ℚ := by
    have hb := hbasis_of_not_ker j_pos (ne_of_gt hj_pos_dot)
    have heq : u_old = basicSol (rockMatrix A_cur a_cur) (rockRhs b_cur) (insert j_pos K) hb :=
      eq_basicSol_of_forall_eq _ _ _ hb fun r hr =>
        (Finset.mem_insert.mp hr).elim (fun h => h ▸ hu_old_j) fun h => hu_old_act r (hK_sub_act h)
    rw [heq]; exact basicSol_mem_extremePoints hb (heq ▸ hu_old_mem)
  have hw_old_ext : w_old ∈ Q_cur.extremePoints ℚ := by
    have hb := hbasis_of_not_ker j_neg fun h0 => by rw [dotProduct_neg, h0, neg_zero] at hj_neg_dot; linarith
    have heq : w_old = basicSol (rockMatrix A_cur a_cur) (rockRhs b_cur) (insert j_neg K) hb :=
      eq_basicSol_of_forall_eq _ _ _ hb fun r hr =>
        (Finset.mem_insert.mp hr).elim (fun h => h ▸ hw_old_j) fun h => hw_old_act r (hK_sub_act h)
    rw [heq]; exact basicSol_mem_extremePoints hb (heq ▸ hw_old_mem)
  have hu_old_α : rhs < α ⬝ᵥ u_old := by
    dsimp only [u_old]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hα_eq]; linarith [mul_pos ht_pos hdir_α]
  have hw_old_α : α ⬝ᵥ w_old < rhs := by
    dsimp only [w_old]; rw [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, hα_eq]
    linarith [mul_pos ht_neg hdir_α]
  have hu'_seg : u' ∈ openSegment ℚ u_old w_old :=
    ⟨t_neg / (t_pos + t_neg), t_pos / (t_pos + t_neg), div_pos ht_neg (by linarith), div_pos ht_pos (by linarith),
      by field_simp [show t_pos + t_neg ≠ 0 by linarith]; ring, funext fun j => by
      simp only [u_old, w_old, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp [show t_pos + t_neg ≠ 0 by linarith]; ring⟩
  have hedge_cur : PolyEdge Q_cur u_old w_old := polyEdge_of_shared_rows (by omega : 1 ≤ d + 1) hu_old_ext hw_old_ext
    (fun h => by rw [h] at hu_old_α; linarith) K hK_card hK_li
    (fun r hr => hu_old_act r (hK_sub_act hr)) (fun r hr => hw_old_act r (hK_sub_act hr))
  have hact_eq_K : activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u' = K := by
    obtain ⟨k_sh, hk_sh_mem, hk_sh⟩ := polyEdge_activeSet_shared (by omega : 1 ≤ d + 1) hsimp_cur hedge_cur
    have hle := Finset.card_le_card (fun r hr => Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_old_act r hr⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_old_act r hr⟩⟩ : activeSet (rockMatrix A_cur a_cur)
      (rockRhs b_cur) u' ⊆ activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) u_old ∩
      activeSet (rockMatrix A_cur a_cur) (rockRhs b_cur) w_old)
    rw [hk_sh, Finset.card_erase_of_mem hk_sh_mem, (hsimp_cur u_old hu_old_ext).1] at hle
    exact (Finset.eq_of_subset_of_card_le hK_sub_act (by rw [hK_card]; omega)).symm
  have hact_B : activeSet (rockMatrix A_next a_next) (rockRhs b_next) u' = B_next := by
    have hact_K : actTop = K0 := Finset.Subset.antisymm
      (fun i hi => by
        rcases Finset.mem_map.mp (hact_eq_K ▸ hact_cur_eq ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩) with ⟨j, hj, hij⟩
        rwa [← embCur.injective hij])
      (fun i hi => by
        have hm := hK_sub_act (Finset.mem_map.mpr ⟨i, hi, rfl⟩); rw [hact_cur_eq] at hm
        rcases Finset.mem_map.mp hm with ⟨j, hj, hij⟩; rwa [← embCur.injective hij])
    rw [hact_next_eq, hB_eq, hact_K]
  exact ⟨u_old, w_old, hu_old_ext, hw_old_ext, hw_old_α, hu_old_α, hu'_seg, hedge_cur, by rwa [hact_B]⟩

/-- Concatenate two finite-indexed vectors into `Fin (k + s) → α`. -/
def stackVec {k s : ℕ} {α : Type*} (u : Fin k → α) (v : Fin s → α) : Fin (k + s) → α :=
  fun i => if h : i.1 < k then u ⟨i.1, h⟩ else v ⟨i.1 - k, by omega⟩

/-- Vertically stack `k` rows above `s` rows into a `(k + s) × d` rational matrix. -/
def stackMat {k s d : ℕ} (A : Matrix (Fin k) (Fin d) ℚ)
    (B : Matrix (Fin s) (Fin d) ℚ) : Matrix (Fin (k + s)) (Fin d) ℚ :=
  Matrix.of (stackVec (fun i => A i) (fun j => B j))

/-- Left slice of `stackVec`. -/
theorem stackVec_left {k s : ℕ} {α : Type*} (u : Fin k → α) (v : Fin s → α)
    {i : Fin (k + s)} (hi : i.1 < k) : stackVec u v i = u ⟨i.1, hi⟩ := by
  dsimp only [stackVec]; split_ifs; rfl

/-- Right slice of `stackVec`. -/
theorem stackVec_right {k s : ℕ} {α : Type*} (u : Fin k → α) (v : Fin s → α)
    {i : Fin (k + s)} (hi : ¬ i.1 < k) : stackVec u v i = v ⟨i.1 - k, by omega⟩ := by
  dsimp only [stackVec]; split_ifs; rfl

/-- Left slice of `stackMat`. -/
theorem stackMat_left {k s d : ℕ} (A : Matrix (Fin k) (Fin d) ℚ) (B : Matrix (Fin s) (Fin d) ℚ)
    {i : Fin (k + s)} (hi : i.1 < k) : stackMat A B i = A ⟨i.1, hi⟩ :=
  stackVec_left (fun i => A i) (fun j => B j) hi

/-- Right slice of `stackMat`. -/
theorem stackMat_right {k s d : ℕ} (A : Matrix (Fin k) (Fin d) ℚ) (B : Matrix (Fin s) (Fin d) ℚ)
    {i : Fin (k + s)} (hi : ¬ i.1 < k) : stackMat A B i = B ⟨i.1 - k, by omega⟩ :=
  stackVec_right (fun i => A i) (fun j => B j) hi

/-- `stackVec` appended with a `Fin (s + 1)` suffix agrees with `Fin.snoc`. -/
theorem stackVec_snoc {k s r : ℕ} {α : Type*} (hs1 : s + 1 ≤ r) (u : Fin k → α) (v : Fin r → α) :
    stackVec u (fun j : Fin (s + 1) => v ⟨j.1, by omega⟩) =
      Fin.snoc (stackVec u (fun j : Fin s => v ⟨j.1, by omega⟩)) (v ⟨s, hs1⟩) :=
  funext (Fin.lastCases
    (by
      rw [stackVec_right _ _ (show ¬ (Fin.last (k + s)).1 < k by simp), Fin.snoc_last]
      congr 1; ext; simp)
    (fun i => by
      rw [Fin.snoc_castSucc]
      by_cases hi : i.1 < k
      · exact (stackVec_left _ _ (show i.castSucc.1 < k from hi)).trans (stackVec_left _ _ hi).symm
      · exact (stackVec_right u (fun j : Fin (s + 1) => v ⟨j.1, by omega⟩)
            (show ¬ i.castSucc.1 < k from hi)).trans
          (stackVec_right u (fun j : Fin s => v ⟨j.1, by omega⟩) hi).symm))

/-- `stackMat` appended with one more row agrees with `Matrix.of (Fin.snoc ...)`. -/
theorem stackMat_snoc {k s r d : ℕ} (hs1 : s + 1 ≤ r) (A : Matrix (Fin k) (Fin d) ℚ) (B : Matrix (Fin r) (Fin d) ℚ) :
    stackMat A (Matrix.of fun j : Fin (s + 1) => B ⟨j.1, by omega⟩) =
      Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ)
        (stackMat A (Matrix.of fun j : Fin s => B ⟨j.1, by omega⟩)) (B ⟨s, hs1⟩)) := by
  ext i c; exact congrFun (congrFun (stackVec_snoc hs1 (fun t => A t) (fun j => B j)) i) c

/-- Batch of cutting halfspaces `(rows, rhss)` with pairwise disjoint cuts over
`polyhedron A_cur b_cur`: no `x ∈ polyhedron A_cur b_cur` satisfies both `rhss j₁ ≤ rows j₁ ⬝ᵥ x`
and `rhss j₂ ≤ rows j₂ ⬝ᵥ x` for distinct `j₁ ≠ j₂`. -/
def PairwiseDisjointFacets {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ) (b_cur : Fin k → ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) (rhss : Fin r → ℚ) : Prop :=
  ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → ∀ x ∈ polyhedron A_cur b_cur,
    ¬ (rhss j₁ ≤ rows j₁ ⬝ᵥ x ∧ rhss j₂ ≤ rows j₂ ⬝ᵥ x)

-- `batchMat` stacks `A_cur` above the first `s` rows of `rows`.
private def batchMat {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) (s : ℕ) (_hs : s ≤ r) : Matrix (Fin (k + s)) (Fin d) ℚ :=
  stackMat A_cur (Matrix.of fun j : Fin s => rows ⟨j.1, by omega⟩)

-- `batchVec` stacks `u` above the first `s` entries of `v`.
private def batchVec {k r : ℕ} (u : Fin k → ℚ) (v : Fin r → ℚ) (s : ℕ) (_hs : s ≤ r) : Fin (k + s) → ℚ :=
  stackVec u (fun j : Fin s => v ⟨j.1, by omega⟩)

private theorem batchVec_left {k r : ℕ} (u : Fin k → ℚ) (v : Fin r → ℚ) {s : ℕ} (hs : s ≤ r)
    {i : Fin (k + s)} (hi : i.1 < k) : batchVec u v s hs i = u ⟨i.1, hi⟩ :=
  stackVec_left u _ hi

private theorem batchVec_right {k r : ℕ} (u : Fin k → ℚ) (v : Fin r → ℚ) {s : ℕ} (hs : s ≤ r)
    {i : Fin (k + s)} (hi : ¬ i.1 < k) : batchVec u v s hs i = v ⟨i.1 - k, by omega⟩ :=
  stackVec_right u _ hi

private theorem batchMat_left {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) {s : ℕ} (hs : s ≤ r) {i : Fin (k + s)} (hi : i.1 < k) :
    batchMat A_cur rows s hs i = A_cur ⟨i.1, hi⟩ :=
  stackMat_left A_cur _ hi

private theorem batchMat_right {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) {s : ℕ} (hs : s ≤ r) {i : Fin (k + s)} (hi : ¬ i.1 < k) :
    batchMat A_cur rows s hs i = rows ⟨i.1 - k, by omega⟩ :=
  stackMat_right A_cur _ hi

private theorem batchVec_zero {k r : ℕ} (u : Fin k → ℚ) (v : Fin r → ℚ) (hs0 : 0 ≤ r) : batchVec u v 0 hs0 = u :=
  funext fun i => batchVec_left u v hs0 i.2

private theorem batchMat_zero {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) (hs0 : 0 ≤ r) : batchMat A_cur rows 0 hs0 = A_cur :=
  Matrix.ext fun i c => congrFun (batchMat_left A_cur rows hs0 i.2) c

private theorem batchVec_snoc {k r : ℕ} {s : ℕ} (hs1 : s + 1 ≤ r) (u : Fin k → ℚ) (v : Fin r → ℚ) :
    batchVec u v (s + 1) hs1 = Fin.snoc (batchVec u v s (by omega)) (v ⟨s, hs1⟩) :=
  stackVec_snoc hs1 u v

private theorem batchMat_snoc {k r d : ℕ} {s : ℕ} (hs1 : s + 1 ≤ r)
    (A_cur : Matrix (Fin k) (Fin d) ℚ) (rows : Matrix (Fin r) (Fin d) ℚ) :
    batchMat A_cur rows (s + 1) hs1 =
      Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (batchMat A_cur rows s (by omega))
        (rows ⟨s, hs1⟩)) :=
  stackMat_snoc hs1 A_cur rows

private theorem batchVec_full {k r : ℕ} (u : Fin k → ℚ) (v : Fin r → ℚ) : batchVec u v r le_rfl = stackVec u v := by
  ext i; by_cases hik : i.1 < k
  · exact (batchVec_left u v le_rfl hik).trans (stackVec_left u v hik).symm
  · exact (batchVec_right u v le_rfl hik).trans (stackVec_right u v hik).symm

private theorem batchMat_full {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) : batchMat A_cur rows r le_rfl = stackMat A_cur rows := by
  ext i c; by_cases hik : i.1 < k
  · exact congrFun ((batchMat_left A_cur rows le_rfl hik).trans (stackMat_left A_cur rows hik).symm) c
  · exact congrFun ((batchMat_right A_cur rows le_rfl hik).trans (stackMat_right A_cur rows hik).symm) c

-- Structural core of `batch_rock_extension` taking opaque `a_batch` and pre-checked `hball_lt`.
private theorem batch_rock_extension_core {k r d : ℕ} (A_cur : Matrix (Fin k) (Fin d) ℚ) (a_cur b_cur : Fin k → ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) (a_batch rhss : Fin r → ℚ) (o : Fin d → ℚ) (μ' : ℚ) (L : ℕ) (hμ'_pos : 0 < μ')
    (hbnd_cur : IsBoundedPoly (rockPolyhedron A_cur a_cur b_cur))
    (hsimp_cur : IsSimpleHSystem (rockMatrix A_cur a_cur) (rockRhs b_cur))
    (htop_cur : Fin.snoc o 1 ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ)
    (hz_lt_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1)
    (hconc_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ,
      v (Fin.last d) ≠ 0 → v ∈ sqBall μ' (Fin.snoc o 1))
    (hwalk_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A_cur a_cur b_cur) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ L)
    (hnd_all : ∀ (s : ℕ) (hs : s ≤ r), IsNonDegenerateSystem (batchMat A_cur rows s hs) (batchVec b_cur rhss s hs))
    (hdisj : PairwiseDisjointFacets A_cur b_cur rows rhss)
    (hball_lt : ∀ j : Fin r, sqBall μ' (Fin.snoc o 1) ⊆ halfspaceLt (Fin.snoc (rows j) (a_batch j)) (rhss j)) :
    let Q_fin := rockPolyhedron (stackMat A_cur rows) (stackVec a_cur a_batch) (stackVec b_cur rhss)
    let V0 : Set (Fin (d + 1) → ℚ) := {w | w ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ ∧ w (Fin.last d) ≠ 0}
    IsBoundedPoly Q_fin ∧ IsSimpleHSystem (rockMatrix (stackMat A_cur rows) (stackVec a_cur a_batch))
      (rockRhs (stackVec b_cur rhss)) ∧
    Fin.snoc o 1 ∈ Q_fin.extremePoints ℚ ∧ (∀ v ∈ Q_fin.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
    (∀ w ∈ V0, w ∈ Q_fin.extremePoints ℚ ∧
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_fin w (Fin.snoc o 1) p ∧ p.length - 1 ≤ L) ∧
    (∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      v ∈ V0 ∨ ∃ (j : Fin r) (u_x : Fin d → ℚ) (w0 : Fin (d + 1) → ℚ),
        u_x ∈ (polyhedron (batchMat A_cur rows j.1 (by omega))
          (batchVec b_cur rhss j.1 (by omega))).extremePoints ℚ ∧
        rhss j < rows j ⬝ᵥ u_x ∧ w0 ∈ V0 ∧ v ∈ openSegment ℚ (Fin.snoc u_x 0) w0 ∧
        Fin.snoc (rows j) (a_batch j) ⬝ᵥ v = rhss j ∧ PolyEdge Q_fin v w0 ∧ v (Fin.last d) < w0 (Fin.last d)) := by
  classical
  intro Q_fin V0; let Q_cur := rockPolyhedron A_cur a_cur b_cur
  let α : Fin r → (Fin (d + 1) → ℚ) := fun j => Fin.snoc (rows j) (a_batch j)
  have hstep : ∀ (s : ℕ) (hs : s ≤ r),
      let Q_s := rockPolyhedron (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs) (batchVec b_cur rhss s hs)
      IsBoundedPoly Q_s ∧ IsSimpleHSystem (rockMatrix (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs))
        (rockRhs (batchVec b_cur rhss s hs)) ∧
      Fin.snoc o 1 ∈ Q_s.extremePoints ℚ ∧ Q_s ⊆ Q_cur ∧
      (∀ v ∈ Q_s.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
      (∀ w ∈ V0, w ∈ Q_s.extremePoints ℚ ∧
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_s w (Fin.snoc o 1) p ∧ p.length - 1 ≤ L) ∧
      (∀ v ∈ Q_s.extremePoints ℚ, v (Fin.last d) ≠ 0 →
        v ∈ V0 ∨ ∃ (j : Fin s) (u_x : Fin d → ℚ) (w0 : Fin (d + 1) → ℚ),
          u_x ∈ (polyhedron (batchMat A_cur rows j.1 (by omega))
            (batchVec b_cur rhss j.1 (by omega))).extremePoints ℚ ∧
          rhss ⟨j.1, by omega⟩ < rows ⟨j.1, by omega⟩ ⬝ᵥ u_x ∧ w0 ∈ V0 ∧
          v ∈ openSegment ℚ (Fin.snoc u_x 0) w0 ∧
          α ⟨j.1, by omega⟩ ⬝ᵥ v = rhss ⟨j.1, by omega⟩ ∧
          PolyEdge Q_s v w0 ∧ v (Fin.last d) < w0 (Fin.last d)) := by
    intro s; induction s with
    | zero =>
      intro hs0; rw [batchMat_zero, batchVec_zero, batchVec_zero]
      exact ⟨hbnd_cur, hsimp_cur, htop_cur, Set.Subset.rfl, hz_lt_cur,
        fun w hw => ⟨hw.1, hwalk_cur w hw.1 hw.2⟩, fun v hv hzn => Or.inl ⟨hv, hzn⟩⟩
    | succ s ih =>
      intro hs1; have hs : s ≤ r := by omega
      obtain ⟨hbnd_s, hsimp_s, htop_s, hQ_sub_s, hz_s, hV0_s, hshape_s⟩ := ih hs
      let row := rows ⟨s, hs1⟩; let rhs := rhss ⟨s, hs1⟩; let a_new := a_batch ⟨s, hs1⟩
      let α_s : Fin (d + 1) → ℚ := α ⟨s, hs1⟩
      let Q_s := rockPolyhedron (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs) (batchVec b_cur rhss s hs)
      let Q_next := rockPolyhedron (batchMat A_cur rows (s + 1) hs1)
        (batchVec a_cur a_batch (s + 1) hs1) (batchVec b_cur rhss (s + 1) hs1)
      have hA_eq := batchMat_snoc hs1 A_cur rows; have ha_eq := batchVec_snoc hs1 a_cur a_batch
      have hb_eq := batchVec_snoc hs1 b_cur rhss
      have hQ_rw : Q_next = rockPolyhedron
          (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (batchMat A_cur rows s hs) row))
          (Fin.snoc (batchVec a_cur a_batch s hs) a_new) (Fin.snoc (batchVec b_cur rhss s hs) rhs) := by
        dsimp only [Q_next]; rw [hA_eq, ha_eq, hb_eq]
      obtain ⟨hrow_emb, hrhs_emb, hrow_new, hrhs_new, _, hQ_mem_raw⟩ :=
        rock_snoc_rows (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs) (batchVec b_cur rhss s hs) row a_new rhs
      have hQ_mem : ∀ v, v ∈ Q_next ↔ v ∈ Q_s ∧ α_s ⬝ᵥ v ≤ rhs := fun v => by rw [hQ_rw]; exact hQ_mem_raw v
      have hQ_sub : Q_next ⊆ Q_s := fun v hv => (hQ_mem v).mp hv |>.1
      have hQ_sub_cur : Q_next ⊆ Q_cur := Set.Subset.trans hQ_sub hQ_sub_s
      have hbnd_next : IsBoundedPoly Q_next := by rcases hbnd_s with ⟨R, hR⟩; exact ⟨R, fun v hv => hR v (hQ_sub hv)⟩
      have hconc_lt_k : ∀ (j : Fin r), s ≤ j.1 →
          ∀ v ∈ Q_s.extremePoints ℚ, v (Fin.last d) ≠ 0 → α j ⬝ᵥ v < rhss j := fun j hj v hv hzn => by
        rcases hshape_s v hv hzn with hv0 | ⟨j', u_x, w0, hu_x_ext, hcut_j', hw0_V0, hv_seg, _, _, _⟩
        · exact hball_lt j (hconc_cur v hv0.1 hv0.2)
        · have hj_ne : (⟨j'.1, by omega⟩ : Fin r) ≠ j := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          have hu_x_P : u_x ∈ polyhedron A_cur b_cur := fun i => by
            have hm := hu_x_ext.1 ⟨i.1, by omega⟩
            change batchMat A_cur rows j'.1 (by omega) ⟨i.1, by omega⟩ ⬝ᵥ u_x ≤
              batchVec b_cur rhss j'.1 (by omega) ⟨i.1, by omega⟩ at hm
            rwa [batchMat_left A_cur rows _ i.2, batchVec_left b_cur rhss _ i.2] at hm
          have hux_lt : α j ⬝ᵥ Fin.snoc u_x 0 < rhss j := by
            by_contra hge; push Not at hge; exact hdisj ⟨j'.1, by omega⟩ j hj_ne u_x hu_x_P
              ⟨le_of_lt hcut_j', by simpa [α, dotProduct_snoc] using hge⟩
          have hw0_lt : α j ⬝ᵥ w0 < rhss j := hball_lt j (hconc_cur w0 hw0_V0.1 hw0_V0.2)
          rcases hv_seg with ⟨c1, c2, hc1, hc2, hsum, rfl⟩
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          nlinarith [show c1 * rhss j + c2 * rhss j = rhss j by rw [← add_mul, hsum, one_mul]]
      have hconc_lt : ∀ w ∈ Q_s.extremePoints ℚ, w (Fin.last d) ≠ 0 → α_s ⬝ᵥ w < rhs := hconc_lt_k ⟨s, hs1⟩ le_rfl
      have htop_next : Fin.snoc o 1 ∈ Q_next.extremePoints ℚ :=
        ⟨(hQ_mem _).mpr ⟨htop_s.1, le_of_lt (hball_lt ⟨s, hs1⟩ (mem_sqBall_self hμ'_pos (Fin.snoc o 1)))⟩,
          fun p₁ hp₁ p₂ hp₂ hm => htop_s.2 (hQ_sub hp₁) (hQ_sub hp₂) hm⟩
      have hV0_next : ∀ w ∈ V0, w ∈ Q_next.extremePoints ℚ ∧
          ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_next w (Fin.snoc o 1) p ∧ p.length - 1 ≤ L := by
        intro w hw; obtain ⟨hw_s, p, hp, hlen⟩ := hV0_s w hw
        have hw_next : w ∈ Q_next.extremePoints ℚ :=
          ⟨(hQ_mem _).mpr ⟨hw_s.1, le_of_lt (hball_lt ⟨s, hs1⟩ (hconc_cur w hw.1 hw.2))⟩,
            fun p₁ hp₁ p₂ hp₂ hm => hw_s.2 (hQ_sub hp₁) (hQ_sub hp₂) hm⟩
        have hch : ∀ {l : List (Fin (d + 1) → ℚ)} {u : Fin (d + 1) → ℚ}, u ∈ Q_s.extremePoints ℚ →
            l.IsChain (fun a b => PolyEdge Q_s a b ∧ a (Fin.last d) < b (Fin.last d)) →
            l.head? = some u → ∀ v ∈ l, v ∈ Q_s.extremePoints ℚ ∧ u (Fin.last d) ≤ v (Fin.last d) := by
          intro l; induction l with
          | nil => intro _ _ _ h; simp at h
          | cons x xs ihl =>
            intro u hu hch hh v hv; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            cases xs with
            | nil => simp only [List.mem_singleton] at hv; rw [hv]; exact ⟨hu, le_refl _⟩
            | cons y ys =>
              rcases List.isChain_cons_cons.mp hch with ⟨⟨hedge, hlt_z⟩, htl_ch⟩
              rcases List.mem_cons.mp hv with rfl | hv_tl
              · exact ⟨hu, le_refl _⟩
              · have hnxt := ihl hedge.2.1 htl_ch rfl v hv_tl; exact ⟨hnxt.1, le_trans hlt_z.le hnxt.2⟩
        have hw_pos : 0 < w (Fin.last d) :=
          lt_of_le_of_ne (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last w ▸ hw_s.1)).2 (Ne.symm hw.2)
        have hmem_next : ∀ v ∈ p, v ∈ Q_next := fun v hv_p => by
          obtain ⟨hv_ext, hv_z⟩ := hch hw_s hp.2.2.2 hp.2.1 v hv_p
          exact (hQ_mem v).mpr ⟨hv_ext.1, le_of_lt (hconc_lt v hv_ext (by linarith))⟩
        exact ⟨hw_next, p, polyEdge_zWalk_mono
          (convex_polyhedron (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
            (rockRhs (batchVec b_cur rhss (s + 1) hs1)))
          hQ_sub hp hmem_next, hlen⟩
      let embCur : Fin (k + s) ↪ Fin (k + s + 1) := Fin.castSuccEmb
      let embNext : Fin (k + s) ↪ Fin (k + s + 2) := embCur.trans Fin.castSuccEmb
      have hzpos_next : ∀ v ∈ Q_next.extremePoints ℚ, v (Fin.last d) ≠ 0 →
          (v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
          IsBasis (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
            (activeSet (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
              (rockRhs (batchVec b_cur rhss (s + 1) hs1)) v) ∧
          (v ∈ V0 ∨ ∃ (j : Fin (s + 1)) (u_x : Fin d → ℚ) (w0 : Fin (d + 1) → ℚ),
            u_x ∈ (polyhedron (batchMat A_cur rows j.1 (by omega))
              (batchVec b_cur rhss j.1 (by omega))).extremePoints ℚ ∧
            rhss ⟨j.1, by omega⟩ < rows ⟨j.1, by omega⟩ ⬝ᵥ u_x ∧ w0 ∈ V0 ∧
            v ∈ openSegment ℚ (Fin.snoc u_x 0) w0 ∧
            α ⟨j.1, by omega⟩ ⬝ᵥ v = rhss ⟨j.1, by omega⟩ ∧
            PolyEdge Q_next v w0 ∧ v (Fin.last d) < w0 (Fin.last d)) := by
        intro v hv hzn
        have hv_zpos : 0 < v (Fin.last d) :=
          lt_of_le_of_ne (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv.1)).2 (Ne.symm hzn)
        rcases lt_or_eq_of_le ((hQ_mem v).mp hv.1).2 with hα_lt | hα_eq
        · have hv_s := rockRow_strict_extremePoint
            (convex_polyhedron (rockMatrix (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs))
              (rockRhs (batchVec b_cur rhss s hs)))
            hQ_sub hQ_mem hv hα_lt
          have hact_next_eq :
              activeSet (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
                (rockRhs (batchVec b_cur rhss (s + 1) hs1)) v =
                (Finset.univ.filter fun i : Fin (k + s) =>
                  rockMatrix (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs) (embCur i) ⬝ᵥ v =
                    rockRhs (batchVec b_cur rhss s hs) (embCur i)).map embNext := by
            rw [hA_eq, ha_eq, hb_eq, activeSet_rockMatrix_zpos hv_zpos]
            refine Finset.Subset.antisymm (fun r hr => ?_) (fun r hr => ?_)
            · rcases Finset.mem_map.mp hr with ⟨i1, hi1, rfl⟩
              refine Fin.lastCases
                (fun hlast => by
                  change rockMatrix (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ)
                      (batchMat A_cur rows s hs) row))
                    (Fin.snoc (batchVec a_cur a_batch s hs) a_new) (Fin.last (k + s)).castSucc ⬝ᵥ v =
                    rockRhs (Fin.snoc (batchVec b_cur rhss s hs) rhs) (Fin.last (k + s)).castSucc at hlast
                  rw [hrow_new, hrhs_new] at hlast; linarith)
                (fun i hi => Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
                i1 (Finset.mem_filter.mp hi1).2
              change rockMatrix (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (batchMat A_cur rows s hs) row))
                (Fin.snoc (batchVec a_cur a_batch s hs) a_new) (embNext i) ⬝ᵥ v =
                rockRhs (Fin.snoc (batchVec b_cur rhss s hs) rhs) (embNext i) at hi
              rwa [hrow_emb i, hrhs_emb i] at hi
            · rcases Finset.mem_map.mp hr with ⟨j, hj, rfl⟩
              refine Finset.mem_map.mpr ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              change rockMatrix (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (batchMat A_cur rows s hs) row))
                (Fin.snoc (batchVec a_cur a_batch s hs) a_new) (embNext j) ⬝ᵥ v =
                rockRhs (Fin.snoc (batchVec b_cur rhss s hs) rhs) (embNext j)
              rw [hrow_emb j, hrhs_emb j]; exact (Finset.mem_filter.mp hj).2
          have hrow_emb' : ∀ i : Fin (k + s),
              rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1) (embNext i) =
                rockMatrix (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs) (embCur i) := fun i => by
            rw [hA_eq, ha_eq]; exact hrow_emb i
          have hbasis_s := hsimp_s v hv_s; rw [activeSet_rockMatrix_zpos hv_zpos] at hbasis_s
          refine ⟨hz_s v hv_s, by rw [hact_next_eq]; exact ⟨by
            rw [Finset.card_map]; exact (Finset.card_map embCur).symm.trans hbasis_s.1,
            linearIndependent_map_of_eq embCur embNext hrow_emb' hbasis_s.2⟩, ?_⟩
          rcases hshape_s v hv_s hzn with hv0 | ⟨j', u_x, w0, hu_x_ext, hcut_j', hw0_V0, hv_seg, hv_αeq, hedge_s, hlt_z⟩
          · exact Or.inl hv0
          · have hw0_next := (hV0_next w0 hw0_V0).1.1
            have hedge_next := polyEdge_mono
              (convex_polyhedron (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
                (rockRhs (batchVec b_cur rhss (s + 1) hs1)))
              hQ_sub hedge_s hv.1 hw0_next
            exact Or.inr ⟨⟨j'.1, by omega⟩, u_x, w0, hu_x_ext, hcut_j', hw0_V0, hv_seg, hv_αeq, hedge_next, hlt_z⟩
        · have hv_rw : v ∈ (rockPolyhedron
              (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (batchMat A_cur rows s hs) row))
              (Fin.snoc (batchVec a_cur a_batch s hs) a_new)
              (Fin.snoc (batchVec b_cur rhss s hs) rhs)).extremePoints ℚ := by rwa [← hQ_rw]
          obtain ⟨u_old, w_old, hu_old_ext, hw_old_ext, hw_old_α, hu_old_α, hv_seg, hedge_cur, hbasis_v⟩ :=
            rockRow_boundary_split (batchMat A_cur rows s hs) (batchVec a_cur a_batch s hs)
              (batchVec b_cur rhss s hs) row a_new rhs hbnd_s hsimp_s hconc_lt hv_rw hv_zpos hα_eq
          have hbasis_v' : IsBasis
              (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
              (activeSet (rockMatrix (batchMat A_cur rows (s + 1) hs1) (batchVec a_cur a_batch (s + 1) hs1))
                (rockRhs (batchVec b_cur rhss (s + 1) hs1)) v) := by
            rwa [hA_eq, ha_eq, hb_eq]
          have hu_old_z0 : u_old (Fin.last d) = 0 := by
            by_contra hne; exact absurd hu_old_α (not_lt.mpr (le_of_lt (hconc_lt u_old hu_old_ext hne)))
          have hw_old_zne : w_old (Fin.last d) ≠ 0 := fun hw0 => by
            rcases hv_seg with ⟨c1, c2, _, _, _, hcomb⟩; have hz := congrFun hcomb (Fin.last d)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_old_z0, hw0, mul_zero, add_zero] at hz; linarith
          have hw_old_V0 : w_old ∈ V0 := by
            by_contra hnotV0
            rcases hshape_s w_old hw_old_ext hw_old_zne with hw0V0 |
                ⟨j', u_x', w0', hu_x'_ext, hcut', hw0'_V0, hw_seg, _, _, hw_zlt⟩
            · exact hnotV0 hw0V0
            · have hu_old_P : Fin.init u_old ∈ polyhedron A_cur b_cur := fun i => by
                have hmem := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last u_old ▸ hu_old_ext.1)).1 ⟨i.1, by omega⟩
                rw [batchMat_left A_cur rows hs i.2, batchVec_left a_cur a_batch hs i.2,
                  batchVec_left b_cur rhss hs i.2, hu_old_z0, mul_zero, add_zero] at hmem
                exact hmem
              have hu_x'_P : u_x' ∈ polyhedron A_cur b_cur := fun i => by
                have hm := hu_x'_ext.1 ⟨i.1, by omega⟩
                change batchMat A_cur rows j'.1 (by omega) ⟨i.1, by omega⟩ ⬝ᵥ u_x' ≤
                  batchVec b_cur rhss j'.1 (by omega) ⟨i.1, by omega⟩ at hm
                rwa [batchMat_left A_cur rows _ i.2, batchVec_left b_cur rhss _ i.2] at hm
              have hu_old_j' : rows ⟨j'.1, by omega⟩ ⬝ᵥ Fin.init u_old ≤ rhss ⟨j'.1, by omega⟩ := by
                have hmem := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last u_old ▸ hu_old_ext.1)).1
                  ⟨k + j'.1, by omega⟩
                have hA_i : batchMat A_cur rows s hs ⟨k + j'.1, by omega⟩ = rows ⟨j'.1, by omega⟩ := by
                  rw [batchMat_right A_cur rows hs (show ¬ (⟨k + j'.1, by omega⟩ : Fin (k + s)).1 < k by simp)]
                  congr 2; simp
                have hb_i : batchVec b_cur rhss s hs ⟨k + j'.1, by omega⟩ = rhss ⟨j'.1, by omega⟩ := by
                  rw [batchVec_right b_cur rhss hs (show ¬ (⟨k + j'.1, by omega⟩ : Fin (k + s)).1 < k by simp)]
                  congr 1; ext; simp
                rw [hA_i, hb_i, hu_old_z0, mul_zero, add_zero] at hmem; exact hmem
              have hu_old_s : rhs < row ⬝ᵥ Fin.init u_old := by
                have hdot : α_s ⬝ᵥ u_old = row ⬝ᵥ Fin.init u_old := by
                  dsimp only [α_s, α, row]
                  conv_lhs => rw [← snoc_init_last u_old, hu_old_z0]
                  rw [dotProduct_snoc, mul_zero, add_zero]
                linarith
              rcases eq_or_lt_of_le hu_old_j' with heq | hlt
              · exact hdisj ⟨j'.1, by omega⟩ ⟨s, hs1⟩
                  (fun h => by have := congrArg Fin.val h; simp at this; omega)
                  (Fin.init u_old) hu_old_P ⟨le_of_eq heq.symm, le_of_lt hu_old_s⟩
              · let u' : Fin (d + 1) → ℚ := Fin.snoc u_x' 0
                let denom : ℚ := rows ⟨j'.1, by omega⟩ ⬝ᵥ u_x' - rows ⟨j'.1, by omega⟩ ⬝ᵥ Fin.init u_old
                have hdenom : 0 < denom := by linarith
                let t : ℚ := (rhss ⟨j'.1, by omega⟩ - rows ⟨j'.1, by omega⟩ ⬝ᵥ Fin.init u_old) / denom
                have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) hdenom
                have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
                let p : Fin (d + 1) → ℚ := (1 - t) • u_old + t • u'
                have hpz : p (Fin.last d) = 0 := by simp [p, hu_old_z0, u']
                have hp_init : Fin.init p = (1 - t) • Fin.init u_old + t • u_x' := by ext c; simp [p, u', Fin.init]
                have hp_Qs : p ∈ Q_s := by
                  rw [← snoc_init_last p, mem_rockPolyhedron_snoc_iff]; refine ⟨fun i => ?_, by rw [hpz]⟩
                  rw [hpz, mul_zero, add_zero, hp_init, dotProduct_add, dotProduct_smul, dotProduct_smul,
                    smul_eq_mul, smul_eq_mul]
                  by_cases hik : i.1 < k
                  · rw [batchMat_left A_cur rows hs hik, batchVec_left b_cur rhss hs hik]
                    have h1 : A_cur ⟨i.1, hik⟩ ⬝ᵥ Fin.init u_old ≤ b_cur ⟨i.1, hik⟩ := hu_old_P ⟨i.1, hik⟩
                    have h2 : A_cur ⟨i.1, hik⟩ ⬝ᵥ u_x' ≤ b_cur ⟨i.1, hik⟩ := hu_x'_P ⟨i.1, hik⟩; nlinarith
                  · let q : Fin s := ⟨i.1 - k, by omega⟩
                    have hA_q : batchMat A_cur rows s hs i = rows ⟨q.1, by omega⟩ := by
                      rw [batchMat_right A_cur rows hs hik]
                    have hb_q : batchVec b_cur rhss s hs i = rhss ⟨q.1, by omega⟩ := by
                      rw [batchVec_right b_cur rhss hs hik]
                    rw [hA_q, hb_q]
                    by_cases hqj : q.1 = j'.1
                    · have hr1 : rows ⟨q.1, by omega⟩ = rows ⟨j'.1, by omega⟩ := by congr 1; ext; exact hqj
                      have hr2 : rhss ⟨q.1, by omega⟩ = rhss ⟨j'.1, by omega⟩ := by congr 1; ext; exact hqj
                      rw [hr1, hr2]
                      have hlin : (1 - t) * (rows ⟨j'.1, by omega⟩ ⬝ᵥ Fin.init u_old) +
                          t * (rows ⟨j'.1, by omega⟩ ⬝ᵥ u_x') = rhss ⟨j'.1, by omega⟩ := by
                        have hd0 : rows ⟨j'.1, by omega⟩ ⬝ᵥ u_x' - rows ⟨j'.1, by omega⟩ ⬝ᵥ Fin.init u_old ≠ 0 :=
                          ne_of_gt hdenom
                        dsimp only [t, denom]; field_simp [hd0]; ring
                      exact le_of_eq hlin
                    · have h1 : rows ⟨q.1, by omega⟩ ⬝ᵥ Fin.init u_old ≤ rhss ⟨q.1, by omega⟩ := by
                        have hmem := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last u_old ▸ hu_old_ext.1)).1 i
                        rw [hA_q, hb_q, hu_old_z0, mul_zero, add_zero] at hmem; exact hmem
                      have h2 : rows ⟨q.1, by omega⟩ ⬝ᵥ u_x' ≤ rhss ⟨q.1, by omega⟩ := by
                        by_contra hbad; push Not at hbad; exact hdisj ⟨j'.1, by omega⟩ ⟨q.1, by omega⟩
                          (fun h => hqj (congrArg Fin.val h).symm) u_x' hu_x'_P ⟨le_of_lt hcut', le_of_lt hbad⟩
                      nlinarith
                rcases hedge_cur.2.2.2 with ⟨c, γ, hc_le, hface⟩
                have hc_u : c ⬝ᵥ u_old = γ := by
                  have := (Set.ext_iff.mp hface u_old).mpr (left_mem_segment ℚ u_old w_old); exact this.2
                have hc_w : c ⬝ᵥ w_old = γ := by
                  have := (Set.ext_iff.mp hface w_old).mpr (right_mem_segment ℚ u_old w_old); exact this.2
                have hw0'_Qs : w0' ∈ Q_s := (hV0_s w0' hw0'_V0).1.1
                have hc_w0' : c ⬝ᵥ w0' < γ := by
                  refine lt_of_le_of_ne (hc_le w0' hw0'_Qs) (fun heq => ?_)
                  have hseg : w0' ∈ segment ℚ u_old w_old := (Set.ext_iff.mp hface w0').mp ⟨hw0'_Qs, heq⟩
                  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩; have hz := congrFun hcomb (Fin.last d)
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_old_z0, mul_zero, zero_add] at hz
                  have hw_nn : 0 ≤ w_old (Fin.last d) :=
                    (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last w_old ▸ hw_old_ext.1)).2
                  nlinarith
                have hc_u' : γ < c ⬝ᵥ u' := by
                  rcases hw_seg with ⟨c1, c2, hc1, hc2, hsum, hcomb⟩
                  have hdot : c ⬝ᵥ w_old = c1 * (c ⬝ᵥ u') + c2 * (c ⬝ᵥ w0') := by
                    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
                  by_contra hle; push Not at hle
                  have h1 : c1 * (c ⬝ᵥ u') ≤ c1 * γ := mul_le_mul_of_nonneg_left hle hc1.le
                  have h2 : c2 * (c ⬝ᵥ w0') < c2 * γ := mul_lt_mul_of_pos_left hc_w0' hc2
                  have h3 : c1 * γ + c2 * γ = γ := (by rw [← add_mul, hsum, one_mul]); linarith
                have hc_p : γ < c ⬝ᵥ p := by
                  have hdot : c ⬝ᵥ p = (1 - t) * (c ⬝ᵥ u_old) + t * (c ⬝ᵥ u') := by
                    simp only [p, dotProduct_add, dotProduct_smul, smul_eq_mul]
                  nlinarith
                exact absurd (hc_le p hp_Qs) (not_le.mpr hc_p)
          have hlt_z_vw : v (Fin.last d) < w_old (Fin.last d) := by
            have hw_zpos : 0 < w_old (Fin.last d) :=
              lt_of_le_of_ne (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last w_old ▸ hw_old_ext.1)).2
                (Ne.symm hw_old_zne)
            rcases hv_seg with ⟨c1, c2, hc1, _, hcs, hcomb⟩; have hz := congrFun hcomb (Fin.last d)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_old_z0, mul_zero, zero_add] at hz
            rw [← hz]; nlinarith
          have hz_lt1_v : v ≠ Fin.snoc o 1 → v (Fin.last d) < 1 := fun _ => by
            have hw_le1 : w_old (Fin.last d) ≤ 1 := if hwt : w_old = Fin.snoc o 1 then by rw [hwt]; simp
              else le_of_lt (hz_lt_cur w_old hw_old_V0.1 hwt)
            linarith
          let u_x := Fin.init u_old; have hu_old_eq : u_old = Fin.snoc u_x 0 := (by rw [← hu_old_z0, snoc_init_last])
          have hu_x_ext : u_x ∈ (polyhedron (batchMat A_cur rows s hs) (batchVec b_cur rhss s hs)).extremePoints ℚ :=
            extremePoints_z0_init (hu_old_eq ▸ hu_old_ext)
          have hux_cut : rhss ⟨s, hs1⟩ < rows ⟨s, hs1⟩ ⬝ᵥ u_x := by
            have h1 : α ⟨s, hs1⟩ ⬝ᵥ Fin.snoc u_x 0 = rows ⟨s, hs1⟩ ⬝ᵥ u_x := by simp [α, dotProduct_snoc]
            rw [← h1, ← hu_old_eq]; exact hu_old_α
          have hedge_next_raw := polyEdge_restrict_cut
            (convex_polyhedron (rockMatrix (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ)
                (batchMat A_cur rows s hs) row)) (Fin.snoc (batchVec a_cur a_batch s hs) a_new))
              (rockRhs (Fin.snoc (batchVec b_cur rhss s hs) rhs)))
            (by dsimp only [Q_next, rockPolyhedron] at hQ_rw hQ_sub; rw [← hQ_rw]; exact hQ_sub)
            (fun x => by dsimp only [Q_next, rockPolyhedron] at hQ_rw hQ_mem; rw [← hQ_rw]; exact hQ_mem x)
            hedge_cur hv_rw hw_old_ext hv_seg hα_eq hw_old_α hu_old_α
          have hedge_next : PolyEdge Q_next v w_old := by rw [hQ_rw]; exact hedge_next_raw
          exact ⟨hz_lt1_v, hbasis_v', Or.inr ⟨⟨s, Nat.lt_succ_self s⟩, u_x, w_old, hu_x_ext, hux_cut,
            hw_old_V0, by simpa [hu_old_eq] using hv_seg, hα_eq, hedge_next, hlt_z_vw⟩⟩
      refine ⟨hbnd_next, fun v hv => ?_, htop_next, hQ_sub_cur, fun v hv hne => ?_, hV0_next, fun v hv hzn => ?_⟩
      · if hzv : v (Fin.last d) = 0 then exact activeSet_rock_z0_isBasis (hnd_all (s + 1) hs1) hv hzv
        else exact (hzpos_next v hv hzv).2.1
      · if hzv : v (Fin.last d) = 0 then (rw [hzv]; exact one_pos)
        else exact (hzpos_next v hv hzv).1 hne
      · exact (hzpos_next v hv hzn).2.2
  obtain ⟨hbnd_r, hsimp_r, htop_r, _, hz_r, hV0_r, hshape_r⟩ := hstep r le_rfl
  rw [batchMat_full, batchVec_full, batchVec_full] at hbnd_r hsimp_r htop_r hz_r hV0_r hshape_r
  exact ⟨hbnd_r, hsimp_r, htop_r, hz_r, hV0_r, hshape_r⟩

/-- **Batch Disjoint-Facet Lifting:** Adjoining a batch `(rows, rhss)` with `PairwiseDisjointFacets`
over `polyhedron A_cur b_cur` lifts `z`-increasing walks of length `≤ L` at radius `μ / (4 * d)`
to walks of length `≤ L + 1` at radius `μ_next` across the entire batch (`+1` total overhead). -/
theorem batch_rock_extension {k r d : ℕ} (hd : 1 ≤ d) (A_cur : Matrix (Fin k) (Fin d) ℚ) (a_cur b_cur : Fin k → ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) (rhss : Fin r → ℚ) (o : Fin d → ℚ) (μ M₁ δ_gap μ_next : ℚ) (L : ℕ)
    (hbnd_cur : IsBoundedPoly (rockPolyhedron A_cur a_cur b_cur))
    (hsimp_cur : IsSimpleHSystem (rockMatrix A_cur a_cur) (rockRhs b_cur))
    (htop_cur : Fin.snoc o 1 ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ)
    (hz_lt_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1)
    (hconc_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ,
      v (Fin.last d) ≠ 0 → v ∈ sqBall (μ / (4 * (d : ℚ))) (Fin.snoc o 1))
    (hwalk_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A_cur a_cur b_cur) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ L)
    (hnd_all : ∀ (s : ℕ) (hs : s ≤ r), IsNonDegenerateSystem
      (stackMat A_cur (Matrix.of fun j : Fin s => rows ⟨j.1, by omega⟩))
      (stackVec b_cur (fun j : Fin s => rhss ⟨j.1, by omega⟩)))
    (hdisj : PairwiseDisjointFacets A_cur b_cur rows rhss)
    (hslack : ∀ j : Fin r, 0 < rhss j - rows j ⬝ᵥ o) (hμ_pos : 0 < μ) (hμ_4d : μ ≤ 1 / (4 * (d : ℚ)))
    (hμ_2d : ∀ j : Fin r, μ < 2 * (d : ℚ) * (rhss j - rows j ⬝ᵥ o) / (l1Norm (rows j) + (rhss j - rows j ⬝ᵥ o)))
    (hM1 : ∀ x ∈ polyhedron A_cur b_cur, sqDist x o ≤ M₁) (hδ_pos : 0 < δ_gap)
    (hδ : ∀ (s : ℕ) (hs : s < r) (u : Fin d → ℚ),
      u ∈ (polyhedron (stackMat A_cur (Matrix.of fun j : Fin s => rows ⟨j.1, by omega⟩))
        (stackVec b_cur (fun j : Fin s => rhss ⟨j.1, by omega⟩))).extremePoints ℚ →
      rhss ⟨s, hs⟩ < rows ⟨s, hs⟩ ⬝ᵥ u → rhss ⟨s, hs⟩ + δ_gap ≤ rows ⟨s, hs⟩ ⬝ᵥ u)
    (hμ_le : μ / (4 * (d : ℚ)) ≤ μ_next) (_hμ_next_pos : 0 < μ_next)
    (hμ_next : ∀ j : Fin r, (7 * (1 + M₁) ^ 2 * sqNorm (rows j) / δ_gap ^ 2 + 1) * μ ^ 2 ≤ μ_next ^ 2) :
    let A_fin := stackMat A_cur rows; let a_fin := stackVec a_cur (fun j => aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ)
    let b_fin := stackVec b_cur rhss; let Q_fin := rockPolyhedron A_fin a_fin b_fin
    IsBoundedPoly Q_fin ∧ IsSimpleHSystem (rockMatrix A_fin a_fin) (rockRhs b_fin) ∧
    Fin.snoc o 1 ∈ Q_fin.extremePoints ℚ ∧ (∀ v ∈ Q_fin.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
    (∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall μ_next (Fin.snoc o 1)) ∧
    (∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_fin v (Fin.snoc o 1) p ∧ p.length - 1 ≤ L + 1) := by
  classical
  intro A_fin a_fin b_fin Q_fin; let a_batch : Fin r → ℚ := fun j => aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ
  let μ' : ℚ := μ / (4 * (d : ℚ)); have hμ'_pos : 0 < μ' := div_pos hμ_pos (by positivity)
  have hball_lt : ∀ j : Fin r, sqBall μ' (Fin.snoc o 1) ⊆ halfspaceLt (Fin.snoc (rows j) (a_batch j)) (rhss j) :=
    fun j v hv => by
      have hsum : (rhss j - rows j ⬝ᵥ o) + rows j ⬝ᵥ o = rhss j := by ring
      have hball_lt' : Fin.snoc (rows j) (a_batch j) ⬝ᵥ v < (rhss j - rows j ⬝ᵥ o) + rows j ⬝ᵥ o :=
        (rockRow_ball_lt hd o (rows j) (rhss j - rows j ⬝ᵥ o) μ (hslack j) hμ_pos hμ_4d (hμ_2d j)).2.2 hv
      dsimp only [halfspaceLt]; rwa [← hsum]
  have hsq_sub_next : ∀ {v}, v ∈ sqBall μ' (Fin.snoc o 1) → v ∈ sqBall μ_next (Fin.snoc o 1) := fun {v} hv =>
    lt_of_lt_of_le hv (show μ' ^ 2 ≤ μ_next ^ 2 by rw [sq, sq]; exact mul_self_le_mul_self hμ'_pos.le hμ_le)
  obtain ⟨hbnd_fin, hsimp_fin, htop_fin, hz_fin, hV0_r, hshape_r⟩ :=
    batch_rock_extension_core A_cur a_cur b_cur rows a_batch rhss o μ' L hμ'_pos
      hbnd_cur hsimp_cur htop_cur hz_lt_cur hconc_cur hwalk_cur hnd_all hdisj hball_lt
  have hconc_fin : ∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall μ_next (Fin.snoc o 1) := by
    intro v hv hzn; rcases hshape_r v hv hzn with hv0 | ⟨j, u_x, w0, hu_x_ext, hcut_j, hw0_V0, hv_seg, hv_αeq, _, _⟩
    · exact hsq_sub_next (hconc_cur v hv0.1 hv0.2)
    · have hu_x_P : u_x ∈ polyhedron A_cur b_cur := fun i => by
        have hm := hu_x_ext.1 ⟨i.1, by omega⟩
        change batchMat A_cur rows j.1 (by omega) ⟨i.1, by omega⟩ ⬝ᵥ u_x ≤
          batchVec b_cur rhss j.1 (by omega) ⟨i.1, by omega⟩ at hm
        rwa [batchMat_left A_cur rows _ i.2, batchVec_left b_cur rhss _ i.2] at hm
      have hcut_gap : rhss j + δ_gap ≤ rows j ⬝ᵥ u_x := hδ j.1 j.2 u_x hu_x_ext hcut_j
      exact lt_of_lt_of_le (rockRow_new_vertex_sqDist hd o (rows j) u_x w0
        (rhss j - rows j ⬝ᵥ o) μ M₁ δ_gap (hslack j) hμ_pos hμ_4d (hμ_2d j) (hM1 u_x hu_x_P) hδ_pos
        (by linarith) (hconc_cur w0 hw0_V0.1 hw0_V0.2) hv_seg (by
          calc _ = rhss j := hv_αeq
            _ = (rhss j - rows j ⬝ᵥ o) + rows j ⬝ᵥ o := by ring)) (hμ_next j)
  have hwalk_fin : ∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_fin v (Fin.snoc o 1) p ∧ p.length - 1 ≤ L + 1 := by
    intro v hv hzn; rcases hshape_r v hv hzn with hv0 | ⟨_, _, w0, _, _, hw0_V0, _, _, hedge_r, hlt_z⟩
    · obtain ⟨p, hp, hlen⟩ := (hV0_r v hv0).2; exact ⟨p, hp, Nat.le_succ_of_le hlen⟩
    · obtain ⟨pw, ⟨hpw_ne, hpw_head, hpw_last, hpw_ch⟩, hpw_len⟩ := (hV0_r w0 hw0_V0).2
      cases pw with
      | nil => exact absurd rfl hpw_ne
      | cons pw0 pwt =>
        simp only [List.head?_cons, Option.some.injEq] at hpw_head; subst hpw_head
        simp only [List.length_cons] at hpw_len
        exact ⟨v :: pw0 :: pwt,
          ⟨List.cons_ne_nil _ _, rfl, hpw_last, List.isChain_cons_cons.mpr ⟨⟨hedge_r, hlt_z⟩, hpw_ch⟩⟩,
          by simp only [List.length_cons]; omega⟩
  exact ⟨hbnd_fin, hsimp_fin, htop_fin, hz_fin, hconc_fin, hwalk_fin⟩

/-- **Strictly Redundant Row Adjoining (`+0` Diameter):** Adjoining rows `(rows, rhss)` that
are strictly satisfied everywhere on `polyhedron A_base b_base` leaves the rock polytope
unchanged (`+0` diameter) when `μ` stays within the `2 * d` cut-halfspace radius of each extra row. -/
theorem rock_add_strictly_redundant {k r d : ℕ} (hd : 1 ≤ d)
    (A_base : Matrix (Fin k) (Fin d) ℚ) (a_base b_base : Fin k → ℚ)
    (rows : Matrix (Fin r) (Fin d) ℚ) (rhss : Fin r → ℚ) (o : Fin d → ℚ) (μ : ℚ) (L : ℕ)
    (hbnd_base : IsBoundedPoly (rockPolyhedron A_base a_base b_base))
    (hsimp_base : IsSimpleHSystem (rockMatrix A_base a_base) (rockRhs b_base))
    (htop_base : Fin.snoc o 1 ∈ (rockPolyhedron A_base a_base b_base).extremePoints ℚ)
    (hz_lt_base : ∀ v ∈ (rockPolyhedron A_base a_base b_base).extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1)
    (hconc_base : ∀ v ∈ (rockPolyhedron A_base a_base b_base).extremePoints ℚ,
      v (Fin.last d) ≠ 0 → v ∈ sqBall (μ / (4 * (d : ℚ))) (Fin.snoc o 1))
    (hwalk_base : ∀ v ∈ (rockPolyhedron A_base a_base b_base).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A_base a_base b_base) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ L)
    (hred : ∀ (j : Fin r) (x : Fin d → ℚ), x ∈ polyhedron A_base b_base → rows j ⬝ᵥ x < rhss j)
    (hslack : ∀ j : Fin r, 0 < rhss j - rows j ⬝ᵥ o) (hμ_pos : 0 < μ) (hμ_4d : μ ≤ 1 / (4 * (d : ℚ)))
    (hμ_2d : ∀ j : Fin r, μ < 2 * (d : ℚ) * (rhss j - rows j ⬝ᵥ o) / (l1Norm (rows j) + (rhss j - rows j ⬝ᵥ o))) :
    let A_fin := stackMat A_base rows
    let a_fin := stackVec a_base (fun j => aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ)
    let b_fin := stackVec b_base rhss; let Q_fin := rockPolyhedron A_fin a_fin b_fin
    IsBoundedPoly Q_fin ∧ IsSimpleHSystem (rockMatrix A_fin a_fin) (rockRhs b_fin) ∧
    Fin.snoc o 1 ∈ Q_fin.extremePoints ℚ ∧ (∀ v ∈ Q_fin.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
    (∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall (μ / (4 * (d : ℚ))) (Fin.snoc o 1)) ∧
    (∀ v ∈ Q_fin.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_fin v (Fin.snoc o 1) p ∧ p.length - 1 ≤ L) := by
  intro A_fin a_fin b_fin Q_fin; let Q_base := rockPolyhedron A_base a_base b_base
  let α : Fin r → Fin (d + 1) → ℚ := fun j => Fin.snoc (rows j) (aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ)
  have hα_strict : ∀ (j : Fin r) (v : Fin (d + 1) → ℚ), v ∈ Q_base → α j ⬝ᵥ v < rhss j := fun j v hv => by
    obtain ⟨w, hw_ext, hle⟩ := exists_extremePoint_le_obj_of_bounded hbnd_base hv (-α j)
    have hw_le : α j ⬝ᵥ v ≤ α j ⬝ᵥ w := by
      have hneg : (-α j) ⬝ᵥ w ≤ (-α j) ⬝ᵥ v := hle; simpa [neg_dotProduct] using hneg
    have hw_lt : α j ⬝ᵥ w < rhss j := by
      by_cases hzw : w (Fin.last d) = 0
      · have hw_init : Fin.init w ∈ polyhedron A_base b_base := fun i => by
          have hm := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last w ▸ hw_ext.1)).1 i
          rw [hzw, mul_zero, add_zero] at hm; exact hm
        have hdot : α j ⬝ᵥ w = rows j ⬝ᵥ Fin.init w := by
          rw [← snoc_init_last w, hzw]; exact (dotProduct_snoc _ _ _ _).trans (by simp)
        rw [hdot]; exact hred j _ hw_init
      · have hball := (rockRow_ball_lt hd o (rows j) (rhss j - rows j ⬝ᵥ o) μ
          (hslack j) hμ_pos hμ_4d (hμ_2d j)).2.2
        have hsum : (rhss j - rows j ⬝ᵥ o) + rows j ⬝ᵥ o = rhss j := by ring
        have hw_lt' : Fin.snoc (rows j) (aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ) ⬝ᵥ w <
            (rhss j - rows j ⬝ᵥ o) + rows j ⬝ᵥ o := hball (hconc_base w hw_ext hzw)
        dsimp only [α]
        calc Fin.snoc (rows j) (aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ) ⬝ᵥ w
            < (rhss j - rows j ⬝ᵥ o) + rows j ⬝ᵥ o := hw_lt'
          _ = rhss j := hsum
    exact lt_of_le_of_lt hw_le hw_lt
  have hQ_eq : Q_fin = Q_base := Set.ext fun v => by
    rw [← snoc_init_last v, mem_rockPolyhedron_snoc_iff, mem_rockPolyhedron_snoc_iff]; constructor
    · rintro ⟨hi, hz⟩; refine ⟨fun i => ?_, hz⟩
      have h1 := hi ⟨i.1, by omega⟩
      dsimp only [A_fin, a_fin, b_fin] at h1
      rwa [stackMat_left _ _ i.2, stackVec_left _ _ i.2, stackVec_left _ _ i.2] at h1
    · rintro ⟨hi, hz⟩; refine ⟨fun i => ?_, hz⟩
      by_cases hik : i.1 < k
      · dsimp only [A_fin, a_fin, b_fin]
        rw [stackMat_left _ _ hik, stackVec_left _ _ hik, stackVec_left _ _ hik]; exact hi ⟨i.1, hik⟩
      · let j : Fin r := ⟨i.1 - k, by omega⟩
        have hlt := hα_strict j v (by rw [← snoc_init_last v, mem_rockPolyhedron_snoc_iff]; exact ⟨hi, hz⟩)
        have hdot : α j ⬝ᵥ v = rows j ⬝ᵥ Fin.init v + aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ * v (Fin.last d) := by
          conv_lhs => rw [← snoc_init_last v]
          exact dotProduct_snoc _ _ _ _
        have hlt' : rows j ⬝ᵥ Fin.init v +
            aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ * v (Fin.last d) < rhss j := hdot ▸ hlt
        dsimp only [A_fin, a_fin, b_fin]
        rw [stackMat_right _ _ hik, stackVec_right _ _ hik, stackVec_right _ _ hik]; exact hlt'.le
  let embFun : Fin (k + 1) → Fin (k + r + 1) := fun t =>
    if h : t.1 < k then (⟨t.1, by omega⟩ : Fin (k + r)).castSucc else Fin.last (k + r)
  let emb : Fin (k + 1) ↪ Fin (k + r + 1) :=
    ⟨embFun, fun i₁ i₂ h => by
      dsimp only [embFun] at h
      split_ifs at h with h1 h2 <;> ext <;> simp [Fin.ext_iff] at h <;> omega⟩
  have hemb_last : emb (Fin.last k) = Fin.last (k + r) := by
    change embFun (Fin.last k) = Fin.last (k + r)
    dsimp only [embFun]; split_ifs with h; exact absurd h (by simp); rfl
  have hemb_cs : ∀ i : Fin k, emb i.castSucc = (⟨i.1, by omega⟩ : Fin (k + r)).castSucc := fun i => by
    change embFun i.castSucc = _
    dsimp only [embFun]; split_ifs with h; rfl; exact absurd i.2 h
  have hrow_emb : ∀ t : Fin (k + 1), rockMatrix A_fin a_fin (emb t) = rockMatrix A_base a_base t := fun t => by
    refine Fin.lastCases (by rw [hemb_last, rockMatrix_last, rockMatrix_last]) (fun i => by
      rw [hemb_cs i, rockMatrix_castSucc, rockMatrix_castSucc]; ext c; refine Fin.lastCases ?_ ?_ c
      · dsimp only [a_fin]; rw [Fin.snoc_last, Fin.snoc_last, stackVec_left _ _ i.2]
      · intro q; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; dsimp only [A_fin]; rw [stackMat_left _ _ i.2]) t
  have hrhs_emb : ∀ t : Fin (k + 1), rockRhs b_fin (emb t) = rockRhs b_base t := fun t => by
    refine Fin.lastCases (by
      rw [hemb_last]; dsimp only [rockRhs]; rw [Fin.snoc_last, Fin.snoc_last]) (fun i => by
      rw [hemb_cs i]; dsimp only [rockRhs, b_fin]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, stackVec_left _ _ i.2]) t
  have hsimp_fin : IsSimpleHSystem (rockMatrix A_fin a_fin) (rockRhs b_fin) := by
    intro v hv; change v ∈ Q_fin.extremePoints ℚ at hv; rw [hQ_eq] at hv
    have hact_eq : activeSet (rockMatrix A_fin a_fin) (rockRhs b_fin) v =
        (activeSet (rockMatrix A_base a_base) (rockRhs b_base) v).map emb := by
      refine Finset.Subset.antisymm (fun t ht => ?_) (fun t ht => ?_)
      · have heq := (Finset.mem_filter.mp ht).2
        refine Fin.lastCases (fun hlast => Finset.mem_map.mpr ⟨Fin.last k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rw [← hrow_emb (Fin.last k), ← hrhs_emb (Fin.last k), hemb_last]; exact hlast⟩,
          hemb_last⟩) (fun i hi => by
            by_cases hik : i.1 < k
            · let t0 : Fin (k + 1) := (⟨i.1, hik⟩ : Fin k).castSucc
              have het0 : emb t0 = i.castSucc := by rw [hemb_cs]
              refine Finset.mem_map.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, het0⟩
              rw [← hrow_emb t0, ← hrhs_emb t0, het0]; exact hi
            · let j : Fin r := ⟨i.1 - k, by omega⟩
              have hlt := hα_strict j v hv.1
              have hrow : rockMatrix A_fin a_fin i.castSucc = α j := by
                rw [rockMatrix_castSucc]; ext c; refine Fin.lastCases ?_ ?_ c
                · dsimp only [α, a_fin]; rw [Fin.snoc_last, Fin.snoc_last, stackVec_right _ _ hik]
                · intro q; dsimp only [α, A_fin]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, stackMat_right _ _ hik]
              have hrhs : rockRhs b_fin i.castSucc = rhss j := by
                dsimp only [rockRhs, b_fin]; rw [Fin.snoc_castSucc, stackVec_right _ _ hik]
              rw [hrow, hrhs] at hi; linarith) t heq
      · rcases Finset.mem_map.mp ht with ⟨s, hs, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hrow_emb s, hrhs_emb s]; exact (Finset.mem_filter.mp hs).2⟩
    have hbas := hsimp_base v hv
    have hmap_refl : activeSet (rockMatrix A_base a_base) (rockRhs b_base) v =
        (activeSet (rockMatrix A_base a_base) (rockRhs b_base) v).map (Function.Embedding.refl _) := by simp
    have hlin_refl : LinearIndependent ℚ
        (fun u : ↥((activeSet (rockMatrix A_base a_base) (rockRhs b_base) v).map (Function.Embedding.refl _)) =>
          rockMatrix A_base a_base u.1) := by
      have hbas2 := hbas.2; rwa [← hmap_refl]
    rw [hact_eq]
    exact ⟨by rw [Finset.card_map]; exact hbas.1,
      linearIndependent_map_of_eq (Function.Embedding.refl _) emb hrow_emb hlin_refl⟩
  refine ⟨by rw [hQ_eq]; exact hbnd_base, hsimp_fin, by rw [hQ_eq]; exact htop_base,
    fun v hv hne => hz_lt_base v (by change v ∈ Q_base.extremePoints ℚ; rwa [← hQ_eq]) hne,
    fun v hv hzn => hconc_base v (by change v ∈ Q_base.extremePoints ℚ; rwa [← hQ_eq]) hzn,
    fun v hv hzn => by
      obtain ⟨p, hp, hlen⟩ := hwalk_base v (by change v ∈ Q_base.extremePoints ℚ; rwa [← hQ_eq]) hzn
      exact ⟨p, by change IsZIncreasingWalk Q_base v (Fin.snoc o 1) p at hp; rwa [hQ_eq], hlen⟩⟩

/-- **Inductive Row Insertion for Rock Extensions:** Adjoins one non-simplex row `(row, rhs)`
with rational slope `aHatRow row (rhs - row ⬝ᵥ o) μ` to a bounded simple `ϵ`-concentrated
rock polyhedron `Q_cur`, preserving boundedness, simplicity, top vertex `(o, 1)`, strict
`< 1` height elsewhere, `μ_next`-ball concentration, and `z`-increasing walk bound `L + 1`. -/
theorem rockExtension_insert_row {k d : ℕ} (hd : 1 ≤ d) (A_cur : Matrix (Fin k) (Fin d) ℚ) (a_cur b_cur : Fin k → ℚ)
    (row : Fin d → ℚ) (rhs : ℚ) (o : Fin d → ℚ) (μ M₁ δ_gap μ_next : ℚ) (L : ℕ)
    (hbnd_cur : IsBoundedPoly (rockPolyhedron A_cur a_cur b_cur))
    (hsimp_cur : IsSimpleHSystem (rockMatrix A_cur a_cur) (rockRhs b_cur))
    (htop_cur : Fin.snoc o 1 ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ)
    (hz_lt_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1)
    (hconc_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ,
      v (Fin.last d) ≠ 0 → v ∈ sqBall (μ / (4 * (d : ℚ))) (Fin.snoc o 1))
    (hwalk_cur : ∀ v ∈ (rockPolyhedron A_cur a_cur b_cur).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A_cur a_cur b_cur) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ L)
    (hnd_next : IsNonDegenerateSystem
      (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row)) (Fin.snoc b_cur rhs))
    (hslack : 0 < rhs - row ⬝ᵥ o) (hμ_pos : 0 < μ) (hμ_4d : μ ≤ 1 / (4 * (d : ℚ)))
    (hμ_2d : μ < 2 * (d : ℚ) * (rhs - row ⬝ᵥ o) / (l1Norm row + (rhs - row ⬝ᵥ o)))
    (hM1 : ∀ x ∈ polyhedron A_cur b_cur, sqDist x o ≤ M₁) (hδ_pos : 0 < δ_gap)
    (hδ : ∀ u ∈ (polyhedron A_cur b_cur).extremePoints ℚ, rhs < row ⬝ᵥ u → rhs + δ_gap ≤ row ⬝ᵥ u)
    (hμ_next_pos : 0 < μ_next) (hμ_next : (7 * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 + 1) * μ ^ 2 ≤ μ_next ^ 2) :
    let A_next : Matrix (Fin (k + 1)) (Fin d) ℚ := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row)
    let a_next : Fin (k + 1) → ℚ := Fin.snoc a_cur (aHatRow row (rhs - row ⬝ᵥ o) μ)
    let b_next : Fin (k + 1) → ℚ := Fin.snoc b_cur rhs; let Q_next := rockPolyhedron A_next a_next b_next
    IsBoundedPoly Q_next ∧ IsSimpleHSystem (rockMatrix A_next a_next) (rockRhs b_next) ∧
    Fin.snoc o 1 ∈ Q_next.extremePoints ℚ ∧ (∀ v ∈ Q_next.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
    (∀ v ∈ Q_next.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall μ_next (Fin.snoc o 1)) ∧
    (∀ v ∈ Q_next.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_next v (Fin.snoc o 1) p ∧ p.length - 1 ≤ L + 1) := by
  classical
  intro A_next a_next b_next Q_next; let rows : Matrix (Fin 1) (Fin d) ℚ := Matrix.of (fun _ => row)
  let rhss : Fin 1 → ℚ := fun _ => rhs
  have hA_fin : stackMat A_cur rows = A_next := Matrix.ext (Fin.lastCases
    (fun c => by
      rw [stackMat_right _ _ (show ¬ (Fin.last k).1 < k by simp)]
      exact (congrFun (Fin.snoc_last (α := fun _ => Fin d → ℚ) row A_cur) c).symm)
    (fun j c => by
      rw [stackMat_left _ _ j.isLt]
      exact (congrFun (Fin.snoc_castSucc (α := fun _ => Fin d → ℚ) row A_cur j) c).symm))
  have ha_fin : stackVec a_cur (fun j : Fin 1 => aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ) = a_next :=
    funext (Fin.lastCases
      (by rw [stackVec_right _ _ (show ¬ (Fin.last k).1 < k by simp)]
          exact (Fin.snoc_last (α := fun _ => ℚ) _ a_cur).symm)
      fun j => by rw [stackVec_left _ _ j.isLt]; exact (Fin.snoc_castSucc (α := fun _ => ℚ) _ a_cur j).symm)
  have hb_fin : stackVec b_cur rhss = b_next := funext (Fin.lastCases
    (by rw [stackVec_right _ _ (show ¬ (Fin.last k).1 < k by simp)]
        exact (Fin.snoc_last (α := fun _ => ℚ) rhs b_cur).symm)
    fun j => by rw [stackVec_left _ _ j.isLt]; exact (Fin.snoc_castSucc (α := fun _ => ℚ) rhs b_cur j).symm)
  have hnd_cur : IsNonDegenerateSystem A_cur b_cur := by
    have h1 := isNonDegenerateSystem_comp hnd_next (@Fin.castSucc_injective k)
    have hA0 : (Matrix.of fun r : Fin k => A_next r.castSucc) = A_cur := by
      ext i c; change (Fin.snoc (α := fun _ => Fin d → ℚ) A_cur row) i.castSucc c = A_cur i c
      rw [Fin.snoc_castSucc (α := fun _ => Fin d → ℚ) row A_cur i]
    have hb0 : (fun r : Fin k => b_next r.castSucc) = b_cur :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => ℚ) rhs b_cur i
    rwa [hA0, hb0] at h1
  have hnd_all : ∀ (s : ℕ) (hs : s ≤ 1), IsNonDegenerateSystem
      (stackMat A_cur (Matrix.of fun j : Fin s => rows ⟨j.1, by omega⟩))
      (stackVec b_cur (fun j : Fin s => rhss ⟨j.1, by omega⟩)) := fun s hs => by
    have hs01 : s = 0 ∨ s = 1 := (by omega); rcases hs01 with rfl | rfl
    · have hAs : stackMat A_cur (Matrix.of fun j : Fin 0 => rows ⟨j.1, by omega⟩) = A_cur := by
        ext i c; rw [stackMat_left _ _ i.isLt]; rfl
      have hbs : stackVec b_cur (fun j : Fin 0 => rhss ⟨j.1, by omega⟩) = b_cur :=
        funext fun i => (stackVec_left _ _ i.isLt).trans rfl
      rwa [hAs, hbs]
    · have hAs : stackMat A_cur (Matrix.of fun j : Fin 1 => rows ⟨j.1, by omega⟩) = A_next := hA_fin
      have hbs : stackVec b_cur (fun j : Fin 1 => rhss ⟨j.1, by omega⟩) = b_next := hb_fin
      rwa [hAs, hbs]
  have hμ_le : μ / (4 * (d : ℚ)) ≤ μ_next := by
    have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hμ_div : μ / (4 * (d : ℚ)) ≤ μ := div_le_self hμ_pos.le (by linarith)
    have hsq : μ ^ 2 ≤ μ_next ^ 2 := by
      have hnn : 0 ≤ 7 * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 := by have := sqNorm_nonneg row; positivity
      nlinarith [sq_nonneg μ]
    have hle : μ ≤ μ_next := (by nlinarith); exact le_trans hμ_div hle
  have hres := batch_rock_extension hd A_cur a_cur b_cur rows rhss o μ M₁ δ_gap μ_next L
    hbnd_cur hsimp_cur htop_cur hz_lt_cur hconc_cur hwalk_cur hnd_all
    (fun j1 j2 hj => absurd (Subsingleton.elim j1 j2) hj) (fun _ => hslack) hμ_pos hμ_4d
    (fun _ => hμ_2d) hM1 hδ_pos (fun s hs u hu hlt => by
      have hs0 : s = 0 := (by omega); subst hs0
      have hAs : stackMat A_cur (Matrix.of fun j : Fin 0 => rows ⟨j.1, by omega⟩) = A_cur := by
        ext i c; rw [stackMat_left _ _ i.isLt]; rfl
      have hbs : stackVec b_cur (fun j : Fin 0 => rhss ⟨j.1, by omega⟩) = b_cur :=
        funext fun i => (stackVec_left _ _ i.isLt).trans rfl
      rw [hAs, hbs] at hu
      exact hδ u hu hlt) hμ_le hμ_next_pos (fun _ => hμ_next)
  simpa only [hA_fin, ha_fin, hb_fin] using hres

/-- If `o` strictly satisfies every inequality `A i ⬝ᵥ o < b i`, then some positive-radius
squared ball around `o` lies inside `polyhedron A b`. -/
theorem sqBall_subset_polyhedron_of_strict {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (o : Fin d → ℚ) (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) :
    ∃ r : ℚ, 0 < r ∧ sqBall r o ⊆ polyhedron A b := by
  classical
  by_cases hm : m = 0
  · subst hm; exact ⟨1, one_pos, fun _ _ i => i.elim0⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let rad (i : Fin m) : ℚ := (b i - A i ⬝ᵥ o) / (1 + l1Norm (A i))
    let r : ℚ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ rad
    have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun i _ =>
      div_pos (sub_pos.mpr (ho i)) (by linarith [l1Norm_nonneg (A i)])
    refine ⟨r, hr_pos, fun x hx i => ?_⟩; have hr_le : r ≤ rad i := Finset.inf'_le _ (Finset.mem_univ i)
    have hden_pos : 0 < 1 + l1Norm (A i) := by linarith [l1Norm_nonneg (A i)]
    have hmul : r * (1 + l1Norm (A i)) ≤ b i - A i ⬝ᵥ o := by
      have := mul_le_mul_of_nonneg_right hr_le hden_pos.le; rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at this
    have hsq : sqNorm (A i) * r ^ 2 ≤ (b i - A i ⬝ᵥ o) ^ 2 := by
      have h1 : sqNorm (A i) ≤ (1 + l1Norm (A i)) ^ 2 := by
        have hsn := sqNorm_le_l1Norm_sq (A i); have hln := l1Norm_nonneg (A i); nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
      have h3 : (1 + l1Norm (A i)) ^ 2 * r ^ 2 = (r * (1 + l1Norm (A i))) ^ 2 := by ring
      have h4 : (r * (1 + l1Norm (A i))) ^ 2 ≤ (b i - A i ⬝ᵥ o) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (mul_nonneg hr_pos.le hden_pos.le) hmul
      linarith
    have hball_lt := sqBall_subset_halfspaceLt_of_sq hr_pos o (A i) (b i) (ho i) hsq hx; change A i ⬝ᵥ x ≤ b i
    exact le_of_lt hball_lt

-- Reorder `Fin m` so a `k`-element subset `I` occupies the first `k` positions.
private theorem finset_front_equiv {m k : ℕ} (I : Finset (Fin m)) (hI : I.card = k) :
    ∃ (e : Fin m ≃ Fin m) (eI : Fin k ≃ I),
      ∀ r : Fin k, e ⟨r.1, by have := Finset.card_le_univ I; rw [hI] at this; simp at this; omega⟩ = (eI r).1 := by
  classical
  have hm_ge : k ≤ m := by have := Finset.card_le_univ I; rw [hI] at this; simpa using this
  let Ic := Finset.univ \ I
  have hIc : Ic.card = m - k := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin, hI]
  let eI : Fin k ≃ I := (I.orderIsoOfFin hI).toEquiv; let eIc : Fin (m - k) ≃ Ic := (Ic.orderIsoOfFin hIc).toEquiv
  let f : Fin (k + (m - k)) → Fin m := Fin.addCases (fun i => (eI i).1) (fun j => (eIc j).1)
  have hf_inj : Function.Injective f := fun x y h => by
    revert x y; refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ h => ?_) (fun j₂ h => ?_))
      (fun j₁ => Fin.addCases (fun i₂ h => ?_) (fun j₂ h => ?_))
    · exact congrArg (Fin.castAdd _) (eI.injective (Subtype.ext (by simpa [f] using h)))
    · exact absurd ((by simpa [f] using h : (eI i₁).1 = (eIc j₂).1) ▸ (eI i₁).2)
        (Finset.mem_sdiff.mp (eIc j₂).2).2
    · exact absurd ((by simpa [f] using h : (eIc j₁).1 = (eI i₂).1).symm ▸ (eI i₂).2)
        (Finset.mem_sdiff.mp (eIc j₁).2).2
    · exact congrArg (Fin.natAdd _) (eIc.injective (Subtype.ext (by simpa [f] using h)))
  have hf_surj : Function.Surjective f := fun x => by
    by_cases hx : x ∈ I
    · exact ⟨Fin.castAdd _ (eI.symm ⟨x, hx⟩),
        by simp only [f, Fin.addCases_left]; exact congrArg Subtype.val (eI.apply_symm_apply _)⟩
    · have hxi : x ∈ Ic := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      exact ⟨Fin.natAdd _ (eIc.symm ⟨x, hxi⟩),
        by simp only [f, Fin.addCases_right]; exact congrArg Subtype.val (eIc.apply_symm_apply _)⟩
  let e := (finCongr (by omega : m = k + (m - k))).trans (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  refine ⟨e, eI, fun r => ?_⟩
  have heq : (finCongr (by omega : m = k + (m - k))) ⟨r.1, by omega⟩ = Fin.castAdd (m - k) r := Fin.ext rfl
  dsimp only [e]; rw [Equiv.trans_apply, heq]
  change f (Fin.castAdd (m - k) r) = (eI r).1; dsimp only [f]; rw [Fin.addCases_left]

/-- Positive minimum gap `δ_gap` of a non-degenerate system over all embedded subsystems. -/
theorem exists_polyDeltaGap {m d : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} (hnd : IsNonDegenerateSystem A b) :
    ∃ δ_gap : ℚ, 0 < δ_gap ∧
      ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin d → ℚ),
        u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
        ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u := by
  classical
  let gapVal (p : Finset (Fin m) × Fin m) : ℚ :=
    if h : IsBasis A p.1 ∧ p.2 ∉ p.1 then |A p.2 ⬝ᵥ basicSol A b p.1 h.1 - b p.2| else 1
  let δ_gap := Finset.univ.inf' ⟨(∅, ⟨0, hm⟩), Finset.mem_univ _⟩ gapVal
  refine ⟨δ_gap, (Finset.lt_inf'_iff _).mpr fun p _ => by
    dsimp only [gapVal]; split_ifs with h
    · exact abs_pos.mpr (sub_ne_zero.mpr (hnd.2.2 p.1 h.1 p.2 h.2))
    · exact one_pos, fun {k} f u hu i hfi hlt => ?_⟩
  obtain ⟨Uk, hUk_sub, hUk⟩ := exists_basis_subset_activeSet_of_extremePoint hu; let Um : Finset (Fin m) := Uk.map f
  have hUm_li : LinearIndependent ℚ (fun v : Um => A v.1) := by
    have hUk' : LinearIndependent ℚ (fun v : Uk.map (Function.Embedding.refl (Fin k)) =>
        (Matrix.of fun r => A (f r)) v.1) := by
      have hcomp : (fun v : Uk.map (Function.Embedding.refl (Fin k)) =>
            (Matrix.of fun r => A (f r)) v.1) =
          (fun v : Uk => (Matrix.of fun r => A (f r)) v.1) ∘
          fun v => ⟨v.1, by simpa using v.2⟩ := rfl
      rw [hcomp]; exact hUk.2.comp _ fun a b h => Subtype.ext (congrArg (fun x : Uk => x.1) h)
    exact linearIndependent_map_of_eq (Function.Embedding.refl (Fin k)) f (fun _ => rfl) hUk'
  have hUm : IsBasis A Um := ⟨by rw [Finset.card_map, hUk.1], hUm_li⟩
  have hu_sol := eq_basicSol_of_forall_eq A b Um hUm fun j hj => by
    rcases Finset.mem_map.mp hj with ⟨r, hrU, rfl⟩; exact (Finset.mem_filter.mp (hUk_sub hrU)).2
  have hnot_Um : i ∉ Um := fun hm => by
    rcases Finset.mem_map.mp hm with ⟨r, _, hre⟩; exact hfi r hre
  have hle_gap : δ_gap ≤ gapVal (Um, i) := Finset.inf'_le _ (Finset.mem_univ _)
  have hval_eq : gapVal (Um, i) = A i ⬝ᵥ u - b i := by
    dsimp only [gapVal]; split_ifs with h
    · rw [← hu_sol]; exact abs_of_pos (sub_pos.mpr hlt)
    · exact absurd ⟨hUm, hnot_Um⟩ h
  linarith

/-- Shared rational radius-schedule construction for inductive rock-extension proofs
(`theorem2_7` and `theorem3_1`): produces `(M₁, δ_gap, μ_top, stepFactor, μ_at)` over `N` steps. -/
theorem rock_radius_schedule {m d : ℕ} (hd : 1 ≤ d) (hm_pos : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (hnd : IsNonDegenerateSystem A b)
    (I : Finset (Fin m)) (hbnd_I : IsBoundedPoly {x : Fin d → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i})
    (o : Fin d → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i) (N : ℕ) :
    ∃ (M₁ δ_gap μ_top stepFactor : ℚ) (μ_at : ℕ → ℚ),
      0 < M₁ ∧ (∀ x, (∀ i ∈ I, A i ⬝ᵥ x ≤ b i) → sqDist x o ≤ M₁) ∧ 0 < δ_gap ∧
      (∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin d → ℚ),
        u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
        ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u) ∧
      0 < μ_top ∧ μ_top ≤ ϵ ∧ μ_top ≤ 1 / (4 * (d : ℚ)) ∧
      (∀ i : Fin m, μ_top < 2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o))) ∧
      1 ≤ stepFactor ∧ (∀ s, 0 < μ_at s) ∧ (∀ s, s ≤ N → μ_at s ≤ μ_top) ∧
      (∀ s (i : Fin m),
        (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (d : ℚ) * μ_at s) ^ 2 ≤
          μ_at (s + 1) ^ 2) ∧
      (∀ s, 4 * (d : ℚ) * μ_at s ≤ μ_at (s + 1)) := by
  classical
  obtain ⟨RI, hRI⟩ := hbnd_I
  let M₁ : ℚ := 2 * RI + 2 * sqNorm o + 1
  have hRI_nn : 0 ≤ RI := le_trans (sqNorm_nonneg o) (hRI o fun i _ => le_of_lt (ho_strict i))
  have hM1_pos : 0 < M₁ := by dsimp only [M₁]; linarith [sqNorm_nonneg o]
  have hM1_all : ∀ x, (∀ i ∈ I, A i ⬝ᵥ x ≤ b i) → sqDist x o ≤ M₁ := fun x hx => by
    have htri := sqNorm_add_le x (-o)
    rw [← sub_eq_add_neg, show sqNorm (-o) = sqNorm o by unfold sqNorm; simp] at htri
    change sqNorm (x - o) ≤ M₁; linarith [hRI x hx, sqNorm_nonneg o]
  obtain ⟨δ_gap, hδ_pos, hδ_gap⟩ := exists_polyDeltaGap hm_pos hnd
  let cost (i : Fin m) : ℚ := 7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1
  let C_max : ℚ := Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ cost + 1
  have hC_ge1 : 1 ≤ C_max := by
    have := Finset.le_sup' cost (Finset.mem_univ ⟨0, hm_pos⟩)
    have hnn : 0 ≤ 7 * (1 + M₁) ^ 2 * sqNorm (A ⟨0, hm_pos⟩) / δ_gap ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sqNorm_nonneg _)) (sq_nonneg _)
    dsimp only [cost] at this; linarith
  let K_rat : ℚ := C_max + 1; have hK_ge1 : 1 ≤ K_rat := by linarith
  have hCK2 : C_max ≤ K_rat ^ 2 := by
    rw [sq]; exact le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hK_ge1)
  let rowRatio (i : Fin m) : ℚ := (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o))
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hratio_pos : ∀ i : Fin m, 0 < rowRatio i := fun i =>
    div_pos (mul_pos hd_pos (sub_pos.mpr (ho_strict i))) (by linarith [sub_pos.mpr (ho_strict i), l1Norm_nonneg (A i)])
  let μ_top : ℚ := min ϵ (min (1 / (4 * (d : ℚ))) (Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ rowRatio))
  have hμ_top_pos : 0 < μ_top := lt_min hϵ (lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun i _ => hratio_pos i))
  let stepFactor : ℚ := 4 * (d : ℚ) * K_rat; have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hstep_ge1 : 1 ≤ stepFactor := le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hK_ge1)
  let μ_0 : ℚ := μ_top / stepFactor ^ N; have hμ0_pos : 0 < μ_0 := div_pos hμ_top_pos (pow_pos (by linarith) N)
  let μ_at (s : ℕ) : ℚ := stepFactor ^ s * μ_0
  refine ⟨M₁, δ_gap, μ_top, stepFactor, μ_at, hM1_pos, hM1_all, hδ_pos, hδ_gap, hμ_top_pos,
    min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _), fun i => ?_, hstep_ge1,
    fun s => mul_pos (pow_pos (by linarith) s) hμ0_pos, fun s hsm => ?_, fun s i => ?_, fun s => ?_⟩
  · have h1 : μ_top ≤ rowRatio i :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ _)))
    have hpos_r := hratio_pos i
    have hrew : 2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)) = 2 * rowRatio i := by
      dsimp only [rowRatio]; ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hstep_ge1 hsm) hμ0_pos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt (pow_pos (by linarith) N))] at hmul
  · have h1 := mul_le_mul_of_nonneg_right (le_trans (le_trans (Finset.le_sup' cost (Finset.mem_univ i))
      (by linarith : Finset.univ.sup' _ cost ≤ C_max)) hCK2) (sq_nonneg (4 * (d : ℚ) * μ_at s))
    rwa [show K_rat ^ 2 * (4 * (d : ℚ) * μ_at s) ^ 2 = μ_at (s + 1) ^ 2 by
      dsimp only [μ_at, stepFactor]; rw [pow_succ]; ring] at h1
  · have hpos_s : 0 < 4 * (d : ℚ) * μ_at s := mul_pos (by positivity) (mul_pos (pow_pos (by linarith) s) hμ0_pos)
    have hmul := le_mul_of_one_le_right hpos_s.le hK_ge1
    rwa [show 4 * (d : ℚ) * μ_at s * K_rat = μ_at (s + 1) by
      dsimp only [μ_at, stepFactor]; rw [pow_succ]; ring] at hmul

/-- **Theorem 2.7:** Every non-degenerate simplex-containing rational system `Ax ≤ b` (`1 ≤ d`)
with `sqBall ϵ o ⊆ P` (`0 < ϵ`) admits a simple `ϵ`-concentrated rock extension `Q` of diameter
at most `2 * (m - d)`. -/
theorem theorem2_7 {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hs : IsSimplexContaining A b) (o : Fin d → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) := by
  classical
  rcases hs with ⟨hnd, I, hI_card, hbnd_I⟩
  have ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i := fun i =>
    (sqBall_subset_polyhedron_row_bounds hϵ hball i (hnd.2.1 i)).1
  have hm_ge : d + 1 ≤ m := by rw [← hI_card]; simpa using Finset.card_le_univ I
  have hm_pos : 0 < m := (by omega); obtain ⟨e, eI, he_init⟩ := finset_front_equiv I hI_card
  let A' : Matrix (Fin m) (Fin d) ℚ := Matrix.of fun r => A (e r); let b' : Fin m → ℚ := fun r => b (e r)
  let Apref (k : ℕ) (hk : k ≤ m) : Matrix (Fin k) (Fin d) ℚ := Matrix.of fun r : Fin k => A' ⟨r.1, by omega⟩
  let bpref (k : ℕ) (hk : k ≤ m) : Fin k → ℚ := fun r : Fin k => b' ⟨r.1, by omega⟩
  have hnd_pref : ∀ (k : ℕ) (hk : k ≤ m), IsNonDegenerateSystem (Apref k hk) (bpref k hk) := fun k hk =>
    isNonDegenerateSystem_comp hnd fun a b h => Fin.ext (by simpa using congrArg Fin.val (e.injective h))
  obtain ⟨M₁, δ_gap, μ_top, stepFactor, μ_at, _, hM1_I, hδ_pos, hδ_gap, _, hμ_top_eps, hμ_top_4d,
    hμ_top_2d, _, hμ_at_pos, hμ_at_le_top, hC_sched, hstep_sched⟩ :=
    rock_radius_schedule hd hm_pos A b hnd I hbnd_I o ϵ hϵ ho_strict m
  have hM1_all : ∀ (k : ℕ) (hk : k ≤ m), d + 1 ≤ k →
      ∀ x ∈ polyhedron (Apref k hk) (bpref k hk), sqDist x o ≤ M₁ := fun k hk hdk x hx =>
    hM1_I x fun i hi => by
      let r : Fin (d + 1) := eI.symm ⟨i, hi⟩; have hmem := hx ⟨r.1, by omega⟩
      have he_r : e ⟨r.1, by omega⟩ = i := by rw [he_init r]; exact congrArg Subtype.val (eI.apply_symm_apply _)
      change A (e ⟨r.1, by omega⟩) ⬝ᵥ x ≤ b (e ⟨r.1, by omega⟩) at hmem; rwa [he_r] at hmem
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd; rcases hbnd_I with ⟨RI, hRI⟩
  have hstep_rec : ∀ (s : ℕ) (hs : d + 1 + s ≤ m),
      ∃ a_s : Fin (d + 1 + s) → ℚ,
        let Q_s := rockPolyhedron (Apref (d + 1 + s) hs) a_s (bpref (d + 1 + s) hs)
        IsBoundedPoly Q_s ∧ IsSimpleHSystem (rockMatrix (Apref (d + 1 + s) hs) a_s) (rockRhs (bpref (d + 1 + s) hs)) ∧
        Fin.snoc o 1 ∈ Q_s.extremePoints ℚ ∧ (∀ v ∈ Q_s.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
        (∀ v ∈ Q_s.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1)) ∧
        (∀ v ∈ Q_s.extremePoints ℚ, v (Fin.last d) ≠ 0 →
          ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q_s v (Fin.snoc o 1) p ∧ p.length - 1 ≤ s) ∧
        (∀ i : Fin (d + 1 + s),
          0 < a_s i ∧ a_s i ≤ (bpref (d + 1 + s) hs i - (Apref (d + 1 + s) hs i) ⬝ᵥ o)) := by
    intro s; induction s with
    | zero =>
      intro hs0
      have hbnd0 : IsBoundedPoly (polyhedron (Apref (d + 1 + 0) hs0) (bpref (d + 1 + 0) hs0)) :=
        ⟨RI, fun x hx => hRI x fun i hi => by
          let r : Fin (d + 1) := eI.symm ⟨i, hi⟩; have hmem := hx r
          have he_r : e ⟨r.1, by omega⟩ = i := by rw [he_init r]; exact congrArg Subtype.val (eI.apply_symm_apply _)
          change A (e ⟨r.1, by omega⟩) ⬝ᵥ x ≤ b (e ⟨r.1, by omega⟩) at hmem; rwa [he_r] at hmem⟩
      have ho0 : ∀ i : Fin (d + 1 + 0), Apref (d + 1 + 0) hs0 i ⬝ᵥ o < bpref (d + 1 + 0) hs0 i :=
        fun i => ho_strict (e ⟨i.1, by omega⟩)
      obtain ⟨hbnd_q0, hsimp_q0, htop_q0, hv_dich, hwalk_q0⟩ := simplex_base_rock hd _ _ o ho0 hbnd0
      refine ⟨fun i => bpref (d + 1 + 0) hs0 i - Apref (d + 1 + 0) hs0 i ⬝ᵥ o, hbnd_q0, hsimp_q0, htop_q0,
        fun v hv hne => by rw [hv_dich v hv hne]; exact one_pos, fun v hv hz_ne => by
          have : v = Fin.snoc o 1 := by by_contra hne; exact hz_ne (hv_dich v hv hne)
          rw [this]; exact mem_sqBall_self (hμ_at_pos 0) _, hwalk_q0, fun i => ⟨sub_pos.mpr (ho0 i), le_refl _⟩⟩
    | succ s ih =>
      intro hs1; obtain ⟨a_s, hbnd_s, hsimp_s, htop_s, hz_s, hconc_s, hwalk_s, ha_bnd_s⟩ := ih (by omega)
      let k := d + 1 + s; have hk_le : k ≤ m := by omega
      let row := A' ⟨k, hs1⟩; let rhs := b' ⟨k, hs1⟩; let μ_step : ℚ := 4 * (d : ℚ) * μ_at s
      have hμ_step_pos : 0 < μ_step := mul_pos (by positivity) (hμ_at_pos s)
      have hμ_step_le_top : μ_step ≤ μ_top := le_trans (hstep_sched s) (hμ_at_le_top (s + 1) (by omega))
      have hμ_4d : μ_step ≤ 1 / (4 * (d : ℚ)) := le_trans hμ_step_le_top hμ_top_4d
      have hslack : 0 < rhs - row ⬝ᵥ o := sub_pos.mpr (ho_strict (e ⟨k, hs1⟩))
      have hμ_2d : μ_step < 2 * (d : ℚ) * (rhs - row ⬝ᵥ o) / (l1Norm row + (rhs - row ⬝ᵥ o)) :=
        lt_of_le_of_lt hμ_step_le_top (hμ_top_2d (e ⟨k, hs1⟩))
      have hC_step : (7 * (1 + M₁) ^ 2 * sqNorm row / δ_gap ^ 2 + 1) * μ_step ^ 2 ≤ μ_at (s + 1) ^ 2 :=
        hC_sched s (e ⟨k, hs1⟩)
      have hApref_eq : Apref (d + 1 + (s + 1)) hs1 =
          Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (Apref k hk_le) row) :=
        Matrix.ext (Fin.lastCases
          (fun j => (congrFun (Fin.snoc_last (α := fun _ => Fin d → ℚ) row (Apref k hk_le)) j).symm)
          (fun r j => (congrFun (Fin.snoc_castSucc (α := fun _ => Fin d → ℚ) row (Apref k hk_le) r) j).symm))
      have hbpref_eq : bpref (d + 1 + (s + 1)) hs1 = Fin.snoc (bpref k hk_le) rhs :=
        funext (Fin.lastCases (by simp [bpref, rhs, k]) (fun r => by simp [bpref, k]))
      let fEmb : Fin k ↪ Fin m :=
        ⟨fun r => e ⟨r.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (e.injective h))⟩
      have hδ_k : ∀ u ∈ (polyhedron (Apref k hk_le) (bpref k hk_le)).extremePoints ℚ,
          rhs < row ⬝ᵥ u → rhs + δ_gap ≤ row ⬝ᵥ u := fun u hu hlt => hδ_gap fEmb u hu (e ⟨k, hs1⟩)
        (fun r hre => by have := congrArg Fin.val (e.injective hre); simp at this; omega) hlt
      have hres := rockExtension_insert_row hd (Apref k hk_le) a_s (bpref k hk_le) row rhs o μ_step M₁ δ_gap
        (μ_at (s + 1)) s hbnd_s hsimp_s htop_s hz_s (fun v hv hzn => by
          rw [show μ_step / (4 * (d : ℚ)) = μ_at s by dsimp only [μ_step]; field_simp [ne_of_gt hd_pos]]
          exact hconc_s v hv hzn)
        hwalk_s (by rw [← hApref_eq, ← hbpref_eq]; exact hnd_pref (d + 1 + (s + 1)) hs1)
        hslack hμ_step_pos hμ_4d hμ_2d (hM1_all k hk_le (by omega)) hδ_pos hδ_k (hμ_at_pos (s + 1)) hC_step
      have ha_ball := rockRow_ball_lt hd o row (rhs - row ⬝ᵥ o) μ_step hslack hμ_step_pos hμ_4d hμ_2d
      let a_next_s := Fin.snoc (α := fun _ => ℚ) a_s (aHatRow row (rhs - row ⬝ᵥ o) μ_step)
      have hsl : a_next_s (Fin.last (d + 1 + s)) = aHatRow row (rhs - row ⬝ᵥ o) μ_step :=
        Fin.snoc_last (α := fun _ => ℚ) (aHatRow row (rhs - row ⬝ᵥ o) μ_step) a_s
      refine ⟨a_next_s, by simpa only [← hApref_eq, ← hbpref_eq] using hres.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.2.2.1,
        by simpa only [← hApref_eq, ← hbpref_eq] using hres.2.2.2.2.2, Fin.lastCases (by
          change 0 < a_next_s (Fin.last (d + 1 + s)) ∧ a_next_s (Fin.last (d + 1 + s)) ≤ rhs - row ⬝ᵥ o
          rw [hsl]; exact ⟨ha_ball.1, ha_ball.2.1.le⟩) (fun r => by
          change 0 < a_next_s r.castSucc ∧ a_next_s r.castSucc ≤ bpref k hk_le r - Apref k hk_le r ⬝ᵥ o
          dsimp only [a_next_s]; rw [Fin.snoc_castSucc]; exact ha_bnd_s r)⟩
  have hs_m : d + 1 + (m - (d + 1)) ≤ m := by omega
  obtain ⟨a_m_raw, hbnd_m, hsimp_m, htop_m, hz_m, hconc_m, hwalk_m, ha_bnd_m⟩ := hstep_rec (m - (d + 1)) hs_m
  let ef : Fin (d + 1 + (m - (d + 1))) ≃ Fin m := (finCongr (by omega)).trans e
  let a : Fin m → ℚ := fun i => a_m_raw (ef.symm i)
  have ha_ef : (fun r => a (ef r)) = a_m_raw := funext fun r => by dsimp only [a]; rw [ef.symm_apply_apply]
  have hA_ef : (Matrix.of fun r => A (ef r)) = Apref (d + 1 + (m - (d + 1))) hs_m := by
    ext r j; change A (e ((finCongr (by omega)) r)) j = A (e ⟨r.1, by omega⟩) j; rfl
  have hb_ef : (fun r => b (ef r)) = bpref (d + 1 + (m - (d + 1))) hs_m := rfl
  have hQ_eq_raw : rockPolyhedron A a b =
      rockPolyhedron (Apref (d + 1 + (m - (d + 1))) hs_m) a_m_raw (bpref (d + 1 + (m - (d + 1))) hs_m) := by
    rw [← rockPolyhedron_reindex ef A a b, hA_ef, ha_ef, hb_ef]
  have hsimp_full : IsSimpleHSystem (rockMatrix A a) (rockRhs b) :=
    isSimpleHSystem_rock_reindex ef A a b (by rwa [hA_ef, ha_ef, hb_ef])
  have hstrict_rock : ∀ r : Fin (m + 1), rockMatrix A a r ⬝ᵥ Fin.snoc o (1 / 2) < rockRhs b r := Fin.lastCases
    (by rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add]; simp only [rockRhs, Fin.snoc_last]; norm_num)
    fun i => by
      rw [rockMatrix_castSucc, dotProduct_snoc]; simp only [rockRhs, Fin.snoc_castSucc]
      have ha_i := ha_bnd_m (ef.symm i)
      have hAi : Apref (d + 1 + (m - (d + 1))) hs_m (ef.symm i) = A i := by
        rw [← hA_ef]; change A (ef (ef.symm i)) = A i; rw [ef.apply_symm_apply]
      have hbi : bpref (d + 1 + (m - (d + 1))) hs_m (ef.symm i) = b i := by
        rw [← hb_ef]; change b (ef (ef.symm i)) = b i; rw [ef.apply_symm_apply]
      rw [hAi, hbi] at ha_i; have : a i = a_m_raw (ef.symm i) := rfl; linarith [ho_strict i]
  obtain ⟨r_rock, hr_rock_pos, hball_rock⟩ :=
    sqBall_subset_polyhedron_of_strict (rockMatrix A a) (rockRhs b) (Fin.snoc o (1 / 2)) hstrict_rock
  have hbnd_full : IsBoundedPoly (rockPolyhedron A a b) := by rw [hQ_eq_raw]; exact hbnd_m
  have hsimp_poly : IsSimplePolytope (rockPolyhedron A a b) :=
    isSimplePolytope_of_simpleHSystem (by omega : 1 ≤ d + 1) ⟨_, r_rock, hr_rock_pos, hball_rock⟩ hbnd_full hsimp_full
  have hconc_full : IsEpsConcentratedSq A b a ϵ o 1 :=
    ⟨hϵ, one_pos, hball, hQ_eq_raw ▸ htop_m, fun v hv hne => hz_m v (hQ_eq_raw ▸ hv) hne, fun v hv hzn =>
      lt_of_lt_of_le (hconc_m v (hQ_eq_raw ▸ hv) hzn) (show μ_at (m - (d + 1)) ^ 2 ≤ ϵ ^ 2 by
        rw [sq, sq]; exact mul_self_le_mul_self (hμ_at_pos _).le
          (le_trans (hμ_at_le_top _ (by omega)) hμ_top_eps))⟩
  have hdiam : PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) := by
    have h1 := polyDiamLe_z0_to_top hbnd_full hsimp_full (top := Fin.snoc o 1) (L := m - (d + 1))
      fun v hv hzn => by
        obtain ⟨p, hp, hlen⟩ := hwalk_m v (hQ_eq_raw ▸ hv) hzn; exact ⟨p, hQ_eq_raw.symm ▸ hp, hlen⟩
    rwa [show 2 * (m - (d + 1) + 1) = 2 * (m - d) by omega] at h1
  exact ⟨a, hsimp_poly, hconc_full, hdiam⟩

/-- **Corollary 2.8:** Every bounded, totally non-degenerate rational system `Ax ≤ b` with `1 ≤ d`
and `sqBall ϵ o ⊆ P` (`0 < ϵ`) admits a simple `ϵ`-concentrated rock extension `Q` of diameter
at most `2 * (m - d)`. -/
theorem corollary2_8 {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (ht : IsTotallyNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (o : Fin d → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧ IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * (m - d)) := by
  have hnd := isNonDegenerateSystem_of_totally ht
  have ho : ∀ i : Fin m, A i ⬝ᵥ o < b i := fun i =>
    (sqBall_subset_polyhedron_row_bounds hϵ hball i (hnd.2.1 i)).1
  exact theorem2_7 hd A b (prop2_4_totallyNonDegenerate_simplexContaining hd ht hbnd ho)
    o ϵ hϵ hball

/-- Graph diameter bound monotonicity: `N ≤ M` relaxes `PolyDiamLe P N` to `PolyDiamLe P M`. -/
theorem polyDiamLe_mono {d : ℕ} {P : Set (Fin d → ℚ)} {N M : ℕ} (hNM : N ≤ M)
    (h : PolyDiamLe P N) : PolyDiamLe P M := fun u v hu hv =>
  let ⟨p, hp, hlen⟩ := h u v hu hv; ⟨p, hp, le_trans hlen hNM⟩

end RockExtensions

end PNP.KaibelKukharenko24RockBaseCore
