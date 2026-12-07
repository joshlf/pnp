/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Bakry–Émery Curvature `CD(K, n)`: Lichnerowicz Gap and Diameter Bounds

This module formalizes the discrete Bakry–Émery calculus on finite weighted graphs `(V, w, m)`,
the sharp finite-dimensional Lichnerowicz spectral gap bound under `CD(K, n)` (`n > 1`), the
discrete heat semigroup `P_t = exp(t Δ)`, Bakry–Émery gradient estimates along the heat flow, and
the Liu–Münch–Peyerimhoff (`LMP '18`) diameter bounds — carefully separating the resistance-metric
(intrinsic `Γ(f) ≤ 1`) diameter bound `diam_ρ(G) ≤ π √(n / K)` from the combinatorial graph-metric
bounds that include the vertex-degree factor `Deg_max`.

1. **Weighted Graphs, `Δ`, `Γ`, `Γ₂`, and Integrated Bochner (`Sections 1–2`):**
   - Formalizes finite weighted graphs with positive vertex measure (`WGraph V`), Laplacian
     `WGraph.lap`, carré du champ `WGraph.gam`, iterated carré du champ `WGraph.gam2`, integration
     by parts (`WGraph.integ_mul_lap`), and the integrated Bochner identity
     `∫ Γ₂(f) dm = ∫ (Δf)² dm` (`WGraph.integ_gam2`).
2. **Curvature–Dimension `CD(K, n)` and Sharp Lichnerowicz Gap (`Sections 3–4`):**
   - Defines pointwise/global finite-dimensional curvature `WGraph.CDAt`, `WGraph.CD`, and
     infinite-dimensional curvature `WGraph.CDInf`, with monotonicity in `(K, n)`.
   - Proves the sharp finite-dimensional Lichnerowicz eigenvalue bound `n K / (n - 1) ≤ lam` for
     every non-constant eigenfunction under `CD(K, n)` with `n > 1` (`WGraph.lichnerowicz_eigen`),
     and proves the matching global Poincaré inequality `WGraph.lichnerowicz_poincare` on connected
     graphs via a self-contained compact-sphere variational principle (`WGraph.exists_poincare_eigen`,
     without invoking the finite-dimensional spectral theorem).
3. **Heat Semigroup, Exponential `L²` Decay, and Gradient Estimates (`Sections 5–7`):**
   - Constructs `WGraph.heat t = NormedSpace.exp (t • G.lapL)` and proves the semigroup law,
     positivity / maximum principle (`WGraph.heat_pos`, `WGraph.heat_le_const`), Jensen's
     inequality (`WGraph.heat_sq_le`), symmetry (`WGraph.integ_heat_mul`), exponential `L²` and
     oscillation decay (`WGraph.integ_sq_heat_le`, `WGraph.heat_osc_le`), and the Bakry–Émery
     gradient estimates `WGraph.gam_heat_le` (for `CD(K, ∞)`) and `WGraph.gam_heat_le_of_CD` (for
     finite-dimensional `CD(K, n)`).
4. **Diameter Bounds (`LMP '18`) and Exact Metric Scope (`Section 8`):**
   - **Resistance-metric (`Γ(f) ≤ 1`) `LMP '18` diameter bound:** Under `CD(K, n)` with `K > 0`,
     `n > 0` on a connected graph, every `f` with `Γ(f) ≤ 1` satisfies
     `|f x - f y| ≤ π √(n / K)` (`WGraph.abs_sub_le_of_CD`), hence the intrinsic resistance-type
     distance `WGraph.resDist G x y := sup { |f x - f y| | ∀ z, Γ(f)(z) ≤ 1 }` satisfies
     `resDist G x y ≤ π √(n / K)` (`WGraph.resDist_le_of_CD`).
   - **Combinatorial graph-metric diameter bounds:** Because an edge-wise `1`-Lipschitz function
     only satisfies `Γ(f) ≤ Deg_max / 2` (`WGraph.sq_sub_le_of_gam_le_one`), the corresponding
     combinatorial graph-distance bounds carry the degree factor: `diam_d ≤ π √(n / K) √(D / 2)`
     under `CD(K, n)` (`WGraph.diam_le_of_CD`) and `diam_d ≤ 2 D / K` under `CD(K, ∞)`
     (`WGraph.diam_le_of_CDInf`, `WGraph.dist_le_of_CDInf`).
5. **Dimension Trade-Off, Complete Graphs, and Concrete Witnesses (`Sections 9–10`):**
   - Proves the finite-dimensional trade-off `WGraph.CDInf.toCD` (`CD(K, ∞)` with `deg ≤ D`
     implies `CD(K - 2 D / n, n)`), automorphism invariance (`WGraph.CDInf_of_transitive`), and
     the complete-graph curvature `CD((|V| + 2) / 2, ∞)` (`WGraph.complete_CDInf`).
   - Exhibits concrete verified witnesses: `K_2` attaining sharp Lichnerowicz equality
     `n K / (n - 1) = 2 = μ₂` for all `n > 1` (`WGraph.k2_lichnerowicz_sharp`), `K_4`
     (`WGraph.k4_curvature_witnesses`), and the normalized `3`-cube `Q_3` with sharp `CD(2/3, ∞)`,
     finite-dimensional `CD(1/3, 6)`, and sharp combinatorial diameter bound `2 · 1 / (2/3) = 3`
     (`WGraph.graphQ3_curvature_witnesses`, `WGraph.graphQ3_diameter_sharp`), plus choice-free
     kernel `decide` witnesses (`WGraph.q3_decide_witnesses`).

## References & Prior Art

- Shiping Liu, Florentin Münch, and Norbert Peyerimhoff (2018), *Bakry–Émery curvature and
  diameter bounds on graphs*, *Calculus of Variations and Partial Differential Equations*
  57(2):Article 67 (`doi:10.1007/s00526-018-1334-x`).
- Florentin Münch (2017), *Remarks on curvature dimension conditions on graphs*, *Calculus of
  Variations and Partial Differential Equations* 56(1):Article 11
  (`doi:10.1007/s00526-016-1104-6`).
- Bo'az Klartag, Gady Kozma, Peter Ralli, and Prasad Tetali (2016), *Discrete Curvature and
  Abelian Groups*, *Canadian Journal of Mathematics* 68(3):655–674
  (`doi:10.4153/CJM-2015-046-8`).
- Prior Lean 4 work credited: https://github.com/TauCetiProject/TauCeti
  (`Lichnerowicz/Basic.lean`, `Lichnerowicz/Equality.lean`, `MarkovChain/Cheeger.lean`) and
  https://github.com/google-deepmind/formal-papers (`GraphCurvature/BakryEmery.lean`,
  `GraphCurvature/AbelianBuser.lean`).
-/

set_option autoImplicit false

namespace PNP.FiniteDimBakryEmeryLichnerowiczCore

open Finset

/-! ## Section 1: Weighted graphs, Laplacian, `Γ`, and `Γ₂` -/

/-- A finite **weighted graph with vertex measure** `(V, w, m)`: symmetric nonnegative edge
weights `w x y` and a strictly positive vertex measure `m x`. The choice `m ≡ 1` gives the
combinatorial (non-normalized) Laplacian and `m x = ∑ y, w x y` the normalized one. -/
structure WGraph (V : Type) [Fintype V] where
  -- Symmetric edge weights (`w x y = 0` encodes a non-edge).
  w : V → V → ℝ
  -- Vertex measure.
  m : V → ℝ
  -- Edge weights are symmetric.
  w_symm : ∀ x y, w x y = w y x
  -- Edge weights are nonnegative.
  w_nonneg : ∀ x y, 0 ≤ w x y
  -- The vertex measure is strictly positive.
  m_pos : ∀ x, 0 < m x

namespace WGraph

variable {V : Type} [Fintype V] (G : WGraph V)

/-- Graph Laplacian `Δf(x) = (1 / m(x)) ∑_y w(x, y) (f(y) - f(x))`. -/
noncomputable def lap (f : V → ℝ) (x : V) : ℝ :=
  (∑ y, G.w x y * (f y - f x)) / G.m x

/-- Carré du champ `Γ(f, g)(x) = (1 / (2 m(x))) ∑_y w(x, y) (f(y) - f(x)) (g(y) - g(x))`. -/
noncomputable def gam (f g : V → ℝ) (x : V) : ℝ :=
  (∑ y, G.w x y * ((f y - f x) * (g y - g x))) / (2 * G.m x)

/-- Iterated carré du champ `Γ₂(f) = (1/2) Δ Γ(f, f) - Γ(f, Δf)`. -/
noncomputable def gam2 (f : V → ℝ) (x : V) : ℝ :=
  G.lap (G.gam f f) x / 2 - G.gam f (G.lap f) x

/-- Integral `∫ f dm = ∑_x m(x) f(x)` against the vertex measure. -/
noncomputable def integ (f : V → ℝ) : ℝ := ∑ x, G.m x * f x

/-- Dirichlet energy `ℰ(f) = ∫ Γ(f, f) dm = (1/2) ∑_{x, y} w(x, y) (f(y) - f(x))²`. -/
noncomputable def energy (f : V → ℝ) : ℝ := G.integ (G.gam f f)

/-- Weighted vertex degree `Deg(x) = (1 / m(x)) ∑_y w(x, y)`. -/
noncomputable def deg (x : V) : ℝ := (∑ y, G.w x y) / G.m x

/-- The vertex measure never vanishes. -/
theorem m_ne_zero (x : V) : G.m x ≠ 0 := (G.m_pos x).ne'

/-- Weighted degrees are nonnegative. -/
theorem deg_nonneg (x : V) : 0 ≤ G.deg x :=
  div_nonneg (Finset.sum_nonneg fun y _ => G.w_nonneg x y) (G.m_pos x).le

/-- Clearing the measure denominator in the Laplacian. -/
theorem m_mul_lap (f : V → ℝ) (x : V) : G.m x * G.lap f x = ∑ y, G.w x y * (f y - f x) := by
  unfold lap
  exact mul_div_cancel₀ _ (G.m_ne_zero x)

/-- Clearing the measure denominator in `Γ`. -/
theorem m_mul_gam (f g : V → ℝ) (x : V) :
    G.m x * G.gam f g x = (∑ y, G.w x y * ((f y - f x) * (g y - g x))) / 2 := by
  unfold gam
  have hm := G.m_ne_zero x
  field_simp

/-- The Laplacian is additive. -/
theorem lap_add (f g : V → ℝ) (x : V) :
    G.lap (fun z => f z + g z) x = G.lap f x + G.lap g x := by
  simp only [lap]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The Laplacian is homogeneous. -/
theorem lap_smul (c : ℝ) (f : V → ℝ) (x : V) : G.lap (fun z => c * f z) x = c * G.lap f x := by
  simp only [lap]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Constants are harmonic. -/
theorem lap_const (c : ℝ) (x : V) : G.lap (fun _ => c) x = 0 := by
  simp [lap]

/-- `Γ` is symmetric. -/
theorem gam_comm (f g : V → ℝ) (x : V) : G.gam f g x = G.gam g f x := by
  simp only [gam]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `Γ(f, f) ≥ 0` pointwise. -/
theorem gam_self_nonneg (f : V → ℝ) (x : V) : 0 ≤ G.gam f f x := by
  unfold gam
  have hm := G.m_pos x
  exact div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (G.w_nonneg x y) (mul_self_nonneg _))
    (by linarith)

/-- `Γ` is additive in its second argument. -/
theorem gam_add_right (f g h : V → ℝ) (x : V) :
    G.gam f (fun z => g z + h z) x = G.gam f g x + G.gam f h x := by
  simp only [gam]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `Γ` is homogeneous in its second argument. -/
theorem gam_smul_right (c : ℝ) (f g : V → ℝ) (x : V) :
    G.gam f (fun z => c * g z) x = c * G.gam f g x := by
  simp only [gam]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `Γ(f, -g) = -Γ(f, g)`. -/
theorem gam_neg_right (f g : V → ℝ) (x : V) : G.gam f (fun z => -g z) x = -G.gam f g x := by
  have h := G.gam_smul_right (-1) f g x
  simp only [neg_one_mul] at h
  exact h

/-- Scaling both arguments of `Γ` scales it quadratically. -/
theorem gam_smul_smul (c : ℝ) (f : V → ℝ) (x : V) :
    G.gam (fun z => c * f z) (fun z => c * f z) x = c ^ 2 * G.gam f f x := by
  simp only [gam]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Quadratic expansion of `Γ` along a line `f + ε h`. -/
theorem gam_add_smul_self (f h : V → ℝ) (ε : ℝ) (x : V) :
    G.gam (fun z => f z + ε * h z) (fun z => f z + ε * h z) x =
      G.gam f f x + 2 * ε * G.gam f h x + ε ^ 2 * G.gam h h x := by
  have key : ∑ y, G.w x y * ((f y + ε * h y - (f x + ε * h x)) * (f y + ε * h y - (f x + ε * h x))) =
      ∑ y, G.w x y * ((f y - f x) * (f y - f x)) +
        2 * ε * ∑ y, G.w x y * ((f y - f x) * (h y - h x)) +
          ε ^ 2 * ∑ y, G.w x y * ((h y - h x) * (h y - h x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [gam]
  rw [key]
  ring

/-- Leibniz rule defect: `Δ(f g) = f Δg + g Δf + 2 Γ(f, g)`. -/
theorem lap_mul (f g : V → ℝ) (x : V) :
    G.lap (fun z => f z * g z) x = f x * G.lap g x + g x * G.lap f x + 2 * G.gam f g x := by
  have key : ∑ y, G.w x y * (f y * g y - f x * g x) =
      f x * ∑ y, G.w x y * (g y - g x) + g x * ∑ y, G.w x y * (f y - f x) +
        ∑ y, G.w x y * ((f y - f x) * (g y - g x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hm := G.m_ne_zero x
  simp only [lap, gam]
  rw [key]
  field_simp

/-- Cauchy–Schwarz for the Laplacian: `(Δf)² ≤ 2 Deg · Γ(f, f)` pointwise. -/
theorem lap_sq_le (f : V → ℝ) (x : V) : G.lap f x ^ 2 ≤ 2 * G.deg x * G.gam f f x := by
  have hm := G.m_pos x
  have hcs : (∑ y, G.w x y * (f y - f x)) ^ 2 ≤
      (∑ y, G.w x y) * ∑ y, G.w x y * ((f y - f x) * (f y - f x)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun y => Real.sqrt (G.w x y)) (fun y => Real.sqrt (G.w x y) * (f y - f x))
    have e1 : ∀ y, Real.sqrt (G.w x y) * (Real.sqrt (G.w x y) * (f y - f x)) =
        G.w x y * (f y - f x) := by
      intro y
      rw [← mul_assoc, Real.mul_self_sqrt (G.w_nonneg x y)]
    have e2 : ∀ y, Real.sqrt (G.w x y) ^ 2 = G.w x y := fun y => Real.sq_sqrt (G.w_nonneg x y)
    have e3 : ∀ y, (Real.sqrt (G.w x y) * (f y - f x)) ^ 2 =
        G.w x y * ((f y - f x) * (f y - f x)) := by
      intro y
      rw [mul_pow, e2]
      ring
    simp only [e1, e2, e3] at h
    exact h
  have hrw : 2 * G.deg x * G.gam f f x =
      ((∑ y, G.w x y) * ∑ y, G.w x y * ((f y - f x) * (f y - f x))) / G.m x ^ 2 := by
    unfold deg gam
    field_simp
  rw [hrw]
  unfold lap
  rw [div_pow]
  gcongr

/-! ## Section 2: Integration by parts and the integrated `Γ₂` identity -/

/-- The integral is additive. -/
theorem integ_add (f g : V → ℝ) : G.integ (fun x => f x + g x) = G.integ f + G.integ g := by
  unfold integ
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The integral is subtractive. -/
theorem integ_sub (f g : V → ℝ) : G.integ (fun x => f x - g x) = G.integ f - G.integ g := by
  unfold integ
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The integral is homogeneous. -/
theorem integ_smul (c : ℝ) (f : V → ℝ) : G.integ (fun x => c * f x) = c * G.integ f := by
  unfold integ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The integral of a pointwise nonnegative function is nonnegative. -/
theorem integ_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ G.integ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (G.m_pos x).le (h x)

/-- The integral is monotone. -/
theorem integ_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : G.integ f ≤ G.integ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (G.m_pos x).le

/-- A function with vanishing `L²(m)` norm vanishes identically. -/
theorem eq_zero_of_integ_sq_eq_zero {f : V → ℝ} (h : G.integ (fun x => f x ^ 2) = 0) :
    ∀ x, f x = 0 := by
  intro x
  unfold integ at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (G.m_pos y).le (sq_nonneg (f y)))).1 h x (Finset.mem_univ x)
  have h2 : f x ^ 2 = 0 := (mul_eq_zero.1 h1).resolve_left (G.m_ne_zero x)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

/-- The Dirichlet energy is nonnegative. -/
theorem energy_nonneg (f : V → ℝ) : 0 ≤ G.energy f :=
  G.integ_nonneg (G.gam_self_nonneg f)

/-- The Laplacian has zero integral (conservation of mass). -/
theorem integ_lap (f : V → ℝ) : G.integ (G.lap f) = 0 := by
  unfold integ
  simp only [m_mul_lap]
  have h : ∑ x, ∑ y, G.w x y * (f y - f x) = ∑ x, ∑ y, G.w y x * (f x - f y) := Finset.sum_comm
  have h2 : ∑ x, ∑ y, G.w y x * (f x - f y) = -∑ x, ∑ y, G.w x y * (f y - f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [G.w_symm y x]
    ring
  linarith

/-- **Green's formula / integration by parts:** `∫ g Δf dm = -∫ Γ(f, g) dm`. -/
theorem integ_mul_lap (f g : V → ℝ) :
    G.integ (fun x => g x * G.lap f x) = -G.integ (G.gam f g) := by
  unfold integ
  have hL : ∀ x, G.m x * (g x * G.lap f x) = ∑ y, G.w x y * (f y - f x) * g x := by
    intro x
    rw [mul_left_comm, m_mul_lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hR : ∀ x, G.m x * G.gam f g x =
      (∑ y, G.w x y * (f y - f x) * g y - ∑ y, G.w x y * (f y - f x) * g x) / 2 := by
    intro x
    rw [m_mul_gam, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [hL, hR]
  have hswap : ∑ x, ∑ y, G.w x y * (f y - f x) * g y =
      ∑ x, ∑ y, G.w y x * (f x - f y) * g x := Finset.sum_comm
  have hneg : ∑ x, ∑ y, G.w y x * (f x - f y) * g x =
      -∑ x, ∑ y, G.w x y * (f y - f x) * g x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [G.w_symm y x]
    ring
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  linarith

/-- The Laplacian is self-adjoint in `L²(m)`: `∫ g Δf dm = ∫ f Δg dm`. -/
theorem integ_mul_lap_symm (f g : V → ℝ) :
    G.integ (fun x => g x * G.lap f x) = G.integ (fun x => f x * G.lap g x) := by
  rw [G.integ_mul_lap f g, G.integ_mul_lap g f]
  congr 2
  funext x
  exact G.gam_comm f g x

/-- Energy as a quadratic form of the Laplacian: `ℰ(f) = -∫ f Δf dm`. -/
theorem energy_eq_neg_integ (f : V → ℝ) : G.energy f = -G.integ (fun x => f x * G.lap f x) := by
  rw [G.integ_mul_lap f f, neg_neg, energy]

/-- The energy is `2`-homogeneous. -/
theorem energy_smul (c : ℝ) (f : V → ℝ) : G.energy (fun x => c * f x) = c ^ 2 * G.energy f := by
  unfold energy
  rw [← G.integ_smul]
  congr 1
  funext x
  exact G.gam_smul_smul c f x

/-- Quadratic expansion of the energy along a line `f + ε h`. -/
theorem energy_add_smul (f h : V → ℝ) (ε : ℝ) :
    G.energy (fun x => f x + ε * h x) =
      G.energy f + 2 * ε * G.integ (G.gam f h) + ε ^ 2 * G.energy h := by
  unfold energy
  rw [← G.integ_smul, ← G.integ_smul, ← G.integ_add, ← G.integ_add]
  congr 1
  funext x
  exact G.gam_add_smul_self f h ε x

/-- **Integrated Bochner identity:** `∫ Γ₂(f) dm = ∫ (Δf)² dm`. -/
theorem integ_gam2 (f : V → ℝ) : G.integ (G.gam2 f) = G.integ (fun x => G.lap f x ^ 2) := by
  have h1 : G.integ (G.gam2 f) =
      G.integ (G.lap (G.gam f f)) / 2 - G.integ (G.gam f (G.lap f)) := by
    unfold gam2 integ
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 := G.integ_mul_lap f (G.lap f)
  rw [h1, G.integ_lap, zero_div, zero_sub, ← h2]
  unfold integ
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ## Section 3: Curvature-dimension inequalities and the Lichnerowicz eigenvalue estimate -/

/-- Pointwise Bakry–Émery **curvature-dimension inequality `CD(K, n)` at the vertex `x`**:
the quadratic form `f ↦ Γ₂(f)(x) - K Γ(f)(x) - (1/n) (Δf(x))²` is positive semidefinite. -/
def CDAt (K n : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, G.lap f x ^ 2 / n + K * G.gam f f x ≤ G.gam2 f x

/-- Global curvature-dimension inequality `CD(K, n)`: `CDAt K n x` at every vertex. -/
def CD (K n : ℝ) : Prop := ∀ x, G.CDAt K n x

/-- Dimension-free curvature bound `CD(K, ∞)`: `Γ₂(f) ≥ K Γ(f)` pointwise. -/
def CDInf (K : ℝ) : Prop := ∀ (f : V → ℝ) (x : V), K * G.gam f f x ≤ G.gam2 f x

variable {G} in
/-- `CD(K, n)` with `0 < n` implies the dimension-free bound `CD(K, ∞)`. -/
theorem CD.toCDInf {K n : ℝ} (hn : 0 < n) (h : G.CD K n) : G.CDInf K := by
  intro f x
  have h1 := h x f
  have h2 : 0 ≤ G.lap f x ^ 2 / n := div_nonneg (sq_nonneg _) hn.le
  linarith

variable {G} in
/-- `CD(K, n)` is monotone in the dimension parameter: larger `n` is weaker. -/
theorem CD.mono_dim {K n n' : ℝ} (hn : 0 < n) (hnn' : n ≤ n') (h : G.CD K n) : G.CD K n' := by
  intro x f
  have h1 := h x f
  have h2 : G.lap f x ^ 2 / n' ≤ G.lap f x ^ 2 / n :=
    div_le_div_of_nonneg_left (sq_nonneg _) hn hnn'
  linarith

variable {G} in
/-- `CD(K, n)` is monotone in the curvature parameter: smaller `K` is weaker. -/
theorem CD.mono_curv {K K' n : ℝ} (hK : K' ≤ K) (h : G.CD K n) : G.CD K' n := by
  intro x f
  have h1 := h x f
  have h2 := mul_le_mul_of_nonneg_right hK (G.gam_self_nonneg f x)
  linarith

/-- **Lichnerowicz eigenvalue estimate under `CD(K, n)` (`1 < n`):** every nonzero eigenvalue
`lam` of `-Δ` satisfies `n K / (n - 1) ≤ lam`. -/
theorem lichnerowicz_eigen {K n lam : ℝ} (hn : 1 < n) (hCD : G.CD K n) {f : V → ℝ}
    (hf : ∀ x, G.lap f x = -lam * f x) (hne : ∃ x, f x ≠ 0) (hlam : lam ≠ 0) :
    n * K / (n - 1) ≤ lam := by
  have hN0 : 0 ≤ G.integ (fun x => f x ^ 2) := G.integ_nonneg fun x => sq_nonneg _
  have hNpos : 0 < G.integ (fun x => f x ^ 2) := by
    refine lt_of_le_of_ne hN0 fun h0 => ?_
    obtain ⟨x, hx⟩ := hne
    exact hx (G.eq_zero_of_integ_sq_eq_zero h0.symm x)
  have hlapsq : G.integ (fun x => G.lap f x ^ 2) = lam ^ 2 * G.integ (fun x => f x ^ 2) := by
    rw [← G.integ_smul]
    congr 1
    funext x
    rw [hf x]
    ring
  have henergy : G.energy f = lam * G.integ (fun x => f x ^ 2) := by
    have h1 : G.integ (fun x => f x * G.lap f x) = -lam * G.integ (fun x => f x ^ 2) := by
      rw [← G.integ_smul]
      congr 1
      funext x
      rw [hf x]
      ring
    rw [G.energy_eq_neg_integ, h1]
    ring
  have hint : G.integ (fun x => G.lap f x ^ 2 / n + K * G.gam f f x) ≤ G.integ (G.gam2 f) :=
    G.integ_mono fun x => hCD x f
  have hsplit : G.integ (fun x => G.lap f x ^ 2 / n + K * G.gam f f x) =
      G.integ (fun x => G.lap f x ^ 2) / n + K * G.energy f := by
    rw [G.integ_add, G.integ_smul, energy]
    congr 1
    rw [div_eq_inv_mul, ← G.integ_smul]
    congr 1
    funext x
    ring
  rw [hsplit, G.integ_gam2, hlapsq, henergy] at hint
  have hlam_nonneg : 0 ≤ lam := by
    have h1 := G.energy_nonneg f
    rw [henergy] at h1
    exact nonneg_of_mul_nonneg_left h1 hNpos
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam)
  have hn0 : 0 < n := by linarith
  set N := G.integ (fun x => f x ^ 2) with hNdef
  have h3 : lam / n + K ≤ lam := by
    have h4 : (lam * N) * (lam / n + K) ≤ (lam * N) * lam := by
      have e1 : (lam * N) * (lam / n + K) = lam ^ 2 * N / n + K * (lam * N) := by
        field_simp
      have e2 : (lam * N) * lam = lam ^ 2 * N := by ring
      rw [e1, e2]
      exact hint
    exact le_of_mul_le_mul_left h4 (mul_pos hlam_pos hNpos)
  rw [div_le_iff₀ (by linarith)]
  have h5 : lam / n * n = lam := div_mul_cancel₀ lam hn0.ne'
  nlinarith

/-! ## Section 4: Connectivity, Poincaré inequalities, and the variational principle -/

/-- Path connectivity of the weighted graph along edges of positive weight. -/
def Connected : Prop := ∀ x y : V, Relation.ReflTransGen (fun a b => 0 < G.w a b) x y

variable {G} in
/-- On a connected graph, a function that is constant along every edge is constant. -/
theorem Connected.eq_of_edge_eq (hc : G.Connected) {f : V → ℝ}
    (hf : ∀ x y, 0 < G.w x y → f x = f y) (x y : V) : f x = f y := by
  have h := hc x y
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

/-- Conversely, if every edge-constant function is constant then the graph is connected. -/
theorem connected_of_edge_const (h : ∀ f : V → ℝ, (∀ x y, 0 < G.w x y → f x = f y) →
    ∀ x y, f x = f y) : G.Connected := by
  classical
  intro x y
  set f : V → ℝ := fun z => if Relation.ReflTransGen (fun a b => 0 < G.w a b) x z then 1 else 0
    with hfdef
  have hedge : ∀ a b, 0 < G.w a b → f a = f b := by
    intro a b hab
    have hba : 0 < G.w b a := by rw [G.w_symm b a]; exact hab
    by_cases ha : Relation.ReflTransGen (fun a b => 0 < G.w a b) x a
    · have hb : Relation.ReflTransGen (fun a b => 0 < G.w a b) x b := ha.tail hab
      simp only [hfdef, ha, hb, ite_true]
    · have hb : ¬Relation.ReflTransGen (fun a b => 0 < G.w a b) x b := fun hb => ha (hb.tail hba)
      simp only [hfdef, ha, hb, ite_false]
  have hxy := h f hedge x y
  by_contra hcon
  have hx : f x = 1 := by simp only [hfdef, Relation.ReflTransGen.refl, ite_true]
  have hy : f y = 0 := by simp only [hfdef, hcon, ite_false]
  rw [hx, hy] at hxy
  exact one_ne_zero hxy

/-- A function of zero Dirichlet energy is constant along every edge of positive weight. -/
theorem eq_of_energy_eq_zero {f : V → ℝ} (h : G.energy f = 0) {x y : V} (hw : 0 < G.w x y) :
    f x = f y := by
  unfold energy integ at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_nonneg (G.m_pos z).le (G.gam_self_nonneg f z))).1 h x (Finset.mem_univ x)
  have h2 : G.gam f f x = 0 := (mul_eq_zero.1 h1).resolve_left (G.m_ne_zero x)
  unfold gam at h2
  have hm : (2 * G.m x) ≠ 0 := mul_ne_zero two_ne_zero (G.m_ne_zero x)
  have h3 : ∑ y, G.w x y * ((f y - f x) * (f y - f x)) = 0 :=
    (div_eq_zero_iff.1 h2).resolve_right hm
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_nonneg (G.w_nonneg x z) (mul_self_nonneg (f z - f x)))).1 h3 y
      (Finset.mem_univ y)
  have h5 : (f y - f x) * (f y - f x) = 0 := (mul_eq_zero.1 h4).resolve_left hw.ne'
  have h6 : f y - f x = 0 := mul_self_eq_zero.1 h5
  linarith

variable {G} in
/-- On a connected graph, a mean-zero function of zero energy vanishes identically. -/
theorem Connected.eq_zero_of_energy_eq_zero (hc : G.Connected) {f : V → ℝ}
    (hE : G.energy f = 0) (hmean : G.integ f = 0) (x : V) : f x = 0 := by
  have hconst : ∀ y, f y = f x := fun y =>
    hc.eq_of_edge_eq (fun a b hab => G.eq_of_energy_eq_zero hE hab) y x
  have h1 : G.integ f = f x * ∑ y, G.m y := by
    unfold integ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hconst y]; ring
  have hpos : 0 < ∑ y, G.m y :=
    Finset.sum_pos (fun y _ => G.m_pos y) ⟨x, Finset.mem_univ x⟩
  rw [hmean] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hpos.ne'

/-- **Poincaré inequality with constant `c`** (spectral gap `≥ c` in variational form):
`c ∫ f² dm ≤ ℰ(f)` for every `f` with `∫ f dm = 0`. -/
def Poincare (c : ℝ) : Prop :=
  ∀ f : V → ℝ, G.integ f = 0 → c * G.integ (fun x => f x ^ 2) ≤ G.energy f

variable {G} in
/-- A Poincaré inequality persists for smaller constants. -/
theorem Poincare.mono {c c' : ℝ} (h : G.Poincare c) (hc : c' ≤ c) : G.Poincare c' := by
  intro f hf
  have h1 := h f hf
  have h2 : 0 ≤ G.integ (fun x => f x ^ 2) := G.integ_nonneg fun x => sq_nonneg _
  nlinarith

variable {G} in
/-- A Poincaré constant is a lower bound for every eigenvalue of `-Δ` with a mean-zero
eigenfunction. -/
theorem Poincare.le_eigenvalue {c lam : ℝ} (h : G.Poincare c) {f : V → ℝ}
    (hmean : G.integ f = 0) (hne : ∃ x, f x ≠ 0) (hf : ∀ x, G.lap f x = -lam * f x) :
    c ≤ lam := by
  have hNpos : 0 < G.integ (fun x => f x ^ 2) := by
    refine lt_of_le_of_ne (G.integ_nonneg fun x => sq_nonneg _) fun h0 => ?_
    obtain ⟨x, hx⟩ := hne
    exact hx (G.eq_zero_of_integ_sq_eq_zero h0.symm x)
  have h1 : G.integ (fun x => f x * G.lap f x) = -lam * G.integ (fun x => f x ^ 2) := by
    rw [← G.integ_smul]
    congr 1
    funext x
    rw [hf x]
    ring
  have h2 := h f hmean
  rw [G.energy_eq_neg_integ, h1] at h2
  have h3 : c * G.integ (fun x => f x ^ 2) ≤ lam * G.integ (fun x => f x ^ 2) := by linarith
  exact le_of_mul_le_mul_right h3 hNpos

/-- The Dirichlet energy is a continuous function of its argument. -/
theorem continuous_energy : Continuous fun f : V → ℝ => G.energy f := by
  unfold energy integ gam
  fun_prop

/-- **Existence of an optimal Poincaré constant realized by an eigenfunction.** Either there is
an eigenpair `(f₀, lam₀)` of `-Δ` with `f₀` nonzero and mean-zero such that `lam₀` is a Poincaré
constant, or every mean-zero function vanishes (the degenerate one-vertex situation). The proof
minimizes the energy over the compact unit sphere of mean-zero functions and derives the
Euler–Lagrange eigen-equation, with no appeal to the spectral theorem. -/
theorem exists_poincare_eigen :
    (∃ (f₀ : V → ℝ) (lam₀ : ℝ), G.integ f₀ = 0 ∧ (∃ x, f₀ x ≠ 0) ∧
      (∀ x, G.lap f₀ x = -lam₀ * f₀ x) ∧ G.Poincare lam₀) ∨
      (∀ g : V → ℝ, G.integ g = 0 → ∀ x, g x = 0) := by
  classical
  have hc1 : Continuous fun f : V → ℝ => G.integ f := by
    unfold integ
    fun_prop
  have hc2 : Continuous fun f : V → ℝ => G.integ (fun x => f x ^ 2) := by
    unfold integ
    fun_prop
  have hc3 : Continuous fun f : V → ℝ => G.energy f := G.continuous_energy
  set S : Set (V → ℝ) := {f | G.integ f = 0 ∧ G.integ (fun x => f x ^ 2) = 1} with hS
  have hSclosed : IsClosed S :=
    (isClosed_eq hc1 continuous_const).and (isClosed_eq hc2 continuous_const)
  have hSbdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    have hR : 0 ≤ ∑ x, (1 + 1 / G.m x) :=
      Finset.sum_nonneg fun x _ => by have := G.m_pos x; positivity
    refine ⟨∑ x, (1 + 1 / G.m x), fun f hf => (pi_norm_le_iff_of_nonneg hR).2 fun x => ?_⟩
    have hmx := G.m_pos x
    have hx : G.m x * f x ^ 2 ≤ 1 := by
      rw [← hf.2]
      unfold integ
      exact Finset.single_le_sum (f := fun y => G.m y * f y ^ 2)
        (fun y _ => mul_nonneg (G.m_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
    have hx2 : f x ^ 2 ≤ 1 / G.m x := by
      rw [le_div_iff₀ hmx]
      linarith
    have hx3 : |f x| ≤ 1 + 1 / G.m x := by
      have hpos : 0 < 1 / G.m x := by positivity
      rcases le_or_gt |f x| 1 with h1 | h1
      · linarith
      · have h2 : |f x| ≤ |f x| ^ 2 := by nlinarith [abs_nonneg (f x)]
        rw [sq_abs] at h2
        linarith
    calc ‖f x‖ = |f x| := Real.norm_eq_abs _
      _ ≤ 1 + 1 / G.m x := hx3
      _ ≤ ∑ y, (1 + 1 / G.m y) :=
        Finset.single_le_sum (f := fun y => 1 + 1 / G.m y)
          (fun y _ => by have := G.m_pos y; positivity) (Finset.mem_univ x)
  have hScompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  -- Normalizing a nonzero mean-zero function lands in the sphere `S`.
  have hnormalize : ∀ u : V → ℝ, G.integ u = 0 → 0 < G.integ (fun x => u x ^ 2) →
      ∃ s : ℝ, s ^ 2 * G.integ (fun x => u x ^ 2) = 1 ∧ (fun x => s * u x) ∈ S := by
    intro u hu hN
    refine ⟨(Real.sqrt (G.integ fun x => u x ^ 2))⁻¹, ?_, ?_⟩
    · rw [inv_pow, Real.sq_sqrt hN.le]
      exact inv_mul_cancel₀ hN.ne'
    · refine ⟨by rw [G.integ_smul, hu, mul_zero], ?_⟩
      have hfun : (fun x => ((Real.sqrt (G.integ fun x => u x ^ 2))⁻¹ * u x) ^ 2) =
          fun x => ((Real.sqrt (G.integ fun x => u x ^ 2))⁻¹) ^ 2 * u x ^ 2 := by
        funext x
        ring
      rw [hfun, G.integ_smul, inv_pow, Real.sq_sqrt hN.le]
      exact inv_mul_cancel₀ hN.ne'
  by_cases hSne : S.Nonempty
  · obtain ⟨f₀, hf₀S, hmin⟩ := hScompact.exists_isMinOn hSne hc3.continuousOn
    have hf₀mean : G.integ f₀ = 0 := hf₀S.1
    have hf₀norm : G.integ (fun x => f₀ x ^ 2) = 1 := hf₀S.2
    -- Claim A: the minimum value is a Poincaré constant.
    have hA : ∀ u : V → ℝ, G.integ u = 0 →
        G.energy f₀ * G.integ (fun x => u x ^ 2) ≤ G.energy u := by
      intro u hu
      have hN0 : 0 ≤ G.integ (fun x => u x ^ 2) := G.integ_nonneg fun x => sq_nonneg _
      rcases hN0.eq_or_lt with hN | hN
      · rw [← hN, mul_zero]
        exact G.energy_nonneg u
      · obtain ⟨s, hs, hmem⟩ := hnormalize u hu hN
        have h1 : G.energy f₀ ≤ G.energy (fun x => s * u x) := isMinOn_iff.1 hmin _ hmem
        rw [G.energy_smul] at h1
        calc G.energy f₀ * G.integ (fun x => u x ^ 2)
            ≤ (s ^ 2 * G.energy u) * G.integ (fun x => u x ^ 2) :=
              mul_le_mul_of_nonneg_right h1 hN.le
          _ = G.energy u := by rw [mul_right_comm, hs, one_mul]
    -- Claim B: first variation vanishes in every mean-zero direction.
    have hB : ∀ u : V → ℝ, G.integ u = 0 →
        G.integ (G.gam f₀ u) = G.energy f₀ * G.integ (fun x => f₀ x * u x) := by
      intro u hu
      have ha0 : 0 ≤ G.energy u - G.energy f₀ * G.integ (fun x => u x ^ 2) := by
        have := hA u hu
        linarith
      have hq : ∀ ε : ℝ, 0 ≤ 2 * ε * (G.integ (G.gam f₀ u) -
          G.energy f₀ * G.integ (fun x => f₀ x * u x)) +
            ε ^ 2 * (G.energy u - G.energy f₀ * G.integ (fun x => u x ^ 2)) := by
        intro ε
        have hmean : G.integ (fun x => f₀ x + ε * u x) = 0 := by
          rw [G.integ_add, G.integ_smul, hf₀mean, hu]
          ring
        have h1 := hA _ hmean
        have h3 : G.integ (fun x => (f₀ x + ε * u x) ^ 2) =
            1 + 2 * ε * G.integ (fun x => f₀ x * u x) + ε ^ 2 * G.integ (fun x => u x ^ 2) := by
          rw [← hf₀norm]
          unfold integ
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [G.energy_add_smul, h3] at h1
        linarith
      set a := G.energy u - G.energy f₀ * G.integ (fun x => u x ^ 2) with ha
      set b := G.integ (G.gam f₀ u) - G.energy f₀ * G.integ (fun x => f₀ x * u x) with hb
      have hb0 : b = 0 := by
        by_contra hbne
        have h1 := hq (-b / (a + 1))
        have hpos : 0 < a + 1 := by linarith
        have h2 : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
            -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
          field_simp
          ring
        rw [h2] at h1
        have hb2 : 0 < b ^ 2 := by positivity
        have h3 : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
          div_neg_of_neg_of_pos (by nlinarith) (by positivity)
        linarith
      linarith
    -- Euler–Lagrange equation: `f₀` is an eigenfunction with eigenvalue `ℰ(f₀)`.
    have heig : ∀ x, G.lap f₀ x = -G.energy f₀ * f₀ x := by
      have humean : G.integ (fun x => G.lap f₀ x + G.energy f₀ * f₀ x) = 0 := by
        rw [G.integ_add, G.integ_lap, G.integ_smul, hf₀mean]
        ring
      have h1 := hB _ humean
      have h2 := G.integ_mul_lap f₀ (fun x => G.lap f₀ x + G.energy f₀ * f₀ x)
      have h3 : G.integ (fun x => (G.lap f₀ x + G.energy f₀ * f₀ x) ^ 2) = 0 := by
        have h4 : G.integ (fun x => (G.lap f₀ x + G.energy f₀ * f₀ x) ^ 2) =
            G.integ (fun x => (G.lap f₀ x + G.energy f₀ * f₀ x) * G.lap f₀ x) +
              G.energy f₀ *
                G.integ (fun x => f₀ x * (G.lap f₀ x + G.energy f₀ * f₀ x)) := by
          rw [← G.integ_smul, ← G.integ_add]
          congr 1
          funext x
          ring
        rw [h4, h2, h1]
        ring
      intro x
      have h5 := G.eq_zero_of_integ_sq_eq_zero h3 x
      linarith
    have hf₀ne : ∃ x, f₀ x ≠ 0 := by
      by_contra hcon
      have hzero : ∀ x, f₀ x = 0 := fun x => not_not.1 fun hx => hcon ⟨x, hx⟩
      have h0 : G.integ (fun x => f₀ x ^ 2) = 0 := by
        unfold integ
        exact Finset.sum_eq_zero fun x _ => by simp [hzero x]
      rw [h0] at hf₀norm
      exact zero_ne_one hf₀norm
    exact Or.inl ⟨f₀, G.energy f₀, hf₀mean, hf₀ne, heig, hA⟩
  · refine Or.inr fun g hg => ?_
    have hgN0 : 0 ≤ G.integ (fun x => g x ^ 2) := G.integ_nonneg fun x => sq_nonneg _
    have hN : G.integ (fun x => g x ^ 2) = 0 := by
      by_contra hne
      obtain ⟨s, _, hmem⟩ := hnormalize g hg (lt_of_le_of_ne hgN0 (Ne.symm hne))
      exact hSne ⟨_, hmem⟩
    exact G.eq_zero_of_integ_sq_eq_zero hN

/-- **Variational principle (the optimal Poincaré constant is an eigenvalue).**
If `c ≤ lam` for every eigenvalue `lam` of `-Δ` admitting a nonzero mean-zero eigenfunction,
then the Poincaré inequality holds with constant `c`. -/
theorem poincare_of_eigen_bound {c : ℝ}
    (h : ∀ (f : V → ℝ) (lam : ℝ), G.integ f = 0 → (∃ x, f x ≠ 0) →
      (∀ x, G.lap f x = -lam * f x) → c ≤ lam) :
    G.Poincare c := by
  rcases G.exists_poincare_eigen with ⟨f₀, lam₀, hmean, hne, heig, hP⟩ | hdeg
  · exact hP.mono (h f₀ lam₀ hmean hne heig)
  · intro g hg
    have h0 : ∀ x, g x = 0 := hdeg g hg
    have hN : G.integ (fun x => g x ^ 2) = 0 := by
      unfold integ
      exact Finset.sum_eq_zero fun x _ => by simp [h0 x]
    rw [hN, mul_zero]
    exact G.energy_nonneg g

/-- **Connected graphs have a strictly positive spectral gap:** some Poincaré inequality holds
with a strictly positive constant. -/
theorem exists_poincare_pos (hconn : G.Connected) : ∃ c : ℝ, 0 < c ∧ G.Poincare c := by
  rcases G.exists_poincare_eigen with ⟨f₀, lam₀, hmean, hne, heig, hP⟩ | hdeg
  · refine ⟨lam₀, ?_, hP⟩
    have hNpos : 0 < G.integ (fun x => f₀ x ^ 2) := by
      refine lt_of_le_of_ne (G.integ_nonneg fun x => sq_nonneg _) fun h0 => ?_
      obtain ⟨x, hx⟩ := hne
      exact hx (G.eq_zero_of_integ_sq_eq_zero h0.symm x)
    have h1 : G.integ (fun x => f₀ x * G.lap f₀ x) = -lam₀ * G.integ (fun x => f₀ x ^ 2) := by
      rw [← G.integ_smul]
      congr 1
      funext x
      rw [heig x]
      ring
    have hE : G.energy f₀ = lam₀ * G.integ (fun x => f₀ x ^ 2) := by
      rw [G.energy_eq_neg_integ, h1]
      ring
    by_contra hle
    have hle' : lam₀ ≤ 0 := not_lt.1 hle
    have hE0 : G.energy f₀ = 0 := by
      have h2 := G.energy_nonneg f₀
      rw [hE] at h2 ⊢
      exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hle' hNpos.le) h2
    obtain ⟨x, hx⟩ := hne
    exact hx (hconn.eq_zero_of_energy_eq_zero hE0 hmean x)
  · refine ⟨1, one_pos, fun g hg => ?_⟩
    have h0 : ∀ x, g x = 0 := hdeg g hg
    have hN : G.integ (fun x => g x ^ 2) = 0 := by
      unfold integ
      exact Finset.sum_eq_zero fun x _ => by simp [h0 x]
    rw [hN, mul_zero]
    exact G.energy_nonneg g

/-- **Lichnerowicz spectral gap under `CD(K, n)` in Poincaré form.** On a connected weighted
graph satisfying `CD(K, n)` with `1 < n`, the Poincaré inequality holds with the sharp
constant `n K / (n - 1)`, i.e. `n K / (n - 1) ≤ μ₂(-Δ)`. -/
theorem lichnerowicz_poincare {K n : ℝ} (hn : 1 < n) (hCD : G.CD K n) (hconn : G.Connected) :
    G.Poincare (n * K / (n - 1)) := by
  refine G.poincare_of_eigen_bound fun f lam hmean hne hf => ?_
  refine G.lichnerowicz_eigen hn hCD hf hne fun hlam => ?_
  have hE : G.energy f = 0 := by
    rw [G.energy_eq_neg_integ]
    have h0 : (fun x => f x * G.lap f x) = fun _ => (0 : ℝ) := by
      funext x
      rw [hf x, hlam]
      ring
    rw [h0]
    simp [integ]
  obtain ⟨x, hx⟩ := hne
  exact hx (hconn.eq_zero_of_energy_eq_zero hE hmean x)

/-! ## Section 5: The heat semigroup `P_t = exp(t Δ)` -/

/-- The Laplacian as a continuous linear operator on `V → ℝ`. -/
noncomputable def lapL : (V → ℝ) →L[ℝ] (V → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := G.lap
      map_add' := fun f g => by
        funext x
        exact G.lap_add f g x
      map_smul' := fun c f => by
        funext x
        exact G.lap_smul c f x }

/-- `lapL` acts as the Laplacian. -/
theorem lapL_apply (f : V → ℝ) : G.lapL f = G.lap f := rfl

/-- The **heat semigroup** `P_t = exp(t Δ)` (defined for every real `t`). -/
noncomputable def heat (t : ℝ) : (V → ℝ) →L[ℝ] (V → ℝ) := NormedSpace.exp (t • G.lapL)

/-- `P_0 = id`. -/
theorem heat_zero_apply (f : V → ℝ) : G.heat 0 f = f := by
  unfold heat
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

/-- Semigroup law `P_{s + t} = P_s ∘ P_t`. -/
theorem heat_add_apply (s t : ℝ) (f : V → ℝ) : G.heat (s + t) f = G.heat s (G.heat t f) := by
  have h : G.heat (s + t) = G.heat s * G.heat t := by
    unfold heat
    let _ : NormedAlgebra ℚ ((V → ℝ) →L[ℝ] (V → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl G.lapL).smul_left s).smul_right t)
  rw [h]
  rfl

/-- Operator-valued derivative `d/dt P_t = P_t Δ`. -/
theorem hasDerivAt_heat (t : ℝ) : HasDerivAt (fun s => G.heat s) (G.heat t * G.lapL) t :=
  hasDerivAt_exp_smul_const G.lapL t

/-- Operator-valued derivative `d/dt P_t = Δ P_t`. -/
theorem hasDerivAt_heat' (t : ℝ) : HasDerivAt (fun s => G.heat s) (G.lapL * G.heat t) t :=
  hasDerivAt_exp_smul_const' G.lapL t

/-- The Laplacian commutes with the heat semigroup. -/
theorem lap_heat_comm (t : ℝ) (f : V → ℝ) : G.lap (G.heat t f) = G.heat t (G.lap f) := by
  have h := (G.hasDerivAt_heat' t).unique (G.hasDerivAt_heat t)
  exact congrArg (fun A : (V → ℝ) →L[ℝ] (V → ℝ) => A f) h

/-- **Heat equation:** `d/dt P_t f = Δ P_t f` as a curve in `V → ℝ`. -/
theorem hasDerivAt_heat_apply (f : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => G.heat s f) (G.lap (G.heat t f)) t := by
  have h := (G.hasDerivAt_heat' t).clm_apply (hasDerivAt_const t f)
  have e : (G.lapL * G.heat t) f + (G.heat t) 0 = G.lap (G.heat t f) := by
    rw [map_zero, add_zero]
    rfl
  rw [e] at h
  exact h

/-- Heat equation, coordinatewise. -/
theorem hasDerivAt_heat_coord (f : V → ℝ) (t : ℝ) (x : V) :
    HasDerivAt (fun s => G.heat s f x) (G.lap (G.heat t f) x) t :=
  (hasDerivAt_pi.1 (G.hasDerivAt_heat_apply f t)) x

/-- Time-reversed heat curve: `d/ds P_{t - s} f = -Δ P_{t - s} f`. -/
theorem hasDerivAt_heat_rev (f : V → ℝ) (t s : ℝ) :
    HasDerivAt (fun r => G.heat (t - r) f) (fun z => -G.lap (G.heat (t - s) f) z) s := by
  have h1 : HasDerivAt (fun r : ℝ => t - r) (-1) s := (hasDerivAt_id s).const_sub t
  have h2 := (G.hasDerivAt_heat_apply f (t - s)).scomp s h1
  have e : (-1 : ℝ) • G.lap (G.heat (t - s) f) = fun z => -G.lap (G.heat (t - s) f) z := by
    funext z
    simp
  rw [e] at h2
  exact h2

/-- **Product rule along the semigroup:** `d/ds P_s (u s) = P_s (Δ (u s) + u' s)`. -/
theorem hasDerivAt_heat_comp {u : ℝ → V → ℝ} {u' : V → ℝ} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r => G.heat r (u r)) (G.heat s (fun z => G.lap (u s) z + u' z)) s := by
  have h := (G.hasDerivAt_heat s).clm_apply hu
  have e : (G.heat s * G.lapL) (u s) + (G.heat s) u' =
      G.heat s (fun z => G.lap (u s) z + u' z) := by
    have e1 : (fun z => G.lap (u s) z + u' z) = G.lap (u s) + u' := rfl
    rw [e1, map_add]
    rfl
  rw [e] at h
  exact h

/-- The heat semigroup fixes constants. -/
theorem heat_const (t : ℝ) (a : ℝ) : G.heat t (fun _ => a) = fun _ => a := by
  have hd : ∀ s, HasDerivAt (fun r => G.heat r (fun _ : V => a)) 0 s := by
    intro s
    have h := G.hasDerivAt_heat_apply (fun _ : V => a) s
    have h0 : G.lap (G.heat s fun _ => a) = 0 := by
      rw [G.lap_heat_comm]
      have h1 : G.lap (fun _ : V => a) = 0 := by
        funext x
        exact G.lap_const a x
      rw [h1, map_zero]
    rw [h0] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [h, G.heat_zero_apply]

private theorem lap_add_const_nonneg {c : ℝ} (hc : ∀ x, G.deg x ≤ c) {g : V → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : V) : 0 ≤ G.lap g x + c * g x := by
  have h1 : G.lap g x = (∑ y, G.w x y * g y) / G.m x - G.deg x * g x := by
    unfold lap deg
    rw [div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : 0 ≤ (∑ y, G.w x y * g y) / G.m x :=
    div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (G.w_nonneg x y) (hg y)) (G.m_pos x).le
  have h3 := mul_le_mul_of_nonneg_right (hc x) (hg x)
  linarith

/-- Quantitative positivity: with `c = ∑_x Deg(x)`, `e^{-ct} f ≤ P_t f` for every `t ≥ 0` and
every pointwise nonnegative `f`. -/
theorem heat_lower_bound {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    Real.exp (-(t * ∑ y, G.deg y)) * f x ≤ G.heat t f x := by
  classical
  set c : ℝ := ∑ y, G.deg y with hc
  have hcx : ∀ y, G.deg y ≤ c := fun y =>
    Finset.single_le_sum (f := G.deg) (fun z _ => G.deg_nonneg z) (Finset.mem_univ y)
  set B : (V → ℝ) →L[ℝ] (V → ℝ) := G.lapL + c • (1 : (V → ℝ) →L[ℝ] (V → ℝ)) with hB
  have hBpos : ∀ g : V → ℝ, (∀ y, 0 ≤ g y) → ∀ y, 0 ≤ (t • B) g y := by
    intro g hg y
    have e : (t • B) g y = t * (G.lap g y + c * g y) := by
      simp only [hB, _root_.smul_apply, _root_.add_apply,
        _root_.one_apply_eq_self, lapL_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [e]
    exact mul_nonneg ht (G.lap_add_const_nonneg hcx hg y)
  have hpow : ∀ n : ℕ, ∀ g : V → ℝ, (∀ y, 0 ≤ g y) → ∀ y, 0 ≤ ((t • B) ^ n) g y := by
    intro n
    induction n with
    | zero =>
      intro g hg y
      simpa using hg y
    | succ k ih =>
      intro g hg y
      rw [pow_succ]
      exact ih _ (hBpos g hg) y
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
  have hev := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x).comp
    (ContinuousLinearMap.apply ℝ (V → ℝ) f)).hasSum hsum
  have hterm : ∀ n : ℕ, 0 ≤ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x).comp
      (ContinuousLinearMap.apply ℝ (V → ℝ) f)) (((n.factorial : ℝ))⁻¹ • (t • B) ^ n) := by
    intro n
    have e : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x).comp
        (ContinuousLinearMap.apply ℝ (V → ℝ) f)) (((n.factorial : ℝ))⁻¹ • (t • B) ^ n) =
          ((n.factorial : ℝ))⁻¹ * ((t • B) ^ n) f x := by
      simp
    rw [e]
    exact mul_nonneg (by positivity) (hpow n f hf x)
  have hexpB : f x ≤ NormedSpace.exp (t • B) f x := by
    have h0 := le_hasSum hev 0 (fun n _ => hterm n)
    simpa using h0
  have hsplit : G.heat t = Real.exp (-(t * c)) • NormedSpace.exp (t • B) := by
    unfold heat
    let _ : NormedAlgebra ℚ ((V → ℝ) →L[ℝ] (V → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
    have h1 : t • G.lapL = t • B + (-(t * c)) • (1 : (V → ℝ) →L[ℝ] (V → ℝ)) := by
      rw [hB]
      ext g y
      simp only [_root_.smul_apply, _root_.add_apply,
        _root_.one_apply_eq_self, lapL_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hcomm : Commute (t • B) ((-(t * c)) • (1 : (V → ℝ) →L[ℝ] (V → ℝ))) :=
      ((Commute.one_right B).smul_left t).smul_right _
    have h2 : NormedSpace.exp ((-(t * c)) • (1 : (V → ℝ) →L[ℝ] (V → ℝ))) =
        Real.exp (-(t * c)) • (1 : (V → ℝ) →L[ℝ] (V → ℝ)) := by
      have h3 := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := (V → ℝ) →L[ℝ] (V → ℝ)) (-(t * c))
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h3
      rw [← h3, Real.exp_eq_exp_ℝ]
    rw [h1, NormedSpace.exp_add_of_commute hcomm, h2, mul_smul_comm, mul_one]
  have e : G.heat t f x = Real.exp (-(t * c)) * NormedSpace.exp (t • B) f x := by
    rw [hsplit]
    rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left hexpB (Real.exp_pos _).le

/-- **Positivity preservation:** `f ≥ 0` implies `P_t f ≥ 0` for `t ≥ 0`. -/
theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ G.heat t f x :=
  le_trans (mul_nonneg (Real.exp_pos _).le (hf x)) (G.heat_lower_bound ht hf x)

/-- Strict positivity preservation: `f > 0` implies `P_t f > 0` for `t ≥ 0`. -/
theorem heat_pos {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ x, 0 < f x) (x : V) :
    0 < G.heat t f x :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hf x)) (G.heat_lower_bound ht (fun y => (hf y).le) x)

/-- The heat semigroup is monotone. -/
theorem heat_mono {t : ℝ} (ht : 0 ≤ t) {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) :
    G.heat t f x ≤ G.heat t g x := by
  have h1 := G.heat_nonneg ht (f := fun z => g z - f z) (fun z => sub_nonneg.2 (h z)) x
  have e : (fun z => g z - f z) = g - f := rfl
  rw [e, map_sub] at h1
  have h2 : (G.heat t g - G.heat t f) x = G.heat t g x - G.heat t f x := rfl
  linarith

/-- Maximum principle: `f ≤ a` implies `P_t f ≤ a`. -/
theorem heat_le_const {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) (x : V) :
    G.heat t f x ≤ a := by
  have h1 := G.heat_mono ht (f := f) (g := fun _ => a) h x
  rw [G.heat_const] at h1
  exact h1

/-- Jensen's inequality for the heat semigroup: `(P_t f)² ≤ P_t (f²)`. -/
theorem heat_sq_le {t : ℝ} (ht : 0 ≤ t) (f : V → ℝ) (x : V) :
    G.heat t f x ^ 2 ≤ G.heat t (fun z => f z ^ 2) x := by
  set a := G.heat t f x with ha
  have h1 := G.heat_nonneg ht (f := fun z => (f z - a) ^ 2) (fun z => sq_nonneg _) x
  have e : (fun z => (f z - a) ^ 2) =
      (fun z => f z ^ 2) - (2 * a) • f + fun _ => a ^ 2 := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_add, map_sub, map_smul, G.heat_const] at h1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
  nlinarith

/-! ## Section 6: Symmetry, mass conservation, and exponential `L²` decay -/

/-- The heat semigroup is self-adjoint in `L²(m)`: `∫ (P_t f) g dm = ∫ f (P_t g) dm`. -/
theorem integ_heat_mul (t : ℝ) (f g : V → ℝ) :
    G.integ (fun x => G.heat t f x * g x) = G.integ (fun x => f x * G.heat t g x) := by
  have hd : ∀ s, HasDerivAt
      (fun r => ∑ x, G.m x * (G.heat r f x * G.heat (t - r) g x)) 0 s := by
    intro s
    have h1 : ∀ x ∈ (Finset.univ : Finset V),
        HasDerivAt (fun r => G.m x * (G.heat r f x * G.heat (t - r) g x))
          (G.m x * (G.lap (G.heat s f) x * G.heat (t - s) g x +
            G.heat s f x * (-G.lap (G.heat (t - s) g) x))) s := by
      intro x _
      have ha := G.hasDerivAt_heat_coord f s x
      have hb := (hasDerivAt_pi.1 (G.hasDerivAt_heat_rev g t s)) x
      exact (ha.mul hb).const_mul (G.m x)
    have h2 := HasDerivAt.fun_sum h1
    have e : ∑ x, G.m x * (G.lap (G.heat s f) x * G.heat (t - s) g x +
        G.heat s f x * (-G.lap (G.heat (t - s) g) x)) = 0 := by
      have h3 := G.integ_mul_lap_symm (G.heat s f) (G.heat (t - s) g)
      unfold integ at h3
      have h4 : ∑ x, G.m x * (G.lap (G.heat s f) x * G.heat (t - s) g x +
          G.heat s f x * (-G.lap (G.heat (t - s) g) x)) =
            ∑ x, G.m x * (G.heat (t - s) g x * G.lap (G.heat s f) x) -
              ∑ x, G.m x * (G.heat s f x * G.lap (G.heat (t - s) g) x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h4, h3, sub_self]
    rw [e] at h2
    exact h2
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [sub_self, sub_zero, G.heat_zero_apply] at h
  exact h

/-- Conservation of mass: `∫ P_t f dm = ∫ f dm`. -/
theorem integ_heat (t : ℝ) (f : V → ℝ) : G.integ (G.heat t f) = G.integ f := by
  have h := G.integ_heat_mul t f (fun _ => 1)
  rw [G.heat_const] at h
  simp only [mul_one] at h
  exact h

private theorem hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun r => Real.exp (a * r)) (Real.exp (a * s) * a) s := by
  have h := ((hasDerivAt_id' s).const_mul a).exp
  simp only [mul_one] at h
  exact h

/-- Energy dissipation: `d/dt ∫ (P_t f)² dm = -2 ℰ(P_t f)`. -/
theorem hasDerivAt_integ_sq_heat (f : V → ℝ) (s : ℝ) :
    HasDerivAt (fun r => G.integ (fun x => G.heat r f x ^ 2))
      (-(2 * G.energy (G.heat s f))) s := by
  have h1 : ∀ x ∈ (Finset.univ : Finset V),
      HasDerivAt (fun r => G.m x * (G.heat r f x * G.heat r f x))
        (G.m x * (G.lap (G.heat s f) x * G.heat s f x +
          G.heat s f x * G.lap (G.heat s f) x)) s := by
    intro x _
    have ha := G.hasDerivAt_heat_coord f s x
    exact (ha.mul ha).const_mul (G.m x)
  have h2 := HasDerivAt.fun_sum h1
  have e : ∑ x, G.m x * (G.lap (G.heat s f) x * G.heat s f x +
      G.heat s f x * G.lap (G.heat s f) x) = -(2 * G.energy (G.heat s f)) := by
    have h3 : G.energy (G.heat s f) =
        -∑ x, G.m x * (G.heat s f x * G.lap (G.heat s f) x) := G.energy_eq_neg_integ _
    rw [h3, mul_neg, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e] at h2
  have efun : (fun r => G.integ (fun x => G.heat r f x ^ 2)) =
      fun r => ∑ x, G.m x * (G.heat r f x * G.heat r f x) := by
    funext r
    unfold integ
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [efun]
  exact h2

end WGraph

/-- Calculus wrapper: a function continuous on `[0, ∞)` whose derivative on `(0, ∞)` is
nonnegative satisfies `F 0 ≤ F t` for every `t ≥ 0`. -/
theorem le_of_hasDerivAt_nonneg_Ioi {F F' : ℝ → ℝ} (hc : ContinuousOn F (Set.Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt F (F' s) s) (hpos : ∀ s, 0 < s → 0 ≤ F' s) {t : ℝ}
    (ht : 0 ≤ t) : F 0 ≤ F t := by
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
      (fun s hs => by
        rw [interior_Ici] at hs
        exact (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s hs).deriv]
        exact hpos s hs)
  exact hmono Set.self_mem_Ici ht ht

/-- Calculus wrapper: an everywhere differentiable function whose derivative is nonnegative on
`[0, ∞)` satisfies `F 0 ≤ F t` for every `t ≥ 0`. -/
theorem le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} (hd : ∀ s, HasDerivAt F (F' s) s)
    (hpos : ∀ s, 0 ≤ s → 0 ≤ F' s) {t : ℝ} (ht : 0 ≤ t) : F 0 ≤ F t :=
  le_of_hasDerivAt_nonneg_Ioi (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => hd s) (fun s hs => hpos s hs.le) ht

namespace WGraph

variable {V : Type} [Fintype V] (G : WGraph V)

/-- **Exponential `L²` decay from a Poincaré inequality:** for mean-zero `f` and `t ≥ 0`,
`∫ (P_t f)² dm ≤ e^{-2ct} ∫ f² dm`. -/
theorem integ_sq_heat_le {c : ℝ} (hP : G.Poincare c) {f : V → ℝ} (hf : G.integ f = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    G.integ (fun x => G.heat t f x ^ 2) ≤ Real.exp (-(2 * c * t)) * G.integ (fun x => f x ^ 2) := by
  have hd : ∀ s, HasDerivAt
      (fun r => -(Real.exp (2 * c * r) * G.integ (fun x => G.heat r f x ^ 2)))
      (-(Real.exp (2 * c * s) * (2 * c) * G.integ (fun x => G.heat s f x ^ 2) +
        Real.exp (2 * c * s) * (-(2 * G.energy (G.heat s f))))) s := fun s =>
    ((hasDerivAt_exp_mul (2 * c) s).mul (G.hasDerivAt_integ_sq_heat f s)).neg
  have h := le_of_hasDerivAt_nonneg hd (fun s _ => by
    have h1 := hP (G.heat s f) (by rw [G.integ_heat, hf])
    have h2 := Real.exp_pos (2 * c * s)
    nlinarith) ht
  simp only [mul_zero, Real.exp_zero, one_mul, G.heat_zero_apply] at h
  have h3 : Real.exp (-(2 * c * t)) * Real.exp (2 * c * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := Real.exp_pos (-(2 * c * t))
  have h5 : Real.exp (2 * c * t) * G.integ (fun x => G.heat t f x ^ 2) ≤
      G.integ (fun x => f x ^ 2) := by linarith
  calc G.integ (fun x => G.heat t f x ^ 2)
      = Real.exp (-(2 * c * t)) * (Real.exp (2 * c * t) * G.integ (fun x => G.heat t f x ^ 2)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ Real.exp (-(2 * c * t)) * G.integ (fun x => f x ^ 2) :=
        mul_le_mul_of_nonneg_left h5 h4.le

/-- Pointwise convergence to equilibrium for mean-zero data:
`(P_t f(x))² ≤ e^{-2ct} (∫ f² dm) / m(x)`. -/
theorem heat_sq_le_of_poincare {c : ℝ} (hP : G.Poincare c) {f : V → ℝ} (hf : G.integ f = 0)
    {t : ℝ} (ht : 0 ≤ t) (x : V) :
    G.heat t f x ^ 2 ≤ Real.exp (-(2 * c * t)) * G.integ (fun y => f y ^ 2) / G.m x := by
  have h1 := G.integ_sq_heat_le hP hf ht
  have h2 : G.m x * G.heat t f x ^ 2 ≤ G.integ (fun y => G.heat t f y ^ 2) := by
    unfold integ
    exact Finset.single_le_sum (f := fun y => G.m y * G.heat t f y ^ 2)
      (fun y _ => mul_nonneg (G.m_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
  rw [le_div_iff₀ (G.m_pos x)]
  linarith

/-- The heat flow `s ↦ P_s f` is continuous. -/
theorem continuous_heat_apply (f : V → ℝ) : Continuous fun s => G.heat s f :=
  continuous_iff_continuousAt.2 fun s => (G.hasDerivAt_heat_apply f s).continuousAt

/-- **Integrated energy dissipation (fundamental theorem of calculus along the heat flow):**
`∫₀ᵀ 2 ℰ(P_s f) ds = ∫ f² dm - ∫ (P_T f)² dm`. -/
theorem integral_energy_heat (f : V → ℝ) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, 2 * G.energy (G.heat s f) =
      G.integ (fun x => f x ^ 2) - G.integ (fun x => G.heat T f x ^ 2) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun r => -G.integ (fun x => G.heat r f x ^ 2))
        (2 * G.energy (G.heat s f)) s := by
    intro s _
    have h := (G.hasDerivAt_integ_sq_heat f s).neg
    rw [neg_neg] at h
    exact h
  have hcont : Continuous fun s => 2 * G.energy (G.heat s f) :=
    continuous_const.mul (G.continuous_energy.comp (G.continuous_heat_apply f))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 T)]
  simp only [G.heat_zero_apply]
  ring

/-- The heat semigroup commutes with subtracting constants. -/
theorem heat_sub_const (t : ℝ) (f : V → ℝ) (a : ℝ) (x : V) :
    G.heat t (fun z => f z - a) x = G.heat t f x - a := by
  have e : (fun z => f z - a) = f - fun _ => a := rfl
  rw [e, map_sub, G.heat_const]
  rfl

/-- **Oscillation decay:** under a Poincaré inequality with constant `c`, the oscillation
`|P_T f(x) - P_T f(y)|` decays like `M e^{-cT}`. -/
theorem heat_osc_le {c : ℝ} (hP : G.Poincare c) (f : V → ℝ) (x y : V) :
    ∃ M : ℝ, ∀ T : ℝ, 0 ≤ T → |G.heat T f x - G.heat T f y| ≤ M * Real.exp (-(c * T)) := by
  have htot : 0 < ∑ z, G.m z := Finset.sum_pos (fun z _ => G.m_pos z) ⟨x, Finset.mem_univ x⟩
  set a : ℝ := G.integ f / ∑ z, G.m z with ha
  set g : V → ℝ := fun z => f z - a with hg
  have hgmean : G.integ g = 0 := by
    have h1 : G.integ (fun _ : V => a) = a * ∑ z, G.m z := by
      unfold integ
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hg, G.integ_sub, h1, ha, div_mul_cancel₀ _ htot.ne', sub_self]
  set N : ℝ := G.integ (fun z => g z ^ 2) with hN
  have hN0 : 0 ≤ N := G.integ_nonneg fun z => sq_nonneg _
  have hpt : ∀ T : ℝ, 0 ≤ T → ∀ z : V,
      |G.heat T g z| ≤ Real.exp (-(c * T)) * Real.sqrt (N / G.m z) := by
    intro T hT z
    have h1 := G.heat_sq_le_of_poincare hP hgmean hT z
    have hq : 0 ≤ N / G.m z := div_nonneg hN0 (G.m_pos z).le
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    have e1 : (Real.exp (-(c * T)) * Real.sqrt (N / G.m z)) ^ 2 =
        Real.exp (-(2 * c * T)) * N / G.m z := by
      rw [mul_pow, Real.sq_sqrt hq, sq, ← Real.exp_add, mul_div_assoc]
      congr 2
      ring
    rw [e1]
    exact h1
  refine ⟨Real.sqrt (N / G.m x) + Real.sqrt (N / G.m y), fun T hT => ?_⟩
  have hx := hpt T hT x
  have hy := hpt T hT y
  have e : G.heat T f x - G.heat T f y = G.heat T g x - G.heat T g y := by
    rw [hg, G.heat_sub_const, G.heat_sub_const]
    ring
  rw [e]
  have h3 : |G.heat T g x - G.heat T g y| ≤ |G.heat T g x| + |G.heat T g y| := abs_sub _ _
  nlinarith [Real.exp_pos (-(c * T))]

end WGraph

/-- Limit wrapper: if `a ≤ b + M e^{-KT}` for every `T ≥ 0` (with `K > 0`) then `a ≤ b`. -/
theorem le_of_forall_exp_decay {a b M K : ℝ} (hK : 0 < K)
    (h : ∀ T : ℝ, 0 ≤ T → a ≤ b + M * Real.exp (-(K * T))) : a ≤ b := by
  have h1 : Filter.Tendsto (fun T : ℝ => K * T) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hK Filter.tendsto_id
  have h2 : Filter.Tendsto (fun T : ℝ => Real.exp (-(K * T))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 : Filter.Tendsto (fun T : ℝ => b + M * Real.exp (-(K * T))) Filter.atTop
      (nhds (b + M * 0)) := (h2.const_mul M).const_add b
  rw [mul_zero, add_zero] at h3
  exact ge_of_tendsto h3 ((Filter.eventually_ge_atTop 0).mono fun T hT => h T hT)

namespace WGraph

variable {V : Type} [Fintype V] (G : WGraph V)

/-! ## Section 7: Bakry–Émery gradient estimates along the heat flow -/

/-- Derivative of the carré du champ along a differentiable curve of functions. -/
theorem hasDerivAt_gam {u : ℝ → V → ℝ} {u' : V → ℝ} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r => G.gam (u r) (u r)) (fun x => 2 * G.gam (u s) u' x) s := by
  rw [hasDerivAt_pi]
  intro x
  have hux : ∀ z, HasDerivAt (fun r => u r z) (u' z) s := fun z => (hasDerivAt_pi.1 hu) z
  have h1 : ∀ y ∈ (Finset.univ : Finset V),
      HasDerivAt (fun r => G.w x y * ((u r y - u r x) * (u r y - u r x)))
        (G.w x y * ((u' y - u' x) * (u s y - u s x) + (u s y - u s x) * (u' y - u' x))) s := by
    intro y _
    exact (((hux y).sub (hux x)).mul ((hux y).sub (hux x))).const_mul (G.w x y)
  have h2 := (HasDerivAt.fun_sum h1).div_const (2 * G.m x)
  have e : (∑ y, G.w x y * ((u' y - u' x) * (u s y - u s x) +
      (u s y - u s x) * (u' y - u' x))) / (2 * G.m x) = 2 * G.gam (u s) u' x := by
    unfold gam
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e] at h2
  exact h2

private theorem heat_gam2_split (K s : ℝ) (u : V → ℝ) (x : V) :
    G.heat s (fun z => 2 * G.gam2 u z - 2 * K * G.gam u u z) x =
      -(2 * K) * G.heat s (G.gam u u) x +
        G.heat s (fun z => G.lap (G.gam u u) z + 2 * G.gam u (fun y => -G.lap u y) z) x := by
  have efun : (fun z => 2 * G.gam2 u z - 2 * K * G.gam u u z) =
      (fun z => G.lap (G.gam u u) z + 2 * G.gam u (fun y => -G.lap u y) z) -
        (2 * K) • G.gam u u := by
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gam2, G.gam_neg_right]
    ring
  rw [efun, map_sub, map_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Bakry–Émery interpolation.** The function
`s ↦ e^{-2Ks} P_s (Γ(P_{t-s} f))(x)` has derivative
`e^{-2Ks} P_s (2 Γ₂(P_{t-s} f) - 2K Γ(P_{t-s} f))(x)`. -/
theorem hasDerivAt_bakryEmery_interp (K : ℝ) (f : V → ℝ) (t : ℝ) (x : V) (s : ℝ) :
    HasDerivAt
      (fun r => Real.exp (-(2 * K) * r) *
        G.heat r (G.gam (G.heat (t - r) f) (G.heat (t - r) f)) x)
      (Real.exp (-(2 * K) * s) * G.heat s (fun z => 2 * G.gam2 (G.heat (t - s) f) z -
        2 * K * G.gam (G.heat (t - s) f) (G.heat (t - s) f) z) x) s := by
  have hu := G.hasDerivAt_heat_rev f t s
  have hg := G.hasDerivAt_gam hu
  have hH := (hasDerivAt_pi.1 (G.hasDerivAt_heat_comp hg)) x
  have hF := (hasDerivAt_exp_mul (-(2 * K)) s).mul hH
  rw [G.heat_gam2_split]
  convert hF using 1
  ring

/-- **Bakry–Émery gradient estimate under `CD(K, ∞)`:**
`Γ(P_t f) ≤ e^{-2Kt} P_t Γ(f)` pointwise for every `t ≥ 0`. -/
theorem gam_heat_le {K : ℝ} (hCD : G.CDInf K) (f : V → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    G.gam (G.heat t f) (G.heat t f) x ≤ Real.exp (-(2 * K) * t) * G.heat t (G.gam f f) x := by
  have h := le_of_hasDerivAt_nonneg (G.hasDerivAt_bakryEmery_interp K f t x) (fun s hs =>
    mul_nonneg (Real.exp_pos _).le (G.heat_nonneg hs (fun z => by
      have := hCD (G.heat (t - s) f) z
      linarith) x)) ht
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero, sub_self, G.heat_zero_apply] at h
  exact h

/-- **Dimensional Bakry–Émery gradient estimate under `CD(K, n)` (`K ≠ 0`, `0 < n`):**
`Γ(P_t f) ≤ e^{-2Kt} P_t Γ(f) - ((1 - e^{-2Kt}) / (K n)) (Δ P_t f)²` for every `t ≥ 0`. -/
theorem gam_heat_le_of_CD {K n : ℝ} (hK : K ≠ 0) (hn : 0 < n) (hCD : G.CD K n) (f : V → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : V) :
    G.gam (G.heat t f) (G.heat t f) x ≤ Real.exp (-(2 * K) * t) * G.heat t (G.gam f f) x -
      (1 - Real.exp (-(2 * K) * t)) / (K * n) * G.lap (G.heat t f) x ^ 2 := by
  set L : ℝ := G.lap (G.heat t f) x with hL
  have hd : ∀ s, HasDerivAt
      (fun r => Real.exp (-(2 * K) * r) *
        G.heat r (G.gam (G.heat (t - r) f) (G.heat (t - r) f)) x -
          L ^ 2 / (K * n) * (1 - Real.exp (-(2 * K) * r)))
      (Real.exp (-(2 * K) * s) * G.heat s (fun z => 2 * G.gam2 (G.heat (t - s) f) z -
        2 * K * G.gam (G.heat (t - s) f) (G.heat (t - s) f) z) x -
          L ^ 2 / (K * n) * (-(Real.exp (-(2 * K) * s) * -(2 * K)))) s := fun s =>
    (G.hasDerivAt_bakryEmery_interp K f t x s).sub
      (((hasDerivAt_exp_mul (-(2 * K)) s).const_sub 1).const_mul (L ^ 2 / (K * n)))
  have h := le_of_hasDerivAt_nonneg hd (fun s hs => by
    have hexp := Real.exp_pos (-(2 * K) * s)
    -- `P_s ((Δ u)²) ≥ (P_s Δ u)² = L²` with `u = P_{t-s} f`.
    have hjensen := G.heat_sq_le hs (G.lap (G.heat (t - s) f)) x
    have hLs : G.heat s (G.lap (G.heat (t - s) f)) x = L := by
      rw [← G.lap_heat_comm, ← G.heat_add_apply, hL]
      congr 3
      ring
    rw [hLs] at hjensen
    have hmono := G.heat_mono hs (f := fun z => 2 / n * G.lap (G.heat (t - s) f) z ^ 2)
      (g := fun z => 2 * G.gam2 (G.heat (t - s) f) z -
        2 * K * G.gam (G.heat (t - s) f) (G.heat (t - s) f) z) (fun z => by
        have h1 := hCD z (G.heat (t - s) f)
        have e1 : 2 / n * G.lap (G.heat (t - s) f) z ^ 2 =
            2 * (G.lap (G.heat (t - s) f) z ^ 2 / n) := by ring
        rw [e1]
        linarith) x
    have e2 : (fun z => 2 / n * G.lap (G.heat (t - s) f) z ^ 2) =
        (2 / n) • fun z => G.lap (G.heat (t - s) f) z ^ 2 := rfl
    rw [e2, map_smul] at hmono
    have e3 : ((2 / n) • G.heat s (fun z => G.lap (G.heat (t - s) f) z ^ 2)) x =
        2 / n * G.heat s (fun z => G.lap (G.heat (t - s) f) z ^ 2) x := rfl
    rw [e3] at hmono
    have h2n : 0 < 2 / n := by positivity
    have h4 : 2 / n * L ^ 2 ≤ G.heat s (fun z => 2 * G.gam2 (G.heat (t - s) f) z -
        2 * K * G.gam (G.heat (t - s) f) (G.heat (t - s) f) z) x :=
      le_trans (mul_le_mul_of_nonneg_left hjensen h2n.le) hmono
    have e4 : L ^ 2 / (K * n) * (-(Real.exp (-(2 * K) * s) * -(2 * K))) =
        Real.exp (-(2 * K) * s) * (2 / n * L ^ 2) := by
      field_simp
    rw [e4, ← mul_sub]
    exact mul_nonneg hexp.le (by linarith)) ht
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero, sub_self, G.heat_zero_apply] at h
  have e5 : (1 - Real.exp (-(2 * K) * t)) / (K * n) * L ^ 2 =
      L ^ 2 / (K * n) * (1 - Real.exp (-(2 * K) * t)) := by ring
  rw [e5]
  linarith

/-! ## Section 8: Diameter bounds (Liu–Münch–Peyerimhoff) -/

/-- **Lichnerowicz eigenvalue estimate under `CD(K, ∞)`:** every nonzero eigenvalue `lam` of
`-Δ` satisfies `K ≤ lam`. -/
theorem lichnerowicz_eigen_inf {K lam : ℝ} (hCD : G.CDInf K) {f : V → ℝ}
    (hf : ∀ x, G.lap f x = -lam * f x) (hne : ∃ x, f x ≠ 0) (hlam : lam ≠ 0) : K ≤ lam := by
  have hNpos : 0 < G.integ (fun x => f x ^ 2) := by
    refine lt_of_le_of_ne (G.integ_nonneg fun x => sq_nonneg _) fun h0 => ?_
    obtain ⟨x, hx⟩ := hne
    exact hx (G.eq_zero_of_integ_sq_eq_zero h0.symm x)
  have hlapsq : G.integ (fun x => G.lap f x ^ 2) = lam ^ 2 * G.integ (fun x => f x ^ 2) := by
    rw [← G.integ_smul]
    congr 1
    funext x
    rw [hf x]
    ring
  have henergy : G.integ (G.gam f f) = lam * G.integ (fun x => f x ^ 2) := by
    have h1 : G.integ (fun x => f x * G.lap f x) = -lam * G.integ (fun x => f x ^ 2) := by
      rw [← G.integ_smul]
      congr 1
      funext x
      rw [hf x]
      ring
    have h2 : G.integ (G.gam f f) = -G.integ (fun x => f x * G.lap f x) :=
      G.energy_eq_neg_integ f
    rw [h2, h1]
    ring
  have hint : G.integ (fun x => K * G.gam f f x) ≤ G.integ (G.gam2 f) :=
    G.integ_mono fun x => hCD f x
  rw [G.integ_smul, G.integ_gam2, hlapsq, henergy] at hint
  have hlam_nonneg : 0 ≤ lam := by
    have h1 : 0 ≤ G.integ (G.gam f f) := G.energy_nonneg f
    rw [henergy] at h1
    exact nonneg_of_mul_nonneg_left h1 hNpos
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam)
  have h4 : K * (lam * G.integ (fun x => f x ^ 2)) ≤
      lam * (lam * G.integ (fun x => f x ^ 2)) := by
    have e : lam * (lam * G.integ (fun x => f x ^ 2)) =
        lam ^ 2 * G.integ (fun x => f x ^ 2) := by ring
    rw [e]
    exact hint
  exact le_of_mul_le_mul_right h4 (mul_pos hlam_pos hNpos)

/-- **Spectral gap under `CD(K, ∞)` in Poincaré form:** on a connected weighted graph,
`CD(K, ∞)` implies the Poincaré inequality with constant `K`. -/
theorem poincare_of_CDInf {K : ℝ} (hCD : G.CDInf K) (hconn : G.Connected) : G.Poincare K := by
  refine G.poincare_of_eigen_bound fun f lam hmean hne hf => ?_
  refine G.lichnerowicz_eigen_inf hCD hf hne fun hlam => ?_
  have hE : G.energy f = 0 := by
    rw [G.energy_eq_neg_integ]
    have h0 : (fun x => f x * G.lap f x) = fun _ => (0 : ℝ) := by
      funext x
      rw [hf x, hlam]
      ring
    rw [h0]
    simp [integ]
  obtain ⟨x, hx⟩ := hne
  exact hx (hconn.eq_zero_of_energy_eq_zero hE hmean x)

/-- Integrating a speed bound along the heat flow: if `|Δ P_s f(z)| ≤ φ'(s)` for `s > 0` then
`|P_T f(z) - f(z)| ≤ φ(T) - φ(0)`. -/
theorem abs_heat_sub_le {φ φ' : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Ici 0))
    (hφd : ∀ s, 0 < s → HasDerivAt φ (φ' s) s) (f : V → ℝ) (z : V)
    (hspeed : ∀ s, 0 < s → |G.lap (G.heat s f) z| ≤ φ' s) {T : ℝ} (hT : 0 ≤ T) :
    |G.heat T f z - f z| ≤ φ T - φ 0 := by
  have hc : ContinuousOn (fun r => G.heat r f z) (Set.Ici 0) := fun s _ =>
    (G.hasDerivAt_heat_coord f s z).continuousAt.continuousWithinAt
  have h1 := le_of_hasDerivAt_nonneg_Ioi (F := fun r => φ r - G.heat r f z)
    (F' := fun s => φ' s - G.lap (G.heat s f) z) (hφc.sub hc)
    (fun s hs => (hφd s hs).sub (G.hasDerivAt_heat_coord f s z))
    (fun s hs => by
      have h := abs_le.1 (hspeed s hs)
      linarith) hT
  have h2 := le_of_hasDerivAt_nonneg_Ioi (F := fun r => φ r + G.heat r f z)
    (F' := fun s => φ' s + G.lap (G.heat s f) z) (hφc.add hc)
    (fun s hs => (hφd s hs).add (G.hasDerivAt_heat_coord f s z))
    (fun s hs => by
      have h := abs_le.1 (hspeed s hs)
      linarith) hT
  simp only [G.heat_zero_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- From a uniform bound on the heat displacement `|P_T f - f| ≤ B` and a positive Poincaré
constant, deduce the oscillation bound `|f(x) - f(y)| ≤ 2B`. -/
theorem abs_sub_le_of_heat_dist_le {c B : ℝ} (hc : 0 < c) (hP : G.Poincare c) (f : V → ℝ)
    (hB : ∀ T : ℝ, 0 ≤ T → ∀ z, |G.heat T f z - f z| ≤ B) (x y : V) : |f x - f y| ≤ 2 * B := by
  obtain ⟨M, hM⟩ := G.heat_osc_le hP f x y
  refine le_of_forall_exp_decay hc (M := M) fun T hT => ?_
  have h1 := hB T hT x
  have h2 := hB T hT y
  have h3 := hM T hT
  have e : f x - f y =
      -(G.heat T f x - f x) + (G.heat T f x - G.heat T f y) + (G.heat T f y - f y) := by ring
  rw [e]
  have h4 := abs_add_three (-(G.heat T f x - f x)) (G.heat T f x - G.heat T f y)
    (G.heat T f y - f y)
  rw [abs_neg] at h4
  linarith

/-- **Oscillation bound under `CD(K, ∞)` with `K > 0`:** if `Γ(f) ≤ c` pointwise and all
weighted degrees are at most `D`, then `|f(x) - f(y)| ≤ 2 √(2 D c) / K`. -/
theorem abs_sub_le_of_CDInf {K D c : ℝ} (hK : 0 < K) (hCD : G.CDInf K) (hconn : G.Connected)
    (hD : ∀ x, G.deg x ≤ D) {f : V → ℝ} (hc : ∀ x, G.gam f f x ≤ c) (x y : V) :
    |f x - f y| ≤ 2 * (Real.sqrt (2 * D * c) / K) := by
  have hc0 : 0 ≤ c := le_trans (G.gam_self_nonneg f x) (hc x)
  have hD0 : 0 ≤ D := le_trans (G.deg_nonneg x) (hD x)
  have hDc : 0 ≤ 2 * D * c := by positivity
  refine G.abs_sub_le_of_heat_dist_le hK (G.poincare_of_CDInf hCD hconn) f (fun T hT z => ?_) x y
  have hφd : ∀ s, HasDerivAt
      (fun r => -(Real.sqrt (2 * D * c) / K) * Real.exp (-K * r))
      (-(Real.sqrt (2 * D * c) / K) * (Real.exp (-K * s) * -K)) s := fun s =>
    (hasDerivAt_exp_mul (-K) s).const_mul _
  have hspeed : ∀ s, 0 < s → |G.lap (G.heat s f) z| ≤
      -(Real.sqrt (2 * D * c) / K) * (Real.exp (-K * s) * -K) := by
    intro s hs
    have e : -(Real.sqrt (2 * D * c) / K) * (Real.exp (-K * s) * -K) =
        Real.sqrt (2 * D * c) * Real.exp (-K * s) := by
      field_simp
    rw [e]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    have h1 := G.lap_sq_le (G.heat s f) z
    have h2 := G.gam_heat_le hCD f hs.le z
    have h3 := G.heat_le_const hs.le hc z
    have hexp := Real.exp_pos (-(2 * K) * s)
    have e2 : (Real.sqrt (2 * D * c) * Real.exp (-K * s)) ^ 2 =
        2 * D * c * Real.exp (-(2 * K) * s) := by
      rw [mul_pow, Real.sq_sqrt hDc, sq, ← Real.exp_add]
      congr 2
      ring
    rw [e2]
    have h5 : G.gam (G.heat s f) (G.heat s f) z ≤ Real.exp (-(2 * K) * s) * c :=
      le_trans h2 (mul_le_mul_of_nonneg_left h3 hexp.le)
    have h6 : 0 ≤ Real.exp (-(2 * K) * s) * c := mul_nonneg hexp.le hc0
    have hdz := G.deg_nonneg z
    calc G.lap (G.heat s f) z ^ 2 ≤ 2 * G.deg z * G.gam (G.heat s f) (G.heat s f) z := h1
      _ ≤ 2 * G.deg z * (Real.exp (-(2 * K) * s) * c) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 2 * D * (Real.exp (-(2 * K) * s) * c) :=
          mul_le_mul_of_nonneg_right (by linarith [hD z]) h6
      _ = 2 * D * c * Real.exp (-(2 * K) * s) := by ring
  have h := G.abs_heat_sub_le (φ := fun r => -(Real.sqrt (2 * D * c) / K) * Real.exp (-K * r))
    (fun s _ => (hφd s).continuousAt.continuousWithinAt) (fun s _ => hφd s) f z hspeed hT
  have hbound : -(Real.sqrt (2 * D * c) / K) * Real.exp (-K * T) -
      -(Real.sqrt (2 * D * c) / K) * Real.exp (-K * 0) ≤ Real.sqrt (2 * D * c) / K := by
    rw [mul_zero, Real.exp_zero]
    have h1 : 0 ≤ Real.sqrt (2 * D * c) / K := div_nonneg (Real.sqrt_nonneg _) hK.le
    have h2 := Real.exp_pos (-K * T)
    nlinarith
  exact le_trans h hbound

/-- A function that is `1`-Lipschitz along every edge has `Γ(f) ≤ Deg / 2`. -/
theorem gam_le_of_edge_lipschitz {f : V → ℝ} (hLip : ∀ x y, 0 < G.w x y → |f y - f x| ≤ 1)
    (x : V) : G.gam f f x ≤ G.deg x / 2 := by
  have hm := G.m_pos x
  have hsum : ∑ y, G.w x y * ((f y - f x) * (f y - f x)) ≤ ∑ y, G.w x y := by
    refine Finset.sum_le_sum fun y _ => ?_
    rcases (G.w_nonneg x y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have h1 := abs_le.1 (hLip x y hpos)
      have h2 : (f y - f x) * (f y - f x) ≤ 1 := by nlinarith
      calc G.w x y * ((f y - f x) * (f y - f x)) ≤ G.w x y * 1 :=
            mul_le_mul_of_nonneg_left h2 (G.w_nonneg x y)
        _ = G.w x y := mul_one _
  have e : G.deg x / 2 = (∑ y, G.w x y) / (2 * G.m x) := by
    unfold deg
    field_simp
  rw [e]
  unfold gam
  gcongr

/-- **Liu–Münch–Peyerimhoff combinatorial diameter bound.** On a connected weighted graph
satisfying `CD(K, ∞)` with `K > 0` and weighted degrees at most `D`, every function that is
`1`-Lipschitz along edges has oscillation at most `2 D / K`; equivalently (Kantorovich-dual
form) the combinatorial diameter satisfies `diam_d(G) ≤ 2 Deg_max / K`. -/
theorem diam_le_of_CDInf {K D : ℝ} (hK : 0 < K) (hCD : G.CDInf K) (hconn : G.Connected)
    (hD : ∀ x, G.deg x ≤ D) {f : V → ℝ} (hLip : ∀ x y, 0 < G.w x y → |f y - f x| ≤ 1)
    (x y : V) : |f x - f y| ≤ 2 * D / K := by
  have hD0 : 0 ≤ D := le_trans (G.deg_nonneg x) (hD x)
  have h := G.abs_sub_le_of_CDInf hK hCD hconn hD (c := D / 2)
    (fun z => le_trans (G.gam_le_of_edge_lipschitz hLip z) (by linarith [hD z])) x y
  have e : Real.sqrt (2 * D * (D / 2)) = D := by
    have e1 : 2 * D * (D / 2) = D ^ 2 := by ring
    rw [e1, Real.sqrt_sq hD0]
  rw [e] at h
  calc |f x - f y| ≤ 2 * (D / K) := h
    _ = 2 * D / K := by ring

/-- Metric form of the combinatorial diameter bound: any function `d : V → V → ℝ` vanishing on
the diagonal whose slices `d x₀ ·` are `1`-Lipschitz along edges (such as the graph distance)
satisfies `d x y ≤ 2 Deg_max / K` under `CD(K, ∞)`, `K > 0`. -/
theorem dist_le_of_CDInf {K D : ℝ} (hK : 0 < K) (hCD : G.CDInf K) (hconn : G.Connected)
    (hD : ∀ x, G.deg x ≤ D) (d : V → V → ℝ) (hd0 : ∀ x, d x x = 0)
    (hdLip : ∀ x₀ x y, 0 < G.w x y → |d x₀ y - d x₀ x| ≤ 1) (x y : V) : d x y ≤ 2 * D / K := by
  have h := G.diam_le_of_CDInf hK hCD hconn hD (f := d x) (hdLip x) y x
  rw [hd0, sub_zero] at h
  exact le_trans (le_abs_self _) h

/-- **Liu–Münch–Peyerimhoff `CD(K, n)` diameter bound, resistance-metric form.** On a connected
weighted graph satisfying `CD(K, n)` with `K > 0` and `0 < n`, every function with `Γ(f) ≤ 1`
pointwise has oscillation at most `π √(n / K)`. The supremum of such oscillations is the
*resistance* distance `ρ`, so this is `diam_ρ(G) ≤ π √(n / K)`; the bound is **not** a bound on
the combinatorial diameter without an additional degree factor (see `diam_le_of_CD`). -/
theorem abs_sub_le_of_CD {K n : ℝ} (hK : 0 < K) (hn : 0 < n) (hCD : G.CD K n)
    (hconn : G.Connected) {f : V → ℝ} (hf : ∀ x, G.gam f f x ≤ 1) (x y : V) :
    |f x - f y| ≤ Real.pi * Real.sqrt (n / K) := by
  have hCDinf : G.CDInf K := CD.toCDInf hn hCD
  have hA0 : 0 ≤ Real.sqrt (n / K) := Real.sqrt_nonneg _
  have hnK : 0 ≤ n / K := by positivity
  have key : ∀ T : ℝ, 0 ≤ T → ∀ z, |G.heat T f z - f z| ≤ Real.pi / 2 * Real.sqrt (n / K) := by
    intro T hT z
    have hpos : ∀ s : ℝ, 0 < s → 0 < Real.exp (2 * K * s) - 1 := by
      intro s hs
      have h1 : 0 < 2 * K * s := by positivity
      have h2 := Real.add_one_lt_exp h1.ne'
      linarith
    have hφd : ∀ s, 0 < s → HasDerivAt
        (fun r => Real.sqrt (n / K) * Real.arctan (Real.sqrt (Real.exp (2 * K * r) - 1)))
        (Real.sqrt (n / K) * (K / Real.sqrt (Real.exp (2 * K * s) - 1))) s := by
      intro s hs
      have he := (hasDerivAt_exp_mul (2 * K) s).sub_const 1
      have hat := (he.sqrt (hpos s hs).ne').arctan
      have e : 1 / (1 + Real.sqrt (Real.exp (2 * K * s) - 1) ^ 2) *
          (Real.exp (2 * K * s) * (2 * K) / (2 * Real.sqrt (Real.exp (2 * K * s) - 1))) =
          K / Real.sqrt (Real.exp (2 * K * s) - 1) := by
        rw [Real.sq_sqrt (hpos s hs).le]
        have hE := Real.exp_pos (2 * K * s)
        have hs0 : Real.sqrt (Real.exp (2 * K * s) - 1) ≠ 0 :=
          (Real.sqrt_pos.2 (hpos s hs)).ne'
        have e1 : 1 + (Real.exp (2 * K * s) - 1) = Real.exp (2 * K * s) := by ring
        rw [e1]
        field_simp
      rw [e] at hat
      exact hat.const_mul _
    have hφc : ContinuousOn
        (fun r => Real.sqrt (n / K) * Real.arctan (Real.sqrt (Real.exp (2 * K * r) - 1)))
        (Set.Ici 0) := by
      apply Continuous.continuousOn
      exact continuous_const.mul (Real.continuous_arctan.comp
        (Real.continuous_sqrt.comp ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).sub continuous_const)))
    have hspeed : ∀ s, 0 < s → |G.lap (G.heat s f) z| ≤
        Real.sqrt (n / K) * (K / Real.sqrt (Real.exp (2 * K * s) - 1)) := by
      intro s hs
      have hq := hpos s hs
      have hsq0 := Real.sqrt_pos.2 hq
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hA0 (div_nonneg hK.le hsq0.le))
      have e2 : (Real.sqrt (n / K) * (K / Real.sqrt (Real.exp (2 * K * s) - 1))) ^ 2 =
          n * K / (Real.exp (2 * K * s) - 1) := by
        rw [mul_pow, div_pow, Real.sq_sqrt hnK, Real.sq_sqrt hq.le]
        field_simp
      rw [e2]
      have h1 := G.gam_heat_le_of_CD hK.ne' hn hCD f hs.le z
      have h2 := G.gam_self_nonneg (G.heat s f) z
      have h3 := G.heat_le_const hs.le hf z
      have hEpos : 0 < Real.exp (-(2 * K) * s) := Real.exp_pos _
      have hEq : Real.exp (2 * K * s) = (Real.exp (-(2 * K) * s))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      have h4 : (1 - Real.exp (-(2 * K) * s)) / (K * n) * G.lap (G.heat s f) z ^ 2 ≤
          Real.exp (-(2 * K) * s) := by
        have := mul_le_mul_of_nonneg_left h3 hEpos.le
        linarith
      have hKn : 0 < K * n := mul_pos hK hn
      have h5 : (1 - Real.exp (-(2 * K) * s)) * G.lap (G.heat s f) z ^ 2 ≤
          Real.exp (-(2 * K) * s) * (K * n) := by
        have h6 := mul_le_mul_of_nonneg_right h4 hKn.le
        have e3 : (1 - Real.exp (-(2 * K) * s)) / (K * n) * G.lap (G.heat s f) z ^ 2 * (K * n) =
            (1 - Real.exp (-(2 * K) * s)) * G.lap (G.heat s f) z ^ 2 := by
          field_simp
        rw [e3] at h6
        exact h6
      rw [hEq] at hq ⊢
      rw [le_div_iff₀ hq]
      have e4 : G.lap (G.heat s f) z ^ 2 * ((Real.exp (-(2 * K) * s))⁻¹ - 1) =
          (1 - Real.exp (-(2 * K) * s)) * G.lap (G.heat s f) z ^ 2 /
            Real.exp (-(2 * K) * s) := by
        field_simp
      rw [e4, div_le_iff₀ hEpos]
      linarith
    have h := G.abs_heat_sub_le hφc hφd f z hspeed hT
    simp only [mul_zero, Real.exp_zero, sub_self, Real.sqrt_zero, Real.arctan_zero, sub_zero] at h
    have hat := Real.arctan_lt_pi_div_two (Real.sqrt (Real.exp (2 * K * T) - 1))
    calc |G.heat T f z - f z|
        ≤ Real.sqrt (n / K) * Real.arctan (Real.sqrt (Real.exp (2 * K * T) - 1)) := h
      _ ≤ Real.sqrt (n / K) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hat.le hA0
      _ = Real.pi / 2 * Real.sqrt (n / K) := by ring
  have h := G.abs_sub_le_of_heat_dist_le hK (G.poincare_of_CDInf hCDinf hconn) f key x y
  calc |f x - f y| ≤ 2 * (Real.pi / 2 * Real.sqrt (n / K)) := h
    _ = Real.pi * Real.sqrt (n / K) := by ring

/-- The **resistance distance** `ρ(x, y) = sup {f(y) - f(x) : Γ(f) ≤ 1}`. -/
noncomputable def resDist (x y : V) : ℝ :=
  sSup {r : ℝ | ∃ f : V → ℝ, (∀ z, G.gam f f z ≤ 1) ∧ r = f y - f x}

/-- **`diam_ρ(G) ≤ π √(n / K)` under `CD(K, n)`** (Liu–Münch–Peyerimhoff), stated for the
resistance distance itself. -/
theorem resDist_le_of_CD {K n : ℝ} (hK : 0 < K) (hn : 0 < n) (hCD : G.CD K n)
    (hconn : G.Connected) (x y : V) : G.resDist x y ≤ Real.pi * Real.sqrt (n / K) := by
  unfold resDist
  refine csSup_le ⟨0, fun _ => 0, fun z => ?_, by simp⟩ ?_
  · have h0 : G.gam (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) z = 0 := by simp [gam]
    rw [h0]
    exact zero_le_one
  · rintro r ⟨f, hf, rfl⟩
    have h := G.abs_sub_le_of_CD hK hn hCD hconn hf x y
    rw [abs_sub_comm] at h
    exact le_trans (le_abs_self _) h

/-- Every admissible potential is a lower bound for the resistance distance (under the
hypotheses guaranteeing that the resistance distance is finite). -/
theorem le_resDist_of_CD {K n : ℝ} (hK : 0 < K) (hn : 0 < n) (hCD : G.CD K n)
    (hconn : G.Connected) {f : V → ℝ} (hf : ∀ z, G.gam f f z ≤ 1) (x y : V) :
    f y - f x ≤ G.resDist x y := by
  unfold resDist
  refine le_csSup ⟨Real.pi * Real.sqrt (n / K), ?_⟩ ⟨f, hf, rfl⟩
  rintro r ⟨g, hg, rfl⟩
  have h := G.abs_sub_le_of_CD hK hn hCD hconn hg x y
  rw [abs_sub_comm] at h
  exact le_trans (le_abs_self _) h

/-- Edge control by the resistance metric: if `Γ(f)(x) ≤ 1` then along an edge of positive
weight `(f(y) - f(x))² ≤ 2 m(x) / w(x, y)`. In particular resistance potentials may vary by
more than `1` along an edge (by `√2` for the combinatorial Laplacian), so the resistance
diameter is **not** dominated by the combinatorial diameter. -/
theorem sq_sub_le_of_gam_le_one {f : V → ℝ} {x y : V} (hf : G.gam f f x ≤ 1)
    (hw : 0 < G.w x y) : (f y - f x) ^ 2 ≤ 2 * G.m x / G.w x y := by
  have hm := G.m_pos x
  have h1 : G.w x y * ((f y - f x) * (f y - f x)) ≤
      ∑ z, G.w x z * ((f z - f x) * (f z - f x)) :=
    Finset.single_le_sum (f := fun z => G.w x z * ((f z - f x) * (f z - f x)))
      (fun z _ => mul_nonneg (G.w_nonneg x z) (mul_self_nonneg _)) (Finset.mem_univ y)
  have h2 : ∑ z, G.w x z * ((f z - f x) * (f z - f x)) ≤ 2 * G.m x := by
    unfold gam at hf
    rw [div_le_one (by positivity)] at hf
    exact hf
  rw [le_div_iff₀ hw]
  nlinarith

/-- **Combinatorial diameter under `CD(K, n)` (with the necessary degree factor).** Every
function that is `1`-Lipschitz along edges has oscillation at most `π √(n / K) · √(D / 2)`
when all weighted degrees are at most `D`: the combinatorial metric is dominated by
`√(Deg_max / 2)` times the resistance metric. -/
theorem diam_le_of_CD {K n D : ℝ} (hK : 0 < K) (hn : 0 < n) (hCD : G.CD K n)
    (hconn : G.Connected) (hD0 : 0 < D) (hD : ∀ x, G.deg x ≤ D) {f : V → ℝ}
    (hLip : ∀ x y, 0 < G.w x y → |f y - f x| ≤ 1) (x y : V) :
    |f x - f y| ≤ Real.pi * Real.sqrt (n / K) * Real.sqrt (D / 2) := by
  have hs : Real.sqrt (2 / D) ^ 2 = 2 / D := Real.sq_sqrt (by positivity)
  have hg : ∀ z, G.gam (fun v => Real.sqrt (2 / D) * f v)
      (fun v => Real.sqrt (2 / D) * f v) z ≤ 1 := by
    intro z
    rw [G.gam_smul_smul, hs]
    have h1 := G.gam_le_of_edge_lipschitz hLip z
    have h2 := hD z
    calc 2 / D * G.gam f f z ≤ 2 / D * (D / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  have h := G.abs_sub_le_of_CD hK hn hCD hconn hg x y
  have e : Real.sqrt (2 / D) * f x - Real.sqrt (2 / D) * f y =
      Real.sqrt (2 / D) * (f x - f y) := by ring
  rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hss : Real.sqrt (2 / D) * Real.sqrt (D / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have e1 : 2 / D * (D / 2) = 1 := by field_simp
    rw [e1, Real.sqrt_one]
  calc |f x - f y| = (Real.sqrt (2 / D) * |f x - f y|) * Real.sqrt (D / 2) := by
        rw [mul_right_comm, hss, one_mul]
    _ ≤ (Real.pi * Real.sqrt (n / K)) * Real.sqrt (D / 2) :=
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

/-! ## Section 9: Dimension trade-off, automorphism invariance, and complete graphs -/

variable {G} in
/-- **Curvature-dimension trade-off:** `CD(K, ∞)` together with the degree bound `Deg ≤ D`
implies `CD(K - 2D/n, n)` for every `0 < n` (because `(Δf)² ≤ 2 Deg · Γ(f)`). -/
theorem CDInf.toCD {K D n : ℝ} (h : G.CDInf K) (hD : ∀ x, G.deg x ≤ D) (hn : 0 < n) :
    G.CD (K - 2 * D / n) n := by
  intro x f
  have h1 := h f x
  have h2 := G.lap_sq_le f x
  have h3 := G.gam_self_nonneg f x
  have h4 : G.lap f x ^ 2 / n ≤ 2 * D / n * G.gam f f x := by
    rw [div_le_iff₀ hn]
    have e : 2 * D / n * G.gam f f x * n = 2 * D * G.gam f f x := by field_simp
    rw [e]
    nlinarith [hD x, G.deg_nonneg x]
  linarith

/-- The Laplacian is equivariant under weight- and measure-preserving bijections. -/
theorem lap_comp_equiv (σ : V ≃ V) (hw : ∀ x y, G.w (σ x) (σ y) = G.w x y)
    (hm : ∀ x, G.m (σ x) = G.m x) (f : V → ℝ) (x : V) :
    G.lap (fun z => f (σ z)) x = G.lap f (σ x) := by
  simp only [lap]
  rw [hm x]
  congr 1
  rw [← Equiv.sum_comp σ (fun y => G.w (σ x) y * (f y - f (σ x)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  show G.w x y * (f (σ y) - f (σ x)) = G.w (σ x) (σ y) * (f (σ y) - f (σ x))
  rw [hw x y]

/-- The carré du champ is equivariant under weight- and measure-preserving bijections. -/
theorem gam_comp_equiv (σ : V ≃ V) (hw : ∀ x y, G.w (σ x) (σ y) = G.w x y)
    (hm : ∀ x, G.m (σ x) = G.m x) (f g : V → ℝ) (x : V) :
    G.gam (fun z => f (σ z)) (fun z => g (σ z)) x = G.gam f g (σ x) := by
  simp only [gam]
  rw [hm x]
  congr 1
  rw [← Equiv.sum_comp σ (fun y => G.w (σ x) y * ((f y - f (σ x)) * (g y - g (σ x))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  show G.w x y * ((f (σ y) - f (σ x)) * (g (σ y) - g (σ x))) =
    G.w (σ x) (σ y) * ((f (σ y) - f (σ x)) * (g (σ y) - g (σ x)))
  rw [hw x y]

/-- `Γ₂` is equivariant under weight- and measure-preserving bijections. -/
theorem gam2_comp_equiv (σ : V ≃ V) (hw : ∀ x y, G.w (σ x) (σ y) = G.w x y)
    (hm : ∀ x, G.m (σ x) = G.m x) (f : V → ℝ) (x : V) :
    G.gam2 (fun z => f (σ z)) x = G.gam2 f (σ x) := by
  unfold gam2
  have h1 : G.gam (fun z => f (σ z)) (fun z => f (σ z)) = fun z => G.gam f f (σ z) := by
    funext z
    exact G.gam_comp_equiv σ hw hm f f z
  have h2 : G.lap (fun z => f (σ z)) = fun z => G.lap f (σ z) := by
    funext z
    exact G.lap_comp_equiv σ hw hm f z
  rw [h1, h2, G.lap_comp_equiv σ hw hm (G.gam f f) x, G.gam_comp_equiv σ hw hm f (G.lap f) x]

/-- **Vertex-transitive reduction for `CD(K, ∞)`:** if the pointwise inequality
`K Γ(f)(x₀) ≤ Γ₂(f)(x₀)` holds at one vertex `x₀` and every vertex is the image of `x₀` under a
weight- and measure-preserving bijection, then `CD(K, ∞)` holds globally. -/
theorem CDInf_of_transitive {K : ℝ} (x₀ : V) (h₀ : ∀ f : V → ℝ, K * G.gam f f x₀ ≤ G.gam2 f x₀)
    (htrans : ∀ x, ∃ σ : V ≃ V, (∀ a b, G.w (σ a) (σ b) = G.w a b) ∧
      (∀ a, G.m (σ a) = G.m a) ∧ σ x₀ = x) : G.CDInf K := by
  intro f x
  obtain ⟨σ, hw, hm, rfl⟩ := htrans x
  have h1 := h₀ (fun z => f (σ z))
  rw [G.gam_comp_equiv σ hw hm, G.gam2_comp_equiv σ hw hm] at h1
  exact h1

/-- A weighted graph from natural-number edge weights and a positive natural vertex measure
(convenient for concrete instances whose combinatorial side conditions are `decide`-checkable). -/
noncomputable def ofNat {W : Type} [Fintype W] (A : W → W → ℕ) (μ : W → ℕ)
    (hA : ∀ x y, A x y = A y x) (hμ : ∀ x, 0 < μ x) : WGraph W where
  w := fun x y => (A x y : ℝ)
  m := fun x => (μ x : ℝ)
  w_symm := fun x y => by rw [hA x y]
  w_nonneg := fun x y => Nat.cast_nonneg _
  m_pos := fun x => Nat.cast_pos.2 (hμ x)

/-- The **complete graph** on `W` with unit edge weights and counting measure. -/
noncomputable def complete (W : Type) [Fintype W] [DecidableEq W] : WGraph W where
  w := fun x y => if x = y then 0 else 1
  m := fun _ => 1
  w_symm := fun x y => by
    by_cases h : x = y
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  w_nonneg := fun x y => by
    by_cases h : x = y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact zero_le_one
  m_pos := fun _ => one_pos

section Complete

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Laplacian of the complete graph: `Δf(x) = ∑_y (f(y) - f(x))`. -/
theorem complete_lap (f : W → ℝ) (x : W) : (complete W).lap f x = ∑ y, (f y - f x) := by
  simp only [lap, complete, div_one]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h, one_mul]

/-- Carré du champ of the complete graph. -/
theorem complete_gam (f g : W → ℝ) (x : W) :
    (complete W).gam f g x = (∑ y, (f y - f x) * (g y - g x)) / 2 := by
  simp only [gam, complete, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h, one_mul]

/-- On the complete graph `Δf(y) - Δf(x) = -N (f(y) - f(x))` with `N = |W|`. -/
theorem complete_lap_sub (f : W → ℝ) (x y : W) :
    (complete W).lap f y - (complete W).lap f x = -(Fintype.card W : ℝ) * (f y - f x) := by
  rw [complete_lap, complete_lap, ← Finset.sum_sub_distrib]
  have h : ∀ z ∈ (Finset.univ : Finset W), f z - f y - (f z - f x) = -(f y - f x) :=
    fun z _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- On the complete graph `Γ(f, Δf) = -N Γ(f, f)`. -/
theorem complete_gam_lap (f : W → ℝ) (x : W) :
    (complete W).gam f ((complete W).lap f) x =
      -(Fintype.card W : ℝ) * (complete W).gam f f x := by
  rw [complete_gam, complete_gam, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [complete_lap_sub]
  ring

/-- On the complete graph the total carré du champ dominates twice its value at any vertex. -/
theorem complete_sum_gam_ge (f : W → ℝ) (x : W) :
    2 * (complete W).gam f f x ≤ ∑ y, (complete W).gam f f y := by
  have hpt : ∀ y, (if y = x then (complete W).gam f f x else 0) +
      (if x = y then 0 else (f x - f y) * (f x - f y) / 2) ≤ (complete W).gam f f y := by
    intro y
    by_cases h : y = x
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_add, complete_gam]
      have h1 := Finset.single_le_sum (f := fun z => (f z - f y) * (f z - f y))
        (fun z _ => mul_self_nonneg _) (Finset.mem_univ x)
      have h2 : (f x - f y) * (f x - f y) ≤ ∑ z, (f z - f y) * (f z - f y) := h1
      linarith
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset W)) => hpt y)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
    at hsum
  have e : ∑ y, (if x = y then 0 else (f x - f y) * (f x - f y) / 2) =
      (complete W).gam f f x := by
    rw [complete_gam, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst h
      simp
    · rw [ite_eq_right h]
      ring
  rw [e] at hsum
  linarith

/-- **Complete graphs satisfy `CD((N + 2) / 2, ∞)`** with `N = |W|`. -/
theorem complete_CDInf : (complete W).CDInf (((Fintype.card W : ℝ) + 2) / 2) := by
  intro f x
  have h1 : (complete W).gam2 f x = (∑ y, (complete W).gam f f y) / 2 +
      (Fintype.card W : ℝ) / 2 * (complete W).gam f f x := by
    unfold gam2
    rw [complete_gam_lap, complete_lap, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h1]
  have h2 := complete_sum_gam_ge f x
  linarith

/-- Weighted degrees of the complete graph: `Deg(x) = N - 1`. -/
theorem complete_deg (x : W) : (complete W).deg x = (Fintype.card W : ℝ) - 1 := by
  simp only [deg, complete, div_one]
  have h : ∀ y ∈ (Finset.univ : Finset W),
      (if x = y then (0 : ℝ) else 1) = 1 - (if x = y then 1 else 0) := by
    intro y _
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ite_eq_left hxy, sub_self]
    · rw [ite_eq_right hxy, ite_eq_right hxy, sub_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq Finset.univ x, ite_eq_left (Finset.mem_univ x)]

/-- Complete graphs are connected. -/
theorem complete_connected : (complete W).Connected := by
  intro x y
  by_cases h : x = y
  · subst h
    exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ?_
    show (0 : ℝ) < if x = y then 0 else 1
    rw [ite_eq_right h]
    exact one_pos

/-- **Complete graphs satisfy `CD((N + 2)/2 - 2(N - 1)/n, n)`** for every `0 < n`. -/
theorem complete_CD {n : ℝ} (hn : 0 < n) :
    (complete W).CD (((Fintype.card W : ℝ) + 2) / 2 - 2 * ((Fintype.card W : ℝ) - 1) / n) n :=
  CDInf.toCD complete_CDInf (fun x => (complete_deg x).le) hn

/-- Lichnerowicz spectral gap of complete graphs: Poincaré inequality with constant
`(N + 2) / 2`. -/
theorem complete_poincare : (complete W).Poincare (((Fintype.card W : ℝ) + 2) / 2) :=
  (complete W).poincare_of_CDInf complete_CDInf complete_connected

/-- Combinatorial diameter bound for complete graphs from `CD((N + 2)/2, ∞)`: every edge-wise
`1`-Lipschitz function has oscillation at most `4 (N - 1) / (N + 2)` (equal to `1` for `N = 2`,
so the Liu–Münch–Peyerimhoff bound `2 Deg_max / K` is attained by `K_2`). -/
theorem complete_diam_le {f : W → ℝ} (hLip : ∀ x y, x ≠ y → |f y - f x| ≤ 1) (x y : W) :
    |f x - f y| ≤ 4 * ((Fintype.card W : ℝ) - 1) / ((Fintype.card W : ℝ) + 2) := by
  have hN : (0 : ℝ) < (Fintype.card W : ℝ) + 2 := by positivity
  have h := (complete W).diam_le_of_CDInf (K := ((Fintype.card W : ℝ) + 2) / 2)
    (D := (Fintype.card W : ℝ) - 1) (by positivity) complete_CDInf complete_connected
    (fun z => (complete_deg z).le) (f := f) (fun a b hab => by
      have hne : a ≠ b := by
        intro hab'
        have h0 : (complete W).w a b = 0 := by
          show (if a = b then (0 : ℝ) else 1) = 0
          rw [ite_eq_left hab']
        rw [h0] at hab
        exact lt_irrefl _ hab
      exact hLip a b hne) x y
  have e : 2 * ((Fintype.card W : ℝ) - 1) / (((Fintype.card W : ℝ) + 2) / 2) =
      4 * ((Fintype.card W : ℝ) - 1) / ((Fintype.card W : ℝ) + 2) := by
    field_simp
    ring
  rw [e] at h
  exact h

end Complete

/-! ## Section 10: Concrete witnesses `K_2`, `K_4`, and the normalized `3`-cube `Q_3` -/

/-- **`K_2` is Lichnerowicz-sharp for every dimension `n > 1`:** `K_2` satisfies
`CD(2 - 2/n, n)`, whose Lichnerowicz constant `n K / (n - 1)` equals `2`, and `2` is an
eigenvalue of `-Δ` (eigenfunction `(1, -1)`). -/
theorem k2_lichnerowicz_sharp {n : ℝ} (hn : 1 < n) :
    (complete (Fin 2)).CD (2 - 2 / n) n ∧
      n * (2 - 2 / n) / (n - 1) = 2 ∧
      (complete (Fin 2)).Poincare 2 ∧
      (∀ x, (complete (Fin 2)).lap ![1, -1] x = -2 * (![1, -1] : Fin 2 → ℝ) x) := by
  have hn0 : 0 < n := by linarith
  have hCD : (complete (Fin 2)).CD (2 - 2 / n) n := by
    have h := complete_CD (W := Fin 2) hn0
    have e : ((Fintype.card (Fin 2) : ℝ) + 2) / 2 - 2 * ((Fintype.card (Fin 2) : ℝ) - 1) / n =
        2 - 2 / n := by
      simp only [Fintype.card_fin]
      norm_num
    rw [e] at h
    exact h
  have e2 : n * (2 - 2 / n) / (n - 1) = 2 := by
    have h1 : n - 1 ≠ 0 := by linarith
    field_simp
  refine ⟨hCD, e2, ?_, ?_⟩
  · have h := (complete (Fin 2)).lichnerowicz_poincare hn hCD complete_connected
    rw [e2] at h
    exact h
  · intro x
    rw [complete_lap, Fin.sum_univ_two]
    fin_cases x <;> simp <;> norm_num

/-- **`K_4` witnesses:** `CD(3, ∞)`, `CD(3/2, 4)`, Lichnerowicz constants `3` and `2`, and the
true spectral gap `4` (eigenfunction `(1, -1, 0, 0)`), so the Bakry–Émery Lichnerowicz estimate
is strict on `K_4`. -/
theorem k4_curvature_witnesses :
    (complete (Fin 4)).CDInf 3 ∧ (complete (Fin 4)).CD (3 / 2) 4 ∧
      (complete (Fin 4)).Poincare 3 ∧ (4 : ℝ) * (3 / 2) / (4 - 1) = 2 ∧
      (∀ x, (complete (Fin 4)).lap ![1, -1, 0, 0] x = -4 * (![1, -1, 0, 0] : Fin 4 → ℝ) x) := by
  have hInf : (complete (Fin 4)).CDInf 3 := by
    have h := complete_CDInf (W := Fin 4)
    have e : ((Fintype.card (Fin 4) : ℝ) + 2) / 2 = 3 := by
      simp only [Fintype.card_fin]
      norm_num
    rw [e] at h
    exact h
  have hCD : (complete (Fin 4)).CD (3 / 2) 4 := by
    have h := complete_CD (W := Fin 4) (n := 4) (by norm_num)
    have e : ((Fintype.card (Fin 4) : ℝ) + 2) / 2 - 2 * ((Fintype.card (Fin 4) : ℝ) - 1) / 4 =
        3 / 2 := by
      simp only [Fintype.card_fin]
      norm_num
    rw [e] at h
    exact h
  refine ⟨hInf, hCD, (complete (Fin 4)).poincare_of_CDInf hInf complete_connected, by norm_num, ?_⟩
  intro x
  rw [complete_lap, Fin.sum_univ_four]
  fin_cases x <;> simp <;> norm_num

/-- Adjacency table of the `3`-cube `Q_3` on `Fin 8` (`x ~ y` iff `x xor y ∈ {1, 2, 4}`). -/
def q3Adj : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0, 1, 0],
    ![0, 1, 1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1, 1, 0], ![0, 1, 0, 0, 1, 0, 0, 1],
    ![0, 0, 1, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 1, 0]]

/-- Bitwise-xor translation on `Fin 8`, the vertex-transitive symmetry of `Q_3`. -/
def q3Xor (a x : Fin 8) : Fin 8 := a ^^^ x

/-- **Decidable combinatorial witnesses for `Q_3`:** symmetric adjacency, `3`-regularity,
`12` edges, bipartiteness by parity, xor-translations are adjacency-preserving involutions
acting transitively, and the antipodal pair `0, 7` has no common neighbour. -/
theorem q3_decide_witnesses :
    (∀ x y, q3Adj x y = q3Adj y x) ∧ (∀ x, ∑ y, q3Adj x y = 3) ∧
      (∑ x, ∑ y, q3Adj x y = 24) ∧
      (∀ x y, q3Adj x y = 1 → (x.val.testBit 0 ^^ x.val.testBit 1 ^^ x.val.testBit 2) ≠
        (y.val.testBit 0 ^^ y.val.testBit 1 ^^ y.val.testBit 2)) ∧
      (∀ a x, q3Xor a (q3Xor a x) = x) ∧
      (∀ a x y, q3Adj (q3Xor a x) (q3Xor a y) = q3Adj x y) ∧
      (∀ a, q3Xor a 0 = a) ∧ (∀ z, q3Adj 0 z * q3Adj z 7 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The **normalized `3`-cube**: unit edge weights and vertex measure `m ≡ 3 = deg`. -/
noncomputable def graphQ3 : WGraph (Fin 8) :=
  ofNat q3Adj (fun _ => 3) q3_decide_witnesses.1 (fun _ => by norm_num)

/-- Pointwise `CD(2/3, ∞)` inequality for the normalized `3`-cube at the vertex `0`, certified
by an explicit rational sum-of-squares decomposition. -/
theorem graphQ3_CDInf_zero (f : Fin 8 → ℝ) : 2 / 3 * graphQ3.gam f f 0 ≤ graphQ3.gam2 f 0 := by
  simp [gam2, gam, lap, graphQ3, ofNat, q3Adj, Fin.sum_univ_eight]
  linarith [sq_nonneg (3 * f 0 - 2 * f 1 - 2 * f 2 + f 3 - 2 * f 4 + f 5 + f 6),
    sq_nonneg (2 * f 1 - f 2 - f 3 - f 4 - f 5 + 2 * f 6),
    sq_nonneg (f 2 - f 3 - f 4 + f 5)]

/-- **The normalized `3`-cube satisfies `CD(2/3, ∞)`** (vertex-transitive reduction to the
sum-of-squares certificate at the vertex `0`). -/
theorem graphQ3_CDInf : graphQ3.CDInf (2 / 3) := by
  refine graphQ3.CDInf_of_transitive 0 graphQ3_CDInf_zero fun x => ?_
  obtain ⟨_, _, _, _, hinv, hadj, hzero, _⟩ := q3_decide_witnesses
  refine ⟨Function.Involutive.toPerm (q3Xor x) (hinv x), fun a b => ?_, fun a => rfl, hzero x⟩
  show ((q3Adj (q3Xor x a) (q3Xor x b) : ℕ) : ℝ) = ((q3Adj a b : ℕ) : ℝ)
  rw [hadj x a b]

/-- Every weighted degree of the normalized `3`-cube equals `1`. -/
theorem graphQ3_deg (x : Fin 8) : graphQ3.deg x = 1 := by
  have h := q3_decide_witnesses.2.1 x
  have h2 : (∑ y, ((q3Adj x y : ℕ) : ℝ)) = 3 := by
    rw [← Nat.cast_sum, h]
    norm_num
  show (∑ y, ((q3Adj x y : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = 1
  rw [h2]
  norm_num

/-- The `3`-cube is connected. -/
theorem graphQ3_connected : graphQ3.Connected := by
  refine graphQ3.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 8, q3Adj x y = 1 → f x = f y := by
    intro x y hxy
    refine hf x y ?_
    show (0 : ℝ) < ((q3Adj x y : ℕ) : ℝ)
    rw [hxy]
    norm_num
  have h1 := hw 0 1 (by decide)
  have h2 := hw 0 2 (by decide)
  have h4 := hw 0 4 (by decide)
  have h3 := hw 1 3 (by decide)
  have h5 := hw 1 5 (by decide)
  have h6 := hw 2 6 (by decide)
  have h7 := hw 3 7 (by decide)
  have hall : ∀ x : Fin 8, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature, dimension, and spectral witnesses for the normalized `3`-cube:**
`CD(2/3, ∞)`, `CD(1/3, 6)`, the Poincaré inequality with constant `2/3`, and sharpness of the
latter (the coordinate character is an eigenfunction of `-Δ` with eigenvalue `2/3`); the
finite-dimensional Lichnerowicz constant of `CD(1/3, 6)` is `6 · (1/3) / 5 = 2/5 < 2/3`. -/
theorem graphQ3_curvature_witnesses :
    graphQ3.CDInf (2 / 3) ∧ graphQ3.CD (1 / 3) 6 ∧ graphQ3.Poincare (2 / 3) ∧
      (∀ x, graphQ3.lap ![1, -1, 1, -1, 1, -1, 1, -1] x =
        -(2 / 3) * (![1, -1, 1, -1, 1, -1, 1, -1] : Fin 8 → ℝ) x) ∧
      (6 : ℝ) * (1 / 3) / (6 - 1) = 2 / 5 := by
  have hCD : graphQ3.CD (1 / 3) 6 := by
    have h := CDInf.toCD graphQ3_CDInf (D := 1) (fun x => (graphQ3_deg x).le) (n := 6)
      (by norm_num)
    have e : (2 / 3 : ℝ) - 2 * 1 / 6 = 1 / 3 := by norm_num
    rw [e] at h
    exact h
  refine ⟨graphQ3_CDInf, hCD, graphQ3.poincare_of_CDInf graphQ3_CDInf graphQ3_connected, ?_,
    by norm_num⟩
  intro x
  fin_cases x <;> simp [lap, graphQ3, ofNat, q3Adj, Fin.sum_univ_eight] <;> norm_num

/-- Hamming weight on `Fin 8` (graph distance from the vertex `0` in `Q_3`). -/
def q3Weight : Fin 8 → ℤ := ![0, 1, 1, 2, 1, 2, 2, 3]

/-- **The Liu–Münch–Peyerimhoff diameter bound `2 Deg_max / K` is attained by `Q_3`:** every
edge-wise `1`-Lipschitz function on the normalized `3`-cube has oscillation at most
`2 · 1 / (2/3) = 3`, and the Hamming weight is edge-wise `1`-Lipschitz with oscillation exactly
`3 = diam(Q_3)`. -/
theorem graphQ3_diameter_sharp :
    (∀ f : Fin 8 → ℝ, (∀ x y, 0 < graphQ3.w x y → |f y - f x| ≤ 1) →
      ∀ x y, |f x - f y| ≤ 3) ∧
      (∀ x y, 0 < graphQ3.w x y → |((q3Weight y : ℤ) : ℝ) - ((q3Weight x : ℤ) : ℝ)| ≤ 1) ∧
      |((q3Weight 0 : ℤ) : ℝ) - ((q3Weight 7 : ℤ) : ℝ)| = 3 := by
  refine ⟨fun f hf x y => ?_, ?_, ?_⟩
  · have h := graphQ3.diam_le_of_CDInf (K := 2 / 3) (D := 1) (by norm_num) graphQ3_CDInf
      graphQ3_connected (fun z => (graphQ3_deg z).le) hf x y
    have e : (2 : ℝ) * 1 / (2 / 3) = 3 := by norm_num
    rw [e] at h
    exact h
  · intro x y hxy
    have hint : ∀ a b : Fin 8, q3Adj a b ≠ 0 → |q3Weight b - q3Weight a| ≤ 1 := by decide
    have hne : q3Adj x y ≠ 0 := by
      intro h0
      have hw0 : graphQ3.w x y = 0 := by
        show ((q3Adj x y : ℕ) : ℝ) = 0
        rw [h0]
        norm_num
      rw [hw0] at hxy
      exact lt_irrefl _ hxy
    have h2 : ((|q3Weight y - q3Weight x| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hint x y hne
    rw [Int.cast_abs, Int.cast_sub] at h2
    exact h2
  · have h0 : q3Weight 0 = 0 := by decide
    have h7 : q3Weight 7 = 3 := by decide
    rw [h0, h7]
    norm_num

end WGraph

end PNP.FiniteDimBakryEmeryLichnerowiczCore
