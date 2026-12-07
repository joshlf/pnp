/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FiniteDimBakryEmeryLichnerowiczCore
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.LinearCombination

/-!
# The Buser Inequality on General Weighted Graphs under `CD(0, ∞)`

This module proves the discrete Buser inequality — the reverse of Cheeger's inequality, bounding
the spectral gap from above by a multiple of the squared Cheeger constant — for **arbitrary**
finite weighted graphs satisfying the Bakry-Émery curvature-dimension condition `CD(0, ∞)`. No
group structure, regularity, or unit-weight assumption is used. The development builds directly
on the heat semigroup `P_t = exp(t Δ)` and Bakry-Émery gradient estimate from
`PNP.FiniteDimBakryEmeryLichnerowiczCore`.

1. **Reverse Poincaré inequality and gradient commutation under `CD(0, ∞)`**:
   - `reverse_poincare`: for every `t ≥ 0`, `2t · Γ(P_t g)(x) ≤ P_t(g²)(x) - (P_t g(x))²`, proved
     by differentiating `s ↦ P_s((P_{t-s} g)²)(x) - 2s · Γ(P_t g)(x)` and applying
     `Γ(P_s h) ≤ P_s Γ(h)`.
   - `gam_heat_le_inv`: for `|g| ≤ 1` and `t > 0`, `Γ(P_t g)(x) ≤ 1 / (2t)`.
   - `gam_heat_le_heat_gam` and `sqrt_gam_heat_le`: the two gradient commutation forms that hold
     under `CD(0, ∞)` on general graphs (`Γ(P_t f) ≤ P_t Γ(f)` and
     `√Γ(P_t f) ≤ √(P_t Γ(f))`). The stronger `L¹` form `√Γ(P_t f) ≤ P_t √Γ(f)` is not implied
     by `CD(0, ∞)` on general graphs and is neither claimed nor used.

2. **Pointwise Cauchy-Schwarz for `Γ` and the Ledoux `L¹` estimate**:
   - `gam_sq_le`, `gam_le_sqrt_mul_sqrt`: `Γ(f, h)(x)² ≤ Γ(f)(x) · Γ(h)(x)`.
   - `ledoux_L1`: for `|g| ≤ 1` and `t ≥ 0`, `∫ (f - P_t f) · g dm ≤ √(2t) · ∫ √Γ(f) dm`, proved
     via Green's formula, self-adjointness of `P_s`, and `gam_heat_le_inv`.

3. **Cuts, volumes, and the bounded-geometry co-area bound**:
   - `ind`, `vol`, `cut`, and `energy_ind` (`ℰ(1_A) = |∂A|`).
   - `sqrt_gam_ind_le` and `integ_sqrt_gam_ind_le`: under the bounded-geometry condition
     `m(x) ≤ D · w(x, y)` on every edge (`D = 1` for the combinatorial Laplacian of an unweighted
     graph; `D = Deg_max` for the normalized Laplacian `m = deg`),
     `∫ √Γ(1_A) dm ≤ √(2D) · |∂A|`.

4. **The Buser inequality and Cheeger comparison**:
   - `buser`: under `CD(0, ∞)`, `Poincare lam` (`lam > 0`), and `m(x) ≤ D · w(x, y)` on edges,
     every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)` satisfies
     `lam ≤ 16 · D · (|∂A| / vol(A))²`.
   - Specializations: `buser_of_CDInf` (taking `lam = K > 0` via Lichnerowicz),
     `buser_combinatorial` (`lam ≤ 16 · (|∂A| / |A|)²` for `m ≡ 1`, `w ≥ 1`),
     `buser_normalized` (`lam ≤ 16 · Dmax · (|∂A| / vol(A))²`), and the Cheeger-constant forms
     `buser_cheeger`, `buser_cheeger_combinatorial`, `buser_cheeger_normalized` using
     `cheeger G`.
   - `poincare_le_two_mul_cut_div_vol`: the easy Cheeger direction `lam ≤ 2 · |∂A| / vol(A)`.

5. **Concrete `CD(0, ∞)` witnesses on non-regular, non-Cayley, and weighted graphs** (normalized
   Laplacian `m = weighted degree`), each certified by explicit rational sum-of-squares
   decompositions, connectedness, `Poincare K`, and the instantiated Buser inequality:
   - `star3` (`K_{1,3}`, `CD(2/3, ∞)`), `wpath3` (weighted `P_3` with weights `1, 2`,
     `CD(2/3, ∞)`), `wtri` (weighted `K_3` with weights `1, 2, 3`, `CD(49/50, ∞)`),
     `k25` (`K_{2,5}`, `CD(2/5, ∞)`), `star4` (`K_{1,4}`, `CD(1/2, ∞)`),
     `star6` (`K_{1,6}`, `CD(1/3, ∞)`), and `graphQ3` (`Q_3`, `CD(2/3, ∞)` from the base module).

6. **Necessity of the hypotheses — the barbell contrast and the double-star family**:
   - `barbell` (two `K_4` joined by a bridge, normalized Laplacian): `barbell_not_CDInf_zero`
     (in fact `CD(K, ∞) → K ≤ -1/4` at the bridge), `barbell_poincare` (`Poincare (1/10)` via a
     rational sum-of-squares certificate), and `barbell_contrast` showing
     `16 · (1/13)² = 16/169 < 1/10 ≤ 16 · 4 · (1/13)²`.
   - `doubleStar k` (two `K_{1,k}` stars with adjacent centers, combinatorial Laplacian `m ≡ 1`):
     `doubleStar_poincare` proves `Poincare (2 / (k + 3))` for every `k : ℕ`, while the bridge
     cut ratio is `1 / (k + 1)`. For every `k ≥ 9` this strictly violates the combinatorial Buser
     inequality `lam ≤ 16 · (|∂A| / |A|)²`, proving `¬ (doubleStar k).CDInf 0` directly by
     contraposition (`doubleStar_buser_violation_and_not_CDInf_zero`).

## Scope and Honesty Notes

- **Necessity of the geometry factor `D` in the normalized Laplacian case:** The degree-free
  normalized inequality `μ₂(ℒ) ≤ 16 · h(G)²` is **false** in general even under `CD(0, ∞)`. For
  the `d`-dimensional hypercube `Q_d` with its normalized Laplacian (`m ≡ d`, `w ∈ {0, 1}`),
  `CD(2/d, ∞)` holds, the spectral gap is `μ₂ = 2/d`, and a coordinate half-cube has cut ratio
  `1/d`, giving `μ₂ / h² ≥ 2d > 16` for all `d ≥ 9`. Thus the factor `D` (equal to `Deg_max` in
  the normalized case and `1` in the combinatorial case) in `buser` is unavoidable for a general
  theorem, and the barbell contrast `barbell_contrast` exceeds only the degree-free threshold
  `16 h²` (not the degree-weighted bound `16 · 4 · h²`), whereas `doubleStar k` (`k ≥ 9`) is a
  genuine violation of the exact combinatorial theorem `buser_combinatorial`.

## References

- Bo'az Klartag, Gady Kozma, Peter Ralli, and Prasad Tetali (2016), *Discrete Curvature and
  Abelian Groups*, *Canadian Journal of Mathematics* 68(3):655-674
  (`doi:10.4153/CJM-2015-046-8`): discrete Buser inequality via Bakry-Émery `CD(0, ∞)` and
  Ledoux's heat-semigroup argument (following Buser 1982 and Ledoux 2004).
- Florentin Münch (2017), *Remarks on curvature dimension conditions on graphs*, *Calculus of
  Variations and Partial Differential Equations* 56:11 (`doi:10.1007/s00526-016-1104-6`).
- Shiping Liu, Florentin Münch, and Norbert Peyerimhoff (2018), *Bakry–Émery curvature and
  diameter bounds on graphs*, *Calculus of Variations and Partial Differential Equations* 57:67
  (`doi:10.1007/s00526-018-1334-x`).
- Prior Lean 4 work credited: https://github.com/google-deepmind/formal-papers
  (`SpectralGraph/AbelianBuser.lean`, which treats abelian Cayley graphs `addCayley S` only;
  `GraphCurvature/BakryEmery.lean`; `MarkovChain/BakryEmeryMixing.lean`;
  `MarkovProcess/BakryEmeryPoincare.lean`) and https://github.com/TauCetiProject/TauCeti
  (`MarkovChain/Cheeger.lean`).
-/

set_option autoImplicit false

namespace PNP.GeneralGraphCDInftyBuserCore

open PNP.FiniteDimBakryEmeryLichnerowiczCore
open Finset

variable {V : Type} [Fintype V]

/-! ## Section 1: Reverse Poincaré Inequality and Gradient Bounds under `CD(0, ∞)` -/

/-- The heat semigroup commutes with multiplication by a constant. -/
theorem heat_smul_apply (G : WGraph V) (t c : ℝ) (f : V → ℝ) (x : V) :
    G.heat t (fun z => c * f z) x = c * G.heat t f x := by
  have e : (fun z => c * f z) = c • f := rfl
  rw [e, map_smul]
  rfl

/-- The heat semigroup is additive. -/
theorem heat_add_fun_apply (G : WGraph V) (t : ℝ) (f g : V → ℝ) (x : V) :
    G.heat t (fun z => f z + g z) x = G.heat t f x + G.heat t g x := by
  have e : (fun z => f z + g z) = f + g := rfl
  rw [e, map_add]
  rfl

/-- The integral of the zero function vanishes. -/
theorem integ_zero (G : WGraph V) : G.integ (fun _ => (0 : ℝ)) = 0 := by
  unfold WGraph.integ
  simp

/-- The integral of a constant is the constant times the total mass. -/
theorem integ_const (G : WGraph V) (a : ℝ) : G.integ (fun _ => a) = a * G.integ (fun _ => 1) := by
  unfold WGraph.integ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Interpolation derivative for the reverse Poincaré inequality.** The function
`s ↦ P_s((P_{t-s} g)²)(x)` has derivative `2 · P_s(Γ(P_{t-s} g))(x)`: the chain rule
`Δ(u²) = 2uΔu + 2Γ(u)` cancels the time derivative of `u = P_{t-s} g`. -/
theorem hasDerivAt_heat_sq_interp (G : WGraph V) (g : V → ℝ) (t : ℝ) (x : V) (s : ℝ) :
    HasDerivAt (fun r => G.heat r (fun z => G.heat (t - r) g z ^ 2) x)
      (2 * G.heat s (G.gam (G.heat (t - s) g) (G.heat (t - s) g)) x) s := by
  have hu := G.hasDerivAt_heat_rev g t s
  have hsq : HasDerivAt (fun r => fun z => G.heat (t - r) g z ^ 2)
      (fun z => 2 * G.heat (t - s) g z * (-G.lap (G.heat (t - s) g) z)) s := by
    rw [hasDerivAt_pi]
    intro z
    have hz := ((hasDerivAt_pi.1 hu) z).pow 2
    convert hz using 1
    simp
  have hH := (hasDerivAt_pi.1 (G.hasDerivAt_heat_comp hsq)) x
  have efun : (fun z => G.lap (fun y => G.heat (t - s) g y ^ 2) z +
      2 * G.heat (t - s) g z * (-G.lap (G.heat (t - s) g) z)) =
      fun z => 2 * G.gam (G.heat (t - s) g) (G.heat (t - s) g) z := by
    funext z
    have e1 : (fun y => G.heat (t - s) g y ^ 2) =
        fun y => G.heat (t - s) g y * G.heat (t - s) g y := by
      funext y
      ring
    rw [e1, G.lap_mul]
    ring
  rw [efun, heat_smul_apply] at hH
  exact hH

/-- **Reverse Poincaré inequality under `CD(0, ∞)`**: for every `t ≥ 0`,
`2t · Γ(P_t g)(x) ≤ P_t(g²)(x) - (P_t g(x))²`. The interpolation
`s ↦ P_s((P_{t-s} g)²)(x) - 2s · Γ(P_t g)(x)` is nondecreasing by the Bakry-Émery gradient
estimate `Γ(P_s h) ≤ P_s Γ(h)` applied to `h = P_{t-s} g`. -/
theorem reverse_poincare (G : WGraph V) (hCD : G.CDInf 0) (g : V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : V) :
    2 * t * G.gam (G.heat t g) (G.heat t g) x
      ≤ G.heat t (fun z => g z ^ 2) x - G.heat t g x ^ 2 := by
  have hd : ∀ s, HasDerivAt
      (fun r => G.heat r (fun z => G.heat (t - r) g z ^ 2) x -
        2 * r * G.gam (G.heat t g) (G.heat t g) x)
      (2 * G.heat s (G.gam (G.heat (t - s) g) (G.heat (t - s) g)) x -
        2 * G.gam (G.heat t g) (G.heat t g) x) s := by
    intro s
    have h1 := hasDerivAt_heat_sq_interp G g t x s
    have h2 : HasDerivAt (fun r : ℝ => 2 * r * G.gam (G.heat t g) (G.heat t g) x)
        (2 * G.gam (G.heat t g) (G.heat t g) x) s := by
      have h3 := ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const
        (G.gam (G.heat t g) (G.heat t g) x)
      simpa using h3
    exact h1.sub h2
  have h := le_of_hasDerivAt_nonneg hd (fun s hs => by
    have h3 := G.gam_heat_le hCD (G.heat (t - s) g) hs x
    rw [← G.heat_add_apply, show s + (t - s) = t by ring] at h3
    simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero, one_mul] at h3
    linarith) ht
  simp only [sub_zero, sub_self, G.heat_zero_apply, mul_zero, zero_mul] at h
  linarith

/-- **Gradient bound for bounded data under `CD(0, ∞)`**: if `|g| ≤ 1` and `t > 0` then
`Γ(P_t g)(x) ≤ 1 / (2t)`. -/
theorem gam_heat_le_inv (G : WGraph V) (hCD : G.CDInf 0) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : V) : G.gam (G.heat t g) (G.heat t g) x ≤ 1 / (2 * t) := by
  have h := reverse_poincare G hCD g ht.le x
  have h1 : G.heat t (fun z => g z ^ 2) x ≤ 1 :=
    G.heat_le_const ht.le (fun z => (sq_le_one_iff_abs_le_one (g z)).mpr (hg z)) x
  have h2 := sq_nonneg (G.heat t g x)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Gradient commutation under `CD(0, ∞)`, `Γ` form**: `Γ(P_t f) ≤ P_t Γ(f)` pointwise. -/
theorem gam_heat_le_heat_gam (G : WGraph V) (hCD : G.CDInf 0) (f : V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : V) : G.gam (G.heat t f) (G.heat t f) x ≤ G.heat t (G.gam f f) x := by
  have h := G.gam_heat_le hCD f ht x
  simpa using h

/-- **Gradient commutation under `CD(0, ∞)`, square-root form**:
`√Γ(P_t f) ≤ √(P_t Γ(f))` pointwise. The stronger `L¹` form `√Γ(P_t f) ≤ P_t √Γ(f)` is not
implied by `CD(0, ∞)` on general graphs (the discrete `Γ` fails the chain rule), and it is
neither claimed nor used in this module. -/
theorem sqrt_gam_heat_le (G : WGraph V) (hCD : G.CDInf 0) (f : V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : V) :
    Real.sqrt (G.gam (G.heat t f) (G.heat t f) x) ≤ Real.sqrt (G.heat t (G.gam f f) x) :=
  Real.sqrt_le_sqrt (gam_heat_le_heat_gam G hCD f ht x)

/-! ## Section 2: Pointwise Cauchy-Schwarz for `Γ` and the Ledoux `L¹` Estimate -/

/-- **Pointwise Cauchy-Schwarz for the carré du champ**: `Γ(f, h)(x)² ≤ Γ(f)(x) · Γ(h)(x)`. -/
theorem gam_sq_le (G : WGraph V) (f h : V → ℝ) (x : V) :
    G.gam f h x ^ 2 ≤ G.gam f f x * G.gam h h x := by
  have hm := G.m_pos x
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset V)
    (r := fun y => G.w x y * ((f y - f x) * (h y - h x)))
    (f := fun y => G.w x y * ((f y - f x) * (f y - f x)))
    (g := fun y => G.w x y * ((h y - h x) * (h y - h x)))
    (fun y _ => mul_nonneg (G.w_nonneg x y) (mul_self_nonneg _))
    (fun y _ => mul_nonneg (G.w_nonneg x y) (mul_self_nonneg _))
    (fun y _ => le_of_eq (by ring))
  unfold WGraph.gam
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

/-- **Pointwise Cauchy-Schwarz, square-root form**: `Γ(f, h)(x) ≤ √Γ(f)(x) · √Γ(h)(x)`. -/
theorem gam_le_sqrt_mul_sqrt (G : WGraph V) (f h : V → ℝ) (x : V) :
    G.gam f h x ≤ Real.sqrt (G.gam f f x) * Real.sqrt (G.gam h h x) :=
  (le_abs_self _).trans ((Real.abs_le_sqrt (gam_sq_le G f h x)).trans_eq
    (Real.sqrt_mul (G.gam_self_nonneg f x) _))

/-- Green's formula along the heat flow: `∫ g · Δ(P_s f) dm = -∫ Γ(f, P_s g) dm` (the semigroup
is moved onto `g` by self-adjointness). -/
theorem integ_mul_lap_heat (G : WGraph V) (f g : V → ℝ) (s : ℝ) :
    G.integ (fun x => g x * G.lap (G.heat s f) x) = -G.integ (G.gam f (G.heat s g)) := by
  rw [G.lap_heat_comm]
  have e1 : G.integ (fun x => g x * G.heat s (G.lap f) x)
      = G.integ (fun x => G.heat s (G.lap f) x * g x) := by
    congr 1
    funext x
    ring
  have e2 : G.integ (fun x => G.lap f x * G.heat s g x)
      = G.integ (fun x => G.heat s g x * G.lap f x) := by
    congr 1
    funext x
    ring
  rw [e1, G.integ_heat_mul, e2, G.integ_mul_lap]

/-- Time derivative of `s ↦ ∫ (f - P_s f) · g dm`: it equals `∫ Γ(f, P_s g) dm`. -/
theorem hasDerivAt_integ_sub_heat_mul (G : WGraph V) (f g : V → ℝ) (s : ℝ) :
    HasDerivAt (fun r => G.integ (fun x => (f x - G.heat r f x) * g x))
      (G.integ (G.gam f (G.heat s g))) s := by
  have h1 : ∀ x ∈ (Finset.univ : Finset V),
      HasDerivAt (fun r => G.m x * ((f x - G.heat r f x) * g x))
        (G.m x * ((0 - G.lap (G.heat s f) x) * g x)) s := by
    intro x _
    exact ((((hasDerivAt_const s (f x)).sub (G.hasDerivAt_heat_coord f s x)).mul_const
      (g x)).const_mul (G.m x))
  have h2 := HasDerivAt.fun_sum h1
  have e : ∑ x, G.m x * ((0 - G.lap (G.heat s f) x) * g x)
      = G.integ (G.gam f (G.heat s g)) := by
    have e1 : ∑ x, G.m x * ((0 - G.lap (G.heat s f) x) * g x)
        = -G.integ (fun x => g x * G.lap (G.heat s f) x) := by
      unfold WGraph.integ
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, integ_mul_lap_heat, neg_neg]
  rw [e] at h2
  exact h2

/-- **Ledoux `L¹` estimate under `CD(0, ∞)`**: for `|g| ≤ 1` pointwise and `t ≥ 0`,
`∫ (f - P_t f) · g dm ≤ √(2t) · ∫ √Γ(f) dm`.

The proof differentiates `ψ(s) = √(2s) · ∫ √Γ(f) dm - ∫ (f - P_s f) · g dm`: by Green's formula
and self-adjointness `ψ'(s) = (∫ √Γ(f) dm) / √(2s) - ∫ Γ(f, P_s g) dm`, which is nonnegative by
the pointwise Cauchy-Schwarz inequality and the gradient bound `Γ(P_s g) ≤ 1 / (2s)`. -/
theorem ledoux_L1 (G : WGraph V) (hCD : G.CDInf 0) (f g : V → ℝ) (hg : ∀ x, |g x| ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    G.integ (fun x => (f x - G.heat t f x) * g x)
      ≤ Real.sqrt (2 * t) * G.integ (fun x => Real.sqrt (G.gam f f x)) := by
  have hN : 0 ≤ G.integ (fun x => Real.sqrt (G.gam f f x)) :=
    G.integ_nonneg fun x => Real.sqrt_nonneg _
  have hc : ContinuousOn (fun s => Real.sqrt (2 * s) * G.integ (fun x => Real.sqrt (G.gam f f x))
      - G.integ (fun x => (f x - G.heat s f x) * g x)) (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousOn
    · exact fun s _ => (hasDerivAt_integ_sub_heat_mul G f g s).continuousAt.continuousWithinAt
  have hd : ∀ s, 0 < s → HasDerivAt
      (fun s => Real.sqrt (2 * s) * G.integ (fun x => Real.sqrt (G.gam f f x))
        - G.integ (fun x => (f x - G.heat s f x) * g x))
      (1 / Real.sqrt (2 * s) * G.integ (fun x => Real.sqrt (G.gam f f x))
        - G.integ (G.gam f (G.heat s g))) s := by
    intro s hs
    have h2s : (0 : ℝ) < 2 * s := by positivity
    have h1 : HasDerivAt (fun r : ℝ => Real.sqrt (2 * r)) (1 / Real.sqrt (2 * s)) s := by
      have h3 := ((hasDerivAt_id' s).const_mul (2 : ℝ)).sqrt h2s.ne'
      have e : (2 : ℝ) * 1 / (2 * Real.sqrt (2 * s)) = 1 / Real.sqrt (2 * s) :=
        mul_div_mul_left 1 _ two_ne_zero
      rw [e] at h3
      exact h3
    exact (h1.mul_const _).sub (hasDerivAt_integ_sub_heat_mul G f g s)
  have hpos : ∀ s, 0 < s → 0 ≤ 1 / Real.sqrt (2 * s) *
      G.integ (fun x => Real.sqrt (G.gam f f x)) - G.integ (G.gam f (G.heat s g)) := by
    intro s hs
    have h2s : (0 : ℝ) < 2 * s := by positivity
    have hle : G.integ (G.gam f (G.heat s g))
        ≤ G.integ (fun x => 1 / Real.sqrt (2 * s) * Real.sqrt (G.gam f f x)) := by
      refine G.integ_mono fun x => ?_
      have hb : Real.sqrt (G.gam (G.heat s g) (G.heat s g) x) ≤ 1 / Real.sqrt (2 * s) := by
        have h4 := Real.sqrt_le_sqrt (gam_heat_le_inv G hCD hg hs x)
        rwa [Real.sqrt_div' _ h2s.le, Real.sqrt_one] at h4
      calc G.gam f (G.heat s g) x
          ≤ Real.sqrt (G.gam f f x) * Real.sqrt (G.gam (G.heat s g) (G.heat s g) x) :=
            gam_le_sqrt_mul_sqrt G f (G.heat s g) x
        _ ≤ Real.sqrt (G.gam f f x) * (1 / Real.sqrt (2 * s)) :=
            mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
        _ = 1 / Real.sqrt (2 * s) * Real.sqrt (G.gam f f x) := mul_comm _ _
    rw [G.integ_smul] at hle
    linarith
  have h := le_of_hasDerivAt_nonneg_Ioi hc hd hpos ht
  simp only [mul_zero, Real.sqrt_zero, zero_mul, G.heat_zero_apply, sub_self, integ_zero] at h
  linarith

/-! ## Section 3: Cuts, Volumes, and the Co-area Bound for Indicators -/

section Cuts

variable [DecidableEq V]

/-- The `{0, 1}`-valued indicator function of a vertex set `A`. -/
def ind (A : Finset V) (x : V) : ℝ :=
  if x ∈ A then 1 else 0

/-- The volume `vol(A) = ∑_{x ∈ A} m(x)` of a vertex set. -/
def vol (G : WGraph V) (A : Finset V) : ℝ :=
  ∑ x ∈ A, G.m x

/-- The cut weight `|∂A| = ∑_{x ∈ A, y ∉ A} w(x, y)` of a vertex set. -/
def cut (G : WGraph V) (A : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, G.w x y

omit [Fintype V] in
/-- Indicators are idempotent. -/
theorem ind_mul_self (A : Finset V) (x : V) : ind A x * ind A x = ind A x := by
  unfold ind
  split_ifs <;> norm_num

omit [DecidableEq V] in
/-- Volumes are nonnegative. -/
theorem vol_nonneg (G : WGraph V) (A : Finset V) : 0 ≤ vol G A :=
  Finset.sum_nonneg fun x _ => (G.m_pos x).le

/-- Cut weights are nonnegative. -/
theorem cut_nonneg (G : WGraph V) (A : Finset V) : 0 ≤ cut G A :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => G.w_nonneg x y

/-- The volume of `A` is the integral of its indicator. -/
theorem vol_eq_integ (G : WGraph V) (A : Finset V) : vol G A = G.integ (ind A) := by
  have e : ∀ x, G.m x * ind A x = if x ∈ A then G.m x else 0 := fun x => by
    unfold ind
    split_ifs <;> simp
  unfold vol WGraph.integ
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_mem, Finset.univ_inter]

omit [DecidableEq V] in
/-- The total volume is the integral of the constant `1`. -/
theorem vol_univ_eq_integ (G : WGraph V) : vol G Finset.univ = G.integ (fun _ => 1) := by
  unfold vol WGraph.integ
  exact Finset.sum_congr rfl fun x _ => (mul_one _).symm

/-- The cut weight as an unrestricted double sum against indicators. -/
theorem cut_eq_sum (G : WGraph V) (A : Finset V) :
    cut G A = ∑ x, ∑ y, G.w x y * (ind A x * (1 - ind A y)) := by
  have e : ∀ x, (∑ y, G.w x y * (ind A x * (1 - ind A y)))
      = if x ∈ A then ∑ y ∈ Aᶜ, G.w x y else 0 := by
    intro x
    by_cases hx : x ∈ A
    · have e2 : ∀ y, G.w x y * (ind A x * (1 - ind A y)) = if y ∈ Aᶜ then G.w x y else 0 := by
        intro y
        by_cases hy : y ∈ A <;> simp [ind, hx, hy]
      simp only [hx, ↓reduceIte]
      rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [ind, hx]
  unfold cut
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_mem, Finset.univ_inter]

/-- **The Dirichlet energy of an indicator is the cut weight**: `ℰ(1_A) = |∂A|`. -/
theorem energy_ind (G : WGraph V) (A : Finset V) : G.energy (ind A) = cut G A := by
  have hsq : ∀ x y, (ind A y - ind A x) * (ind A y - ind A x)
      = ind A x * (1 - ind A y) + ind A y * (1 - ind A x) := by
    intro x y
    unfold ind
    split_ifs <;> ring
  have h1 : G.energy (ind A)
      = (∑ x, ∑ y, G.w x y * ((ind A y - ind A x) * (ind A y - ind A x))) / 2 := by
    unfold WGraph.energy WGraph.integ
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => G.m_mul_gam (ind A) (ind A) x
  have hS2 : ∑ x, ∑ y, G.w x y * (ind A y * (1 - ind A x)) = cut G A := by
    rw [cut_eq_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [G.w_symm x y]
  have h2 : ∑ x, ∑ y, G.w x y * ((ind A y - ind A x) * (ind A y - ind A x))
      = cut G A + cut G A := by
    calc ∑ x, ∑ y, G.w x y * ((ind A y - ind A x) * (ind A y - ind A x))
        = ∑ x, ∑ y, G.w x y * (ind A x * (1 - ind A y))
          + ∑ x, ∑ y, G.w x y * (ind A y * (1 - ind A x)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by rw [hsq]; ring
      _ = cut G A + cut G A := by rw [← cut_eq_sum, hS2]
  rw [h1, h2]
  ring

/-- **Pointwise co-area bound for indicators under bounded geometry.** If every edge at `x`
carries weight at least `m(x) / D`, then `√Γ(1_A)(x) ≤ √(2D) · Γ(1_A)(x)`: wherever the
gradient of an indicator is nonzero it is at least `1 / (2D)`. -/
theorem sqrt_gam_ind_le (G : WGraph V) {D : ℝ}
    (hD : ∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) (A : Finset V) (x : V) :
    Real.sqrt (G.gam (ind A) (ind A) x) ≤ Real.sqrt (2 * D) * G.gam (ind A) (ind A) x := by
  have hγ0 : 0 ≤ G.gam (ind A) (ind A) x := G.gam_self_nonneg _ x
  rcases hγ0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero]
  · have hm := G.m_pos x
    have hS : (∑ y, G.w x y * ((ind A y - ind A x) * (ind A y - ind A x)))
        = 2 * G.m x * G.gam (ind A) (ind A) x := by
      have h1 := G.m_mul_gam (ind A) (ind A) x
      linarith
    have hSpos : 0 < ∑ y, G.w x y * ((ind A y - ind A x) * (ind A y - ind A x)) := by
      rw [hS]
      positivity
    obtain ⟨y, hy⟩ : ∃ y, 0 < G.w x y * ((ind A y - ind A x) * (ind A y - ind A x)) := by
      by_contra hall
      have hle : ∑ y, G.w x y * ((ind A y - ind A x) * (ind A y - ind A x)) ≤ 0 :=
        Finset.sum_nonpos fun y _ => not_lt.mp fun hlt => hall ⟨y, hlt⟩
      linarith
    have hwpos : 0 < G.w x y := by
      rcases (G.w_nonneg x y).eq_or_lt with h | h
      · rw [← h, zero_mul] at hy
        exact absurd hy (lt_irrefl 0)
      · exact h
    have hd0 : (ind A y - ind A x) * (ind A y - ind A x) = 1 := by
      have hdpos : 0 < (ind A y - ind A x) * (ind A y - ind A x) :=
        pos_of_mul_pos_right hy hwpos.le
      have h01 : (ind A y - ind A x) * (ind A y - ind A x) = 0 ∨
          (ind A y - ind A x) * (ind A y - ind A x) = 1 := by
        unfold ind
        split_ifs <;> norm_num
      rcases h01 with h | h
      · rw [h] at hdpos
        exact absurd hdpos (lt_irrefl 0)
      · exact h
    have hmle := hD x y hwpos
    have hDpos : 0 < D := by
      by_contra hneg
      have h1 : D * G.w x y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hwpos.le
      linarith
    have hle : G.w x y ≤ 2 * G.m x * G.gam (ind A) (ind A) x := by
      rw [← hS]
      have h1 := Finset.single_le_sum
        (f := fun z => G.w x z * ((ind A z - ind A x) * (ind A z - ind A x)))
        (fun z _ => mul_nonneg (G.w_nonneg x z) (mul_self_nonneg _)) (Finset.mem_univ y)
      simp only [hd0, mul_one] at h1
      exact h1
    have h1 : 1 ≤ 2 * D * G.gam (ind A) (ind A) x := by
      have h2 : G.m x ≤ D * (2 * G.m x * G.gam (ind A) (ind A) x) :=
        hmle.trans (mul_le_mul_of_nonneg_left hle hDpos.le)
      by_contra hlt
      have h3 := not_le.mp hlt
      nlinarith
    have ha := Real.sqrt_nonneg (G.gam (ind A) (ind A) x)
    have hb := Real.sqrt_nonneg (2 * D)
    have haa := Real.mul_self_sqrt hγ0
    have hbb : Real.sqrt (2 * D) * Real.sqrt (2 * D) = 2 * D := Real.mul_self_sqrt (by linarith)
    have hba : 1 ≤ Real.sqrt (2 * D) * Real.sqrt (G.gam (ind A) (ind A) x) := by
      by_contra hlt
      have h2 := not_le.mp hlt
      have h3 : (Real.sqrt (2 * D) * Real.sqrt (G.gam (ind A) (ind A) x)) *
          (Real.sqrt (2 * D) * Real.sqrt (G.gam (ind A) (ind A) x))
          = 2 * D * G.gam (ind A) (ind A) x := by
        calc (Real.sqrt (2 * D) * Real.sqrt (G.gam (ind A) (ind A) x)) *
            (Real.sqrt (2 * D) * Real.sqrt (G.gam (ind A) (ind A) x))
            = (Real.sqrt (2 * D) * Real.sqrt (2 * D)) *
              (Real.sqrt (G.gam (ind A) (ind A) x) * Real.sqrt (G.gam (ind A) (ind A) x)) := by
              ring
          _ = 2 * D * G.gam (ind A) (ind A) x := by rw [haa, hbb]
      nlinarith [mul_nonneg hb ha]
    calc Real.sqrt (G.gam (ind A) (ind A) x)
        = 1 * Real.sqrt (G.gam (ind A) (ind A) x) := (one_mul _).symm
      _ ≤ (Real.sqrt (2 * D) * Real.sqrt (G.gam (ind A) (ind A) x)) *
          Real.sqrt (G.gam (ind A) (ind A) x) := mul_le_mul_of_nonneg_right hba ha
      _ = Real.sqrt (2 * D) *
          (Real.sqrt (G.gam (ind A) (ind A) x) * Real.sqrt (G.gam (ind A) (ind A) x)) := by ring
      _ = Real.sqrt (2 * D) * G.gam (ind A) (ind A) x := by rw [haa]

/-- **Co-area bound for indicators**: under the bounded-geometry hypothesis
`m(x) ≤ D · w(x, y)` on edges, `∫ √Γ(1_A) dm ≤ √(2D) · |∂A|`. For the combinatorial Laplacian of
an unweighted graph `D = 1`; for the normalized Laplacian `D` is the maximal degree. -/
theorem integ_sqrt_gam_ind_le (G : WGraph V) {D : ℝ}
    (hD : ∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) (A : Finset V) :
    G.integ (fun x => Real.sqrt (G.gam (ind A) (ind A) x)) ≤ Real.sqrt (2 * D) * cut G A := by
  rw [← energy_ind]
  unfold WGraph.energy
  rw [← G.integ_smul]
  exact G.integ_mono fun x => sqrt_gam_ind_le G hD A x

/-! ## Section 4: The Buser Inequality -/

/-- The squared `L²` norm of the centered indicator `1_A - vol(A) / vol(V)` is
`vol(A) - vol(A)² / vol(V)`. -/
theorem integ_centered_ind_sq (G : WGraph V) (A : Finset V) (hV : 0 < vol G Finset.univ) :
    G.integ (fun x => (ind A x - vol G A / vol G Finset.univ) ^ 2)
      = vol G A - vol G A ^ 2 / vol G Finset.univ := by
  have e : ∀ x, G.m x * (ind A x - vol G A / vol G Finset.univ) ^ 2
      = G.m x * ind A x - 2 * (vol G A / vol G Finset.univ) * (G.m x * ind A x)
        + (vol G A / vol G Finset.univ) ^ 2 * G.m x := by
    intro x
    linear_combination G.m x * ind_mul_self A x
  have hsum : G.integ (fun x => (ind A x - vol G A / vol G Finset.univ) ^ 2)
      = G.integ (ind A) - 2 * (vol G A / vol G Finset.univ) * G.integ (ind A)
        + (vol G A / vol G Finset.univ) ^ 2 * vol G Finset.univ := by
    unfold WGraph.integ vol
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => e x
  rw [hsum, ← vol_eq_integ]
  field_simp
  ring

/-- The centered indicator has mean zero. -/
theorem integ_centered_ind (G : WGraph V) (A : Finset V) (hV : 0 < vol G Finset.univ) :
    G.integ (fun x => ind A x - vol G A / vol G Finset.univ) = 0 := by
  rw [G.integ_sub, integ_const, ← vol_univ_eq_integ, ← vol_eq_integ]
  field_simp
  ring

/-- **Heat-kernel return bound from a Poincaré inequality**: for `t ≥ 0`,
`∫ 1_A · P_t 1_A dm ≤ vol(A)²/vol(V) + e^{-lam t} · (vol(A) - vol(A)²/vol(V))`. -/
theorem integ_ind_heat_le (G : WGraph V) {lam : ℝ} (hP : G.Poincare lam) (A : Finset V)
    (hV : 0 < vol G Finset.univ) {t : ℝ} (ht : 0 ≤ t) :
    G.integ (fun x => ind A x * G.heat t (ind A) x)
      ≤ vol G A ^ 2 / vol G Finset.univ
        + Real.exp (-(lam * t)) * (vol G A - vol G A ^ 2 / vol G Finset.univ) := by
  have hmean := integ_centered_ind G A hV
  have hheat : ∀ x, G.heat (t / 2) (ind A) x
      = G.heat (t / 2) (fun z => ind A z - vol G A / vol G Finset.univ) x
        + vol G A / vol G Finset.univ := by
    intro x
    rw [G.heat_sub_const]
    ring
  have hself : G.integ (fun x => ind A x * G.heat t (ind A) x)
      = G.integ (fun x => G.heat (t / 2) (ind A) x * G.heat (t / 2) (ind A) x) := by
    have h1 := G.integ_heat_mul (t / 2) (ind A) (G.heat (t / 2) (ind A))
    rw [← G.heat_add_apply, add_halves] at h1
    exact h1.symm
  have hexp : G.integ (fun x => G.heat (t / 2) (ind A) x * G.heat (t / 2) (ind A) x)
      = G.integ (fun x =>
          G.heat (t / 2) (fun z => ind A z - vol G A / vol G Finset.univ) x ^ 2)
        + 2 * (vol G A / vol G Finset.univ)
          * G.integ (G.heat (t / 2) (fun z => ind A z - vol G A / vol G Finset.univ))
        + (vol G A / vol G Finset.univ) ^ 2 * G.integ (fun _ => 1) := by
    have e : ∀ x, G.m x * (G.heat (t / 2) (ind A) x * G.heat (t / 2) (ind A) x)
        = G.m x * G.heat (t / 2) (fun z => ind A z - vol G A / vol G Finset.univ) x ^ 2
          + 2 * (vol G A / vol G Finset.univ)
            * (G.m x * G.heat (t / 2) (fun z => ind A z - vol G A / vol G Finset.univ) x)
          + (vol G A / vol G Finset.univ) ^ 2 * (G.m x * 1) := by
      intro x
      rw [hheat x]
      ring
    unfold WGraph.integ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => e x
  have hdecay := G.integ_sq_heat_le hP hmean (t := t / 2) (by linarith)
  rw [integ_centered_ind_sq G A hV, show 2 * lam * (t / 2) = lam * t by ring] at hdecay
  rw [hself, hexp, G.integ_heat, hmean, ← vol_univ_eq_integ]
  have hq : (vol G A / vol G Finset.univ) ^ 2 * vol G Finset.univ
      = vol G A ^ 2 / vol G Finset.univ := by
    field_simp
  rw [hq]
  linarith

/-- The Ledoux pairing for an indicator against the sign function `2 · 1_A - 1`:
`∫ (1_A - P_t 1_A)(2 · 1_A - 1) dm = 2 · (vol(A) - ∫ 1_A · P_t 1_A dm)`. -/
theorem integ_ledoux_ind (G : WGraph V) (A : Finset V) (t : ℝ) :
    G.integ (fun x => (ind A x - G.heat t (ind A) x) * (2 * ind A x - 1))
      = 2 * (vol G A - G.integ (fun x => ind A x * G.heat t (ind A) x)) := by
  have e : ∀ x, G.m x * ((ind A x - G.heat t (ind A) x) * (2 * ind A x - 1))
      = G.m x * ind A x - 2 * (G.m x * (ind A x * G.heat t (ind A) x))
        + G.m x * G.heat t (ind A) x := by
    intro x
    linear_combination (2 * G.m x) * ind_mul_self A x
  have hsum : G.integ (fun x => (ind A x - G.heat t (ind A) x) * (2 * ind A x - 1))
      = G.integ (ind A) - 2 * G.integ (fun x => ind A x * G.heat t (ind A) x)
        + G.integ (G.heat t (ind A)) := by
    unfold WGraph.integ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => e x
  rw [hsum, G.integ_heat, ← vol_eq_integ]
  ring

/-- **Heat-flow form of the Buser inequality.** Under `CD(0, ∞)`, a Poincaré inequality with
constant `lam ≥ 0`, and bounded geometry `m(x) ≤ D · w(x, y)` on edges, every set `A` with
`2 · vol(A) ≤ vol(V)` satisfies, for all `t ≥ 0`,
`(1 - e^{-lam t}) · vol(A) ≤ √(2t) · √(2D) · |∂A|`. -/
theorem buser_heat_estimate (G : WGraph V) (hCD : G.CDInf 0) {lam D : ℝ} (hlam : 0 ≤ lam)
    (hP : G.Poincare lam) (hD : ∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) (A : Finset V)
    (hV : 0 < vol G Finset.univ) (hA2 : 2 * vol G A ≤ vol G Finset.univ) {t : ℝ} (ht : 0 ≤ t) :
    (1 - Real.exp (-(lam * t))) * vol G A
      ≤ Real.sqrt (2 * t) * (Real.sqrt (2 * D) * cut G A) := by
  have hg : ∀ x, |2 * ind A x - 1| ≤ 1 := by
    intro x
    unfold ind
    split_ifs <;> norm_num
  have hL := ledoux_L1 G hCD (ind A) (fun x => 2 * ind A x - 1) hg ht
  rw [integ_ledoux_ind] at hL
  have hco := mul_le_mul_of_nonneg_left (integ_sqrt_gam_ind_le G hD A) (Real.sqrt_nonneg (2 * t))
  have hI := integ_ind_heat_le G hP A hV ht
  have hv := vol_nonneg G A
  have hq : vol G A ^ 2 / vol G Finset.univ ≤ vol G A / 2 := by
    rw [div_le_iff₀ hV]
    nlinarith
  have he1 : Real.exp (-(lam * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have he0 := Real.exp_pos (-(lam * t))
  nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hq)]

/-- **Buser inequality on general weighted graphs under `CD(0, ∞)`** (Klartag-Kozma-Ralli-Tetali,
after Buser and Ledoux). Let `G` satisfy `CD(0, ∞)`, a Poincaré inequality with constant
`lam > 0` (so `lam` is a lower bound for the spectral gap), and the bounded-geometry condition
`m(x) ≤ D · w(x, y)` on every edge. Then every vertex set `A` with `0 < vol(A)` and
`2 · vol(A) ≤ vol(V)` satisfies `lam ≤ 16 · D · (|∂A| / vol(A))²`.

The graph is arbitrary: weighted, non-regular, with any vertex measure, and with no group
structure. -/
theorem buser (G : WGraph V) (hCD : G.CDInf 0) {lam D : ℝ} (hlam : 0 < lam)
    (hP : G.Poincare lam) (hD : ∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) (A : Finset V)
    (hA : 0 < vol G A) (hA2 : 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 16 * D * (cut G A / vol G A) ^ 2 := by
  have hV : 0 < vol G Finset.univ := by linarith
  have h := buser_heat_estimate G hCD hlam.le hP hD A hV hA2 (t := 1 / lam) (by positivity)
  have he : Real.exp (-(lam * (1 / lam))) ≤ 1 / 2 := by
    rw [mul_one_div_cancel hlam.ne', Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos 1) two_pos]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcut := cut_nonneg G A
  have hhalf : vol G A / 2 ≤ (1 - Real.exp (-(lam * (1 / lam)))) * vol G A := by nlinarith
  by_cases hD0 : 0 ≤ D
  · have h1 : vol G A / 2 ≤ Real.sqrt (2 * (1 / lam)) * (Real.sqrt (2 * D) * cut G A) :=
      hhalf.trans h
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    have h3 : (vol G A / 2) ^ 2 * lam ≤ 2 * (2 * D * cut G A ^ 2) := by
      have e : 2 * (1 / lam) * (2 * D * cut G A ^ 2) * lam = 2 * (2 * D * cut G A ^ 2) := by
        field_simp
      calc (vol G A / 2) ^ 2 * lam ≤ 2 * (1 / lam) * (2 * D * cut G A ^ 2) * lam :=
            mul_le_mul_of_nonneg_right h2 hlam.le
        _ = 2 * (2 * D * cut G A ^ 2) := e
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hA 2)]
    linarith
  · have hs : Real.sqrt (2 * D) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [hs, zero_mul, mul_zero] at h
    linarith

omit [DecidableEq V] in
/-- Lower curvature bounds are monotone: `CD(K, ∞)` implies `CD(K', ∞)` for `K' ≤ K`. -/
theorem CDInf_mono (G : WGraph V) {K K' : ℝ} (hle : K' ≤ K) (h : G.CDInf K) : G.CDInf K' :=
  fun f x => (mul_le_mul_of_nonneg_right hle (G.gam_self_nonneg f x)).trans (h f x)

/-- **Buser inequality from a positive curvature bound**: a connected graph with `CD(K, ∞)`,
`K > 0`, satisfies `K ≤ 16 · D · (|∂A| / vol(A))²` for every `A` with `2 · vol(A) ≤ vol(V)`
(the Poincaré constant `K` is supplied by the Lichnerowicz estimate). -/
theorem buser_of_CDInf (G : WGraph V) {K D : ℝ} (hK : 0 < K) (hCD : G.CDInf K)
    (hconn : G.Connected) (hD : ∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y) (A : Finset V)
    (hA : 0 < vol G A) (hA2 : 2 * vol G A ≤ vol G Finset.univ) :
    K ≤ 16 * D * (cut G A / vol G A) ^ 2 :=
  buser G (CDInf_mono G hK.le hCD) hK (G.poincare_of_CDInf hCD hconn) hD A hA hA2

/-- **Buser inequality, combinatorial Laplacian** (`m ≡ 1`, every edge weight at least `1`):
`lam ≤ 16 · (|∂A| / |A|)²`, the Klartag-Kozma-Ralli-Tetali form `λ₂ ≤ 16 h²`. -/
theorem buser_combinatorial (G : WGraph V) (hCD : G.CDInf 0) {lam : ℝ} (hlam : 0 < lam)
    (hP : G.Poincare lam) (hm : ∀ x, G.m x = 1) (hw : ∀ x y, 0 < G.w x y → 1 ≤ G.w x y)
    (A : Finset V) (hA : 0 < vol G A) (hA2 : 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 16 * (cut G A / vol G A) ^ 2 := by
  have h := buser G hCD hlam hP (D := 1)
    (fun x y hxy => by rw [hm, one_mul]; exact hw x y hxy) A hA hA2
  rwa [mul_one] at h

/-- **Buser inequality, degree-bounded form** (in particular the normalized Laplacian
`m = deg` with every edge weight at least `1`): if `m(x) ≤ Dmax` for all `x` then
`lam ≤ 16 · Dmax · (|∂A| / vol(A))²`. -/
theorem buser_normalized (G : WGraph V) (hCD : G.CDInf 0) {lam Dmax : ℝ} (hlam : 0 < lam)
    (hP : G.Poincare lam) (hm : ∀ x, G.m x ≤ Dmax) (hw : ∀ x y, 0 < G.w x y → 1 ≤ G.w x y)
    (A : Finset V) (hA : 0 < vol G A) (hA2 : 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 16 * Dmax * (cut G A / vol G A) ^ 2 :=
  buser G hCD hlam hP (fun x y hxy => (hm x).trans
    (le_mul_of_one_le_right ((G.m_pos x).le.trans (hm x)) (hw x y hxy))) A hA hA2

/-- The **Cheeger constant** `h(G) = min { |∂A| / vol(A) : 0 < vol(A), 2 · vol(A) ≤ vol(V) }`
(defined as an infimum; it is attained whenever the family is nonempty). -/
noncomputable def cheeger (G : WGraph V) : ℝ :=
  sInf {r | ∃ A : Finset V, 0 < vol G A ∧ 2 * vol G A ≤ vol G Finset.univ ∧
    r = cut G A / vol G A}

/-- The Cheeger constant is attained by some admissible vertex set. -/
theorem cheeger_attained (G : WGraph V)
    (hne : ∃ A : Finset V, 0 < vol G A ∧ 2 * vol G A ≤ vol G Finset.univ) :
    ∃ A : Finset V, 0 < vol G A ∧ 2 * vol G A ≤ vol G Finset.univ ∧
      cheeger G = cut G A / vol G A := by
  have hfin : Set.Finite {r | ∃ A : Finset V, 0 < vol G A ∧
      2 * vol G A ≤ vol G Finset.univ ∧ r = cut G A / vol G A} :=
    (Set.finite_range fun A : Finset V => cut G A / vol G A).subset (by
      rintro r ⟨A, _, _, rfl⟩
      exact ⟨A, rfl⟩)
  have hnon : Set.Nonempty {r | ∃ A : Finset V, 0 < vol G A ∧
      2 * vol G A ≤ vol G Finset.univ ∧ r = cut G A / vol G A} := by
    obtain ⟨A, h1, h2⟩ := hne
    exact ⟨_, A, h1, h2, rfl⟩
  exact hnon.csInf_mem hfin

/-- The Cheeger constant is a lower bound for the cut ratio of every admissible set. -/
theorem cheeger_le (G : WGraph V) {A : Finset V} (hA : 0 < vol G A)
    (hA2 : 2 * vol G A ≤ vol G Finset.univ) : cheeger G ≤ cut G A / vol G A :=
  csInf_le ⟨0, by
    rintro r ⟨B, hB, _, rfl⟩
    exact div_nonneg (cut_nonneg G B) hB.le⟩ ⟨A, hA, hA2, rfl⟩

/-- **Buser inequality, Cheeger-constant form**: under `CD(0, ∞)`, a Poincaré inequality with
constant `lam > 0`, and bounded geometry with constant `D`, `lam ≤ 16 · D · h(G)²`. -/
theorem buser_cheeger (G : WGraph V) (hCD : G.CDInf 0) {lam D : ℝ} (hlam : 0 < lam)
    (hP : G.Poincare lam) (hD : ∀ x y, 0 < G.w x y → G.m x ≤ D * G.w x y)
    (hne : ∃ A : Finset V, 0 < vol G A ∧ 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 16 * D * cheeger G ^ 2 := by
  obtain ⟨A, hA, hA2, hch⟩ := cheeger_attained G hne
  rw [hch]
  exact buser G hCD hlam hP hD A hA hA2

/-- **Buser inequality, Cheeger-constant combinatorial form**: for `m ≡ 1` and edge weights at
least `1`, `CD(0, ∞)` and `Poincare lam` (`lam > 0`) imply `lam ≤ 16 · h(G)²`. -/
theorem buser_cheeger_combinatorial (G : WGraph V) (hCD : G.CDInf 0) {lam : ℝ} (hlam : 0 < lam)
    (hP : G.Poincare lam) (hm : ∀ x, G.m x = 1) (hw : ∀ x y, 0 < G.w x y → 1 ≤ G.w x y)
    (hne : ∃ A : Finset V, 0 < vol G A ∧ 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 16 * cheeger G ^ 2 := by
  have h := buser_cheeger G hCD hlam hP (D := 1)
    (fun x y hxy => by rw [hm, one_mul]; exact hw x y hxy) hne
  rwa [mul_one] at h

/-- **Buser inequality, Cheeger-constant degree-bounded form**: if `m(x) ≤ Dmax` for all `x` and
every edge weight is at least `1`, `CD(0, ∞)` and `Poincare lam` (`lam > 0`) imply
`lam ≤ 16 · Dmax · h(G)²`. -/
theorem buser_cheeger_normalized (G : WGraph V) (hCD : G.CDInf 0) {lam Dmax : ℝ} (hlam : 0 < lam)
    (hP : G.Poincare lam) (hm : ∀ x, G.m x ≤ Dmax) (hw : ∀ x y, 0 < G.w x y → 1 ≤ G.w x y)
    (hne : ∃ A : Finset V, 0 < vol G A ∧ 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 16 * Dmax * cheeger G ^ 2 :=
  buser_cheeger G hCD hlam hP (fun x y hxy => (hm x).trans
    (le_mul_of_one_le_right ((G.m_pos x).le.trans (hm x)) (hw x y hxy))) hne

omit [DecidableEq V] in
/-- The Dirichlet energy is invariant under adding a constant. -/
theorem energy_sub_const (G : WGraph V) (f : V → ℝ) (a : ℝ) :
    G.energy (fun x => f x - a) = G.energy f := by
  unfold WGraph.energy
  congr 1
  funext x
  unfold WGraph.gam
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- **Easy Cheeger direction**: a Poincaré inequality with constant `lam` forces
`lam ≤ 2 · |∂A| / vol(A)` for every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)` (test the
Poincaré inequality on the centered indicator of `A`). Together with `buser` this is the
two-sided Cheeger-Buser comparison `lam / 2 ≤ h(G)` and `lam ≤ 16 · D · h(G)²`. -/
theorem poincare_le_two_mul_cut_div_vol (G : WGraph V) {lam : ℝ} (hP : G.Poincare lam)
    (A : Finset V) (hA : 0 < vol G A) (hA2 : 2 * vol G A ≤ vol G Finset.univ) :
    lam ≤ 2 * (cut G A / vol G A) := by
  have hV : 0 < vol G Finset.univ := by linarith
  have hcut := cut_nonneg G A
  have h1 := hP _ (integ_centered_ind G A hV)
  rw [integ_centered_ind_sq G A hV, energy_sub_const, energy_ind] at h1
  have hq : vol G A ^ 2 / vol G Finset.univ ≤ vol G A / 2 := by
    rw [div_le_iff₀ hV]
    nlinarith
  rw [← mul_div_assoc, le_div_iff₀ hA]
  by_cases hl : 0 ≤ lam
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hq)]
  · nlinarith

end Cuts

/-! ## Section 5: Concrete `CD(0, ∞)` Witnesses on Non-Regular and Weighted Graphs -/

section Witnesses

/-- Bounded geometry for graphs given by natural-number tables: a `decide`-checkable inequality
`μ(x) ≤ D · A(x, y)` on the edges of the table yields the real hypothesis
`m(x) ≤ D · w(x, y)` required by the Buser inequality. -/
theorem ofNat_bounded_geometry {W : Type} [Fintype W] (A : W → W → ℕ) (μ : W → ℕ)
    (hA : ∀ x y, A x y = A y x) (hμ : ∀ x, 0 < μ x) (D : ℕ)
    (h : ∀ x y, 0 < A x y → μ x ≤ D * A x y) :
    ∀ x y, 0 < (WGraph.ofNat A μ hA hμ).w x y →
      (WGraph.ofNat A μ hA hμ).m x ≤ (D : ℝ) * (WGraph.ofNat A μ hA hμ).w x y := by
  intro x y hxy
  have hxy' : 0 < A x y := Nat.cast_pos.mp hxy
  show ((μ x : ℕ) : ℝ) ≤ (D : ℝ) * ((A x y : ℕ) : ℝ)
  exact_mod_cast h x y hxy'

/-- Edge-weight table of the star `K_{1,3}` (center `0`, leaves `1, 2, 3`). -/
def star3Adj : Fin 4 → Fin 4 → ℕ :=
  ![![0, 1, 1, 1], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]]

/-- Weighted-degree table of the star `K_{1,3}` (center `0`, leaves `1, 2, 3`) (the vertex measure
of its normalized Laplacian). -/
def star3Deg : Fin 4 → ℕ := ![3, 1, 1, 1]

/-- **Decidable combinatorial witnesses for the star `K_{1,3}`**: the weight table is symmetric, the
degree table is positive and equals the row sums, every edge satisfies the bounded-geometry
condition `deg(x) ≤ 3 · w(x, y)`, and the total volume is `6`. -/
theorem star3_decide_witnesses :
    (∀ x y, star3Adj x y = star3Adj y x) ∧ (∀ x, 0 < star3Deg x) ∧
      (∀ x, ∑ y, star3Adj x y = star3Deg x) ∧
      (∀ x y, 0 < star3Adj x y → star3Deg x ≤ 3 * star3Adj x y) ∧
      (∑ x, star3Deg x = 6) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The star `K_{1,3}` with its normalized Laplacian (`m = ` weighted degree). -/
noncomputable def star3 : WGraph (Fin 4) :=
  WGraph.ofNat star3Adj star3Deg star3_decide_witnesses.1 star3_decide_witnesses.2.1

private theorem star3_cd_at_0 (f : Fin 4 → ℝ) :
    2 / 3 * star3.gam f f 0 ≤ star3.gam2 f 0 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star3, WGraph.ofNat, star3Adj, star3Deg,
    Fin.sum_univ_four]
  linarith [sq_nonneg (3 * f 0 - f 1 - f 2 - f 3), sq_nonneg (2 * f 1 - f 2 - f 3),
    sq_nonneg (f 2 - f 3)]

private theorem star3_cd_at_1 (f : Fin 4 → ℝ) :
    2 / 3 * star3.gam f f 1 ≤ star3.gam2 f 1 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star3, WGraph.ofNat, star3Adj, star3Deg,
    Fin.sum_univ_four]
  linarith [sq_nonneg (4 * f 0 - 2 * f 1 - f 2 - f 3), sq_nonneg (f 2 - f 3)]

private theorem star3_cd_at_2 (f : Fin 4 → ℝ) :
    2 / 3 * star3.gam f f 2 ≤ star3.gam2 f 2 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star3, WGraph.ofNat, star3Adj, star3Deg,
    Fin.sum_univ_four]
  linarith [sq_nonneg (4 * f 0 - f 1 - 2 * f 2 - f 3), sq_nonneg (f 1 - f 3)]

private theorem star3_cd_at_3 (f : Fin 4 → ℝ) :
    2 / 3 * star3.gam f f 3 ≤ star3.gam2 f 3 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star3, WGraph.ofNat, star3Adj, star3Deg,
    Fin.sum_univ_four]
  linarith [sq_nonneg (4 * f 0 - f 1 - f 2 - 2 * f 3), sq_nonneg (f 1 - f 2)]

/-- **The star `K_{1,3}` satisfies `CD(2 / 3, ∞)`** (one explicit rational sum-of-squares
certificate per vertex). -/
theorem star3_CDInf : star3.CDInf (2 / 3) := by
  intro f x
  fin_cases x
  · exact star3_cd_at_0 f
  · exact star3_cd_at_1 f
  · exact star3_cd_at_2 f
  · exact star3_cd_at_3 f

/-- The star `K_{1,3}` is connected. -/
theorem star3_connected : star3.Connected := by
  refine star3.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 4, 0 < star3Adj x y → f x = f y := fun x y h =>
    hf x y (Nat.cast_pos.mpr h)
  have h0 := hw 0 1 (by decide)
  have h1 := hw 0 2 (by decide)
  have h2 := hw 0 3 (by decide)
  have hall : ∀ x : Fin 4, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature and Buser witnesses for the star `K_{1,3}`**: `CD(2 / 3, ∞)`, hence `CD(0, ∞)`,
connectedness, the Poincaré inequality with constant `2 / 3`, and the instantiated Buser inequality
`2 / 3 ≤ 16 · 3 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)`. -/
theorem star3_witnesses :
    star3.CDInf (2 / 3) ∧ star3.CDInf 0 ∧ star3.Connected ∧ star3.Poincare (2 / 3) ∧
      ∀ A : Finset (Fin 4), 0 < vol star3 A → 2 * vol star3 A ≤ vol star3 Finset.univ →
        (2 / 3 : ℝ) ≤ 16 * 3 * (cut star3 A / vol star3 A) ^ 2 := by
  refine ⟨star3_CDInf, CDInf_mono star3 (by norm_num) star3_CDInf, star3_connected,
    star3.poincare_of_CDInf star3_CDInf star3_connected, fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf star3 (by norm_num) star3_CDInf star3_connected
    (ofNat_bounded_geometry _ _ _ _ 3 star3_decide_witnesses.2.2.2.1) A hA hA2
  rwa [Nat.cast_ofNat] at h

/-- Edge-weight table of the path `0 - 1 - 2` with edge weights `1` and `2`. -/
def wpath3Adj : Fin 3 → Fin 3 → ℕ :=
  ![![0, 1, 0], ![1, 0, 2], ![0, 2, 0]]

/-- Weighted-degree table of the path `0 - 1 - 2` with edge weights `1` and `2` (the vertex measure
of its normalized Laplacian). -/
def wpath3Deg : Fin 3 → ℕ := ![1, 3, 2]

/-- **Decidable combinatorial witnesses for the weighted path `P_3`**: the weight table is
symmetric, the degree table is positive and equals the row sums, every edge satisfies the
bounded-geometry condition `deg(x) ≤ 3 · w(x, y)`, and the total volume is `6`. -/
theorem wpath3_decide_witnesses :
    (∀ x y, wpath3Adj x y = wpath3Adj y x) ∧ (∀ x, 0 < wpath3Deg x) ∧
      (∀ x, ∑ y, wpath3Adj x y = wpath3Deg x) ∧
      (∀ x y, 0 < wpath3Adj x y → wpath3Deg x ≤ 3 * wpath3Adj x y) ∧
      (∑ x, wpath3Deg x = 6) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The weighted path `P_3` with its normalized Laplacian (`m = ` weighted degree). -/
noncomputable def wpath3 : WGraph (Fin 3) :=
  WGraph.ofNat wpath3Adj wpath3Deg wpath3_decide_witnesses.1 wpath3_decide_witnesses.2.1

private theorem wpath3_cd_at_0 (f : Fin 3 → ℝ) :
    2 / 3 * wpath3.gam f f 0 ≤ wpath3.gam2 f 0 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, wpath3, WGraph.ofNat, wpath3Adj, wpath3Deg,
    Fin.sum_univ_three]
  linarith [sq_nonneg (f 0 - 2 * f 1 + f 2)]

private theorem wpath3_cd_at_1 (f : Fin 3 → ℝ) :
    2 / 3 * wpath3.gam f f 1 ≤ wpath3.gam2 f 1 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, wpath3, WGraph.ofNat, wpath3Adj, wpath3Deg,
    Fin.sum_univ_three]
  linarith [sq_nonneg (f 0 - 2 * f 1 + f 2), sq_nonneg (f 1 - f 2)]

private theorem wpath3_cd_at_2 (f : Fin 3 → ℝ) :
    2 / 3 * wpath3.gam f f 2 ≤ wpath3.gam2 f 2 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, wpath3, WGraph.ofNat, wpath3Adj, wpath3Deg,
    Fin.sum_univ_three]
  linarith [sq_nonneg (f 0 - 2 * f 1 + f 2), sq_nonneg (f 1 - f 2)]

/-- **The weighted path `P_3` satisfies `CD(2 / 3, ∞)`** (one explicit rational sum-of-squares
certificate per vertex). -/
theorem wpath3_CDInf : wpath3.CDInf (2 / 3) := by
  intro f x
  fin_cases x
  · exact wpath3_cd_at_0 f
  · exact wpath3_cd_at_1 f
  · exact wpath3_cd_at_2 f

/-- The weighted path `P_3` is connected. -/
theorem wpath3_connected : wpath3.Connected := by
  refine wpath3.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 3, 0 < wpath3Adj x y → f x = f y := fun x y h =>
    hf x y (Nat.cast_pos.mpr h)
  have h0 := hw 0 1 (by decide)
  have h1 := hw 1 2 (by decide)
  have hall : ∀ x : Fin 3, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature and Buser witnesses for the weighted path `P_3`**: `CD(2 / 3, ∞)`, hence `CD(0, ∞)`,
connectedness, the Poincaré inequality with constant `2 / 3`, and the instantiated Buser inequality
`2 / 3 ≤ 16 · 3 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)`. -/
theorem wpath3_witnesses :
    wpath3.CDInf (2 / 3) ∧ wpath3.CDInf 0 ∧ wpath3.Connected ∧ wpath3.Poincare (2 / 3) ∧
      ∀ A : Finset (Fin 3), 0 < vol wpath3 A → 2 * vol wpath3 A ≤ vol wpath3 Finset.univ →
        (2 / 3 : ℝ) ≤ 16 * 3 * (cut wpath3 A / vol wpath3 A) ^ 2 := by
  refine ⟨wpath3_CDInf, CDInf_mono wpath3 (by norm_num) wpath3_CDInf, wpath3_connected,
    wpath3.poincare_of_CDInf wpath3_CDInf wpath3_connected, fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf wpath3 (by norm_num) wpath3_CDInf wpath3_connected
    (ofNat_bounded_geometry _ _ _ _ 3 wpath3_decide_witnesses.2.2.2.1) A hA hA2
  rwa [Nat.cast_ofNat] at h

/-- Edge-weight table of the triangle with edge weights `w(0,1) = 1`, `w(0,2) = 2`, `w(1,2) = 3`. -/
def wtriAdj : Fin 3 → Fin 3 → ℕ :=
  ![![0, 1, 2], ![1, 0, 3], ![2, 3, 0]]

/-- Weighted-degree table of the triangle with edge weights `w(0,1) = 1`, `w(0,2) = 2`, `w(1,2) = 3`
(the vertex measure of its normalized Laplacian). -/
def wtriDeg : Fin 3 → ℕ := ![3, 4, 5]

/-- **Decidable combinatorial witnesses for the weighted triangle `K_3`**: the weight table is
symmetric, the degree table is positive and equals the row sums, every edge satisfies the
bounded-geometry condition `deg(x) ≤ 4 · w(x, y)`, and the total volume is `12`. -/
theorem wtri_decide_witnesses :
    (∀ x y, wtriAdj x y = wtriAdj y x) ∧ (∀ x, 0 < wtriDeg x) ∧
      (∀ x, ∑ y, wtriAdj x y = wtriDeg x) ∧
      (∀ x y, 0 < wtriAdj x y → wtriDeg x ≤ 4 * wtriAdj x y) ∧
      (∑ x, wtriDeg x = 12) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The weighted triangle `K_3` with its normalized Laplacian (`m = ` weighted degree). -/
noncomputable def wtri : WGraph (Fin 3) :=
  WGraph.ofNat wtriAdj wtriDeg wtri_decide_witnesses.1 wtri_decide_witnesses.2.1

private theorem wtri_cd_at_0 (f : Fin 3 → ℝ) :
    49 / 50 * wtri.gam f f 0 ≤ wtri.gam2 f 0 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, wtri, WGraph.ofNat, wtriAdj, wtriDeg,
    Fin.sum_univ_three]
  linarith [sq_nonneg (9 * f 0 + 22 * f 1 - 31 * f 2), sq_nonneg (f 1 - f 2)]

private theorem wtri_cd_at_1 (f : Fin 3 → ℝ) :
    49 / 50 * wtri.gam f f 1 ≤ wtri.gam2 f 1 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, wtri, WGraph.ofNat, wtriAdj, wtriDeg,
    Fin.sum_univ_three]
  linarith [sq_nonneg (261 * f 0 + 74 * f 1 - 335 * f 2), sq_nonneg (f 1 - f 2)]

private theorem wtri_cd_at_2 (f : Fin 3 → ℝ) :
    49 / 50 * wtri.gam f f 2 ≤ wtri.gam2 f 2 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, wtri, WGraph.ofNat, wtriAdj, wtriDeg,
    Fin.sum_univ_three]
  linarith [sq_nonneg (729 * f 0 - 130 * f 1 - 599 * f 2), sq_nonneg (f 1 - f 2)]

/-- **The weighted triangle `K_3` satisfies `CD(49 / 50, ∞)`** (one explicit rational sum-of-squares
certificate per vertex). -/
theorem wtri_CDInf : wtri.CDInf (49 / 50) := by
  intro f x
  fin_cases x
  · exact wtri_cd_at_0 f
  · exact wtri_cd_at_1 f
  · exact wtri_cd_at_2 f

/-- The weighted triangle `K_3` is connected. -/
theorem wtri_connected : wtri.Connected := by
  refine wtri.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 3, 0 < wtriAdj x y → f x = f y := fun x y h =>
    hf x y (Nat.cast_pos.mpr h)
  have h0 := hw 0 1 (by decide)
  have h1 := hw 0 2 (by decide)
  have hall : ∀ x : Fin 3, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature and Buser witnesses for the weighted triangle `K_3`**: `CD(49 / 50, ∞)`, hence
`CD(0, ∞)`, connectedness, the Poincaré inequality with constant `49 / 50`, and the instantiated
Buser inequality `49 / 50 ≤ 16 · 4 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 ·
vol(A) ≤ vol(V)`. -/
theorem wtri_witnesses :
    wtri.CDInf (49 / 50) ∧ wtri.CDInf 0 ∧ wtri.Connected ∧ wtri.Poincare (49 / 50) ∧
      ∀ A : Finset (Fin 3), 0 < vol wtri A → 2 * vol wtri A ≤ vol wtri Finset.univ →
        (49 / 50 : ℝ) ≤ 16 * 4 * (cut wtri A / vol wtri A) ^ 2 := by
  refine ⟨wtri_CDInf, CDInf_mono wtri (by norm_num) wtri_CDInf, wtri_connected,
    wtri.poincare_of_CDInf wtri_CDInf wtri_connected, fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf wtri (by norm_num) wtri_CDInf wtri_connected
    (ofNat_bounded_geometry _ _ _ _ 4 wtri_decide_witnesses.2.2.2.1) A hA hA2
  rwa [Nat.cast_ofNat] at h

/-- Edge-weight table of the complete bipartite graph `K_{2,5}` (parts `{0, 1}` and `{2, …, 6}`). -/
def k25Adj : Fin 7 → Fin 7 → ℕ :=
  ![![0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 1], ![1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0]]

/-- Weighted-degree table of the complete bipartite graph `K_{2,5}` (parts `{0, 1}` and `{2, …, 6}`)
(the vertex measure of its normalized Laplacian). -/
def k25Deg : Fin 7 → ℕ := ![5, 5, 2, 2, 2, 2, 2]

/-- **Decidable combinatorial witnesses for the complete bipartite graph `K_{2,5}`**: the weight
table is symmetric, the degree table is positive and equals the row sums, every edge satisfies the
bounded-geometry condition `deg(x) ≤ 5 · w(x, y)`, and the total volume is `20`. -/
theorem k25_decide_witnesses :
    (∀ x y, k25Adj x y = k25Adj y x) ∧ (∀ x, 0 < k25Deg x) ∧
      (∀ x, ∑ y, k25Adj x y = k25Deg x) ∧
      (∀ x y, 0 < k25Adj x y → k25Deg x ≤ 5 * k25Adj x y) ∧
      (∑ x, k25Deg x = 20) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The complete bipartite graph `K_{2,5}` with its normalized Laplacian
(`m = ` weighted degree). -/
noncomputable def k25 : WGraph (Fin 7) :=
  WGraph.ofNat k25Adj k25Deg k25_decide_witnesses.1 k25_decide_witnesses.2.1

private theorem k25_cd_at_0 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 0 ≤ k25.gam2 f 0 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (85 * f 0 + 25 * f 1 - 22 * f 2 - 22 * f 3 - 22 * f 4 - 22 * f 5 - 22 * f 6),
    sq_nonneg (5 * f 1 - f 2 - f 3 - f 4 - f 5 - f 6),
    sq_nonneg (4 * f 2 - f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem k25_cd_at_1 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 1 ≤ k25.gam2 f 1 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (5 * f 0 + 5 * f 1 - 2 * f 2 - 2 * f 3 - 2 * f 4 - 2 * f 5 - 2 * f 6),
    sq_nonneg (5 * f 1 - f 2 - f 3 - f 4 - f 5 - f 6),
    sq_nonneg (4 * f 2 - f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem k25_cd_at_2 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 2 ≤ k25.gam2 f 2 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (11 * f 0 + 5 * f 1 - 8 * f 2 - 2 * f 3 - 2 * f 4 - 2 * f 5 - 2 * f 6),
    sq_nonneg (8 * f 1 - 4 * f 2 - f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem k25_cd_at_3 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 3 ≤ k25.gam2 f 3 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (11 * f 0 + 5 * f 1 - 2 * f 2 - 8 * f 3 - 2 * f 4 - 2 * f 5 - 2 * f 6),
    sq_nonneg (8 * f 1 - f 2 - 4 * f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 2 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem k25_cd_at_4 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 4 ≤ k25.gam2 f 4 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (11 * f 0 + 5 * f 1 - 2 * f 2 - 2 * f 3 - 8 * f 4 - 2 * f 5 - 2 * f 6),
    sq_nonneg (8 * f 1 - f 2 - f 3 - 4 * f 4 - f 5 - f 6), sq_nonneg (3 * f 2 - f 3 - f 5 - f 6),
    sq_nonneg (2 * f 3 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem k25_cd_at_5 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 5 ≤ k25.gam2 f 5 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (11 * f 0 + 5 * f 1 - 2 * f 2 - 2 * f 3 - 2 * f 4 - 8 * f 5 - 2 * f 6),
    sq_nonneg (8 * f 1 - f 2 - f 3 - f 4 - 4 * f 5 - f 6), sq_nonneg (3 * f 2 - f 3 - f 4 - f 6),
    sq_nonneg (2 * f 3 - f 4 - f 6), sq_nonneg (f 4 - f 6)]

private theorem k25_cd_at_6 (f : Fin 7 → ℝ) :
    2 / 5 * k25.gam f f 6 ≤ k25.gam2 f 6 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, k25, WGraph.ofNat, k25Adj, k25Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (11 * f 0 + 5 * f 1 - 2 * f 2 - 2 * f 3 - 2 * f 4 - 2 * f 5 - 8 * f 6),
    sq_nonneg (8 * f 1 - f 2 - f 3 - f 4 - f 5 - 4 * f 6), sq_nonneg (3 * f 2 - f 3 - f 4 - f 5),
    sq_nonneg (2 * f 3 - f 4 - f 5), sq_nonneg (f 4 - f 5)]

/-- **The complete bipartite graph `K_{2,5}` satisfies `CD(2 / 5, ∞)`** (one explicit rational
sum-of-squares certificate per vertex). -/
theorem k25_CDInf : k25.CDInf (2 / 5) := by
  intro f x
  fin_cases x
  · exact k25_cd_at_0 f
  · exact k25_cd_at_1 f
  · exact k25_cd_at_2 f
  · exact k25_cd_at_3 f
  · exact k25_cd_at_4 f
  · exact k25_cd_at_5 f
  · exact k25_cd_at_6 f

/-- The complete bipartite graph `K_{2,5}` is connected. -/
theorem k25_connected : k25.Connected := by
  refine k25.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 7, 0 < k25Adj x y → f x = f y := fun x y h =>
    hf x y (Nat.cast_pos.mpr h)
  have h0 := hw 0 2 (by decide)
  have h1 := hw 0 3 (by decide)
  have h2 := hw 0 4 (by decide)
  have h3 := hw 0 5 (by decide)
  have h4 := hw 0 6 (by decide)
  have h5 := hw 2 1 (by decide)
  have hall : ∀ x : Fin 7, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature and Buser witnesses for the complete bipartite graph `K_{2,5}`**: `CD(2 / 5, ∞)`,
hence `CD(0, ∞)`, connectedness, the Poincaré inequality with constant `2 / 5`, and the instantiated
Buser inequality `2 / 5 ≤ 16 · 5 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 · vol(A)
≤ vol(V)`. -/
theorem k25_witnesses :
    k25.CDInf (2 / 5) ∧ k25.CDInf 0 ∧ k25.Connected ∧ k25.Poincare (2 / 5) ∧
      ∀ A : Finset (Fin 7), 0 < vol k25 A → 2 * vol k25 A ≤ vol k25 Finset.univ →
        (2 / 5 : ℝ) ≤ 16 * 5 * (cut k25 A / vol k25 A) ^ 2 := by
  refine ⟨k25_CDInf, CDInf_mono k25 (by norm_num) k25_CDInf, k25_connected,
    k25.poincare_of_CDInf k25_CDInf k25_connected, fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf k25 (by norm_num) k25_CDInf k25_connected
    (ofNat_bounded_geometry _ _ _ _ 5 k25_decide_witnesses.2.2.2.1) A hA hA2
  rwa [Nat.cast_ofNat] at h

/-- Edge-weight table of the star `K_{1,4}` (center `0`). -/
def star4Adj : Fin 5 → Fin 5 → ℕ :=
  ![![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0]]

/-- Weighted-degree table of the star `K_{1,4}` (center `0`) (the vertex measure of its normalized
Laplacian). -/
def star4Deg : Fin 5 → ℕ := ![4, 1, 1, 1, 1]

/-- **Decidable combinatorial witnesses for the star `K_{1,4}`**: the weight table is symmetric, the
degree table is positive and equals the row sums, every edge satisfies the bounded-geometry
condition `deg(x) ≤ 4 · w(x, y)`, and the total volume is `8`. -/
theorem star4_decide_witnesses :
    (∀ x y, star4Adj x y = star4Adj y x) ∧ (∀ x, 0 < star4Deg x) ∧
      (∀ x, ∑ y, star4Adj x y = star4Deg x) ∧
      (∀ x y, 0 < star4Adj x y → star4Deg x ≤ 4 * star4Adj x y) ∧
      (∑ x, star4Deg x = 8) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The star `K_{1,4}` with its normalized Laplacian (`m = ` weighted degree). -/
noncomputable def star4 : WGraph (Fin 5) :=
  WGraph.ofNat star4Adj star4Deg star4_decide_witnesses.1 star4_decide_witnesses.2.1

private theorem star4_cd_at_0 (f : Fin 5 → ℝ) :
    1 / 2 * star4.gam f f 0 ≤ star4.gam2 f 0 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star4, WGraph.ofNat, star4Adj, star4Deg,
    Fin.sum_univ_five]
  linarith [sq_nonneg (4 * f 0 - f 1 - f 2 - f 3 - f 4),
    sq_nonneg (3 * f 1 - f 2 - f 3 - f 4), sq_nonneg (2 * f 2 - f 3 - f 4), sq_nonneg (f 3 - f 4)]

private theorem star4_cd_at_1 (f : Fin 5 → ℝ) :
    1 / 2 * star4.gam f f 1 ≤ star4.gam2 f 1 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star4, WGraph.ofNat, star4Adj, star4Deg,
    Fin.sum_univ_five]
  linarith [sq_nonneg (6 * f 0 - 3 * f 1 - f 2 - f 3 - f 4), sq_nonneg (2 * f 2 - f 3 - f 4),
    sq_nonneg (f 3 - f 4)]

private theorem star4_cd_at_2 (f : Fin 5 → ℝ) :
    1 / 2 * star4.gam f f 2 ≤ star4.gam2 f 2 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star4, WGraph.ofNat, star4Adj, star4Deg,
    Fin.sum_univ_five]
  linarith [sq_nonneg (6 * f 0 - f 1 - 3 * f 2 - f 3 - f 4), sq_nonneg (2 * f 1 - f 3 - f 4),
    sq_nonneg (f 3 - f 4)]

private theorem star4_cd_at_3 (f : Fin 5 → ℝ) :
    1 / 2 * star4.gam f f 3 ≤ star4.gam2 f 3 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star4, WGraph.ofNat, star4Adj, star4Deg,
    Fin.sum_univ_five]
  linarith [sq_nonneg (6 * f 0 - f 1 - f 2 - 3 * f 3 - f 4), sq_nonneg (2 * f 1 - f 2 - f 4),
    sq_nonneg (f 2 - f 4)]

private theorem star4_cd_at_4 (f : Fin 5 → ℝ) :
    1 / 2 * star4.gam f f 4 ≤ star4.gam2 f 4 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star4, WGraph.ofNat, star4Adj, star4Deg,
    Fin.sum_univ_five]
  linarith [sq_nonneg (6 * f 0 - f 1 - f 2 - f 3 - 3 * f 4), sq_nonneg (2 * f 1 - f 2 - f 3),
    sq_nonneg (f 2 - f 3)]

/-- **The star `K_{1,4}` satisfies `CD(1 / 2, ∞)`** (one explicit rational sum-of-squares
certificate per vertex). -/
theorem star4_CDInf : star4.CDInf (1 / 2) := by
  intro f x
  fin_cases x
  · exact star4_cd_at_0 f
  · exact star4_cd_at_1 f
  · exact star4_cd_at_2 f
  · exact star4_cd_at_3 f
  · exact star4_cd_at_4 f

/-- The star `K_{1,4}` is connected. -/
theorem star4_connected : star4.Connected := by
  refine star4.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 5, 0 < star4Adj x y → f x = f y := fun x y h =>
    hf x y (Nat.cast_pos.mpr h)
  have h0 := hw 0 1 (by decide)
  have h1 := hw 0 2 (by decide)
  have h2 := hw 0 3 (by decide)
  have h3 := hw 0 4 (by decide)
  have hall : ∀ x : Fin 5, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature and Buser witnesses for the star `K_{1,4}`**: `CD(1 / 2, ∞)`, hence `CD(0, ∞)`,
connectedness, the Poincaré inequality with constant `1 / 2`, and the instantiated Buser inequality
`1 / 2 ≤ 16 · 4 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)`. -/
theorem star4_witnesses :
    star4.CDInf (1 / 2) ∧ star4.CDInf 0 ∧ star4.Connected ∧ star4.Poincare (1 / 2) ∧
      ∀ A : Finset (Fin 5), 0 < vol star4 A → 2 * vol star4 A ≤ vol star4 Finset.univ →
        (1 / 2 : ℝ) ≤ 16 * 4 * (cut star4 A / vol star4 A) ^ 2 := by
  refine ⟨star4_CDInf, CDInf_mono star4 (by norm_num) star4_CDInf, star4_connected,
    star4.poincare_of_CDInf star4_CDInf star4_connected, fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf star4 (by norm_num) star4_CDInf star4_connected
    (ofNat_bounded_geometry _ _ _ _ 4 star4_decide_witnesses.2.2.2.1) A hA hA2
  rwa [Nat.cast_ofNat] at h

/-- Edge-weight table of the star `K_{1,6}` (center `0`). -/
def star6Adj : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]]

/-- Weighted-degree table of the star `K_{1,6}` (center `0`) (the vertex measure of its normalized
Laplacian). -/
def star6Deg : Fin 7 → ℕ := ![6, 1, 1, 1, 1, 1, 1]

/-- **Decidable combinatorial witnesses for the star `K_{1,6}`**: the weight table is symmetric, the
degree table is positive and equals the row sums, every edge satisfies the bounded-geometry
condition `deg(x) ≤ 6 · w(x, y)`, and the total volume is `12`. -/
theorem star6_decide_witnesses :
    (∀ x y, star6Adj x y = star6Adj y x) ∧ (∀ x, 0 < star6Deg x) ∧
      (∀ x, ∑ y, star6Adj x y = star6Deg x) ∧
      (∀ x y, 0 < star6Adj x y → star6Deg x ≤ 6 * star6Adj x y) ∧
      (∑ x, star6Deg x = 12) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The star `K_{1,6}` with its normalized Laplacian (`m = ` weighted degree). -/
noncomputable def star6 : WGraph (Fin 7) :=
  WGraph.ofNat star6Adj star6Deg star6_decide_witnesses.1 star6_decide_witnesses.2.1

private theorem star6_cd_at_0 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 0 ≤ star6.gam2 f 0 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (6 * f 0 - f 1 - f 2 - f 3 - f 4 - f 5 - f 6),
    sq_nonneg (5 * f 1 - f 2 - f 3 - f 4 - f 5 - f 6),
    sq_nonneg (4 * f 2 - f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem star6_cd_at_1 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 1 ≤ star6.gam2 f 1 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (10 * f 0 - 5 * f 1 - f 2 - f 3 - f 4 - f 5 - f 6),
    sq_nonneg (4 * f 2 - f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem star6_cd_at_2 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 2 ≤ star6.gam2 f 2 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (10 * f 0 - f 1 - 5 * f 2 - f 3 - f 4 - f 5 - f 6),
    sq_nonneg (4 * f 1 - f 3 - f 4 - f 5 - f 6), sq_nonneg (3 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem star6_cd_at_3 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 3 ≤ star6.gam2 f 3 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (10 * f 0 - f 1 - f 2 - 5 * f 3 - f 4 - f 5 - f 6),
    sq_nonneg (4 * f 1 - f 2 - f 4 - f 5 - f 6), sq_nonneg (3 * f 2 - f 4 - f 5 - f 6),
    sq_nonneg (2 * f 4 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem star6_cd_at_4 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 4 ≤ star6.gam2 f 4 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (10 * f 0 - f 1 - f 2 - f 3 - 5 * f 4 - f 5 - f 6),
    sq_nonneg (4 * f 1 - f 2 - f 3 - f 5 - f 6), sq_nonneg (3 * f 2 - f 3 - f 5 - f 6),
    sq_nonneg (2 * f 3 - f 5 - f 6), sq_nonneg (f 5 - f 6)]

private theorem star6_cd_at_5 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 5 ≤ star6.gam2 f 5 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (10 * f 0 - f 1 - f 2 - f 3 - f 4 - 5 * f 5 - f 6),
    sq_nonneg (4 * f 1 - f 2 - f 3 - f 4 - f 6), sq_nonneg (3 * f 2 - f 3 - f 4 - f 6),
    sq_nonneg (2 * f 3 - f 4 - f 6), sq_nonneg (f 4 - f 6)]

private theorem star6_cd_at_6 (f : Fin 7 → ℝ) :
    1 / 3 * star6.gam f f 6 ≤ star6.gam2 f 6 := by
  simp [WGraph.gam2, WGraph.gam, WGraph.lap, star6, WGraph.ofNat, star6Adj, star6Deg,
    Fin.sum_univ_seven]
  linarith [sq_nonneg (10 * f 0 - f 1 - f 2 - f 3 - f 4 - f 5 - 5 * f 6),
    sq_nonneg (4 * f 1 - f 2 - f 3 - f 4 - f 5), sq_nonneg (3 * f 2 - f 3 - f 4 - f 5),
    sq_nonneg (2 * f 3 - f 4 - f 5), sq_nonneg (f 4 - f 5)]

/-- **The star `K_{1,6}` satisfies `CD(1 / 3, ∞)`** (one explicit rational sum-of-squares
certificate per vertex). -/
theorem star6_CDInf : star6.CDInf (1 / 3) := by
  intro f x
  fin_cases x
  · exact star6_cd_at_0 f
  · exact star6_cd_at_1 f
  · exact star6_cd_at_2 f
  · exact star6_cd_at_3 f
  · exact star6_cd_at_4 f
  · exact star6_cd_at_5 f
  · exact star6_cd_at_6 f

/-- The star `K_{1,6}` is connected. -/
theorem star6_connected : star6.Connected := by
  refine star6.connected_of_edge_const fun f hf => ?_
  have hw : ∀ x y : Fin 7, 0 < star6Adj x y → f x = f y := fun x y h =>
    hf x y (Nat.cast_pos.mpr h)
  have h0 := hw 0 1 (by decide)
  have h1 := hw 0 2 (by decide)
  have h2 := hw 0 3 (by decide)
  have h3 := hw 0 4 (by decide)
  have h4 := hw 0 5 (by decide)
  have h5 := hw 0 6 (by decide)
  have hall : ∀ x : Fin 7, f x = f 0 := by
    intro x
    fin_cases x <;> (try simp) <;> linarith
  intro x y
  rw [hall x, hall y]

/-- **Curvature and Buser witnesses for the star `K_{1,6}`**: `CD(1 / 3, ∞)`, hence `CD(0, ∞)`,
connectedness, the Poincaré inequality with constant `1 / 3`, and the instantiated Buser inequality
`1 / 3 ≤ 16 · 6 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)`. -/
theorem star6_witnesses :
    star6.CDInf (1 / 3) ∧ star6.CDInf 0 ∧ star6.Connected ∧ star6.Poincare (1 / 3) ∧
      ∀ A : Finset (Fin 7), 0 < vol star6 A → 2 * vol star6 A ≤ vol star6 Finset.univ →
        (1 / 3 : ℝ) ≤ 16 * 6 * (cut star6 A / vol star6 A) ^ 2 := by
  refine ⟨star6_CDInf, CDInf_mono star6 (by norm_num) star6_CDInf, star6_connected,
    star6.poincare_of_CDInf star6_CDInf star6_connected, fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf star6 (by norm_num) star6_CDInf star6_connected
    (ofNat_bounded_geometry _ _ _ _ 6 star6_decide_witnesses.2.2.2.1) A hA hA2
  rwa [Nat.cast_ofNat] at h


/-- **Decidable cut and bounded-geometry witnesses for the normalized `3`-cube `graphQ3`**: every
edge satisfies `3 ≤ 3 · w(x, y)`, the total volume is `24`, and the half-cube `{0, 1, 2, 3}` has
volume `12` and cut weight `4`. -/
theorem graphQ3_buser_decide_witnesses :
    (∀ x y : Fin 8, 0 < WGraph.q3Adj x y → 3 ≤ 3 * WGraph.q3Adj x y) ∧
      (∑ _ : Fin 8, (3 : ℕ) = 24) ∧
      (∑ _ ∈ ({0, 1, 2, 3} : Finset (Fin 8)), (3 : ℕ) = 12) ∧
      (∑ x ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∑ y ∈ ({0, 1, 2, 3} : Finset (Fin 8))ᶜ,
        WGraph.q3Adj x y = 4) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **Curvature and Buser witnesses for the normalized `3`-cube `graphQ3`**: `CD(2/3, ∞)`, hence
`CD(0, ∞)`, connectedness, `Poincare (2/3)`, and the instantiated Buser inequality
`2/3 ≤ 16 · 3 · (|∂A| / vol(A))²` for every `A` with `0 < vol(A)` and `2 · vol(A) ≤ vol(V)`. -/
theorem graphQ3_buser_witnesses :
    WGraph.graphQ3.CDInf (2 / 3) ∧ WGraph.graphQ3.CDInf 0 ∧ WGraph.graphQ3.Connected ∧
      WGraph.graphQ3.Poincare (2 / 3) ∧
      ∀ A : Finset (Fin 8), 0 < vol WGraph.graphQ3 A →
        2 * vol WGraph.graphQ3 A ≤ vol WGraph.graphQ3 Finset.univ →
        (2 / 3 : ℝ) ≤ 16 * 3 * (cut WGraph.graphQ3 A / vol WGraph.graphQ3 A) ^ 2 := by
  refine ⟨WGraph.graphQ3_CDInf, CDInf_mono WGraph.graphQ3 (by norm_num) WGraph.graphQ3_CDInf,
    WGraph.graphQ3_connected,
    WGraph.graphQ3.poincare_of_CDInf WGraph.graphQ3_CDInf WGraph.graphQ3_connected,
    fun A hA hA2 => ?_⟩
  have h := buser_of_CDInf WGraph.graphQ3 (by norm_num) WGraph.graphQ3_CDInf
    WGraph.graphQ3_connected
    (ofNat_bounded_geometry _ _ _ _ 3 graphQ3_buser_decide_witnesses.1) A hA hA2
  rwa [Nat.cast_ofNat] at h

end Witnesses

/-! ## Section 6: The Barbell Contrast and the Degree-Free Threshold -/

section Barbell

/-- Volumes of table graphs are casts of natural-number sums. -/
theorem vol_ofNat {W : Type} [Fintype W] (A : W → W → ℕ) (μ : W → ℕ)
    (hA : ∀ x y, A x y = A y x) (hμ : ∀ x, 0 < μ x) (S : Finset W) :
    vol (WGraph.ofNat A μ hA hμ) S = ((∑ x ∈ S, μ x : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  rfl

/-- Cut weights of table graphs are casts of natural-number sums. -/
theorem cut_ofNat {W : Type} [Fintype W] [DecidableEq W] (A : W → W → ℕ) (μ : W → ℕ)
    (hA : ∀ x y, A x y = A y x) (hμ : ∀ x, 0 < μ x) (S : Finset W) :
    cut (WGraph.ofNat A μ hA hμ) S = ((∑ x ∈ S, ∑ y ∈ Sᶜ, A x y : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  unfold cut
  exact Finset.sum_congr rfl fun x _ => by rw [Nat.cast_sum]; rfl

/-- Every edge of a table graph has weight at least `1`. -/
theorem ofNat_one_le_w {W : Type} [Fintype W] (A : W → W → ℕ) (μ : W → ℕ)
    (hA : ∀ x y, A x y = A y x) (hμ : ∀ x, 0 < μ x) (x y : W)
    (h : 0 < (WGraph.ofNat A μ hA hμ).w x y) : 1 ≤ (WGraph.ofNat A μ hA hμ).w x y := by
  have h' : 0 < A x y := Nat.cast_pos.mp h
  show (1 : ℝ) ≤ ((A x y : ℕ) : ℝ)
  exact_mod_cast h'

/-- Edge-weight table of the barbell graph: two copies of `K_4`, on `{0, 1, 2, 3}` and on
`{4, 5, 6, 7}`, joined by the single bridge `0 - 4`. -/
def barbellAdj : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 1, 0, 1, 1],
    ![0, 0, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 1, 1, 1, 0]]

/-- Degree table of the barbell graph (the vertex measure of its normalized Laplacian). -/
def barbellDeg : Fin 8 → ℕ := ![4, 3, 3, 3, 4, 3, 3, 3]

/-- **Decidable combinatorial witnesses for the barbell graph**: symmetric weight table, positive
degrees equal to the row sums, bounded geometry `deg(x) ≤ 4 · w(x, y)`, total volume `26`, and
the bell `{0, 1, 2, 3}` has volume `13` and cut weight `1` (the bridge). -/
theorem barbell_decide_witnesses :
    (∀ x y, barbellAdj x y = barbellAdj y x) ∧ (∀ x, 0 < barbellDeg x) ∧
      (∀ x, ∑ y, barbellAdj x y = barbellDeg x) ∧
      (∀ x y, 0 < barbellAdj x y → barbellDeg x ≤ 4 * barbellAdj x y) ∧
      (∑ x, barbellDeg x = 26) ∧
      (∑ x ∈ ({0, 1, 2, 3} : Finset (Fin 8)), barbellDeg x = 13) ∧
      (∑ x ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∑ y ∈ ({0, 1, 2, 3} : Finset (Fin 8))ᶜ,
        barbellAdj x y = 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The barbell graph (two `K_4` joined by a bridge) with its normalized Laplacian. -/
noncomputable def barbell : WGraph (Fin 8) :=
  WGraph.ofNat barbellAdj barbellDeg barbell_decide_witnesses.1 barbell_decide_witnesses.2.1

/-- An integer-valued test function on the barbell graph: `0` on the first bell, `1` at the far
bridge vertex, and `2` on the rest of the second bell. -/
def barbellTest : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 2, 2, 2]

/-- At the bridge vertex `0` the test function has `Γ = 1/8` and `Γ₂ = -1/32 < 0`. -/
theorem barbell_gam_gam2_bridge :
    barbell.gam barbellTest barbellTest 0 = 1 / 8 ∧ barbell.gam2 barbellTest 0 = -1 / 32 := by
  constructor
  · simp [WGraph.gam, barbell, WGraph.ofNat, barbellAdj, barbellDeg, barbellTest,
      Fin.sum_univ_eight]
    norm_num
  · simp [WGraph.gam2, WGraph.gam, WGraph.lap, barbell, WGraph.ofNat, barbellAdj, barbellDeg,
      barbellTest, Fin.sum_univ_eight]
    norm_num

/-- **The barbell graph has negative Bakry-Émery curvature at the bridge**: any `K` with
`CD(K, ∞)` satisfies `K ≤ -1/4`. -/
theorem barbell_CDInf_le {K : ℝ} (h : barbell.CDInf K) : K ≤ -1 / 4 := by
  have h1 := h barbellTest 0
  rw [barbell_gam_gam2_bridge.1, barbell_gam_gam2_bridge.2] at h1
  linarith

/-- The barbell graph does not satisfy `CD(0, ∞)`. -/
theorem barbell_not_CDInf_zero : ¬barbell.CDInf 0 := fun h => by
  have h1 := barbell_CDInf_le h
  norm_num at h1

/-- **Poincaré inequality on the barbell graph with constant `1/10`**, certified by an explicit
rational sum-of-squares decomposition of `ℰ(f) - (1/10) ∫ f² dm + (1/260) (∫ f dm)²`. -/
theorem barbell_poincare : barbell.Poincare (1 / 10) := by
  intro f hf
  have h1 := hf
  simp [WGraph.integ, barbell, WGraph.ofNat, barbellDeg, Fin.sum_univ_eight] at h1
  have h0 : 4 * f 0 + 3 * f 1 + 3 * f 2 + 3 * f 3 + 4 * f 4 + 3 * f 5 + 3 * f 6 + 3 * f 7 = 0 := by
    linarith
  have h0sq : (4 * f 0 + 3 * f 1 + 3 * f 2 + 3 * f 3 + 4 * f 4 + 3 * f 5 + 3 * f 6 + 3 * f 7) ^ 2
      = 0 := by
    rw [h0]
    norm_num
  simp [WGraph.energy, WGraph.integ, WGraph.gam, barbell, WGraph.ofNat, barbellAdj, barbellDeg,
    Fin.sum_univ_eight]
  linarith [sq_nonneg (238 * f 0 - 62 * f 1 - 62 * f 2 - 62 * f 3 - 61 * f 4 + 3 * f 5 + 3 * f 6
      + 3 * f 7),
    sq_nonneg (5917 * f 1 - 2889 * f 2 - 2889 * f 3 - 472 * f 4 + 111 * f 5 + 111 * f 6
      + 111 * f 7),
    sq_nonneg (3028 * f 2 - 2889 * f 3 - 472 * f 4 + 111 * f 5 + 111 * f 6 + 111 * f 7),
    sq_nonneg (139 * f 3 - 472 * f 4 + 111 * f 5 + 111 * f 6 + 111 * f 7),
    sq_nonneg (3 * f 4 - f 5 - f 6 - f 7), sq_nonneg (2 * f 5 - f 6 - f 7), sq_nonneg (f 6 - f 7),
    h0sq]

/-- **Barbell contrast.** The barbell graph (normalized Laplacian) violates `CD(0, ∞)`, satisfies
a Poincaré inequality with constant `1/10`, and its bell `A = {0, 1, 2, 3}` has
`|∂A| / vol(A) = 1/13`. Hence `16 · (|∂A| / vol(A))² = 16/169 < 1/10`: the degree-free inequality
`lam ≤ 16 · (|∂A| / vol(A))²` fails on the barbell. The degree-weighted Buser bound with `D = 4`,
`16 · 4 · (1/13)² = 64/169 ≥ 1/10`, is not contradicted: this exceeds the degree-free threshold
`16 · h²` satisfied by the small `CD(0, ∞)` examples above without contradicting the
degree-weighted Buser bound `buser`. For a genuine violation of the exact combinatorial Buser
inequality `buser_combinatorial`, see `doubleStar_buser_violation_and_not_CDInf_zero`. -/
theorem barbell_contrast :
    ¬barbell.CDInf 0 ∧ barbell.Poincare (1 / 10) ∧ vol barbell {0, 1, 2, 3} = 13 ∧
      vol barbell Finset.univ = 26 ∧ cut barbell {0, 1, 2, 3} = 1 ∧
      16 * (cut barbell {0, 1, 2, 3} / vol barbell {0, 1, 2, 3}) ^ 2 < 1 / 10 ∧
      (1 / 10 : ℝ) ≤ 16 * 4 * (cut barbell {0, 1, 2, 3} / vol barbell {0, 1, 2, 3}) ^ 2 := by
  have hv : vol barbell {0, 1, 2, 3} = 13 :=
    (vol_ofNat _ _ _ _ _).trans (by rw [barbell_decide_witnesses.2.2.2.2.2.1]; norm_num)
  have hV : vol barbell Finset.univ = 26 :=
    (vol_ofNat _ _ _ _ _).trans (by rw [barbell_decide_witnesses.2.2.2.2.1]; norm_num)
  have hc : cut barbell {0, 1, 2, 3} = 1 :=
    (cut_ofNat _ _ _ _ _).trans (by rw [barbell_decide_witnesses.2.2.2.2.2.2]; norm_num)
  refine ⟨barbell_not_CDInf_zero, barbell_poincare, hv, hV, hc, ?_, ?_⟩ <;> rw [hc, hv] <;>
    norm_num

end Barbell


/-! ## Section 7: The Double-Star Family — Combinatorial Buser Violation and `¬ CD(0, ∞)` -/

section DoubleStar

/-- Boolean adjacency predicate of the double star `DS_k` on `Bool × Option (Fin k)`: two
centers `(false, none)` and `(true, none)` joined by a single bridge, each attached to `k`
leaves `(a, some i)`. -/
def doubleStarEdge (k : ℕ) (u v : Bool × Option (Fin k)) : Bool :=
  match u, v with
  | (a, none), (b, none) => a != b
  | (a, none), (b, some _) => a == b
  | (a, some _), (b, none) => a == b
  | (_, some _), (_, some _) => false

/-- The adjacency of the double star is symmetric. -/
theorem doubleStarEdge_symm (k : ℕ) (u v : Bool × Option (Fin k)) :
    doubleStarEdge k u v = doubleStarEdge k v u := by
  rcases u with ⟨a, _ | i⟩ <;> rcases v with ⟨b, _ | j⟩ <;> cases a <;> cases b <;> rfl

/-- The **double star `DS_k`** on `2k + 2` vertices with unit edge weights and the combinatorial
Laplacian (`m ≡ 1`). -/
noncomputable def doubleStar (k : ℕ) : WGraph (Bool × Option (Fin k)) where
  w u v := if doubleStarEdge k u v then 1 else 0
  m _ := 1
  w_symm u v := by rw [doubleStarEdge_symm]
  w_nonneg u v := by split_ifs <;> norm_num
  m_pos _ := zero_lt_one

/-- Splitting a sum over the vertices of `DS_k` into the two centers and the two leaf sets. -/
theorem doubleStar_sum (k : ℕ) (g : Bool × Option (Fin k) → ℝ) :
    ∑ u : Bool × Option (Fin k), g u =
      g (false, none) + g (true, none) +
        (∑ i : Fin k, g (false, some i)) + ∑ i : Fin k, g (true, some i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, Fintype.sum_option]
  ring

/-- The integral against the counting measure of `DS_k`. -/
theorem doubleStar_integ (k : ℕ) (f : Bool × Option (Fin k) → ℝ) :
    (doubleStar k).integ f =
      f (false, none) + f (true, none) +
        (∑ i : Fin k, f (false, some i)) + ∑ i : Fin k, f (true, some i) := by
  unfold WGraph.integ
  have e : ∀ u, (doubleStar k).m u * f u = f u := fun u => one_mul (f u)
  rw [Finset.sum_congr rfl fun u _ => e u, doubleStar_sum]

/-- Exact Dirichlet energy of `DS_k`: the bridge difference squared plus the leaf-to-center
differences squared on both sides. -/
theorem doubleStar_energy (k : ℕ) (f : Bool × Option (Fin k) → ℝ) :
    (doubleStar k).energy f =
      (f (false, none) - f (true, none)) ^ 2 +
        (∑ i : Fin k, (f (false, some i) - f (false, none)) ^ 2) +
        ∑ i : Fin k, (f (true, some i) - f (true, none)) ^ 2 := by
  have hrow_none : ∀ a : Bool,
      ∑ v : Bool × Option (Fin k), (doubleStar k).w (a, none) v * (f v - f (a, none)) ^ 2 =
        (f (!a, none) - f (a, none)) ^ 2 +
          ∑ i : Fin k, (f (a, some i) - f (a, none)) ^ 2 := by
    intro a
    rw [doubleStar_sum]
    cases a <;> simp [doubleStar, doubleStarEdge]
  have hrow_some : ∀ (a : Bool) (i : Fin k),
      ∑ v : Bool × Option (Fin k), (doubleStar k).w (a, some i) v * (f v - f (a, some i)) ^ 2 =
        (f (a, none) - f (a, some i)) ^ 2 := by
    intro a i
    rw [doubleStar_sum]
    cases a <;> simp [doubleStar, doubleStarEdge]
  have hE : (doubleStar k).energy f =
      (∑ u, ∑ v, (doubleStar k).w u v * (f v - f u) ^ 2) / 2 := by
    unfold WGraph.energy WGraph.integ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [(doubleStar k).m_mul_gam]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hE, doubleStar_sum]
  simp only [hrow_none, hrow_some, Bool.not_false, Bool.not_true]
  have eF : ∑ i : Fin k, (f (false, none) - f (false, some i)) ^ 2 =
      ∑ i : Fin k, (f (false, some i) - f (false, none)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have eT : ∑ i : Fin k, (f (true, none) - f (true, some i)) ^ 2 =
      ∑ i : Fin k, (f (true, some i) - f (true, none)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [eF, eT]
  ring

/-- **Orthogonal mean-variance split** for a finite family indexed by `Fin k` (`k > 0`):
`∑_i (x_i - a)² = ∑_i (x_i - x̄)² + k · (x̄ - a)²`, where `x̄ = (∑_i x_i) / k`. -/
theorem sum_sub_sq_eq_var_add {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (a : ℝ) :
    let xbar := (∑ i : Fin k, x i) / (k : ℝ)
    ∑ i : Fin k, (x i - a) ^ 2 =
      (∑ i : Fin k, (x i - xbar) ^ 2) + (k : ℝ) * (xbar - a) ^ 2 := by
  intro xbar
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsum : ∑ i : Fin k, (x i - xbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have e : (k : ℝ) * xbar = ∑ i : Fin k, x i := mul_div_cancel₀ _ hk'
    linarith
  have h1 : ∑ i : Fin k, (x i - a) ^ 2 =
      (∑ i : Fin k, (x i - xbar) ^ 2) + 2 * (xbar - a) * (∑ i : Fin k, (x i - xbar)) +
        ∑ _ : Fin k, (xbar - a) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hsum, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Poincaré inequality on the double star `DS_k`**: for every `k : ℕ`, the combinatorial
Laplacian of `DS_k` satisfies `Poincare (2 / (k + 3))`.

The proof is purely algebraic: decomposing each leaf set around its mean decouples the
mean-zero quadratic form into leaf-variance terms, a symmetric mode, and a `2 × 2` antisymmetric
block whose positivity reduces to the identity
`k · ((k + 1) q - (k + 3) d)² + 4 d² ≥ 0`. -/
theorem doubleStar_poincare (k : ℕ) : (doubleStar k).Poincare (2 / ((k : ℝ) + 3)) := by
  intro f hf
  rw [doubleStar_integ] at hf
  rw [doubleStar_energy, doubleStar_integ]
  set a : ℝ := f (false, none)
  set b : ℝ := f (true, none)
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add] at hf ⊢
    have hba : b = -a := by linarith
    rw [hba]
    nlinarith [sq_nonneg a]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set xbar : ℝ := (∑ i : Fin k, f (false, some i)) / (k : ℝ)
    set ybar : ℝ := (∑ i : Fin k, f (true, some i)) / (k : ℝ)
    set vx : ℝ := ∑ i : Fin k, (f (false, some i) - xbar) ^ 2
    set vy : ℝ := ∑ i : Fin k, (f (true, some i) - ybar) ^ 2
    have hvx : 0 ≤ vx := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hvy : 0 ≤ vy := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hx_sum : ∑ i : Fin k, f (false, some i) = (k : ℝ) * xbar :=
      (mul_div_cancel₀ _ hkr.ne').symm
    have hy_sum : ∑ i : Fin k, f (true, some i) = (k : ℝ) * ybar :=
      (mul_div_cancel₀ _ hkr.ne').symm
    have hxa : ∑ i : Fin k, (f (false, some i) - a) ^ 2 = vx + (k : ℝ) * (xbar - a) ^ 2 :=
      sum_sub_sq_eq_var_add hk (fun i => f (false, some i)) a
    have hyb : ∑ i : Fin k, (f (true, some i) - b) ^ 2 = vy + (k : ℝ) * (ybar - b) ^ 2 :=
      sum_sub_sq_eq_var_add hk (fun i => f (true, some i)) b
    have hx0 : ∑ i : Fin k, f (false, some i) ^ 2 = vx + (k : ℝ) * xbar ^ 2 := by
      have h := sum_sub_sq_eq_var_add hk (fun i => f (false, some i)) 0
      simpa only [sub_zero] using h
    have hy0 : ∑ i : Fin k, f (true, some i) ^ 2 = vy + (k : ℝ) * ybar ^ 2 := by
      have h := sum_sub_sq_eq_var_add hk (fun i => f (true, some i)) 0
      simpa only [sub_zero] using h
    rw [hxa, hyb, hx0, hy0]
    rw [hx_sum, hy_sum] at hf
    set d : ℝ := (a - b) / 2
    set p : ℝ := (xbar + ybar) / 2
    set q : ℝ := (xbar - ybar) / 2
    have ha : a = -(k : ℝ) * p + d := by dsimp only [d, p]; linear_combination hf / 2
    have hb : b = -(k : ℝ) * p - d := by dsimp only [d, p]; linear_combination hf / 2
    have hxbar : xbar = p + q := by dsimp only [p, q]; ring
    have hybar : ybar = p - q := by dsimp only [p, q]; ring
    rw [ha, hb, hxbar, hybar]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hident : ((k : ℝ) + 1) * (((-(k : ℝ) * p + d - (-(k : ℝ) * p - d)) ^ 2 +
          (vx + (k : ℝ) * (p + q - (-(k : ℝ) * p + d)) ^ 2) +
          (vy + (k : ℝ) * (p - q - (-(k : ℝ) * p - d)) ^ 2)) * ((k : ℝ) + 3) -
        2 * ((-(k : ℝ) * p + d) ^ 2 + (-(k : ℝ) * p - d) ^ 2 +
          (vx + (k : ℝ) * (p + q) ^ 2) + (vy + (k : ℝ) * (p - q) ^ 2))) =
        ((k : ℝ) + 1) ^ 2 * (vx + vy) +
          2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 2 + 4 * (k : ℝ) + 1) * p ^ 2 +
          2 * ((k : ℝ) * (((k : ℝ) + 1) * q - ((k : ℝ) + 3) * d) ^ 2 + 4 * d ^ 2) := by
      ring
    have hrhs : 0 ≤ ((k : ℝ) + 1) ^ 2 * (vx + vy) +
        2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 2 + 4 * (k : ℝ) + 1) * p ^ 2 +
        2 * ((k : ℝ) * (((k : ℝ) + 1) * q - ((k : ℝ) + 3) * d) ^ 2 + 4 * d ^ 2) := by
      positivity
    have hprod : 0 ≤ ((k : ℝ) + 1) * (((-(k : ℝ) * p + d - (-(k : ℝ) * p - d)) ^ 2 +
          (vx + (k : ℝ) * (p + q - (-(k : ℝ) * p + d)) ^ 2) +
          (vy + (k : ℝ) * (p - q - (-(k : ℝ) * p - d)) ^ 2)) * ((k : ℝ) + 3) -
        2 * ((-(k : ℝ) * p + d) ^ 2 + (-(k : ℝ) * p - d) ^ 2 +
          (vx + (k : ℝ) * (p + q) ^ 2) + (vy + (k : ℝ) * (p - q) ^ 2))) :=
      hident ▸ hrhs
    have hnonneg : 0 ≤ ((-(k : ℝ) * p + d - (-(k : ℝ) * p - d)) ^ 2 +
          (vx + (k : ℝ) * (p + q - (-(k : ℝ) * p + d)) ^ 2) +
          (vy + (k : ℝ) * (p - q - (-(k : ℝ) * p - d)) ^ 2)) * ((k : ℝ) + 3) -
        2 * ((-(k : ℝ) * p + d) ^ 2 + (-(k : ℝ) * p - d) ^ 2 +
          (vx + (k : ℝ) * (p + q) ^ 2) + (vy + (k : ℝ) * (p - q) ^ 2)) :=
      nonneg_of_mul_nonneg_right hprod (by positivity)
    linarith

/-- One half of the double star `DS_k`: the `false` center together with its `k` leaves. -/
def doubleStarHalf (k : ℕ) : Finset (Bool × Option (Fin k)) :=
  Finset.univ.filter fun u => u.1 = false

/-- The volume of one half of `DS_k` is `k + 1`. -/
theorem doubleStar_vol_half (k : ℕ) : vol (doubleStar k) (doubleStarHalf k) = (k : ℝ) + 1 := by
  rw [vol_eq_integ, doubleStar_integ]
  have eF : ∑ i : Fin k, ind (doubleStarHalf k) (false, some i) = (k : ℝ) := by
    have h : ∀ i : Fin k, ind (doubleStarHalf k) (false, some i) = 1 := fun i => by
      simp [ind, doubleStarHalf]
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have eT : ∑ i : Fin k, ind (doubleStarHalf k) (true, some i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [ind, doubleStarHalf]
  have eFn : ind (doubleStarHalf k) (false, none) = 1 := by simp [ind, doubleStarHalf]
  have eTn : ind (doubleStarHalf k) (true, none) = 0 := by simp [ind, doubleStarHalf]
  rw [eFn, eTn, eF, eT]
  ring

/-- The total volume of `DS_k` is `2(k + 1)`. -/
theorem doubleStar_vol_univ (k : ℕ) : vol (doubleStar k) Finset.univ = 2 * ((k : ℝ) + 1) := by
  rw [vol_univ_eq_integ, doubleStar_integ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The cut weight of one half of `DS_k` is `1` (the single bridge between the centers). -/
theorem doubleStar_cut_half (k : ℕ) : cut (doubleStar k) (doubleStarHalf k) = 1 := by
  rw [← energy_ind, doubleStar_energy]
  have eFn : ind (doubleStarHalf k) (false, none) = 1 := by simp [ind, doubleStarHalf]
  have eTn : ind (doubleStarHalf k) (true, none) = 0 := by simp [ind, doubleStarHalf]
  have eF : ∑ i : Fin k,
      (ind (doubleStarHalf k) (false, some i) - ind (doubleStarHalf k) (false, none)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [ind, doubleStarHalf]
  have eT : ∑ i : Fin k,
      (ind (doubleStarHalf k) (true, some i) - ind (doubleStarHalf k) (true, none)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [ind, doubleStarHalf]
  rw [eF, eT, eFn, eTn]
  norm_num

/-- **Unconditional combinatorial Buser violation on `DS_k` for all `k ≥ 9`**: the double star
satisfies `Poincare (2 / (k + 3))` while its bridge cut ratio is `1 / (k + 1)`, so
`16 · (|∂A| / vol(A))² = 16 / (k + 1)² < 2 / (k + 3)`. By the combinatorial Buser inequality
`buser_combinatorial`, `DS_k` cannot satisfy `CD(0, ∞)` for any `k ≥ 9`. -/
theorem doubleStar_buser_violation_and_not_CDInf_zero (k : ℕ) (hk : 9 ≤ k) :
    (doubleStar k).Poincare (2 / ((k : ℝ) + 3)) ∧
      vol (doubleStar k) (doubleStarHalf k) = (k : ℝ) + 1 ∧
      vol (doubleStar k) Finset.univ = 2 * ((k : ℝ) + 1) ∧
      cut (doubleStar k) (doubleStarHalf k) = 1 ∧
      16 * (cut (doubleStar k) (doubleStarHalf k) / vol (doubleStar k) (doubleStarHalf k)) ^ 2
        < 2 / ((k : ℝ) + 3) ∧
      ¬(doubleStar k).CDInf 0 := by
  have hv := doubleStar_vol_half k
  have hV := doubleStar_vol_univ k
  have hc := doubleStar_cut_half k
  have hk' : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hstrict :
      16 * (cut (doubleStar k) (doubleStarHalf k) / vol (doubleStar k) (doubleStarHalf k)) ^ 2
        < 2 / ((k : ℝ) + 3) := by
    rw [hc, hv, div_pow, one_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨doubleStar_poincare k, hv, hV, hc, hstrict, fun hCD => ?_⟩
  have hb := buser_combinatorial (doubleStar k) hCD (lam := 2 / ((k : ℝ) + 3)) (by positivity)
    (doubleStar_poincare k) (fun _ => rfl)
    (fun x y hxy => by
      change 0 < (if doubleStarEdge k x y then (1 : ℝ) else 0) at hxy
      change (1 : ℝ) ≤ if doubleStarEdge k x y then (1 : ℝ) else 0
      split_ifs at hxy ⊢
      · exact le_rfl
      · exact absurd hxy (lt_irrefl 0))
    (doubleStarHalf k) (by rw [hv]; positivity) (by rw [hv, hV])
  linarith

end DoubleStar

end PNP.GeneralGraphCDInftyBuserCore
