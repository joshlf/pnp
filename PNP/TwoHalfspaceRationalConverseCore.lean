/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import PNP.BRSNewmanRationalSignCore
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Approximation Converse for Conjunctions and Univariate Sign Bounds

This module formalizes the rational-approximation converse and univariate sign lower bound from
Alexander A. Sherstov, *The Intersection of Two Halfspaces Has High Threshold Degree*
(*SIAM J. Comput.* 42(6):2329–2374, 2013, `doi:10.1137/100785260`; preliminary version in
*FOCS 2009*):

1. **Multivariate Positive-Denominator Rational Approximation (`Section 1`):**
   - Defines `IsRatApproxAt emb f d ε` and `ratPosApproxErr emb f d` (`R^+(f, d)`), along with
     monotonicity, trivial upper bound `R^+(f, 0) ≤ 1`, and balanced ratio formulation.

2. **LP-Duality Game & Conjunction Converse (`Section 2`–`Section 3`, *SICOMP* '13 Theorem 3.17):**
   - Proves `zeroSumGame_dual_witness` via Hahn–Banach separation
     (`geometric_hahn_banach_compact_closed`).
   - Proves the odd conjunction converse (`odd_conjunction_ratPosApproxErr_lt_one`) and the
     general nontrivial conjunction converse (`conjunction_ratPosApproxErr_lt_one`, Theorem 3.17):
     whenever `f` and `g` are not identically `false` (each takes `true`, i.e., `-1`) and
     `deg_±(f ∧ g) ≤ d`, we have `R^+(f, 4d) + R^+(g, 2d) < 1`.

3. **Univariate Sign Approximation (`Section 4`, *SICOMP* '13 Theorem 5.3):**
   - Formalizes the dual criterion (`univariate_ratPosApproxErr_ge_of_dual`) and constructs the
     `ℚ(√Δ)` / `√Δ` extremal root-alternation witness on `{±1, ..., ±N}` cleanly handling square
     `Δ = 4, 9` double-root collisions via explicit product separation, yielding both the
     general `exp(-Θ(1/N^{1/(2d)}))` bound and the `1 - exp(-Θ(n/d))` transfer for families
     satisfying the univariate reduction.
-/

namespace PNP.TwoHalfspaceRationalConverseCore

open scoped BigOperators
open Finset MvPolynomial PNP.SherstovApproxDegreeDualCore

/-! ## Section 1: Positive-Denominator Multivariate Rational Approximation -/

/-- A Boolean function `f : X → Bool` embedded into `ι → ℝ` via `emb` admits a positive-denominator
degree-`d` rational approximation within error `ε` when polynomials `p, q : MvPolynomial ι ℝ` of
total degree `≤ d` satisfy `q > 0` and `|sgn (f x) - p(x) / q(x)| ≤ ε` everywhere on `X`. -/
def IsRatApproxAt {ι X : Type*} (emb : X → (ι → ℝ)) (f : X → Bool) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ p q : MvPolynomial ι ℝ,
    p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧
    (∀ x : X, 0 < MvPolynomial.eval (emb x) q) ∧
    (∀ x : X, |sgn (f x) - MvPolynomial.eval (emb x) p / MvPolynomial.eval (emb x) q| ≤ ε)

/-- Optimal positive-denominator degree-`d` rational approximation error `R^+(f, d)`. -/
noncomputable def ratPosApproxErr {ι X : Type*} (emb : X → (ι → ℝ)) (f : X → Bool) (d : ℕ) : ℝ :=
  sInf { ε : ℝ | 0 ≤ ε ∧ IsRatApproxAt emb f d ε }

/-- `IsRatApproxAt` is monotone in the error tolerance `ε`. -/
theorem isRatApproxAt_mono_eps {ι X : Type*} {emb : X → (ι → ℝ)} {f : X → Bool} {d : ℕ}
    {ε₁ ε₂ : ℝ} (h1 : IsRatApproxAt emb f d ε₁) (hle : ε₁ ≤ ε₂) :
    IsRatApproxAt emb f d ε₂ := by
  rcases h1 with ⟨p, q, hp, hq, hpos, herr⟩
  exact ⟨p, q, hp, hq, hpos, fun x => le_trans (herr x) hle⟩

/-- `IsRatApproxAt` is monotone in the degree bound `d`. -/
theorem isRatApproxAt_mono_deg {ι X : Type*} {emb : X → (ι → ℝ)} {f : X → Bool}
    {d₁ d₂ : ℕ} {ε : ℝ} (hd : d₁ ≤ d₂) (h1 : IsRatApproxAt emb f d₁ ε) :
    IsRatApproxAt emb f d₂ ε := by
  rcases h1 with ⟨p, q, hp, hq, hpos, herr⟩
  exact ⟨p, q, le_trans hp hd, le_trans hq hd, hpos, herr⟩

/-- The constant zero approximant `(p = 0, q = 1)` witnesses `IsRatApproxAt emb f d 1`. -/
theorem isRatApproxAt_one {ι X : Type*} (emb : X → (ι → ℝ)) (f : X → Bool) (d : ℕ) :
    IsRatApproxAt emb f d 1 := by
  refine ⟨0, 1, by simp, by simp, fun _ => by norm_num, fun x => ?_⟩
  simp only [map_zero, map_one, zero_div, sub_zero, abs_sgn, le_refl]

/-- If `X` is nonempty, every `IsRatApproxAt emb f d ε` has `0 ≤ ε`. -/
theorem nonneg_of_isRatApproxAt {ι X : Type*} [Nonempty X] {emb : X → (ι → ℝ)}
    {f : X → Bool} {d : ℕ} {ε : ℝ} (h : IsRatApproxAt emb f d ε) : 0 ≤ ε := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rcases h with ⟨_, _, _, _, _, herr⟩
  exact le_trans (abs_nonneg _) (herr x)

/-- Bounds `0 ≤ R^+(f, d) ≤ 1` for nonempty domain `X`. -/
theorem ratPosApproxErr_bounds {ι X : Type*} [Nonempty X] (emb : X → (ι → ℝ))
    (f : X → Bool) (d : ℕ) :
    0 ≤ ratPosApproxErr emb f d ∧ ratPosApproxErr emb f d ≤ 1 := by
  have hne : ({ ε : ℝ | 0 ≤ ε ∧ IsRatApproxAt emb f d ε }).Nonempty :=
    ⟨1, by norm_num, isRatApproxAt_one emb f d⟩
  refine ⟨Real.sInf_nonneg fun _ h => h.1, csInf_le ⟨0, fun _ h => h.1⟩ ⟨by norm_num, isRatApproxAt_one emb f d⟩⟩

/-- If `ratPosApproxErr emb f d < ε`, there exists a witness `δ < ε` with `IsRatApproxAt emb f d δ`. -/
theorem exists_isRatApproxAt_lt {ι X : Type*} [Nonempty X] {emb : X → (ι → ℝ)}
    {f : X → Bool} {d : ℕ} {ε : ℝ} (hlt : ratPosApproxErr emb f d < ε) :
    ∃ δ < ε, IsRatApproxAt emb f d δ := by
  have hne : ({ ε' : ℝ | 0 ≤ ε' ∧ IsRatApproxAt emb f d ε' }).Nonempty :=
    ⟨1, by norm_num, isRatApproxAt_one emb f d⟩
  obtain ⟨δ, ⟨_, hδ⟩, hδ_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨δ, hδ_lt, hδ⟩

/-- Degree monotonicity of `ratPosApproxErr`. -/
theorem ratPosApproxErr_mono_deg {ι X : Type*} [Nonempty X] (emb : X → (ι → ℝ))
    (f : X → Bool) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    ratPosApproxErr emb f d₂ ≤ ratPosApproxErr emb f d₁ := by
  have hne : ({ ε : ℝ | 0 ≤ ε ∧ IsRatApproxAt emb f d₁ ε }).Nonempty :=
    ⟨1, by norm_num, isRatApproxAt_one emb f d₁⟩
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
  intro ε ⟨h0, h1⟩
  exact ⟨h0, isRatApproxAt_mono_deg hd h1⟩

/-- If `f x = true` everywhere (`sgn ≡ -1`), `R^+(f, 0) = 0`. -/
theorem ratPosApproxErr_const_true {ι X : Type*} [Nonempty X] (emb : X → (ι → ℝ))
    (f : X → Bool) (hf : ∀ x, f x = true) (d : ℕ) :
    ratPosApproxErr emb f d = 0 := by
  have hle : ratPosApproxErr emb f d ≤ 0 := by
    refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, C (-1), 1, ?_, ?_, fun _ => by norm_num, fun x => ?_⟩
    · simp
    · simp
    · simp [hf x, sgn]
  exact le_antisymm hle (ratPosApproxErr_bounds emb f d).1

/-- Threshold degree `≤ d` for an embedded function `f` via `MvPolynomial`. -/
def HasMvThresholdDegLe {ι X : Type*} (emb : X → (ι → ℝ)) (f : X → Bool) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ ∀ x : X, 0 < sgn (f x) * MvPolynomial.eval (emb x) p

/-- Product conjunction of two Boolean functions `(f ∧ g)(x, y) := f x && g y`. -/
def conjBool {X Y : Type*} (f : X → Bool) (g : Y → Bool) : X × Y → Bool :=
  fun xy => f xy.1 && g xy.2

/-- Product embedding `(emb₁, emb₂) : X × Y → ((ι₁ ⊕ ι₂) → ℝ)`. -/
def prodEmb {ι₁ ι₂ X Y : Type*} (emb₁ : X → (ι₁ → ℝ)) (emb₂ : Y → (ι₂ → ℝ)) :
    X × Y → ((ι₁ ⊕ ι₂) → ℝ) :=
  fun xy => Sum.elim (emb₁ xy.1) (emb₂ xy.2)

/-- Coordinate negation embedding on `ι → ℝ`. -/
def negEmb {ι X : Type*} (emb : X → (ι → ℝ)) : X → (ι → ℝ) :=
  fun x i => -emb x i

/-! ## Section 2: Zero-Sum Game Duality Lemma (*SICOMP* '13, Theorem 3.10) -/

/-- Hahn–Banach dual of a two-sided ratio matrix game (*SICOMP* '13, Theorem 3.10):
if the homogeneous system `(1/c) A u ≤ B v ≤ c A u`, `u ≥ 0`, `v ≥ 0` admits only `u = v = 0`,
then there exist `w, z ≥ 0` such that `wᵀ A + zᵀ B > c (zᵀ A + wᵀ B)` componentwise. -/
theorem zeroSumGame_dual_witness {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (A B : Y → X → ℝ) {c : ℝ} (hc : 1 ≤ c)
    (hno : ∀ u v : X → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      (∀ y, (1 / c) * (∑ x, A y x * u x) ≤ ∑ x, B y x * v x ∧
            ∑ x, B y x * v x ≤ c * (∑ x, A y x * u x)) →
      u = 0 ∧ v = 0) :
    ∃ w z : Y → ℝ, (∀ y, 0 ≤ w y) ∧ (∀ y, 0 ≤ z y) ∧
      ∀ x, c * (∑ y, z y * A y x + ∑ y, w y * B y x) <
        ∑ y, w y * A y x + ∑ y, z y * B y x := by
  classical
  let E := (X → ℝ) × (X → ℝ)
  let F := (Y → ℝ) × (Y → ℝ)
  let Δ : Set E := { uv : E | (∀ x, 0 ≤ uv.1 x) ∧ (∀ x, 0 ≤ uv.2 x) ∧
    (∑ x, uv.1 x + ∑ x, uv.2 x) = 1 }
  have hc_pos : 0 < c := by linarith
  have hΔconv : Convex ℝ Δ := by
    intro u1 hu1 u2 hu2 a b ha hb hab
    refine ⟨fun x => add_nonneg (mul_nonneg ha (hu1.1 x)) (mul_nonneg hb (hu2.1 x)),
      fun x => add_nonneg (mul_nonneg ha (hu1.2.1 x)) (mul_nonneg hb (hu2.2.1 x)), ?_⟩
    have hsum : (∑ x, (a * u1.1 x + b * u2.1 x)) + ∑ x, (a * u1.2 x + b * u2.2 x) =
        a * (∑ x, u1.1 x + ∑ x, u1.2 x) + b * (∑ x, u2.1 x + ∑ x, u2.2 x) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    change (∑ x, (a * u1.1 x + b * u2.1 x)) + ∑ x, (a * u1.2 x + b * u2.2 x) = 1
    rw [hsum, hu1.2.2, hu2.2.2, mul_one, mul_one, hab]
  have hΔclosed : IsClosed Δ := by
    have h1 : IsClosed { uv : E | ∀ x, 0 ≤ uv.1 x } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const ((continuous_apply x).comp continuous_fst)
    have h2 : IsClosed { uv : E | ∀ x, 0 ≤ uv.2 x } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const ((continuous_apply x).comp continuous_snd)
    have h3 : IsClosed { uv : E | (∑ x, uv.1 x + ∑ x, uv.2 x) = 1 } :=
      isClosed_eq ((continuous_finsetSum _ fun x _ => (continuous_apply x).comp continuous_fst).add
        (continuous_finsetSum _ fun x _ => (continuous_apply x).comp continuous_snd)) continuous_const
    exact h1.inter (h2.inter h3)
  have hΔsub : Δ ⊆ (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) ×ˢ
      (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) := by
    intro uv huv
    refine ⟨fun x _ => ⟨huv.1 x, ?_⟩, fun x _ => ⟨huv.2.1 x, ?_⟩⟩
    · have := Finset.single_le_sum (fun y _ => huv.1 y) (Finset.mem_univ x)
      have hs2 : 0 ≤ ∑ y, uv.2 y := Finset.sum_nonneg fun y _ => huv.2.1 y
      linarith [huv.2.2]
    · have := Finset.single_le_sum (fun y _ => huv.2.1 y) (Finset.mem_univ x)
      have hs1 : 0 ≤ ∑ y, uv.1 y := Finset.sum_nonneg fun y _ => huv.1 y
      linarith [huv.2.2]
  have hΔcomp : IsCompact Δ :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hΔclosed hΔsub
  let Φ : E →ₗ[ℝ] F :=
    { toFun := fun uv =>
        (fun y => c * (∑ x, A y x * uv.1 x) - ∑ x, B y x * uv.2 x,
         fun y => c * (∑ x, B y x * uv.2 x) - ∑ x, A y x * uv.1 x)
      map_add' := fun uv1 uv2 => by
        ext1
        · ext y
          change c * (∑ x, A y x * (uv1.1 x + uv2.1 x)) - ∑ x, B y x * (uv1.2 x + uv2.2 x) =
            (c * (∑ x, A y x * uv1.1 x) - ∑ x, B y x * uv1.2 x) +
              (c * (∑ x, A y x * uv2.1 x) - ∑ x, B y x * uv2.2 x)
          simp only [mul_add, Finset.sum_add_distrib]; ring
        · ext y
          change c * (∑ x, B y x * (uv1.2 x + uv2.2 x)) - ∑ x, A y x * (uv1.1 x + uv2.1 x) =
            (c * (∑ x, B y x * uv1.2 x) - ∑ x, A y x * uv1.1 x) +
              (c * (∑ x, B y x * uv2.2 x) - ∑ x, A y x * uv2.1 x)
          simp only [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun a uv => by
        ext1
        · ext y
          change c * (∑ x, A y x * (a * uv.1 x)) - ∑ x, B y x * (a * uv.2 x) =
            a * (c * (∑ x, A y x * uv.1 x) - ∑ x, B y x * uv.2 x)
          simp only [mul_left_comm, ← Finset.mul_sum]; ring
        · ext y
          change c * (∑ x, B y x * (a * uv.2 x)) - ∑ x, A y x * (a * uv.1 x) =
            a * (c * (∑ x, B y x * uv.2 x) - ∑ x, A y x * uv.1 x)
          simp only [mul_left_comm, ← Finset.mul_sum]; ring }
  have hΦcont : Continuous Φ := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun y => Continuous.sub ?_ ?_
      · exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
          continuous_const.mul ((continuous_apply x).comp continuous_fst))
      · exact continuous_finsetSum _ fun x _ =>
          continuous_const.mul ((continuous_apply x).comp continuous_snd)
    · refine continuous_pi fun y => Continuous.sub ?_ ?_
      · exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
          continuous_const.mul ((continuous_apply x).comp continuous_snd))
      · exact continuous_finsetSum _ fun x _ =>
          continuous_const.mul ((continuous_apply x).comp continuous_fst)
  let K : Set F := Φ '' Δ
  have hKconv : Convex ℝ K := hΔconv.linear_image Φ
  have hKcomp : IsCompact K := hΔcomp.image hΦcont
  let C : Set F := { ab : F | (∀ y, 0 ≤ ab.1 y) ∧ (∀ y, 0 ≤ ab.2 y) }
  have hCconv : Convex ℝ C := by
    intro p1 hp1 p2 hp2 a b ha hb _
    exact ⟨fun y => add_nonneg (mul_nonneg ha (hp1.1 y)) (mul_nonneg hb (hp2.1 y)),
      fun y => add_nonneg (mul_nonneg ha (hp1.2 y)) (mul_nonneg hb (hp2.2 y))⟩
  have hCclosed : IsClosed C := by
    have h1 : IsClosed { ab : F | ∀ y, 0 ≤ ab.1 y } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_le continuous_const ((continuous_apply y).comp continuous_fst)
    have h2 : IsClosed { ab : F | ∀ y, 0 ≤ ab.2 y } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_le continuous_const ((continuous_apply y).comp continuous_snd)
    exact h1.inter h2
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro p ⟨uv, huv, rfl⟩ hC
    have hineq : ∀ y, (1 / c) * (∑ x, A y x * uv.1 x) ≤ ∑ x, B y x * uv.2 x ∧
        ∑ x, B y x * uv.2 x ≤ c * (∑ x, A y x * uv.1 x) := by
      intro y
      have h1 : 0 ≤ c * (∑ x, A y x * uv.1 x) - ∑ x, B y x * uv.2 x := hC.1 y
      have h2 : 0 ≤ c * (∑ x, B y x * uv.2 x) - ∑ x, A y x * uv.1 x := hC.2 y
      refine ⟨?_, by linarith⟩
      calc
        (1 / c) * (∑ x, A y x * uv.1 x) ≤ (1 / c) * (c * ∑ x, B y x * uv.2 x) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ∑ x, B y x * uv.2 x := by field_simp
    have hzero := hno uv.1 uv.2 huv.1 huv.2.1 hineq
    have hs := huv.2.2
    rw [hzero.1, hzero.2] at hs
    simp at hs
  obtain ⟨L, r1, r2, hr1, hr12, hr2⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKcomp hCconv hCclosed hdisj
  have hC_nonneg : ∀ p ∈ C, 0 ≤ L p := by
    intro p hp
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht0, ht_lt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * L p < r2 := by
      have hL0 : L p < 0 := hneg
      refine ⟨(r2 - 1) / L p, ?_, ?_⟩
      · have h0C : (0 : F) ∈ C := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
        have hr2_neg : r2 < 0 := by simpa using hr2 0 h0C
        exact div_nonneg_of_nonpos (by linarith) (le_of_lt hL0)
      · have hne : L p ≠ 0 := ne_of_lt hL0
        rw [div_mul_cancel₀ _ hne]
        linarith
    have htp : t • p ∈ C := ⟨fun y => mul_nonneg ht0 (hp.1 y), fun y => mul_nonneg ht0 (hp.2 y)⟩
    have hLtp := hr2 (t • p) htp
    rw [L.map_smul, smul_eq_mul] at hLtp
    linarith
  have h0C : (0 : F) ∈ C := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hr2_neg : r2 < 0 := by simpa using hr2 0 h0C
  have hr1_neg : r1 < 0 := lt_trans hr12 hr2_neg
  let z : Y → ℝ := fun y => L (Pi.single y 1, 0)
  let w : Y → ℝ := fun y => L (0, Pi.single y 1)
  have hz_nonneg : ∀ y, 0 ≤ z y := fun y => hC_nonneg _ ⟨fun y' => by
    by_cases hy : y' = y <;> simp [hy], fun _ => le_rfl⟩
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y => hC_nonneg _ ⟨fun _ => le_rfl, fun y' => by
    by_cases hy : y' = y <;> simp [hy]⟩
  have hL_eval : ∀ a b : Y → ℝ, L (a, b) = ∑ y, z y * a y + ∑ y, w y * b y := by
    intro a b
    have hsplit : (a, b) = (∑ y : Y, a y • (Pi.single y (1 : ℝ), (0 : Y → ℝ))) +
        ∑ y : Y, b y • ((0 : Y → ℝ), Pi.single y (1 : ℝ)) := by
      ext1
      · ext y; simp [Prod.fst_sum, Pi.single_apply]
      · ext y; simp [Prod.snd_sum, Pi.single_apply]
    rw [hsplit, L.map_add, map_sum, map_sum]
    simp only [L.map_smul, smul_eq_mul, z, w, mul_comm]
  refine ⟨w, z, hw_nonneg, hz_nonneg, fun x₀ => ?_⟩
  have hu0 : ((Pi.single x₀ (1 : ℝ), (0 : X → ℝ)) : E) ∈ Δ := by
    refine ⟨fun x => by by_cases hx : x = x₀ <;> simp [hx],
      fun _ => le_rfl, by simp⟩
  have hv0 : (((0 : X → ℝ), Pi.single x₀ (1 : ℝ)) : E) ∈ Δ := by
    refine ⟨fun _ => le_rfl,
      fun x => by by_cases hx : x = x₀ <;> simp [hx], by simp⟩
  have hLu := lt_trans (hr1 _ ⟨_, hu0, rfl⟩) hr1_neg
  have hLv := lt_trans (hr1 _ ⟨_, hv0, rfl⟩) hr1_neg
  have hΦu : Φ (Pi.single x₀ (1 : ℝ), 0) = (fun y => c * A y x₀, fun y => -A y x₀) := by
    ext1
    · ext y; dsimp [Φ]; simp [Pi.single_apply]
    · ext y; dsimp [Φ]; simp [Pi.single_apply]
  have hΦv : Φ (0, Pi.single x₀ (1 : ℝ)) = (fun y => -B y x₀, fun y => c * B y x₀) := by
    ext1
    · ext y; dsimp [Φ]; simp [Pi.single_apply]
    · ext y; dsimp [Φ]; simp [Pi.single_apply]
  rw [hΦu, hL_eval] at hLu
  rw [hΦv, hL_eval] at hLv
  have h1 : c * ∑ y, z y * A y x₀ < ∑ y, w y * A y x₀ := by
    have hs1 : ∑ y, z y * (c * A y x₀) = c * ∑ y, z y * A y x₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    have hs2 : ∑ y, w y * (-A y x₀) = -∑ y, w y * A y x₀ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
    linarith [hLu]
  have h2 : c * ∑ y, w y * B y x₀ < ∑ y, z y * B y x₀ := by
    have hs1 : ∑ y, z y * (-B y x₀) = -∑ y, z y * B y x₀ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
    have hs2 : ∑ y, w y * (c * B y x₀) = c * ∑ y, w y * B y x₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    linarith [hLv]
  linarith

/-! ## Section 3: Conjunction Converse (*SICOMP* '13, Theorem 3.17) -/

private lemma totalDegree_C_mul_le_self {ι : Type*} (a : ℝ) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.C a * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

private lemma totalDegree_X_le_one {ι : Type*} (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι ℝ).totalDegree ≤ 1 := by
  simp [MvPolynomial.totalDegree_X]

/-- Total degree bound under `MvPolynomial.eval₂ C f`: if every `f v` has `totalDegree ≤ 1`,
then `(eval₂ C f φ).totalDegree ≤ φ.totalDegree`. -/
theorem totalDegree_eval₂_le_of_le_one {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ v, (f v).totalDegree ≤ 1) (φ : MvPolynomial σ ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C f φ).totalDegree ≤ φ.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun m hm => ?_
  refine (totalDegree_C_mul_le_self _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  calc
    (∏ v ∈ m.support, f v ^ m v).totalDegree
      ≤ ∑ v ∈ m.support, (f v ^ m v).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ m.support, m v * (f v).totalDegree := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hpow := MvPolynomial.totalDegree_pow (f v) (m v)
        simpa [nsmul_eq_mul] using hpow
    _ ≤ ∑ v ∈ m.support, m v := by
        refine Finset.sum_le_sum fun v _ => ?_
        simpa using Nat.mul_le_mul_left (m v) (hf v)
    _ = m.sum fun _ e => e := rfl

/-- Partial evaluation of `φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ` at a right vector `y₀ : ι₂ → ℝ`. -/
noncomputable def partialLeft {ι₁ ι₂ : Type*} (φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ) (y₀ : ι₂ → ℝ) :
    MvPolynomial ι₁ ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y₀ j))) φ

/-- Partial evaluation `partialLeft` agrees with full evaluation at `Sum.elim x y₀`. -/
@[simp] theorem eval_partialLeft {ι₁ ι₂ : Type*} (φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ) (x : ι₁ → ℝ)
    (y₀ : ι₂ → ℝ) :
    MvPolynomial.eval x (partialLeft φ y₀) = MvPolynomial.eval (Sum.elim x y₀) φ := by
  rw [partialLeft, MvPolynomial.eval_eval₂]
  have hid : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
    ext r; simp
  rw [hid]
  congr 1
  funext v
  cases v <;> simp

/-- `partialLeft` preserves the total degree upper bound. -/
theorem totalDegree_partialLeft_le {ι₁ ι₂ : Type*} (φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ) (y₀ : ι₂ → ℝ) :
    (partialLeft φ y₀).totalDegree ≤ φ.totalDegree := by
  refine totalDegree_eval₂_le_of_le_one _ (fun v => ?_) φ
  cases v
  · exact totalDegree_X_le_one _
  · simp

/-- Partial evaluation of `φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ` at a left vector `x₀ : ι₁ → ℝ`. -/
noncomputable def partialRight {ι₁ ι₂ : Type*} (x₀ : ι₁ → ℝ) (φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ) :
    MvPolynomial ι₂ ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun i => MvPolynomial.C (x₀ i)) MvPolynomial.X) φ

/-- Partial evaluation `partialRight` agrees with full evaluation at `Sum.elim x₀ y`. -/
@[simp] theorem eval_partialRight {ι₁ ι₂ : Type*} (x₀ : ι₁ → ℝ) (φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ)
    (y : ι₂ → ℝ) :
    MvPolynomial.eval y (partialRight x₀ φ) = MvPolynomial.eval (Sum.elim x₀ y) φ := by
  rw [partialRight, MvPolynomial.eval_eval₂]
  have hid : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id ℝ := by
    ext r; simp
  rw [hid]
  congr 1
  funext v
  cases v <;> simp

/-- `partialRight` preserves the total degree upper bound. -/
theorem totalDegree_partialRight_le {ι₁ ι₂ : Type*} (x₀ : ι₁ → ℝ) (φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ) :
    (partialRight x₀ φ).totalDegree ≤ φ.totalDegree := by
  refine totalDegree_eval₂_le_of_le_one _ (fun v => ?_) φ
  cases v
  · simp
  · exact totalDegree_X_le_one _

/-- Polynomial coordinate negation `p(-x)`. -/
noncomputable def negMvPoly {ι : Type*} (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i => -MvPolynomial.X i) p

/-- Evaluation of `negMvPoly p` at `x` equals evaluation of `p` at `-x`. -/
@[simp] theorem eval_negMvPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (negMvPoly p) = MvPolynomial.eval (-x) p := by
  rw [negMvPoly, MvPolynomial.eval_eval₂]
  have hid : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
    ext r; simp
  rw [hid]
  congr 1
  funext i; simp

/-- `negMvPoly` preserves the total degree upper bound. -/
theorem totalDegree_negMvPoly_le {ι : Type*} (p : MvPolynomial ι ℝ) :
    (negMvPoly p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_eval₂_le_of_le_one _ (fun i => ?_) p
  rw [MvPolynomial.totalDegree_neg]
  exact totalDegree_X_le_one _

/-- Any finite-domain function of threshold degree `≤ d` satisfies `R^+(f, d) < 1`. -/
theorem ratPosApproxErr_lt_one_of_threshold {ι X : Type*} [Fintype X] [Nonempty X]
    {emb : X → (ι → ℝ)} {f : X → Bool} {d : ℕ}
    (hthr : HasMvThresholdDegLe emb f d) :
    ratPosApproxErr emb f d < 1 := by
  rcases hthr with ⟨p, hp_deg, hp_sgn⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x => |MvPolynomial.eval (emb x) p|)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x => |MvPolynomial.eval (emb x) p|)
  have hm_pos : 0 < m := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun x => |MvPolynomial.eval (emb x) p|)
    dsimp only [m]
    rw [hx₀]
    have hpos : 0 < sgn (f x₀) * MvPolynomial.eval (emb x₀) p := hp_sgn x₀
    by_contra hle
    push Not at hle
    have hzero : MvPolynomial.eval (emb x₀) p = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hM_ge : ∀ x : X, |MvPolynomial.eval (emb x) p| ≤ M :=
    fun x => Finset.le_sup' (fun y => |MvPolynomial.eval (emb y) p|) (Finset.mem_univ x)
  have hm_le : ∀ x : X, m ≤ |MvPolynomial.eval (emb x) p| :=
    fun x => Finset.inf'_le (fun y => |MvPolynomial.eval (emb y) p|) (Finset.mem_univ x)
  obtain ⟨x_any⟩ := (inferInstance : Nonempty X)
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (le_trans (hm_le x_any) (hM_ge x_any))
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have happrox : IsRatApproxAt emb f d (1 - m / M) := by
    refine ⟨p, MvPolynomial.C M, hp_deg, by simp, fun _ => by simpa using hM_pos, fun x => ?_⟩
    simp only [MvPolynomial.eval_C]
    have hsgn : sgn (f x) * (MvPolynomial.eval (emb x) p / M) =
        |MvPolynomial.eval (emb x) p| / M := by
      have hpos : 0 < sgn (f x) * MvPolynomial.eval (emb x) p := hp_sgn x
      have habs : sgn (f x) * MvPolynomial.eval (emb x) p = |MvPolynomial.eval (emb x) p| := by
        rw [← abs_of_pos hpos, abs_mul, abs_sgn, one_mul]
      rw [← mul_div_assoc, habs]
    have herr_eq : |sgn (f x) - MvPolynomial.eval (emb x) p / M| =
        1 - |MvPolynomial.eval (emb x) p| / M := by
      have h1 : |sgn (f x) - MvPolynomial.eval (emb x) p / M| =
          |1 - sgn (f x) * (MvPolynomial.eval (emb x) p / M)| := by
        have hid : sgn (f x) - MvPolynomial.eval (emb x) p / M =
            sgn (f x) * (1 - sgn (f x) * (MvPolynomial.eval (emb x) p / M)) := by
          have hs2 : sgn (f x) * sgn (f x) = 1 := sgn_mul_self (f x)
          calc
            sgn (f x) - MvPolynomial.eval (emb x) p / M
              = sgn (f x) * 1 - (sgn (f x) * sgn (f x)) * (MvPolynomial.eval (emb x) p / M) := by
                  rw [hs2, mul_one, one_mul]
            _ = sgn (f x) * (1 - sgn (f x) * (MvPolynomial.eval (emb x) p / M)) := by ring
        rw [hid, abs_mul, abs_sgn, one_mul]
      rw [h1, hsgn, abs_of_nonneg]
      have hdiv_le : |MvPolynomial.eval (emb x) p| / M ≤ 1 :=
        (div_le_one hM_pos).mpr (hM_ge x)
      linarith
    rw [herr_eq]
    have hdiv_ge : m / M ≤ |MvPolynomial.eval (emb x) p| / M :=
      div_le_div_of_nonneg_right (hm_le x) (le_of_lt hM_pos)
    linarith
  have hnonneg : 0 ≤ 1 - m / M := nonneg_of_isRatApproxAt happrox
  have hle : ratPosApproxErr emb f d ≤ 1 - m / M :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨hnonneg, happrox⟩
  have hmM_pos : 0 < m / M := div_pos hm_pos hM_pos
  linarith

/-- Negation invariance `eval₂ C (fun i => -X i) (negMvPoly p) = p`. -/
@[simp] theorem negMvPoly_negMvPoly {ι : Type*} (p : MvPolynomial ι ℝ) :
    negMvPoly (negMvPoly p) = p := by
  apply MvPolynomial.induction_on p
  · intro a; simp [negMvPoly]
  · intro p q hp hq
    dsimp only [negMvPoly] at hp hq ⊢
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
  · intro p i hp
    dsimp only [negMvPoly] at hp ⊢
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_neg,
      MvPolynomial.eval₂_X, hp]
    ring

/-- **Odd-Factor Conjunction Converse (*SICOMP* '13, Theorem 3.16):**
If `f` is odd under `negX` (`emb₁ (negX x) = -emb₁ x`, `f (negX x) = !(f x)`), neither `f` nor
`g` is identically `false`, and `deg_±(f ∧ g) ≤ d`, then `R^+(f, 2d) + R^+(g, d) < 1`. -/
theorem odd_conjunction_ratPosApproxErr_lt_one {ι₁ ι₂ X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {emb₁ : X → (ι₁ → ℝ)} {emb₂ : Y → (ι₂ → ℝ)} {f : X → Bool} {g : Y → Bool}
    (negX : X → X) (hnegE : ∀ x, emb₁ (negX x) = -emb₁ x) (hnegF : ∀ x, f (negX x) = !(f x))
    (hx₀ : ∃ x₀, f x₀ = true) (hy₀ : ∃ y₀, g y₀ = true) {d : ℕ}
    (hthr : HasMvThresholdDegLe (prodEmb emb₁ emb₂) (conjBool f g) d) :
    ratPosApproxErr emb₁ f (2 * d) + ratPosApproxErr emb₂ g d < 1 := by
  classical
  rcases hx₀ with ⟨x₀, hx₀_true⟩
  rcases hy₀ with ⟨y₀, hy₀_true⟩
  rcases hthr with ⟨φ, hφ_deg, hφ_sgn⟩
  have hf_thr : HasMvThresholdDegLe emb₁ f d := by
    refine ⟨partialLeft φ (emb₂ y₀), (totalDegree_partialLeft_le φ _).trans hφ_deg, fun x => ?_⟩
    rw [eval_partialLeft]
    simpa [conjBool, prodEmb, hy₀_true] using hφ_sgn (x, y₀)
  have hg_thr : HasMvThresholdDegLe emb₂ g d := by
    refine ⟨partialRight (emb₁ x₀) φ, (totalDegree_partialRight_le _ φ).trans hφ_deg, fun y => ?_⟩
    rw [eval_partialRight]
    simpa [conjBool, prodEmb, hx₀_true] using hφ_sgn (x₀, y)
  have hf_lt1 : ratPosApproxErr emb₁ f d < 1 := ratPosApproxErr_lt_one_of_threshold hf_thr
  have hg_lt1 : ratPosApproxErr emb₂ g d < 1 := ratPosApproxErr_lt_one_of_threshold hg_thr
  by_cases hg0 : ratPosApproxErr emb₂ g d = 0
  · have hmono : ratPosApproxErr emb₁ f (2 * d) ≤ ratPosApproxErr emb₁ f d :=
      ratPosApproxErr_mono_deg emb₁ f (by omega)
    linarith
  have hε_pos : 0 < ratPosApproxErr emb₂ g d :=
    lt_of_le_of_ne (ratPosApproxErr_bounds emb₂ g d).1 (Ne.symm hg0)
  set ε := ratPosApproxErr emb₂ g d
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hg_lt1
  set c2 : ℝ := (2 + ε) / (2 * (1 - ε))
  have hc2_gt1 : 1 < c2 := by
    dsimp only [c2]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  set c : ℝ := Real.sqrt c2
  have hc_sq : c ^ 2 = c2 := Real.sq_sqrt (by linarith)
  have hc_gt1 : 1 < c := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hc2_gt1
  have hc_ge1 : 1 ≤ c := le_of_lt hc_gt1
  have hc_pos : 0 < c := by linarith
  let XMinus := { x : X // f x = true }
  have : Nonempty XMinus := ⟨⟨x₀, hx₀_true⟩⟩
  let A : Y → XMinus → ℝ := fun y x => MvPolynomial.eval (prodEmb emb₁ emb₂ (negX x.1, y)) φ
  let B : Y → XMinus → ℝ := fun y x => sgn (g y) * MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ
  have hA_pos : ∀ y x, 0 < A y x := by
    intro y x
    have hfx : f (negX x.1) = false := by rw [hnegF x.1, x.2]; rfl
    have hc : conjBool f g (negX x.1, y) = false := by simp [conjBool, hfx]
    have hs := hφ_sgn (negX x.1, y)
    simpa [hc, sgn, A] using hs
  have hB_y₀_pos : ∀ x : XMinus, 0 < B y₀ x := by
    intro x
    have hc : conjBool f g (x.1, y₀) = true := by simp [conjBool, x.2, hy₀_true]
    have hs := hφ_sgn (x.1, y₀)
    simpa [B, hy₀_true, hc, sgn] using hs
  have hno : ∀ u v : XMinus → ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      (∀ y, (1 / c) * (∑ x, A y x * u x) ≤ ∑ x, B y x * v x ∧
            ∑ x, B y x * v x ≤ c * (∑ x, A y x * u x)) →
      u = 0 ∧ v = 0 := by
    intro u v hu hv hineq
    by_cases hu0 : u = 0
    · refine ⟨hu0, ?_⟩
      ext x
      have hsum_le : ∑ x' : XMinus, B y₀ x' * v x' ≤ 0 := by
        have h1 := (hineq y₀).2
        rw [hu0] at h1
        simpa using h1
      have hterm_nn : ∀ x' : XMinus, 0 ≤ B y₀ x' * v x' :=
        fun x' => mul_nonneg (le_of_lt (hB_y₀_pos x')) (hv x')
      have hterm_zero : B y₀ x * v x = 0 := by
        have hle := Finset.single_le_sum (fun x' _ => hterm_nn x') (Finset.mem_univ x)
        exact le_antisymm (le_trans hle hsum_le) (hterm_nn x)
      exact (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (hB_y₀_pos x))
    · exfalso
      have hex_u : ∃ x₁ : XMinus, 0 < u x₁ := by
        by_contra h
        push Not at h
        apply hu0; ext x; exact le_antisymm (h x) (hu x)
      obtain ⟨x₁, hx₁_pos⟩ := hex_u
      let P : MvPolynomial ι₂ ℝ := ∑ x : XMinus, MvPolynomial.C (v x) * partialRight (emb₁ x.1) φ
      let Q : MvPolynomial ι₂ ℝ :=
        ∑ x : XMinus, MvPolynomial.C (u x) * partialRight (emb₁ (negX x.1)) φ
      have hPdeg : P.totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
        exact (totalDegree_C_mul_le_self _ _).trans
          ((totalDegree_partialRight_le _ φ).trans hφ_deg)
      have hQdeg : Q.totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
        exact (totalDegree_C_mul_le_self _ _).trans
          ((totalDegree_partialRight_le _ φ).trans hφ_deg)
      have hQeval : ∀ y, MvPolynomial.eval (emb₂ y) Q = ∑ x : XMinus, A y x * u x := by
        intro y
        simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, eval_partialRight]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [A, prodEmb]; ring
      have hPeval : ∀ y, sgn (g y) * MvPolynomial.eval (emb₂ y) P = ∑ x : XMinus, B y x * v x := by
        intro y
        simp only [P, map_sum, map_mul, MvPolynomial.eval_C, eval_partialRight, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [B, prodEmb]; ring
      have hQpos : ∀ y, 0 < MvPolynomial.eval (emb₂ y) Q := by
        intro y
        rw [hQeval y]
        have hnn : ∀ x : XMinus, 0 ≤ A y x * u x := fun x => mul_nonneg (le_of_lt (hA_pos y x)) (hu x)
        have hpos1 : 0 < A y x₁ * u x₁ := mul_pos (hA_pos y x₁) hx₁_pos
        exact lt_of_lt_of_le hpos1 (Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ x₁))
      let err := (c ^ 2 - 1) / (c ^ 2 + 1)
      have herr_nonneg : 0 ≤ err := by
        dsimp only [err]
        exact div_nonneg (by rw [hc_sq]; linarith) (by positivity)
      have hrat : IsRatApproxAt emb₂ g d err := by
        refine ⟨MvPolynomial.C (2 * c / (c ^ 2 + 1)) * P, Q,
          (totalDegree_C_mul_le_self _ _).trans hPdeg, hQdeg, hQpos, fun y => ?_⟩
        simp only [map_mul, MvPolynomial.eval_C]
        have hq := hQpos y
        have hlow : (1 / c) * MvPolynomial.eval (emb₂ y) Q ≤
            sgn (g y) * MvPolynomial.eval (emb₂ y) P := by
          rw [hQeval y, hPeval y]; exact (hineq y).1
        have hhi : sgn (g y) * MvPolynomial.eval (emb₂ y) P ≤
            c * MvPolynomial.eval (emb₂ y) Q := by
          rw [hQeval y, hPeval y]; exact (hineq y).2
        have h1 : |sgn (g y) - 2 * c / (c ^ 2 + 1) * MvPolynomial.eval (emb₂ y) P /
            MvPolynomial.eval (emb₂ y) Q| =
            |1 - 2 * c / (c ^ 2 + 1) * (sgn (g y) * MvPolynomial.eval (emb₂ y) P) /
            MvPolynomial.eval (emb₂ y) Q| := by
          have hs2 : sgn (g y) * sgn (g y) = 1 := sgn_mul_self (g y)
          have hid : sgn (g y) - 2 * c / (c ^ 2 + 1) * MvPolynomial.eval (emb₂ y) P /
              MvPolynomial.eval (emb₂ y) Q =
              sgn (g y) * (1 - 2 * c / (c ^ 2 + 1) * (sgn (g y) * MvPolynomial.eval (emb₂ y) P) /
                MvPolynomial.eval (emb₂ y) Q) := by
            calc
              sgn (g y) - 2 * c / (c ^ 2 + 1) * MvPolynomial.eval (emb₂ y) P /
                  MvPolynomial.eval (emb₂ y) Q
                = sgn (g y) * 1 - (sgn (g y) * sgn (g y)) *
                    (2 * c / (c ^ 2 + 1) * MvPolynomial.eval (emb₂ y) P /
                    MvPolynomial.eval (emb₂ y) Q) := by rw [hs2, mul_one, one_mul]
              _ = sgn (g y) * (1 - 2 * c / (c ^ 2 + 1) *
                    (sgn (g y) * MvPolynomial.eval (emb₂ y) P) / MvPolynomial.eval (emb₂ y) Q) := by
                  ring
          rw [hid, abs_mul, abs_sgn, one_mul]
        rw [h1, abs_le]
        have hdenom : 0 < c ^ 2 + 1 := by positivity
        have hbound_lo : -err ≤ 1 - 2 * c / (c ^ 2 + 1) *
            (sgn (g y) * MvPolynomial.eval (emb₂ y) P) / MvPolynomial.eval (emb₂ y) Q := by
          have hmul : 2 * c / (c ^ 2 + 1) * (sgn (g y) * MvPolynomial.eval (emb₂ y) P) ≤
              2 * c / (c ^ 2 + 1) * (c * MvPolynomial.eval (emb₂ y) Q) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
          have hdiv : 2 * c / (c ^ 2 + 1) * (sgn (g y) * MvPolynomial.eval (emb₂ y) P) /
              MvPolynomial.eval (emb₂ y) Q ≤ 2 * c ^ 2 / (c ^ 2 + 1) := by
            rw [div_le_iff₀ hq]
            linarith [hmul, show 2 * c / (c ^ 2 + 1) * (c * MvPolynomial.eval (emb₂ y) Q) =
              2 * c ^ 2 / (c ^ 2 + 1) * MvPolynomial.eval (emb₂ y) Q by ring]
          have heq : 1 - 2 * c ^ 2 / (c ^ 2 + 1) = -err := by
            dsimp only [err]; field_simp; ring
          linarith
        have hbound_hi : 1 - 2 * c / (c ^ 2 + 1) *
            (sgn (g y) * MvPolynomial.eval (emb₂ y) P) / MvPolynomial.eval (emb₂ y) Q ≤ err := by
          have hmul : 2 * c / (c ^ 2 + 1) * ((1 / c) * MvPolynomial.eval (emb₂ y) Q) ≤
              2 * c / (c ^ 2 + 1) * (sgn (g y) * MvPolynomial.eval (emb₂ y) P) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
          have hdiv : 2 / (c ^ 2 + 1) ≤ 2 * c / (c ^ 2 + 1) *
              (sgn (g y) * MvPolynomial.eval (emb₂ y) P) / MvPolynomial.eval (emb₂ y) Q := by
            rw [le_div_iff₀ hq]
            have hsimp : 2 * c / (c ^ 2 + 1) * ((1 / c) * MvPolynomial.eval (emb₂ y) Q) =
                2 / (c ^ 2 + 1) * MvPolynomial.eval (emb₂ y) Q := by field_simp
            linarith [hmul, hsimp]
          have heq : 1 - 2 / (c ^ 2 + 1) = err := by
            dsimp only [err]; field_simp; ring
          linarith
        exact ⟨hbound_lo, hbound_hi⟩
      have hε_le : ε ≤ err := csInf_le ⟨0, fun _ h => h.1⟩ ⟨herr_nonneg, hrat⟩
      have herr_lt : err < ε := by
        dsimp only [err]
        rw [hc_sq]
        dsimp only [c2]
        have hden : 0 < (2 + ε) / (2 * (1 - ε)) + 1 := by positivity
        have heq_err : ((2 + ε) / (2 * (1 - ε)) - 1) / ((2 + ε) / (2 * (1 - ε)) + 1) =
            3 * ε / (4 - ε) := by
          field_simp [show (2 : ℝ) * (1 - ε) ≠ 0 by linarith, show (4 : ℝ) - ε ≠ 0 by linarith]
          ring
        rw [heq_err, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
  obtain ⟨w, z, hw_nn, hz_nn, hgame⟩ := zeroSumGame_dual_witness A B hc_ge1 hno
  let φP (y : Y) : MvPolynomial ι₁ ℝ := partialLeft φ (emb₂ y)
  let φN (y : Y) : MvPolynomial ι₁ ℝ := negMvPoly (φP y)
  let α : MvPolynomial ι₁ ℝ :=
    ∑ y ∈ Finset.univ.filter (fun y : Y => g y = true),
      (MvPolynomial.C (w y) * φN y - MvPolynomial.C (z y) * φP y)
  let β : MvPolynomial ι₁ ℝ :=
    ∑ y ∈ Finset.univ.filter (fun y : Y => g y = false),
      (MvPolynomial.C (w y) * φN y + MvPolynomial.C (z y) * φP y)
  have hαdeg : α.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun y _ => ?_)
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_C_mul_le_self _ _).trans
        ((totalDegree_negMvPoly_le _).trans ((totalDegree_partialLeft_le _ _).trans hφ_deg))
    · exact (totalDegree_C_mul_le_self _ _).trans
        ((totalDegree_partialLeft_le _ _).trans hφ_deg)
  have hβdeg : β.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun y _ => ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_C_mul_le_self _ _).trans
        ((totalDegree_negMvPoly_le _).trans ((totalDegree_partialLeft_le _ _).trans hφ_deg))
    · exact (totalDegree_C_mul_le_self _ _).trans
        ((totalDegree_partialLeft_le _ _).trans hφ_deg)
  let γ : MvPolynomial ι₁ ℝ := (α + β) ^ 2
  let γNeg : MvPolynomial ι₁ ℝ := negMvPoly γ
  have hγdeg : γ.totalDegree ≤ 2 * d := by
    dsimp only [γ]
    have hpow := MvPolynomial.totalDegree_pow (α + β) 2
    have hsum : (α + β).totalDegree ≤ d := (MvPolynomial.totalDegree_add _ _).trans (max_le hαdeg hβdeg)
    omega
  have hγNegdeg : γNeg.totalDegree ≤ 2 * d := (totalDegree_negMvPoly_le γ).trans hγdeg
  have hsign_props : ∀ x : XMinus,
      0 ≤ MvPolynomial.eval (emb₁ x.1) α ∧
      0 ≤ MvPolynomial.eval (emb₁ x.1) β ∧
      MvPolynomial.eval (-emb₁ x.1) α ≤ 0 ∧
      0 ≤ MvPolynomial.eval (-emb₁ x.1) β ∧
      c * (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) <
        MvPolynomial.eval (emb₁ x.1) α + MvPolynomial.eval (emb₁ x.1) β := by
    intro x
    have hφP_neg : ∀ y, MvPolynomial.eval (-emb₁ x.1) (φP y) = A y x := by
      intro y; simp [φP, A, prodEmb, hnegE x.1]
    have hφP_pos : ∀ y, MvPolynomial.eval (emb₁ x.1) (φP y) =
        MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ := fun y => by
      simp [φP, prodEmb]
    have hφN_pos : ∀ y, MvPolynomial.eval (emb₁ x.1) (φN y) = A y x := fun y => by
      simp [φN, hφP_neg]
    have hφN_neg : ∀ y, MvPolynomial.eval (-emb₁ x.1) (φN y) =
        MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ := fun y => by
      simp [φN, φP, prodEmb]
    have hneg_lt : ∀ y, g y = true → MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ < 0 := by
      intro y hy
      have hc : conjBool f g (x.1, y) = true := by simp [conjBool, x.2, hy]
      have hs := hφ_sgn (x.1, y)
      simp only [hc, sgn, ↓reduceIte] at hs
      linarith
    have hpos_gt : ∀ y, g y = false → 0 < MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ := by
      intro y hy
      have hc : conjBool f g (x.1, y) = false := by simp [conjBool, x.2, hy]
      have hs := hφ_sgn (x.1, y)
      simp only [hc, sgn, Bool.false_eq_true, ↓reduceIte] at hs
      linarith
    have hαpos : 0 ≤ MvPolynomial.eval (emb₁ x.1) α := by
      simp only [α, map_sum, map_sub, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_nonneg fun y hy => ?_
      have hgt : g y = true := (Finset.mem_filter.mp hy).2
      rw [hφN_pos, hφP_pos]
      have h1 := mul_nonneg (hw_nn y) (le_of_lt (hA_pos y x))
      have h2 := mul_nonneg (hz_nn y) (le_of_lt (neg_pos.mpr (hneg_lt y hgt)))
      linarith
    have hβpos : 0 ≤ MvPolynomial.eval (emb₁ x.1) β := by
      simp only [β, map_sum, map_add, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_nonneg fun y hy => ?_
      have hgf : g y = false := (Finset.mem_filter.mp hy).2
      rw [hφN_pos, hφP_pos]
      exact add_nonneg (mul_nonneg (hw_nn y) (le_of_lt (hA_pos y x)))
        (mul_nonneg (hz_nn y) (le_of_lt (hpos_gt y hgf)))
    have hαneg : MvPolynomial.eval (-emb₁ x.1) α ≤ 0 := by
      simp only [α, map_sum, map_sub, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_nonpos fun y hy => ?_
      have hgt : g y = true := (Finset.mem_filter.mp hy).2
      rw [hφN_neg, hφP_neg]
      have h1 := mul_nonneg (hw_nn y) (le_of_lt (neg_pos.mpr (hneg_lt y hgt)))
      have h2 := mul_nonneg (hz_nn y) (le_of_lt (hA_pos y x))
      linarith
    have hβneg : 0 ≤ MvPolynomial.eval (-emb₁ x.1) β := by
      simp only [β, map_sum, map_add, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_nonneg fun y hy => ?_
      have hgf : g y = false := (Finset.mem_filter.mp hy).2
      rw [hφN_neg, hφP_neg]
      exact add_nonneg (mul_nonneg (hw_nn y) (le_of_lt (hpos_gt y hgf)))
        (mul_nonneg (hz_nn y) (le_of_lt (hA_pos y x)))
    have hlhs : MvPolynomial.eval (emb₁ x.1) α + MvPolynomial.eval (emb₁ x.1) β =
        ∑ y, w y * A y x + ∑ y, z y * B y x := by
      simp only [α, β, map_sum, map_add, map_sub, map_mul, MvPolynomial.eval_C, hφN_pos, hφP_pos]
      have hid1 : ∑ y ∈ Finset.univ.filter (fun y : Y => g y = true),
            (w y * A y x - z y * MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ) =
          ∑ y ∈ Finset.univ.filter (fun y : Y => g y = true), (w y * A y x + z y * B y x) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hgt : g y = true := (Finset.mem_filter.mp hy).2
        simp [B, hgt, sgn]; ring
      have hid2 : ∑ y ∈ Finset.univ.filter (fun y : Y => g y = false),
            (w y * A y x + z y * MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ) =
          ∑ y ∈ Finset.univ.filter (fun y : Y => g y = false), (w y * A y x + z y * B y x) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hgf : g y = false := (Finset.mem_filter.mp hy).2
        simp [B, hgf, sgn]
      have hnot : Finset.univ.filter (fun y : Y => ¬ g y = true) =
          Finset.univ.filter (fun y : Y => g y = false) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hid1, hid2, ← hnot,
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Y) (fun y => g y = true),
        Finset.sum_add_distrib]
    have hrhs : -MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β =
        ∑ y, z y * A y x + ∑ y, w y * B y x := by
      simp only [α, β, map_sum, map_add, map_sub, map_mul, MvPolynomial.eval_C, hφN_neg, hφP_neg]
      rw [← Finset.sum_neg_distrib]
      have hid1 : ∑ y ∈ Finset.univ.filter (fun y : Y => g y = true),
            -(w y * MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ - z y * A y x) =
          ∑ y ∈ Finset.univ.filter (fun y : Y => g y = true), (z y * A y x + w y * B y x) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hgt : g y = true := (Finset.mem_filter.mp hy).2
        simp [B, hgt, sgn]; ring
      have hid2 : ∑ y ∈ Finset.univ.filter (fun y : Y => g y = false),
            (w y * MvPolynomial.eval (prodEmb emb₁ emb₂ (x.1, y)) φ + z y * A y x) =
          ∑ y ∈ Finset.univ.filter (fun y : Y => g y = false), (z y * A y x + w y * B y x) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hgf : g y = false := (Finset.mem_filter.mp hy).2
        simp [B, hgf, sgn]; ring
      have hnot : Finset.univ.filter (fun y : Y => ¬ g y = true) =
          Finset.univ.filter (fun y : Y => g y = false) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hid1, hid2, ← hnot,
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Y) (fun y => g y = true),
        Finset.sum_add_distrib]
    rw [hlhs, hrhs]
    exact ⟨hαpos, hβpos, hαneg, hβneg, hgame x⟩
  have hγ_ratio : ∀ x : XMinus,
      0 ≤ MvPolynomial.eval (emb₁ x.1) γNeg ∧
      c ^ 2 * MvPolynomial.eval (emb₁ x.1) γNeg < MvPolynomial.eval (emb₁ x.1) γ := by
    intro x
    obtain ⟨hαpos, hβpos, hαneg, hβneg, hgt⟩ := hsign_props x
    have hγNeg_eq : MvPolynomial.eval (emb₁ x.1) γNeg =
        (MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2 := by
      simp [γNeg, γ]
    have hγ_eq : MvPolynomial.eval (emb₁ x.1) γ =
        (MvPolynomial.eval (emb₁ x.1) α + MvPolynomial.eval (emb₁ x.1) β) ^ 2 := by
      simp [γ]
    refine ⟨by rw [hγNeg_eq]; exact sq_nonneg _, ?_⟩
    rw [hγNeg_eq, hγ_eq]
    have hrhs_nn : 0 ≤ c * (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) :=
      mul_nonneg (le_of_lt hc_pos) (by linarith)
    have hsq1 : (c * (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β)) ^ 2 <
        (MvPolynomial.eval (emb₁ x.1) α + MvPolynomial.eval (emb₁ x.1) β) ^ 2 := by
      nlinarith
    have hsq2 : (MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2 ≤
        (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2 := by
      have h4 : (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2 -
          (MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2 =
          4 * (-MvPolynomial.eval (-emb₁ x.1) α) * MvPolynomial.eval (-emb₁ x.1) β := by ring
      have hprod_nn : 0 ≤ 4 * (-MvPolynomial.eval (-emb₁ x.1) α) * MvPolynomial.eval (-emb₁ x.1) β :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hβneg
      linarith
    calc
      c ^ 2 * (MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2
        ≤ c ^ 2 * (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq2 (sq_nonneg c)
      _ = (c * (-MvPolynomial.eval (-emb₁ x.1) α + MvPolynomial.eval (-emb₁ x.1) β)) ^ 2 := by ring
      _ < (MvPolynomial.eval (emb₁ x.1) α + MvPolynomial.eval (emb₁ x.1) β) ^ 2 := hsq1
  let Pf : MvPolynomial ι₁ ℝ := MvPolynomial.C ((c ^ 2 + 1) / c ^ 2) * (γNeg - γ)
  let Qf : MvPolynomial ι₁ ℝ := γNeg + γ
  have hf_approx : IsRatApproxAt emb₁ f (2 * d) (1 / c ^ 2) := by
    refine ⟨Pf, Qf, (totalDegree_C_mul_le_self _ _).trans
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hγNegdeg hγdeg)),
      (MvPolynomial.totalDegree_add _ _).trans (max_le hγNegdeg hγdeg), ?_, ?_⟩
    · intro x
      by_cases hx : f x = true
      · obtain ⟨hneg_nn, hgt⟩ := hγ_ratio ⟨x, hx⟩
        have hpos_γ : 0 < MvPolynomial.eval (emb₁ x) γ := by nlinarith [sq_pos_of_pos hc_pos]
        simp only [Qf, map_add]; linarith
      · have hfx : f (negX x) = true := by
          have hfalse : f x = false := Bool.eq_false_iff.mpr hx
          simp [hnegF x, hfalse]
        obtain ⟨hneg_nn, hgt⟩ := hγ_ratio ⟨negX x, hfx⟩
        have hpos_γ : 0 < MvPolynomial.eval (emb₁ (negX x)) γ := by nlinarith [sq_pos_of_pos hc_pos]
        have heq_Q : MvPolynomial.eval (emb₁ x) Qf = MvPolynomial.eval (emb₁ (negX x)) Qf := by
          simp only [Qf, map_add, γNeg, eval_negMvPoly, hnegE x, neg_neg]; ring
        rw [heq_Q]
        simp only [Qf, map_add]; linarith
    · intro x
      have hcore : ∀ y : XMinus,
          |(-1 : ℝ) - MvPolynomial.eval (emb₁ y.1) Pf / MvPolynomial.eval (emb₁ y.1) Qf| ≤
            1 / c ^ 2 := by
        intro y
        obtain ⟨hneg_nn, hgt⟩ := hγ_ratio y
        have hpos_γ : 0 < MvPolynomial.eval (emb₁ y.1) γ := by nlinarith [sq_pos_of_pos hc_pos]
        have hpos_Q : 0 < MvPolynomial.eval (emb₁ y.1) γNeg + MvPolynomial.eval (emb₁ y.1) γ := by
          linarith
        simp only [Pf, Qf, map_add, map_sub, map_mul, MvPolynomial.eval_C]
        rw [abs_le]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
        constructor
        · have hdiv1 : ((c ^ 2 + 1) / c ^ 2 * (MvPolynomial.eval (emb₁ y.1) γNeg -
              MvPolynomial.eval (emb₁ y.1) γ)) /
              (MvPolynomial.eval (emb₁ y.1) γNeg + MvPolynomial.eval (emb₁ y.1) γ) ≤
              -1 + 1 / c ^ 2 := by
            rw [div_le_iff₀ hpos_Q]
            have h2 : (-1 + 1 / c ^ 2) * (MvPolynomial.eval (emb₁ y.1) γNeg +
                MvPolynomial.eval (emb₁ y.1) γ) =
                ((1 - c ^ 2) * MvPolynomial.eval (emb₁ y.1) γNeg +
                  (1 - c ^ 2) * MvPolynomial.eval (emb₁ y.1) γ) / c ^ 2 := by
              field_simp; ring
            have h1 : (c ^ 2 + 1) / c ^ 2 * (MvPolynomial.eval (emb₁ y.1) γNeg -
                MvPolynomial.eval (emb₁ y.1) γ) =
                ((c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γNeg -
                  (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γ) / c ^ 2 := by ring
            have hle_num : (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γNeg -
                (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γ ≤
                (1 - c ^ 2) * MvPolynomial.eval (emb₁ y.1) γNeg +
                  (1 - c ^ 2) * MvPolynomial.eval (emb₁ y.1) γ := by
              nlinarith
            linarith [div_le_div_of_nonneg_right hle_num (le_of_lt hc2_pos)]
          linarith [hdiv1]
        · have hdiv2 : -1 - 1 / c ^ 2 ≤
              ((c ^ 2 + 1) / c ^ 2 * (MvPolynomial.eval (emb₁ y.1) γNeg -
                MvPolynomial.eval (emb₁ y.1) γ)) /
              (MvPolynomial.eval (emb₁ y.1) γNeg + MvPolynomial.eval (emb₁ y.1) γ) := by
            rw [le_div_iff₀ hpos_Q]
            have h1 : (c ^ 2 + 1) / c ^ 2 * (MvPolynomial.eval (emb₁ y.1) γNeg -
                MvPolynomial.eval (emb₁ y.1) γ) =
                ((c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γNeg -
                  (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γ) / c ^ 2 := by ring
            have h2 : (-1 - 1 / c ^ 2) * (MvPolynomial.eval (emb₁ y.1) γNeg +
                MvPolynomial.eval (emb₁ y.1) γ) =
                (-(c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γNeg -
                  (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γ) / c ^ 2 := by
              field_simp; ring
            have hle_num : -(c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γNeg -
                (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γ ≤
                (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γNeg -
                  (c ^ 2 + 1) * MvPolynomial.eval (emb₁ y.1) γ := by
              nlinarith
            linarith [div_le_div_of_nonneg_right hle_num (le_of_lt hc2_pos)]
          linarith [hdiv2]
      by_cases hx : f x = true
      · simpa [hx, sgn] using hcore ⟨x, hx⟩
      · have hfx_f : f x = false := Bool.eq_false_iff.mpr hx
        have hfx : f (negX x) = true := by simp [hnegF x, hfx_f]
        have heq_Q : MvPolynomial.eval (emb₁ x) Qf = MvPolynomial.eval (emb₁ (negX x)) Qf := by
          simp only [Qf, map_add, γNeg, eval_negMvPoly, hnegE x, neg_neg]; ring
        have heq_P : MvPolynomial.eval (emb₁ x) Pf = -MvPolynomial.eval (emb₁ (negX x)) Pf := by
          simp only [Pf, map_mul, map_sub, MvPolynomial.eval_C, γNeg, eval_negMvPoly, hnegE x,
            neg_neg]
          ring
        simp only [hfx_f, sgn, Bool.false_eq_true, ↓reduceIte, heq_P, heq_Q, neg_div]
        have hid : |(1 : ℝ) - -(MvPolynomial.eval (emb₁ (negX x)) Pf /
            MvPolynomial.eval (emb₁ (negX x)) Qf)| =
            |(-1 : ℝ) - MvPolynomial.eval (emb₁ (negX x)) Pf /
            MvPolynomial.eval (emb₁ (negX x)) Qf| := by
          rw [← abs_neg]
          congr 1; ring
        rw [hid]
        exact hcore ⟨negX x, hfx⟩
  have hf_le : ratPosApproxErr emb₁ f (2 * d) ≤ 1 / c ^ 2 :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨by positivity, hf_approx⟩
  have h1c2 : 1 / c ^ 2 < 1 - ε := by
    rw [hc_sq]
    dsimp only [c2]
    have hdiv : 1 / ((2 + ε) / (2 * (1 - ε))) = 2 * (1 - ε) / (2 + ε) := by field_simp
    rw [hdiv, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **General Conjunction Rational-Approximation Converse (*SICOMP* '13, Theorem 3.17):**
For any finite nontrivial functions `f` and `g` (each taking `true`, i.e., `-1`, at least once), if
`deg_±(f ∧ g) ≤ d`, then `R^+(f, 4d) + R^+(g, 2d) < 1`. -/
theorem conjunction_ratPosApproxErr_lt_one {ι₁ ι₂ X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {emb₁ : X → (ι₁ → ℝ)} {emb₂ : Y → (ι₂ → ℝ)} {f : X → Bool} {g : Y → Bool}
    (hx₀ : ∃ x₀, f x₀ = true) (hy₀ : ∃ y₀, g y₀ = true) {d : ℕ}
    (hthr : HasMvThresholdDegLe (prodEmb emb₁ emb₂) (conjBool f g) d) :
    ratPosApproxErr emb₁ f (4 * d) + ratPosApproxErr emb₂ g (2 * d) < 1 := by
  classical
  rcases hx₀ with ⟨x₀, hx₀_true⟩
  rcases hy₀ with ⟨y₀, hy₀_true⟩
  rcases hthr with ⟨φ, hφ_deg, hφ_sgn⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hdeg0 : φ.totalDegree = 0 := Nat.eq_zero_of_le_zero hφ_deg
    have hC : φ = MvPolynomial.C (φ.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    set r : ℝ := φ.coeff 0
    rw [hC] at hφ_sgn
    have hr_neg : r < 0 := by
      have h0 := hφ_sgn (x₀, y₀)
      simp only [conjBool, hx₀_true, hy₀_true, Bool.and_self, sgn, MvPolynomial.eval_C,
        ↓reduceIte] at h0
      linarith
    have hf_true : ∀ x, f x = true := by
      intro x
      have hx := hφ_sgn (x, y₀)
      simp only [conjBool, hy₀_true, Bool.and_true, MvPolynomial.eval_C] at hx
      by_contra h
      have hff : f x = false := Bool.eq_false_iff.mpr h
      simp only [hff, sgn, Bool.false_eq_true, ↓reduceIte] at hx
      linarith
    have hg_true : ∀ y, g y = true := by
      intro y
      have hy := hφ_sgn (x₀, y)
      simp only [conjBool, hx₀_true, Bool.true_and, MvPolynomial.eval_C] at hy
      by_contra h
      have hgf : g y = false := Bool.eq_false_iff.mpr h
      simp only [hgf, sgn, Bool.false_eq_true, ↓reduceIte] at hy
      linarith
    rw [ratPosApproxErr_const_true emb₁ f hf_true 0, ratPosApproxErr_const_true emb₂ g hg_true 0]
    norm_num
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let emb' : X × Bool → ((ι₁ ⊕ Unit) → ℝ) := fun xb =>
      Sum.elim (if xb.2 then -emb₁ xb.1 else emb₁ xb.1) (fun _ => if xb.2 then (-1 : ℝ) else 1)
    let f' : X × Bool → Bool := fun xb => xor (f xb.1) xb.2
    let negX : X × Bool → X × Bool := fun xb => (xb.1, !xb.2)
    have hnegE : ∀ xb, emb' (negX xb) = -emb' xb := by
      intro ⟨x, b⟩
      funext v
      cases v with
      | inl i => cases b <;> simp [emb', negX]
      | inr u => cases b <;> simp [emb', negX]
    have hnegF : ∀ xb, f' (negX xb) = !(f' xb) := by
      intro ⟨x, b⟩
      cases hfx : f x <;> cases b <;> simp [f', negX, hfx]
    let liftPos : MvPolynomial (ι₁ ⊕ ι₂) ℝ → MvPolynomial ((ι₁ ⊕ Unit) ⊕ ι₂) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun i => MvPolynomial.X (Sum.inl (Sum.inl i)))
          (fun j => MvPolynomial.X (Sum.inr j)))
    let liftNeg : MvPolynomial (ι₁ ⊕ ι₂) ℝ → MvPolynomial ((ι₁ ⊕ Unit) ⊕ ι₂) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun i => -MvPolynomial.X (Sum.inl (Sum.inl i)))
          (fun j => MvPolynomial.X (Sum.inr j)))
    let liftRight (q : MvPolynomial ι₂ ℝ) : MvPolynomial ((ι₁ ⊕ Unit) ⊕ ι₂) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C (fun j => MvPolynomial.X (Sum.inr j)) q
    let bVar : MvPolynomial ((ι₁ ⊕ Unit) ⊕ ι₂) ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
    have hPosDeg : (liftPos φ).totalDegree ≤ d := by
      refine (totalDegree_eval₂_le_of_le_one _ (fun v => ?_) φ).trans hφ_deg
      cases v <;> exact totalDegree_X_le_one _
    have hNegDeg : (liftNeg φ).totalDegree ≤ d := by
      refine (totalDegree_eval₂_le_of_le_one _ (fun v => ?_) φ).trans hφ_deg
      cases v
      · rw [Sum.elim_inl, MvPolynomial.totalDegree_neg]; exact totalDegree_X_le_one _
      · exact totalDegree_X_le_one _
    have hRightDeg : (liftRight (partialRight (emb₁ x₀) φ)).totalDegree ≤ d := by
      refine (totalDegree_eval₂_le_of_le_one _ (fun _ => totalDegree_X_le_one _) _).trans ?_
      exact (totalDegree_partialRight_le _ φ).trans hφ_deg
    have hPosEvalGen : ∀ x : X, ∀ b : Bool, ∀ y : Y,
        MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y)) (liftPos φ) =
          MvPolynomial.eval (Sum.elim (if b then -emb₁ x else emb₁ x) (emb₂ y)) φ := by
      intro x b y
      dsimp only [liftPos]
      rw [MvPolynomial.eval_eval₂]
      have hid : (MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y))).comp MvPolynomial.C =
          RingHom.id ℝ := by ext r; simp
      rw [hid]; congr 1; funext s; cases s <;> simp [prodEmb, emb']
    have hNegEvalGen : ∀ x : X, ∀ b : Bool, ∀ y : Y,
        MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y)) (liftNeg φ) =
          MvPolynomial.eval (Sum.elim (if b then emb₁ x else -emb₁ x) (emb₂ y)) φ := by
      intro x b y
      dsimp only [liftNeg]
      rw [MvPolynomial.eval_eval₂]
      have hid : (MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y))).comp MvPolynomial.C =
          RingHom.id ℝ := by ext r; simp
      rw [hid]; congr 1; funext s; cases s with
      | inl i => cases b <;> simp [prodEmb, emb']
      | inr j => simp [prodEmb, emb']
    have hRightEvalGen : ∀ x : X, ∀ b : Bool, ∀ y : Y,
        MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y))
          (liftRight (partialRight (emb₁ x₀) φ)) =
          MvPolynomial.eval (prodEmb emb₁ emb₂ (x₀, y)) φ := by
      intro x b y
      dsimp only [liftRight]
      rw [MvPolynomial.eval_eval₂]
      have hid : (MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y))).comp MvPolynomial.C =
          RingHom.id ℝ := by ext r; simp
      have heq : (fun s => MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y))
          (MvPolynomial.X (Sum.inr s))) = emb₂ y := by
        funext s; simp [prodEmb]
      have hpr : MvPolynomial.eval
          (fun s => MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y))
            (MvPolynomial.X (Sum.inr s))) (partialRight (emb₁ x₀) φ) =
          MvPolynomial.eval (prodEmb emb₁ emb₂ (x₀, y)) φ := by
        rw [heq, eval_partialRight]
        rfl
      rw [hid]
      exact hpr
    let m_pos : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun xy : X × Y => |MvPolynomial.eval (prodEmb emb₁ emb₂ xy) φ|)
    let M_neg : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun xy : X × Y => |MvPolynomial.eval (prodEmb emb₁ emb₂ (xy.1, xy.2)) φ| +
        |MvPolynomial.eval (Sum.elim (-emb₁ xy.1) (emb₂ xy.2)) φ|)
    have hm_pos_gt : 0 < m_pos := by
      obtain ⟨xy₀, _, hxy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun xy : X × Y => |MvPolynomial.eval (prodEmb emb₁ emb₂ xy) φ|)
      dsimp only [m_pos]
      rw [hxy₀]
      have hs := hφ_sgn xy₀
      by_contra hle; push Not at hle
      have hzero : MvPolynomial.eval (prodEmb emb₁ emb₂ xy₀) φ = 0 :=
        abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      rw [hzero, mul_zero] at hs
      exact lt_irrefl 0 hs
    have hM_neg_nn : 0 ≤ M_neg := by
      obtain ⟨xy₀⟩ := (inferInstance : Nonempty (X × Y))
      exact le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.le_sup' (fun xy : X × Y =>
          |MvPolynomial.eval (prodEmb emb₁ emb₂ (xy.1, xy.2)) φ| +
            |MvPolynomial.eval (Sum.elim (-emb₁ xy.1) (emb₂ xy.2)) φ|) (Finset.mem_univ xy₀))
    let K : ℝ := 1 + M_neg * (M_neg + 1) / m_pos
    have hK_pos : 0 < K := by positivity
    let φ' : MvPolynomial ((ι₁ ⊕ Unit) ⊕ ι₂) ℝ :=
      MvPolynomial.C K * (1 + bVar) * liftPos φ +
        liftNeg φ * liftRight (partialRight (emb₁ x₀) φ)
    have hφ'_deg : φ'.totalDegree ≤ 2 * d := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C K * (1 + bVar)).totalDegree ≤ 1 := by
          refine (totalDegree_C_mul_le_self _ _).trans ?_
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
          exact totalDegree_X_le_one _
        have := Nat.add_le_add h1 hPosDeg
        omega
      · exact ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hNegDeg hRightDeg)).trans
          (by omega)
    have hφ'_sgn : ∀ p : (X × Bool) × Y,
        0 < sgn (conjBool f' g p) * MvPolynomial.eval (prodEmb emb' emb₂ p) φ' := by
      intro ⟨⟨x, b⟩, y⟩
      have hpos_val := hPosEvalGen x b y
      have hneg_val := hNegEvalGen x b y
      have hright_val := hRightEvalGen x b y
      have hb_val : MvPolynomial.eval (prodEmb emb' emb₂ ((x, b), y)) bVar =
          if b then (-1 : ℝ) else 1 := by
        simp [bVar, prodEmb, emb']
      have hM_bound : |MvPolynomial.eval (Sum.elim (-emb₁ x) (emb₂ y)) φ *
          MvPolynomial.eval (prodEmb emb₁ emb₂ (x₀, y)) φ| ≤ M_neg * M_neg := by
        rw [abs_mul]
        have h1 : |MvPolynomial.eval (Sum.elim (-emb₁ x) (emb₂ y)) φ| ≤ M_neg := by
          have hle := Finset.le_sup' (fun xy : X × Y =>
            |MvPolynomial.eval (prodEmb emb₁ emb₂ (xy.1, xy.2)) φ| +
              |MvPolynomial.eval (Sum.elim (-emb₁ xy.1) (emb₂ xy.2)) φ|) (Finset.mem_univ (x, y))
          linarith [abs_nonneg (MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ)]
        have h2 : |MvPolynomial.eval (prodEmb emb₁ emb₂ (x₀, y)) φ| ≤ M_neg := by
          have hle := Finset.le_sup' (fun xy : X × Y =>
            |MvPolynomial.eval (prodEmb emb₁ emb₂ (xy.1, xy.2)) φ| +
              |MvPolynomial.eval (Sum.elim (-emb₁ xy.1) (emb₂ xy.2)) φ|) (Finset.mem_univ (x₀, y))
          linarith [abs_nonneg (MvPolynomial.eval (Sum.elim (-emb₁ x₀) (emb₂ y)) φ)]
        exact mul_le_mul h1 h2 (abs_nonneg _) hM_neg_nn
      cases b
      · simp only [φ', map_add, map_mul, map_one, MvPolynomial.eval_C, hpos_val, hneg_val,
          hright_val, hb_val, Bool.false_eq_true, ↓reduceIte]
        have hf' : f' (x, false) = f x := by simp [f']
        have hc : conjBool f' g ((x, false), y) = conjBool f g (x, y) := by simp [conjBool, hf']
        rw [hc]
        have hs := hφ_sgn (x, y)
        have hm_le : m_pos ≤ |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| :=
          Finset.inf'_le (fun xy : X × Y => |MvPolynomial.eval (prodEmb emb₁ emb₂ xy) φ|)
            (Finset.mem_univ (x, y))
        have hmain_pos : |MvPolynomial.eval (Sum.elim (-emb₁ x) (emb₂ y)) φ *
            MvPolynomial.eval (prodEmb emb₁ emb₂ (x₀, y)) φ| <
            2 * K * |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| := by
          have h1 : 2 * K * |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| ≥
              2 * K * m_pos := by nlinarith
          have h2 : 2 * K * m_pos = 2 * m_pos + 2 * M_neg * (M_neg + 1) := by
            dsimp only [K]; field_simp
          have h3 : M_neg * M_neg < 2 * m_pos + 2 * M_neg * (M_neg + 1) := by nlinarith
          linarith
        have hterm1 : sgn (conjBool f g (x, y)) * (K * (1 + 1) * MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ) =
            2 * K * |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| := by
          have hpos_sgn : sgn (conjBool f g (x, y)) * MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ =
              |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| :=
            (abs_of_pos hs).symm.trans (by rw [abs_mul, abs_sgn, one_mul])
          calc
            sgn (conjBool f g (x, y)) * (K * (1 + 1) * MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ)
              = 2 * K * (sgn (conjBool f g (x, y)) * MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ) := by ring
            _ = 2 * K * |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| := by rw [hpos_sgn]
        have hterm2_le : |sgn (conjBool f g (x, y)) * (MvPolynomial.eval (Sum.elim (-emb₁ x) (emb₂ y)) φ *
            MvPolynomial.eval (prodEmb emb₁ emb₂ (x₀, y)) φ)| ≤ M_neg * M_neg := by
          rw [abs_mul, abs_sgn, one_mul]
          exact hM_bound
        have hneg_lt := (abs_le.mp hterm2_le).1
        have hprod_xy : prodEmb emb₁ emb₂ (x, y) = Sum.elim (emb₁ x) (emb₂ y) := rfl
        rw [← hprod_xy, mul_add, hterm1]
        have h1 : 2 * m_pos + 2 * M_neg * (M_neg + 1) ≤
            2 * K * |MvPolynomial.eval (prodEmb emb₁ emb₂ (x, y)) φ| := by
          have := mul_le_mul_of_nonneg_left hm_le (by positivity : 0 ≤ 2 * K)
          have hid : 2 * K * m_pos = 2 * m_pos + 2 * M_neg * (M_neg + 1) := by
            dsimp only [K]; field_simp
          linarith
        nlinarith
      · simp only [φ', map_add, map_mul, map_one, MvPolynomial.eval_C, hpos_val, hneg_val,
          hright_val, hb_val, ↓reduceIte]
        have hzero : K * (1 + (-1 : ℝ)) * MvPolynomial.eval (Sum.elim (-emb₁ x) (emb₂ y)) φ = 0 := by
          ring
        rw [hzero, zero_add]
        have hprod_xy : prodEmb emb₁ emb₂ (x, y) = Sum.elim (emb₁ x) (emb₂ y) := rfl
        rw [← hprod_xy]
        have hs_x := hφ_sgn (x, y)
        have hs_0 := hφ_sgn (x₀, y)
        cases hg : g y
        · have hc0 : conjBool f g (x₀, y) = false := by simp [conjBool, hg]
          have hc1 : conjBool f g (x, y) = false := by simp [conjBool, hg]
          have hc2 : conjBool f' g ((x, true), y) = false := by simp [conjBool, hg]
          simp only [hc2, sgn, Bool.false_eq_true, ↓reduceIte]
          simp only [hc0, sgn, Bool.false_eq_true, ↓reduceIte] at hs_0
          simp only [hc1, sgn, Bool.false_eq_true, ↓reduceIte] at hs_x
          nlinarith
        · have hc0 : conjBool f g (x₀, y) = true := by simp [conjBool, hx₀_true, hg]
          simp only [hc0, sgn, ↓reduceIte] at hs_0
          cases hf : f x
          · have hc1 : conjBool f g (x, y) = false := by simp [conjBool, hf]
            have hc2 : conjBool f' g ((x, true), y) = true := by simp [conjBool, f', hf, hg]
            simp only [hc2, sgn, ↓reduceIte]
            simp only [hc1, sgn, Bool.false_eq_true, ↓reduceIte] at hs_x
            nlinarith
          · have hc1 : conjBool f g (x, y) = true := by simp [conjBool, hf, hg]
            have hc2 : conjBool f' g ((x, true), y) = false := by simp [conjBool, f', hf, hg]
            simp only [hc2, sgn, Bool.false_eq_true, ↓reduceIte]
            simp only [hc1, sgn, ↓reduceIte] at hs_x
            nlinarith
    have hx₀' : ∃ xb : X × Bool, f' xb = true := ⟨(x₀, false), by simp [f', hx₀_true]⟩
    have hodd_bound := odd_conjunction_ratPosApproxErr_lt_one negX hnegE hnegF hx₀' ⟨y₀, hy₀_true⟩
      ⟨φ', hφ'_deg, hφ'_sgn⟩
    have hpull : ratPosApproxErr emb₁ f (4 * d) ≤ ratPosApproxErr emb' f' (2 * (2 * d)) := by
      have hne : ({ ε : ℝ | 0 ≤ ε ∧ IsRatApproxAt emb' f' (2 * (2 * d)) ε }).Nonempty :=
        ⟨1, by norm_num, isRatApproxAt_one emb' f' (2 * (2 * d))⟩
      refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
      intro ε ⟨h0, p', q', hp', hq', hpos', herr'⟩
      let restrict : MvPolynomial (ι₁ ⊕ Unit) ℝ → MvPolynomial ι₁ ℝ :=
        MvPolynomial.eval₂ MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ => 1))
      have hres_deg : ∀ r : MvPolynomial (ι₁ ⊕ Unit) ℝ, (restrict r).totalDegree ≤ r.totalDegree := by
        intro r
        refine totalDegree_eval₂_le_of_le_one _ (fun v => ?_) r
        cases v
        · exact totalDegree_X_le_one _
        · simp
      have hres_eval : ∀ r : MvPolynomial (ι₁ ⊕ Unit) ℝ, ∀ x : X,
          MvPolynomial.eval (emb₁ x) (restrict r) = MvPolynomial.eval (emb' (x, false)) r := by
        intro r x
        dsimp only [restrict]
        rw [MvPolynomial.eval_eval₂]
        have hid : (MvPolynomial.eval (emb₁ x)).comp MvPolynomial.C = RingHom.id ℝ := by
          ext t; simp
        rw [hid]; congr 1; funext v; cases v <;> simp [emb']
      refine ⟨h0, restrict p', restrict q', (hres_deg p').trans (by omega),
        (hres_deg q').trans (by omega), fun x => ?_, fun x => ?_⟩
      · rw [hres_eval q' x]; exact hpos' (x, false)
      · rw [hres_eval p' x, hres_eval q' x]
        simpa [f'] using herr' (x, false)
    linarith

/-! ## Section 3c: Boolean Cube Embedding and `HasThresholdDegLe` Bridge -/

/-- Canonical `{0, 1}` embedding of `Fin n → Bool` into `Fin n → ℝ`. -/
def cube01Emb {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- Product conjunction on `Fin (n + m) → Bool` obtained by splitting coordinates into `Fin n`
and `Fin m`. -/
def conjCubeBool {n m : ℕ} (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) :
    (Fin (n + m) → Bool) → Bool :=
  fun xy => f (fun i => xy (Fin.castAdd m i)) && g (fun j => xy (Fin.natAdd n j))

/-- A multilinear `{0, 1}` monomial evaluated at `cube01Emb x` equals `∏ i ∈ T, cube01Emb x i`. -/
theorem mlMonomial_eq_prod_cube01Emb {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    mlMonomial T x = ∏ i ∈ T, cube01Emb x i := by
  dsimp only [mlMonomial, cube01Emb]
  split_ifs with h
  · exact (Finset.prod_eq_one fun i hi => by simp [h i hi]).symm
  · push Not at h
    obtain ⟨i₀, hi₀, hxi⟩ := h
    have hf : x i₀ = false := Bool.eq_false_iff.mpr hxi
    exact (Finset.prod_eq_zero hi₀ (by simp [hf])).symm

/-- Exact equivalence between Boolean threshold degree (`SherstovApproxDegreeDualCore`) and
multivariate polynomial threshold degree over `{0, 1}^n` (`HasMvThresholdDegLe cube01Emb`). -/
theorem hasThresholdDegLe_iff_hasMvThresholdDegLe {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    HasThresholdDegLe (sgnFn f) d ↔ HasMvThresholdDegLe cube01Emb f d := by
  classical
  constructor
  · rintro ⟨p, hp_mem, hp_sgn⟩
    obtain ⟨c, hc⟩ := (mem_polySubmodule_iff_mlSum p).mp hp_mem
    let S := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d)
    refine ⟨∑ T ∈ S, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i, ?_, fun x => ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun T hT => ?_)
      refine (totalDegree_C_mul_le_self _ _).trans ?_
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have h1 : ∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ T.card := by
        calc
          ∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
            ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le_one i
          _ = T.card := by simp
      exact h1.trans (Finset.mem_filter.mp hT).2
    · have hev : MvPolynomial.eval (cube01Emb x)
          (∑ T ∈ S, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i) = p x := by
        simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X,
          ← mlMonomial_eq_prod_cube01Emb, hc x, S]
      rw [hev]
      simpa [sgnFn] using hp_sgn x
  · rintro ⟨φ, hφ_deg, hφ_sgn⟩
    let p : (Fin n → Bool) → ℝ := fun x => MvPolynomial.eval (cube01Emb x) φ
    have hp_mem : p ∈ polySubmodule n d := by
      have heq : p = ∑ m ∈ φ.support,
          φ.coeff m • (mlMonomial m.support : (Fin n → Bool) → ℝ) := by
        ext x
        simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mlMonomial_eq_prod_cube01Emb]
        rw [MvPolynomial.eval_eq]
        refine Finset.sum_congr rfl fun m hm => ?_
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
        dsimp only [cube01Emb]
        cases x i <;> simp [hmi]
      rw [heq]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
      refine mlMonomial_mem_polySubmodule ?_
      have hcard : m.support.card ≤ m.sum fun _ e => e := by
        calc
          m.support.card = ∑ _i ∈ m.support, 1 := by simp
          _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
              Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          _ = m.sum fun _ e => e := rfl
      exact hcard.trans ((MvPolynomial.le_totalDegree hm).trans hφ_deg)
    exact ⟨p, hp_mem, fun x => by simpa [p, sgnFn] using hφ_sgn x⟩

/-- Cube-domain version of Theorem 3.17: if `f : Cube n → Bool` and `g : Cube m → Bool` are both
nontrivial (each evaluates to `true` somewhere) and `HasThresholdDegLe (sgnFn (conjCubeBool f g)) d`,
then `ratPosApproxErr cube01Emb f (4 * d) + ratPosApproxErr cube01Emb g (2 * d) < 1`. -/
theorem conjunction_cube_ratPosApproxErr_lt_one {n m d : ℕ}
    {f : (Fin n → Bool) → Bool} {g : (Fin m → Bool) → Bool}
    (hx₀ : ∃ x₀, f x₀ = true) (hy₀ : ∃ y₀, g y₀ = true)
    (hthr : HasThresholdDegLe (sgnFn (conjCubeBool f g)) d) :
    ratPosApproxErr cube01Emb f (4 * d) + ratPosApproxErr cube01Emb g (2 * d) < 1 := by
  have hmv := (hasThresholdDegLe_iff_hasMvThresholdDegLe (conjCubeBool f g)).mp hthr
  rcases hmv with ⟨φ, hφ_deg, hφ_sgn⟩
  let σ : Fin (n + m) → Fin n ⊕ Fin m := finSumFinEquiv.symm
  let φ' : MvPolynomial (Fin n ⊕ Fin m) ℝ := MvPolynomial.rename σ φ
  have hmv' : HasMvThresholdDegLe (prodEmb (ι₁ := Fin n) (ι₂ := Fin m)
      cube01Emb cube01Emb) (conjBool f g) d := by
    refine ⟨φ', (MvPolynomial.totalDegree_rename_le σ φ).trans hφ_deg, fun xy => ?_⟩
    let z : Fin (n + m) → Bool := fun k => Sum.elim xy.1 xy.2 (finSumFinEquiv.symm k)
    have hconj : conjCubeBool f g z = conjBool f g xy := by
      simp only [conjCubeBool, conjBool, z]
      congr 1
      · congr 1; funext i; simp [finSumFinEquiv]
      · congr 1; funext j; simp [finSumFinEquiv]
    have hemb : (fun k : Fin (n + m) => prodEmb cube01Emb cube01Emb xy (σ k)) = cube01Emb z := by
      funext k
      have hsum : ∀ u : Fin n ⊕ Fin m, Sum.elim (cube01Emb xy.1) (cube01Emb xy.2) u =
          if Sum.elim xy.1 xy.2 u = true then (1 : ℝ) else 0 := by
        rintro (i | j) <;> rfl
      exact hsum (finSumFinEquiv.symm k)
    have hev : MvPolynomial.eval (prodEmb cube01Emb cube01Emb xy) φ' =
        MvPolynomial.eval (cube01Emb z) φ := by
      rw [MvPolynomial.eval_rename]
      exact congrArg (fun v => MvPolynomial.eval v φ) hemb
    rw [hev, ← hconj]
    exact hφ_sgn z
  exact conjunction_ratPosApproxErr_lt_one hx₀ hy₀ hmv'

/-! ## Section 4: Univariate Sign Approximation (*SICOMP* '13, Theorem 5.3) -/

/-- Conversion from `MvPolynomial Unit ℝ` to univariate `Polynomial ℝ`. -/
noncomputable def polyOfMv (p : MvPolynomial Unit ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) p

/-- Evaluating `polyOfMv p` at `x` matches `MvPolynomial.eval (fun _ => x) p`. -/
@[simp] theorem eval_polyOfMv (p : MvPolynomial Unit ℝ) (x : ℝ) :
    (polyOfMv p).eval x = MvPolynomial.eval (fun _ => x) p := by
  apply MvPolynomial.induction_on p
  · intro a; simp [polyOfMv]
  · intro p q hp hq
    simp only [polyOfMv] at hp hq ⊢
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  · intro p u hp
    simp only [polyOfMv] at hp ⊢
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, hp]

/-- `polyOfMv p` has univariate degree at most `p.totalDegree`. -/
theorem natDegree_polyOfMv_le (p : MvPolynomial Unit ℝ) :
    (polyOfMv p).natDegree ≤ p.totalDegree := by
  classical
  dsimp only [polyOfMv]
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ u ∈ m.support, (Polynomial.X ^ m u : Polynomial ℝ).natDegree
      = ∑ u ∈ m.support, m u := Finset.sum_congr rfl fun u _ => by simp
    _ = m.sum fun _ e => e := rfl
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

/-- Conversion from univariate `Polynomial ℝ` to `MvPolynomial Unit ℝ`. -/
noncomputable def mvOfPoly (P : Polynomial ℝ) : MvPolynomial Unit ℝ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ()) P

/-- Evaluating `mvOfPoly P` at `fun _ => x` matches `P.eval x`. -/
@[simp] theorem eval_mvOfPoly (P : Polynomial ℝ) (x : ℝ) :
    MvPolynomial.eval (fun _ => x) (mvOfPoly P) = P.eval x := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a; simp [mvOfPoly]
  · intro p q hp hq
    simp only [mvOfPoly] at hp hq ⊢
    rw [Polynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, hp, hq]
  · intro n a _; simp [mvOfPoly]

/-- `mvOfPoly P` has total degree at most `P.natDegree`. -/
theorem totalDegree_mvOfPoly_le (P : Polynomial ℝ) :
    (mvOfPoly P).totalDegree ≤ P.natDegree := by
  classical
  rw [mvOfPoly, Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_C_mul_le_self _ _).trans ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simpa [MvPolynomial.totalDegree_X] using hk_le

/-- Canonical univariate embedding `t ↦ (fun _ : Unit => (t : ℝ))`. -/
def uniEmb (t : ℤ) : Unit → ℝ := fun _ => (t : ℝ)

/-- Evaluating `polyOfMv q` at integer `t` equals `MvPolynomial.eval (uniEmb t) q`. -/
@[simp] theorem eval_polyOfMv_uniEmb (q : MvPolynomial Unit ℝ) (t : ℤ) :
    (polyOfMv q).eval (t : ℝ) = MvPolynomial.eval (uniEmb t) q :=
  eval_polyOfMv q (t : ℝ)

/-- Evaluating `mvOfPoly P` at `uniEmb t` equals `P.eval (t : ℝ)`. -/
@[simp] theorem eval_mvOfPoly_uniEmb (P : Polynomial ℝ) (t : ℤ) :
    MvPolynomial.eval (uniEmb t) (mvOfPoly P) = P.eval (t : ℝ) :=
  eval_mvOfPoly P (t : ℝ)

/-- Boolean sign predicate on nonzero integers: `true` (`-1`) iff `t < 0`. -/
def uniSignBool (t : ℤ) : Bool := decide (t < 0)

/-- Symmetrized finite integer support `S ∪ -S`. -/
def symmSupport (S : Finset ℤ) : Finset ℤ := S ∪ S.image (- ·)

/-- Punctured integer interval `{±1, ..., ±N}`. -/
def intIntervalSupport (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0)

/-- Monotonicity of univariate `ratPosApproxErr` under subset inclusion. -/
theorem ratPosApproxErr_uni_mono_subset {S₁ S₂ : Finset ℤ} [Nonempty S₁] (hsub : S₁ ⊆ S₂) (d : ℕ) :
    ratPosApproxErr (fun t : S₁ => uniEmb t.1) (fun t => uniSignBool t.1) d ≤
      ratPosApproxErr (fun t : S₂ => uniEmb t.1) (fun t => uniSignBool t.1) d := by
  have : Nonempty S₂ := let ⟨x⟩ := (inferInstance : Nonempty S₁); ⟨⟨x.1, hsub x.2⟩⟩
  have hne : ({ ε : ℝ | 0 ≤ ε ∧
      IsRatApproxAt (fun t : S₂ => uniEmb t.1) (fun t => uniSignBool t.1) d ε }).Nonempty :=
    ⟨1, by norm_num, isRatApproxAt_one _ _ d⟩
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
  intro ε ⟨h0, p, q, hp, hq, hpos, herr⟩
  exact ⟨h0, p, q, hp, hq, fun t => hpos ⟨t.1, hsub t.2⟩, fun t => herr ⟨t.1, hsub t.2⟩⟩

/-- **Univariate Dual Criterion (*SICOMP* '13, Theorem 5.2):**
Given `S ⊆ ℤ` nonempty with all elements strictly positive and a dual function `ψ : ℤ → ℝ`
satisfying `ψ(t) > δ |ψ(-t)|` on `S` (`0 < δ ≤ 1`) and `∑_{S ∪ -S} ψ(t) u(t) = 0` for every
univariate polynomial `u` of degree `≤ d`, we have `R^+(S ∪ -S, d) ≥ 2 δ / (1 + δ)`. -/
theorem univariate_ratPosApproxErr_ge_of_dual {S : Finset ℤ} (hSne : S.Nonempty)
    (hSpos : ∀ t ∈ S, (0 : ℤ) < t) {ψ : ℤ → ℝ} {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hunbal : ∀ t ∈ S, δ * |ψ (-t)| < ψ t)
    (horth : ∀ u : Polynomial ℝ, u.natDegree ≤ d →
      ∑ t ∈ symmSupport S, ψ t * u.eval (t : ℝ) = 0) :
    let _ : Nonempty (symmSupport S) := ⟨⟨hSne.choose, Finset.mem_union_left _ hSne.choose_spec⟩⟩
    2 * δ / (1 + δ) ≤
      ratPosApproxErr (fun t : symmSupport S => uniEmb t.1) (fun t => uniSignBool t.1) d := by
  intro _
  refine le_csInf ⟨1, by norm_num, isRatApproxAt_one _ _ d⟩ ?_
  rintro ε ⟨hε0, p, q, hp, hq, hqpos, herr⟩
  by_cases hε1 : 1 ≤ ε
  · have h2 : 2 * δ / (1 + δ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact h2.trans hε1
  · push Not at hε1
    let P := polyOfMv p
    let Q := polyOfMv q
    have hPdeg : P.natDegree ≤ d := (natDegree_polyOfMv_le p).trans hp
    have hQdeg : Q.natDegree ≤ d := (natDegree_polyOfMv_le q).trans hq
    let u : Polynomial ℝ := Q + Q.comp (-Polynomial.X) + P - P.comp (-Polynomial.X)
    have hnegX : (-Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_neg]; simp
    have hu_deg : u.natDegree ≤ d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hPdeg)
        refine (Polynomial.natDegree_add_le _ _).trans (max_le hQdeg ?_)
        exact (Polynomial.natDegree_comp_le).trans (by
          calc
            Q.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree
              ≤ Q.natDegree * 1 := Nat.mul_le_mul_left _ hnegX
            _ = Q.natDegree := mul_one _
            _ ≤ d := hQdeg)
      · exact (Polynomial.natDegree_comp_le).trans (by
          calc
            P.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree
              ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hnegX
            _ = P.natDegree := mul_one _
            _ ≤ d := hPdeg)
    have hsum_zero := horth u hu_deg
    have hdisj : Disjoint S (S.image (- ·)) := by
      rw [Finset.disjoint_left]
      intro t htS htImg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htImg
      have := hSpos (-s) htS
      have := hSpos s hs
      omega
    have hinj : ∀ a ∈ S, ∀ b ∈ S, -a = -b → a = b := fun _ _ _ _ h => neg_inj.mp h
    have hsplit_sum : ∑ t ∈ symmSupport S, ψ t * u.eval (t : ℝ) =
        ∑ t ∈ S, (ψ t * u.eval (t : ℝ) + ψ (-t) * u.eval ((-t : ℤ) : ℝ)) := by
      rw [symmSupport, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    rw [hsplit_sum] at hsum_zero
    have hu_prop : ∀ t ∈ S,
        0 < u.eval (t : ℝ) ∧
        (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ)) ≤ u.eval (t : ℝ) ∧
        |u.eval ((-t : ℤ) : ℝ)| ≤ ε * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ)) := by
      intro t htS
      have ht_pos : 0 < t := hSpos t htS
      have ht_mem : t ∈ symmSupport S := Finset.mem_union_left _ htS
      have hmt_mem : -t ∈ symmSupport S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ htS)
      have hQ1 : 0 < Q.eval (t : ℝ) := by
        simpa only [Q, eval_polyOfMv_uniEmb] using hqpos ⟨t, ht_mem⟩
      have hQ2 : 0 < Q.eval ((-t : ℤ) : ℝ) := by
        simpa only [Q, eval_polyOfMv_uniEmb] using hqpos ⟨-t, hmt_mem⟩
      have he1 : |1 - P.eval (t : ℝ) / Q.eval (t : ℝ)| ≤ ε := by
        have hs1 : uniSignBool t = false := by
          simp [uniSignBool]; omega
        have hsgn1 : sgn (uniSignBool t) = 1 := by simp [hs1, sgn]
        have hr := herr ⟨t, ht_mem⟩
        rw [hsgn1] at hr
        simpa only [P, Q, eval_polyOfMv_uniEmb] using hr
      have he2 : |(-1 : ℝ) - P.eval ((-t : ℤ) : ℝ) / Q.eval ((-t : ℤ) : ℝ)| ≤ ε := by
        have hs2 : uniSignBool (-t) = true := by
          simp [uniSignBool]; omega
        have hsgn2 : sgn (uniSignBool (-t)) = -1 := by simp [hs2, sgn]
        have hr := herr ⟨-t, hmt_mem⟩
        rw [hsgn2] at hr
        simpa only [P, Q, eval_polyOfMv_uniEmb] using hr
      have hP1_bounds : (1 - ε) * Q.eval (t : ℝ) ≤ P.eval (t : ℝ) ∧
          P.eval (t : ℝ) ≤ (1 + ε) * Q.eval (t : ℝ) := by
        have h := abs_le.mp he1
        constructor
        · have : 1 - ε ≤ P.eval (t : ℝ) / Q.eval (t : ℝ) := by linarith [h.2]
          exact (le_div_iff₀ hQ1).mp this
        · have : P.eval (t : ℝ) / Q.eval (t : ℝ) ≤ 1 + ε := by linarith [h.1]
          exact (div_le_iff₀ hQ1).mp this
      have hP2_bounds : (-1 - ε) * Q.eval ((-t : ℤ) : ℝ) ≤ P.eval ((-t : ℤ) : ℝ) ∧
          P.eval ((-t : ℤ) : ℝ) ≤ (-1 + ε) * Q.eval ((-t : ℤ) : ℝ) := by
        have h := abs_le.mp he2
        constructor
        · have : -1 - ε ≤ P.eval ((-t : ℤ) : ℝ) / Q.eval ((-t : ℤ) : ℝ) := by linarith [h.2]
          exact (le_div_iff₀ hQ2).mp this
        · have : P.eval ((-t : ℤ) : ℝ) / Q.eval ((-t : ℤ) : ℝ) ≤ -1 + ε := by linarith [h.1]
          exact (div_le_iff₀ hQ2).mp this
      have hue1 : u.eval (t : ℝ) = Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ) +
          P.eval (t : ℝ) - P.eval ((-t : ℤ) : ℝ) := by
        simp [u, Polynomial.eval_comp]
      have hue2 : u.eval ((-t : ℤ) : ℝ) = (Q.eval ((-t : ℤ) : ℝ) + P.eval ((-t : ℤ) : ℝ)) +
          (Q.eval (t : ℝ) - P.eval (t : ℝ)) := by
        simp only [u, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, Int.cast_neg, neg_neg]
        ring
      have hlo_u : (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ)) ≤ u.eval (t : ℝ) := by
        nlinarith [hP1_bounds.1, hP2_bounds.2, hue1]
      have hpos_2eQ : 0 < (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ)) :=
        mul_pos (by linarith) (add_pos hQ1 hQ2)
      refine ⟨lt_of_lt_of_le hpos_2eQ hlo_u, hlo_u, ?_⟩
      rw [hue2, abs_le]
      constructor <;> nlinarith [hP1_bounds.1, hP1_bounds.2, hP2_bounds.1, hP2_bounds.2]
    by_cases hε0' : ε = 0
    · subst hε0'
      have hsum_pos : 0 < ∑ t ∈ S, (ψ t * u.eval (t : ℝ) + ψ (-t) * u.eval ((-t : ℤ) : ℝ)) := by
        refine Finset.sum_pos (fun t htS => ?_) hSne
        obtain ⟨hu_pos, _, hu_abs⟩ := hu_prop t htS
        have hu0 : u.eval ((-t : ℤ) : ℝ) = 0 :=
          abs_eq_zero.mp (le_antisymm (by simpa using hu_abs) (abs_nonneg _))
        have hψ_pos : 0 < ψ t :=
          lt_of_le_of_lt (mul_nonneg (le_of_lt hδ0) (abs_nonneg _)) (hunbal t htS)
        rw [hu0, mul_zero, add_zero]
        exact mul_pos hψ_pos hu_pos
      linarith
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε0')
      have hpos_sum : 0 < ∑ t ∈ S, ψ t * u.eval (t : ℝ) := by
        refine Finset.sum_pos (fun t htS => ?_) hSne
        have hψ_pos : 0 < ψ t :=
          lt_of_le_of_lt (mul_nonneg (le_of_lt hδ0) (abs_nonneg _)) (hunbal t htS)
        exact mul_pos hψ_pos (hu_prop t htS).1
      have hmain : δ * (2 - ε) * (∑ t ∈ S, |ψ (-t)| * |u.eval ((-t : ℤ) : ℝ)|) <
          ε * (∑ t ∈ S, ψ t * u.eval (t : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_lt_sum (fun t htS => ?_) ⟨hSne.choose, hSne.choose_spec, ?_⟩
        · obtain ⟨_, hlo, habs⟩ := hu_prop t htS
          have hQ1 : 0 < Q.eval (t : ℝ) := by
            simpa only [Q, eval_polyOfMv_uniEmb] using hqpos ⟨t, Finset.mem_union_left _ htS⟩
          have hQ2 : 0 < Q.eval ((-t : ℤ) : ℝ) := by
            simpa only [Q, eval_polyOfMv_uniEmb] using hqpos ⟨-t, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ htS)⟩
          have hQsum_nn : 0 ≤ Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ) := by linarith
          have hψ_pos : 0 < ψ t :=
            lt_of_le_of_lt (mul_nonneg (le_of_lt hδ0) (abs_nonneg _)) (hunbal t htS)
          have h2e_nn : 0 ≤ 2 - ε := by linarith
          have h1 : δ * (2 - ε) * (|ψ (-t)| * |u.eval ((-t : ℤ) : ℝ)|) ≤
              δ * |ψ (-t)| * (ε * (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ))) := by
            have := mul_le_mul_of_nonneg_left habs
              (mul_nonneg (mul_nonneg hδ0.le h2e_nn) (abs_nonneg (ψ (-t))))
            linarith
          have h2 : δ * |ψ (-t)| * (ε * (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ))) ≤
              ψ t * (ε * (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_of_lt (hunbal t htS))
              (mul_nonneg (mul_nonneg hε0 h2e_nn) hQsum_nn)
          have h3 : ψ t * (ε * (2 - ε) * (Q.eval (t : ℝ) + Q.eval ((-t : ℤ) : ℝ))) ≤
              ε * (ψ t * u.eval (t : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hlo (mul_nonneg hε0 hψ_pos.le)
            linarith
          linarith
        · obtain ⟨_, hlo, habs⟩ := hu_prop hSne.choose hSne.choose_spec
          have hQ1 : 0 < Q.eval (hSne.choose : ℝ) := by
            simpa only [Q, eval_polyOfMv_uniEmb] using
              hqpos ⟨hSne.choose, Finset.mem_union_left _ hSne.choose_spec⟩
          have hQ2 : 0 < Q.eval ((-hSne.choose : ℤ) : ℝ) := by
            simpa only [Q, eval_polyOfMv_uniEmb] using hqpos ⟨-hSne.choose, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hSne.choose_spec)⟩
          have h2e_nn : 0 ≤ 2 - ε := by linarith
          have hQp : 0 < ε * (2 - ε) * (Q.eval (hSne.choose : ℝ) + Q.eval ((-hSne.choose : ℤ) : ℝ)) :=
            mul_pos (mul_pos hε_pos (by linarith)) (add_pos hQ1 hQ2)
          have h1 : δ * (2 - ε) * (|ψ (-hSne.choose)| * |u.eval ((-hSne.choose : ℤ) : ℝ)|) ≤
              δ * |ψ (-hSne.choose)| * (ε * (2 - ε) *
                (Q.eval (hSne.choose : ℝ) + Q.eval ((-hSne.choose : ℤ) : ℝ))) := by
            have := mul_le_mul_of_nonneg_left habs
              (mul_nonneg (mul_nonneg hδ0.le h2e_nn) (abs_nonneg (ψ (-hSne.choose))))
            linarith
          have h2 : δ * |ψ (-hSne.choose)| * (ε * (2 - ε) *
                (Q.eval (hSne.choose : ℝ) + Q.eval ((-hSne.choose : ℤ) : ℝ))) <
              ψ hSne.choose * (ε * (2 - ε) *
                (Q.eval (hSne.choose : ℝ) + Q.eval ((-hSne.choose : ℤ) : ℝ))) :=
            mul_lt_mul_of_pos_right (hunbal _ hSne.choose_spec) hQp
          have h3 : ψ hSne.choose * (ε * (2 - ε) *
                (Q.eval (hSne.choose : ℝ) + Q.eval ((-hSne.choose : ℤ) : ℝ))) ≤
              ε * (ψ hSne.choose * u.eval (hSne.choose : ℝ)) := by
            have hψ_pos : 0 < ψ hSne.choose :=
              lt_of_le_of_lt (mul_nonneg (le_of_lt hδ0) (abs_nonneg _)) (hunbal _ hSne.choose_spec)
            have := mul_le_mul_of_nonneg_left hlo (le_of_lt (mul_pos hε_pos hψ_pos))
            linarith
          linarith
      have hbal : ∑ t ∈ S, ψ t * u.eval (t : ℝ) ≤
          ∑ t ∈ S, |ψ (-t)| * |u.eval ((-t : ℤ) : ℝ)| := by
        rw [Finset.sum_add_distrib] at hsum_zero
        have heq : ∑ t ∈ S, ψ t * u.eval (t : ℝ) =
            ∑ t ∈ S, -(ψ (-t) * u.eval ((-t : ℤ) : ℝ)) := by
          rw [Finset.sum_neg_distrib]; linarith
        rw [heq]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [← abs_mul]
        exact neg_le_abs _
      have hcmp : δ * (2 - ε) * (∑ t ∈ S, ψ t * u.eval (t : ℝ)) <
          ε * (∑ t ∈ S, ψ t * u.eval (t : ℝ)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbal (mul_nonneg hδ0.le (by linarith))) hmain
      have hlt_mul : δ * (2 - ε) < ε := by
        by_contra h
        push Not at h
        have := mul_le_mul_of_nonneg_right h (le_of_lt hpos_sum)
        linarith
      rw [div_le_iff₀ (by linarith)]
      linarith

/-- Elementary real inequality `(a - 1) / (a + 1) > Real.exp (-4 / a)` for all `a ≥ √2`. -/
theorem exp_neg_four_div_lt_ratio {a : ℝ} (ha : Real.sqrt 2 ≤ a) :
    Real.exp (-4 / a) < (a - 1) / (a + 1) := by
  have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have ha1_pos : 0 < a - 1 := by linarith
  have ha_pos : 0 < a := by linarith
  have hrecip : Real.exp (-4 / a) = (Real.exp (4 / a))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hinv_lt : (a + 1) / (a - 1) < Real.exp (4 / a) := by
    by_cases ha2 : a ≤ 2
    · have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        norm_num [Nat.factorial] at hsum
        exact hsum
      have hexp2 : (7 : ℝ) < Real.exp 2 := by
        have h1 : (8 / 3 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hexp1 2
        have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [h1, h2, show (7 : ℝ) < (8 / 3 : ℝ) ^ 2 by norm_num]
      have hexp_ge : Real.exp 2 ≤ Real.exp (4 / a) := by
        rw [Real.exp_le_exp, le_div_iff₀ ha_pos]
        linarith
      have hrat_le : (a + 1) / (a - 1) ≤ (7 : ℝ) := by
        rw [div_le_iff₀ ha1_pos]
        linarith [hsqrt2_gt, ha]
      linarith
    · push Not at ha2
      have hlin : (a + 1) / (a - 1) ≤ 1 + 4 / a := by
        have hid : (a + 1) / (a - 1) = 1 + 2 / (a - 1) := by
          field_simp [ne_of_gt ha1_pos]; ring
        rw [hid, add_le_add_iff_left, div_le_div_iff₀ ha1_pos ha_pos]
        linarith
      have hexp := Real.add_one_lt_exp (show (4 / a : ℝ) ≠ 0 by positivity)
      linarith
  rw [hrecip]
  have hid : (a - 1) / (a + 1) = ((a + 1) / (a - 1))⁻¹ := by
    field_simp [ne_of_gt ha1_pos, show a + 1 ≠ 0 by positivity]
  rw [hid]
  exact inv_lt_inv₀ (by positivity) (by positivity) |>.mpr hinv_lt

/-- Geometric sum bound `∑_{m < M} 1 / Δ^m < 2` for `2 ≤ Δ`. -/
theorem geom_inv_nat_sum_lt_two (M Δ : ℕ) (hΔ : 2 ≤ Δ) :
    ∑ m ∈ Finset.range M, ((Δ : ℝ) ^ m)⁻¹ < 2 := by
  have h2 : ∀ K : ℕ, ∑ m ∈ Finset.range K, ((2 : ℝ) ^ m)⁻¹ = 2 - 2 * ((2 : ℝ) ^ K)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  calc
    ∑ m ∈ Finset.range M, ((Δ : ℝ) ^ m)⁻¹
      ≤ ∑ m ∈ Finset.range M, ((2 : ℝ) ^ m)⁻¹ := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hΔ) m
    _ = 2 - 2 * ((2 : ℝ) ^ M)⁻¹ := h2 M
    _ < 2 := by
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
      linarith

private lemma nat_succ_le_pow {d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) : d + 1 ≤ Δ ^ d := by
  induction hd with
  | refl => simpa using hΔ
  | @step m hm ih =>
    calc
      m + 1 + 1 ≤ 2 * (m + 1) := by omega
      _ ≤ Δ * Δ ^ m := Nat.mul_le_mul hΔ ih
      _ = Δ ^ (m + 1) := by ring

private lemma prod_lt_prod_pos {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hne : s.Nonempty)
    (hf : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a t)
    have hlta : f a < g a := hlt a (Finset.mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | htne
    · simpa using hlta
    · have ih' := ih htne (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      have htpos : 0 < ∏ i ∈ t, f i :=
        Finset.prod_pos fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hga : 0 < g a := hfa.trans hlta
      calc
        f a * ∏ i ∈ t, f i < g a * ∏ i ∈ t, f i := mul_lt_mul_of_pos_right hlta htpos
        _ < g a * ∏ i ∈ t, g i := mul_lt_mul_of_pos_left ih' hga

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hle a (Finset.mem_insert_self a t)))

/-- Geometric node support `S = {1, Δ, ..., Δ^d}` for Theorem 5.3. -/
private def sherstovDualS (d Δ : ℕ) : Finset ℤ :=
  (Finset.range (d + 1)).image (fun j : ℕ => ((Δ ^ j : ℕ) : ℤ))

/-- Complement integers in `[-N, N] \ (S ∪ -S)` forced as explicit roots of `r`. -/
private def sherstovDualKrem (N d Δ : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) N).filter (fun k =>
    k ∉ sherstovDualS d Δ ∧ -k ∉ sherstovDualS d Δ)

-- Explicit Sherstov dual annihilator polynomial with unmerged geometric irrational roots
-- and remainder integer roots.
private noncomputable def sherstovDualR (N d Δ : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ N) *
    (∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C ((Δ : ℝ) ^ i * Real.sqrt Δ))) *
    (∏ k ∈ sherstovDualKrem N d Δ, (Polynomial.X - Polynomial.C (k : ℝ)))

-- Dual measure weight `ψ(t) = (-1)^t binom(2N, N + t) r(t)` supported on `symmSupport S`.
private noncomputable def sherstovDualPsi (N d Δ : ℕ) (t : ℤ) : ℝ :=
  (-1 : ℝ) ^ t * ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + t)) : ℕ) : ℝ) *
    (sherstovDualR N d Δ).eval (t : ℝ)

private lemma sherstovDual_S_props {N d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hN : Δ ^ d ≤ N) :
    (sherstovDualS d Δ).Nonempty ∧
    (∀ t ∈ sherstovDualS d Δ, (0 : ℤ) < t) ∧
    (∀ t ∈ sherstovDualS d Δ, t ≤ (N : ℤ)) ∧
    symmSupport (sherstovDualS d Δ) ⊆ intIntervalSupport N ∧
    Disjoint (sherstovDualKrem N d Δ) (symmSupport (sherstovDualS d Δ)) ∧
    sherstovDualKrem N d Δ ∪ symmSupport (sherstovDualS d Δ) = Finset.Icc (-(N : ℤ)) N ∧
    (sherstovDualKrem N d Δ).card = 2 * N - 2 * d - 1 ∧
    Function.Injective (fun j : ℕ => ((Δ ^ j : ℕ) : ℤ)) := by
  classical
  have hd_le_pow : d + 1 ≤ Δ ^ d := nat_succ_le_pow hd hΔ
  let S := sherstovDualS d Δ
  let K_rem := sherstovDualKrem N d Δ
  have hSne : S.Nonempty :=
    ⟨1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
  have hSpos : ∀ t ∈ S, (0 : ℤ) < t := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact_mod_cast Nat.pow_pos (by omega : 0 < Δ)
  have hSleN : ∀ t ∈ S, t ≤ (N : ℤ) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) hj_le) hN
  have hSsub : symmSupport S ⊆ intIntervalSupport N := by
    intro t ht
    rcases Finset.mem_union.mp ht with htS | htImg
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [hSpos t htS], hSleN t htS⟩,
        ne_of_gt (hSpos t htS)⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htImg
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨neg_le_neg (hSleN s hs), by linarith [hSpos s hs]⟩, by linarith [hSpos s hs]⟩
  have hKrem_disj : Disjoint K_rem (symmSupport S) := by
    rw [Finset.disjoint_left]
    intro k hk hsym
    have hk' := (Finset.mem_filter.mp hk).2
    rcases Finset.mem_union.mp hsym with h | h
    · exact hk'.1 h
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact hk'.2 (by simpa using hs)
  have hS_disj_neg : Disjoint S (S.image (- ·)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht2
    have := hSpos (-s) ht1; have := hSpos s hs; omega
  have hpow_inj : Function.Injective (fun j : ℕ => ((Δ ^ j : ℕ) : ℤ)) := fun a b hab =>
    (Nat.pow_right_injective hΔ) (Int.ofNat.inj hab)
  have hScard : S.card = d + 1 := by
    dsimp only [S, sherstovDualS]
    rw [Finset.card_image_of_injective _ hpow_inj, Finset.card_range]
  have hSymCard : (symmSupport S).card = 2 * (d + 1) := by
    rw [symmSupport, Finset.card_union_of_disjoint hS_disj_neg,
      Finset.card_image_of_injective _ (fun _ _ h => neg_inj.mp h), hScard]
    omega
  have hUnion_eq : K_rem ∪ symmSupport S = Finset.Icc (-(N : ℤ)) N := by
    ext k
    simp only [K_rem, sherstovDualKrem, symmSupport, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨hk, _⟩ | (hk | ⟨s, hs, rfl⟩))
      · exact hk
      · exact ⟨by linarith [hSpos k hk], hSleN k hk⟩
      · exact ⟨neg_le_neg (hSleN s hs), by linarith [hSpos s hs]⟩
    · intro hk
      by_cases h1 : k ∈ S
      · right; left; exact h1
      · by_cases h2 : -k ∈ S
        · right; right; exact ⟨-k, h2, neg_neg k⟩
        · left; exact ⟨hk, h1, h2⟩
  have hIcc_card : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  have hKrem_card : K_rem.card + 2 * (d + 1) = 2 * N + 1 := by
    rw [← hSymCard, ← Finset.card_union_of_disjoint hKrem_disj, hUnion_eq, hIcc_card]
  have hle_N : d + 1 ≤ N := hd_le_pow.trans hN
  have hKrem_le : K_rem.card = 2 * N - 2 * d - 1 := by
    clear hScard hSymCard
    omega
  exact ⟨hSne, hSpos, hSleN, hSsub, hKrem_disj, hUnion_eq, hKrem_le, hpow_inj⟩

private lemma sherstovDual_orth {N d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hN : Δ ^ d ≤ N)
    (u : Polynomial ℝ) (hu_deg : u.natDegree ≤ d) :
    ∑ t ∈ symmSupport (sherstovDualS d Δ), sherstovDualPsi N d Δ t * u.eval (t : ℝ) = 0 := by
  classical
  obtain ⟨_, _, _, _, hKrem_disj, hUnion_eq, hKrem_le, _⟩ := sherstovDual_S_props hd hΔ hN
  have hd_le_pow : d + 1 ≤ Δ ^ d := nat_succ_le_pow hd hΔ
  have hle_N : d + 1 ≤ N := hd_le_pow.trans hN
  have hN_pos : 1 ≤ N := le_trans (Nat.one_le_pow d Δ (by omega)) hN
  let r := sherstovDualR N d Δ
  let K_rem := sherstovDualKrem N d Δ
  have hr_deg : r.natDegree ≤ 2 * N - d - 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C ((-1 : ℝ) ^ N) *
        ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C ((Δ : ℝ) ^ i * Real.sqrt Δ))).natDegree ≤
        d := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm1 : ∀ i ∈ Finset.range d,
          (Polynomial.X - Polynomial.C ((Δ : ℝ) ^ i * Real.sqrt Δ)).natDegree ≤ (1 : ℕ) := by
        intro i _
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le Polynomial.natDegree_X.le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
      simpa using Finset.sum_le_sum hterm1
    have h2 : (∏ k ∈ K_rem, (Polynomial.X - Polynomial.C (k : ℝ))).natDegree ≤ K_rem.card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm2 : ∀ k ∈ K_rem, (Polynomial.X - Polynomial.C (k : ℝ)).natDegree ≤ (1 : ℕ) := by
        intro k _
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le Polynomial.natDegree_X.le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
      simpa using Finset.sum_le_sum hterm2
    have hsum : d + K_rem.card ≤ 2 * N - d - 1 := by
      dsimp only [K_rem] at *; omega
    exact le_trans (Nat.add_le_add h1 h2) hsum
  have hr_zero : ∀ k ∈ K_rem, r.eval (k : ℝ) = 0 := by
    intro k hk
    simp only [r, sherstovDualR, Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod0 : ∏ j ∈ K_rem, (Polynomial.X - Polynomial.C (j : ℝ)).eval (k : ℝ) = 0 :=
      Finset.prod_eq_zero hk (by simp)
    rw [hprod0, mul_zero]
  have hsplit_zero : ∑ k ∈ K_rem, sherstovDualPsi N d Δ k * u.eval (k : ℝ) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      dsimp only [sherstovDualPsi]
      rw [hr_zero k hk, mul_zero, zero_mul]
  have hsum_eq : ∑ t ∈ symmSupport (sherstovDualS d Δ),
      sherstovDualPsi N d Δ t * u.eval (t : ℝ) =
      ∑ t ∈ Finset.Icc (-(N : ℤ)) N, sherstovDualPsi N d Δ t * u.eval (t : ℝ) := by
    rw [← hUnion_eq, Finset.sum_union hKrem_disj, hsplit_zero, zero_add]
  rw [hsum_eq]
  let Q : Polynomial ℝ := (r * u).comp (Polynomial.X - Polynomial.C (N : ℝ))
  have hQdeg : Q.natDegree < 2 * N := by
    have hru : (r * u).natDegree ≤ 2 * N - 1 := (Polynomial.natDegree_mul_le).trans (by omega)
    have hcomp : Q.natDegree ≤ (r * u).natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hX : (Polynomial.X - Polynomial.C (N : ℝ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      calc
        (r * u).natDegree * (Polynomial.X - Polynomial.C (N : ℝ)).natDegree
          ≤ (r * u).natDegree * 1 := Nat.mul_le_mul_left _ hX
        _ = (r * u).natDegree := mul_one _
    omega
  have hfwd0 : ∑ m ∈ Finset.range (2 * N + 1),
      ((-1 : ℤ) ^ (2 * N - m) * ((2 * N).choose m : ℤ)) •
        Q.eval ((0 : ℝ) + m • (1 : ℝ)) = 0 := by
    have h := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) Q.eval (2 * N) 0
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg, Pi.zero_apply] at h
    exact h.symm
  have hbij : ∑ t ∈ Finset.Icc (-(N : ℤ)) N, sherstovDualPsi N d Δ t * u.eval (t : ℝ) =
      (-1 : ℝ) ^ N * ∑ m ∈ Finset.range (2 * N + 1),
        ((-1 : ℤ) ^ (2 * N - m) * ((2 * N).choose m : ℤ)) •
          Q.eval ((0 : ℝ) + m • (1 : ℝ)) := by
    have hIcc_eq : Finset.Icc (-(N : ℤ)) N =
        (Finset.range (2 * N + 1)).image (fun m : ℕ => (m : ℤ) - (N : ℤ)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨Int.toNat (t + N), by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIcc_eq, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have htonat : Int.toNat ((N : ℤ) + ((m : ℤ) - (N : ℤ))) = m := by omega
    have hQval : Q.eval ((0 : ℝ) + m • (1 : ℝ)) =
        r.eval (((m : ℤ) - (N : ℤ) : ℤ) : ℝ) * u.eval (((m : ℤ) - (N : ℤ) : ℤ) : ℝ) := by
      simp [Q, Polynomial.eval_comp]
    have hzsm : (((-1 : ℤ) ^ (2 * N - m) * ((2 * N).choose m : ℤ)) •
        Q.eval ((0 : ℝ) + m • (1 : ℝ))) =
        (-1 : ℝ) ^ (2 * N - m) * ((2 * N).choose m : ℝ) *
          (r.eval (((m : ℤ) - (N : ℤ) : ℤ) : ℝ) * u.eval (((m : ℤ) - (N : ℤ) : ℤ) : ℝ)) := by
      rw [zsmul_eq_mul, hQval]
      push_cast; rfl
    rw [hzsm]
    have hpow_eq : (-1 : ℝ) ^ ((m : ℤ) - (N : ℤ)) = (-1 : ℝ) ^ N * (-1 : ℝ) ^ (2 * N - m) := by
      have h1 : (-1 : ℝ) ^ ((m : ℤ) - (N : ℤ)) * (-1 : ℝ) ^ (N : ℤ) = (-1 : ℝ) ^ (m : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      have hN_sq : (-1 : ℝ) ^ (N : ℤ) * (-1 : ℝ) ^ (N : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num), show (N : ℤ) + N = 2 * N by ring, zpow_mul]
        norm_num
      have h2N : (-1 : ℝ) ^ (m : ℕ) = (-1 : ℝ) ^ (2 * N - m) := by
        have := BRSNewmanRationalSignCore.neg_one_pow_mul_pow_sub (2 * N) m hm_le
        have h2eq : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
        rw [h2eq, one_mul] at this
        exact this.symm
      calc
        (-1 : ℝ) ^ ((m : ℤ) - (N : ℤ))
          = ((-1 : ℝ) ^ ((m : ℤ) - (N : ℤ)) * (-1 : ℝ) ^ (N : ℤ)) * (-1 : ℝ) ^ (N : ℤ) := by
              rw [mul_assoc, hN_sq, mul_one]
        _ = (-1 : ℝ) ^ (m : ℤ) * (-1 : ℝ) ^ (N : ℤ) := by rw [h1]
        _ = (-1 : ℝ) ^ (m : ℕ) * (-1 : ℝ) ^ N := by norm_cast
        _ = (-1 : ℝ) ^ N * (-1 : ℝ) ^ (2 * N - m) := by rw [h2N, mul_comm]
    dsimp only [sherstovDualPsi]
    rw [htonat, hpow_eq]
    ring
  rw [hbij, hfwd0, mul_zero]

private lemma sherstovDual_eval_sign {N d Δ j : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hN : Δ ^ d ≤ N)
    (hj : j ≤ d) :
    0 < (-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) * (sherstovDualR N d Δ).eval (((Δ ^ j : ℕ) : ℤ) : ℝ) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, hpow_inj⟩ := sherstovDual_S_props hd hΔ hN
  let S := sherstovDualS d Δ
  let K_rem := sherstovDualKrem N d Δ
  have hj_mem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hsqrtΔ_gt : 1 < Real.sqrt Δ := by
    rw [Real.lt_sqrt (by norm_num)]
    exact_mod_cast (by omega : 1 < Δ)
  have hP1_pos : ∀ i ∈ Finset.range d, i < j →
      0 < ((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ := by
    intro i _ hij
    rw [sub_pos]
    have hsq : ((Δ : ℝ) ^ i * Real.sqrt Δ) ^ 2 < (((Δ ^ j : ℕ) : ℝ)) ^ 2 := by
      calc
        ((Δ : ℝ) ^ i * Real.sqrt Δ) ^ 2 = (Δ : ℝ) ^ (2 * i + 1) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
          ring
        _ < (Δ : ℝ) ^ (2 * j) := pow_lt_pow_right₀ (by exact_mod_cast hΔ) (by omega)
        _ = (((Δ ^ j : ℕ) : ℝ)) ^ 2 := by
          push_cast; rw [← pow_mul]; congr 1; ring
    nlinarith [Real.sqrt_nonneg (Δ : ℝ), pow_nonneg (by positivity : (0 : ℝ) ≤ Δ) i]
  have hP1_neg : ∀ i ∈ Finset.range d, j ≤ i →
      ((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ < 0 := by
    intro i _ hji
    rw [sub_neg]
    have hle : ((Δ ^ j : ℕ) : ℝ) ≤ (Δ : ℝ) ^ i := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hji
    have hpos : (0 : ℝ) < (Δ : ℝ) ^ i := by positivity
    nlinarith [hsqrtΔ_gt]
  have hK_pos : ∀ k ∈ K_rem, k ≤ ((Δ ^ j : ℕ) : ℤ) →
      0 < (((Δ ^ j : ℕ) : ℝ) - (k : ℝ)) := by
    intro k hk hkle
    have hne : k ≠ ((Δ ^ j : ℕ) : ℤ) := by
      intro heq
      rw [heq] at hk
      exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_image_of_mem _ hj_mem)
    exact_mod_cast sub_pos.mpr (lt_of_le_of_ne hkle hne)
  have hK_neg : ∀ k ∈ K_rem, ((Δ ^ j : ℕ) : ℤ) < k →
      (((Δ ^ j : ℕ) : ℝ) - (k : ℝ)) < 0 := by
    intro k _ hklt
    exact_mod_cast sub_neg.mpr hklt
  have hcount_K : (K_rem.filter (fun k => ((Δ ^ j : ℕ) : ℤ) < k)).card =
      (N - Δ ^ j) - (d - j) := by
    have hIoc : Finset.Ioc ((Δ ^ j : ℕ) : ℤ) N =
        (K_rem.filter (fun k => ((Δ ^ j : ℕ) : ℤ) < k)) ∪
          ((Finset.Ico (j + 1) (d + 1)).image (fun i => ((Δ ^ i : ℕ) : ℤ))) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_Ico, K_rem, sherstovDualKrem, sherstovDualS,
        Finset.mem_range]
      constructor
      · intro ⟨hk1, hk2⟩
        by_cases hkS : ∃ i < d + 1, ((Δ ^ i : ℕ) : ℤ) = k
        · right
          rcases hkS with ⟨i, hi1, rfl⟩
          have hi_gt : j < i := by
            by_contra hle; push Not at hle
            have := Nat.pow_le_pow_right (by omega : 1 ≤ Δ) hle
            omega
          exact ⟨i, ⟨hi_gt, hi1⟩, rfl⟩
        · left
          refine ⟨⟨⟨by linarith [show (0 : ℤ) ≤ ((Δ ^ j : ℕ) : ℤ) from by positivity], hk2⟩,
            hkS, ?_⟩, hk1⟩
          rintro ⟨i, _, hi⟩
          have : (0 : ℤ) < ((Δ ^ i : ℕ) : ℤ) := by positivity
          omega
      · rintro (⟨⟨hk, _⟩, hk1⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
        · exact ⟨hk1, hk.2⟩
        · refine ⟨?_, ?_⟩
          · exact_mod_cast Nat.pow_lt_pow_right hΔ hi1
          · exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ Δ) (by omega : i ≤ d)) hN
    have hdisj_Ioc : Disjoint (K_rem.filter (fun k => ((Δ ^ j : ℕ) : ℤ) < k))
        ((Finset.Ico (j + 1) (d + 1)).image (fun i => ((Δ ^ i : ℕ) : ℤ))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk2
      obtain ⟨_, hi2⟩ := Finset.mem_Ico.mp hi
      exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hk1).1)).2.1
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi2))
    have hcard1 := congrArg Finset.card hIoc
    rw [Finset.card_union_of_disjoint hdisj_Ioc, Int.card_Ioc,
      Finset.card_image_of_injective _ hpow_inj, Nat.card_Ico] at hcard1
    have hIoc_nat : Int.toNat ((N : ℤ) - ((Δ ^ j : ℕ) : ℤ)) = N - Δ ^ j := by omega
    omega
  have hDj_le : Δ ^ j ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hj) hN
  have hgap_le : d - j ≤ N - Δ ^ j := by
    have hinj_sub : (Finset.Ico (j + 1) (d + 1)).card ≤
        (Finset.Ioc ((Δ ^ j : ℕ) : ℤ) N).card := by
      rw [← Finset.card_image_of_injective (Finset.Ico (j + 1) (d + 1)) hpow_inj]
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast Nat.pow_lt_pow_right hΔ hi1,
        by exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by omega : i ≤ d)) hN⟩
    rw [Nat.card_Ico, Int.card_Ioc] at hinj_sub
    omega
  let P1 := ∏ i ∈ Finset.range d, (((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ)
  let P2 := ∏ k ∈ K_rem, (((Δ ^ j : ℕ) : ℝ) - (k : ℝ))
  have hP1_sgn : 0 < (-1 : ℝ) ^ (d - j) * P1 := by
    have hsplit : Finset.range d = Finset.range j ∪ Finset.Ico j d := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j d) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hP1_eq : P1 = (∏ i ∈ Finset.range j, (((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ)) *
        ∏ i ∈ Finset.Ico j d, (((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ) := by
      dsimp only [P1]; rw [hsplit, Finset.prod_union hdisj]
    have hneg_prod : (-1 : ℝ) ^ (d - j) *
        ∏ i ∈ Finset.Ico j d, (((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ) =
        ∏ i ∈ Finset.Ico j d, ((Δ : ℝ) ^ i * Real.sqrt Δ - ((Δ ^ j : ℕ) : ℝ)) := by
      rw [← Nat.card_Ico j d, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [hP1_eq, mul_left_comm, hneg_prod]
    refine mul_pos (Finset.prod_pos fun i hi => hP1_pos i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)) (Finset.mem_range.mp hi))
      (Finset.prod_pos fun i hi => by
        have := hP1_neg i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
          (Finset.mem_Ico.mp hi).1
        linarith)
  have hP2_sgn : 0 < (-1 : ℝ) ^ ((N - Δ ^ j) - (d - j)) * P2 := by
    let K_lo := K_rem.filter (fun k => k ≤ ((Δ ^ j : ℕ) : ℤ))
    let K_hi := K_rem.filter (fun k => ((Δ ^ j : ℕ) : ℤ) < k)
    have hsplitK : K_rem = K_lo ∪ K_hi := by
      ext k
      simp only [K_lo, K_hi, Finset.mem_union, Finset.mem_filter]
      by_cases hle : k ≤ ((Δ ^ j : ℕ) : ℤ)
      · exact ⟨fun h => Or.inl ⟨h, hle⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun h => Or.inr ⟨h, not_le.mp hle⟩, fun h => h.elim And.left And.left⟩
    have hdisjK : Disjoint K_lo K_hi := Finset.disjoint_left.mpr fun k h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hP2_eq : P2 = (∏ k ∈ K_lo, (((Δ ^ j : ℕ) : ℝ) - (k : ℝ))) *
        ∏ k ∈ K_hi, (((Δ ^ j : ℕ) : ℝ) - (k : ℝ)) := by
      dsimp only [P2]; conv_lhs => rw [hsplitK, Finset.prod_union hdisjK]
    have hneg_prod : (-1 : ℝ) ^ ((N - Δ ^ j) - (d - j)) *
        ∏ k ∈ K_hi, (((Δ ^ j : ℕ) : ℝ) - (k : ℝ)) =
        ∏ k ∈ K_hi, ((k : ℝ) - ((Δ ^ j : ℕ) : ℝ)) := by
      rw [← hcount_K, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hP2_eq, mul_left_comm, hneg_prod]
    refine mul_pos (Finset.prod_pos fun k hk => hK_pos k (Finset.mem_filter.mp hk).1
        (Finset.mem_filter.mp hk).2)
      (Finset.prod_pos fun k hk => by
        have := hK_neg k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
        linarith)
  have hr_eq : (sherstovDualR N d Δ).eval (((Δ ^ j : ℕ) : ℤ) : ℝ) = (-1 : ℝ) ^ N * P1 * P2 := by
    simp only [sherstovDualR, P1, P2, K_rem, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Int.cast_natCast]
  have hpow_sgn : (-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) * (-1 : ℝ) ^ N =
      (-1 : ℝ) ^ (d - j) * (-1 : ℝ) ^ ((N - Δ ^ j) - (d - j)) := by
    have h1 : (-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) = (-1 : ℝ) ^ (Δ ^ j) := by norm_cast
    rw [h1, ← pow_add, ← pow_add]
    have hid : Δ ^ j + N = (d - j) + ((N - Δ ^ j) - (d - j)) + 2 * Δ ^ j := by omega
    rw [hid, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hr_eq]
  calc
    (-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) * ((-1 : ℝ) ^ N * P1 * P2)
      = ((-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) * (-1 : ℝ) ^ N) * P1 * P2 := by ring
    _ = ((-1 : ℝ) ^ (d - j) * (-1 : ℝ) ^ ((N - Δ ^ j) - (d - j))) * P1 * P2 := by rw [hpow_sgn]
    _ = ((-1 : ℝ) ^ (d - j) * P1) * ((-1 : ℝ) ^ ((N - Δ ^ j) - (d - j)) * P2) := by ring
    _ > 0 := mul_pos hP1_sgn hP2_sgn

private lemma sherstovDual_ratio_lo {Δ j : ℕ} (hΔ : 2 ≤ Δ) :
    Real.exp (-8 / Real.sqrt Δ) ≤
      (∏ i ∈ Finset.range j, |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ|) /
        ∏ i ∈ Finset.range j, (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
  have hsqrtΔ_ge2 : Real.sqrt 2 ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (by exact_mod_cast hΔ)
  by_cases hj0 : j = 0
  · subst hj0; simp only [Finset.range_zero, Finset.prod_empty, div_one, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · rw [← Finset.prod_div_distrib]
    have hlt_prod : Real.exp (-4 * ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹) <
        ∏ i ∈ Finset.range j,
          |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ| /
            (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
      have hexp_sum : Real.exp (-4 * ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹) =
          ∏ i ∈ Finset.range j, Real.exp (-4 / ((Δ : ℝ) ^ (j - 1 - i) * Real.sqrt Δ)) := by
        have hidx : ∑ i ∈ Finset.range j, ((Δ : ℝ) ^ (j - 1 - i) * Real.sqrt Δ)⁻¹ =
            ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹ := by
          refine Finset.sum_bij (fun i _ => j - 1 - i)
            (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun a ha b hb h => by
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
            (fun m hm => ⟨j - 1 - m, Finset.mem_range.mpr
              (by have := Finset.mem_range.mp hm; omega),
              by have := Finset.mem_range.mp hm; omega⟩)
            fun _ _ => rfl
        rw [← hidx, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [neg_div, div_eq_mul_inv, neg_mul]
      rw [hexp_sum]
      refine prod_lt_prod_pos (Finset.range j)
        ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hj0)⟩
        (fun _ _ => Real.exp_pos _) fun i hi => ?_
      have hij : i < j := Finset.mem_range.mp hi
      let a : ℝ := (Δ : ℝ) ^ (j - 1 - i) * Real.sqrt Δ
      have ha_ge : Real.sqrt 2 ≤ a := by
        have hpow : (1 : ℝ) ≤ (Δ : ℝ) ^ (j - 1 - i) :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Δ))
        nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (Δ : ℝ), hsqrtΔ_ge2]
      have hrat := exp_neg_four_div_lt_ratio ha_ge
      have heq_fac : (a - 1) / (a + 1) =
          |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ| /
            (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
        have hpow_split : ((Δ ^ j : ℕ) : ℝ) = a * ((Δ : ℝ) ^ i * Real.sqrt Δ) := by
          dsimp only [a]
          calc
            ((Δ ^ j : ℕ) : ℝ) = (Δ : ℝ) ^ (j - 1 - i + i) * (Real.sqrt Δ * Real.sqrt Δ) := by
              rw [Real.mul_self_sqrt (by positivity), ← pow_succ,
                show j - 1 - i + i + 1 = j by omega]
              push_cast; rfl
            _ = ((Δ : ℝ) ^ (j - 1 - i) * Real.sqrt Δ) * ((Δ : ℝ) ^ i * Real.sqrt Δ) := by
              rw [pow_add]; ring
        rw [hpow_split]
        have hsub_pos : 0 ≤ a * ((Δ : ℝ) ^ i * Real.sqrt Δ) - (Δ : ℝ) ^ i * Real.sqrt Δ := by
          have : 1 ≤ a := by
            have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
            linarith
          nlinarith [show (0 : ℝ) < (Δ : ℝ) ^ i * Real.sqrt Δ by positivity]
        rw [abs_of_nonneg hsub_pos]
        field_simp [show (0 : ℝ) < (Δ : ℝ) ^ i * Real.sqrt Δ by positivity]
      linarith [hrat, heq_fac]
    have hgeom := geom_inv_nat_sum_lt_two j Δ hΔ
    have hsum_le : ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹ < 2 / Real.sqrt Δ := by
      have hid : ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹ =
          (Real.sqrt Δ)⁻¹ * ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_inv]; ring
      rw [hid, div_eq_mul_inv, mul_comm 2 _]
      exact mul_lt_mul_of_pos_left hgeom (by positivity)
    have hexp_le : Real.exp (-8 / Real.sqrt Δ) ≤
        Real.exp (-4 * ∑ m ∈ Finset.range j, ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹) := by
      rw [Real.exp_le_exp, div_eq_mul_inv]
      rw [div_eq_mul_inv] at hsum_le
      linarith
    exact hexp_le.trans (le_of_lt hlt_prod)

private lemma sherstovDual_ratio_hi {Δ j d : ℕ} (hΔ : 2 ≤ Δ) (hj : j ≤ d) :
    Real.exp (-8 / Real.sqrt Δ) <
      (∏ i ∈ Finset.Ico j d, |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ|) /
        ∏ i ∈ Finset.Ico j d, (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
  have hsqrtΔ_ge2 : Real.sqrt 2 ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (by exact_mod_cast hΔ)
  rcases lt_or_eq_of_le hj with hj_lt | hj_eq
  · rw [← Finset.prod_div_distrib]
    have hlt_prod : Real.exp (-4 * ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹) <
        ∏ i ∈ Finset.Ico j d,
          |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ| /
            (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
      have hexp_sum : Real.exp (-4 * ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹) =
          ∏ i ∈ Finset.Ico j d, Real.exp (-4 / ((Δ : ℝ) ^ (i - j) * Real.sqrt Δ)) := by
        have hidx : ∑ i ∈ Finset.Ico j d, ((Δ : ℝ) ^ (i - j) * Real.sqrt Δ)⁻¹ =
            ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹ := by
          refine Finset.sum_bij (fun i _ => i - j)
            (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
            (fun a ha b hb h => by
              have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
            (fun m hm => ⟨j + m, Finset.mem_Ico.mpr
              (by have := Finset.mem_range.mp hm; omega), by omega⟩)
            fun _ _ => rfl
        rw [← hidx, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [neg_div, div_eq_mul_inv, neg_mul]
      rw [hexp_sum]
      refine prod_lt_prod_pos (Finset.Ico j d)
        ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, hj_lt⟩⟩
        (fun _ _ => Real.exp_pos _) fun i hi => ?_
      have hji : j ≤ i := (Finset.mem_Ico.mp hi).1
      let a : ℝ := (Δ : ℝ) ^ (i - j) * Real.sqrt Δ
      have ha_ge : Real.sqrt 2 ≤ a := by
        have hpow : (1 : ℝ) ≤ (Δ : ℝ) ^ (i - j) :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Δ))
        nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (Δ : ℝ), hsqrtΔ_ge2]
      have hrat := exp_neg_four_div_lt_ratio ha_ge
      have heq_fac : (a - 1) / (a + 1) =
          |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ| /
            (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
        have hpow_split : (Δ : ℝ) ^ i * Real.sqrt Δ = a * ((Δ ^ j : ℕ) : ℝ) := by
          dsimp only [a]
          calc
            (Δ : ℝ) ^ i * Real.sqrt Δ = (Δ : ℝ) ^ (i - j + j) * Real.sqrt Δ := by
              congr 2; omega
            _ = ((Δ : ℝ) ^ (i - j) * Real.sqrt Δ) * ((Δ ^ j : ℕ) : ℝ) := by
              rw [pow_add]; push_cast; ring
        rw [hpow_split]
        have hsub_neg : ((Δ ^ j : ℕ) : ℝ) - a * ((Δ ^ j : ℕ) : ℝ) ≤ 0 := by
          have : 1 ≤ a := by
            have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
            linarith
          nlinarith [show (0 : ℝ) < ((Δ ^ j : ℕ) : ℝ) by positivity]
        rw [abs_of_nonpos hsub_neg]
        field_simp [show (0 : ℝ) < ((Δ ^ j : ℕ) : ℝ) by positivity]
        ring
      linarith [hrat, heq_fac]
    have hgeom := geom_inv_nat_sum_lt_two (d - j) Δ hΔ
    have hsum_le : ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹ <
        2 / Real.sqrt Δ := by
      have hid : ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹ =
          (Real.sqrt Δ)⁻¹ * ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_inv]; ring
      rw [hid, div_eq_mul_inv, mul_comm 2 _]
      exact mul_lt_mul_of_pos_left hgeom (by positivity)
    have hexp_le : Real.exp (-8 / Real.sqrt Δ) ≤
        Real.exp (-4 * ∑ m ∈ Finset.range (d - j), ((Δ : ℝ) ^ m * Real.sqrt Δ)⁻¹) := by
      rw [Real.exp_le_exp, div_eq_mul_inv]
      rw [div_eq_mul_inv] at hsum_le
      linarith
    exact lt_of_le_of_lt hexp_le hlt_prod
  · subst hj_eq
    simp only [Finset.Ico_self, Finset.prod_empty, div_one, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

private lemma sherstovDual_unbal {N d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hN : Δ ^ d ≤ N) :
    ∀ t ∈ sherstovDualS d Δ,
      Real.exp (-16 / Real.sqrt Δ) * |sherstovDualPsi N d Δ (-t)| < sherstovDualPsi N d Δ t := by
  classical
  intro t htS
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp htS
  have hj : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  have hDj_le : Δ ^ j ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hj) hN
  have hchoose_eq : (2 * N).choose (Int.toNat ((N : ℤ) + (-((Δ ^ j : ℕ) : ℤ)))) =
      (2 * N).choose (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) := by
    have hbin_eq : Int.toNat ((N : ℤ) + (-((Δ ^ j : ℕ) : ℤ))) =
        2 * N - Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ)) := by omega
    rw [hbin_eq]
    exact Nat.choose_symm (by omega)
  have hr_pos := sherstovDual_eval_sign hd hΔ hN hj
  let K_rem := sherstovDualKrem N d Δ
  let r := sherstovDualR N d Δ
  have hK_symm : ∀ k : ℤ, k ∈ K_rem ↔ -k ∈ K_rem := by
    intro k
    simp only [K_rem, sherstovDualKrem, Finset.mem_filter, Finset.mem_Icc, neg_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ha, hb⟩ <;> exact ⟨⟨by omega, by omega⟩, hb, ha⟩
  have hK_prod_eq : ∏ k ∈ K_rem, |((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ) - (k : ℝ)| =
      ∏ k ∈ K_rem, |((Δ ^ j : ℕ) : ℝ) - (k : ℝ)| := by
    refine Finset.prod_bij (fun k _ => -k) (fun k hk => (hK_symm k).mp hk)
      (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, (hK_symm k).mp hk, neg_neg k⟩)
      fun k _ => ?_
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [← abs_neg]
    congr 1; ring
  have hden_pos : 0 < ∏ k ∈ K_rem, |((Δ ^ j : ℕ) : ℝ) - (k : ℝ)| := by
    refine Finset.prod_pos fun k hk => abs_pos.mpr ?_
    have hne : k ≠ ((Δ ^ j : ℕ) : ℤ) := fun heq =>
      (Finset.mem_filter.mp (heq ▸ hk)).2.1 (Finset.mem_image_of_mem _ hj_mem)
    exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hratio_prod : |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| /
      |r.eval ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ)| =
      (∏ i ∈ Finset.range d, |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ|) /
        ∏ i ∈ Finset.range d, (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) := by
    have hr1 : |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| =
        (∏ i ∈ Finset.range d, |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ|) *
          ∏ k ∈ K_rem, |((Δ ^ j : ℕ) : ℝ) - (k : ℝ)| := by
      simp only [r, sherstovDualR, K_rem, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Int.cast_natCast, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    have hr2 : |r.eval ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ)| =
        (∏ i ∈ Finset.range d, (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ)) *
          ∏ k ∈ K_rem, |((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ) - (k : ℝ)| := by
      simp only [r, sherstovDualR, K_rem, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Int.cast_neg,
        Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show (-((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ) =
          -(((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [hr1, hr2, hK_prod_eq]
    field_simp [ne_of_gt hden_pos]
    refine Finset.prod_congr rfl fun _ _ => by rw [mul_comm]
  have hsplit : Finset.range d = Finset.range j ∪ Finset.Ico j d := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j d) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hsplit_ratio : |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| /
      |r.eval ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ)| =
      ((∏ i ∈ Finset.range j, |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ|) /
        ∏ i ∈ Finset.range j, (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ)) *
      ((∏ i ∈ Finset.Ico j d, |((Δ ^ j : ℕ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ|) /
        ∏ i ∈ Finset.Ico j d, (((Δ ^ j : ℕ) : ℝ) + (Δ : ℝ) ^ i * Real.sqrt Δ)) := by
    rw [hratio_prod]
    conv_lhs =>
      rw [hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj]
    ring
  have hδ_lt_ratio : Real.exp (-16 / Real.sqrt Δ) < |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| /
      |r.eval ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ)| := by
    have hδ_eq : Real.exp (-16 / Real.sqrt Δ) =
        Real.exp (-8 / Real.sqrt Δ) * Real.exp (-8 / Real.sqrt Δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hδ_eq, hsplit_ratio]
    refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (sherstovDual_ratio_lo hΔ)
      (sherstovDual_ratio_hi hΔ hj) (Real.exp_pos _).le ?_
    refine div_pos (Finset.prod_pos fun i hi => abs_pos.mpr ?_)
      (Finset.prod_pos fun _ _ => by positivity)
    have hij : i < j := Finset.mem_range.mp hi
    have hsq : ((Δ : ℝ) ^ i * Real.sqrt Δ) ^ 2 < (((Δ ^ j : ℕ) : ℝ)) ^ 2 := by
      calc
        ((Δ : ℝ) ^ i * Real.sqrt Δ) ^ 2 = (Δ : ℝ) ^ (2 * i + 1) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
          ring
        _ < (Δ : ℝ) ^ (2 * j) := pow_lt_pow_right₀ (by exact_mod_cast hΔ) (by omega)
        _ = (((Δ ^ j : ℕ) : ℝ)) ^ 2 := by
          push_cast; rw [← pow_mul]; congr 1; ring
    intro heq
    have heq' : ((Δ ^ j : ℕ) : ℝ) = (Δ : ℝ) ^ i * Real.sqrt Δ := sub_eq_zero.mp heq
    rw [heq'] at hsq
    exact lt_irrefl _ hsq
  have hr_abs_neg : 0 < |r.eval ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ)| := by
    simp only [r, sherstovDualR, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    refine mul_pos (Finset.prod_pos fun i _ => abs_pos.mpr ?_) ?_
    · intro heq
      have hneg_lt : ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ) - (Δ : ℝ) ^ i * Real.sqrt Δ < 0 := by
        have : (0 : ℝ) < ((Δ ^ j : ℕ) : ℝ) := by positivity
        have : (0 : ℝ) ≤ (Δ : ℝ) ^ i * Real.sqrt Δ := by positivity
        simp only [Int.cast_neg, Int.cast_natCast]; linarith
      linarith
    · change 0 < ∏ k ∈ K_rem, |((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ) - (k : ℝ)|
      rw [hK_prod_eq]
      exact hden_pos
  have hψ_pos : sherstovDualPsi N d Δ ((Δ ^ j : ℕ) : ℤ) =
      ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) : ℕ) : ℝ) *
        |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| := by
    dsimp only [sherstovDualPsi]
    have h1 : (-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) * r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ) =
        |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| := by
      rw [← abs_of_pos hr_pos, abs_mul, show |(-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ)| = 1 by simp, one_mul]
    calc
      (-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) *
          ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) : ℕ) : ℝ) *
          r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)
        = ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) : ℕ) : ℝ) *
            ((-1 : ℝ) ^ ((Δ ^ j : ℕ) : ℤ) * r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)) := by ring
      _ = ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) : ℕ) : ℝ) *
            |r.eval (((Δ ^ j : ℕ) : ℤ) : ℝ)| := by rw [h1]
  have hψ_neg : |sherstovDualPsi N d Δ (-((Δ ^ j : ℕ) : ℤ))| =
      ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) : ℕ) : ℝ) *
        |r.eval ((-((Δ ^ j : ℕ) : ℤ) : ℤ) : ℝ)| := by
    dsimp only [sherstovDualPsi]
    rw [abs_mul, abs_mul, show |(-1 : ℝ) ^ (-((Δ ^ j : ℕ) : ℤ))| = 1 by simp, one_mul,
      hchoose_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  have hbin_pos : (0 : ℝ) <
      ((Nat.choose (2 * N) (Int.toNat ((N : ℤ) + ((Δ ^ j : ℕ) : ℤ))) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hr_mul := (lt_div_iff₀ hr_abs_neg).mp hδ_lt_ratio
  rw [hψ_pos, hψ_neg]
  nlinarith

/-- **Univariate Sign Approximation Lower Bound (*SICOMP* '13, Theorem 5.3):**
For any `1 ≤ d`, `2 ≤ Δ`, and `Δ ^ d ≤ N`, constructing Sherstov's explicit dual polynomial
`r(t) = (-1)^N (∏_{i < d} (t - Δ^i √Δ)) (∏_{k ∈ {-N..N}\(S∪-S)} (t - k))` over `S = {1, Δ, ..., Δ^d}`
(keeping both factor products unmerged so square `Δ = 4, 9` double-root collisions cancel cleanly)
proves `R^+({±1, ..., ±N}, d) ≥ 2 δ / (1 + δ) ≥ δ = exp(-16 / √Δ) ≥ 1 - 16 / √Δ`. -/
theorem univariate_sign_lower_bound_explicit {N d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ)
    (hN : Δ ^ d ≤ N) :
    let _ : Nonempty (intIntervalSupport N) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast le_trans (Nat.one_le_pow d Δ (by omega)) hN⟩,
       by omega⟩⟩⟩
    Real.exp (-16 / Real.sqrt Δ) ≤
      ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d ∧
    1 - 16 / Real.sqrt Δ ≤
      ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d := by
  classical
  intro _
  obtain ⟨hSne, hSpos, _, hSsub, _, _, _, _⟩ := sherstovDual_S_props hd hΔ hN
  let δ : ℝ := Real.exp (-16 / Real.sqrt Δ)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hmain := univariate_ratPosApproxErr_ge_of_dual hSne hSpos hδ0 hδ1
    (sherstovDual_unbal hd hΔ hN) (fun u hu => sherstovDual_orth hd hΔ hN u hu)
  have : Nonempty (symmSupport (sherstovDualS d Δ)) :=
    ⟨⟨hSne.choose, Finset.mem_union_left _ hSne.choose_spec⟩⟩
  have hmono : ratPosApproxErr (fun t : symmSupport (sherstovDualS d Δ) => uniEmb t.1)
      (fun t => uniSignBool t.1) d ≤
      ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d :=
    ratPosApproxErr_uni_mono_subset hSsub d
  have hδ_le_2δ : δ ≤ 2 * δ / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h1_sub : 1 - 16 / Real.sqrt Δ ≤ δ := by
    dsimp only [δ]
    have hadd := Real.add_one_le_exp (-16 / Real.sqrt Δ)
    rw [neg_div] at hadd ⊢
    linarith
  have hlow1 : δ ≤ ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1)
      (fun t => uniSignBool t.1) d := hδ_le_2δ.trans (hmain.trans hmono)
  exact ⟨hlow1, h1_sub.trans hlow1⟩

/-- Large-ratio corollary (`4096 ≤ Δ`, e.g. `Δ = 2^12` with `√Δ ≥ 64`):
`R^+({±1, ..., ±N}, d) ≥ 3/4`. -/
theorem univariate_sign_lower_bound_three_quarters {N d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 4096 ≤ Δ)
    (hN : Δ ^ d ≤ N) :
    let _ : Nonempty (intIntervalSupport N) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast le_trans (Nat.one_le_pow d Δ (by omega)) hN⟩,
       by omega⟩⟩⟩
    (3 / 4 : ℝ) ≤
      ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d := by
  intro _
  have h := (univariate_sign_lower_bound_explicit hd (by omega) hN).2
  have hsq : (64 : ℝ) ≤ Real.sqrt Δ := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg Δ)]
    exact_mod_cast (by omega : 64 ^ 2 ≤ Δ)
  have hfrac : 16 / Real.sqrt Δ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Explicit square-collision check at `Δ = 4` (`√4 = 2` collides with `{-4..4} \ {±1, ±4}`). -/
theorem square_collision_four_witness :
    let _ : Nonempty (intIntervalSupport 4) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩⟩⟩
    Real.exp (-8) ≤
      ratPosApproxErr (fun t : intIntervalSupport 4 => uniEmb t.1) (fun t => uniSignBool t.1) 1 := by
  intro _
  have h := (univariate_sign_lower_bound_explicit (N := 4) (d := 1) (Δ := 4)
    le_rfl (by omega) (by norm_num)).1
  have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hid : -16 / Real.sqrt ((4 : ℕ) : ℝ) = -8 := by rw [hsq]; norm_num
  rw [← hid]
  exact h

/-- Explicit square-collision check at `Δ = 9` (`√9 = 3` collides with `{-9..9} \ {±1, ±9}`). -/
theorem square_collision_nine_witness :
    let _ : Nonempty (intIntervalSupport 9) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩⟩⟩
    Real.exp (-16 / 3) ≤
      ratPosApproxErr (fun t : intIntervalSupport 9 => uniEmb t.1) (fun t => uniSignBool t.1) 1 := by
  intro _
  have h := (univariate_sign_lower_bound_explicit (N := 9) (d := 1) (Δ := 9)
    le_rfl (by omega) (by norm_num)).1
  have hsq : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [Nat.cast_ofNat, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hid : -16 / Real.sqrt ((9 : ℕ) : ℝ) = -16 / 3 := by rw [hsq]
  rw [← hid]
  exact h

/-- **Newman-Style Univariate Sign Approximation Upper Bound (`≤ 1 - (B^2)⁻¹`):**
For `1 ≤ d` and `1 ≤ N`, taking `s = Nat.log 2 N / d + 1` and `B = 2^s` gives `B^d > N`, and
scaling `P(t) = ∏_{j < d} (t + B^j)` as `(B⁻¹ (P - P(-X))) / (P + P(-X))` satisfies
`Q = P + P(-X) > 0` and error `≤ 1 - (B^2)⁻¹` on `intIntervalSupport N`. -/
theorem univariate_sign_upper_bound {N d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    let _ : Nonempty (intIntervalSupport N) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hN⟩, by omega⟩⟩⟩
    let B : ℕ := 2 ^ (Nat.log 2 N / d + 1)
    ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d ≤
      1 - ((B ^ 2 : ℕ) : ℝ)⁻¹ := by
  classical
  intro _ B
  let P : Polynomial ℝ := ∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C ((B : ℝ) ^ j))
  let num : Polynomial ℝ := Polynomial.C ((B : ℝ)⁻¹) * (P - P.comp (-Polynomial.X))
  let den : Polynomial ℝ := P + P.comp (-Polynomial.X)
  have hP_deg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range d,
        (Polynomial.X + Polynomial.C ((B : ℝ) ^ j)).natDegree ≤ (1 : ℕ) := by
      intro j _
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le Polynomial.natDegree_X.le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
    simpa using Finset.sum_le_sum hterm
  have hnegX : (-Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_neg]; simp
  have hPneg_deg : (P.comp (-Polynomial.X)).natDegree ≤ d := by
    refine Polynomial.natDegree_comp_le.trans ?_
    calc
      P.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree ≤ P.natDegree * 1 :=
        Nat.mul_le_mul_left _ hnegX
      _ = P.natDegree := mul_one _
      _ ≤ d := hP_deg
  have hnum_deg : num.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
      (max_le hP_deg hPneg_deg))
  have hden_deg : den.natDegree ≤ d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hP_deg hPneg_deg)
  have hN_lt_Bd : N < B ^ d := by
    dsimp only [B]
    rw [← pow_mul]
    have hlog : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hexp : Nat.log 2 N + 1 ≤ (Nat.log 2 N / d + 1) * d := by
      have := Nat.lt_mul_div_succ (Nat.log 2 N) (by omega : 0 < d)
      rw [mul_comm] at this
      omega
    exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by norm_num) hexp)
  have hpos_core : ∀ s : ℝ, 1 ≤ s → s < (B : ℝ) ^ d →
      0 < P.eval s + P.eval (-s) ∧
      ((B ^ 2 : ℕ) : ℝ)⁻¹ * (P.eval s + P.eval (-s)) ≤ (B : ℝ)⁻¹ * (P.eval s - P.eval (-s)) ∧
      (B : ℝ)⁻¹ * (P.eval s - P.eval (-s)) ≤ P.eval s + P.eval (-s) := by
    intro s hs1 hsBd
    have hPpos : 0 < P.eval s := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_pos fun j _ => by positivity
    have hex_j : ∃ j < d, (B : ℝ) ^ j ≤ s ∧ s < (B : ℝ) ^ (j + 1) := by
      let S_j := (Finset.range d).filter (fun j => (B : ℝ) ^ j ≤ s)
      have h0_mem : 0 ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, by simp [hs1]⟩
      obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S_j (fun m => m) ⟨0, h0_mem⟩
      have hjd : j < d := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
      have hlo : (B : ℝ) ^ j ≤ s := (Finset.mem_filter.mp hjS).2
      have hhi : s < (B : ℝ) ^ (j + 1) := by
        by_cases hj_last : j + 1 = d
        · rw [hj_last]; exact hsBd
        · by_contra hle
          push Not at hle
          have hmem : j + 1 ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
          have hle_j : j + 1 ≤ j := hjmax (j + 1) hmem
          omega
      exact ⟨j, hjd, hlo, hhi⟩
    obtain ⟨j, hjd, _, hhi⟩ := hex_j
    have hPneg_le : |P.eval (-s)| ≤ (((B : ℝ) - 1) / ((B : ℝ) + 1)) * P.eval s := by
      have hP_unfold : P.eval s = ∏ i ∈ Finset.range d, (s + (B : ℝ) ^ i) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hfac : (((B : ℝ) - 1) / ((B : ℝ) + 1)) * P.eval s = ∏ i ∈ Finset.range d,
          ((if i = j then (((B : ℝ) - 1) / ((B : ℝ) + 1)) else 1) * (s + (B : ℝ) ^ i)) := by
        rw [hP_unfold, Finset.prod_mul_distrib, Finset.prod_ite_eq',
          ite_eq_left (Finset.mem_range.mpr hjd)]
      rw [hfac]
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Finset.abs_prod]
      refine prod_le_prod_nonneg (Finset.range d) (fun _ _ => abs_nonneg _) fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, abs_le]
        rw [pow_succ] at hhi
        have hdenB : (0 : ℝ) < (B : ℝ) + 1 := by positivity
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
        have hdiv_eq : (((B : ℝ) - 1) / ((B : ℝ) + 1)) * (s + (B : ℝ) ^ i) =
            ((B : ℝ) - 1) * (s + (B : ℝ) ^ i) / ((B : ℝ) + 1) := div_mul_eq_mul_div _ _ _
        constructor
        · have h1 : s - (B : ℝ) ^ i ≤ ((B : ℝ) - 1) * (s + (B : ℝ) ^ i) / ((B : ℝ) + 1) :=
            (le_div_iff₀ hdenB).mpr (by nlinarith)
          rw [hdiv_eq]
          linarith
        · have h0 : 0 ≤ ((B : ℝ) - 1) * (s + (B : ℝ) ^ i) / ((B : ℝ) + 1) :=
            div_nonneg (mul_nonneg (by linarith) (by positivity)) hdenB.le
          rw [hdiv_eq]
          linarith
      · rw [ite_eq_right hij, one_mul, abs_le]
        constructor <;> linarith [show (0 : ℝ) ≤ (B : ℝ) ^ i by positivity]
    have hPneg_neg : -((((B : ℝ) - 1) / ((B : ℝ) + 1))) * P.eval s ≤ P.eval (-s) := by
      have := (abs_le.mp hPneg_le).1; linarith
    have hPneg_pos : P.eval (-s) ≤ (((B : ℝ) - 1) / ((B : ℝ) + 1)) * P.eval s :=
      (abs_le.mp hPneg_le).2
    have hsum_pos : ((2 : ℝ) / ((B : ℝ) + 1)) * P.eval s ≤ P.eval s + P.eval (-s) := by
      have h1 : (1 - (((B : ℝ) - 1) / ((B : ℝ) + 1))) * P.eval s ≤ P.eval s + P.eval (-s) := by linarith
      have hid : 1 - (((B : ℝ) - 1) / ((B : ℝ) + 1)) = 2 / ((B : ℝ) + 1) := by
        field_simp [show (B : ℝ) + 1 ≠ 0 by positivity]; ring
      rwa [hid] at h1
    have hden_pos : 0 < P.eval s + P.eval (-s) :=
      lt_of_lt_of_le (mul_pos (by positivity) hPpos) hsum_pos
    have hB_pos : (0 : ℝ) < B := by
      have : 1 ≤ B := Nat.one_le_pow _ 2 (by norm_num)
      exact_mod_cast this
    have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    have hmul_lo : -((B : ℝ) - 1) * P.eval s ≤ ((B : ℝ) + 1) * P.eval (-s) := by
      have h := mul_le_mul_of_nonneg_right hPneg_neg hB1_pos.le
      have hid1 : -(((B : ℝ) - 1) / ((B : ℝ) + 1)) * P.eval s * ((B : ℝ) + 1) =
          -((B : ℝ) - 1) * P.eval s := by
        field_simp [ne_of_gt hB1_pos]
      nlinarith
    have hmul_hi : ((B : ℝ) + 1) * P.eval (-s) ≤ ((B : ℝ) - 1) * P.eval s := by
      have h := mul_le_mul_of_nonneg_right hPneg_pos hB1_pos.le
      have hid1 : (((B : ℝ) - 1) / ((B : ℝ) + 1)) * P.eval s * ((B : ℝ) + 1) =
          ((B : ℝ) - 1) * P.eval s := by
        field_simp [ne_of_gt hB1_pos]
      nlinarith
    have hnum_le_den : (B : ℝ)⁻¹ * (P.eval s - P.eval (-s)) ≤ P.eval s + P.eval (-s) := by
      have h1 : P.eval s - P.eval (-s) ≤ (B : ℝ) * (P.eval s + P.eval (-s)) := by linarith
      calc
        (B : ℝ)⁻¹ * (P.eval s - P.eval (-s)) ≤ (B : ℝ)⁻¹ * ((B : ℝ) * (P.eval s + P.eval (-s))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB_pos.le)
        _ = P.eval s + P.eval (-s) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hB_pos), one_mul]
    have hlo_le_num : ((B ^ 2 : ℕ) : ℝ)⁻¹ * (P.eval s + P.eval (-s)) ≤
        (B : ℝ)⁻¹ * (P.eval s - P.eval (-s)) := by
      have h1 : P.eval s + P.eval (-s) ≤ (B : ℝ) * (P.eval s - P.eval (-s)) := by linarith
      have hB2_eq : ((B ^ 2 : ℕ) : ℝ) = (B : ℝ) * (B : ℝ) := by push_cast; ring
      have hB2_pos : (0 : ℝ) < ((B ^ 2 : ℕ) : ℝ) := by rw [hB2_eq]; exact mul_pos hB_pos hB_pos
      calc
        ((B ^ 2 : ℕ) : ℝ)⁻¹ * (P.eval s + P.eval (-s))
          ≤ ((B ^ 2 : ℕ) : ℝ)⁻¹ * ((B : ℝ) * (P.eval s - P.eval (-s))) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB2_pos.le)
        _ = (B : ℝ)⁻¹ * (P.eval s - P.eval (-s)) := by
            rw [hB2_eq]
            field_simp [ne_of_gt hB_pos]
    exact ⟨hden_pos, hlo_le_num, hnum_le_den⟩
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by
    have hB2_ge1 : (1 : ℝ) ≤ ((B ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (Nat.one_le_pow _ 2 (by norm_num))
      exact_mod_cast this
    rw [sub_nonneg, inv_le_one_iff₀]; right; exact hB2_ge1,
    mvOfPoly num, mvOfPoly den, (totalDegree_mvOfPoly_le num).trans hnum_deg,
    (totalDegree_mvOfPoly_le den).trans hden_deg, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have hIcc := Finset.mem_filter.mp ht
    have hne : t ≠ 0 := hIcc.2
    have habs_ge : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs_lt : |(t : ℝ)| < (B : ℝ) ^ d := by
      have ht_le : |t| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hIcc.1)
      have h1 : |(t : ℝ)| ≤ (N : ℝ) := by exact_mod_cast ht_le
      exact lt_of_le_of_lt h1 (by exact_mod_cast hN_lt_Bd)
    rcases lt_or_gt_of_ne (by exact_mod_cast hne : (t : ℝ) ≠ 0) with hneg | hpos
    · have h1 := (hpos_core (-t) (by rwa [← abs_of_neg hneg]) (by rwa [← abs_of_neg hneg])).1
      rw [eval_mvOfPoly_uniEmb]
      simp only [den, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X]
      have hsymm : P.eval (-(t : ℝ)) + P.eval (t : ℝ) = P.eval (t : ℝ) + P.eval (-(t : ℝ)) := add_comm _ _
      have hneg_neg : P.eval (- -(t : ℝ)) = P.eval (t : ℝ) := by rw [neg_neg]
      linarith
    · have h1 := (hpos_core t (by rwa [← abs_of_pos hpos]) (by rwa [← abs_of_pos hpos])).1
      rw [eval_mvOfPoly_uniEmb]
      simpa only [den, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X] using h1
  · rintro ⟨t, ht⟩
    have hIcc := Finset.mem_filter.mp ht
    have hne : t ≠ 0 := hIcc.2
    have habs_ge : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs_lt : |(t : ℝ)| < (B : ℝ) ^ d := by
      have ht_le : |t| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hIcc.1)
      have h1 : |(t : ℝ)| ≤ (N : ℝ) := by exact_mod_cast ht_le
      exact lt_of_le_of_lt h1 (by exact_mod_cast hN_lt_Bd)
    rcases lt_or_gt_of_ne (by exact_mod_cast hne : (t : ℝ) ≠ 0) with hneg | hpos
    · obtain ⟨hden_pos, hlo, hhi⟩ :=
        hpos_core (-t) (by rwa [← abs_of_neg hneg]) (by rwa [← abs_of_neg hneg])
      have hsgn : sgn (uniSignBool t) = -1 := by
        simp [uniSignBool, sgn, show t < 0 by exact_mod_cast hneg]
      have hnum_eval : num.eval (t : ℝ) = -((B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ))) := by
        simp only [num, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
        ring
      have hden_eval : den.eval (t : ℝ) = P.eval (-t : ℝ) + P.eval (t : ℝ) := by
        simp only [den, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X]
        ring
      have hden_pos' : 0 < P.eval (-t : ℝ) + P.eval (t : ℝ) := by
        simpa only [neg_neg] using hden_pos
      have hlo' : ((B ^ 2 : ℕ) : ℝ)⁻¹ * (P.eval (-t : ℝ) + P.eval (t : ℝ)) ≤
          (B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ)) := by
        simpa only [neg_neg] using hlo
      have hhi' : (B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ)) ≤
          P.eval (-t : ℝ) + P.eval (t : ℝ) := by
        simpa only [neg_neg] using hhi
      rw [eval_mvOfPoly_uniEmb, eval_mvOfPoly_uniEmb, hsgn, hnum_eval, hden_eval]
      have hdiff_neg : -(1 : ℝ) - (-((B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ)))) /
          (P.eval (-t : ℝ) + P.eval (t : ℝ)) ≤ 0 := by
        rw [sub_nonpos]
        have h1 : -((B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ))) ≥
            -(P.eval (-t : ℝ) + P.eval (t : ℝ)) := by linarith
        exact (le_div_iff₀ hden_pos').mpr (by linarith)
      rw [abs_of_nonpos hdiff_neg]
      have h1 : -(-(1 : ℝ) - (-((B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ)))) /
          (P.eval (-t : ℝ) + P.eval (t : ℝ))) =
          1 - ((B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ))) /
            (P.eval (-t : ℝ) + P.eval (t : ℝ)) := by ring
      rw [h1]
      have hdiv_ge : ((B ^ 2 : ℕ) : ℝ)⁻¹ ≤
          ((B : ℝ)⁻¹ * (P.eval (-t : ℝ) - P.eval (t : ℝ))) / (P.eval (-t : ℝ) + P.eval (t : ℝ)) :=
        (le_div_iff₀ hden_pos').mpr hlo'
      linarith
    · obtain ⟨hden_pos, hlo, hhi⟩ :=
        hpos_core t (by rwa [← abs_of_pos hpos]) (by rwa [← abs_of_pos hpos])
      have hsgn : sgn (uniSignBool t) = 1 := by
        simp [uniSignBool, sgn, show ¬ t < 0 by exact_mod_cast not_lt.mpr hpos.le]
      have hnum_eval : num.eval (t : ℝ) = (B : ℝ)⁻¹ * (P.eval (t : ℝ) - P.eval (-t : ℝ)) := by
        simp [num, Polynomial.eval_comp]
      have hden_eval : den.eval (t : ℝ) = P.eval (t : ℝ) + P.eval (-t : ℝ) := by
        simp [den, Polynomial.eval_comp]
      rw [eval_mvOfPoly_uniEmb, eval_mvOfPoly_uniEmb, hsgn, hnum_eval, hden_eval]
      have hdiff_nn : 0 ≤ (1 : ℝ) - ((B : ℝ)⁻¹ * (P.eval (t : ℝ) - P.eval (-t : ℝ))) /
          (P.eval (t : ℝ) + P.eval (-t : ℝ)) := by
        rw [sub_nonneg]
        exact (div_le_iff₀ hden_pos).mpr (by linarith)
      rw [abs_of_nonneg hdiff_nn]
      have hdiv_ge : ((B ^ 2 : ℕ) : ℝ)⁻¹ ≤
          ((B : ℝ)⁻¹ * (P.eval (t : ℝ) - P.eval (-t : ℝ))) / (P.eval (t : ℝ) + P.eval (-t : ℝ)) :=
        (le_div_iff₀ hden_pos).mpr hlo
      linarith

/-- **Two-Sided `1 - exp(-Θ(n/d))` Rate for Any Family Dominated by `intIntervalSupport (2^k)`:**
Combines Theorem 5.3's lower bound (`Δ = 2^(k/d)`) and `univariate_sign_upper_bound` to establish
both the `1 - 16 exp(-(ln 2 / 2) * (k / d))` lower bound and `1 - (1/4) exp(-2 ln 2 * (k / d))`
upper bound simultaneously on `{±1, ..., ±2^k}`. -/
theorem pow2_univariate_ratPosApproxErr_two_sided {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    let N : ℕ := 2 ^ k
    let _ : Nonempty (intIntervalSupport N) := ⟨⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _) |>.trans (by norm_num),
          by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)⟩, by omega⟩⟩⟩
    1 - 16 * Real.exp (-(Real.log 2 / 2) * ((k / d : ℕ) : ℝ)) ≤
      ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d ∧
    ratPosApproxErr (fun t : intIntervalSupport N => uniEmb t.1) (fun t => uniSignBool t.1) d ≤
      1 - (1 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * ((k / d : ℕ) : ℝ)) := by
  intro N _
  let s : ℕ := k / d
  have hs_ge1 : 1 ≤ s := Nat.div_pos hdk hd
  let Δ : ℕ := 2 ^ s
  have hΔ : 2 ≤ Δ := Nat.le_self_pow (by omega) 2
  have hN : Δ ^ d ≤ N := by
    dsimp only [Δ, N]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self k d)
  have hlo := (univariate_sign_lower_bound_explicit hd hΔ hN).2
  have hsqrt_eq : Real.sqrt Δ = Real.exp ((Real.log 2 / 2) * (s : ℝ)) := by
    have hΔ_eq : (Δ : ℝ) = Real.exp (Real.log 2 * (s : ℝ)) := by
      dsimp only [Δ]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) s, Real.rpow_def_of_pos (by norm_num)]
    rw [hΔ_eq, ← Real.exp_half]
    congr 1; ring
  have hlo' : 1 - 16 * Real.exp (-(Real.log 2 / 2) * (s : ℝ)) ≤ 1 - 16 / Real.sqrt Δ := by
    rw [hsqrt_eq, div_eq_mul_inv]
    have hexp_inv : (Real.exp (Real.log 2 / 2 * (s : ℝ)))⁻¹ =
        Real.exp (-(Real.log 2 / 2) * (s : ℝ)) := by
      rw [← Real.exp_neg]
      congr 1; ring
    simp only [div_eq_mul_inv] at hexp_inv ⊢
    rw [hexp_inv]
  have hup := univariate_sign_upper_bound (N := N) (d := d) hd (Nat.one_le_pow k 2 (by norm_num))
  have hlog : Nat.log 2 N = k := by
    dsimp only [N]
    exact Nat.log_pow (by norm_num) k
  have hup_eq : 1 - (((2 ^ (Nat.log 2 N / d + 1)) ^ 2 : ℕ) : ℝ)⁻¹ =
      1 - (1 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (s : ℝ)) := by
    rw [hlog]
    have hs_eq : (((2 ^ (k / d + 1)) ^ 2 : ℕ) : ℝ) =
        4 * Real.exp (2 * Real.log 2 * (s : ℝ)) := by
      dsimp only [s]
      push_cast
      rw [← pow_mul, show (k / d + 1) * 2 = 2 * (k / d) + 2 by ring, pow_add]
      rw [← Real.rpow_natCast (2 : ℝ) (2 * (k / d)), Real.rpow_def_of_pos (by norm_num)]
      push_cast
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm (4 : ℝ) _]
      congr 2; ring
    rw [hs_eq, mul_inv]
    have hexp_neg : (Real.exp (2 * Real.log 2 * (s : ℝ)))⁻¹ =
        Real.exp (-2 * Real.log 2 * (s : ℝ)) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_neg]
    ring
  dsimp only at hup
  rw [hup_eq] at hup
  exact ⟨hlo'.trans hlo, hup⟩

end PNP.TwoHalfspaceRationalConverseCore



