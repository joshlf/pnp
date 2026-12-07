/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83MilnorThomBettiCore
import PNP.BenOr83ElementDistinctnessLBTheorem
import PNP.KhovanskiiBihanSottileFewnomialCore

/-!
# Gabrielov–Vorobjov Sub-Pfaffian Betti Bounds & `MilnorThomRealBound` Reduction

This module bridges `PNP.BenOr83MilnorThomBettiCore` (`MilnorThomRealBound d`) to real algebraic
and sub-Pfaffian Betti-number bounds of Gabrielov–Vorobjov (`'04`, `'05`) and Zell (`'04`):

1. **Direct Dimension-`0`/`1` Discharges & Degree-Preserving Semialgebraic Reduction (`Section 1`):**
   - Proves **unconditionally** (`milnorThomRealBound_dim_zero`, `milnorThomRealBound_dim_one`)
     that `MilnorThomRealBound d` holds for every `d ≥ 1` in ambient dimensions `N = 0` and
     `N = 1`, wiring `mvPoly1ToPoly` directly into `componentBound_signCell1D` and
     `root_finset_card_le`.
   - Proves **unconditionally** (`milnorThomRealBound_of_pureRealVarietyBound`) that for every
     `d ≥ 2`, `MilnorThomRealBound d` reduces with **zero degree blow-up** (`max(2, d) = d`) to
     pure real algebraic varieties (`PureRealVarietyBound d`, with `pos = []`) via finite-witness
     minimum-slack lifting `t_j^2 - (q_j(x) - ε) = 0`.
   - Proves **unconditionally** (`pureRealVarietyBound_of_singleNonnegPolyBound`,
     `milnorThomRealBound_of_singleNonnegPolyBound`) that `MilnorThomRealBound d` reduces further to
     the zero locus `{F(x) = 0}` of a **single** nonnegative polynomial `F = ∑ p_i^2` of degree
     `≤ 2 * d`, isolating the exact multivariable smooth Morse/Sard/Bézout/semialgebraic
     local-connectivity boundary (`RealMorseBezoutInterface`) outside current Mathlib.

2. **Pfaffian Chains, Analytic Sigmoid/Arctan ODEs, & 1D Pfaffian Root Bounds (`Section 2`):**
   - Formalizes triangular Pfaffian chains `PfaffianChain n r α` via `HasFDerivAt` on `ℝ^n`, and
     proves **unconditionally** that `Real.exp (w · x)` (`r = 1, α = 1`), the logistic sigmoid
     `σ(t) = (1 + e^{-t})⁻¹` (`σ' = σ (1 - σ)`, `r = 1, α = 2`), and `(1 + x²)⁻¹, arctan x`
     (`r = 2, α = 3`) form valid Pfaffian chains.
   - Proves **unconditionally** (`expPolySum_roots_card_le`) via iterated Rolle differentiation
     that any nonzero `m`-term exponential-polynomial `∑_{j=1}^m P_j(x) e^{α_j x}` of degree `≤ D`
     with distinct frequencies `α_j` has at most `m * (D + 1) - 1` real roots, and deduces
     **unconditionally** (`polySigmoid1D_roots_card_le`) the `(d + 1) * (D + 1) - 1` real-root
     bound for any nonzero polynomial `P(x, σ(x))` of `x`-degree `≤ D` and `σ`-degree `≤ d`.

3. **Gabrielov–Vorobjov (`GV '04/'05`) & Zell (`'04`) Sub-Pfaffian Betti Hierarchy (`Section 3`):**
   - Formalizes `SemiPfaffianCell` and coordinate-projected `SubPfaffianSet`, proving
     unconditional projection component transfer (`componentBound_subPfaffian_proj`).
   - Formalizes `gv05QFSemialgebraicBound` (`(C · k · 2d)^n` for quantifier-free sets) and
     `gv04SubPfaffianBettiBound` (`s^n 2^{r(r-1)/2} (c · (nβ + min(n, r) α))^{n+r}`), proving
     unconditionally (`gv05_beats_milnorThom_large_k`) that for fixed `n, d`, `GV '05` strictly
     beats `MilnorThom`'s `d (2d - 1)^{n + k - 1}` once constraint count `k` grows, backed by
     choice-free `decide` witnesses.

## References & Prior Art

- Andrei Gabrielov and Nicolai Vorobjov (2004), *"Complexity of computations with Pfaffian and
  Noetherian functions"*, in *Normal Forms, Bifurcations and Finiteness Problems in Differential
  Equations*, NATO Sci. Ser. II Math. Phys. Chem. 137, Kluwer, pp. 211–250
  (`doi:10.1007/978-94-007-1025-2_5`).
- Andrei Gabrielov and Nicolai Vorobjov (2005), *"Betti numbers of semialgebraic sets defined by
  quantifier-free formulae"*, *Discrete Comput. Geom.* 33(3):395–401
  (`doi:10.1007/s00454-004-1105-7`).
- Thierry Zell (2004), *"Betti numbers of semi-Pfaffian sets"*, *J. London Math. Soc.*
  69(2):345–359 (`doi:10.1112/s0024610703004939`).
- Cleanly partitioned from `https://github.com/cslib-community/cslib-frontier`
  (`KoiranSequence.lean`, `ClosedWronskian.lean`, `DualVCDimension.lean`, `Pfaffian/Wick.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GabrielovVorobjovSubPfaffianBettiCore

open scoped BigOperators
open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore
open PNP.BenOr83ElementDistinctnessLBTheorem
open PNP.KhovanskiiBihanSottileFewnomialCore

/-! ## Section 1: Unconditional `N = 0, 1` Discharges & Semialgebraic Reduction of `MilnorThomRealBound` -/

section MilnorThomReduction

/-- Ring homomorphism converting a univariate multivariate polynomial `MvPolynomial (Fin 1) ℝ`
into a `Polynomial ℝ`. -/
noncomputable def mvPoly1ToPoly (p : MvPolynomial (Fin 1) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) p

/-- Evaluating `mvPoly1ToPoly p` at `t : ℝ` coincides with `MvPolynomial.eval (fun _ => t) p`. -/
theorem mvPoly1ToPoly_eval (p : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (mvPoly1ToPoly p).eval t = MvPolynomial.eval (fun _ => t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvPoly1ToPoly]
  | add p q hp hq =>
      unfold mvPoly1ToPoly at hp hq ⊢
      rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, mvPoly1ToPoly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        Polynomial.eval_mul, Polynomial.eval_X, MvPolynomial.eval_X] at hp ⊢
      rw [hp]

/-- Total degree bounds the univariate polynomial degree under `mvPoly1ToPoly`. -/
theorem natDegree_mvPoly1ToPoly_le (p : MvPolynomial (Fin 1) ℝ) :
    (mvPoly1ToPoly p).natDegree ≤ p.totalDegree := by
  classical
  have heq : mvPoly1ToPoly p =
      ∑ s ∈ p.support, Polynomial.C (p.coeff s) * Polynomial.X ^ (s 0) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, mvPoly1ToPoly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [heq]
  refine le_trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_) (le_refl _)
  have hmul : (Polynomial.C (p.coeff s) * Polynomial.X ^ (s 0)).natDegree ≤ s 0 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp [Polynomial.natDegree_C]
  have hsle : s 0 ≤ p.totalDegree := by
    have hsum : s 0 ≤ s.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp
    exact le_trans hsum (Finset.le_sup (f := fun m : Fin 1 →₀ ℕ => m.sum fun _ e => e) hs)
  exact le_trans hmul hsle

-- Arithmetic helper for `N = 1`: `r * d + 1 ≤ d * (2 * d - 1) ^ r` when `d ≥ 2` and `r ≥ 1`.
private theorem oneD_signCell_le_milnorThom {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    r * d + 1 ≤ d * (2 * d - 1) ^ r := by
  have hpow : 2 * r + 1 ≤ (2 * d - 1) ^ r := by
    have hbase : 3 ≤ 2 * d - 1 := by omega
    have h3 : 2 * r + 1 ≤ 3 ^ r := by
      induction r with
      | zero => omega
      | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · norm_num
          · have ih' := ih hk
            rw [Nat.pow_succ]
            omega
    exact le_trans h3 (Nat.pow_le_pow_left hbase r)
  have hmul : d * (2 * r + 1) ≤ d * (2 * d - 1) ^ r := Nat.mul_le_mul_left d hpow
  nlinarith

/-- **Unconditional `N = 0` Discharge of `MilnorThomRealBound d` (`∀ d ≥ 1`):**
in `0`-dimensional Euclidean space `ℝ⁰` (a subsingleton), every sign cell has `≤ 1` component,
which is bounded by `d * (2 * d - 1) ^ (0 + r - 1)`. -/
theorem milnorThomRealBound_dim_zero {d : ℕ} (hd : 1 ≤ d) (c : SignCell ℝ 0) :
    ComponentBound c.region (d * (2 * d - 1) ^ (0 + c.pos.length - 1)) := by
  have h1 : ComponentBound c.region 1 := by
    intro S _
    by_contra hgt
    have hlt : 1 < S.card := Nat.lt_of_not_le hgt
    obtain ⟨x, _, y, _, hne⟩ := Finset.one_lt_card.mp hlt
    exact hne (Subsingleton.elim x y)
  have hge1 : 1 ≤ d * (2 * d - 1) ^ (0 + c.pos.length - 1) := by
    have hbase : 1 ≤ 2 * d - 1 := by omega
    have hp : 1 ≤ (2 * d - 1) ^ (0 + c.pos.length - 1) := Nat.one_le_pow _ _ hbase
    exact le_trans hd (Nat.le_mul_of_pos_right d hp)
  exact componentBound_mono_bound hge1 h1

/-- **Unconditional `N = 1` Discharge of `MilnorThomRealBound d` (`∀ d ≥ 1`):**
every degree-`≤ d` univariate sign cell in `ℝ¹` unconditionally satisfies the full
Oleinik–Petrovskii–Thom–Milnor bound `d * (2 * d - 1) ^ (1 + c.pos.length - 1)`. -/
theorem milnorThomRealBound_dim_one {d : ℕ} (hd : 1 ≤ d) (c : SignCell ℝ 1)
    (hdeg : c.maxDegree ≤ d) :
    ComponentBound c.region (d * (2 * d - 1) ^ (1 + c.pos.length - 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa using milnorThomRealBound_one.bound c hdeg
  · have hd2 : 2 ≤ d := by omega
    rw [SignCell.maxDegree_le_iff] at hdeg
    let eqs1 : List (Polynomial ℝ) := c.eqs.map mvPoly1ToPoly
    let pos1 : List (Polynomial ℝ) := c.pos.map mvPoly1ToPoly
    let e : ℝ ≃ (Fin 1 → ℝ) :=
      { toFun := fun t _ => t
        invFun := fun x => x 0
        left_inv := fun _ => rfl
        right_inv := fun x => by ext i; rw [Subsingleton.elim i 0] }
    have he_cont : Continuous e := continuous_pi fun _ => continuous_id
    have hRegionEq : c.region = e '' signCell1DRegion eqs1 pos1 := by
      ext x
      simp only [Set.mem_image, SignCell.region, signCell1DRegion, eqs1, pos1, List.mem_map,
        Set.mem_ofPred_eq]
      constructor
      · intro ⟨hEq, hPos⟩
        refine ⟨x 0, ⟨?_, ?_⟩, e.apply_symm_apply x⟩
        · rintro p ⟨p₀, hp₀, rfl⟩
          rw [mvPoly1ToPoly_eval]
          have hx0 : (fun _ : Fin 1 => x 0) = x := by ext i; rw [Subsingleton.elim i 0]
          rw [hx0]
          exact hEq p₀ hp₀
        · rintro q ⟨q₀, hq₀, rfl⟩
          rw [mvPoly1ToPoly_eval]
          have hx0 : (fun _ : Fin 1 => x 0) = x := by ext i; rw [Subsingleton.elim i 0]
          rw [hx0]
          exact hPos q₀ hq₀
      · rintro ⟨t, ⟨hEq1, hPos1⟩, rfl⟩
        have heq : e t = fun _ => t := rfl
        refine ⟨fun p hp => ?_, fun q hq => ?_⟩
        · rw [heq, ← mvPoly1ToPoly_eval p t]
          exact hEq1 _ ⟨p, hp, rfl⟩
        · rw [heq, ← mvPoly1ToPoly_eval q t]
          exact hPos1 _ ⟨q, hq, rfl⟩
    rw [hRegionEq]
    apply componentBound_image_continuous he_cont
    by_cases hNz : ∃ p ∈ eqs1, p ≠ 0
    · obtain ⟨p, hpMem, hpNz⟩ := hNz
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hpMem
      have hB : ComponentBound (signCell1DRegion eqs1 pos1) d := by
        intro S ⟨hmem, _⟩
        have hSroots : ∀ t ∈ S, (mvPoly1ToPoly p₀).eval t = 0 :=
          fun t ht => (hmem t ht).1 _ (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩)
        exact le_trans (root_finset_card_le hpNz hSroots)
          (le_trans (natDegree_mvPoly1ToPoly_le p₀) (hdeg.1 p₀ hp₀))
      have hmono : d ≤ d * (2 * d - 1) ^ (1 + c.pos.length - 1) :=
        Nat.le_mul_of_pos_right d (Nat.one_le_pow _ _ (by omega))
      exact componentBound_mono_bound hmono hB
    · push Not at hNz
      by_cases hr0 : c.pos.length = 0
      · have hposNil : pos1 = [] := by
          simp [pos1, List.length_eq_zero_iff.mp hr0]
        have hconv : Convex ℝ (signCell1DRegion eqs1 pos1) := by
          have hUniv : signCell1DRegion eqs1 pos1 = Set.univ := by
            ext t
            simp only [signCell1DRegion, hposNil, List.not_mem_nil, false_implies,
              implies_true, and_true, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
            intro p hp
            rw [hNz p hp, Polynomial.eval_zero]
          rw [hUniv]
          exact convex_univ
        have hmono : 1 ≤ d * (2 * d - 1) ^ (1 + c.pos.length - 1) := by
          have hbase : 1 ≤ 2 * d - 1 := by omega
          exact le_trans hd (Nat.le_mul_of_pos_right d (Nat.one_le_pow _ _ hbase))
        exact componentBound_mono_bound hmono (componentBound_of_convex hconv)
      · have hr1 : 1 ≤ c.pos.length := Nat.pos_of_ne_zero hr0
        have hposDeg : ∀ q ∈ pos1, q.natDegree ≤ d := by
          intro q hq
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact le_trans (natDegree_mvPoly1ToPoly_le q₀) (hdeg.2 q₀ hq₀)
        have hEqZ : signCell1DRegion eqs1 pos1 = signCell1DRegion [] pos1 := by
          ext t
          simp only [signCell1DRegion, List.not_mem_nil, false_implies, implies_true, true_and,
            Set.mem_ofPred_eq]
          exact ⟨fun h => h.2, fun h => ⟨fun p hp => by rw [hNz p hp, Polynomial.eval_zero], h⟩⟩
        rw [hEqZ]
        have h1d' := componentBound_signCell1D [] pos1 d (by simp) hposDeg
        have hlen : pos1.length = c.pos.length := List.length_map _
        simp only [List.length_nil, zero_add, hlen] at h1d'
        have hmono : c.pos.length * d + 1 ≤ d * (2 * d - 1) ^ (1 + c.pos.length - 1) := by
          have hexp : 1 + c.pos.length - 1 = c.pos.length := by omega
          rw [hexp]
          exact oneD_signCell_le_milnorThom hd2 hr1
        exact componentBound_mono_bound hmono h1d'

/-- **Pure Real Algebraic Variety Bound (`PureRealVarietyBound d`):**
Every real algebraic variety `{x ∈ ℝ^N | ∀ p ∈ eqs, p(x) = 0}` defined by polynomials of degree
`≤ d` has at most `d * (2 * d - 1) ^ (N - 1)` path-connected components. -/
def PureRealVarietyBound (d : ℕ) : Prop :=
  ∀ {N : ℕ} (eqs : List (MvPolynomial (Fin N) ℝ)),
    (∀ p ∈ eqs, p.totalDegree ≤ d) →
    ComponentBound {x : Fin N → ℝ | ∀ p ∈ eqs, MvPolynomial.eval x p = 0}
      (d * (2 * d - 1) ^ (N - 1))

/-- **Single Nonnegative Polynomial Hypersurface Bound (`SingleNonnegPolyBound d`):**
Every real zero locus `{x ∈ ℝ^N | F(x) = 0}` of a single everywhere-nonnegative polynomial `F` of
degree `≤ 2 * d` has at most `d * (2 * d - 1) ^ (N - 1)` path-connected components (Milnor 1964
Theorem 2, halving the critical-point Bézout bound `2d · (2d - 1)^{N - 1}`). -/
def SingleNonnegPolyBound (d : ℕ) : Prop :=
  ∀ {N : ℕ} (F : MvPolynomial (Fin N) ℝ),
    F.totalDegree ≤ 2 * d →
    (∀ x : Fin N → ℝ, 0 ≤ MvPolynomial.eval x F) →
    ComponentBound {x : Fin N → ℝ | MvPolynomial.eval x F = 0}
      (d * (2 * d - 1) ^ (N - 1))

-- Helper: totalDegree of a polynomial squared is at most twice its totalDegree.
private theorem totalDegree_sq_le {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    (p ^ 2).totalDegree ≤ 2 * p.totalDegree := by
  rw [pow_two]
  have h := MvPolynomial.totalDegree_mul p p
  omega

/-- **Unconditional Sum-of-Squares Reduction (`pureRealVarietyBound_of_singleNonnegPolyBound`):**
For every `d : ℕ`, `SingleNonnegPolyBound d` implies `PureRealVarietyBound d` via the sum of
squares `F = ∑ p ∈ eqs, p ^ 2` (total degree `≤ 2 * d`). -/
theorem pureRealVarietyBound_of_singleNonnegPolyBound {d : ℕ} (hS : SingleNonnegPolyBound d) :
    PureRealVarietyBound d := by
  intro N eqs hdeg
  let F : MvPolynomial (Fin N) ℝ := (eqs.map (· ^ 2)).sum
  have hFdeg : F.totalDegree ≤ 2 * d := by
    dsimp only [F]
    induction eqs with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : (p ^ 2).totalDegree ≤ 2 * d :=
          le_trans (totalDegree_sq_le p) (Nat.mul_le_mul_left 2 (hdeg p List.mem_cons_self))
        have h2 : ((ps.map (· ^ 2)).sum).totalDegree ≤ 2 * d :=
          ih fun q hq => hdeg q (List.mem_cons_of_mem _ hq)
        exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)
  have hFnn : ∀ x : Fin N → ℝ, 0 ≤ MvPolynomial.eval x F := by
    intro x
    dsimp only [F]
    clear hFdeg
    induction eqs with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_pow]
        have hsq : 0 ≤ (MvPolynomial.eval x p) ^ 2 := sq_nonneg _
        have hps : 0 ≤ MvPolynomial.eval x (ps.map (· ^ 2)).sum :=
          ih fun q hq => hdeg q (List.mem_cons_of_mem _ hq)
        exact add_nonneg hsq hps
  have hZeq : {x : Fin N → ℝ | ∀ p ∈ eqs, MvPolynomial.eval x p = 0} =
      {x : Fin N → ℝ | MvPolynomial.eval x F = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hevalF : MvPolynomial.eval x F = (eqs.map fun p => (MvPolynomial.eval x p) ^ 2).sum := by
      dsimp only [F]
      clear hFdeg hFnn
      induction eqs with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, map_add, map_pow]
          rw [ih fun q hq => hdeg q (List.mem_cons_of_mem _ hq)]
    have hsumZero : ∀ ps : List (MvPolynomial (Fin N) ℝ),
        (ps.map fun p => (MvPolynomial.eval x p) ^ 2).sum = 0 ↔
        ∀ p ∈ ps, MvPolynomial.eval x p = 0 := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
          have h1 : 0 ≤ (MvPolynomial.eval x p) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (ps.map fun q => (MvPolynomial.eval x q) ^ 2).sum :=
            List.sum_nonneg fun y hy => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
              exact sq_nonneg _
          constructor
          · intro hadd
            have hp0 : (MvPolynomial.eval x p) ^ 2 = 0 := by linarith
            have hps0 : (ps.map fun q => (MvPolynomial.eval x q) ^ 2).sum = 0 := by linarith
            exact ⟨sq_eq_zero_iff.mp hp0, ih.mp hps0⟩
          · rintro ⟨hp, hps⟩
            rw [hp, ih.mpr hps]
            ring
    rw [hevalF]
    exact (hsumZero eqs).symm
  rw [hZeq]
  exact hS F hFdeg hFnn

-- Helper: finite positive lower bound for `q(x)` over a nonempty finite set `S` and nonempty list `pos`.
private theorem exists_min_pos_slack {N : ℕ} (S : Finset (Fin N → ℝ)) (hSne : S.Nonempty)
    (pos : List (MvPolynomial (Fin N) ℝ)) (hposne : pos ≠ [])
    (hpos : ∀ x ∈ S, ∀ q ∈ pos, 0 < MvPolynomial.eval x q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ q ∈ pos, ε ≤ MvPolynomial.eval x q := by
  classical
  let vals : Finset ℝ := S.biUnion fun x => pos.toFinset.image fun q => MvPolynomial.eval x q
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨q₀, hq₀_mem⟩ := List.exists_mem_of_ne_nil pos hposne
  have hvals_ne : vals.Nonempty := by
    refine ⟨MvPolynomial.eval x₀ q₀, Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_image.mpr ?_⟩⟩
    exact ⟨q₀, List.mem_toFinset.mpr hq₀_mem, rfl⟩
  let ε := vals.min' hvals_ne
  refine ⟨ε, ?_, ?_⟩
  · have hmem := Finset.min'_mem vals hvals_ne
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨q, qmem, hEq⟩ := Finset.mem_image.mp hy
    change 0 < vals.min' hvals_ne
    rw [← hEq]
    exact hpos x hx q (List.mem_toFinset.mp qmem)
  · intro x hx q hq
    apply Finset.min'_le
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, rfl⟩⟩

/-- **Unconditional Degree-Preserving Semialgebraic Reduction (`milnorThomRealBound_of_pureRealVarietyBound`):**
For every `d ≥ 2`, `PureRealVarietyBound d` unconditionally implies `MilnorThomRealBound d`!
Unlike squaring `t_j^2 * g_j(x) - 1 = 0` (which doubles degree `d ↦ d + 2`), lifting via the
finite-witness minimum slack `ε > 0` and `t_j^2 - (q_j(x) - ε) = 0` strictly preserves total
degree `max 2 d = d`. -/
theorem milnorThomRealBound_of_pureRealVarietyBound {d : ℕ} (hd : 2 ≤ d)
    (hV : PureRealVarietyBound d) : MilnorThomRealBound d where
  bound := by
    classical
    intro N c hc S ⟨hmem, hsep⟩
    by_cases hSne : S = ∅
    · simp [hSne]
    · have hS_nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
      rw [SignCell.maxDegree_le_iff] at hc
      by_cases hposNil : c.pos = []
      · have hVeq : c.region = {x : Fin N → ℝ | ∀ p ∈ c.eqs, MvPolynomial.eval x p = 0} := by
          ext x
          simp [SignCell.region, hposNil]
        have hSsepV : IsPathSeparated {x : Fin N → ℝ | ∀ p ∈ c.eqs, MvPolynomial.eval x p = 0} S := by
          rw [← hVeq]
          exact ⟨hmem, hsep⟩
        have hB := hV c.eqs hc.1 S hSsepV
        simpa [hposNil] using hB
      · obtain ⟨ε, _, hεle⟩ :=
          exists_min_pos_slack S hS_nonempty c.pos hposNil fun x hx q hq => (hmem x hx).2 q hq
        let r := c.pos.length
        let eqsEps : List (MvPolynomial (Fin (N + r)) ℝ) :=
          c.eqs.map (MvPolynomial.rename (Fin.castAdd r)) ++
          (List.finRange r).map fun j =>
            (MvPolynomial.X (Fin.natAdd N j)) ^ 2 -
              (MvPolynomial.rename (Fin.castAdd r) (c.pos[j.val]) - MvPolynomial.C ε)
        have hdegEps : ∀ p ∈ eqsEps, p.totalDegree ≤ d := by
          intro p hp
          simp only [eqsEps, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨q, hq, rfl⟩ | ⟨j, -, rfl⟩
          · exact le_trans (MvPolynomial.totalDegree_rename_le _ q) (hc.1 q hq)
          · have hX2 : ((MvPolynomial.X (Fin.natAdd N j) : MvPolynomial (Fin (N + r)) ℝ) ^ 2).totalDegree ≤ 2 :=
              le_trans (MvPolynomial.totalDegree_pow _ 2) (by rw [MvPolynomial.totalDegree_X])
            have hq : (MvPolynomial.rename (Fin.castAdd r) (c.pos[j.val])).totalDegree ≤ d :=
              le_trans (MvPolynomial.totalDegree_rename_le _ _) (hc.2 _ (List.getElem_mem j.isLt))
            have hC : (MvPolynomial.C ε : MvPolynomial (Fin (N + r)) ℝ).totalDegree ≤ d := by
              simp [MvPolynomial.totalDegree_C]
            have hsub1 : (MvPolynomial.rename (Fin.castAdd r) (c.pos[j.val]) - MvPolynomial.C ε).totalDegree ≤ d :=
              le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hq hC)
            exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (le_trans hX2 hd) hsub1)
        let VEps : Set (Fin (N + r) → ℝ) := {y | ∀ p ∈ eqsEps, MvPolynomial.eval y p = 0}
        have hprojSub : projLE (Nat.le_add_right N r) '' VEps ⊆ c.region := by
          rintro _ ⟨y, hy, rfl⟩
          have hren : ∀ q : MvPolynomial (Fin N) ℝ,
              MvPolynomial.eval y (MvPolynomial.rename (Fin.castAdd r) q) =
                MvPolynomial.eval (projLE (Nat.le_add_right N r) y) q := by
            intro q
            rw [MvPolynomial.eval_rename]
            rfl
          refine ⟨fun p hp => ?_, fun q hq => ?_⟩
          · have hp' : MvPolynomial.rename (Fin.castAdd r) p ∈ eqsEps :=
              List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
            have h0 := hy _ hp'
            rwa [hren p] at h0
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
            let j : Fin r := ⟨idx, hidx⟩
            have hq' : (MvPolynomial.X (Fin.natAdd N j)) ^ 2 -
                (MvPolynomial.rename (Fin.castAdd r) (c.pos[j.val]) - MvPolynomial.C ε) ∈ eqsEps :=
              List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            have h0 := hy _ hq'
            simp only [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, hren,
              sub_eq_zero] at h0
            have hsq : 0 ≤ (y (Fin.natAdd N j)) ^ 2 := sq_nonneg _
            linarith
        let lift : (Fin N → ℝ) → (Fin (N + r) → ℝ) := fun x k =>
          if hk : k.val < N then x ⟨k.val, hk⟩
          else Real.sqrt (MvPolynomial.eval x (c.pos[k.val - N]'(by omega)) - ε)
        have hproj_lift : ∀ x, projLE (Nat.le_add_right N r) (lift x) = x := by
          intro x
          ext i
          simp [projLE, lift, i.isLt]
        have hLiftMem : ∀ x ∈ S, lift x ∈ VEps := by
          intro x hx p hp
          simp only [eqsEps, List.mem_append, List.mem_map] at hp
          have hren : ∀ q : MvPolynomial (Fin N) ℝ,
              MvPolynomial.eval (lift x) (MvPolynomial.rename (Fin.castAdd r) q) =
                MvPolynomial.eval x q := by
            intro q
            rw [MvPolynomial.eval_rename]
            have hfn : lift x ∘ Fin.castAdd r = x := by
              funext i
              simp [Function.comp, lift, i.isLt]
            rw [hfn]
          rcases hp with ⟨q, hq, rfl⟩ | ⟨j, -, rfl⟩
          · rw [hren q, (hmem x hx).1 q hq]
          · simp only [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, hren]
            have hnn : 0 ≤ MvPolynomial.eval x (c.pos[j.val]) - ε := by
              have := hεle x hx (c.pos[j.val]) (List.getElem_mem j.isLt)
              linarith
            have hly : lift x (Fin.natAdd N j) =
                Real.sqrt (MvPolynomial.eval x (c.pos[j.val]) - ε) := by
              simp only [lift, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right N j.val), ↓reduceDIte,
                Nat.add_sub_cancel_left]
            rw [hly, Real.sq_sqrt hnn, sub_self]
        let T : Finset (Fin (N + r) → ℝ) := S.image lift
        have hinj : Set.InjOn lift (S : Set (Fin N → ℝ)) := by
          intro x₁ _ x₂ _ hEq
          calc
            x₁ = projLE (Nat.le_add_right N r) (lift x₁) := (hproj_lift x₁).symm
            _ = projLE (Nat.le_add_right N r) (lift x₂) := by rw [hEq]
            _ = x₂ := hproj_lift x₂
        have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
        have hTsep : IsPathSeparated VEps T := by
          refine ⟨fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ hne hjoin => ?_⟩
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            exact hLiftMem x hx
          · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
            have hxne : x₁ ≠ x₂ := fun h => hne (congrArg lift h)
            have hjoinProj : JoinedIn (projLE (Nat.le_add_right N r) '' VEps)
                (projLE (Nat.le_add_right N r) (lift x₁))
                (projLE (Nat.le_add_right N r) (lift x₂)) :=
              hjoin.map (continuous_projLE (Nat.le_add_right N r)).continuousOn
            rw [hproj_lift x₁, hproj_lift x₂] at hjoinProj
            exact hsep x₁ hx₁ x₂ hx₂ hxne (hjoinProj.mono hprojSub)
        rw [← hTcard]
        exact hV eqsEps hdegEps T hTsep

/-- **Unconditional Single-Hypersurface to Semialgebraic Reduction:**
for every `d ≥ 1`, `SingleNonnegPolyBound d` implies `MilnorThomRealBound d` (`d = 1` proved
unconditionally by affine convexity; `d ≥ 2` reduced via `ε`-slack lifting and sums of squares).
-/
theorem milnorThomRealBound_of_singleNonnegPolyBound {d : ℕ} (hd : 1 ≤ d)
    (hS : SingleNonnegPolyBound d) : MilnorThomRealBound d := by
  by_cases hd1 : d = 1
  · subst hd1
    exact milnorThomRealBound_one
  · exact milnorThomRealBound_of_pureRealVarietyBound (by omega)
      (pureRealVarietyBound_of_singleNonnegPolyBound hS)

/-- **Smooth Morse–Sard / Bézout / Semialgebraic Stratification Boundary (`RealMorseBezoutInterface`):**
Packages the multivariable (`N ≥ 2, d ≥ 2`) real algebraic topology theorem (Oleinik–Petrovskii
1949 / Thom 1965 / Milnor 1964 Theorem 2): for every nonnegative polynomial `F` of degree `≤ 2 * d`
in `ℝ^N`, `#β₀({F = 0}) ≤ d * (2 * d - 1) ^ (N - 1)`. Smooth Morse–Sard theory, multivariable
Bézout root counting, and semialgebraic curve selection (`Connected = PathConnected` for real
varieties) are outside current Mathlib, so this boundary is recorded explicitly. -/
def RealMorseBezoutInterface : Prop :=
  ∀ d : ℕ, 2 ≤ d → SingleNonnegPolyBound d

/-- Discharges `MilnorThomRealBound d` (`∀ d ≥ 1`) directly from `RealMorseBezoutInterface` (with
`d = 1` and dimensions `N = 0, 1` proved unconditionally independent of the interface). -/
theorem milnorThomRealBound_of_interface (hInt : RealMorseBezoutInterface) {d : ℕ} (hd : 1 ≤ d) :
    MilnorThomRealBound d := by
  by_cases hd1 : d = 1
  · subst hd1
    exact milnorThomRealBound_one
  · exact milnorThomRealBound_of_singleNonnegPolyBound hd (hInt d (by omega))

/-- Discharges Ben-Or's general division-free and division-equipped `ACT` bounds and
Element-Distinctness / Knapsack lower bounds under `RealMorseBezoutInterface`. -/
theorem benOr83_act_suite_of_interface (hInt : RealMorseBezoutInterface) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) :
    ComponentBound T.acceptSet (3 ^ (n + 3 * T.depth)) ∧
    ComponentBound T.acceptSetᶜ (3 ^ (n + 3 * T.depth)) ∧
    (2 ≤ n → T.acceptSet = elementDistinctnessSet n →
      (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ)) ∧
    (T.acceptSet = knapsackSet n →
      ((((n / 2) ^ 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ)) := by
  have hMT2 : MilnorThomRealBound 2 := milnorThomRealBound_of_interface hInt (by omega)
  exact ⟨act_general_componentBound hMT2 hn T hwd,
    act_general_compl_componentBound hMT2 hn T hwd,
    fun hn2 hED => elementDistinctness_act_general_lb hMT2 hn2 T hwd hED,
    fun hKS => knapsack_act_general_lb hMT2 hn T hwd hKS⟩

end MilnorThomReduction

/-! ## Section 2: Pfaffian Chains, Sigmoid ODEs, & Unconditional 1D Exponential-Polynomial Bounds -/

section PfaffianChains

/-- A **Pfaffian chain** of length `r` and degree `≤ α` on `ℝ^n`: functions `f : Fin r → (Fin n → ℝ) → ℝ`
that are differentiable everywhere on `ℝ^n` and whose partial derivatives satisfy triangular
polynomial equations `∂_{k} f_i(x) = P_{i,k}(x_0, ..., x_{n-1}, f_0(x), ..., f_i(x))` of total
degree `≤ α`. -/
structure PfaffianChain (n r α : ℕ) where
  -- Chain member functions on `ℝ^n`.
  fn : Fin r → (Fin n → ℝ) → ℝ
  -- Polynomials defining each partial derivative `∂_k f_i`.
  pde : Fin r → Fin n → MvPolynomial (Fin (n + r)) ℝ
  -- Triangularity: `pde i k` depends only on input variables `< n` and chain functions `≤ i`.
  triangular : ∀ (i : Fin r) (k : Fin n) (s : Fin (n + r) →₀ ℕ),
    s ∈ (pde i k).support → ∀ j : Fin r, i < j → s (Fin.natAdd n j) = 0
  -- Degree bound on the defining PDE polynomials.
  deg_le : ∀ (i : Fin r) (k : Fin n), (pde i k).totalDegree ≤ α
  -- Exact Fréchet differentiability and PDE satisfaction at every `x : Fin n → ℝ`.
  hasDeriv : ∀ (i : Fin r) (x : Fin n → ℝ),
    ∃ df : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fn i) df x ∧
      ∀ k : Fin n,
        df (Pi.single k 1) = MvPolynomial.eval (Fin.append x fun j => fn j x) (pde i k)

/-- Exponential Pfaffian chain `f(x) = exp (∑ k, w k * x k)` of length `r = 1` and degree `α = 1`.
-/
noncomputable def expPfaffianChain (n : ℕ) (w : Fin n → ℝ) : PfaffianChain n 1 1 where
  fn := fun _ x => Real.exp (∑ k : Fin n, w k * x k)
  pde := fun _ k => MvPolynomial.C (w k) * MvPolynomial.X (Fin.natAdd n 0)
  triangular := fun i _ _ _ j hj => by
    fin_cases i; fin_cases j; simp at hj
  deg_le := fun _ k => by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  hasDeriv := fun _ x => by
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ k : Fin n, w k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
    have hLval : ∀ y : Fin n → ℝ, L y = ∑ k : Fin n, w k * y k := by
      intro y
      simp [L, smul_eq_mul]
    have hL : HasFDerivAt (fun y : Fin n → ℝ => ∑ k : Fin n, w k * y k) L x := by
      have hfun : (fun y : Fin n → ℝ => ∑ k : Fin n, w k * y k) = L := (funext hLval).symm
      rw [hfun]
      exact L.hasFDerivAt
    have hexp : HasFDerivAt (fun y : Fin n → ℝ => Real.exp (∑ k : Fin n, w k * y k))
        (Real.exp (∑ k : Fin n, w k * x k) • L) x := hL.exp
    refine ⟨Real.exp (∑ k : Fin n, w k * x k) • L, hexp, fun k => ?_⟩
    have hLk : L (Pi.single k 1) = w k := by
      simp [L, ContinuousLinearMap.proj_apply, Pi.single_apply, Finset.sum_ite_eq']
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLk, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.append_right]
    ring

/-- The logistic sigmoid activation `σ(t) = (1 + exp (-t))⁻¹`. -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

/-- Strict positivity `0 < σ(t)` and upper bound `σ(t) < 1` for all `t : ℝ`. -/
theorem logisticSigmoid_bounds (t : ℝ) :
    0 < logisticSigmoid t ∧ logisticSigmoid t < 1 := by
  unfold logisticSigmoid
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hden : 1 < 1 + Real.exp (-t) := by linarith
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  exact inv_lt_one_of_one_lt₀ hden

/-- Exact Riccati/Pfaffian ODE identity for the logistic sigmoid: `σ'(t) = σ(t) * (1 - σ(t))`. -/
theorem hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid t * (1 - logisticSigmoid t)) t := by
  unfold logisticSigmoid
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := hneg.exp
  have hden : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    hexp.const_add 1
  have hne : 1 + Real.exp (-t) ≠ 0 := by
    have := Real.exp_pos (-t)
    linarith
  have hinv := hden.inv hne
  convert hinv using 1
  field_simp [hne]
  ring

/-- Logistic sigmoid expressed cleanly as a rational function of `Real.exp t`:
`σ(t) = exp t / (1 + exp t)`. -/
theorem logisticSigmoid_eq_exp_div (t : ℝ) :
    logisticSigmoid t = Real.exp t / (1 + Real.exp t) := by
  unfold logisticSigmoid
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hexp_neg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hden : 1 + Real.exp t ≠ 0 := by positivity
  rw [hexp_neg]
  field_simp [hexp, hden]
  ring

/-- Logistic sigmoid Pfaffian chain `f(x) = σ(∑ k, w k * x k + b)` of length `r = 1` and degree
`α = 2` (`∂_k f = w_k * f * (1 - f)`). -/
noncomputable def sigmoidPfaffianChain (n : ℕ) (w : Fin n → ℝ) (b : ℝ) :
    PfaffianChain n 1 2 where
  fn := fun _ x => logisticSigmoid (∑ k : Fin n, w k * x k + b)
  pde := fun _ k =>
    MvPolynomial.C (w k) * MvPolynomial.X (Fin.natAdd n 0) * (1 - MvPolynomial.X (Fin.natAdd n 0))
  triangular := fun i _ _ _ j hj => by
    fin_cases i; fin_cases j; simp at hj
  deg_le := fun _ k => by
    have h1 : (MvPolynomial.C (w k) *
        (MvPolynomial.X (Fin.natAdd n 0) : MvPolynomial (Fin (n + 1)) ℝ)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    have h2 : (1 - (MvPolynomial.X (Fin.natAdd n 0) :
        MvPolynomial (Fin (n + 1)) ℝ)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
      simp [MvPolynomial.totalDegree_X]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    omega
  hasDeriv := fun _ x => by
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ k : Fin n, w k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
    have hLval : ∀ y : Fin n → ℝ, L y = ∑ k : Fin n, w k * y k := by
      intro y
      simp [L, smul_eq_mul]
    have hL : HasFDerivAt (fun y : Fin n → ℝ => ∑ k : Fin n, w k * y k + b) L x := by
      have hfun : (fun y : Fin n → ℝ => ∑ k : Fin n, w k * y k) = L := (funext hLval).symm
      have hsum : HasFDerivAt (fun y : Fin n → ℝ => ∑ k : Fin n, w k * y k) L x := by
        rw [hfun]
        exact L.hasFDerivAt
      exact hsum.add_const b
    let u := ∑ k : Fin n, w k * x k + b
    have hsig : HasDerivAt logisticSigmoid (logisticSigmoid u * (1 - logisticSigmoid u)) u :=
      hasDerivAt_logisticSigmoid u
    have hcomp := hsig.comp_hasFDerivAt x hL
    refine ⟨(logisticSigmoid u * (1 - logisticSigmoid u)) • L, hcomp, fun k => ?_⟩
    have hLk : L (Pi.single k 1) = w k := by
      simp [L, ContinuousLinearMap.proj_apply, Pi.single_apply, Finset.sum_ite_eq']
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLk, map_mul, map_sub,
      map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.append_right, u]
    ring

/-- Arctangent Pfaffian chain on `ℝ¹` (`f₀(x) = (1 + x²)⁻¹`, `f₁(x) = arctan x`) of length `r = 2`
and degree `α = 3`. -/
noncomputable def arctanPfaffianChain : PfaffianChain 1 2 3 where
  fn := fun i x => if i = 0 then (1 + (x 0) ^ 2)⁻¹ else Real.arctan (x 0)
  pde := fun i _ =>
    if i = 0 then -(MvPolynomial.C (2 : ℝ) * (MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2))
    else MvPolynomial.X 1
  triangular := fun i _ s hs j hj => by
    fin_cases i <;> fin_cases j <;> simp at hj ⊢
    · have hs' : s ∈ (-(MvPolynomial.C (2 : ℝ) *
          (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2))).support := by
        simpa using hs
      have hsupp : (-(MvPolynomial.C (2 : ℝ) *
          (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2))).support ⊆
          (MvPolynomial.C (-2 : ℝ) *
            (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2)).support := by
        intro t ht
        have heq : -(MvPolynomial.C (2 : ℝ) *
            (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2)) =
            MvPolynomial.C (-2 : ℝ) *
              (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2) := by
          rw [map_neg, neg_mul]
        rwa [← heq]
      have hm : MvPolynomial.C (-2 : ℝ) *
          (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (-2 : ℝ) := by
        rw [MvPolynomial.X_pow_eq_monomial]
        have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.monomial (Finsupp.single 0 1) 1 :=
          rfl
        rw [hx0, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
      have hmem := MvPolynomial.support_monomial_subset (hm ▸ hsupp hs')
      simp only [Finset.mem_singleton] at hmem
      subst hmem
      simp
  deg_le := fun i _ => by
    fin_cases i
    · change (-(MvPolynomial.C (2 : ℝ) *
          (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2))).totalDegree ≤ 3
      rw [MvPolynomial.totalDegree_neg]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hC : (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 3) ℝ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hX1 : (MvPolynomial.X 0 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 3 := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have h2 := MvPolynomial.totalDegree_pow (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) 2
        simp [MvPolynomial.totalDegree_X] at h2 ⊢
      omega
    · simp [MvPolynomial.totalDegree_X]
  hasDeriv := fun i x => by
    let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
    have hp : HasFDerivAt (fun y : Fin 1 → ℝ => y 0) p x := p.hasFDerivAt
    fin_cases i
    · have hsq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x 0) (x 0) := by
        simpa using ((hasDerivAt_pow 2 (x 0)).const_add 1)
      have hne : 1 + (x 0) ^ 2 ≠ 0 := by positivity
      have hinv := hsq.inv hne
      have hcomp := hinv.comp_hasFDerivAt x hp
      refine ⟨(-(2 * x 0) / (1 + (x 0) ^ 2) ^ 2) • p, hcomp, fun k => ?_⟩
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      have hpk : p (Pi.single 0 1) = 1 := by simp [p]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpk, mul_one, Fin.isValue]
      have happ0 : (Fin.append x fun j : Fin 2 =>
          if j = 0 then (1 + (x 0) ^ 2)⁻¹ else Real.arctan (x 0)) 0 = x 0 := rfl
      have happ1 : (Fin.append x fun j : Fin 2 =>
          if j = 0 then (1 + (x 0) ^ 2)⁻¹ else Real.arctan (x 0)) 1 = (1 + (x 0) ^ 2)⁻¹ := rfl
      change -(2 * x 0) / (1 + (x 0) ^ 2) ^ 2 =
        MvPolynomial.eval (Fin.append x fun j : Fin 2 =>
          if j = 0 then (1 + (x 0) ^ 2)⁻¹ else Real.arctan (x 0))
          (-(MvPolynomial.C (2 : ℝ) * (MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2)))
      simp only [map_neg, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, happ0, happ1]
      field_simp [hne]
    · have hatan : HasDerivAt Real.arctan (1 / (1 + (x 0) ^ 2)) (x 0) := by
        simpa [one_div] using Real.hasDerivAt_arctan (x 0)
      have hcomp := hatan.comp_hasFDerivAt x hp
      refine ⟨(1 / (1 + (x 0) ^ 2)) • p, hcomp, fun k => ?_⟩
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      have hpk : p (Pi.single 0 1) = 1 := by simp [p]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpk, mul_one, Fin.isValue]
      have happ1 : (Fin.append x fun j : Fin 2 =>
          if j = 0 then (1 + (x 0) ^ 2)⁻¹ else Real.arctan (x 0)) 1 = (1 + (x 0) ^ 2)⁻¹ := rfl
      change 1 / (1 + (x 0) ^ 2) =
        MvPolynomial.eval (Fin.append x fun j : Fin 2 =>
          if j = 0 then (1 + (x 0) ^ 2)⁻¹ else Real.arctan (x 0)) (MvPolynomial.X 1)
      simp [happ1]

/-- Evaluation of a 1D exponential-polynomial sum `∑ j : Fin m, (P j).eval x * exp (α j * x)`.
-/
noncomputable def evalExpPolySum {m : ℕ} (P : Fin m → Polynomial ℝ) (α : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin m, (P j).eval x * Real.exp (α j * x)

-- Derivative operator on each polynomial coefficient when differentiating `P(x) * exp(α * x)`.
private noncomputable def expPolyStep (α : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative P + Polynomial.C α * P

private theorem hasDerivAt_poly_mul_exp (P : Polynomial ℝ) (α x : ℝ) :
    HasDerivAt (fun t => P.eval t * Real.exp (α * t))
      ((expPolyStep α P).eval x * Real.exp (α * x)) x := by
  have hp : HasDerivAt (fun t => P.eval t) ((Polynomial.derivative P).eval x) x :=
    P.hasDerivAt x
  have hlin : HasDerivAt (fun t : ℝ => α * t) α x := by
    simpa using (hasDerivAt_id' x).const_mul α
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (α * t)) (Real.exp (α * x) * α) x := hlin.exp
  have hmul := hp.mul hexp
  convert hmul using 1
  unfold expPolyStep
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private theorem natDegree_expPolyStep_le (α : ℝ) (P : Polynomial ℝ) :
    (expPolyStep α P).natDegree ≤ P.natDegree := by
  unfold expPolyStep
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  have h1 : (Polynomial.derivative P).natDegree ≤ P.natDegree :=
    le_trans (Polynomial.natDegree_derivative_le (p := P)) (Nat.sub_le _ _)
  have h2 : (Polynomial.C α * P).natDegree ≤ P.natDegree := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp [Polynomial.natDegree_C]
  exact max_le h1 h2

private theorem expPolyStep_ne_zero {α : ℝ} (hα : α ≠ 0) {P : Polynomial ℝ} (hP : P ≠ 0) :
    expPolyStep α P ≠ 0 := by
  intro h0
  unfold expPolyStep at h0
  have hdegC : (Polynomial.C α * P).natDegree = P.natDegree :=
    Polynomial.natDegree_C_mul hα
  by_cases hp0 : P.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hp0
    have hder : Polynomial.derivative P = 0 := by
      rw [← hc]
      simp
    rw [hder, zero_add] at h0
    have hcz : Polynomial.C α = 0 ∨ P = 0 := mul_eq_zero.mp h0
    rcases hcz with hc0 | hp
    · exact hα (Polynomial.C_eq_zero.mp hc0)
    · exact hP hp
  · have hlt : (Polynomial.derivative P).natDegree < (Polynomial.C α * P).natDegree := by
      rw [hdegC]
      exact Polynomial.natDegree_derivative_lt hp0
    have heq : (Polynomial.derivative P).natDegree = (-(Polynomial.C α * P)).natDegree := by
      have hneg : Polynomial.derivative P = -(Polynomial.C α * P) := eq_neg_of_add_eq_zero_left h0
      rw [hneg]
    rw [Polynomial.natDegree_neg] at heq
    omega

private theorem hasDerivAt_evalExpPolySum {m : ℕ} (P : Fin m → Polynomial ℝ)
    (α : Fin m → ℝ) (x : ℝ) :
    HasDerivAt (evalExpPolySum P α) (evalExpPolySum (fun j => expPolyStep (α j) (P j)) α x) x := by
  unfold evalExpPolySum
  simpa only [Finset.sum_fn] using HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => (P j).eval t * Real.exp (α j * t))
    (A' := fun j => (expPolyStep (α j) (P j)).eval x * Real.exp (α j * x))
    (fun j _ => hasDerivAt_poly_mul_exp (P j) (α j) x)

-- Iterated derivative step on `P0.eval x + evalExpPolySum Ptail α' x`, killing `P0` in
-- `P0.natDegree + 1` steps via Rolle's theorem.
private theorem expPolySum_add_poly_roots_le :
    ∀ (t : ℕ) (P0 : Polynomial ℝ) {k : ℕ} (Ptail : Fin (k + 1) → Polynomial ℝ)
      (α' : Fin (k + 1) → ℝ) (D : ℕ),
      P0.natDegree + 1 ≤ t →
      (∀ j, α' j ≠ 0) →
      (∀ j, (Ptail j).natDegree ≤ D) →
      (∀ (Q : Fin (k + 1) → Polynomial ℝ), (∀ j, (Q j).natDegree ≤ D) →
        (∃ j, Q j ≠ 0) →
        ∀ S : Finset ℝ, (∀ x ∈ S, evalExpPolySum Q α' x = 0) →
        S.card ≤ (k + 1) * (D + 1) - 1) →
      (∃ j, Ptail j ≠ 0) →
      ∀ S : Finset ℝ,
        (∀ x ∈ S, P0.eval x + evalExpPolySum Ptail α' x = 0) →
        S.card ≤ (k + 1) * (D + 1) - 1 + t
  | 0, P0, _, _, _, _, ht, _, _, _, _, _, _ => by omega
  | t + 1, P0, k, Ptail, α', D, ht, hα', hdegTail, ihGen, ⟨j₁, hj₁⟩, S, hS => by
      let Ptail' : Fin (k + 1) → Polynomial ℝ := fun j => expPolyStep (α' j) (Ptail j)
      have hdegTail' : ∀ j, (Ptail' j).natDegree ≤ D := fun j =>
        le_trans (natDegree_expPolyStep_le (α' j) (Ptail j)) (hdegTail j)
      have hnzTail' : ∃ j, Ptail' j ≠ 0 := ⟨j₁, expPolyStep_ne_zero (hα' j₁) hj₁⟩
      by_cases hP0_deg : P0.natDegree = 0
      · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hP0_deg
        have hderiv : ∀ x : ℝ, HasDerivAt
            (fun y => P0.eval y + evalExpPolySum Ptail α' y)
            (evalExpPolySum Ptail' α' x) x := by
          intro x
          have heq : (fun y => P0.eval y + evalExpPolySum Ptail α' y) =
              fun y => c + evalExpPolySum Ptail α' y := by
            funext y
            rw [← hc, Polynomial.eval_C]
          rw [heq]
          simpa using (hasDerivAt_evalExpPolySum Ptail α' x).const_add c
        have hRolle := roots_card_le_succ_deriv_of_convex (convex_univ : Convex ℝ Set.univ)
          (fun x _ => hderiv x)
          (fun T hT => ihGen Ptail' hdegTail' hnzTail' T fun y hy => (hT y hy).2)
          S (fun x hx => ⟨Set.mem_univ x, hS x hx⟩)
        omega
      · have hderiv : ∀ x : ℝ, HasDerivAt
            (fun y => P0.eval y + evalExpPolySum Ptail α' y)
            ((Polynomial.derivative P0).eval x + evalExpPolySum Ptail' α' x) x := by
          intro x
          exact (P0.hasDerivAt x).add (hasDerivAt_evalExpPolySum Ptail α' x)
        have hP0_nz : P0 ≠ 0 := fun h0 => hP0_deg (by simp [h0])
        have hdegDer : (Polynomial.derivative P0).natDegree + 1 ≤ t := by
          have hlt := Polynomial.natDegree_derivative_lt hP0_deg
          omega
        have hRolle := roots_card_le_succ_deriv_of_convex (convex_univ : Convex ℝ Set.univ)
          (fun x _ => hderiv x)
          (fun T hT => expPolySum_add_poly_roots_le t (Polynomial.derivative P0) Ptail' α' D
            hdegDer hα' hdegTail' ihGen hnzTail' T fun y hy => (hT y hy).2)
          S (fun x hx => ⟨Set.mem_univ x, hS x hx⟩)
        omega

/-- **Unconditional 1D Exponential-Polynomial Root Bound (`expPolySum_roots_card_le`):**
Any nonzero sum `∑ j : Fin m, (P j).eval x * Real.exp (α j * x)` where `P j` have degree `≤ D`
and the frequencies `α : Fin m → ℝ` are pairwise distinct (`Function.Injective α`) has at most
`m * (D + 1) - 1` distinct real roots in `ℝ`. -/
theorem expPolySum_roots_card_le :
    ∀ (m D : ℕ) (P : Fin m → Polynomial ℝ) (α : Fin m → ℝ),
      Function.Injective α → (∀ j, (P j).natDegree ≤ D) → (∃ j, P j ≠ 0) →
      ∀ S : Finset ℝ, (∀ x ∈ S, evalExpPolySum P α x = 0) → S.card ≤ m * (D + 1) - 1
  | 0, _, _, _, _, _, ⟨j, _⟩, _, _ => Fin.elim0 j
  | 1, D, P, α, _, hdeg, ⟨j, hj⟩, S, hS => by
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have hSroots : ∀ x ∈ S, (P 0).eval x = 0 := by
        intro x hx
        have hx0 := hS x hx
        simp only [evalExpPolySum, Fin.sum_univ_one] at hx0
        exact (mul_eq_zero.mp hx0).resolve_right (Real.exp_pos (α 0 * x)).ne'
      have hcard := le_trans (root_finset_card_le hj hSroots) (hdeg 0)
      simpa using hcard
  | m + 2, D, P, α, hinj, hdeg, ⟨j₀, hj₀⟩, S, hS => by
      by_cases hP0 : P 0 = 0
      · have hnzTail : ∃ j : Fin (m + 1), P j.succ ≠ 0 := by
          cases j₀ using Fin.cases with
          | zero => exact absurd hP0 hj₀
          | succ j => exact ⟨j, hj₀⟩
        have hinjTail : Function.Injective (fun j : Fin (m + 1) => α j.succ) :=
          fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj hab)))
        have hS' : ∀ x ∈ S, evalExpPolySum (fun j : Fin (m + 1) => P j.succ)
            (fun j : Fin (m + 1) => α j.succ) x = 0 := by
          intro x hx
          have hx0 := hS x hx
          unfold evalExpPolySum at hx0 ⊢
          rw [Fin.sum_univ_succ, hP0, Polynomial.eval_zero, zero_mul, zero_add] at hx0
          exact hx0
        have ih := expPolySum_roots_card_le (m + 1) D
          (fun j => P j.succ) (fun j => α j.succ) hinjTail (fun j => hdeg j.succ) hnzTail S hS'
        have hmono : (m + 1) * (D + 1) - 1 ≤ (m + 2) * (D + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right (D + 1) (by omega)) 1
        exact le_trans ih hmono
      · by_cases htailZero : ∀ j : Fin (m + 1), P j.succ = 0
        · have hSroots : ∀ x ∈ S, (P 0).eval x = 0 := by
            intro x hx
            have hx0 := hS x hx
            unfold evalExpPolySum at hx0
            rw [Fin.sum_univ_succ] at hx0
            have hsum0 : (∑ j : Fin (m + 1), (P j.succ).eval x * Real.exp (α j.succ * x)) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [htailZero j, Polynomial.eval_zero, zero_mul]
            rw [hsum0, add_zero] at hx0
            exact (mul_eq_zero.mp hx0).resolve_right (Real.exp_pos (α 0 * x)).ne'
          have hcard := le_trans (root_finset_card_le hP0 hSroots) (hdeg 0)
          have hle : D ≤ (m + 2) * (D + 1) - 1 := by
            have : D + 1 ≤ (m + 2) * (D + 1) := Nat.le_mul_of_pos_left (D + 1) (by omega)
            omega
          exact le_trans hcard hle
        · push Not at htailZero
          obtain ⟨j₁, hj₁⟩ := htailZero
          let Ptail : Fin (m + 1) → Polynomial ℝ := fun j => P j.succ
          let α' : Fin (m + 1) → ℝ := fun j => α j.succ - α 0
          have hinj' : Function.Injective α' := fun a b hab =>
            Fin.succ_inj.mp (hinj (by dsimp only [α'] at hab; linarith))
          have hα' : ∀ j : Fin (m + 1), α' j ≠ 0 := fun j h0 =>
            Fin.succ_ne_zero j (hinj (sub_eq_zero.mp h0))
          have ihGen : ∀ (Q : Fin (m + 1) → Polynomial ℝ), (∀ j, (Q j).natDegree ≤ D) →
              (∃ j, Q j ≠ 0) →
              ∀ T : Finset ℝ, (∀ x ∈ T, evalExpPolySum Q α' x = 0) →
              T.card ≤ (m + 1) * (D + 1) - 1 := fun Q hQdeg hQnz T hT =>
            expPolySum_roots_card_le (m + 1) D Q α' hinj' hQdeg hQnz T hT
          have hG : ∀ x ∈ S, (P 0).eval x + evalExpPolySum Ptail α' x = 0 := by
            intro x hx
            have hx0 := hS x hx
            have hmul : Real.exp (-(α 0 * x)) * evalExpPolySum P α x = 0 := by
              rw [hx0, mul_zero]
            have hEq : Real.exp (-(α 0 * x)) * evalExpPolySum P α x =
                (P 0).eval x + evalExpPolySum Ptail α' x := by
              unfold evalExpPolySum
              rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
              have hfirst : Real.exp (-(α 0 * x)) * ((P 0).eval x * Real.exp (α 0 * x)) =
                  (P 0).eval x := by
                rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
              rw [hfirst]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              have hexp : Real.exp (-(α 0 * x)) * Real.exp (α j.succ * x) =
                  Real.exp (α' j * x) := by
                rw [← Real.exp_add]
                congr 1
                dsimp only [α']
                ring
              calc
                Real.exp (-(α 0 * x)) * ((P j.succ).eval x * Real.exp (α j.succ * x)) =
                    (P j.succ).eval x * (Real.exp (-(α 0 * x)) * Real.exp (α j.succ * x)) := by
                  ring
                _ = (Ptail j).eval x * Real.exp (α' j * x) := by rw [hexp]
            rw [← hEq]
            exact hmul
          have hres := expPolySum_add_poly_roots_le (D + 1) (P 0) Ptail α' D
            (by have := hdeg 0; omega) hα' (fun j => hdeg j.succ) ihGen ⟨j₁, hj₁⟩ S hG
          have hmul_eq : (m + 2) * (D + 1) - 1 = (m + 1) * (D + 1) - 1 + (D + 1) := by
            have hpos : 1 ≤ (m + 1) * (D + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos D)
            rw [Nat.succ_mul]
            omega
          omega

/-- Evaluation of a univariate polynomial-sigmoid expression
`∑ j : Fin (d + 1), (P j).eval x * (logisticSigmoid x) ^ j.val`. -/
noncomputable def evalPolySigmoid1D {d : ℕ} (P : Fin (d + 1) → Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (P j).eval x * (logisticSigmoid x) ^ j.val

/-- **Unconditional 1D Sigmoidal-Polynomial Root Bound (`polySigmoid1D_roots_card_le`):**
Any nonzero polynomial `∑_{j=0}^d P_j(x) σ(x)^j` in `(x, σ(x))` of `x`-degree `≤ D` and
`σ`-degree `≤ d` vanishes at most `(d + 1) * (D + 1) - 1` times on `ℝ`. -/
theorem polySigmoid1D_roots_card_le {d D : ℕ} (P : Fin (d + 1) → Polynomial ℝ)
    (hdeg : ∀ j, (P j).natDegree ≤ D) (hnz : ∃ j, P j ≠ 0)
    (S : Finset ℝ) (hS : ∀ x ∈ S, evalPolySigmoid1D P x = 0) :
    S.card ≤ (d + 1) * (D + 1) - 1 := by
  classical
  let Q : Fin (d + 1) → Polynomial ℝ := fun m =>
    ∑ j : Fin (d + 1),
      if j.val ≤ m.val then Polynomial.C ((Nat.choose (d - j.val) (m.val - j.val) : ℕ) : ℝ) * P j
      else 0
  have hQdeg : ∀ m, (Q m).natDegree ≤ D := by
    intro m
    dsimp only [Q]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    split_ifs
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simp [hdeg j]
    · simp
  let nzSet : Finset ℕ := (Finset.univ.filter fun j : Fin (d + 1) => P j ≠ 0).image Fin.val
  obtain ⟨j₀, hj₀⟩ := hnz
  have hnzNe : nzSet.Nonempty := ⟨j₀.val, Finset.mem_image.mpr
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩, rfl⟩⟩
  let m₀ := nzSet.min' hnzNe
  have hm₀_mem : m₀ ∈ nzSet := Finset.min'_mem nzSet hnzNe
  obtain ⟨jmin, hjminF, hjminVal⟩ := Finset.mem_image.mp hm₀_mem
  have hjmin_nz : P jmin ≠ 0 := (Finset.mem_filter.mp hjminF).2
  have hjmin_le : ∀ j : Fin (d + 1), j.val < jmin.val → P j = 0 := by
    intro j hlt
    by_contra hne
    have hmem : j.val ∈ nzSet := Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    have hle := Finset.min'_le nzSet j.val hmem
    change m₀ ≤ j.val at hle
    rw [← hjminVal] at hle
    omega
  have hQnz : ∃ m : Fin (d + 1), Q m ≠ 0 := by
    refine ⟨jmin, ?_⟩
    have hQeq : Q jmin = P jmin := by
      dsimp only [Q]
      rw [Finset.sum_eq_single jmin]
      · simp
      · intro j _ hjne
        split_ifs with hle
        · have hlt : j.val < jmin.val := lt_of_le_of_ne hle (fun h => hjne (Fin.ext h))
          rw [hjmin_le j hlt, mul_zero]
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ jmin) hnot
    rw [hQeq]
    exact hjmin_nz
  have hMulEq : ∀ x : ℝ, (1 + Real.exp x) ^ d * evalPolySigmoid1D P x =
      evalExpPolySum Q (fun m : Fin (d + 1) => (m.val : ℝ)) x := by
    intro x
    unfold evalPolySigmoid1D evalExpPolySum
    rw [Finset.mul_sum]
    have hLHS : ∀ j : Fin (d + 1),
        (1 + Real.exp x) ^ d * ((P j).eval x * (logisticSigmoid x) ^ j.val) =
        (P j).eval x * (Real.exp x) ^ j.val * (1 + Real.exp x) ^ (d - j.val) := by
      intro j
      rw [logisticSigmoid_eq_exp_div x, div_pow]
      have hexp1 : (1 + Real.exp x) ≠ 0 := by positivity
      have hpow : (1 + Real.exp x) ^ d =
          (1 + Real.exp x) ^ (d - j.val) * (1 + Real.exp x) ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
      have hp : (1 + Real.exp x) ^ j.val ≠ 0 := pow_ne_zero _ hexp1
      rw [hpow]
      field_simp [hp]
    simp_rw [hLHS]
    have hBin : ∀ j : Fin (d + 1),
        (1 + Real.exp x) ^ (d - j.val) =
          ∑ r ∈ Finset.range (d - j.val + 1),
            ((Nat.choose (d - j.val) r : ℕ) : ℝ) * Real.exp ((r : ℝ) * x) := by
      intro j
      rw [add_comm 1 (Real.exp x), add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, ← Real.exp_nat_mul]
      ring
    have hTerm : ∀ j : Fin (d + 1),
        (P j).eval x * (Real.exp x) ^ j.val * (1 + Real.exp x) ^ (d - j.val) =
          ∑ m : Fin (d + 1),
            (if j.val ≤ m.val then
              ((Nat.choose (d - j.val) (m.val - j.val) : ℕ) : ℝ) *
                (P j).eval x * Real.exp ((m.val : ℝ) * x)
            else 0) := by
      intro j
      rw [hBin j, Finset.mul_sum]
      have hLHS_filter :
          (∑ m : Fin (d + 1),
            if j.val ≤ m.val then
              ((Nat.choose (d - j.val) (m.val - j.val) : ℕ) : ℝ) *
                (P j).eval x * Real.exp ((m.val : ℝ) * x)
            else 0) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => j.val ≤ m.val),
            ((Nat.choose (d - j.val) (m.val - j.val) : ℕ) : ℝ) *
              (P j).eval x * Real.exp ((m.val : ℝ) * x) := by
        rw [Finset.sum_filter]
      rw [hLHS_filter]
      refine Finset.sum_bij (s := Finset.range (d - j.val + 1))
        (t := Finset.univ.filter (fun m : Fin (d + 1) => j.val ≤ m.val))
        (fun r hr => ⟨j.val + r, by have := Finset.mem_range.mp hr; omega⟩)
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun r₁ _ r₂ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun m hm => ⟨m.val - j.val,
          Finset.mem_range.mpr (by have := m.isLt; omega),
          by ext; dsimp; have := (Finset.mem_filter.mp hm).2; omega⟩)
        (fun r _ => by
          dsimp
          have hsub : j.val + r - j.val = r := Nat.add_sub_cancel_left j.val r
          rw [hsub, Nat.cast_add, add_mul, Real.exp_add, ← Real.exp_nat_mul]
          ring)
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Polynomial.eval_mul, mul_assoc]
  have hQroots : ∀ x ∈ S, evalExpPolySum Q (fun m : Fin (d + 1) => (m.val : ℝ)) x = 0 := by
    intro x hx
    rw [← hMulEq x, hS x hx, mul_zero]
  have hinj : Function.Injective (fun m : Fin (d + 1) => (m.val : ℝ)) := fun a b hab =>
    Fin.ext (Nat.cast_injective (R := ℝ) hab)
  exact expPolySum_roots_card_le (d + 1) D Q (fun m : Fin (d + 1) => (m.val : ℝ))
    hinj hQdeg hQnz S hQroots

end PfaffianChains

/-! ## Section 3: Gabrielov–Vorobjov (`'04`, `'05`) & Zell (`'04`) Sub-Pfaffian Betti Hierarchy -/

section SubPfaffianHierarchy

/-- Empty-length (`r = 0`) trivial Pfaffian chain on `ℝ^n`, witnessing that semialgebraic sets are
the `r = 0` special case of semi-Pfaffian cells. -/
def trivialPfaffianChain (n : ℕ) : PfaffianChain n 0 1 where
  fn := fun j => Fin.elim0 j
  pde := fun j => Fin.elim0 j
  triangular := fun j => Fin.elim0 j
  deg_le := fun j => Fin.elim0 j
  hasDeriv := fun j => Fin.elim0 j

/-- A **semi-Pfaffian cell** of format `(n, r, α, s, β)` on `ℝ^n`: conjunction of `eqs` (`= 0`)
and `pos` (`> 0`) evaluated on `(x, f(x))` where `f` is a Pfaffian chain of length `r` and order
`α`, with `eqs.length + pos.length ≤ s` and every defining polynomial of total degree `≤ β`. -/
structure SemiPfaffianCell (n r α s β : ℕ) where
  -- Underlying triangular Pfaffian chain `(f_0, ..., f_{r-1})` of degree `≤ α`.
  chain : PfaffianChain n r α
  -- Pfaffian equations `P(x, f(x)) = 0`.
  eqs : List (MvPolynomial (Fin (n + r)) ℝ)
  -- Strict Pfaffian inequalities `Q(x, f(x)) > 0`.
  pos : List (MvPolynomial (Fin (n + r)) ℝ)
  -- Total constraint count bound `|eqs| + |pos| ≤ s`.
  totalCount_le : eqs.length + pos.length ≤ s
  -- Degree bound `≤ β` on every equality polynomial.
  eqs_deg_le : ∀ p ∈ eqs, p.totalDegree ≤ β
  -- Degree bound `≤ β` on every strict-inequality polynomial.
  pos_deg_le : ∀ q ∈ pos, q.totalDegree ≤ β

/-- Evaluating the ambient-plus-chain coordinate vector `(x, f(x)) ∈ ℝ^{n+r}` of a semi-Pfaffian
cell at `x ∈ ℝ^n`. -/
def SemiPfaffianCell.liftVal {n r α s β : ℕ} (c : SemiPfaffianCell n r α s β)
    (x : Fin n → ℝ) : Fin (n + r) → ℝ :=
  Fin.append x fun j => c.chain.fn j x

/-- The solution set `{x ∈ ℝ^n | ∀ p ∈ c.eqs, p(x, f(x)) = 0 ∧ ∀ q ∈ c.pos, q(x, f(x)) > 0}`
of a semi-Pfaffian cell. -/
def SemiPfaffianCell.region {n r α s β : ℕ} (c : SemiPfaffianCell n r α s β) :
    Set (Fin n → ℝ) :=
  {x | (∀ p ∈ c.eqs, MvPolynomial.eval (c.liftVal x) p = 0) ∧
       (∀ q ∈ c.pos, 0 < MvPolynomial.eval (c.liftVal x) q)}

/-- Embeds any semialgebraic `SignCell ℝ n` verbatim as a semi-Pfaffian cell of chain length `r = 0`
with identical solution set. -/
noncomputable def SemiPfaffianCell.ofSignCell {n : ℕ} (c : SignCell ℝ n) :
    SemiPfaffianCell n 0 1 c.numConstraints c.maxDegree where
  chain := trivialPfaffianChain n
  eqs := c.eqs.map (MvPolynomial.rename (Fin.castAdd 0))
  pos := c.pos.map (MvPolynomial.rename (Fin.castAdd 0))
  totalCount_le := by simp [SignCell.numConstraints]
  eqs_deg_le := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine le_trans (MvPolynomial.totalDegree_rename_le _ q) ?_
    exact (SignCell.maxDegree_le_iff.mp (le_refl c.maxDegree)).1 q hq
  pos_deg_le := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine le_trans (MvPolynomial.totalDegree_rename_le _ q) ?_
    exact (SignCell.maxDegree_le_iff.mp (le_refl c.maxDegree)).2 q hq

/-- The solution set of `SemiPfaffianCell.ofSignCell c` equals `c.region` pointwise. -/
theorem SemiPfaffianCell.ofSignCell_region {n : ℕ} (c : SignCell ℝ n) :
    (SemiPfaffianCell.ofSignCell c).region = c.region := by
  ext x
  have hren : ∀ p : MvPolynomial (Fin n) ℝ,
      MvPolynomial.eval ((SemiPfaffianCell.ofSignCell c).liftVal x)
        (MvPolynomial.rename (Fin.castAdd 0) p) = MvPolynomial.eval x p := by
    intro p
    rw [MvPolynomial.eval_rename]
    have hfun : (SemiPfaffianCell.ofSignCell c).liftVal x ∘ Fin.castAdd 0 = x := by
      funext i
      exact Fin.append_left x (fun j => (SemiPfaffianCell.ofSignCell c).chain.fn j x) i
    rw [hfun]
  have heqs : (SemiPfaffianCell.ofSignCell c).eqs = c.eqs.map (MvPolynomial.rename (Fin.castAdd 0)) := rfl
  have hpos : (SemiPfaffianCell.ofSignCell c).pos = c.pos.map (MvPolynomial.rename (Fin.castAdd 0)) := rfl
  simp only [SemiPfaffianCell.region, SignCell.region, heqs, hpos, Set.mem_ofPred_eq,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · rw [← hren p]
      exact h1 p hp
    · rw [← hren q]
      exact h2 q hq
  · intro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · rw [hren p]
      exact h1 p hp
    · rw [hren q]
      exact h2 q hq

/-- **Unconditional 1D Sigmoidal Cell Component Bound:** any univariate semi-Pfaffian cell on `ℝ¹`
with a single nonzero polynomial constraint in `(x, σ(x))` of `x`-degree `≤ D` and `σ`-degree `≤ d`
has at most `(d + 1) * (D + 1) - 1` path-connected components. -/
theorem semiPfaffian_polySigmoid1D_componentBound {d D : ℕ} (P : Fin (d + 1) → Polynomial ℝ)
    (hdeg : ∀ j, (P j).natDegree ≤ D) (hnz : ∃ j, P j ≠ 0) :
    ComponentBound {x : Fin 1 → ℝ | evalPolySigmoid1D P (x 0) = 0}
      ((d + 1) * (D + 1) - 1) := by
  intro S ⟨hmem, _⟩
  let S0 : Finset ℝ := S.image (fun x : Fin 1 → ℝ => x 0)
  have hinj : Set.InjOn (fun x : Fin 1 → ℝ => x 0) (S : Set (Fin 1 → ℝ)) := by
    intro x _ y _ hxy
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hxy
  rw [← Finset.card_image_of_injOn hinj]
  refine polySigmoid1D_roots_card_le P hdeg hnz S0 ?_
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  exact hmem x hx

/-- A **sub-Pfaffian set** in `ℝ^m` (`SubPfaffianSet m k r α s β`): coordinate projection
`π_m : ℝ^{m + k} → ℝ^m` of a semi-Pfaffian cell in format `(m + k, r, α, s, β)`. -/
structure SubPfaffianSet (m k r α s β : ℕ) where
  -- Preimage semi-Pfaffian cell in `ℝ^{m + k}`.
  cell : SemiPfaffianCell (m + k) r α s β

/-- The projected subset `projLE (m ≤ m + k) '' S.cell.region ⊆ ℝ^m` of a sub-Pfaffian set. -/
def SubPfaffianSet.image {m k r α s β : ℕ} (S : SubPfaffianSet m k r α s β) :
    Set (Fin m → ℝ) :=
  projLE (Nat.le_add_right m k) '' S.cell.region

/-- **Unconditional Projection Component Transfer:** projecting a semi-Pfaffian cell in `ℝ^{m + k}`
to `ℝ^m` cannot increase `#β₀`. -/
theorem componentBound_subPfaffian_proj {m k r α s β B : ℕ} (S : SubPfaffianSet m k r α s β)
    (hB : ComponentBound S.cell.region B) : ComponentBound S.image B :=
  componentBound_image_continuous (continuous_projLE (Nat.le_add_right m k)) hB

/-- **Unconditional Finite-Union Component Bound (`componentBound_subPfaffian_list`):** if a
quantifier-free or existential sub-Pfaffian union is covered by a list `L` of semi-Pfaffian sets,
each individually bounded by `B` components on its preimage cell, the union has at most
`L.length * B` path-connected components. -/
theorem componentBound_subPfaffian_list {m k r α s β B : ℕ} (W : Set (Fin m → ℝ))
    (L : List (SubPfaffianSet m k r α s β))
    (hcov : W ⊆ ⋃ S ∈ L, S.image) (hsub : ∀ S ∈ L, S.image ⊆ W)
    (hB : ∀ S ∈ L, ComponentBound S.cell.region B) :
    ComponentBound W (L.length * B) := by
  let Limg : List (Set (Fin m → ℝ)) := L.map SubPfaffianSet.image
  have hcov' : W ⊆ ⋃ U ∈ Limg, U := by
    intro x hx
    obtain ⟨S, hSL, hxS⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion₂.mpr ⟨S.image, List.mem_map.mpr ⟨S, hSL, rfl⟩, hxS⟩
  have hsub' : ∀ U ∈ Limg, U ⊆ W := by
    intro U hU
    obtain ⟨S, hSL, rfl⟩ := List.mem_map.mp hU
    exact hsub S hSL
  have hB' : ∀ U ∈ Limg, ComponentBound U B := by
    intro U hU
    obtain ⟨S, hSL, rfl⟩ := List.mem_map.mp hU
    exact componentBound_subPfaffian_proj S (hB S hSL)
  have hcard : Limg.length = L.length := List.length_map _
  simpa only [hcard] using componentBound_list_iUnion hcov' hsub' hB'

/-- **Gabrielov–Vorobjov (`GV '05`) Quantifier-Free Semialgebraic Betti Bound (`(C * k * d)^n`):**
the sum of Betti numbers (and in particular `#β₀`) of a quantifier-free semialgebraic set in `ℝ^n`
defined by `k` polynomials of degree `≤ d` scales polynomially in `k` for fixed `(n, d)`. -/
def gv05QFSemialgebraicBound (C n k d : ℕ) : ℕ :=
  (C * k * d) ^ n

/-- **Gabrielov–Vorobjov (`GV '04`) Semi- and Sub-Pfaffian Betti Bound:**
`s^n * 2^(r * (r - 1) / 2) * (C * (n * β + min n r * α))^(n + r)` for format `(n, r, α, β, s)`.
Note `r = 0` collapses to `s^n * (C * n * β)^n`, polynomial in the constraint count `s`. -/
def gv04SubPfaffianBettiBound (C n r α β s : ℕ) : ℕ :=
  s ^ n * 2 ^ (r * (r - 1) / 2) * (C * (n * β + min n r * α)) ^ (n + r)

/-- **Zell (`'04`) Semi-Pfaffian Betti Bound (`J. London Math. Soc.`):**
refines the combined degree–order factor to `(C * (β + r * α + 1))^(n + r)` times
`s^n * 2^(r * (r - 1) / 2)`. -/
def zell04SemiPfaffianBettiBound (C n r α β s : ℕ) : ℕ :=
  s ^ n * 2 ^ (r * (r - 1) / 2) * (C * (β + r * α + 1)) ^ (n + r)

/-- Evaluation of `gv04SubPfaffianBettiBound` at `r = 0` eliminates the `2^(r(r-1)/2)` exponential
factor completely, collapsing to `s^n * (C * n * β)^n`. -/
theorem gv04SubPfaffianBettiBound_chainZero (C n α β s : ℕ) :
    gv04SubPfaffianBettiBound C n 0 α β s = s ^ n * (C * (n * β)) ^ n := by
  simp [gv04SubPfaffianBettiBound]

/-- Explicit smooth multivariable semi-Pfaffian / quantifier-free stratification interface for the
`GV '04` and `GV '05` Betti bounds with explicit integer constants `C C_pf ≥ 1` (alongside
`RealMorseBezoutInterface`, smooth multivariable Morse–Sard stratification for semi-Pfaffian
cells lies outside current Mathlib). -/
structure GVSubPfaffianBettiInterface (C C_pf : ℕ) : Prop where
  -- Positivity of `C`.
  gv05Const_pos : 1 ≤ C
  -- Quantifier-free semialgebraic `#β₀` bound for arbitrary `SignCell` projections and combinations.
  gv05_signCell_bound : ∀ {n : ℕ} (c : SignCell ℝ n) {d : ℕ}, c.maxDegree ≤ d →
    ComponentBound c.region (gv05QFSemialgebraicBound C n c.numConstraints (max 1 d))
  -- Positivity of `C_pf`.
  gv04Const_pos : 1 ≤ C_pf
  -- Semi-Pfaffian `#β₀` bound for arbitrary `SemiPfaffianCell n r α s β`.
  gv04_semiPfaffian_bound : ∀ {n r α s β : ℕ} (c : SemiPfaffianCell n r α s β),
    ComponentBound c.region (gv04SubPfaffianBettiBound C_pf n r α β s)

/-- Any `GVSubPfaffianBettiInterface` witness immediately transfers to projected `SubPfaffianSet`
images in `ℝ^m` unconditionally via `componentBound_subPfaffian_proj`. -/
theorem subPfaffian_proj_componentBound_of_interface {C C_pf : ℕ}
    (hGV : GVSubPfaffianBettiInterface C C_pf)
    {m k r α s β : ℕ} (S : SubPfaffianSet m k r α s β) :
    ComponentBound S.image (gv04SubPfaffianBettiBound C_pf (m + k) r α β s) :=
  componentBound_subPfaffian_proj S (hGV.gv04_semiPfaffian_bound S.cell)

-- Pure `ℕ` helper: for every `(n, B)`, `B * k ^ n < 2 ^ k` for all sufficiently large `k`.
private theorem nat_poly_lt_two_pow :
    ∀ n B : ℕ, ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → B * k ^ n < 2 ^ k
  | 0, B => ⟨B + 1, fun k hk => by
      have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
      simp only [pow_zero, mul_one]
      omega⟩
  | n + 1, B => by
      obtain ⟨M₁, hM₁⟩ := nat_poly_lt_two_pow n (B * 3 ^ (n + 1))
      let M := max 1 M₁
      refine ⟨2 * M, fun k hk => ?_⟩
      let m := k / 2
      have hm_ge : M ≤ m := by omega
      have hm1 : 1 ≤ m := le_trans (le_max_left 1 M₁) hm_ge
      have hmM1 : M₁ ≤ m := le_trans (le_max_right 1 M₁) hm_ge
      have hk_le : k ≤ 3 * m := by omega
      have h2m_le : 2 * m ≤ k := by omega
      have hm_lt1 : B * 3 ^ (n + 1) * m ^ n < 2 ^ m := hM₁ m hmM1
      have hm_lt2 : m < 2 ^ m := Nat.lt_two_pow_self
      calc
        B * k ^ (n + 1) ≤ B * (3 * m) ^ (n + 1) :=
          Nat.mul_le_mul_left B (Nat.pow_le_pow_left hk_le (n + 1))
        _ = (B * 3 ^ (n + 1) * m ^ n) * m := by
          rw [mul_pow, pow_succ]
          ring
        _ < 2 ^ m * 2 ^ m := by
          have hpos_m : 0 < m := hm1
          have h1 := Nat.mul_lt_mul_of_pos_right hm_lt1 hpos_m
          have h2 := Nat.mul_lt_mul_of_pos_left hm_lt2 (by positivity : 0 < 2 ^ m)
          exact lt_trans h1 h2
        _ = 2 ^ (m + m) := by rw [← pow_add]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)

/-- **Unconditional Gabrielov–Vorobjov (`'05`) vs. Milnor–Thom Asymptotic Victory (`gv05_beats_milnorThom_large_k`):**
for any fixed quantifier-free constant `C ≥ 1`, ambient dimension `n ≥ 1`, and polynomial degree
`d ≥ 2`, `gv05QFSemialgebraicBound C n k d` (`(C * k * d)^n`, polynomial in `k`) is strictly
smaller than Milnor–Thom's `d * (2 * d - 1) ^ (n + k - 1)` (exponential in `k`) for all
sufficiently large constraint counts `k`. -/
theorem gv05_beats_milnorThom_large_k (C n d : ℕ) (_hC : 1 ≤ C) (_hn : 1 ≤ n) (hd : 2 ≤ d) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      gv05QFSemialgebraicBound C n k d < d * (2 * d - 1) ^ (n + k - 1) := by
  obtain ⟨K₀, hK₀⟩ := nat_poly_lt_two_pow n ((C * d) ^ n)
  refine ⟨max 1 K₀, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 K₀) hk
  have hk0 : K₀ ≤ k := le_trans (le_max_right 1 K₀) hk
  have hpoly : gv05QFSemialgebraicBound C n k d < 2 ^ k := by
    unfold gv05QFSemialgebraicBound
    have hmul : (C * k * d) ^ n = (C * d) ^ n * k ^ n := by
      have : C * k * d = (C * d) * k := by ring
      rw [this, mul_pow]
    rw [hmul]
    exact hK₀ k hk0
  have hbase : 2 ≤ 2 * d - 1 := by omega
  have hexp : k ≤ n + k - 1 := by omega
  have h2pow : 2 ^ k ≤ (2 * d - 1) ^ (n + k - 1) :=
    le_trans (Nat.pow_le_pow_left hbase k) (Nat.pow_le_pow_right (by omega) hexp)
  have hd_pos : 1 ≤ d := by omega
  calc
    gv05QFSemialgebraicBound C n k d < 2 ^ k := hpoly
    _ ≤ (2 * d - 1) ^ (n + k - 1) := h2pow
    _ ≤ d * (2 * d - 1) ^ (n + k - 1) := Nat.le_mul_of_pos_left _ hd_pos

/-- Choice-free `decide` witness verifying concrete parameter regimes where `GV '05` (`(C * k * d)^n`,
even at `C = 4` and `C = 16`) strictly beats Milnor–Thom `d * (2 * d - 1)^(n + k - 1)`, and where
`Zell '04` improves the `(β + rα + 1)` term over `GV '04`'s `(nβ + min(n, r)α)`. -/
theorem witness_gv05_vs_milnorThom_decide :
    gv05QFSemialgebraicBound 4 3 25 2 < 2 * (2 * 2 - 1) ^ (3 + 25 - 1) ∧
    gv05QFSemialgebraicBound 16 4 40 3 < 3 * (2 * 3 - 1) ^ (4 + 40 - 1) ∧
    gv04SubPfaffianBettiBound 4 5 0 1 3 10 = 10 ^ 5 * (4 * (5 * 3)) ^ 5 ∧
    zell04SemiPfaffianBettiBound 4 5 1 2 10 20 <
      gv04SubPfaffianBettiBound 4 5 1 2 10 20 := by
  decide

end SubPfaffianHierarchy

end PNP.GabrielovVorobjovSubPfaffianBettiCore
