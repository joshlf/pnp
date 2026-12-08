/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import PNP.RecursiveMarkovChainLFPCore

/-!
# Qualitative Termination & `SqrtSum`-Hardness of 1-Exit Recursive Markov Chains

This module formalizes the qualitative-vs-quantitative complexity dichotomy for 1-exit Recursive
Markov Chains (1-RMCs) and Stochastic Context-Free Grammars (SCFGs) due to:

- K. Etessami and M. Yannakakis, *Recursive Markov Chains, Stochastic Grammars, and Monotone
  Systems of Nonlinear Equations*, *Journal of the ACM* **56**(1):1–66 (2009),
  `doi:10.1145/1462153.1462154` (qualitative `q* = 1` characterization in `P` vs. quantitative
  `SqrtSum`-hardness of `q* ≥ τ`).
- J. Esparza, A. Kučera, and R. Mayr, *Model Checking Probabilistic Pushdown Automata*, *Logical
  Methods in Computer Science* **2**(1:2) (2006), `doi:10.2168/LMCS-2(1:2)2006` (qualitative
  termination for probabilistic pushdown systems / RMCs).

## Scope & External Prior-Art Deductions

- Strictly deducts and credits upstream `facebookresearch/atlas-lean`
  `BinaryGrammarTermination.lean`, `ProbabilisticTermination.lean`, and
  `MultitypeGaltonWatson.lean`, `TauCetiProject/TauCeti` `GaltonWatson/Extinction.lean`, and
  `google-deepmind/formal-papers` `PosSLP.lean` / `BSSPosSLP.lean`.
- Establishes multivariate qualitative termination via finite linear Jacobian witnesses
  (`J v < v`, irreducible critical `J v ≤ v` with nonlinear branching, and supercritical
  `J v > v`), explicit soundness of computable rational linear-inequality certificates, the
  necessity of the nonlinear guard (via the linear loop counterexample `x = x`), and the exact
  polynomial-size reduction from `SqrtSum` to rational-threshold 1-exit RMC / SCFG termination.

## Main Definitions & Theorems

1. **Strict Convexity of Nonlinear Monotone Polynomials (`Section 1`):**
   - `evalFactors_strict_taylor_upper`, `evalPoly_strict_taylor_upper`: strict upper Taylor
     gap for any degree `≥ 2` monomial when `0 ≤ x < 1`.
2. **Multivariate Qualitative Termination Trichotomy & Rational Certificates (`Section 2`):**
   - `qualitative_subcritical_lfp_eq_one`: `∃ v > 0, P'(1) v < v → lfpSys P = 1`.
   - `qualitative_critical_irreducible_lfp_eq_one`: strong connectivity of `P'(1)` +
     `∃ v > 0, P'(1) v ≤ v` + nonlinear branching `→ lfpSys P = 1`.
   - `qualitative_supercritical_lfp_lt_one`: `∃ v > 0, P'(1) v > v → ∀ i, lfpSys P i < 1`.
   - `oneVar_stochastic_qualitative_dichotomy`: exact `lfpSys P 0 = 1 ↔ P'(1) ≤ 1` for
     nonlinear 1-variable stochastic systems, contrasted with `linear_loop_counterexample`.
   - `rationalSubcriticalCert_sound` & `rationalSupercriticalCert_sound`: sound rational
     witnesses witnessing qualitative termination in `P`.
3. **Exact `SqrtSum`-Hardness of Quantitative 1-Exit RMC Termination (`Section 3`):**
   - `SqrtSumInstance`, `SqrtSumLe`, `sqrtSumSCFG`, `sqrtSumPolySys`: exact stochastic
     quadratic 1-exit SCFG encoding `∑ √a_i` into `q*_0 = 1 - (∑ √a_i) / (k * M)`.
   - `ey09_sqrtSum_reduces_to_oneExitRMC_threshold`: exact iff equivalence between
     `∑ √a_i ≤ K` and `q*_0 ≥ 1 - K / (k * M)`, plus a concrete verified instance.
-/

set_option autoImplicit false

namespace PNP.OneExitRMCQualitativeAndSqrtSumCore

open PNP.RecursiveMarkovChainLFPCore

/-! ## Section 1: Strict Convexity on `[0, 1)^n` -/

/-- A `MonoPoly n` has a nonlinear term if it contains a monomial of degree `≥ 2` with
strictly positive coefficient. -/
def HasNonLinearTerm {n : ℕ} (p : MonoPoly n) : Prop :=
  ∃ t ∈ p, 0 < t.coeff ∧ 2 ≤ t.factors.length

/-- For any nonempty factor list `fs` and vector `x ∈ [0, 1)^n`, `evalFactors fs x < 1`. -/
theorem evalFactors_lt_one_of_lt_one {n : ℕ} (fs : List (Fin n)) (hne : fs ≠ [])
    {x : Fin n → ℝ} (hx0 : 0 ≤ x) (hx1 : ∀ i, x i < 1) :
    evalFactors fs x < 1 := by
  cases fs with
  | nil => exact False.elim (hne rfl)
  | cons a tl =>
    rw [evalFactors_cons]
    have htl_nn : 0 ≤ evalFactors tl x := evalFactors_nonneg tl hx0
    have htl_le1 : evalFactors tl x ≤ 1 := by
      have hle : x ≤ onesVec n := fun i => le_of_lt (hx1 i)
      simpa using evalFactors_mono tl hx0 hle
    have ha_nn : 0 ≤ x a := hx0 a
    have ha_lt1 : x a < 1 := hx1 a
    nlinarith

/-- **Strict Upper Taylor Gap for Degree `≥ 2` Factor Lists (`evalFactors_strict_taylor_upper`):**
If `0 ≤ x`, `∀ i, x i < 1`, and `2 ≤ fs.length`, then
`1 - evalFactors fs x < ∑ j, evalDerivFactors j fs 1 * (1 - x j)`. -/
theorem evalFactors_strict_taylor_upper {n : ℕ} (fs : List (Fin n)) (hlen : 2 ≤ fs.length)
    {x : Fin n → ℝ} (hx0 : 0 ≤ x) (hx1 : ∀ i, x i < 1) :
    evalFactors fs (onesVec n) - evalFactors fs x <
      ∑ j : Fin n, evalDerivFactors j fs (onesVec n) * (1 - x j) := by
  cases fs with
  | nil => simp at hlen
  | cons a tl =>
    have htl_ne : tl ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    have htl_lt1 : evalFactors tl x < 1 := evalFactors_lt_one_of_lt_one tl htl_ne hx0 hx1
    have ha_pos : 0 < 1 - x a := sub_pos.mpr (hx1 a)
    have hle1 : x ≤ onesVec n := fun i => le_of_lt (hx1 i)
    have htl_sand := (evalFactors_taylor_sandwich tl hx0 hle1).2
    have hdiff_id :
        evalFactors (a :: tl) (onesVec n) - evalFactors (a :: tl) x =
          (1 - x a) * evalFactors tl x +
            (evalFactors tl (onesVec n) - evalFactors tl x) := by
      simp only [evalFactors_cons, evalFactors_onesVec]
      ring
    have hsum_id :
        (∑ j : Fin n, evalDerivFactors j (a :: tl) (onesVec n) * (1 - x j)) =
          (1 - x a) * 1 + ∑ j : Fin n, evalDerivFactors j tl (onesVec n) * (1 - x j) := by
      simp_rw [evalDerivFactors_cons, onesVec, evalFactors_onesVec, one_mul,
        add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      have hite : ∑ j : Fin n, (if a = j then (1 : ℝ) * (1 - x j) else 0) = (1 - x a) * 1 := by
        simp [Finset.sum_ite_eq]
      rw [hite]
    rw [hdiff_id, hsum_id]
    have hstrict : (1 - x a) * evalFactors tl x < (1 - x a) * 1 :=
      mul_lt_mul_of_pos_left htl_lt1 ha_pos
    have htl_le : evalFactors tl (onesVec n) - evalFactors tl x ≤
        ∑ j : Fin n, evalDerivFactors j tl (onesVec n) * (1 - x j) := htl_sand
    linarith

/-- **Strict Upper Taylor Gap for Nonlinear Polynomials (`evalPoly_strict_taylor_upper`):**
If `p` contains a degree `≥ 2` monomial with strictly positive coefficient and `0 ≤ x < 1`
coordinatewise, then `p(1) - p(x) < ∑ j, (∂p/∂x_j)(1) * (1 - x_j)`. -/
theorem evalPoly_strict_taylor_upper {n : ℕ} (p : MonoPoly n) (hnl : HasNonLinearTerm p)
    {x : Fin n → ℝ} (hx0 : 0 ≤ x) (hx1 : ∀ i, x i < 1) :
    evalPoly p (onesVec n) - evalPoly p x <
      ∑ j : Fin n, evalPoly (derivPoly j p) (onesVec n) * (1 - x j) := by
  have hle1 : x ≤ onesVec n := fun i => le_of_lt (hx1 i)
  induction p with
  | nil => rcases hnl with ⟨t, ht, _⟩; simp at ht
  | cons tm tl ih =>
    simp_rw [evalPoly_cons, evalPoly_derivPoly_cons, add_mul, Finset.sum_add_distrib,
      evalPoly_derivTerm]
    have htm_sum :
        (∑ j : Fin n, tm.coeff * evalDerivFactors j tm.factors (onesVec n) * (1 - x j)) =
          tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors (onesVec n) * (1 - x j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [htm_sum]
    have hsplit :
        evalTerm tm (onesVec n) + evalPoly tl (onesVec n) - (evalTerm tm x + evalPoly tl x) =
          tm.coeff * (evalFactors tm.factors (onesVec n) - evalFactors tm.factors x) +
            (evalPoly tl (onesVec n) - evalPoly tl x) := by
      simp only [evalTerm]; ring
    rw [hsplit]
    rcases hnl with ⟨t, ht, ht_pos, ht_deg⟩
    rcases List.mem_cons.mp ht with rfl | hmem_tl
    · have h1 := evalFactors_strict_taylor_upper t.factors ht_deg hx0 hx1
      have h1' := mul_lt_mul_of_pos_left h1 ht_pos
      have h2 : evalPoly tl (onesVec n) - evalPoly tl x ≤
          ∑ j : Fin n, evalPoly (derivPoly j tl) (onesVec n) * (1 - x j) :=
        (evalPoly_taylor_sandwich tl hx0 hle1).2
      linarith
    · have h1 : evalFactors tm.factors (onesVec n) - evalFactors tm.factors x ≤
          ∑ j : Fin n, evalDerivFactors j tm.factors (onesVec n) * (1 - x j) :=
        (evalFactors_taylor_sandwich tm.factors hx0 hle1).2
      have h1' : tm.coeff * (evalFactors tm.factors (onesVec n) - evalFactors tm.factors x) ≤
          tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors (onesVec n) * (1 - x j) :=
        mul_le_mul_of_nonneg_left h1 tm.coeff_nonneg
      have h2 := ih ⟨t, hmem_tl, ht_pos, ht_deg⟩
      linarith

/-! ## Section 2: Multivariate Qualitative Termination (`EY '09` §5, `EKM '06`) -/

/-- Positive-Jacobian dependency edge `i → j` at `x = 1`: `P'(1)_{i, j} > 0`. -/
def JacEdge {n : ℕ} (P : MonoPolySys n) (i j : Fin n) : Prop :=
  0 < jacobianMat P (onesVec n) i j

/-- Strong connectivity of the Jacobian dependency graph at `x = 1` (irreducibility of `P'(1)`). -/
def IsStronglyConnectedJac {n : ℕ} (P : MonoPolySys n) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (JacEdge P) i j

/-- **Subcritical Qualitative Termination (`qualitative_subcritical_lfp_eq_one`):**
If `P` is stochastic (`P(1) = 1`) and there exists a strictly positive vector `v > 0` with
`P'(1) v < v` (witnessing spectral radius `ρ(P'(1)) < 1`), then `1` is the **unique** fixed
point of `P` in `[0, 1]^n`, and in particular `lfpSys P = onesVec n` (`EY '09`, Theorem 5.2). -/
theorem qualitative_subcritical_lfp_eq_one {n : ℕ} {P : MonoPolySys n}
    (hstoch : IsStochastic P)
    (v : Fin n → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hsub : ∀ i, (jacobianMat P (onesVec n)).mulVec v i < v i) :
    lfpSys P = onesVec n ∧
      ∀ q, InUnitBox q → evalSys P q = q → q = onesVec n := by
  have hunique : ∀ q, InUnitBox q → evalSys P q = q → q = onesVec n := by
    intro q hq_box hq_fix
    by_contra hne
    have hex : ∃ k : Fin n, q k < 1 := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact le_antisymm (hq_box.2 i) (hall i)
    rcases hex with ⟨k, hk⟩
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, Finset.mem_univ k⟩
    let δ : Fin n → ℝ := fun i => (1 - q i) / v i
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ δ huniv
    have hδ_pos : 0 < δ iMax :=
      lt_of_lt_of_le (div_pos (sub_pos.mpr hk) (hv_pos k)) (hiMax k (Finset.mem_univ k))
    have hbound : ∀ j : Fin n, 1 - q j ≤ δ iMax * v j := by
      intro j
      have hj := hiMax j (Finset.mem_univ j)
      have hvj : 0 < v j := hv_pos j
      exact (div_le_iff₀ hvj).mp hj
    have htay := evalSys_taylor_upper P hq_box.1 hq_box.2 iMax
    have hq_i : evalSys P q iMax = q iMax := congrFun hq_fix iMax
    have h1_i : evalSys P (onesVec n) iMax = 1 := congrFun hstoch iMax
    have hmv_le :
        (jacobianMat P (onesVec n)).mulVec (onesVec n - q) iMax ≤
          δ iMax * (jacobianMat P (onesVec n)).mulVec v iMax := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hJ_nn : 0 ≤ jacobianMat P (onesVec n) iMax j :=
        jacobianMat_nonneg P (fun _ => zero_le_one) iMax j
      have h1q : (onesVec n - q) j = 1 - q j := rfl
      rw [h1q]
      calc
        jacobianMat P (onesVec n) iMax j * (1 - q j)
            ≤ jacobianMat P (onesVec n) iMax j * (δ iMax * v j) :=
              mul_le_mul_of_nonneg_left (hbound j) hJ_nn
        _ = δ iMax * (jacobianMat P (onesVec n) iMax j * v j) := by ring
    have hstrict :
        δ iMax * (jacobianMat P (onesVec n)).mulVec v iMax < δ iMax * v iMax :=
      mul_lt_mul_of_pos_left (hsub iMax) hδ_pos
    have h1q_eq : 1 - q iMax = δ iMax * v iMax := by
      dsimp [δ]
      exact (div_mul_cancel₀ (1 - q iMax) (ne_of_gt (hv_pos iMax))).symm
    change evalSys P (onesVec n) iMax ≤
      evalSys P q iMax + (jacobianMat P (onesVec n)).mulVec (onesVec n - q) iMax at htay
    rw [h1_i, hq_i] at htay
    linarith
  have hlfp := subStochastic_lfp_exists_inUnitBox hstoch.isSubStochastic
  exact ⟨hunique (lfpSys P) hlfp.1 hlfp.2.1, hunique⟩

/-- **Irreducible Critical Qualitative Termination (`qualitative_critical_irreducible_lfp_eq_one`):**
If `P` is stochastic (`P(1) = 1`), its Jacobian graph `P'(1)` is strongly connected, there exists
`v > 0` with `P'(1) v ≤ v` (`ρ(P'(1)) ≤ 1`), and at least one equation has a nonlinear term
(`HasNonLinearTerm (P i₀)`), then `1` is the **unique** fixed point in `[0, 1]^n` and
`lfpSys P = onesVec n` (`EY '09`, Theorem 5.2; `EKM '06`). -/
theorem qualitative_critical_irreducible_lfp_eq_one {n : ℕ} {P : MonoPolySys n}
    (hstoch : IsStochastic P)
    (hconn : IsStronglyConnectedJac P)
    (v : Fin n → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hcrit : ∀ i, (jacobianMat P (onesVec n)).mulVec v i ≤ v i)
    (hnl : ∃ i₀ : Fin n, HasNonLinearTerm (P i₀)) :
    lfpSys P = onesVec n ∧
      ∀ q, InUnitBox q → evalSys P q = q → q = onesVec n := by
  have hunique : ∀ q, InUnitBox q → evalSys P q = q → q = onesVec n := by
    intro q hq_box hq_fix
    by_contra hne
    have hex : ∃ k : Fin n, q k < 1 := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact le_antisymm (hq_box.2 i) (hall i)
    rcases hex with ⟨k, hk⟩
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, Finset.mem_univ k⟩
    let δ : Fin n → ℝ := fun i => (1 - q i) / v i
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ δ huniv
    have hδ_pos : 0 < δ iMax :=
      lt_of_lt_of_le (div_pos (sub_pos.mpr hk) (hv_pos k)) (hiMax k (Finset.mem_univ k))
    have hbound : ∀ j : Fin n, 1 - q j ≤ δ iMax * v j := fun j =>
      (div_le_iff₀ (hv_pos j)).mp (hiMax j (Finset.mem_univ j))
    -- Along any positive Jacobian edge `i → j`, attaining `δ i = δ iMax` propagates to `j`.
    have hprop : ∀ i j : Fin n, δ i = δ iMax → JacEdge P i j → δ j = δ iMax := by
      intro i j hi_eq hij
      have htay := evalSys_taylor_upper P hq_box.1 hq_box.2 i
      have hq_i : evalSys P q i = q i := congrFun hq_fix i
      have h1_i : evalSys P (onesVec n) i = 1 := congrFun hstoch i
      have h1q_i : 1 - q i = δ iMax * v i := by
        rw [← hi_eq]; dsimp [δ]
        exact (div_mul_cancel₀ (1 - q i) (ne_of_gt (hv_pos i))).symm
      change evalSys P (onesVec n) i ≤
        evalSys P q i + (jacobianMat P (onesVec n)).mulVec (onesVec n - q) i at htay
      rw [h1_i, hq_i] at htay
      have hsum_nonneg : ∀ l ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ jacobianMat P (onesVec n) i l * (δ iMax * v l - (1 - q l)) := by
        intro l _
        exact mul_nonneg (jacobianMat_nonneg P (fun _ => zero_le_one) i l)
          (sub_nonneg.mpr (hbound l))
      have hsum_le0 :
          ∑ l : Fin n, jacobianMat P (onesVec n) i l * (δ iMax * v l - (1 - q l)) ≤ 0 := by
        have hrew :
            (∑ l : Fin n, jacobianMat P (onesVec n) i l * (δ iMax * v l - (1 - q l))) =
              δ iMax * (jacobianMat P (onesVec n)).mulVec v i -
                (jacobianMat P (onesVec n)).mulVec (onesVec n - q) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have h1q : (onesVec n - q) l = 1 - q l := rfl
          rw [h1q]; ring
        rw [hrew]
        have hcrit_i : δ iMax * (jacobianMat P (onesVec n)).mulVec v i ≤ δ iMax * v i :=
          mul_le_mul_of_nonneg_left (hcrit i) (le_of_lt hδ_pos)
        linarith
      have hsum_eq0 :
          ∑ l : Fin n, jacobianMat P (onesVec n) i l * (δ iMax * v l - (1 - q l)) = 0 :=
        le_antisymm hsum_le0 (Finset.sum_nonneg hsum_nonneg)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hsum_eq0 j (Finset.mem_univ j)
      have hdiff0 : δ iMax * v j - (1 - q j) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hij)
      have h1qj : 1 - q j = δ iMax * v j := by linarith
      dsimp [δ]
      rw [h1qj, mul_div_cancel_right₀ _ (ne_of_gt (hv_pos j))]
    -- By strong connectivity, every coordinate `j` achieves `δ j = δ iMax > 0`, hence `q j < 1`.
    have hall_eq : ∀ j : Fin n, δ j = δ iMax := by
      intro j
      have hpath := hconn iMax j
      induction hpath with
      | refl => rfl
      | tail _ hstep ih => exact hprop _ _ ih hstep
    have hall_lt1 : ∀ j : Fin n, q j < 1 := by
      intro j
      have hj : δ j = δ iMax := hall_eq j
      have hpos : 0 < δ j := by rw [hj]; exact hδ_pos
      dsimp [δ] at hpos
      have h1q_pos : 0 < 1 - q j := (div_pos_iff_of_pos_right (hv_pos j)).mp hpos
      linarith
    -- Now the nonlinear equation `i₀` yields a strict Taylor inequality contradicting `δ i₀ = δ iMax`.
    rcases hnl with ⟨i₀, hi₀⟩
    have hstrict := evalPoly_strict_taylor_upper (P i₀) hi₀ hq_box.1 hall_lt1
    have h1_i0 : evalPoly (P i₀) (onesVec n) = 1 := congrFun hstoch i₀
    have hq_i0 : evalPoly (P i₀) q = q i₀ := congrFun hq_fix i₀
    rw [h1_i0, hq_i0] at hstrict
    have h1q_i0 : 1 - q i₀ = δ iMax * v i₀ := by
      have hi0_eq := hall_eq i₀
      rw [← hi0_eq]; dsimp [δ]
      exact (div_mul_cancel₀ (1 - q i₀) (ne_of_gt (hv_pos i₀))).symm
    have hrhs_le :
        (∑ j : Fin n, evalPoly (derivPoly j (P i₀)) (onesVec n) * (1 - q j)) ≤
          δ iMax * (jacobianMat P (onesVec n)).mulVec v i₀ := by
      simp only [jacobianMat, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hJ_nn : 0 ≤ evalPoly (derivPoly j (P i₀)) (onesVec n) :=
        evalPoly_nonneg _ (fun _ => zero_le_one)
      calc
        evalPoly (derivPoly j (P i₀)) (onesVec n) * (1 - q j)
            ≤ evalPoly (derivPoly j (P i₀)) (onesVec n) * (δ iMax * v j) :=
              mul_le_mul_of_nonneg_left (hbound j) hJ_nn
        _ = δ iMax * (evalPoly (derivPoly j (P i₀)) (onesVec n) * v j) := by ring
    have hcrit_i0 : δ iMax * (jacobianMat P (onesVec n)).mulVec v i₀ ≤ δ iMax * v i₀ :=
      mul_le_mul_of_nonneg_left (hcrit i₀) (le_of_lt hδ_pos)
    linarith
  have hlfp := subStochastic_lfp_exists_inUnitBox hstoch.isSubStochastic
  exact ⟨hunique (lfpSys P) hlfp.1 hlfp.2.1, hunique⟩

/-- **Supercritical Qualitative Non-Termination (`qualitative_supercritical_lfp_lt_one`):**
If `P` is stochastic (`P(1) = 1`) and there exists a strictly positive vector `v > 0` with
`P'(1) v > v` (witnessing spectral radius `ρ(P'(1)) > 1`), then there exists `t > 0` such that
`1 - t • v` is a nonnegative pre-fixed point strictly below `1`, hence `∀ i, lfpSys P i < 1`
(`EY '09`, Theorem 5.2; `EKM '06`). -/
theorem qualitative_supercritical_lfp_lt_one {n : ℕ} {P : MonoPolySys n}
    (hstoch : IsStochastic P)
    (v : Fin n → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hsup : ∀ i, v i < (jacobianMat P (onesVec n)).mulVec v i) :
    ∀ i : Fin n, lfpSys P i < 1 := by
  -- For each coordinate `i`, the ray `g_i(t) = P_i(1 - t v) - (1 - t v_i)` has `g_i(0) = 0`
  -- and strictly negative derivative `v_i - (P'(1) v)_i < 0` at `t = 0`.
  have hcoord : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
        evalSys P (fun k => 1 - t * v k) i ≤ 1 - t * v i := by
    intro i
    let g : ℝ → ℝ := fun t => evalSys P (fun k => 1 - t * v k) i - (1 - t * v i)
    have hderiv_ray :
        HasDerivAt (fun s : ℝ => evalSys P (fun k => onesVec n k + s * (-v k)) i)
          ((jacobianMat P (fun k => onesVec n k + (0 : ℝ) * (-v k))).mulVec (-v) i) 0 :=
      hasDerivAt_evalSys_ray P (onesVec n) (-v) i 0
    have h0vec : (fun k => onesVec n k + (0 : ℝ) * (-v k)) = onesVec n := by
      funext k; simp
    have hderiv_eval :
        HasDerivAt (fun s : ℝ => evalSys P (fun k => 1 - s * v k) i)
          (-((jacobianMat P (onesVec n)).mulVec v i)) 0 := by
      convert hderiv_ray using 1
      · funext s; congr 1; funext k; simp [onesVec, sub_eq_add_neg]
      · rw [h0vec, Matrix.mulVec_neg]; rfl
    have hderiv_lin : HasDerivAt (fun s : ℝ => 1 - s * v i) (-(v i)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s * v i) (1 * v i) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v i)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
      rwa [zero_sub, one_mul] at h2
    have hderiv_g : HasDerivAt g (v i - (jacobianMat P (onesVec n)).mulVec v i) 0 := by
      convert hderiv_eval.sub hderiv_lin using 1
      ring
    have hslope_neg : v i - (jacobianMat P (onesVec n)).mulVec v i < 0 := sub_neg.mpr (hsup i)
    have hg0 : g 0 = 0 := by
      have h1 : evalSys P (onesVec n) i = 1 := congrFun hstoch i
      have hvec : (fun k => (1 : ℝ) - (0 : ℝ) * v k) = onesVec n := by
        funext k; simp [onesVec]
      show evalSys P (fun k => 1 - 0 * v k) i - (1 - 0 * v i) = 0
      rw [hvec, h1]; ring
    have htend : Filter.Tendsto (slope g 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (v i - (jacobianMat P (onesVec n)).mulVec v i)) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv_g
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, slope g 0 t < 0 :=
      htend.eventually (Iio_mem_nhds hslope_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun t ht0 htδ => ?_⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ
    have hne0 : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ne_of_gt ht0
    have hneg : slope g 0 t < 0 := hδ hdist hne0
    rw [slope_def_field, sub_zero, hg0, sub_zero] at hneg
    have hgt : g t < 0 := ((div_neg_iff.mp hneg).resolve_left (by intro h; linarith)).1
    dsimp [g] at hgt
    linarith
  -- Choose a single positive step `t₀ > 0` below all `δ i` and all `1 / v i`.
  intro i₀
  choose δ hδ_pos hδ_spec using hcoord
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let cap : Fin n → ℝ := fun i => min (δ i) (1 / v i)
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ cap huniv
  have hcap_pos : 0 < cap iMin :=
    lt_min (hδ_pos iMin) (div_pos one_pos (hv_pos iMin))
  let t₀ : ℝ := cap iMin / 2
  have ht0_pos : 0 < t₀ := half_pos hcap_pos
  have ht0_lt_cap : ∀ i : Fin n, t₀ < cap i := fun i =>
    lt_of_lt_of_le (half_lt_self hcap_pos) (hiMin i (Finset.mem_univ i))
  let y : Fin n → ℝ := fun i => 1 - t₀ * v i
  have hy0 : 0 ≤ y := by
    intro i
    have ht_lt : t₀ < 1 / v i := lt_of_lt_of_le (ht0_lt_cap i) (min_le_right _ _)
    have hmul : t₀ * v i < 1 := (lt_div_iff₀ (hv_pos i)).mp ht_lt
    dsimp [y]; linarith
  have hyp : evalSys P y ≤ y := fun i =>
    hδ_spec i t₀ ht0_pos (lt_of_lt_of_le (ht0_lt_cap i) (min_le_left _ _))
  have hlfp_le : lfpSys P i₀ ≤ y i₀ := lfpSys_le_prefix P hy0 hyp i₀
  have hy_lt1 : y i₀ < 1 := by
    dsimp [y]
    linarith [mul_pos ht0_pos (hv_pos i₀)]
  exact lt_of_le_of_lt hlfp_le hy_lt1

/-- **Exact Single-Variable Stochastic Qualitative Dichotomy (`oneVar_stochastic_qualitative_dichotomy`):**
For any nonlinear 1-variable stochastic polynomial system `P : MonoPolySys 1`,
`lfpSys P 0 = 1 ↔ jacobianMat P (onesVec 1) 0 0 ≤ 1`. -/
theorem oneVar_stochastic_qualitative_dichotomy {P : MonoPolySys 1}
    (hstoch : IsStochastic P) (hnl : HasNonLinearTerm (P 0)) :
    lfpSys P 0 = 1 ↔ jacobianMat P (onesVec 1) 0 0 ≤ 1 := by
  constructor
  · intro h1
    by_contra hgt
    push Not at hgt
    have hlt := qualitative_supercritical_lfp_lt_one hstoch (fun _ => 1)
      (fun _ => one_pos)
      (fun i => by
        fin_cases i
        simpa [Matrix.mulVec, dotProduct] using hgt) 0
    linarith
  · intro hle
    have hconn : IsStronglyConnectedJac P := by
      intro i j; fin_cases i; fin_cases j; exact .refl
    have hres := qualitative_critical_irreducible_lfp_eq_one hstoch hconn (fun _ => 1)
      (fun _ => one_pos)
      (fun i => by
        fin_cases i
        simpa [Matrix.mulVec, dotProduct] using hle)
      ⟨0, hnl⟩
    exact congrFun hres.1 0

/-- **Necessity of the Nonlinearity Guard (`linear_loop_counterexample`):**
The trivial linear stochastic system `x = x` satisfies `IsStochastic`, `IsStronglyConnectedJac`,
and `P'(1) = 1 ≤ 1`, yet its least fixed point is `0 < 1` (showing that the nonlinear branching
condition in `qualitative_critical_irreducible_lfp_eq_one` cannot be dropped). -/
def linearLoopSys : MonoPolySys 1 :=
  fun _ => [⟨1, zero_le_one, [0]⟩]

/-- `linearLoopSys` is stochastic, strongly connected, critical (`P'(1) = 1`), and has `lfp = 0`. -/
theorem linear_loop_counterexample :
    IsStochastic linearLoopSys ∧
    IsStronglyConnectedJac linearLoopSys ∧
    jacobianMat linearLoopSys (onesVec 1) 0 0 = 1 ∧
    lfpSys linearLoopSys 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i; simp [evalSys, linearLoopSys, evalPoly, evalTerm, onesVec]
  · intro i j; fin_cases i; fin_cases j; exact .refl
  · simp [jacobianMat, linearLoopSys, derivPoly, derivTerm, derivFactors, evalPoly, evalTerm]
  · have hzero : evalSys linearLoopSys 0 ≤ (0 : Fin 1 → ℝ) := by
      intro i; fin_cases i; simp [evalSys, linearLoopSys, evalPoly, evalTerm]
    exact le_antisymm (lfpSys_le_prefix linearLoopSys le_rfl hzero 0)
      (lfpSys_nonneg linearLoopSys le_rfl hzero 0)

/-- Rational subcritical certificate verifying `∀ i, 0 < v i` and `∀ i, (J v)_i < v_i` for a
rational Jacobian matrix `J : Matrix (Fin n) (Fin n) ℚ` (computable Boolean check in `P`). -/
def checkRationalSubcriticalCert {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i =>
    decide (0 < v i) && decide ((∑ j : Fin n, J i j * v j) < v i)

/-- Rational supercritical certificate verifying `∀ i, 0 < v i` and `∀ i, v_i < (J v)_i`. -/
def checkRationalSupercriticalCert {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i =>
    decide (0 < v i) && decide (v i < (∑ j : Fin n, J i j * v j))

/-- **Soundness of Computable Subcritical LP Certificates (`rationalSubcriticalCert_sound`):**
Whenever `J` matches `jacobianMat P 1` over `ℚ` and `checkRationalSubcriticalCert J v = true`,
every node terminates almost surely (`lfpSys P = onesVec n`). -/
theorem rationalSubcriticalCert_sound {n : ℕ} {P : MonoPolySys n}
    (hstoch : IsStochastic P)
    (J : Matrix (Fin n) (Fin n) ℚ)
    (hJ : ∀ i j, jacobianMat P (onesVec n) i j = (J i j : ℝ))
    (v : Fin n → ℚ)
    (hcert : checkRationalSubcriticalCert J v = true) :
    lfpSys P = onesVec n := by
  have hall := List.all_eq_true.mp hcert
  have hv_pos : ∀ i : Fin n, 0 < (v i : ℝ) := by
    intro i
    have hi := hall i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact_mod_cast hi.1
  have hsub : ∀ i : Fin n, (jacobianMat P (onesVec n)).mulVec (fun j => (v j : ℝ)) i < (v i : ℝ) := by
    intro i
    have hi := hall i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have hlt : ((∑ j : Fin n, J i j * v j : ℚ) : ℝ) < (v i : ℝ) := by exact_mod_cast hi.2
    simpa [Matrix.mulVec, dotProduct, hJ, Rat.cast_sum, Rat.cast_mul] using hlt
  exact (qualitative_subcritical_lfp_eq_one hstoch (fun j => (v j : ℝ)) hv_pos hsub).1

/-- **Soundness of Computable Supercritical LP Certificates (`rationalSupercriticalCert_sound`):**
Whenever `J` matches `jacobianMat P 1` over `ℚ` and `checkRationalSupercriticalCert J v = true`,
every node has termination probability strictly less than `1` (`∀ i, lfpSys P i < 1`). -/
theorem rationalSupercriticalCert_sound {n : ℕ} {P : MonoPolySys n}
    (hstoch : IsStochastic P)
    (J : Matrix (Fin n) (Fin n) ℚ)
    (hJ : ∀ i j, jacobianMat P (onesVec n) i j = (J i j : ℝ))
    (v : Fin n → ℚ)
    (hcert : checkRationalSupercriticalCert J v = true) :
    ∀ i : Fin n, lfpSys P i < 1 := by
  have hall := List.all_eq_true.mp hcert
  have hv_pos : ∀ i : Fin n, 0 < (v i : ℝ) := by
    intro i
    have hi := hall i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact_mod_cast hi.1
  have hsup : ∀ i : Fin n, (v i : ℝ) < (jacobianMat P (onesVec n)).mulVec (fun j => (v j : ℝ)) i := by
    intro i
    have hi := hall i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have hlt : (v i : ℝ) < ((∑ j : Fin n, J i j * v j : ℚ) : ℝ) := by exact_mod_cast hi.2
    simpa [Matrix.mulVec, dotProduct, hJ, Rat.cast_sum, Rat.cast_mul] using hlt
  exact qualitative_supercritical_lfp_lt_one hstoch (fun j => (v j : ℝ)) hv_pos hsup

/-! ## Section 3: Exact `SqrtSum`-Hardness of Quantitative 1-Exit RMC Termination (`EY '09` §4) -/

/-- An instance of the `SqrtSum` decision problem: positive integers `a_1, ..., a_k ≥ 1` and a
rational threshold `K : ℚ`, asking whether `∑_{i=1}^k √(a_i) ≤ K`. -/
structure SqrtSumInstance where
  -- List of positive integer radicands `a_1, ..., a_k`.
  terms : List ℕ
  -- Every radicand is at least `1`.
  terms_pos : ∀ a ∈ terms, 1 ≤ a
  -- At least one term is present.
  terms_nonempty : 0 < terms.length
  -- Rational upper-bound threshold `K`.
  threshold : ℚ

/-- Exact `SqrtSum` decision predicate: `∑_{a ∈ terms} √a ≤ threshold`. -/
noncomputable def SqrtSumLe (inst : SqrtSumInstance) : Prop :=
  (inst.terms.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≤ (inst.threshold : ℝ)

/-- Uniform scaling integer `M := max 1 (max_i a_i)` ensuring `0 < a_i / M^2 ≤ 1` for every term
in `inst`, with polynomial bit-length `O(max_i log a_i)`. -/
def sqrtSumScale (inst : SqrtSumInstance) : ℕ :=
  max 1 (inst.terms.foldr max 1)

/-- `sqrtSumScale inst ≥ 1`. -/
theorem one_le_sqrtSumScale (inst : SqrtSumInstance) : 1 ≤ sqrtSumScale inst :=
  le_max_left 1 _

/-- Every term `a ∈ inst.terms` satisfies `a ≤ sqrtSumScale inst`. -/
theorem mem_le_sqrtSumScale (inst : SqrtSumInstance) {a : ℕ} (ha : a ∈ inst.terms) :
    a ≤ sqrtSumScale inst := by
  have hfold : ∀ (ls : List ℕ), a ∈ ls → a ≤ ls.foldr max 1 := by
    intro ls
    induction ls with
    | nil => intro h; simp at h
    | cons b tl ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)
  exact le_trans (hfold inst.terms ha) (le_max_right 1 _)

/-- Every term `a ∈ inst.terms` satisfies `a ≤ (sqrtSumScale inst) ^ 2`. -/
theorem mem_le_sqrtSumScale_sq (inst : SqrtSumInstance) {a : ℕ} (ha : a ∈ inst.terms) :
    a ≤ (sqrtSumScale inst) ^ 2 := by
  have h1 : a ≤ sqrtSumScale inst := mem_le_sqrtSumScale inst ha
  have hM : 1 ≤ sqrtSumScale inst := one_le_sqrtSumScale inst
  nlinarith

/-- Nonnegativity of the exact gadget constant `(1 / 2) * (1 - a / M^2)` whenever `a ≤ M^2`. -/
theorem sqrtGadget_const_nonneg {a M : ℕ} (hM : 1 ≤ M) (ha : a ≤ M ^ 2) :
    0 ≤ (1 / 2 : ℝ) * (1 - (a : ℝ) / ((M : ℝ) ^ 2)) := by
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hle : (a : ℝ) / ((M : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one hM2_pos]
    exact_mod_cast ha
  linarith

/-- **Exact 1-Variable Square-Root Gadget (`sqrtGadgetPolySys`):**
The quadratic system `x = (1/2)(1 - a/M^2) + (1/2) x^2` has exact least fixed point
`q* = 1 - √a / M`. -/
noncomputable def sqrtGadgetPolySys (a M : ℕ) (hM : 1 ≤ M) (ha : a ≤ M ^ 2) : MonoPolySys 1 :=
  fun _ =>
    [⟨(1 / 2 : ℝ) * (1 - (a : ℝ) / ((M : ℝ) ^ 2)), sqrtGadget_const_nonneg hM ha, []⟩,
     ⟨1 / 2, by norm_num, [0, 0]⟩]

/-- Exact evaluation formula for `sqrtGadgetPolySys`. -/
theorem evalSys_sqrtGadgetPolySys (a M : ℕ) (hM : 1 ≤ M) (ha : a ≤ M ^ 2) (x : Fin 1 → ℝ) :
    evalSys (sqrtGadgetPolySys a M hM ha) x 0 =
      (1 / 2 : ℝ) * (1 - (a : ℝ) / ((M : ℝ) ^ 2)) + (1 / 2 : ℝ) * (x 0) ^ 2 := by
  simp [evalSys, sqrtGadgetPolySys, evalPoly, evalTerm, evalFactors, sq]

/-- **Exact Square-Root Gadget Least Fixed Point (`sqrtGadgetPolySys_lfp_eq`):**
For `1 ≤ M` and `a ≤ M^2`, `lfpSys (sqrtGadgetPolySys a M hM ha) 0 = 1 - Real.sqrt a / M`. -/
theorem sqrtGadgetPolySys_lfp_eq (a M : ℕ) (hM : 1 ≤ M) (ha : a ≤ M ^ 2) :
    lfpSys (sqrtGadgetPolySys a M hM ha) 0 = 1 - Real.sqrt (a : ℝ) / (M : ℝ) := by
  set q : ℝ := 1 - Real.sqrt (a : ℝ) / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have ha_le : (a : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast ha
  have hsqrt_le : Real.sqrt (a : ℝ) ≤ (M : ℝ) := by
    calc
      Real.sqrt (a : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt ha_le
      _ = (M : ℝ) := Real.sqrt_sq (le_of_lt hM_pos)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    have hdiv : Real.sqrt (a : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hsqrt_le
    linarith
  have hsq_div : (Real.sqrt (a : ℝ) / (M : ℝ)) ^ 2 = (a : ℝ) / ((M : ℝ) ^ 2) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
  have hq_fix : evalSys (sqrtGadgetPolySys a M hM ha) (fun _ => q) = fun _ => q := by
    funext i; fin_cases i; dsimp only
    change evalSys (sqrtGadgetPolySys a M hM ha) (fun _ => q) 0 = q
    rw [evalSys_sqrtGadgetPolySys]
    have h1q : (1 - q) ^ 2 = (a : ℝ) / ((M : ℝ) ^ 2) := by
      have : 1 - q = Real.sqrt (a : ℝ) / (M : ℝ) := by dsimp [q]; ring
      rw [this, hsq_div]
    linarith
  have hlfp_le : lfpSys (sqrtGadgetPolySys a M hM ha) 0 ≤ q :=
    lfpSys_le_prefix _ (fun _ => hq0) (le_of_eq hq_fix) 0
  have hlfp_fix : evalSys (sqrtGadgetPolySys a M hM ha)
      (lfpSys (sqrtGadgetPolySys a M hM ha)) 0 =
      lfpSys (sqrtGadgetPolySys a M hM ha) 0 :=
    congrFun (evalSys_lfpSys _ (fun _ => hq0) (le_of_eq hq_fix)) 0
  rw [evalSys_sqrtGadgetPolySys] at hlfp_fix
  set r := lfpSys (sqrtGadgetPolySys a M hM ha) 0
  have h1r_sq : (1 - r) ^ 2 = (Real.sqrt (a : ℝ) / (M : ℝ)) ^ 2 := by
    rw [hsq_div]; linarith
  have h1r_nn : 0 ≤ 1 - r := by
    have hdiv_nn : 0 ≤ Real.sqrt (a : ℝ) / (M : ℝ) := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hM_pos)
    linarith
  have hdiv_nn : 0 ≤ Real.sqrt (a : ℝ) / (M : ℝ) := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hM_pos)
  have h1r_eq : 1 - r = Real.sqrt (a : ℝ) / (M : ℝ) := by
    nlinarith [h1r_nn, hdiv_nn, h1r_sq]
  linarith

/-- **Full Stochastic 1-Exit SCFG for `SqrtSum` Reduction (`sqrtSumSCFG`, `EY '09` Theorem 4.1):**
With `k = inst.terms.length` and `M = sqrtSumScale inst`, defines a strictly stochastic, binary
(quadratic) `SCFG (k + 2)`:
- Variable `0` (start): transitions uniformly with probability `1 / k` to each gadget `i + 1`.
- Variable `i + 1` (`0 ≤ i < k`): `x_{i+1} = (1/2)(1 - a_i/M^2) + (1/2) x_{i+1}^2 + (a_i/(2 M^2)) x_{k+1}`.
- Variable `k + 1` (dead sink): `x_{k+1} = x_{k+1}` (probability `1`, termination `0`). -/
noncomputable def sqrtSumSCFG (inst : SqrtSumInstance) : SCFG (inst.terms.length + 2) where
  prods u :=
    let k := inst.terms.length
    let M := sqrtSumScale inst
    if hu0 : u.val = 0 then
      (List.finRange k).map fun i =>
        ⟨u, 1 / (k : ℝ), by positivity, [⟨i.val + 1, by omega⟩]⟩
    else if huk : u.val ≤ k then
      let idx : Fin k := ⟨u.val - 1, by omega⟩
      let a := inst.terms[idx.val]'idx.isLt
      have ha_mem : a ∈ inst.terms := List.getElem_mem idx.isLt
      have hM : 1 ≤ M := one_le_sqrtSumScale inst
      have ha_sq : a ≤ M ^ 2 := mem_le_sqrtSumScale_sq inst ha_mem
      [⟨u, (1 / 2 : ℝ) * (1 - (a : ℝ) / ((M : ℝ) ^ 2)), sqrtGadget_const_nonneg hM ha_sq, []⟩,
       ⟨u, 1 / 2, by norm_num, [u, u]⟩,
       ⟨u, (a : ℝ) / (2 * (M : ℝ) ^ 2), by positivity, [⟨k + 1, by omega⟩]⟩]
    else
      [⟨u, 1, zero_le_one, [u]⟩]
  lhs_match u r hr := by
    dsimp only at hr
    split_ifs at hr with h0 hk
    · rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; rfl
    · simp at hr; rcases hr with rfl | rfl | rfl <;> rfl
    · simp at hr; subst hr; rfl
  sum_prob_le_one u := by
    dsimp only
    split_ifs with h0 hk
    · rw [List.map_map]
      have hconst : ((List.finRange inst.terms.length).map
          (fun _ : Fin inst.terms.length => (1 / (inst.terms.length : ℝ)))).sum = 1 := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
        have hk_ne : (inst.terms.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt inst.terms_nonempty
        field_simp [hk_ne]
      exact le_of_eq hconst
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hM_ne : (sqrtSumScale inst : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (one_le_sqrtSumScale inst)
      have hsum : (1 / 2 : ℝ) * (1 - (inst.terms[u.val - 1]'(by omega) : ℝ) /
          ((sqrtSumScale inst : ℝ) ^ 2)) + (1 / 2 +
          (inst.terms[u.val - 1]'(by omega) : ℝ) / (2 * (sqrtSumScale inst : ℝ) ^ 2)) = 1 := by
        field_simp [hM_ne]; ring
      exact le_of_eq hsum
    · simp

/-- The compiled monotone polynomial system of `sqrtSumSCFG inst`. -/
noncomputable def sqrtSumPolySys (inst : SqrtSumInstance) : MonoPolySys (inst.terms.length + 2) :=
  scfgToPolySys (sqrtSumSCFG inst)

/-- Exact evaluation of `sqrtSumPolySys inst` at the root node `0`. -/
theorem evalSys_sqrtSumPolySys_root (inst : SqrtSumInstance)
    (x : Fin (inst.terms.length + 2) → ℝ) :
    evalSys (sqrtSumPolySys inst) x ⟨0, by omega⟩ =
      ∑ i : Fin inst.terms.length, (1 / (inst.terms.length : ℝ)) * x ⟨i.val + 1, by omega⟩ := by
  unfold evalSys sqrtSumPolySys scfgToPolySys sqrtSumSCFG evalPoly
  simp only [↓reduceDIte, List.map_map]
  have hmap :
      ((List.finRange inst.terms.length).map
        ((fun t => evalTerm t x) ∘
          (fun r => (⟨r.prob, r.prob_nonneg, r.rhs⟩ : MonoTerm (inst.terms.length + 2))) ∘
          fun i : Fin inst.terms.length =>
            (⟨⟨0, by omega⟩, 1 / (inst.terms.length : ℝ), by positivity, [⟨i.val + 1, by omega⟩]⟩ :
              SCFGRule (inst.terms.length + 2)))) =
      (List.finRange inst.terms.length).map
        (fun i : Fin inst.terms.length => (1 / (inst.terms.length : ℝ)) * x ⟨i.val + 1, by omega⟩) :=
    List.map_congr_left fun i _ => by
      simp [Function.comp_apply, evalTerm, evalFactors]
  simpa only [hmap] using (Fin.sum_univ_def (fun i : Fin inst.terms.length =>
    (1 / (inst.terms.length : ℝ)) * x ⟨i.val + 1, by omega⟩)).symm

/-- Exact evaluation of `sqrtSumPolySys inst` at gadget node `i + 1`. -/
theorem evalSys_sqrtSumPolySys_gadget (inst : SqrtSumInstance) (i : Fin inst.terms.length)
    (x : Fin (inst.terms.length + 2) → ℝ) :
    evalSys (sqrtSumPolySys inst) x ⟨i.val + 1, by omega⟩ =
      (1 / 2 : ℝ) * (1 - ((inst.terms[i.val]'i.isLt : ℕ) : ℝ) / ((sqrtSumScale inst : ℝ) ^ 2)) +
      (1 / 2 : ℝ) * (x ⟨i.val + 1, by omega⟩) ^ 2 +
      (((inst.terms[i.val]'i.isLt : ℕ) : ℝ) / (2 * (sqrtSumScale inst : ℝ) ^ 2)) *
        x ⟨inst.terms.length + 1, by omega⟩ := by
  have hne0 : ¬ (i.val + 1 = 0) := by omega
  have hlek : i.val + 1 ≤ inst.terms.length := by omega
  unfold evalSys sqrtSumPolySys scfgToPolySys sqrtSumSCFG evalPoly
  simp only [hne0, hlek, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    evalTerm, evalFactors, List.prod_cons, List.prod_nil, mul_one, add_zero, sq]
  have hidx : i.val + 1 - 1 = i.val := by omega
  simp only [hidx]
  ring

/-- Exact evaluation of `sqrtSumPolySys inst` at the dead sink node `k + 1`. -/
theorem evalSys_sqrtSumPolySys_dead (inst : SqrtSumInstance)
    (x : Fin (inst.terms.length + 2) → ℝ) :
    evalSys (sqrtSumPolySys inst) x ⟨inst.terms.length + 1, by omega⟩ =
      x ⟨inst.terms.length + 1, by omega⟩ := by
  have hne0 : ¬ (inst.terms.length + 1 = 0) := by omega
  have hnotle : ¬ (inst.terms.length + 1 ≤ inst.terms.length) := by omega
  unfold evalSys sqrtSumPolySys scfgToPolySys sqrtSumSCFG evalPoly
  simp only [hne0, hnotle, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    evalTerm, evalFactors, List.prod_cons, List.prod_nil, one_mul, mul_one, add_zero]

/-- `sqrtSumSCFG inst` is binary (degree `≤ 2`), quadratic, and strictly stochastic (`P(1) = 1`). -/
theorem sqrtSumSCFG_spec (inst : SqrtSumInstance) :
    IsBinarySCFG (sqrtSumSCFG inst) ∧
    IsQuadraticSys (sqrtSumPolySys inst) ∧
    IsStochastic (sqrtSumPolySys inst) := by
  have hbin : IsBinarySCFG (sqrtSumSCFG inst) := by
    intro u r hr
    unfold sqrtSumSCFG at hr
    dsimp only at hr
    split_ifs at hr with h0 hk
    · rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; simp
    · simp at hr; rcases hr with rfl | rfl | rfl <;> simp
    · simp at hr; subst hr; simp
  refine ⟨hbin, isQuadraticSys_of_isBinarySCFG hbin, ?_⟩
  funext u
  by_cases h0 : u.val = 0
  · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
    rw [hu, evalSys_sqrtSumPolySys_root]
    simp only [onesVec, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : (inst.terms.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt inst.terms_nonempty
    field_simp [hk_ne]
  · by_cases hk : u.val ≤ inst.terms.length
    · let idx : Fin inst.terms.length := ⟨u.val - 1, by omega⟩
      have hu : u = ⟨idx.val + 1, by omega⟩ := by ext; dsimp [idx]; omega
      rw [hu, evalSys_sqrtSumPolySys_gadget]
      simp only [onesVec, one_pow, mul_one]
      have hM_ne : (sqrtSumScale inst : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (one_le_sqrtSumScale inst)
      field_simp [hM_ne]; ring
    · have hu : u = ⟨inst.terms.length + 1, by omega⟩ := by ext; simp only; omega
      rw [hu, evalSys_sqrtSumPolySys_dead]

/-- Exact least fixed point of the dead sink and every gadget variable in `sqrtSumPolySys inst`. -/
theorem sqrtSumPolySys_lfp_components (inst : SqrtSumInstance) :
    lfpSys (sqrtSumPolySys inst) ⟨inst.terms.length + 1, by omega⟩ = 0 ∧
    ∀ i : Fin inst.terms.length,
      lfpSys (sqrtSumPolySys inst) ⟨i.val + 1, by omega⟩ =
        1 - Real.sqrt ((inst.terms[i.val]'i.isLt : ℕ) : ℝ) / (sqrtSumScale inst : ℝ) := by
  let k := inst.terms.length
  let M := sqrtSumScale inst
  have hM : 1 ≤ M := one_le_sqrtSumScale inst
  have hdead_iter : ∀ t : ℕ, kleeneIter (sqrtSumPolySys inst) t ⟨k + 1, by omega⟩ = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change evalSys (sqrtSumPolySys inst) (kleeneIter (sqrtSumPolySys inst) t) ⟨k + 1, by omega⟩ = 0
      rw [evalSys_sqrtSumPolySys_dead, ih]
  have hdead : lfpSys (sqrtSumPolySys inst) ⟨k + 1, by omega⟩ = 0 := by
    unfold lfpSys
    have hfun : (fun t => kleeneIter (sqrtSumPolySys inst) t ⟨k + 1, by omega⟩) = fun _ => 0 :=
      funext hdead_iter
    rw [hfun, ciSup_const]
  refine ⟨hdead, fun i => ?_⟩
  let a := inst.terms[i.val]'i.isLt
  have ha_sq : a ≤ M ^ 2 := mem_le_sqrtSumScale_sq inst (List.getElem_mem i.isLt)
  have hiter_eq : ∀ t : ℕ,
      kleeneIter (sqrtSumPolySys inst) t ⟨i.val + 1, by omega⟩ =
        kleeneIter (sqrtGadgetPolySys a M hM ha_sq) t 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change evalSys (sqrtSumPolySys inst) (kleeneIter (sqrtSumPolySys inst) t) ⟨i.val + 1, by omega⟩ =
        evalSys (sqrtGadgetPolySys a M hM ha_sq) (kleeneIter (sqrtGadgetPolySys a M hM ha_sq) t) 0
      rw [evalSys_sqrtSumPolySys_gadget, evalSys_sqrtGadgetPolySys, ih, hdead_iter t, mul_zero,
        add_zero]
  have hlfp_eq :
      lfpSys (sqrtSumPolySys inst) ⟨i.val + 1, by omega⟩ =
        lfpSys (sqrtGadgetPolySys a M hM ha_sq) 0 := by
    unfold lfpSys
    congr 1; funext t; exact hiter_eq t
  rw [hlfp_eq, sqrtGadgetPolySys_lfp_eq a M hM ha_sq]

/-- **Exact Closed Form for the Root Termination Probability of `sqrtSumSCFG`:**
`scfgTermProb (sqrtSumSCFG inst) 0 = 1 - (∑_{a ∈ inst.terms} √a) / (k * M)`. -/
theorem sqrtSumSCFG_lfp_root (inst : SqrtSumInstance) :
    scfgTermProb (sqrtSumSCFG inst) ⟨0, by omega⟩ =
      1 - (inst.terms.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum /
        ((inst.terms.length : ℝ) * (sqrtSumScale inst : ℝ)) := by
  rw [scfgTermProb_eq_lfpSys]
  change lfpSys (sqrtSumPolySys inst) ⟨0, by omega⟩ = _
  have hfix := congrFun (subStochastic_lfp_exists_inUnitBox
    (sqrtSumSCFG_spec inst).2.2.isSubStochastic).2.1 ⟨0, by omega⟩
  rw [← hfix, evalSys_sqrtSumPolySys_root]
  have hcomp := (sqrtSumPolySys_lfp_components inst).2
  simp_rw [hcomp]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.sum_div]
  have hlist_sum :
      (∑ i : Fin inst.terms.length, Real.sqrt ((inst.terms[i.val]'i.isLt : ℕ) : ℝ)) =
        (inst.terms.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum := by
    rw [Fin.sum_univ_def]
    have hofFn : inst.terms.map (fun a : ℕ => Real.sqrt (a : ℝ)) =
        (List.finRange inst.terms.length).map
          (fun i : Fin inst.terms.length => Real.sqrt ((inst.terms[i.val]'i.isLt : ℕ) : ℝ)) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp
    rw [hofFn]
  rw [hlist_sum]
  have hk_ne : (inst.terms.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt inst.terms_nonempty
  have hM_ne : (sqrtSumScale inst : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (one_le_sqrtSumScale inst)
  field_simp [hk_ne, hM_ne]

/-- **Etessami–Yannakakis (2009) Theorem 4.1 (`ey09_sqrtSum_reduces_to_oneExitRMC_threshold`):**
The `SqrtSum` problem `∑ √a_i ≤ K` reduces via a polynomial-size strictly stochastic quadratic
1-exit SCFG (`sqrtSumSCFG inst`, with `k + 2` variables and rational coefficients of denominator
dividing `2 k M^2`) to the quantitative termination threshold problem `q*_0 ≥ τ`! -/
theorem ey09_sqrtSum_reduces_to_oneExitRMC_threshold (inst : SqrtSumInstance) :
    SqrtSumLe inst ↔
      1 - (inst.threshold : ℝ) / ((inst.terms.length : ℝ) * (sqrtSumScale inst : ℝ)) ≤
        scfgTermProb (sqrtSumSCFG inst) ⟨0, by omega⟩ := by
  rw [SqrtSumLe, sqrtSumSCFG_lfp_root]
  have hk_pos : (0 : ℝ) < (inst.terms.length : ℝ) := by exact_mod_cast inst.terms_nonempty
  have hM_pos : (0 : ℝ) < (sqrtSumScale inst : ℝ) := by
    exact_mod_cast one_le_sqrtSumScale inst
  have hden_pos : (0 : ℝ) < (inst.terms.length : ℝ) * (sqrtSumScale inst : ℝ) :=
    mul_pos hk_pos hM_pos
  constructor
  · intro hle
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hden_pos)
    linarith
  · intro hge
    have hdiv : (inst.terms.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum /
        ((inst.terms.length : ℝ) * (sqrtSumScale inst : ℝ)) ≤
        (inst.threshold : ℝ) / ((inst.terms.length : ℝ) * (sqrtSumScale inst : ℝ)) := by linarith
    exact (div_le_div_iff_of_pos_right hden_pos).mp hdiv

/-- Concrete `SqrtSum` witness instance `[2, 3]` with rational threshold `K = 4`
(`√2 + √3 < 3.15 ≤ 4`, giving a concrete rational threshold test `q*_0 ≥ 1 - 4 / 6 = 1 / 3`). -/
def sqrtSumWitness23 : SqrtSumInstance where
  terms := [2, 3]
  terms_pos := by intro a ha; simp at ha; rcases ha with rfl | rfl <;> omega
  terms_nonempty := by decide
  threshold := 4

/-- Concrete verification of `ey09_sqrtSum_reduces_to_oneExitRMC_threshold` on `[2, 3]` with `K = 4`:
`sqrtSumScale = 3`, `√2 + √3 ≤ 4`, and `scfgTermProb (sqrtSumSCFG sqrtSumWitness23) 0 ≥ 1 / 3`. -/
theorem sqrtSumWitness23_verified :
    sqrtSumScale sqrtSumWitness23 = 3 ∧
    SqrtSumLe sqrtSumWitness23 ∧
    (1 / 3 : ℝ) ≤ scfgTermProb (sqrtSumSCFG sqrtSumWitness23) ⟨0, by omega⟩ := by
  have hscale : sqrtSumScale sqrtSumWitness23 = 3 := by decide
  have hle : SqrtSumLe sqrtSumWitness23 := by
    unfold SqrtSumLe sqrtSumWitness23
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_ofNat, Rat.cast_ofNat]
    have h2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
    have h3 : Real.sqrt 3 ≤ 2 := by
      calc Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  have hprob := (ey09_sqrtSum_reduces_to_oneExitRMC_threshold sqrtSumWitness23).mp hle
  rw [hscale] at hprob
  refine ⟨hscale, hle, ?_⟩
  simpa [sqrtSumWitness23] using (by linarith : (1 / 3 : ℝ) ≤ 1 - (4 : ℝ) / ((2 : ℝ) * (3 : ℝ))).trans hprob

end PNP.OneExitRMCQualitativeAndSqrtSumCore
