/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import PNP.GR62CFGLeastFixedPointCore

/-!
# Recursive Markov Chains, Stochastic Context-Free Grammars & Least Fixed Points

This module formalizes the monotone polynomial fixed-point theory of Recursive Markov Chains
(RMCs) and Stochastic Context-Free Grammars (SCFGs) introduced by K. Etessami and M. Yannakakis,
*Recursive Markov Chains, Stochastic Grammars, and Monotone Systems of Nonlinear Equations*,
*Journal of the ACM* **56**(1):1–66 (2009), `doi:10.1145/1462153.1462154`.

## Scope & External Prior-Art Deductions

- Strictly deducts and credits upstream-closed `facebookresearch/atlas-lean` modules
  `BinaryGrammarTermination.lean`, `ProbabilisticTermination.lean`, and
  `MultitypeGaltonWatson.lean`, `TauCetiProject/TauCeti` `GaltonWatson/Extinction.lean`,
  `google-deepmind/formal-papers` `PosSLP.lean` / `BSSPosSLP.lean`, and live
  `PNP.GR62CFGLeastFixedPointCore` (`gr62_cfl_iff_lfp_poly_system`).
- Extends strictly beyond single-grammar/Galton–Watson termination to general `n`-variable
  monotone polynomial systems (`MonoPolySys n`), exact symbolic Jacobians and Taylor bounds on
  `ℝ_{\ge 0}^n`, concrete multi-exit and 1-exit RMCs, bidirectional SCFG↔1-exit RMC
  preservation of least fixed points, the exact support bridge to Ginsburg–Rice CFG polynomial
  systems, the irrational SCFG witness `q* = 1 - √2 / 2`, and the `EY '09` doubly-exponentially
  small termination probability family `q_k = 2^{-2^{k-1}}` (`q_8 = 2^{-128}`).

## Main Definitions & Theorems

1. **Monotone Polynomial Systems (`MonoTerm`, `MonoPoly`, `MonoPolySys`, `evalSys`):**
   - Nonnegativity, monotonicity on `ℝ_{\ge 0}^n`, continuity, sub-stochastic invariance on
     `[0, 1]^n`, Kleene iteration `kleeneIter`, and least fixed point `lfpSys` via monotone
     convergence (`tendsto_kleeneIter_lfpSys`, `evalSys_lfpSys`, `lfpSys_le_prefix`).
2. **Exact Symbolic Jacobian & Multivariate Convexity (`derivPoly`, `jacobianMat`):**
   - Exact nonnegative partial derivatives on `ℝ_{\ge 0}^n`, exact quadratic remainder
     decomposition (`evalPoly_sub_eq_jacobian_add_quad` for degree `≤ 2`), and exact Taylor
     sandwich `P(x) + P'(x)(y - x) ≤ P(y) ≤ P(x) + P'(y)(y - x)` for `0 ≤ x ≤ y`.
3. **Concrete RMCs, 1-Exit RMCs & SCFGs (`GeneralRMC`, `OneExitRMC`, `SCFG`):**
   - Multi-exit RMC compilation to sub-stochastic quadratic systems (`isSubStochastic_generalRMC`),
     exact `OneExitRMC` ↔ `SCFG` least-fixed-point preservation, and the live Ginsburg–Rice
     support correspondence (`scfg_lfp_pos_iff_support_nonempty`).
4. **Exact Quantitative `EY '09` Witnesses:**
   - Stochastic irrational SCFG with exact least fixed point `1 - √2 / 2`
     (`irrational_scfg_lfp_eq`, `irrational_scfg_lfp_irrational`).
   - Doubly-exponentially small termination probability family `q_k = 2^{-2^{k-1}}`
     (`ey09_doubly_exp_lfp_exact`) and concrete `q_8 = 2^{-128}` (`ey09_q8_eq_two_pow_neg_128`).
-/

set_option autoImplicit false

namespace PNP.RecursiveMarkovChainLFPCore

open Filter Topology

/-! ## Section 1: Monotone Polynomial Systems over `ℝ_{\ge 0}` -/

/-- A single nonnegative monomial `coeff * ∏_{i ∈ factors} x_i` in `n` real variables. -/
structure MonoTerm (n : ℕ) where
  -- Nonnegative real coefficient of the monomial.
  coeff : ℝ
  -- Proof that the coefficient is nonnegative.
  coeff_nonneg : 0 ≤ coeff
  -- Multiset (represented as a list) of variable indices multiplied together.
  factors : List (Fin n)

/-- A nonnegative multivariate polynomial represented as a finite sum of `MonoTerm n`. -/
abbrev MonoPoly (n : ℕ) := List (MonoTerm n)

/-- A monotone polynomial system `x = P(x)` in `n` variables (`EY '09`, §2). -/
abbrev MonoPolySys (n : ℕ) := Fin n → MonoPoly n

/-- Product of variables listed in `fs` evaluated at `x : Fin n → ℝ`. -/
def evalFactors {n : ℕ} (fs : List (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (fs.map x).prod

/-- Evaluation of a single nonnegative monomial at `x : Fin n → ℝ`. -/
def evalTerm {n : ℕ} (t : MonoTerm n) (x : Fin n → ℝ) : ℝ :=
  t.coeff * evalFactors t.factors x

/-- Evaluation of a nonnegative polynomial at `x : Fin n → ℝ`. -/
def evalPoly {n : ℕ} (p : MonoPoly n) (x : Fin n → ℝ) : ℝ :=
  (p.map (fun t => evalTerm t x)).sum

/-- Evaluation of a monotone polynomial system `P : MonoPolySys n` at `x : Fin n → ℝ`. -/
def evalSys {n : ℕ} (P : MonoPolySys n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => evalPoly (P i) x

/-- All-ones vector in `ℝ^n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Predicate stating that a vector lies in the unit hypercube `[0, 1]^n`. -/
def InUnitBox {n : ℕ} (x : Fin n → ℝ) : Prop :=
  0 ≤ x ∧ x ≤ onesVec n

/-- Predicate stating that every monomial in `p` has degree at most `d`. -/
def HasDegreeLe {n : ℕ} (d : ℕ) (p : MonoPoly n) : Prop :=
  ∀ t ∈ p, t.factors.length ≤ d

/-- Predicate stating that every polynomial in `P` has degree at most `2` (quadratic system). -/
def IsQuadraticSys {n : ℕ} (P : MonoPolySys n) : Prop :=
  ∀ i, HasDegreeLe 2 (P i)

/-- A monotone polynomial system is sub-stochastic if `P(1) ≤ 1` coordinatewise. -/
def IsSubStochastic {n : ℕ} (P : MonoPolySys n) : Prop :=
  evalSys P (onesVec n) ≤ onesVec n

/-- A monotone polynomial system is stochastic (conservative) if `P(1) = 1`. -/
def IsStochastic {n : ℕ} (P : MonoPolySys n) : Prop :=
  evalSys P (onesVec n) = onesVec n

/-- Every stochastic system is sub-stochastic. -/
theorem IsStochastic.isSubStochastic {n : ℕ} {P : MonoPolySys n}
    (h : IsStochastic P) : IsSubStochastic P := by
  rw [IsSubStochastic, h]

/-- Evaluation of the empty factor list is `1`. -/
@[simp]
theorem evalFactors_nil {n : ℕ} (x : Fin n → ℝ) : evalFactors [] x = 1 := rfl

/-- Evaluation of a cons factor list splits as head times tail. -/
@[simp]
theorem evalFactors_cons {n : ℕ} (i : Fin n) (fs : List (Fin n)) (x : Fin n → ℝ) :
    evalFactors (i :: fs) x = x i * evalFactors fs x := by
  simp [evalFactors]

/-- Evaluation of appended factor lists is the product of evaluations. -/
theorem evalFactors_append {n : ℕ} (fs gs : List (Fin n)) (x : Fin n → ℝ) :
    evalFactors (fs ++ gs) x = evalFactors fs x * evalFactors gs x := by
  simp [evalFactors, List.map_append, List.prod_append]

/-- Evaluation of any factor list at `onesVec n` equals `1`. -/
@[simp]
theorem evalFactors_onesVec {n : ℕ} (fs : List (Fin n)) :
    evalFactors fs (onesVec n) = 1 := by
  induction fs with
  | nil => rfl
  | cons i tl ih => simp [onesVec, ih]

/-- Evaluation of a factor list on a nonnegative vector is nonnegative. -/
theorem evalFactors_nonneg {n : ℕ} (fs : List (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ evalFactors fs x := by
  induction fs with
  | nil => simp
  | cons i tl ih =>
    rw [evalFactors_cons]
    exact mul_nonneg (hx i) ih

/-- Evaluation of a factor list is monotone on `ℝ_{\ge 0}^n`. -/
theorem evalFactors_mono {n : ℕ} (fs : List (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : evalFactors fs x ≤ evalFactors fs y := by
  induction fs with
  | nil => simp
  | cons i tl ih =>
    rw [evalFactors_cons, evalFactors_cons]
    have hy : 0 ≤ y := le_trans hx hxy
    exact mul_le_mul (hxy i) ih (evalFactors_nonneg tl hx) (hy i)

/-- Evaluation of a factor list is continuous on `Fin n → ℝ`. -/
theorem continuous_evalFactors {n : ℕ} (fs : List (Fin n)) :
    Continuous (fun x : Fin n → ℝ => evalFactors fs x) := by
  induction fs with
  | nil => simpa using continuous_const
  | cons i tl ih =>
    simp only [evalFactors_cons]
    exact (continuous_apply i).mul ih

/-- Evaluation of a `MonoTerm` at `onesVec n` equals its coefficient. -/
@[simp]
theorem evalTerm_onesVec {n : ℕ} (t : MonoTerm n) :
    evalTerm t (onesVec n) = t.coeff := by
  simp [evalTerm]

/-- Evaluation of a `MonoTerm` on a nonnegative vector is nonnegative. -/
theorem evalTerm_nonneg {n : ℕ} (t : MonoTerm n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ evalTerm t x :=
  mul_nonneg t.coeff_nonneg (evalFactors_nonneg t.factors hx)

/-- Evaluation of a `MonoTerm` is monotone on `ℝ_{\ge 0}^n`. -/
theorem evalTerm_mono {n : ℕ} (t : MonoTerm n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : evalTerm t x ≤ evalTerm t y :=
  mul_le_mul_of_nonneg_left (evalFactors_mono t.factors hx hxy) t.coeff_nonneg

/-- Evaluation of a `MonoTerm` is continuous on `Fin n → ℝ`. -/
theorem continuous_evalTerm {n : ℕ} (t : MonoTerm n) :
    Continuous (fun x : Fin n → ℝ => evalTerm t x) :=
  continuous_const.mul (continuous_evalFactors t.factors)

/-- Evaluation of the empty polynomial is `0`. -/
@[simp]
theorem evalPoly_nil {n : ℕ} (x : Fin n → ℝ) : evalPoly ([] : MonoPoly n) x = 0 := rfl

/-- Evaluation of a cons polynomial is head plus tail. -/
@[simp]
theorem evalPoly_cons {n : ℕ} (t : MonoTerm n) (p : MonoPoly n) (x : Fin n → ℝ) :
    evalPoly (t :: p) x = evalTerm t x + evalPoly p x := by
  simp [evalPoly]

/-- Evaluation of appended polynomials is the sum of evaluations. -/
theorem evalPoly_append {n : ℕ} (p q : MonoPoly n) (x : Fin n → ℝ) :
    evalPoly (p ++ q) x = evalPoly p x + evalPoly q x := by
  simp [evalPoly, List.map_append, List.sum_append]

/-- Evaluation of a `MonoPoly` on a nonnegative vector is nonnegative. -/
theorem evalPoly_nonneg {n : ℕ} (p : MonoPoly n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ evalPoly p x := by
  induction p with
  | nil => simp
  | cons t tl ih =>
    rw [evalPoly_cons]
    exact add_nonneg (evalTerm_nonneg t hx) ih

/-- Evaluation of a `MonoPoly` is monotone on `ℝ_{\ge 0}^n`. -/
theorem evalPoly_mono {n : ℕ} (p : MonoPoly n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : evalPoly p x ≤ evalPoly p y := by
  induction p with
  | nil => simp
  | cons t tl ih =>
    rw [evalPoly_cons, evalPoly_cons]
    exact add_le_add (evalTerm_mono t hx hxy) ih

/-- Evaluation of a `MonoPoly` is continuous on `Fin n → ℝ`. -/
theorem continuous_evalPoly {n : ℕ} (p : MonoPoly n) :
    Continuous (fun x : Fin n → ℝ => evalPoly p x) := by
  induction p with
  | nil => simpa using continuous_const
  | cons t tl ih =>
    simp only [evalPoly_cons]
    exact (continuous_evalTerm t).add ih

/-- Evaluation of a `MonoPolySys` maps nonnegative vectors to nonnegative vectors. -/
theorem evalSys_nonneg {n : ℕ} (P : MonoPolySys n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ evalSys P x := fun i => evalPoly_nonneg (P i) hx

/-- Evaluation of a `MonoPolySys` is monotone on `ℝ_{\ge 0}^n`. -/
theorem evalSys_mono {n : ℕ} (P : MonoPolySys n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : evalSys P x ≤ evalSys P y :=
  fun i => evalPoly_mono (P i) hx hxy

/-- Evaluation of a `MonoPolySys` is continuous on `Fin n → ℝ`. -/
theorem continuous_evalSys {n : ℕ} (P : MonoPolySys n) :
    Continuous (evalSys P) :=
  continuous_pi (fun i => continuous_evalPoly (P i))

/-- A sub-stochastic system maps the unit hypercube `[0, 1]^n` into `[0, 1]^n`. -/
theorem evalSys_inUnitBox {n : ℕ} {P : MonoPolySys n} (hsub : IsSubStochastic P)
    {x : Fin n → ℝ} (hx : InUnitBox x) : InUnitBox (evalSys P x) :=
  ⟨evalSys_nonneg P hx.1, le_trans (evalSys_mono P hx.1 hx.2) hsub⟩

/-! ## Section 2: Kleene Iteration & Least Fixed Point `lfpSys` -/

/-- The `k`-th Kleene iterate `κ^{(k)} = P^k(0)` of a monotone polynomial system `P`. -/
def kleeneIter {n : ℕ} (P : MonoPolySys n) : ℕ → (Fin n → ℝ)
  | 0 => 0
  | k + 1 => evalSys P (kleeneIter P k)

/-- Every Kleene iterate is coordinatewise nonnegative. -/
theorem kleeneIter_nonneg {n : ℕ} (P : MonoPolySys n) : ∀ k, 0 ≤ kleeneIter P k
  | 0 => le_rfl
  | k + 1 => evalSys_nonneg P (kleeneIter_nonneg P k)

/-- Kleene iteration is step-monotone: `κ^{(k)} ≤ κ^{(k + 1)}`. -/
theorem kleeneIter_step_le {n : ℕ} (P : MonoPolySys n) :
    ∀ k, kleeneIter P k ≤ kleeneIter P (k + 1)
  | 0 => evalSys_nonneg P le_rfl
  | k + 1 => evalSys_mono P (kleeneIter_nonneg P k) (kleeneIter_step_le P k)

/-- Kleene iteration is globally monotone in the iteration index `k`. -/
theorem kleeneIter_mono {n : ℕ} (P : MonoPolySys n) : Monotone (kleeneIter P) :=
  monotone_nat_of_le_succ (kleeneIter_step_le P)

/-- Every Kleene iterate lies below every nonnegative pre-fixed point `y` (`P(y) ≤ y`). -/
theorem kleeneIter_le_prefix {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) : ∀ k, kleeneIter P k ≤ y
  | 0 => hy0
  | k + 1 => le_trans (evalSys_mono P (kleeneIter_nonneg P k) (kleeneIter_le_prefix P hy0 hyp k)) hyp

/-- For a sub-stochastic system, every Kleene iterate lies in `[0, 1]^n`. -/
theorem kleeneIter_inUnitBox {n : ℕ} {P : MonoPolySys n} (hsub : IsSubStochastic P) (k : ℕ) :
    InUnitBox (kleeneIter P k) :=
  ⟨kleeneIter_nonneg P k, kleeneIter_le_prefix P (fun _ => zero_le_one) hsub k⟩

/-- The least fixed point `q*` of `P`, defined coordinatewise as `⨆ k, κ^{(k)}_i`. -/
noncomputable def lfpSys {n : ℕ} (P : MonoPolySys n) : Fin n → ℝ :=
  fun i => ⨆ k : ℕ, kleeneIter P k i

/-- Coordinatewise Kleene iterates are bounded above whenever `P` admits a nonnegative
pre-fixed point `y`. -/
theorem kleeneIter_bddAbove_of_prefix {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) (i : Fin n) :
    BddAbove (Set.range (fun k => kleeneIter P k i)) :=
  ⟨y i, by rintro _ ⟨k, rfl⟩; exact kleeneIter_le_prefix P hy0 hyp k i⟩

/-- Each Kleene iterate lies below `lfpSys P` whenever `P` admits a nonnegative pre-fixed point. -/
theorem kleeneIter_le_lfpSys {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) (k : ℕ) :
    kleeneIter P k ≤ lfpSys P :=
  fun i => le_ciSup (kleeneIter_bddAbove_of_prefix P hy0 hyp i) k

/-- The least fixed point `lfpSys P` is nonnegative whenever a nonnegative pre-fixed point exists. -/
theorem lfpSys_nonneg {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) : 0 ≤ lfpSys P :=
  kleeneIter_le_lfpSys P hy0 hyp 0

/-- The least fixed point lies below every nonnegative pre-fixed point `y` (`P(y) ≤ y`). -/
theorem lfpSys_le_prefix {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) : lfpSys P ≤ y :=
  fun i => ciSup_le (fun k => kleeneIter_le_prefix P hy0 hyp k i)

/-- **Kleene Monotone Convergence (`tendsto_kleeneIter_lfpSys`):**
Whenever `P` admits a nonnegative pre-fixed point, `kleeneIter P k → lfpSys P` as `k → ∞`. -/
theorem tendsto_kleeneIter_lfpSys {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) :
    Tendsto (kleeneIter P) atTop (nhds (lfpSys P)) := by
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_atTop_ciSup (fun a b hab => kleeneIter_mono P hab i)
    (kleeneIter_bddAbove_of_prefix P hy0 hyp i)

/-- **Kleene–Tarski Fixed-Point Theorem for Monotone Polynomial Systems (`evalSys_lfpSys`):**
Whenever `P` admits a nonnegative pre-fixed point `y`, `lfpSys P` is a fixed point of `evalSys P`
(and by `lfpSys_le_prefix`, the unique least nonnegative fixed point). -/
theorem evalSys_lfpSys {n : ℕ} (P : MonoPolySys n) {y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) :
    evalSys P (lfpSys P) = lfpSys P := by
  have h1 : Tendsto (fun k => evalSys P (kleeneIter P k)) atTop (nhds (evalSys P (lfpSys P))) :=
    ((continuous_evalSys P).tendsto (lfpSys P)).comp (tendsto_kleeneIter_lfpSys P hy0 hyp)
  have h2 : Tendsto (fun k => kleeneIter P (k + 1)) atTop (nhds (lfpSys P)) :=
    (tendsto_kleeneIter_lfpSys P hy0 hyp).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- Every sub-stochastic monotone polynomial system has a least nonnegative fixed point in
`[0, 1]^n` (`EY '09`, Theorem 3.2). -/
theorem subStochastic_lfp_exists_inUnitBox {n : ℕ} {P : MonoPolySys n}
    (hsub : IsSubStochastic P) :
    InUnitBox (lfpSys P) ∧ evalSys P (lfpSys P) = lfpSys P ∧
      ∀ y, 0 ≤ y → evalSys P y ≤ y → lfpSys P ≤ y :=
  ⟨⟨lfpSys_nonneg P (fun _ => zero_le_one) hsub,
    lfpSys_le_prefix P (fun _ => zero_le_one) hsub⟩,
   evalSys_lfpSys P (fun _ => zero_le_one) hsub,
   fun _ hy0 hyp => lfpSys_le_prefix P hy0 hyp⟩

/-! ## Section 3: Exact Symbolic Jacobian, Taylor Sandwich & Quadratic Decomposition -/

/-- Exact symbolic partial derivative of a factor list `fs` with respect to variable `j`,
returned as a list of factor lists (one for each occurrence of `j` in `fs`, with that occurrence
removed). -/
def derivFactors {n : ℕ} (j : Fin n) : List (Fin n) → List (List (Fin n))
  | [] => []
  | i :: tl =>
    (if i = j then [tl] else []) ++ (derivFactors j tl).map (fun rest => i :: rest)

/-- Exact symbolic partial derivative of a `MonoTerm` with respect to variable `j`. -/
def derivTerm {n : ℕ} (j : Fin n) (t : MonoTerm n) : MonoPoly n :=
  (derivFactors j t.factors).map (fun fs => ⟨t.coeff, t.coeff_nonneg, fs⟩)

/-- Exact symbolic partial derivative of a `MonoPoly` with respect to variable `j`. -/
def derivPoly {n : ℕ} (j : Fin n) (p : MonoPoly n) : MonoPoly n :=
  p.flatMap (derivTerm j)

/-- Exact Jacobian matrix `P'(x)` of a monotone polynomial system `P` evaluated at `x`. -/
def jacobianMat {n : ℕ} (P : MonoPolySys n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => evalPoly (derivPoly j (P i)) x

/-- Every entry of the Jacobian matrix `P'(x)` is nonnegative on `ℝ_{\ge 0}^n`. -/
theorem jacobianMat_nonneg {n : ℕ} (P : MonoPolySys n) {x : Fin n → ℝ} (hx : 0 ≤ x)
    (i j : Fin n) : 0 ≤ jacobianMat P x i j :=
  evalPoly_nonneg (derivPoly j (P i)) hx

/-- The Jacobian matrix `P'(x)` is entrywise monotone on `ℝ_{\ge 0}^n`. -/
theorem jacobianMat_mono {n : ℕ} (P : MonoPolySys n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (i j : Fin n) :
    jacobianMat P x i j ≤ jacobianMat P y i j :=
  evalPoly_mono (derivPoly j (P i)) hx hxy

/-- Auxiliary evaluation of `derivFactors j fs` summed over its factor lists. -/
def evalDerivFactors {n : ℕ} (j : Fin n) (fs : List (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ((derivFactors j fs).map (fun gs => evalFactors gs x)).sum

/-- Evaluation of `derivTerm j t` equals `t.coeff * evalDerivFactors j t.factors x`. -/
theorem evalPoly_derivTerm {n : ℕ} (j : Fin n) (t : MonoTerm n) (x : Fin n → ℝ) :
    evalPoly (derivTerm j t) x = t.coeff * evalDerivFactors j t.factors x := by
  unfold derivTerm evalPoly evalDerivFactors
  rw [List.map_map]
  induction derivFactors j t.factors with
  | nil => simp
  | cons gs tl ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, evalTerm] at ih ⊢
    rw [ih, mul_add]

/-- Evaluation of `derivPoly j p` distributes over polynomial cons. -/
theorem evalPoly_derivPoly_cons {n : ℕ} (j : Fin n) (t : MonoTerm n) (p : MonoPoly n)
    (x : Fin n → ℝ) :
    evalPoly (derivPoly j (t :: p)) x = evalPoly (derivTerm j t) x + evalPoly (derivPoly j p) x := by
  simp [derivPoly, evalPoly_append]

/-- Product-rule expansion of `evalDerivFactors j (i :: tl) x`. -/
theorem evalDerivFactors_cons {n : ℕ} (j i : Fin n) (tl : List (Fin n)) (x : Fin n → ℝ) :
    evalDerivFactors j (i :: tl) x =
      (if i = j then evalFactors tl x else 0) + x i * evalDerivFactors j tl x := by
  have hdef : evalDerivFactors j (i :: tl) x =
      (((if i = j then [tl] else []) ++ (derivFactors j tl).map (fun rest => i :: rest)).map
        (fun gs => evalFactors gs x)).sum := rfl
  rw [hdef, List.map_append, List.sum_append]
  have h1 : ((if i = j then [tl] else []).map (fun gs => evalFactors gs x)).sum =
      if i = j then evalFactors tl x else 0 := by
    by_cases h : i = j <;> simp [h]
  have h2 : (((derivFactors j tl).map (fun rest => i :: rest)).map
      (fun gs => evalFactors gs x)).sum =
      x i * evalDerivFactors j tl x := by
    unfold evalDerivFactors
    rw [List.map_map]
    induction derivFactors j tl with
    | nil => simp
    | cons gs rest ih =>
      simp only [List.map_cons, Function.comp_apply, List.sum_cons, evalFactors_cons] at ih ⊢
      rw [ih, mul_add]
  rw [h1, h2]

/-- Exact directional derivative along a ray `t ↦ x + t • v` for any factor list `fs`. -/
theorem hasDerivAt_evalFactors_ray {n : ℕ} (fs : List (Fin n)) (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evalFactors fs (fun k => x k + s * v k))
      (∑ j : Fin n, evalDerivFactors j fs (fun k => x k + t * v k) * v j) t := by
  induction fs with
  | nil =>
    simp only [evalFactors_nil, evalDerivFactors, derivFactors, List.map_nil, List.sum_nil,
      zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const t 1
  | cons i tl ih =>
    have hhead : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * v i) (1 * v i) t :=
        (hasDerivAt_id t).mul_const (v i)
      have h2 := (hasDerivAt_const t (x i)).add h1
      rwa [zero_add, one_mul] at h2
    have hprod := hhead.mul ih
    convert hprod using 1
    · funext s; simp [evalFactors_cons]
    · simp_rw [evalDerivFactors_cons]
      have hsplit :
          (∑ j : Fin n,
            ((if i = j then evalFactors tl (fun k => x k + t * v k) else 0) +
              (x i + t * v i) * evalDerivFactors j tl (fun k => x k + t * v k)) * v j) =
          (∑ j : Fin n, (if i = j then evalFactors tl (fun k => x k + t * v k) * v j else 0)) +
            (x i + t * v i) * ∑ j : Fin n, evalDerivFactors j tl (fun k => x k + t * v k) * v j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h] <;> ring
      rw [hsplit]
      have hite : ∑ j : Fin n, (if i = j then evalFactors tl (fun k => x k + t * v k) * v j else 0) =
          evalFactors tl (fun k => x k + t * v k) * v i := by
        simp [Finset.sum_ite_eq]
      rw [hite, mul_comm (evalFactors tl (fun k => x k + t * v k)) (v i)]

/-- Exact directional derivative along a ray `t ↦ x + t • v` for any `MonoPoly`. -/
theorem hasDerivAt_evalPoly_ray {n : ℕ} (p : MonoPoly n) (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evalPoly p (fun k => x k + s * v k))
      (∑ j : Fin n, evalPoly (derivPoly j p) (fun k => x k + t * v k) * v j) t := by
  induction p with
  | nil =>
    simp only [evalPoly_nil, derivPoly, List.flatMap_nil, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const t 0
  | cons tm tl ih =>
    have htm : HasDerivAt (fun s : ℝ => evalTerm tm (fun k => x k + s * v k))
        (tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors (fun k => x k + t * v k) * v j) t :=
      (hasDerivAt_evalFactors_ray tm.factors x v t).const_mul tm.coeff
    have hadd := htm.add ih
    convert hadd using 1
    · funext s; simp [evalPoly_cons]
    · simp_rw [evalPoly_derivPoly_cons, add_mul, Finset.sum_add_distrib, evalPoly_derivTerm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

/-- Exact directional derivative of component `i` of `evalSys P` along `t ↦ x + t • v` is
`(jacobianMat P (x + t • v)).mulVec v i`. -/
theorem hasDerivAt_evalSys_ray {n : ℕ} (P : MonoPolySys n) (x v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evalSys P (fun k => x k + s * v k) i)
      ((jacobianMat P (fun k => x k + t * v k)).mulVec v i) t := by
  simpa [evalSys, jacobianMat, Matrix.mulVec, dotProduct] using
    hasDerivAt_evalPoly_ray (P i) x v t

/-- **Factor-List Taylor Sandwich (`evalFactors_taylor_sandwich`):**
For `0 ≤ x ≤ y`, the difference `evalFactors fs y - evalFactors fs x` is sandwiched between
the linearizations at `x` and `y`:
`∑ j, evalDerivFactors j fs x * (y j - x j) ≤ evalFactors fs y - evalFactors fs x` and
`evalFactors fs y - evalFactors fs x ≤ ∑ j, evalDerivFactors j fs y * (y j - x j)`. -/
theorem evalFactors_taylor_sandwich {n : ℕ} (fs : List (Fin n)) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ j : Fin n, evalDerivFactors j fs x * (y j - x j)) ≤ evalFactors fs y - evalFactors fs x ∧
      evalFactors fs y - evalFactors fs x ≤ ∑ j : Fin n, evalDerivFactors j fs y * (y j - x j) := by
  induction fs with
  | nil =>
    simp [evalDerivFactors, derivFactors]
  | cons i tl ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    have hdx_nonneg : ∀ j, 0 ≤ y j - x j := fun j => sub_nonneg.mpr (hxy j)
    have htl_x_nn : 0 ≤ evalFactors tl x := evalFactors_nonneg tl hx
    have htl_y_nn : 0 ≤ evalFactors tl y := evalFactors_nonneg tl hy
    have htl_mono : evalFactors tl x ≤ evalFactors tl y := evalFactors_mono tl hx hxy
    have hdiff_id :
        evalFactors (i :: tl) y - evalFactors (i :: tl) x =
          (y i - x i) * evalFactors tl y + x i * (evalFactors tl y - evalFactors tl x) := by
      simp only [evalFactors_cons]; ring
    have hdiff_id2 :
        evalFactors (i :: tl) y - evalFactors (i :: tl) x =
          (y i - x i) * evalFactors tl x + y i * (evalFactors tl y - evalFactors tl x) := by
      simp only [evalFactors_cons]; ring
    have hsum_x :
        (∑ j : Fin n, evalDerivFactors j (i :: tl) x * (y j - x j)) =
          (y i - x i) * evalFactors tl x +
            x i * ∑ j : Fin n, evalDerivFactors j tl x * (y j - x j) := by
      simp_rw [evalDerivFactors_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      have hite : ∑ j : Fin n, (if i = j then evalFactors tl x * (y j - x j) else 0) =
          evalFactors tl x * (y i - x i) := by simp [Finset.sum_ite_eq]
      rw [hite, mul_comm (evalFactors tl x) (y i - x i), Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum_y :
        (∑ j : Fin n, evalDerivFactors j (i :: tl) y * (y j - x j)) =
          (y i - x i) * evalFactors tl y +
            y i * ∑ j : Fin n, evalDerivFactors j tl y * (y j - x j) := by
      simp_rw [evalDerivFactors_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      have hite : ∑ j : Fin n, (if i = j then evalFactors tl y * (y j - x j) else 0) =
          evalFactors tl y * (y i - x i) := by simp [Finset.sum_ite_eq]
      rw [hite, mul_comm (evalFactors tl y) (y i - x i), Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    constructor
    · rw [hsum_x, hdiff_id]
      exact add_le_add (mul_le_mul_of_nonneg_left htl_mono (hdx_nonneg i))
        (mul_le_mul_of_nonneg_left ih.1 (hx i))
    · rw [hsum_y, hdiff_id2]
      exact add_le_add (mul_le_mul_of_nonneg_left htl_mono (hdx_nonneg i))
        (mul_le_mul_of_nonneg_left ih.2 (hy i))

/-- **Multivariate Taylor Sandwich for Monotone Polynomials (`evalPoly_taylor_sandwich`):**
For `0 ≤ x ≤ y`, `P_i(x) + P_i'(x)(y - x) ≤ P_i(y) ≤ P_i(x) + P_i'(y)(y - x)`. -/
theorem evalPoly_taylor_sandwich {n : ℕ} (p : MonoPoly n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ j : Fin n, evalPoly (derivPoly j p) x * (y j - x j)) ≤ evalPoly p y - evalPoly p x ∧
      evalPoly p y - evalPoly p x ≤ ∑ j : Fin n, evalPoly (derivPoly j p) y * (y j - x j) := by
  induction p with
  | nil => simp [derivPoly]
  | cons tm tl ih =>
    have hfs := evalFactors_taylor_sandwich tm.factors hx hxy
    simp_rw [evalPoly_derivPoly_cons, add_mul, Finset.sum_add_distrib, evalPoly_derivTerm]
    have htm_x :
        (∑ j : Fin n, tm.coeff * evalDerivFactors j tm.factors x * (y j - x j)) =
          tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors x * (y j - x j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have htm_y :
        (∑ j : Fin n, tm.coeff * evalDerivFactors j tm.factors y * (y j - x j)) =
          tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors y * (y j - x j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [htm_x, htm_y, evalPoly_cons, evalPoly_cons]
    have hsplit :
        evalTerm tm y + evalPoly tl y - (evalTerm tm x + evalPoly tl x) =
          tm.coeff * (evalFactors tm.factors y - evalFactors tm.factors x) +
            (evalPoly tl y - evalPoly tl x) := by
      simp only [evalTerm]; ring
    rw [hsplit]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hfs.1 tm.coeff_nonneg) ih.1,
           add_le_add (mul_le_mul_of_nonneg_left hfs.2 tm.coeff_nonneg) ih.2⟩

/-- **System Taylor Lower Bound (`evalSys_taylor_lower`):**
For `0 ≤ x ≤ y`, `P(x) + P'(x)(y - x) ≤ P(y)` coordinatewise (`EKL '10`, Lemma 3.1). -/
theorem evalSys_taylor_lower {n : ℕ} (P : MonoPolySys n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    evalSys P x + (jacobianMat P x).mulVec (y - x) ≤ evalSys P y := by
  intro i
  have h := (evalPoly_taylor_sandwich (P i) hx hxy).1
  have hmv : (jacobianMat P x).mulVec (y - x) i =
      ∑ j : Fin n, evalPoly (derivPoly j (P i)) x * (y j - x j) := by
    simp [jacobianMat, Matrix.mulVec, dotProduct]
  change evalPoly (P i) x + (jacobianMat P x).mulVec (y - x) i ≤ evalPoly (P i) y
  rw [hmv]
  linarith

/-- **System Taylor Upper Bound (`evalSys_taylor_upper`):**
For `0 ≤ x ≤ y`, `P(y) ≤ P(x) + P'(y)(y - x)` coordinatewise. -/
theorem evalSys_taylor_upper {n : ℕ} (P : MonoPolySys n) {x y : Fin n → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    evalSys P y ≤ evalSys P x + (jacobianMat P y).mulVec (y - x) := by
  intro i
  have h := (evalPoly_taylor_sandwich (P i) hx hxy).2
  have hmv : (jacobianMat P y).mulVec (y - x) i =
      ∑ j : Fin n, evalPoly (derivPoly j (P i)) y * (y j - x j) := by
    simp [jacobianMat, Matrix.mulVec, dotProduct]
  change evalPoly (P i) y ≤ evalPoly (P i) x + (jacobianMat P y).mulVec (y - x) i
  rw [hmv]
  linarith

/-- Quadratic-part extraction of a `MonoPoly n`: keeps only monomials of exact degree `2`
and evaluates them at `h : Fin n → ℝ`. -/
def evalQuadPart {n : ℕ} (p : MonoPoly n) (h : Fin n → ℝ) : ℝ :=
  (p.map (fun t => if t.factors.length = 2 then evalTerm t h else 0)).sum

/-- Quadratic remainder operator of a system `P` evaluated at displacement `h`. -/
def evalSysQuadPart {n : ℕ} (P : MonoPolySys n) (h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => evalQuadPart (P i) h

/-- Sum of coefficients of degree-`2` monomials in a polynomial `p`. -/
def quadCoeffSum {n : ℕ} (p : MonoPoly n) : ℝ :=
  (p.map (fun t => if t.factors.length = 2 then t.coeff else 0)).sum

/-- `quadCoeffSum p` is always nonnegative. -/
theorem quadCoeffSum_nonneg {n : ℕ} (p : MonoPoly n) : 0 ≤ quadCoeffSum p := by
  induction p with
  | nil => simp [quadCoeffSum]
  | cons t tl ih =>
    simp only [quadCoeffSum, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : t.factors.length = 2
    · simp only [h, ↓reduceIte]; exact add_nonneg t.coeff_nonneg ih
    · simp only [h, ↓reduceIte, zero_add]; exact ih

/-- `evalQuadPart p h` is nonnegative whenever `0 ≤ h`. -/
theorem evalQuadPart_nonneg {n : ℕ} (p : MonoPoly n) {h : Fin n → ℝ} (hh : 0 ≤ h) :
    0 ≤ evalQuadPart p h := by
  induction p with
  | nil => simp [evalQuadPart]
  | cons t tl ih =>
    simp only [evalQuadPart, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hlen : t.factors.length = 2
    · simp only [hlen, ↓reduceIte]; exact add_nonneg (evalTerm_nonneg t hh) ih
    · simp only [hlen, ↓reduceIte, zero_add]; exact ih

/-- Exact quadratic Taylor identity for any factor list of length `≤ 2`. -/
theorem evalFactors_quad_identity {n : ℕ} (fs : List (Fin n)) (hlen : fs.length ≤ 2)
    (x y : Fin n → ℝ) :
    evalFactors fs y - evalFactors fs x -
        (∑ j : Fin n, evalDerivFactors j fs x * (y j - x j)) =
      if fs.length = 2 then evalFactors fs (y - x) else 0 := by
  match fs with
  | [] =>
    simp [evalDerivFactors, derivFactors]
  | [a] =>
    have h0 : ∀ j : Fin n, evalDerivFactors j [] x = 0 := fun _ => rfl
    simp only [List.length_cons, List.length_nil, Nat.reduceEqDiff, ↓reduceIte,
      evalFactors_cons, evalFactors_nil, mul_one, evalDerivFactors_cons, h0,
      mul_zero, add_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  | [a, b] =>
    simp only [List.length_cons, List.length_nil, ↓reduceIte, evalFactors_cons, evalFactors_nil,
      mul_one, Pi.sub_apply]
    have hsum :
        (∑ j : Fin n, evalDerivFactors j [a, b] x * (y j - x j)) =
          x b * (y a - x a) + x a * (y b - x b) := by
      simp_rw [evalDerivFactors_cons, evalFactors_cons, evalFactors_nil, mul_one,
        evalDerivFactors, derivFactors, List.map_nil, List.sum_nil, mul_zero, add_zero,
        add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      have h1 : ∑ j : Fin n, (if a = j then x b * (y j - x j) else 0) = x b * (y a - x a) := by
        simp [Finset.sum_ite_eq]
      have h2 : ∑ j : Fin n, x a * (if b = j then 1 else 0) * (y j - x j) =
          x a * (y b - x b) := by
        have : ∀ j : Fin n, x a * (if b = j then (1 : ℝ) else 0) * (y j - x j) =
            if b = j then x a * (y j - x j) else 0 := by
          intro j; by_cases h : b = j <;> simp [h]
        simp_rw [this]
        simp [Finset.sum_ite_eq]
      rw [h1, h2]
    rw [hsum]
    ring
  | _ :: _ :: _ :: _ =>
    simp at hlen

/-- **Exact Quadratic Taylor Identity (`evalPoly_quad_identity`):**
For any polynomial `p` of degree `≤ 2`, `p(y) - p(x) - p'(x)(y - x) = evalQuadPart p (y - x)`
identically on all of `ℝ^n`! -/
theorem evalPoly_quad_identity {n : ℕ} (p : MonoPoly n) (hdeg : HasDegreeLe 2 p)
    (x y : Fin n → ℝ) :
    evalPoly p y - evalPoly p x -
        (∑ j : Fin n, evalPoly (derivPoly j p) x * (y j - x j)) =
      evalQuadPart p (y - x) := by
  induction p with
  | nil => simp [derivPoly, evalQuadPart]
  | cons tm tl ih =>
    have htm_deg : tm.factors.length ≤ 2 := hdeg tm (by simp)
    have htl_deg : HasDegreeLe 2 tl := fun t ht => hdeg t (by simp [ht])
    have htl := ih htl_deg
    have hfs := evalFactors_quad_identity tm.factors htm_deg x y
    simp_rw [evalPoly_cons, evalPoly_derivPoly_cons, add_mul, Finset.sum_add_distrib,
      evalPoly_derivTerm]
    have htm_sum :
        (∑ j : Fin n, tm.coeff * evalDerivFactors j tm.factors x * (y j - x j)) =
          tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors x * (y j - x j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [htm_sum]
    have hcoeff_ite :
        tm.coeff * (if tm.factors.length = 2 then evalFactors tm.factors (y - x) else 0) =
          if tm.factors.length = 2 then tm.coeff * evalFactors tm.factors (y - x) else 0 := by
      by_cases h : tm.factors.length = 2 <;> simp [h]
    have hstep :
        evalTerm tm y + evalPoly tl y - (evalTerm tm x + evalPoly tl x) -
          (tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors x * (y j - x j) +
            ∑ j : Fin n, evalPoly (derivPoly j tl) x * (y j - x j)) =
        (if tm.factors.length = 2 then evalTerm tm (y - x) else 0) + evalQuadPart tl (y - x) := by
      calc
        evalTerm tm y + evalPoly tl y - (evalTerm tm x + evalPoly tl x) -
            (tm.coeff * ∑ j : Fin n, evalDerivFactors j tm.factors x * (y j - x j) +
              ∑ j : Fin n, evalPoly (derivPoly j tl) x * (y j - x j))
            = tm.coeff * (evalFactors tm.factors y - evalFactors tm.factors x -
                ∑ j : Fin n, evalDerivFactors j tm.factors x * (y j - x j)) +
              (evalPoly tl y - evalPoly tl x -
                ∑ j : Fin n, evalPoly (derivPoly j tl) x * (y j - x j)) := by
              simp only [evalTerm]; ring
        _ = tm.coeff * (if tm.factors.length = 2 then evalFactors tm.factors (y - x) else 0) +
              evalQuadPart tl (y - x) := by rw [hfs, htl]
        _ = (if tm.factors.length = 2 then evalTerm tm (y - x) else 0) +
              evalQuadPart tl (y - x) := by
              rw [hcoeff_ite]; rfl
    simpa only [evalQuadPart, List.map_cons, List.sum_cons] using hstep

/-- **Exact Quadratic System Identity (`evalSys_quad_identity`):**
For any quadratic system `P` (such as any RMC or binary SCFG),
`P(y) - P(x) - P'(x)(y - x) = evalSysQuadPart P (y - x)`. -/
theorem evalSys_quad_identity {n : ℕ} (P : MonoPolySys n) (hquad : IsQuadraticSys P)
    (x y : Fin n → ℝ) :
    evalSys P y - evalSys P x - (jacobianMat P x).mulVec (y - x) =
      evalSysQuadPart P (y - x) := by
  funext i
  have h := evalPoly_quad_identity (P i) (hquad i) x y
  simpa [evalSys, jacobianMat, Matrix.mulVec, dotProduct, evalSysQuadPart] using h

/-- Uniform quadratic bound: if `0 ≤ h` and `∀ j, h j ≤ M`, then
`evalQuadPart p h ≤ quadCoeffSum p * M ^ 2`. -/
theorem evalQuadPart_le_mul_sq {n : ℕ} (p : MonoPoly n) {h : Fin n → ℝ} {M : ℝ}
    (hh : 0 ≤ h) (hM : ∀ j, h j ≤ M) :
    evalQuadPart p h ≤ quadCoeffSum p * M ^ 2 := by
  induction p with
  | nil => simp [evalQuadPart, quadCoeffSum]
  | cons t tl ih =>
    simp only [evalQuadPart, quadCoeffSum, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    by_cases hlen : t.factors.length = 2
    · simp only [hlen, ↓reduceIte]
      have hterm : evalTerm t h ≤ t.coeff * M ^ 2 := by
        match hf : t.factors with
        | [a, b] =>
          unfold evalTerm
          rw [hf, evalFactors_cons, evalFactors_cons, evalFactors_nil, mul_one]
          have hM_nn : 0 ≤ M := le_trans (hh a) (hM a)
          have hprod : h a * h b ≤ M * M := mul_le_mul (hM a) (hM b) (hh b) hM_nn
          simpa [sq] using mul_le_mul_of_nonneg_left hprod t.coeff_nonneg
        | [] => simp [hf] at hlen
        | [_] => simp [hf] at hlen
        | _ :: _ :: _ :: _ => simp [hf] at hlen
      exact add_le_add hterm ih
    · simp only [hlen, ↓reduceIte, zero_mul, zero_add]
      exact ih

/-! ## Section 4: Multi-Exit RMCs, 1-Exit RMCs & Stochastic Context-Free Grammars -/

/-- A concrete multi-exit Recursive Markov Chain (`EY '09`, §2.1) with `m` components,
`N` local nodes per component, `E` exit indices per component, and `B` call boxes per component.
Each pair `(c, u)` with `u` non-exit transitions either to another local node `v` with probability
`localProb c u v`, or invokes box `b` (calling component `boxCallee c b` at its entry
`compEntry (boxCallee c b)`) and upon exit `ex` of the callee continues to local node
`boxReturn c b ex` with call weight `callProb c u b`. -/
structure GeneralRMC (m N E B : ℕ) where
  -- Designated entry node of each component `c`.
  compEntry : Fin m → Fin N
  -- Designated exit node corresponding to exit index `ex` in component `c`.
  compExit : Fin m → Fin E → Fin N
  -- Predicate marking whether node `u` of component `c` is an exit node.
  isExit : Fin m → Fin N → Bool
  -- Callee component invoked by box `b` inside component `c`.
  boxCallee : Fin m → Fin B → Fin m
  -- Local continuation node when box `b` in component `c` returns through callee exit `ex`.
  boxReturn : Fin m → Fin B → Fin E → Fin N
  -- Direct internal transition probability from node `u` to node `v` in component `c`.
  localProb : Fin m → Fin N → Fin N → ℝ
  -- Probability that node `u` in component `c` enters call box `b`.
  callProb : Fin m → Fin N → Fin B → ℝ
  -- Nonnegativity of local transition probabilities.
  localProb_nonneg : ∀ c u v, 0 ≤ localProb c u v
  -- Nonnegativity of box-call probabilities.
  callProb_nonneg : ∀ c u b, 0 ≤ callProb c u b
  -- Sub-stochasticity at every non-exit node.
  row_sum_le_one : ∀ c u, isExit c u = false →
    (∑ v : Fin N, localProb c u v) + (∑ b : Fin B, callProb c u b) ≤ 1

/-- Flat index encoding of a triple `(c, u, ex)` in a `GeneralRMC m N E B`. -/
def rmcVarIdx {m N E : ℕ} (c : Fin m) (u : Fin N) (ex : Fin E) : Fin (m * N * E) :=
  ⟨((c.val * N + u.val) * E + ex.val), by
    have hc := c.isLt
    have hu := u.isLt
    have he := ex.isLt
    have h1 : c.val * N + u.val < m * N := by
      calc
        c.val * N + u.val < c.val * N + N := Nat.add_lt_add_left hu _
        _ = (c.val + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hc
    calc
      (c.val * N + u.val) * E + ex.val < (c.val * N + u.val) * E + E :=
        Nat.add_lt_add_left he _
      _ = (c.val * N + u.val + 1) * E := by ring
      _ ≤ (m * N) * E := Nat.mul_le_mul_right E h1⟩

/-- Decode flat index `idx : Fin (m * N * E)` back to `(c, u, ex)` when `N > 0` and `E > 0`. -/
def decodeRMCIdx {m N E : ℕ} (hN : 0 < N) (hE : 0 < E) (idx : Fin (m * N * E)) :
    Fin m × Fin N × Fin E :=
  let q := idx.val / E
  let ex : Fin E := ⟨idx.val % E, Nat.mod_lt _ hE⟩
  let c : Fin m := ⟨q / N, by
    have hq : q < m * N := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using idx.isLt)
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hq)⟩
  let u : Fin N := ⟨q % N, Nat.mod_lt _ hN⟩
  (c, u, ex)

/-- Compile a `GeneralRMC m N E B` into its quadratic monotone polynomial system `x = P_A(x)`
(`EY '09`, §2.2):
- If `u` is exit `ex` of component `c`, `x_{c, u, ex} = 1`; if `u` is another exit, `0`.
- Otherwise, `x_{c, u, ex} = ∑_v localProb c u v * x_{c, v, ex} +
    ∑_b ∑_{ex'} callProb c u b * x_{callee(b), entry(callee(b)), ex'} * x_{c, ret(b, ex'), ex}`.
Note that for multi-exit RMCs, `∑_{ex'} x_{callee, entry, ex'} ≤ 1` in the actual termination
vector (so the sub-stochastic upper bound requires tracking exit-sum invariance across components,
whereas at `x = 1` the box sum scales by `E`). For the 1-exit specialization `E = 1`, `P_A(1) ≤ 1`
holds unconditionally! -/
def generalRMCToPolySys {m N E B : ℕ} (hN : 0 < N) (hE : 0 < E)
    (A : GeneralRMC m N E B) : MonoPolySys (m * N * E) :=
  fun idx =>
    let (c, u, ex) := decodeRMCIdx hN hE idx
    if A.isExit c u then
      if A.compExit c ex = u then [⟨1, zero_le_one, []⟩] else []
    else
      ((List.finRange N).map fun v =>
        ⟨A.localProb c u v, A.localProb_nonneg c u v, [rmcVarIdx c v ex]⟩) ++
      ((List.finRange B).flatMap fun b =>
        (List.finRange E).map fun ex' =>
          ⟨A.callProb c u b, A.callProb_nonneg c u b,
            [rmcVarIdx (A.boxCallee c b) (A.compEntry (A.boxCallee c b)) ex',
             rmcVarIdx c (A.boxReturn c b ex') ex]⟩)

/-- Every multi-exit RMC compiles to a quadratic (degree `≤ 2`) monotone polynomial system. -/
theorem isQuadraticSys_generalRMCToPolySys {m N E B : ℕ} (hN : 0 < N) (hE : 0 < E)
    (A : GeneralRMC m N E B) : IsQuadraticSys (generalRMCToPolySys hN hE A) := by
  intro idx t ht
  unfold generalRMCToPolySys at ht
  dsimp only at ht
  split_ifs at ht with h1 h2
  · simp at ht; subst ht; simp
  · simp at ht
  · rw [List.mem_append] at ht
    rcases ht with hloc | hcall
    · rcases List.mem_map.mp hloc with ⟨v, _, rfl⟩; simp
    · rcases List.mem_flatMap.mp hcall with ⟨b, _, hb⟩
      rcases List.mem_map.mp hb with ⟨ex', _, rfl⟩; simp

/-- When `E = 1` (single-exit RMC), `generalRMCToPolySys` is directly sub-stochastic (`P(1) ≤ 1`),
so its least fixed point exists in `[0, 1]^{m * N * 1}` by `subStochastic_lfp_exists_inUnitBox`. -/
theorem isSubStochastic_generalRMCToPolySys_oneExit {m N B : ℕ} (hN : 0 < N)
    (A : GeneralRMC m N 1 B) : IsSubStochastic (generalRMCToPolySys hN Nat.one_pos A) := by
  intro idx
  change evalPoly (generalRMCToPolySys hN Nat.one_pos A idx) (onesVec _) ≤ 1
  unfold generalRMCToPolySys
  dsimp only
  set p := decodeRMCIdx hN Nat.one_pos idx
  rcases p with ⟨c, u, ex⟩
  dsimp only
  split_ifs with h1 h2
  · simp [evalPoly, evalTerm]
  · simp [evalPoly]
  · rw [evalPoly_append]
    have hloc :
        evalPoly ((List.finRange N).map fun v =>
          ⟨A.localProb c u v, A.localProb_nonneg c u v, [rmcVarIdx c v ex]⟩) (onesVec _) =
          ∑ v : Fin N, A.localProb c u v := by
      unfold evalPoly
      rw [List.map_map]
      have hmap : ((List.finRange N).map (fun v => evalTerm
          ⟨A.localProb c u v, A.localProb_nonneg c u v, [rmcVarIdx c v ex]⟩ (onesVec _))) =
          (List.finRange N).map (fun v => A.localProb c u v) :=
        List.map_congr_left fun v _ => by simp [evalTerm_onesVec]
      simpa only [Function.comp_def, hmap] using (Fin.sum_univ_def (fun v => A.localProb c u v)).symm
    have hcall :
        evalPoly ((List.finRange B).flatMap fun b =>
          (List.finRange 1).map fun ex' =>
            ⟨A.callProb c u b, A.callProb_nonneg c u b,
              [rmcVarIdx (A.boxCallee c b) (A.compEntry (A.boxCallee c b)) ex',
               rmcVarIdx c (A.boxReturn c b ex') ex]⟩) (onesVec _) =
          ∑ b : Fin B, A.callProb c u b := by
      have hfin1 : List.finRange 1 = [0] := rfl
      rw [hfin1]
      have hflat : ∀ (ls : List (Fin B)),
          (ls.flatMap fun b =>
            ([0] : List (Fin 1)).map fun ex' =>
              (⟨A.callProb c u b, A.callProb_nonneg c u b,
                [rmcVarIdx (A.boxCallee c b) (A.compEntry (A.boxCallee c b)) ex',
                 rmcVarIdx c (A.boxReturn c b ex') ex]⟩ : MonoTerm (m * N * 1))) =
          ls.map (fun b =>
            ⟨A.callProb c u b, A.callProb_nonneg c u b,
              [rmcVarIdx (A.boxCallee c b) (A.compEntry (A.boxCallee c b)) 0,
               rmcVarIdx c (A.boxReturn c b 0) ex]⟩) := by
        intro ls
        induction ls with
        | nil => rfl
        | cons b tl ih =>
          rw [List.flatMap_cons, List.map_cons, ih]
          simp
      rw [hflat (List.finRange B)]
      unfold evalPoly
      rw [List.map_map]
      have hmap : ((List.finRange B).map (fun b => evalTerm
          ⟨A.callProb c u b, A.callProb_nonneg c u b,
            [rmcVarIdx (A.boxCallee c b) (A.compEntry (A.boxCallee c b)) 0,
             rmcVarIdx c (A.boxReturn c b 0) ex]⟩ (onesVec _))) =
          (List.finRange B).map (fun b => A.callProb c u b) :=
        List.map_congr_left fun b _ => by simp [evalTerm_onesVec]
      simpa only [Function.comp_def, hmap] using (Fin.sum_univ_def (fun b => A.callProb c u b)).symm
    have hex_false : A.isExit c u = false := Bool.eq_false_iff.mpr h1
    rw [hloc, hcall]
    exact A.row_sum_le_one c u hex_false

/-- A concrete **1-Exit Recursive Markov Chain** (`OneExitRMC n`) in standard normal form
(`EY '09`, §3): each node `u : Fin n` is either an exit node (`Exit`), a probabilistic internal
branch (`Internal`), or a deterministic/probabilistic call box (`Call`). -/
inductive OneExitNode (n : ℕ) where
  -- Unique exit node of its component (terminates immediately with probability `1`).
  | exit
  -- Internal node transitioning to nodes `v` with nonnegative probabilities summing to `≤ 1`.
  | internal (edges : List { p : ℝ × Fin n // 0 ≤ p.1 })
  -- Call node invoking callee entry `callee` and continuing at `ret` upon callee termination.
  | call (callee ret : Fin n)

/-- A 1-exit RMC on `n` nodes with sub-stochastic internal branch distributions. -/
structure OneExitRMC (n : ℕ) where
  -- Node transition specification for each node `u : Fin n`.
  node : Fin n → OneExitNode n
  -- Sub-stochasticity of internal probabilistic branches.
  internal_sum_le_one : ∀ u edges, node u = .internal edges →
    (edges.map (fun e => e.val.1)).sum ≤ 1

/-- Compile a `OneExitRMC n` into its canonical quadratic monotone polynomial system. -/
def oneExitRMCToPolySys {n : ℕ} (R : OneExitRMC n) : MonoPolySys n :=
  fun u =>
    match R.node u with
    | .exit => [⟨1, zero_le_one, []⟩]
    | .internal edges => edges.map (fun e => ⟨e.val.1, e.property, [e.val.2]⟩)
    | .call callee ret => [⟨1, zero_le_one, [callee, ret]⟩]

/-- Every `OneExitRMC` compiles to a quadratic, sub-stochastic monotone polynomial system. -/
theorem oneExitRMCToPolySys_spec {n : ℕ} (R : OneExitRMC n) :
    IsQuadraticSys (oneExitRMCToPolySys R) ∧ IsSubStochastic (oneExitRMCToPolySys R) := by
  constructor
  · intro u t ht
    unfold oneExitRMCToPolySys at ht
    cases h : R.node u with
    | exit => rw [h] at ht; simp at ht; subst ht; simp
    | internal edges =>
      rw [h] at ht
      rcases List.mem_map.mp ht with ⟨e, _, rfl⟩; simp
    | call callee ret => rw [h] at ht; simp at ht; subst ht; simp
  · intro u
    change evalPoly (oneExitRMCToPolySys R u) (onesVec n) ≤ 1
    unfold oneExitRMCToPolySys
    cases h : R.node u with
    | exit => simp [evalPoly, evalTerm]
    | internal edges =>
      simp only [evalPoly, List.map_map]
      have hsum : (edges.map (fun x => evalTerm ⟨x.val.1, x.property, [x.val.2]⟩ (onesVec n))).sum =
          (edges.map (fun e => e.val.1)).sum := by
        congr 1
        exact List.map_congr_left fun e _ => by simp [evalTerm_onesVec]
      simpa only [Function.comp_def, hsum] using R.internal_sum_le_one u edges h
    | call callee ret => simp [evalPoly, evalTerm]

/-- A weighted production rule `A → rhs` with nonnegative probability `prob` in an `SCFG n`. -/
structure SCFGRule (n : ℕ) where
  -- Left-hand nonterminal `A : Fin n`.
  lhs : Fin n
  -- Nonnegative production probability.
  prob : ℝ
  -- Proof that the probability is nonnegative.
  prob_nonneg : 0 ≤ prob
  -- Right-hand sequence of nonterminals (empty list `[]` represents terminal production).
  rhs : List (Fin n)

/-- A Stochastic Context-Free Grammar (`SCFG n`, `EY '09`, §3) on `n` nonterminals with
sub-stochastic production sums per nonterminal. -/
structure SCFG (n : ℕ) where
  -- Production list for each nonterminal `A : Fin n`.
  prods : Fin n → List (SCFGRule n)
  -- Every rule in `prods A` has left-hand side `A`.
  lhs_match : ∀ A r, r ∈ prods A → r.lhs = A
  -- Total production probability of each nonterminal is at most `1`.
  sum_prob_le_one : ∀ A, ((prods A).map (fun r => r.prob)).sum ≤ 1

/-- Compile an `SCFG n` into its canonical monotone polynomial system `P_G`. -/
def scfgToPolySys {n : ℕ} (G : SCFG n) : MonoPolySys n :=
  fun A => (G.prods A).map (fun r => ⟨r.prob, r.prob_nonneg, r.rhs⟩)

/-- Every `SCFG n` compiles to a sub-stochastic monotone polynomial system. -/
theorem isSubStochastic_scfgToPolySys {n : ℕ} (G : SCFG n) :
    IsSubStochastic (scfgToPolySys G) := by
  intro A
  change evalPoly (scfgToPolySys G A) (onesVec n) ≤ 1
  unfold scfgToPolySys evalPoly
  rw [List.map_map]
  have hmap : ((G.prods A).map (fun r => evalTerm ⟨r.prob, r.prob_nonneg, r.rhs⟩ (onesVec n))) =
      (G.prods A).map (fun r => r.prob) :=
    List.map_congr_left fun r _ => by simp [evalTerm_onesVec]
  simpa only [Function.comp_def, hmap] using G.sum_prob_le_one A

/-- Depth-bounded termination probability of nonterminal `A` in `G`:
probability of generating a finite derivation tree of height `< k`. -/
def scfgDepthProb {n : ℕ} (G : SCFG n) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | k + 1, A =>
    ((G.prods A).map (fun r => r.prob * (r.rhs.map (scfgDepthProb G k)).prod)).sum

/-- Total termination probability of an `SCFG n`: supremum of height-bounded derivation
probabilities over all finite tree heights `k`. -/
noncomputable def scfgTermProb {n : ℕ} (G : SCFG n) (A : Fin n) : ℝ :=
  ⨆ k : ℕ, scfgDepthProb G k A

/-- **SCFG Height-Bounded Derivation Probability = Kleene Iterate (`scfgDepthProb_eq_kleeneIter`):**
For every `k` and nonterminal `A`, `scfgDepthProb G k A = kleeneIter (scfgToPolySys G) k A`. -/
theorem scfgDepthProb_eq_kleeneIter {n : ℕ} (G : SCFG n) :
    ∀ k A, scfgDepthProb G k A = kleeneIter (scfgToPolySys G) k A
  | 0, _ => rfl
  | k + 1, A => by
    simp only [scfgDepthProb, kleeneIter, evalSys, scfgToPolySys, evalPoly, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, evalTerm, evalFactors]
    congr 2
    exact List.map_congr_left fun B _ => scfgDepthProb_eq_kleeneIter G k B

/-- **SCFG Termination Probability = Least Fixed Point (`scfgTermProb_eq_lfpSys`):**
The total termination probability vector of any `SCFG n` equals `lfpSys (scfgToPolySys G)`. -/
theorem scfgTermProb_eq_lfpSys {n : ℕ} (G : SCFG n) :
    scfgTermProb G = lfpSys (scfgToPolySys G) := by
  funext A
  simp only [scfgTermProb, lfpSys, scfgDepthProb_eq_kleeneIter]

/-- **1-Exit RMC → SCFG Exact Compilation (`oneExitRMCToSCFG`):**
Every `OneExitRMC n` compiles directly into an `SCFG n` whose polynomial system is definitionally
equal to `oneExitRMCToPolySys R` (`EY '09`, Theorem 3.1). -/
def oneExitRMCToSCFG {n : ℕ} (R : OneExitRMC n) : SCFG n where
  prods u :=
    match R.node u with
    | .exit => [⟨u, 1, zero_le_one, []⟩]
    | .internal edges => edges.map (fun e => ⟨u, e.val.1, e.property, [e.val.2]⟩)
    | .call callee ret => [⟨u, 1, zero_le_one, [callee, ret]⟩]
  lhs_match u r hr := by
    cases h : R.node u with
    | exit => rw [h] at hr; simp at hr; subst hr; rfl
    | internal edges =>
      rw [h] at hr
      rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; rfl
    | call callee ret => rw [h] at hr; simp at hr; subst hr; rfl
  sum_prob_le_one u := by
    cases h : R.node u with
    | exit => simp
    | internal edges =>
      simpa only [List.map_map, Function.comp_def] using R.internal_sum_le_one u edges h
    | call callee ret => simp

/-- Exact least-fixed-point preservation for `oneExitRMCToSCFG` (`EY '09`, Theorem 3.1). -/
theorem oneExitRMCToSCFG_preserves_lfp {n : ℕ} (R : OneExitRMC n) :
    scfgTermProb (oneExitRMCToSCFG R) = lfpSys (oneExitRMCToPolySys R) := by
  rw [scfgTermProb_eq_lfpSys]
  have hsys : scfgToPolySys (oneExitRMCToSCFG R) = oneExitRMCToPolySys R := by
    funext u
    unfold scfgToPolySys oneExitRMCToSCFG oneExitRMCToPolySys
    cases h : R.node u with
    | exit => simp [h]
    | internal edges => simp [h]
    | call callee ret => simp [h]
  rw [hsys]

/-- A `BinarySCFG n` is an `SCFG n` in Chomsky-like normal form where every production is either
terminal (`[]`), unary (`[B]`), or binary (`[B, C]`). -/
def IsBinarySCFG {n : ℕ} (G : SCFG n) : Prop :=
  ∀ A r, r ∈ G.prods A → r.rhs.length ≤ 2

/-- Every `BinarySCFG n` compiles to a quadratic monotone polynomial system. -/
theorem isQuadraticSys_of_isBinarySCFG {n : ℕ} {G : SCFG n} (hbin : IsBinarySCFG G) :
    IsQuadraticSys (scfgToPolySys G) := by
  intro A t ht
  rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
  exact hbin A r hr

/-! ## Section 5: Support Bridge to Ginsburg–Rice Algebraic CFG Systems -/

/-- Support CFG (`PNP.GR62CFGLeastFixedPointCore.GRCFG`) extracted from an `SCFG n`: keeps
every production with strictly positive probability `r.prob > 0`, emitting the single-letter
terminal symbol `()` on empty right-hand sides `[]` so that every terminal derivation yields a
non-empty finite word over `Unit`. -/
noncomputable def scfgSupportGRCFG {n : ℕ} (G : SCFG n) (start : Fin n) :
    PNP.GR62CFGLeastFixedPointCore.GRCFG Unit n where
  start := start
  rules := (List.finRange n).flatMap fun A =>
    (G.prods A).flatMap fun r =>
      letI := Classical.dec (0 < r.prob)
      if 0 < r.prob then
        let rhs : List (PNP.GR62CFGLeastFixedPointCore.GRSymbol Unit n) :=
          match r.rhs with
          | [] => [.term ()]
          | bs => bs.map .nonterm
        [⟨A, rhs⟩]
      else []

/-- Helper: if a `List` of nonterminals all have `kleeneIter > 0`, then `evalFactors > 0`. -/
theorem evalFactors_pos_of_forall_pos {n : ℕ} (fs : List (Fin n)) {x : Fin n → ℝ}
    (hpos : ∀ i ∈ fs, 0 < x i) : 0 < evalFactors fs x := by
  induction fs with
  | nil => simp
  | cons i tl ih =>
    rw [evalFactors_cons]
    exact mul_pos (hpos i (by simp)) (ih (fun j hj => hpos j (by simp [hj])))

/-- Helper: if `evalFactors fs x > 0` for `0 ≤ x`, then every variable in `fs` has `x i > 0`. -/
theorem forall_pos_of_evalFactors_pos {n : ℕ} (fs : List (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) (hpos : 0 < evalFactors fs x) : ∀ i ∈ fs, 0 < x i := by
  induction fs with
  | nil => intro i hi; simp at hi
  | cons a tl ih =>
    rw [evalFactors_cons] at hpos
    have ha_nn : 0 ≤ x a := hx a
    have htl_nn : 0 ≤ evalFactors tl x := evalFactors_nonneg tl hx
    have ha_pos : 0 < x a := by
      by_contra h
      have h0 : x a = 0 := le_antisymm (not_lt.mp h) ha_nn
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have htl_pos : 0 < evalFactors tl x := by
      by_contra h
      have h0 : evalFactors tl x = 0 := le_antisymm (not_lt.mp h) htl_nn
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact ha_pos
    · exact ih htl_pos i hmem

/-- Helper: sum of a list of nonpositive reals is nonpositive. -/
theorem list_sum_nonpos_real : ∀ (ls : List ℝ), (∀ x ∈ ls, x ≤ 0) → ls.sum ≤ 0
  | [], _ => le_rfl
  | x :: tl, h => by
    simp only [List.sum_cons]
    exact add_nonpos (h x (by simp)) (list_sum_nonpos_real tl (fun y hy => h y (by simp [hy])))

/-- **Height-Bounded Support Equivalence (`scfg_kleene_pos_iff_support_tree`):**
For every height `k` and nonterminal `A`, the `k`-th Kleene iterate of `scfgToPolySys G` is
strictly positive if and only if the support CFG `scfgSupportGRCFG G start` has a parse tree
of height `< k` rooted at `A`. -/
theorem scfg_kleene_pos_iff_support_tree {n : ℕ} (G : SCFG n) (start : Fin n) :
    ∀ k A, 0 < kleeneIter (scfgToPolySys G) k A ↔
      ∃ w : List Unit,
        PNP.GR62CFGLeastFixedPointCore.HasTreeLt (scfgSupportGRCFG G start) k A w := by
  intro k
  induction k with
  | zero =>
    intro A
    constructor
    · intro h; simp [kleeneIter] at h
    · rintro ⟨w, hw⟩; simp at hw
  | succ k ih =>
    intro A
    constructor
    · intro hpos
      simp only [kleeneIter, evalSys, scfgToPolySys, evalPoly] at hpos
      have hex : ∃ r ∈ G.prods A,
          0 < evalTerm ⟨r.prob, r.prob_nonneg, r.rhs⟩ (kleeneIter (scfgToPolySys G) k) := by
        by_contra hnone
        push Not at hnone
        have hle : (((G.prods A).map (fun r =>
            (⟨r.prob, r.prob_nonneg, r.rhs⟩ : MonoTerm n))).map
            (fun t => evalTerm t (kleeneIter (scfgToPolySys G) k))).sum ≤ 0 := by
          rw [List.map_map]
          exact list_sum_nonpos_real _ (by
            intro y hy
            rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
            exact hnone r hr)
        linarith
      rcases hex with ⟨r, hr, hrpos⟩
      have hprob_pos : 0 < r.prob := by
        by_contra h
        have h0 : r.prob = 0 := le_antisymm (not_lt.mp h) r.prob_nonneg
        simp [evalTerm, h0] at hrpos
      have hfac_pos : 0 < evalFactors r.rhs (kleeneIter (scfgToPolySys G) k) := by
        by_contra h
        have h0 : evalFactors r.rhs (kleeneIter (scfgToPolySys G) k) = 0 :=
          le_antisymm (not_lt.mp h) (evalFactors_nonneg r.rhs (kleeneIter_nonneg _ k))
        simp [evalTerm, h0] at hrpos
      have hall := forall_pos_of_evalFactors_pos r.rhs (kleeneIter_nonneg _ k) hfac_pos
      let rule : PNP.GR62CFGLeastFixedPointCore.GRRule Unit n :=
        ⟨A, match r.rhs with
          | [] => [.term ()]
          | bs => bs.map .nonterm⟩
      have hrule : rule ∈ (scfgSupportGRCFG G start).rules := by
        unfold scfgSupportGRCFG
        rw [List.mem_flatMap]
        refine ⟨A, List.mem_finRange A, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨r, hr, ?_⟩
        simp [rule, hprob_pos]
      cases hrhs : r.rhs with
      | nil =>
        refine ⟨[()], (PNP.GR62CFGLeastFixedPointCore.hasTreeLt_succ_iff _ k A [()]).mpr ?_⟩
        refine ⟨rule, hrule, rfl, ?_⟩
        simp [rule, hrhs]
      | cons b bs =>
        have hyields : ∀ (ls : List (Fin n)),
            (∀ B ∈ ls, ∃ w, PNP.GR62CFGLeastFixedPointCore.HasTreeLt
              (scfgSupportGRCFG G start) k B w) →
            ∃ w, PNP.GR62CFGLeastFixedPointCore.YieldsLt (scfgSupportGRCFG G start) k
              (ls.map .nonterm) w := by
          intro ls
          induction ls with
          | nil => intro _; exact ⟨[], by simp⟩
          | cons c cs ihc =>
            intro hcs
            obtain ⟨wc, hwc⟩ := hcs c (by simp)
            obtain ⟨wcs, hwcs⟩ := ihc (fun B hB => hcs B (by simp [hB]))
            refine ⟨wc ++ wcs, ?_⟩
            have hcons : (c :: cs).map (PNP.GR62CFGLeastFixedPointCore.GRSymbol.nonterm (α := Unit)) =
                [.nonterm c] ++ cs.map .nonterm := rfl
            rw [hcons, PNP.GR62CFGLeastFixedPointCore.yieldsLt_append_iff]
            exact ⟨wc, wcs, rfl, hwc, hwcs⟩
        obtain ⟨w, hw⟩ := hyields (b :: bs) (fun B hB => (ih B).mp (hall B (by rw [hrhs]; exact hB)))
        refine ⟨w, (PNP.GR62CFGLeastFixedPointCore.hasTreeLt_succ_iff _ k A w).mpr ?_⟩
        exact ⟨rule, hrule, rfl, by simpa [rule, hrhs] using hw⟩
    · rintro ⟨w, hw⟩
      rw [PNP.GR62CFGLeastFixedPointCore.hasTreeLt_succ_iff] at hw
      rcases hw with ⟨rule, hrule, hrlhs, hyields⟩
      unfold scfgSupportGRCFG at hrule
      rw [List.mem_flatMap] at hrule
      rcases hrule with ⟨A', _, hrule'⟩
      rw [List.mem_flatMap] at hrule'
      rcases hrule' with ⟨r, hr, hif⟩
      split_ifs at hif with hprob_pos
      · simp only [List.mem_singleton] at hif
        subst hif
        dsimp only at hrlhs
        subst hrlhs
        have hfac_pos : 0 < evalFactors r.rhs (kleeneIter (scfgToPolySys G) k) := by
          apply evalFactors_pos_of_forall_pos
          intro B hB
          cases hrhs : r.rhs with
          | nil => rw [hrhs] at hB; simp at hB
          | cons c cs =>
            rw [hrhs] at hyields hB
            have hmem : ∀ (ls : List (Fin n)) (u : List Unit),
                PNP.GR62CFGLeastFixedPointCore.YieldsLt (scfgSupportGRCFG G start) k
                  (ls.map .nonterm) u →
                ∀ D ∈ ls, 0 < kleeneIter (scfgToPolySys G) k D := by
              intro ls
              induction ls with
              | nil => intro _ _ D hD; simp at hD
              | cons d ds ihd =>
                intro u hu D hD
                have hcons : (d :: ds).map (PNP.GR62CFGLeastFixedPointCore.GRSymbol.nonterm (α := Unit)) =
                    [.nonterm d] ++ ds.map .nonterm := rfl
                rw [hcons, PNP.GR62CFGLeastFixedPointCore.yieldsLt_append_iff] at hu
                rcases hu with ⟨wd, wds, _, hwd, hwds⟩
                rcases List.mem_cons.mp hD with rfl | hmem_ds
                · exact (ih D).mpr ⟨wd, hwd⟩
                · exact ihd wds hwds D hmem_ds
            exact hmem (c :: cs) w hyields B hB
        have hterm_pos :
            0 < evalTerm ⟨r.prob, r.prob_nonneg, r.rhs⟩ (kleeneIter (scfgToPolySys G) k) :=
          mul_pos hprob_pos hfac_pos
        simp only [kleeneIter, evalSys, scfgToPolySys, evalPoly, List.map_map]
        have hmem_term :
            evalTerm ⟨r.prob, r.prob_nonneg, r.rhs⟩ (kleeneIter (scfgToPolySys G) k) ∈
              (G.prods A').map (fun r' => evalTerm ⟨r'.prob, r'.prob_nonneg, r'.rhs⟩
                (kleeneIter (scfgToPolySys G) k)) :=
          List.mem_map.mpr ⟨r, hr, rfl⟩
        have hle_sum :
            evalTerm ⟨r.prob, r.prob_nonneg, r.rhs⟩ (kleeneIter (scfgToPolySys G) k) ≤
              ((G.prods A').map (fun r' => evalTerm ⟨r'.prob, r'.prob_nonneg, r'.rhs⟩
                (kleeneIter (scfgToPolySys G) k))).sum :=
          List.single_le_sum (fun y hy => by
            rcases List.mem_map.mp hy with ⟨r', _, rfl⟩
            exact evalTerm_nonneg _ (kleeneIter_nonneg _ k)) _ hmem_term
        exact lt_of_lt_of_le hterm_pos hle_sum
      · simp at hif

/-- **Quantitative–Algebraic Ginsburg–Rice Support Theorem (`scfg_lfp_pos_iff_support_nonempty`):**
A nonterminal `A` of an `SCFG n` has strictly positive termination probability (`scfgTermProb G A > 0`)
if and only if the underlying support CFG language generated from `A` (characterized algebraically
as the Ginsburg–Rice least fixed point in `PNP.GR62CFGLeastFixedPointCore`) is nonempty! -/
theorem scfg_lfp_pos_iff_support_nonempty {n : ℕ} (G : SCFG n) (start A : Fin n) :
    0 < scfgTermProb G A ↔
      ∃ w : List Unit, w ∈ (scfgSupportGRCFG G start).langFrom A := by
  rw [scfgTermProb_eq_lfpSys]
  constructor
  · intro hpos
    have hex : ∃ k, 0 < kleeneIter (scfgToPolySys G) k A := by
      by_contra hnone
      push Not at hnone
      have hle : lfpSys (scfgToPolySys G) A ≤ 0 := ciSup_le hnone
      linarith
    rcases hex with ⟨k, hk⟩
    obtain ⟨w, hw⟩ := (scfg_kleene_pos_iff_support_tree G start k A).mp hk
    exact ⟨w, (PNP.GR62CFGLeastFixedPointCore.hasTreeLt_iff_derives _ A w).mp ⟨k, hw⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ := (PNP.GR62CFGLeastFixedPointCore.hasTreeLt_iff_derives _ A w).mpr hw
    have hpos_k : 0 < kleeneIter (scfgToPolySys G) k A :=
      (scfg_kleene_pos_iff_support_tree G start k A).mpr ⟨w, hk⟩
    exact lt_of_lt_of_le hpos_k
      (kleeneIter_le_lfpSys (scfgToPolySys G) (fun _ => zero_le_one)
        (isSubStochastic_scfgToPolySys G) k A)

/-! ## Section 6: Exact Quantitative Witnesses from Etessami–Yannakakis (2009) -/

/-- Exact 2-variable stochastic SCFG whose nonterminal `0` satisfies `x_0 = 1/4 + (1/2) x_0^2 + (1/4) x_1`
and nonterminal `1` satisfies `x_1 = x_1` (non-terminating loop). Every variable's production
probabilities sum to **exactly `1`**, yet the least fixed point is irrational:
`q*_0 = 1 - √2 / 2`, `q*_1 = 0`. -/
noncomputable def irrationalSCFG : SCFG 2 where
  prods i :=
    match i with
    | ⟨0, _⟩ =>
      [⟨0, 1 / 4, by norm_num, []⟩,
       ⟨0, 1 / 2, by norm_num, [0, 0]⟩,
       ⟨0, 1 / 4, by norm_num, [1]⟩]
    | ⟨1, _⟩ =>
      [⟨1, 1, by norm_num, [1]⟩]
  lhs_match i r hr := by
    fin_cases i <;> simp at hr
    · rcases hr with rfl | rfl | rfl <;> rfl
    · subst hr; rfl
  sum_prob_le_one i := by
    fin_cases i <;> norm_num

/-- The 1-variable reduced sub-stochastic polynomial system `P(x) = 1/4 + (1/2) x^2`
whose least fixed point is `1 - √2 / 2`. -/
noncomputable def irrational1DSys : MonoPolySys 1 :=
  fun _ => [⟨1 / 4, by norm_num, []⟩, ⟨1 / 2, by norm_num, [0, 0]⟩]

/-- `irrationalSCFG` is strictly stochastic (`P(1) = 1`). -/
theorem irrationalSCFG_isStochastic : IsStochastic (scfgToPolySys irrationalSCFG) := by
  funext i
  fin_cases i
  · simp [evalSys, scfgToPolySys, irrationalSCFG, evalPoly, evalTerm, onesVec]; norm_num
  · simp [evalSys, scfgToPolySys, irrationalSCFG, evalPoly, evalTerm, onesVec]

/-- `irrational1DSys` is quadratic and sub-stochastic. -/
theorem irrational1DSys_spec :
    IsQuadraticSys irrational1DSys ∧ IsSubStochastic irrational1DSys := by
  constructor
  · intro i t ht; simp [irrational1DSys] at ht; rcases ht with rfl | rfl <;> simp
  · intro i; fin_cases i; simp [evalSys, irrational1DSys, evalPoly, evalTerm, onesVec]; norm_num

/-- Evaluation formula for `irrational1DSys`. -/
theorem evalSys_irrational1DSys (x : Fin 1 → ℝ) :
    evalSys irrational1DSys x 0 = 1 / 4 + (1 / 2) * (x 0) ^ 2 := by
  simp [evalSys, irrational1DSys, evalPoly, evalTerm, evalFactors, sq]

/-- Evaluation formulas for `scfgToPolySys irrationalSCFG`. -/
theorem evalSys_irrationalSCFG (x : Fin 2 → ℝ) :
    evalSys (scfgToPolySys irrationalSCFG) x 0 =
      1 / 4 + (1 / 2) * (x 0) ^ 2 + (1 / 4) * x 1 ∧
    evalSys (scfgToPolySys irrationalSCFG) x 1 = x 1 := by
  constructor
  · simp [evalSys, scfgToPolySys, irrationalSCFG, evalPoly, evalTerm, evalFactors, sq]; ring
  · simp [evalSys, scfgToPolySys, irrationalSCFG, evalPoly, evalTerm, evalFactors]

/-- **Exact Irrational SCFG Least Fixed Point (`irrational1DSys_lfp_eq`):**
The least fixed point of `x = 1/4 + (1/2) x^2` is exactly `1 - √2 / 2`. -/
theorem irrational1DSys_lfp_eq :
    lfpSys irrational1DSys 0 = 1 - Real.sqrt 2 / 2 := by
  set q : ℝ := 1 - Real.sqrt 2 / 2 with hq_def
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hq0 : 0 ≤ q := by rw [hq_def]; linarith
  have hq_fix : evalSys irrational1DSys (fun _ => q) = fun _ => q := by
    funext i; fin_cases i; dsimp only
    change evalSys irrational1DSys (fun _ => q) 0 = q
    rw [evalSys_irrational1DSys]
    have hq2 : q ^ 2 = 1 - Real.sqrt 2 + 1 / 2 := by
      rw [hq_def]; nlinarith [hsq2]
    rw [hq_def] at hq2 ⊢; linarith
  have hlfp_le : lfpSys irrational1DSys 0 ≤ q :=
    lfpSys_le_prefix irrational1DSys (fun _ => hq0) (le_of_eq hq_fix) 0
  have hlfp_fix : evalSys irrational1DSys (lfpSys irrational1DSys) 0 = lfpSys irrational1DSys 0 :=
    congrFun (evalSys_lfpSys irrational1DSys (fun _ => hq0) (le_of_eq hq_fix)) 0
  rw [evalSys_irrational1DSys] at hlfp_fix
  set r := lfpSys irrational1DSys 0
  have hfac : (1 - r) ^ 2 = 1 / 2 := by linarith
  have hr_le1 : r ≤ 1 := by
    have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [hq_def] at hlfp_le
    linarith
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr_le1
  have h1r_eq : 1 - r = Real.sqrt 2 / 2 := by
    have hsq_eq : (1 - r) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [hfac]; nlinarith [hsq2]
    have hpos2 : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg 2) (by norm_num)
    nlinarith [h1r_nn, hpos2, hsq_eq]
  rw [hq_def]; linarith

/-- **Exact 2-Variable Stochastic Irrational SCFG Theorem (`irrational_scfg_lfp_eq`):**
The strictly stochastic 2-variable `irrationalSCFG` has `scfgTermProb irrationalSCFG 0 = 1 - √2 / 2`
and `scfgTermProb irrationalSCFG 1 = 0`, and its termination probability is **irrational**! -/
theorem irrational_scfg_lfp_eq :
    scfgTermProb irrationalSCFG 0 = 1 - Real.sqrt 2 / 2 ∧
      scfgTermProb irrationalSCFG 1 = 0 := by
  rw [scfgTermProb_eq_lfpSys]
  have hiter : ∀ k,
      kleeneIter (scfgToPolySys irrationalSCFG) k 0 = kleeneIter irrational1DSys k 0 ∧
      kleeneIter (scfgToPolySys irrationalSCFG) k 1 = 0 := by
    intro k
    induction k with
    | zero => simp [kleeneIter]
    | succ k ih =>
      constructor
      · change evalSys (scfgToPolySys irrationalSCFG) _ 0 =
          evalSys irrational1DSys (kleeneIter irrational1DSys k) 0
        rw [(evalSys_irrationalSCFG _).1, evalSys_irrational1DSys, ih.1, ih.2]
        ring
      · change evalSys (scfgToPolySys irrationalSCFG) _ 1 = 0
        rw [(evalSys_irrationalSCFG _).2, ih.2]
  constructor
  · have h0 : lfpSys (scfgToPolySys irrationalSCFG) 0 = lfpSys irrational1DSys 0 := by
      unfold lfpSys
      congr 1; funext k; exact (hiter k).1
    rw [h0, irrational1DSys_lfp_eq]
  · unfold lfpSys
    have h1 : (fun k => kleeneIter (scfgToPolySys irrationalSCFG) k 1) = fun _ => 0 :=
      funext fun k => (hiter k).2
    rw [h1, ciSup_const]

/-- **Irrationality of Rational-Coefficient SCFG Termination (`irrational_scfg_lfp_irrational`):**
Even though every rule probability in `irrationalSCFG` is dyadic rational (`1/4`, `1/2`, `1`),
its termination probability `1 - √2 / 2` is irrational (`EY '09`, §3). -/
theorem irrational_scfg_lfp_irrational :
    Irrational (scfgTermProb irrationalSCFG 0) := by
  rw [irrational_scfg_lfp_eq.1]
  have h1 : Irrational (Real.sqrt 2 / 2) := by
    simpa [div_eq_mul_inv] using
      irrational_sqrt_two.mul_ratCast (q := (1 / 2 : ℚ)) (by norm_num)
  have h2 : Irrational (-(Real.sqrt 2 / 2)) := h1.neg
  simpa [sub_eq_add_neg, add_comm] using h2.ratCast_add (1 : ℚ)

/-- **Etessami–Yannakakis (2009) Doubly-Exponentially Small Termination System (`ey09DoublyExpSys`):**
An `m`-variable 1-exit RMC / SCFG system with `x_0 = 1/2` and `x_{i+1} = x_i^2`, whose least
fixed point satisfies `q_i = 2^{-2^i}` (equivalently `q_{k-1} = 2^{-2^{k-1}}` for `1 ≤ k ≤ m`). -/
noncomputable def ey09DoublyExpSys (m : ℕ) : MonoPolySys m :=
  fun i =>
    if h : i.val = 0 then
      [⟨1 / 2, by norm_num, []⟩]
    else
      let prev : Fin m := ⟨i.val - 1, by omega⟩
      [⟨1, zero_le_one, [prev, prev]⟩]

/-- `ey09DoublyExpSys m` is quadratic and sub-stochastic for every `m`. -/
theorem ey09DoublyExpSys_spec (m : ℕ) :
    IsQuadraticSys (ey09DoublyExpSys m) ∧ IsSubStochastic (ey09DoublyExpSys m) := by
  constructor
  · intro i t ht
    unfold ey09DoublyExpSys at ht
    split_ifs at ht with h
    · simp at ht; subst ht; simp
    · simp at ht; subst ht; simp
  · intro i
    unfold evalSys ey09DoublyExpSys onesVec
    split_ifs with h
    · simp [evalPoly, evalTerm]; norm_num
    · simp [evalPoly, evalTerm]

/-- **Exact `EY '09` Doubly-Exponentially Small Termination Probability (`ey09_doubly_exp_lfp_exact`):**
For every `m : ℕ` and every index `i : Fin m`, the least fixed point of `ey09DoublyExpSys m`
is exactly `(1 / 2) ^ (2 ^ i.val)` (and in fact Kleene iteration stabilizes at step `i.val + 1`). -/
theorem ey09_doubly_exp_lfp_exact (m : ℕ) (i : Fin m) :
    lfpSys (ey09DoublyExpSys m) i = (1 / 2 : ℝ) ^ (2 ^ i.val) := by
  have hfix : evalSys (ey09DoublyExpSys m) (fun j : Fin m => (1 / 2 : ℝ) ^ (2 ^ j.val)) =
      fun j : Fin m => (1 / 2 : ℝ) ^ (2 ^ j.val) := by
    funext j
    unfold evalSys ey09DoublyExpSys
    split_ifs with h
    · simp [h, evalPoly, evalTerm]
    · simp only [evalPoly, evalTerm, evalFactors, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, one_mul, mul_one, add_zero]
      rw [← pow_add, ← two_mul, mul_comm 2, ← pow_succ]
      congr 2
      omega
  have hkleene : ∀ (t : ℕ) (j : Fin m), j.val < t →
      kleeneIter (ey09DoublyExpSys m) t j = (1 / 2 : ℝ) ^ (2 ^ j.val) := by
    intro t
    induction t with
    | zero => intro j hj; omega
    | succ t ih =>
      intro j hj
      change evalPoly (ey09DoublyExpSys m j) (kleeneIter (ey09DoublyExpSys m) t) = _
      by_cases h : j.val = 0
      · have heq : ey09DoublyExpSys m j = [⟨1 / 2, by norm_num, []⟩] := by
          unfold ey09DoublyExpSys; simp [h]
        rw [heq]; simp [h, evalPoly, evalTerm]
      · let prev : Fin m := ⟨j.val - 1, by omega⟩
        have heq : ey09DoublyExpSys m j = [⟨1, zero_le_one, [prev, prev]⟩] := by
          unfold ey09DoublyExpSys; simp [h, prev]
        rw [heq]
        simp only [evalPoly, evalTerm, evalFactors, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, List.sum_cons, List.sum_nil, one_mul, mul_one, add_zero]
        have hprev_lt : prev.val < t := by dsimp [prev]; omega
        have hprev : kleeneIter (ey09DoublyExpSys m) t prev =
            (1 / 2 : ℝ) ^ (2 ^ (j.val - 1)) := ih prev hprev_lt
        rw [hprev, ← pow_add, ← two_mul, mul_comm 2, ← pow_succ]
        congr 2
        omega
  have hle : lfpSys (ey09DoublyExpSys m) i ≤ (1 / 2 : ℝ) ^ (2 ^ i.val) :=
    lfpSys_le_prefix (ey09DoublyExpSys m) (fun _ => by positivity) (le_of_eq hfix) i
  have hge : (1 / 2 : ℝ) ^ (2 ^ i.val) ≤ lfpSys (ey09DoublyExpSys m) i := by
    rw [← hkleene (i.val + 1) i (Nat.lt_succ_self _)]
    exact kleeneIter_le_lfpSys (ey09DoublyExpSys m) (fun _ => zero_le_one)
      (ey09DoublyExpSys_spec m).2 (i.val + 1) i
  exact le_antisymm hle hge

/-- **Concrete `EY '09` `q_8 = 2^{-128}` Witness (`ey09_q8_eq_two_pow_neg_128`):**
At `m = 8` (8 components, indexed `0..7`), the 8th component has exact termination probability
`q_8 = (1 / 2) ^ 128 = 2^{-128}`. -/
theorem ey09_q8_eq_two_pow_neg_128 :
    lfpSys (ey09DoublyExpSys 8) ⟨7, by omega⟩ = (2 : ℝ)⁻¹ ^ 128 := by
  rw [ey09_doubly_exp_lfp_exact 8 ⟨7, by omega⟩]
  norm_num

end PNP.RecursiveMarkovChainLFPCore
