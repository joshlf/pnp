/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Rabin63IsolatedCutPointCore
import PNP.Rabin63ProbAutomataCore

/-!
# One-Way Quantum Finite Automata Core (`MO-1QFA`, `MM-1QFA`, Mixed `1QFA`)

Formalization of the three canonical models of one-way quantum finite automata (1QFAs) over
finite state spaces, their acceptance semantics, isolated cut-point equivalence, and exact
strict inclusion hierarchy:

1. **Quantum states, Kraus channels, and CPTP maps:** self-contained `Prob` (`[0, 1]`),
   unit-norm pure state vectors `basisKet` / `vecNormSq` / `subsetWeight`, Frobenius-norm
   stability bounds, `DensityState` (`PosSemidef` + unit trace), `KrausChannel` (`∑ Kᵢᴴ Kᵢ = 1`),
   and completely positive trace-preserving superoperators (`CPTPMap`, including `ofUnitary`,
   `ofStochastic`, `comp`, and `extendSum`).
2. **One-way QFA semantics (`OneWayQFA`):** end-marker encoding `markedWord`, Measure-Once
   (`Dynamics.measureOnce`, Moore–Crutchfield `doi:10.1016/S0304-3975(98)00191-1`), Measure-Many
   (`Dynamics.measureMany`, Kondacs–Watrous `doi:10.1109/SFCS.1997.646094`), and General
   Mixed-State (`Dynamics.mixed`, Ambainis–Yakaryılmaz `doi:10.4171/AUTOMATA-2/17`), together
   with constructive `acceptance_probability`, bounded-error recognition, and isolated cut-points.
3. **Cut-point shifting and model embeddings:** `cutPoint_shift_to_boundedError` shifting any
   `δ`-isolated cut-point `λ` to bounded error `1 / 2` across all three models, exact
   embeddings `mo1qfa_embed_mm1qfa`, `mm1qfa_embed_mixed1qfa`, `pfa_embed_mixed1qfa`, and
   `dfa_to_mixed1qfa`.
4. **Mixed `1QFA = REG` and strict hierarchy:** elementary spectral Frobenius-packing proof of
   `mixed1qfa_iff_regular` (every isolated-cut-point mixed `1QFA` recognizes a regular language),
   unitary-recurrence exclusion `finite_nonempty_not_mo1qfa` separating `MO-1QFA ⊂ MM-1QFA`
   via `{[false]}`, and the Kondacs–Watrous orthogonal unitary/contractive subspace proof of
   `endsWithTrue_not_in_mm1qfa` separating `MM-1QFA ⊂ Mixed 1QFA = REG`.
-/

set_option autoImplicit false

namespace PNP.OneWayQuantumAutomata

open scoped BigOperators Matrix ComplexOrder
open PNP.Rabin63ProbAutomataCore (PFA IsStochasticVec IsRowStochastic dfaToPFA
  dfaToPFA_acceptProb reindexDFA reindexDFA_accepts)
open PNP.Rabin63IsolatedCutPointCore (mnSetoid myhillNerodeDFA myhillNerodeDFA_accepts)

/-! ## Section 1: Probabilities, Ket Norms, and Unitary Recurrence -/

/-- A real probability lying in the unit interval `[0, 1]`. -/
@[ext]
structure Prob where
  -- The underlying real number in `[0, 1]`.
  val : ℝ
  -- Lower bound `0 ≤ val`.
  nonneg : 0 ≤ val
  -- Upper bound `val ≤ 1`.
  le_one : val ≤ 1

/-- Coercion from `Prob` to `ℝ`. -/
instance : CoeOut Prob ℝ where
  coe p := p.val

/-- The zero probability `0 : Prob`. -/
def Prob.zero : Prob := ⟨0, le_refl 0, zero_le_one⟩

/-- The unit probability `1 : Prob`. -/
def Prob.one : Prob := ⟨1, zero_le_one, le_refl 1⟩

/-- Computational-basis ket `|q⟩ : Q → ℂ` with amplitude `1` at `q` and `0` elsewhere. -/
def basisKet {Q : Type*} [DecidableEq Q] (q : Q) : Q → ℂ :=
  fun r => if r = q then 1 else 0

/-- Squared `ℓ₂` norm `∑ q, |v q|²` of a complex state vector. -/
def vecNormSq {Q : Type*} [Fintype Q] (v : Q → ℂ) : ℝ :=
  ∑ q : Q, Complex.normSq (v q)

/-- Measurement weight `∑ q ∈ S, |v q|²` of a state vector on state subset `S`. -/
def subsetWeight {Q : Type*} [Fintype Q] (S : Finset Q) (v : Q → ℂ) : ℝ :=
  ∑ q ∈ S, Complex.normSq (v q)

/-- Orthogonal coordinate projection onto a state subset `S`. -/
def projVec {Q : Type*} [DecidableEq Q] (S : Finset Q) (v : Q → ℂ) : Q → ℂ :=
  fun q => if q ∈ S then v q else 0

/-- Squared Frobenius norm `∑ i j, |A i j|²` of a complex matrix. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, Complex.normSq (A i j)

/-- A computational-basis ket is normalized: `vecNormSq (basisKet q) = 1`. -/
@[simp]
theorem basisKet_normSq {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) :
    vecNormSq (basisKet q) = 1 := by
  unfold vecNormSq basisKet
  simp

/-- Squared `ℓ₂` norm is always nonnegative. -/
theorem vecNormSq_nonneg {Q : Type*} [Fintype Q] (v : Q → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- `vecNormSq 0 = 0`. -/
@[simp]
theorem vecNormSq_zero {Q : Type*} [Fintype Q] : vecNormSq (0 : Q → ℂ) = 0 := by
  simp [vecNormSq]

/-- Subset weight is always nonnegative. -/
theorem subsetWeight_nonneg {Q : Type*} [Fintype Q] (S : Finset Q) (v : Q → ℂ) :
    0 ≤ subsetWeight S v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Subset weight on the zero vector is `0`. -/
@[simp]
theorem subsetWeight_zero {Q : Type*} [Fintype Q] (S : Finset Q) :
    subsetWeight S (0 : Q → ℂ) = 0 := by
  simp [subsetWeight]

/-- Subset weight never exceeds the total squared `ℓ₂` norm. -/
theorem subsetWeight_le_vecNormSq {Q : Type*} [Fintype Q] (S : Finset Q) (v : Q → ℂ) :
    subsetWeight S v ≤ vecNormSq v :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Complex.normSq_nonneg _

/-- Subset weight on `Finset.univ` equals `vecNormSq`. -/
@[simp]
theorem subsetWeight_univ {Q : Type*} [Fintype Q] (v : Q → ℂ) :
    subsetWeight Finset.univ v = vecNormSq v := rfl

/-- Subset weight scales quadratically under scalar multiplication. -/
theorem subsetWeight_smul {Q : Type*} [Fintype Q] (S : Finset Q) (c : ℂ) (v : Q → ℂ) :
    subsetWeight S (c • v) = Complex.normSq c * subsetWeight S v := by
  unfold subsetWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Complex.normSq_mul]

/-- Subset weight decomposes additively over disjoint subsets. -/
theorem subsetWeight_union_disjoint {Q : Type*} [Fintype Q] [DecidableEq Q]
    {S T : Finset Q} (hST : Disjoint S T) (v : Q → ℂ) :
    subsetWeight (S ∪ T) v = subsetWeight S v + subsetWeight T v :=
  Finset.sum_union hST

/-- Total squared norm splits into `S` weight and `Sᶜ` weight. -/
theorem subsetWeight_add_compl {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset Q) (v : Q → ℂ) :
    subsetWeight S v + subsetWeight Sᶜ v = vecNormSq v :=
  Finset.sum_add_sum_compl S (fun q => Complex.normSq (v q))

/-- `vecNormSq` of a projected vector equals the corresponding `subsetWeight`. -/
@[simp]
theorem vecNormSq_projVec {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset Q) (v : Q → ℂ) :
    vecNormSq (projVec S v) = subsetWeight S v := by
  unfold vecNormSq projVec subsetWeight
  simp only [apply_ite Complex.normSq, map_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- `vecNormSq` expressed as the real part of the Hermitian dot product `star v ⬝ᵥ v`. -/
theorem vecNormSq_eq_dotProduct_re {Q : Type*} [Fintype Q] (v : Q → ℂ) :
    (vecNormSq v : ℂ) = star v ⬝ᵥ v := by
  unfold vecNormSq dotProduct
  push_cast
  refine Finset.sum_congr rfl fun q _ => ?_
  simpa using Complex.normSq_eq_conj_mul_self (z := v q)

/-- Every unitary matrix preserves `vecNormSq`. -/
theorem unitary_mulVec_normSq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U : Matrix.unitaryGroup Q ℂ) (v : Q → ℂ) :
    vecNormSq (U.val *ᵥ v) = vecNormSq v := by
  have hU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hdot : star (U.val *ᵥ v) ⬝ᵥ (U.val *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have hre := congrArg Complex.re hdot
  rw [← vecNormSq_eq_dotProduct_re (U.val *ᵥ v), ← vecNormSq_eq_dotProduct_re v] at hre
  simpa using hre

/-- Every permutation `σ : Equiv.Perm Q` gives a unitary permutation matrix acting on basis kets
by `σ`. -/
def permUnitary {Q : Type*} [Fintype Q] [DecidableEq Q] (σ : Equiv.Perm Q) :
    Matrix.unitaryGroup Q ℂ where
  val := Matrix.of fun i j => if i = σ j then 1 else 0
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      apply_ite star, star_one, star_zero]
    have hpt : ∀ k : Q, (if k = σ i then (1 : ℂ) else 0) * (if k = σ j then 1 else 0) =
        if k = σ i then (if i = j then 1 else 0) else 0 := by
      intro k
      by_cases h1 : k = σ i <;> by_cases h2 : i = j
      · subst h2; simp [h1]
      · simp [h1, h2, σ.injective.eq_iff]
      · simp [h1]
      · simp [h1]
    simp_rw [hpt]
    simp

/-- Applying `permUnitary σ` to a basis ket `|q⟩` yields `|σ q⟩`. -/
@[simp]
theorem permUnitary_mulVec_basis {Q : Type*} [Fintype Q] [DecidableEq Q]
    (σ : Equiv.Perm Q) (q : Q) :
    (permUnitary σ).val *ᵥ basisKet q = basisKet (σ q) := by
  ext i
  simp [permUnitary, basisKet, Matrix.mulVec, dotProduct]

/-- Frobenius norm squared is always nonnegative. -/
theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Frobenius norm squared expressed as `(Aᴴ * A).trace.re`. -/
theorem frobNormSq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (frobNormSq A : ℂ) = (Aᴴ * A).trace := by
  unfold frobNormSq Matrix.trace
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.normSq_eq_conj_mul_self]
  rfl

/-- Unitary left multiplication preserves Frobenius norm squared. -/
theorem frobNormSq_unitary_mul {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U : Matrix.unitaryGroup Q ℂ) (A : Matrix Q Q ℂ) :
    frobNormSq (U.val * A) = frobNormSq A := by
  have hU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
  have htr : ((U.val * A)ᴴ * (U.val * A)).trace = (Aᴴ * A).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val A, hU,
      Matrix.one_mul]
  have hre := congrArg Complex.re htr
  rw [← frobNormSq_eq_trace_re (U.val * A), ← frobNormSq_eq_trace_re A] at hre
  simpa using hre

/-- Cauchy–Schwarz bound relating matrix-vector action to Frobenius norm squared. -/
theorem mulVec_normSq_le_frobNormSq {Q : Type*} [Fintype Q] (A : Matrix Q Q ℂ) (v : Q → ℂ) :
    vecNormSq (A *ᵥ v) ≤ frobNormSq A * vecNormSq v := by
  unfold vecNormSq frobNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsq : Complex.normSq ((A *ᵥ v) i) ≤ (∑ j : Q, ‖A i j‖ * ‖v j‖) ^ 2 := by
    have hnorm : ‖(A *ᵥ v) i‖ ≤ ∑ j : Q, ‖A i j * v j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact norm_sum_le _ _
    have hnorm' : ‖(A *ᵥ v) i‖ ≤ ∑ j : Q, ‖A i j‖ * ‖v j‖ := by
      refine hnorm.trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
    rw [← Complex.sq_norm ((A *ᵥ v) i)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm' 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
    (fun j => ‖A i j‖) (fun j => ‖v j‖)
  have h1 : (∑ j : Q, ‖A i j‖ ^ 2) = ∑ j : Q, Complex.normSq (A i j) := by
    refine Finset.sum_congr rfl fun j _ => Complex.sq_norm _
  have h2 : (∑ j : Q, ‖v j‖ ^ 2) = ∑ j : Q, Complex.normSq (v j) := by
    refine Finset.sum_congr rfl fun j _ => Complex.sq_norm _
  rw [h1, h2] at hcs
  exact hsq.trans hcs

/-- Quantitative stability of `subsetWeight` under small vector perturbations:
`|subsetWeight S u - subsetWeight S v| ≤ √(vecNormSq (u - v)) * (√(2 * (vecNormSq u + vecNormSq v)))`. -/
theorem subsetWeight_diff_le {Q : Type*} [Fintype Q] (S : Finset Q) (u v : Q → ℂ) :
    |subsetWeight S u - subsetWeight S v| ≤
      Real.sqrt (vecNormSq (u - v)) * Real.sqrt (2 * (vecNormSq u + vecNormSq v)) := by
  have hsum : |subsetWeight S u - subsetWeight S v| ≤
      ∑ q ∈ S, |Complex.normSq (u q) - Complex.normSq (v q)| := by
    rw [subsetWeight, subsetWeight, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ q ∈ S, |Complex.normSq (u q) - Complex.normSq (v q)| ≤
      ‖u q - v q‖ * (‖u q‖ + ‖v q‖) := by
    intro q _
    rw [← Complex.sq_norm (u q), ← Complex.sq_norm (v q)]
    have hfac : ‖u q‖ ^ 2 - ‖v q‖ ^ 2 = (‖u q‖ - ‖v q‖) * (‖u q‖ + ‖v q‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (u q) (v q))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h1 : |subsetWeight S u - subsetWeight S v| ≤
      ∑ q : Q, ‖u q - v q‖ * (‖u q‖ + ‖v q‖) := by
    refine hsum.trans ((Finset.sum_le_sum hterm).trans ?_)
    exact Finset.sum_le_univ_sum_of_nonneg fun q =>
      mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
    (fun q => ‖u q - v q‖) (fun q => ‖u q‖ + ‖v q‖)
  have hsq1 : (∑ q : Q, ‖u q - v q‖ ^ 2) = vecNormSq (u - v) := by
    refine Finset.sum_congr rfl fun q _ => Complex.sq_norm _
  have hsq2 : (∑ q : Q, (‖u q‖ + ‖v q‖) ^ 2) ≤ 2 * (vecNormSq u + vecNormSq v) := by
    have hpt : ∀ q : Q, (‖u q‖ + ‖v q‖) ^ 2 ≤ 2 * (Complex.normSq (u q) + Complex.normSq (v q)) := by
      intro q
      rw [← Complex.sq_norm (u q), ← Complex.sq_norm (v q)]
      nlinarith [sq_nonneg (‖u q‖ - ‖v q‖)]
    calc ∑ q : Q, (‖u q‖ + ‖v q‖) ^ 2
        ≤ ∑ q : Q, 2 * (Complex.normSq (u q) + Complex.normSq (v q)) :=
          Finset.sum_le_sum fun q _ => hpt q
      _ = 2 * (vecNormSq u + vecNormSq v) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
  rw [hsq1] at hcs
  have hcs2 : (∑ q : Q, ‖u q - v q‖ * (‖u q‖ + ‖v q‖)) ^ 2 ≤
      vecNormSq (u - v) * (2 * (vecNormSq u + vecNormSq v)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsq2 (vecNormSq_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hcs2
  rw [Real.sqrt_sq (Finset.sum_nonneg fun q _ =>
      mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))),
    Real.sqrt_mul (vecNormSq_nonneg _)] at hsqrt
  exact h1.trans hsqrt

/-- For vectors with `vecNormSq ≤ 1`, `subsetWeight` difference is at most `2 * √(vecNormSq (u - v))`. -/
theorem subsetWeight_diff_le_two_sqrt {Q : Type*} [Fintype Q] (S : Finset Q)
    {u v : Q → ℂ} (hu : vecNormSq u ≤ 1) (hv : vecNormSq v ≤ 1) :
    |subsetWeight S u - subsetWeight S v| ≤ 2 * Real.sqrt (vecNormSq (u - v)) := by
  have h := subsetWeight_diff_le S u v
  have h4 : 2 * (vecNormSq u + vecNormSq v) ≤ 2 ^ 2 := by linarith
  have h2 : Real.sqrt (2 * (vecNormSq u + vecNormSq v)) ≤ 2 :=
    (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by norm_num))
  calc |subsetWeight S u - subsetWeight S v|
      ≤ Real.sqrt (vecNormSq (u - v)) * Real.sqrt (2 * (vecNormSq u + vecNormSq v)) := h
    _ ≤ Real.sqrt (vecNormSq (u - v)) * 2 :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (vecNormSq (u - v)) := mul_comm _ _

/-- Bucket index dividing `[-R, R]` (`R > 0`) into `N + 1` intervals of width at most
`2 * R / (N + 1)`. -/
noncomputable def realBucket (R : ℝ) (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨Nat.min N (Nat.floor (((x + R) / (2 * R)) * (N + 1))),
    Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Two values in `[-R, R]` falling into the same `realBucket` differ by at most `2 * R / (N + 1)`. -/
theorem realBucket_dist {R : ℝ} (hR : 0 < R) (N : ℕ) {x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) (heq : realBucket R N x = realBucket R N y) :
    |x - y| ≤ 2 * R / (N + 1 : ℝ) := by
  have hbounds : ∀ z : ℝ, |z| ≤ R →
      ((realBucket R N z).1 : ℝ) ≤ ((z + R) / (2 * R)) * (N + 1 : ℝ) ∧
      ((z + R) / (2 * R)) * (N + 1 : ℝ) ≤ ((realBucket R N z).1 : ℝ) + 1 := by
    intro z hz
    have h0 : 0 ≤ (z + R) / (2 * R) :=
      div_nonneg (by linarith [abs_le.mp hz]) (by linarith)
    have h1 : (z + R) / (2 * R) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith [abs_le.mp hz])
    set t : ℝ := ((z + R) / (2 * R)) * (N + 1 : ℝ)
    have ht0 : 0 ≤ t := mul_nonneg h0 (by positivity)
    have ht1 : t ≤ (N + 1 : ℝ) := by
      have : ((z + R) / (2 * R)) * (N + 1 : ℝ) ≤ 1 * (N + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      simpa [t] using this
    dsimp [realBucket]
    by_cases hlt : Nat.floor t < N
    · have hmin : Nat.min N (Nat.floor t) = Nat.floor t := Nat.min_eq_right (le_of_lt hlt)
      rw [hmin]
      exact ⟨Nat.floor_le ht0, le_of_lt (Nat.lt_floor_add_one t)⟩
    · have hle : N ≤ Nat.floor t := le_of_not_gt hlt
      have hmin : Nat.min N (Nat.floor t) = N := Nat.min_eq_left hle
      rw [hmin]
      have hN : (N : ℝ) ≤ t := (Nat.le_floor_iff ht0).mp hle
      exact ⟨hN, by linarith⟩
  have hbx := hbounds x hx
  have hby := hbounds y hy
  have hk : ((realBucket R N x).1 : ℝ) = ((realBucket R N y).1 : ℝ) := by rw [heq]
  rw [hk] at hbx
  have hdiff : |((x + R) / (2 * R)) * (N + 1 : ℝ) - ((y + R) / (2 * R)) * (N + 1 : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hrew : ((x + R) / (2 * R)) * (N + 1 : ℝ) - ((y + R) / (2 * R)) * (N + 1 : ℝ) =
      (x - y) * ((N + 1 : ℝ) / (2 * R)) := by field_simp; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℝ) / (2 * R))] at hdiff
  calc |x - y| = (|x - y| * ((N + 1 : ℝ) / (2 * R))) * (2 * R / (N + 1 : ℝ)) := by field_simp
    _ ≤ 1 * (2 * R / (N + 1 : ℝ)) := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = 2 * R / (N + 1 : ℝ) := one_mul _

/-- For every unitary matrix `U` on a finite space and every tolerance `η > 0`, there exists a
positive exponent `k ≥ 1` with `frobNormSq (U.val ^ k - 1) < η ^ 2`. -/
theorem unitary_pow_close_one {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (U : Matrix.unitaryGroup Q ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 0 < k ∧ frobNormSq (U.val ^ k - 1) < η ^ 2 := by
  set qcard : ℕ := Fintype.card Q
  have hqpos : 0 < (qcard : ℝ) := by positivity
  set R : ℝ := Real.sqrt (qcard : ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr hqpos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (8 * (qcard : ℝ) ^ 3) / η)
  have hNpos : 0 < (N + 1 : ℝ) := by positivity
  have hdelta : 2 * (qcard : ℝ) ^ 2 * (2 * R / (N + 1 : ℝ)) ^ 2 < η ^ 2 := by
    have hN1 : Real.sqrt (8 * (qcard : ℝ) ^ 3) < η * (N + 1 : ℝ) := by
      have hNlt : Real.sqrt (8 * (qcard : ℝ) ^ 3) / η < (N + 1 : ℝ) := hN.trans (by linarith)
      calc Real.sqrt (8 * (qcard : ℝ) ^ 3)
          = (Real.sqrt (8 * (qcard : ℝ) ^ 3) / η) * η := by field_simp
        _ < (N + 1 : ℝ) * η := mul_lt_mul_of_pos_right hNlt hη
        _ = η * (N + 1 : ℝ) := mul_comm _ _
    have hsq : 8 * (qcard : ℝ) ^ 3 < (η * (N + 1 : ℝ)) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 * (qcard : ℝ) ^ 3)]
      exact pow_lt_pow_left₀ hN1 (Real.sqrt_nonneg _) (by decide)
    have hRsq : R ^ 2 = (qcard : ℝ) := Real.sq_sqrt (by positivity)
    have hrhs : 2 * (qcard : ℝ) ^ 2 * (2 * R / (N + 1 : ℝ)) ^ 2 =
        (8 * (qcard : ℝ) ^ 3) / (N + 1 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hRsq]; ring
    rw [hrhs, div_lt_iff₀ (by positivity)]
    nlinarith
  let bucket : ℕ → (Q × Q × Bool) → Fin (N + 1) := fun m t =>
    match t.2.2 with
    | true => realBucket R N ((U.val ^ m) t.1 t.2.1).re
    | false => realBucket R N ((U.val ^ m) t.1 t.2.1).im
  have hne : ∃ a b : ℕ, a < b ∧ bucket a = bucket b := by
    obtain ⟨a, b, hab, hbe⟩ := Finite.exists_ne_map_eq_of_infinite bucket
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hbe⟩
    · exact ⟨b, a, hgt, hbe.symm⟩
  obtain ⟨a, b, hab, hbeq⟩ := hne
  refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
  have hfrob : ∀ m : ℕ, frobNormSq (U.val ^ m) = (qcard : ℝ) := by
    intro m
    have hpow := frobNormSq_unitary_mul (U ^ m) (1 : Matrix Q Q ℂ)
    have h1 : ((U ^ m : Matrix.unitaryGroup Q ℂ).val) = U.val ^ m := by simp
    have h2 : frobNormSq (1 : Matrix Q Q ℂ) = (qcard : ℝ) := by
      unfold frobNormSq
      have hrow : ∀ i : Q, ∑ j : Q, Complex.normSq ((1 : Matrix Q Q ℂ) i j) = 1 := by
        intro i
        have hpt : ∀ j : Q, Complex.normSq ((1 : Matrix Q Q ℂ) i j) = if j = i then 1 else 0 := by
          intro j; by_cases hj : j = i
          · subst hj; simp
          · rw [Matrix.one_apply_ne (Ne.symm hj)]; simp [hj]
        simp_rw [hpt]; simp
      simp [hrow, qcard]
    rw [h1, Matrix.mul_one] at hpow
    exact hpow.trans h2
  have hentry : ∀ m i j, |((U.val ^ m) i j).re| ≤ R ∧ |((U.val ^ m) i j).im| ≤ R := by
    intro m i j
    have hns : Complex.normSq ((U.val ^ m) i j) ≤ (qcard : ℝ) := by
      have hsingle : Complex.normSq ((U.val ^ m) i j) ≤ ∑ j', Complex.normSq ((U.val ^ m) i j') :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      have hrow : (∑ j', Complex.normSq ((U.val ^ m) i j')) ≤ frobNormSq (U.val ^ m) :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
          (Finset.mem_univ i)
      exact (hsingle.trans hrow).trans_eq (hfrob m)
    rw [Complex.normSq_apply] at hns
    constructor
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((U.val ^ m) i j).im])
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((U.val ^ m) i j).re])
  have hdiff : frobNormSq (U.val ^ b - U.val ^ a) ≤
      2 * (qcard : ℝ) ^ 2 * (2 * R / (N + 1 : ℝ)) ^ 2 := by
    unfold frobNormSq
    have hpt : ∀ i j : Q, Complex.normSq ((U.val ^ b - U.val ^ a) i j) ≤
        2 * (2 * R / (N + 1 : ℝ)) ^ 2 := by
      intro i j
      have heqRe := congrFun hbeq (i, j, true)
      have heqIm := congrFun hbeq (i, j, false)
      dsimp [bucket] at heqRe heqIm
      have hre := realBucket_dist hR N (hentry b i j).1 (hentry a i j).1 heqRe.symm
      have him := realBucket_dist hR N (hentry b i j).2 (hentry a i j).2 heqIm.symm
      rw [Complex.normSq_apply]
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
      have hs1 : (((U.val ^ b) i j).re - ((U.val ^ a) i j).re) ^ 2 ≤ (2 * R / (N + 1 : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have hs2 : (((U.val ^ b) i j).im - ((U.val ^ a) i j).im) ^ 2 ≤ (2 * R / (N + 1 : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith
    calc ∑ i : Q, ∑ j : Q, Complex.normSq ((U.val ^ b - U.val ^ a) i j)
        ≤ ∑ _i : Q, ∑ _j : Q, (2 * (2 * R / (N + 1 : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = 2 * (qcard : ℝ) ^ 2 * (2 * R / (N + 1 : ℝ)) ^ 2 := by simp [qcard]; ring
  have hfac : U.val ^ b - U.val ^ a = (U ^ a : Matrix.unitaryGroup Q ℂ).val * (U.val ^ (b - a) - 1) := by
    have hUa : (U ^ a : Matrix.unitaryGroup Q ℂ).val = U.val ^ a := by simp
    rw [hUa, mul_sub, Matrix.mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
  rw [hfac, frobNormSq_unitary_mul] at hdiff
  exact hdiff.trans_lt hdelta

/-! ## Section 2: Density States, Kraus Channels, and CPTP Maps -/

/-- A normalized quantum density operator `ρ` on finite state space `Q`: positive semidefinite
with unit trace. -/
@[ext]
structure DensityState (Q : Type*) [Fintype Q] [DecidableEq Q] where
  -- Underlying `Q × Q` complex density matrix.
  mat : Matrix Q Q ℂ
  -- Positive semidefiniteness `ρ ≽ 0`.
  posSemidef : mat.PosSemidef
  -- Unit trace `Tr(ρ) = 1`.
  trace_one : mat.trace = 1

/-- Rank-one outer product matrix `|v⟩⟨v|` for a vector `v : Q → ℂ`. -/
def pureMat {Q : Type*} (v : Q → ℂ) : Matrix Q Q ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- The outer product `|v⟩⟨v|` is always positive semidefinite. -/
theorem pureMat_posSemidef {Q : Type*} [Fintype Q] (v : Q → ℂ) : (pureMat v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [pureMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
  · have hdot : star x ⬝ᵥ (pureMat v *ᵥ x) =
        star (∑ i : Q, star (v i) * x i) * (∑ j : Q, star (v j) * x j) := by
      calc star x ⬝ᵥ (pureMat v *ᵥ x)
          = ∑ i : Q, star (x i) * ∑ j : Q, (v i * star (v j)) * x j := by
              simp [dotProduct, Matrix.mulVec, pureMat]
        _ = ∑ i : Q, ∑ j : Q, (star (x i) * v i) * (star (v j) * x j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Q, star (x i) * v i) * (∑ j : Q, star (v j) * x j) :=
              (Finset.sum_mul_sum _ _ _ _).symm
        _ = star (∑ i : Q, star (v i) * x i) * (∑ j : Q, star (v j) * x j) := by
              congr 1; simp [star_sum, star_mul, mul_comm]
    rw [hdot, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- Trace of `|v⟩⟨v|` equals `vecNormSq v`. -/
theorem pureMat_trace {Q : Type*} [Fintype Q] (v : Q → ℂ) :
    (pureMat v).trace = (vecNormSq v : ℂ) := by
  rw [Matrix.trace, vecNormSq]
  push_cast
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.diag_apply, pureMat, Matrix.of_apply]
  rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

/-- Pure density state `|v⟩⟨v|` constructed from a unit vector `v`. -/
def pureDensity {Q : Type*} [Fintype Q] [DecidableEq Q] (v : Q → ℂ) (hv : vecNormSq v = 1) :
    DensityState Q where
  mat := pureMat v
  posSemidef := pureMat_posSemidef v
  trace_one := by rw [pureMat_trace, hv, Complex.ofReal_one]

/-- Diagonal entries of a positive semidefinite complex matrix are real and nonnegative. -/
theorem posSemidef_diag_nonneg_im_zero {Q : Type*} [DecidableEq Q] {A : Matrix Q Q ℂ}
    (hA : A.PosSemidef) (q : Q) :
    0 ≤ (A q q).re ∧ (A q q).im = 0 := by
  have hle : (0 : ℂ) ≤ A q q := hA.diag_nonneg
  exact (Complex.le_def.mp hle).imp (fun h => h) (fun h => h.symm)

/-- Total diagonal weight `∑ q ∈ S, ρ_{q, q}` (real part) of a density state on subset `S`. -/
def DensityState.subsetTrace {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ρ : DensityState Q) (S : Finset Q) : ℝ :=
  ∑ q ∈ S, (ρ.mat q q).re

/-- The subset trace of any density state is nonnegative. -/
theorem DensityState.subsetTrace_nonneg {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ρ : DensityState Q) (S : Finset Q) :
    0 ≤ ρ.subsetTrace S :=
  Finset.sum_nonneg fun q _ => (posSemidef_diag_nonneg_im_zero ρ.posSemidef q).1

/-- The subset trace of any density state is at most `1`. -/
theorem DensityState.subsetTrace_le_one {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ρ : DensityState Q) (S : Finset Q) :
    ρ.subsetTrace S ≤ 1 := by
  have hsum : ρ.subsetTrace S + ρ.subsetTrace Sᶜ = (ρ.mat.trace).re := by
    unfold DensityState.subsetTrace Matrix.trace
    rw [Finset.sum_add_sum_compl, Complex.re_sum]
    rfl
  have hcompl : 0 ≤ ρ.subsetTrace Sᶜ := ρ.subsetTrace_nonneg Sᶜ
  have htr : (ρ.mat.trace).re = 1 := by rw [ρ.trace_one]; simp
  linarith

/-- Subset trace of a pure density state equals `subsetWeight`. -/
@[simp]
theorem pureDensity_subsetTrace {Q : Type*} [Fintype Q] [DecidableEq Q]
    (v : Q → ℂ) (hv : vecNormSq v = 1) (S : Finset Q) :
    (pureDensity v hv).subsetTrace S = subsetWeight S v := by
  unfold DensityState.subsetTrace pureDensity pureMat subsetWeight
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.of_apply]
  rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- Block-diagonal extension `I_k ⊗ K` acting on `Fin k × Q`. -/
def blockDiag {k : ℕ} {Q : Type*} [DecidableEq Q] (K : Matrix Q Q ℂ) :
    Matrix (Fin k × Q) (Fin k × Q) ℂ :=
  Matrix.of fun (a, i) (b, j) => if a = b then K i j else 0

/-- Blockwise application `(id_k ⊗ L)(N)` of a linear map `L` on `Matrix Q Q ℂ`. -/
def blockLift {k : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ)
    (N : Matrix (Fin k × Q) (Fin k × Q) ℂ) : Matrix (Fin k × Q) (Fin k × Q) ℂ :=
  Matrix.of fun (a, i) (b, j) => L (Matrix.of fun r s => N (a, r) (b, s)) i j

/-- A concrete Kraus operator representation `∑ Kᵢᴴ Kᵢ = I` of a quantum channel. -/
structure KrausChannel (Q : Type*) [Fintype Q] [DecidableEq Q] where
  -- Finite list of Kraus operators `K₁, ..., Kₘ`.
  ops : List (Matrix Q Q ℂ)
  -- Completeness relation `∑ᵢ Kᵢᴴ Kᵢ = 1`.
  trace_preserving : (ops.map fun K => Kᴴ * K).sum = 1

/-- Linear map `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢᴴ` defined by a list of Kraus operators. -/
def krausSum {Q : Type*} [Fintype Q] (ops : List (Matrix Q Q ℂ)) (ρ : Matrix Q Q ℂ) :
    Matrix Q Q ℂ :=
  (ops.map fun K => K * ρ * Kᴴ).sum

/-- `krausSum` preserves positive semidefiniteness for any operator list. -/
theorem krausSum_posSemidef {Q : Type*} [Fintype Q]
    (ops : List (Matrix Q Q ℂ)) {ρ : Matrix Q Q ℂ} (hρ : ρ.PosSemidef) :
    (krausSum ops ρ).PosSemidef := by
  induction ops with
  | nil => simpa [krausSum] using Matrix.PosSemidef.zero
  | cons K ops ih =>
      simp only [krausSum, List.map_cons, List.sum_cons] at ih ⊢
      exact (hρ.mul_mul_conjTranspose_same K).add ih

/-- Block-diagonal sum formula relating `blockLift` of `krausSum` to `blockDiag`. -/
theorem blockLift_krausSum_eq {k : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ops : List (Matrix Q Q ℂ)) (N : Matrix (Fin k × Q) (Fin k × Q) ℂ) :
    Matrix.of (fun (a, i) (b, j) =>
      krausSum ops (Matrix.of fun r s => N (a, r) (b, s)) i j) =
    (ops.map fun K => blockDiag (k := k) K * N * (blockDiag (k := k) K)ᴴ).sum := by
  induction ops with
  | nil => ext x y; simp [krausSum]
  | cons K ops ih =>
      simp only [krausSum, List.map_cons, List.sum_cons]
      have hterm : ∀ a b i j,
          (K * Matrix.of (fun r s => N (a, r) (b, s)) * Kᴴ) i j =
          (blockDiag (k := k) K * N * (blockDiag (k := k) K)ᴴ) (a, i) (b, j) := by
        intro a b i j
        have hrhs : (blockDiag (k := k) K * N * (blockDiag (k := k) K)ᴴ) (a, i) (b, j) =
            ∑ b' : Fin k, ∑ s : Q,
              (∑ a' : Fin k, ∑ r : Q, blockDiag (k := k) K (a, i) (a', r) * N (a', r) (b', s)) *
              star (blockDiag (k := k) K (b, j) (b', s)) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        rw [hrhs]
        have ha' : ∀ b' s,
            (∑ a' : Fin k, ∑ r : Q, blockDiag (k := k) K (a, i) (a', r) * N (a', r) (b', s)) =
            ∑ r : Q, K i r * N (a, r) (b', s) := by
          intro b' s
          have hpt : ∀ a' : Fin k,
              (∑ r : Q, blockDiag (k := k) K (a, i) (a', r) * N (a', r) (b', s)) =
              if a' = a then ∑ r : Q, K i r * N (a', r) (b', s) else 0 := by
            intro a'; by_cases h : a' = a
            · subst h; simp [blockDiag]
            · simp [blockDiag, h, Ne.symm h]
          simp_rw [hpt]; simp
        simp_rw [ha']
        have hb' : ∀ b' : Fin k,
            (∑ s : Q, (∑ r : Q, K i r * N (a, r) (b', s)) *
              star (blockDiag (k := k) K (b, j) (b', s))) =
            if b' = b then ∑ s : Q, (∑ r : Q, K i r * N (a, r) (b', s)) * star (K j s) else 0 := by
          intro b'; by_cases h : b' = b
          · subst h; simp [blockDiag]
          · simp [blockDiag, h, Ne.symm h]
        simp_rw [hb']
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      ext ⟨a, i⟩ ⟨b, j⟩
      have hih := congrArg (fun M => M (a, i) (b, j)) ih
      change krausSum (K :: ops) _ i j = _
      simp only [krausSum, List.map_cons, List.sum_cons, Matrix.add_apply]
      exact congrArg₂ (· + ·) (hterm a b i j) hih

/-- A completely positive trace-preserving (CPTP) superoperator on `Matrix Q Q ℂ`. -/
structure CPTPMap (Q : Type*) [Fintype Q] [DecidableEq Q] where
  -- Underlying complex-linear map on `Matrix Q Q ℂ`.
  toLinear : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ
  -- Trace preservation `Tr(Φ(ρ)) = Tr(ρ)`.
  map_trace : ∀ ρ : Matrix Q Q ℂ, (toLinear ρ).trace = ρ.trace
  -- Positivity preservation `ρ ≽ 0 → Φ(ρ) ≽ 0`.
  map_posSemidef : ∀ {ρ : Matrix Q Q ℂ}, ρ.PosSemidef → (toLinear ρ).PosSemidef
  -- Complete positivity `(id_k ⊗ Φ)(N) ≽ 0` for every block size `k`.
  map_cp : ∀ (k : ℕ) {N : Matrix (Fin k × Q) (Fin k × Q) ℂ},
    N.PosSemidef → (blockLift toLinear N).PosSemidef

/-- Action of a `CPTPMap` on a normalized `DensityState`. -/
def CPTPMap.applyState {Q : Type*} [Fintype Q] [DecidableEq Q]
    (Φ : CPTPMap Q) (ρ : DensityState Q) : DensityState Q where
  mat := Φ.toLinear ρ.mat
  posSemidef := Φ.map_posSemidef ρ.posSemidef
  trace_one := by rw [Φ.map_trace, ρ.trace_one]

/-- Trace of `krausSum` for a valid `KrausChannel` equals the input trace. -/
theorem KrausChannel.applyMat_trace {Q : Type*} [Fintype Q] [DecidableEq Q]
    (Φ : KrausChannel Q) (ρ : Matrix Q Q ℂ) :
    (krausSum Φ.ops ρ).trace = ρ.trace := by
  have hsum : ∀ (L : List (Matrix Q Q ℂ)),
      (L.map fun K => K * ρ * Kᴴ).sum.trace = ((L.map fun K => Kᴴ * K).sum * ρ).trace := by
    intro L
    induction L with
    | nil => simp [Matrix.trace_zero]
    | cons K L ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.trace_add, ih, Matrix.add_mul]
        congr 1
        rw [Matrix.mul_assoc K ρ Kᴴ, Matrix.trace_mul_comm K (ρ * Kᴴ),
          Matrix.mul_assoc ρ Kᴴ K, Matrix.trace_mul_comm ρ (Kᴴ * K)]
  unfold krausSum
  rw [hsum Φ.ops, Φ.trace_preserving, Matrix.one_mul]

/-- Converts any `KrausChannel` into a `CPTPMap`. -/
def KrausChannel.toCPTP {Q : Type*} [Fintype Q] [DecidableEq Q]
    (Φ : KrausChannel Q) : CPTPMap Q where
  toLinear :=
    { toFun := fun ρ => krausSum Φ.ops ρ
      map_add' := fun ρ₁ ρ₂ => by
        change (Φ.ops.map fun K => K * (ρ₁ + ρ₂) * Kᴴ).sum =
          (Φ.ops.map fun K => K * ρ₁ * Kᴴ).sum + (Φ.ops.map fun K => K * ρ₂ * Kᴴ).sum
        generalize Φ.ops = ops
        induction ops with
        | nil => simp
        | cons K ops ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
              List.sum_cons, ih, Matrix.mul_add, Matrix.add_mul]
            abel
      map_smul' := fun c ρ => by
        change (Φ.ops.map fun K => K * (c • ρ) * Kᴴ).sum =
          c • (Φ.ops.map fun K => K * ρ * Kᴴ).sum
        generalize Φ.ops = ops
        induction ops with
        | nil => simp
        | cons K ops ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, smul_add,
              Matrix.mul_smul, Matrix.smul_mul] }
  map_trace := Φ.applyMat_trace
  map_posSemidef := fun hρ => krausSum_posSemidef Φ.ops hρ
  map_cp := fun k N hN => by
    change (Matrix.of (fun (a, i) (b, j) =>
      krausSum Φ.ops (Matrix.of fun r s => N (a, r) (b, s)) i j)).PosSemidef
    rw [blockLift_krausSum_eq]
    generalize Φ.ops = ops
    induction ops with
    | nil => simpa using Matrix.PosSemidef.zero
    | cons K ops ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hN.mul_mul_conjTranspose_same (blockDiag (k := k) K)).add ih

/-- Identity `CPTPMap` preserving every density operator. -/
def CPTPMap.id (Q : Type*) [Fintype Q] [DecidableEq Q] : CPTPMap Q where
  toLinear := LinearMap.id
  map_trace _ := rfl
  map_posSemidef h := h
  map_cp _ N hN := by
    have heq : blockLift (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) N = N := by
      ext ⟨a, i⟩ ⟨b, j⟩; rfl
    rw [heq]; exact hN

/-- Composition of two `CPTPMap`s. -/
def CPTPMap.comp {Q : Type*} [Fintype Q] [DecidableEq Q]
    (Ψ Φ : CPTPMap Q) : CPTPMap Q where
  toLinear := Ψ.toLinear.comp Φ.toLinear
  map_trace ρ := by simp [Ψ.map_trace, Φ.map_trace]
  map_posSemidef hρ := Ψ.map_posSemidef (Φ.map_posSemidef hρ)
  map_cp k N hN := by
    have hcomp : blockLift (Ψ.toLinear.comp Φ.toLinear) N =
        blockLift Ψ.toLinear (blockLift Φ.toLinear N) := by ext ⟨a, i⟩ ⟨b, j⟩; rfl
    rw [hcomp]; exact Ψ.map_cp k (Φ.map_cp k hN)

/-- Every unitary matrix `U` defines a `CPTPMap` via `ρ ↦ U ρ Uᴴ`. -/
def CPTPMap.ofUnitary {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U : Matrix.unitaryGroup Q ℂ) : CPTPMap Q :=
  KrausChannel.toCPTP
    { ops := [U.val]
      trace_preserving := by
        have hU : U.valᴴ * U.val = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
        simp [hU] }

/-- Action of `CPTPMap.ofUnitary U` on a pure density state `|v⟩⟨v|` yields `|U v⟩⟨U v|`. -/
@[simp]
theorem CPTPMap.ofUnitary_pure {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U : Matrix.unitaryGroup Q ℂ) (v : Q → ℂ) (hv : vecNormSq v = 1) :
    ((CPTPMap.ofUnitary U).applyState (pureDensity v hv)).mat = pureMat (U.val *ᵥ v) := by
  change krausSum [U.val] (pureMat v) = pureMat (U.val *ᵥ v)
  simp only [krausSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ext i j
  calc (U.val * pureMat v * U.valᴴ) i j
      = ∑ s : Q, (∑ r : Q, U.val i r * (v r * star (v s))) * star (U.val j s) := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pureMat]
    _ = ∑ s : Q, ∑ r : Q, (U.val i r * v r) * (star (v s) * star (U.val j s)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
    _ = (∑ r : Q, U.val i r * v r) * (∑ s : Q, star (v s) * star (U.val j s)) := by
          rw [Finset.sum_comm]
          exact (Finset.sum_mul_sum _ _ _ _).symm
    _ = pureMat (U.val *ᵥ v) i j := by
          simp [pureMat, Matrix.mulVec, dotProduct, star_sum, star_mul]

/-- Rank-one matrix unit `E_{j, i} = |j⟩⟨i|` scaled by a complex scalar `c`. -/
def scaledUnit {Q : Type*} [DecidableEq Q] (j i : Q) (c : ℂ) : Matrix Q Q ℂ :=
  Matrix.of fun a b => if a = j ∧ b = i then c else 0

/-- Embeds any row-stochastic transition matrix `P` into a `KrausChannel` acting on diagonal
density matrices as classical Markov transition `ρ ↦ diag (vecMatMul (diag ρ) P)`. -/
noncomputable def KrausChannel.ofStochastic {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Q → Q → ℝ) (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j : Q, P i j = 1) :
    KrausChannel Q where
  ops := (Finset.univ : Finset (Q × Q)).toList.map fun p =>
    scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ)
  trace_preserving := by
    have hlist : ∀ (l : List (Q × Q)),
        (l.map fun p =>
          (scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ))ᴴ *
            scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ)).sum =
        (l.map fun p => scaledUnit p.1 p.1 (P p.1 p.2 : ℂ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          congr 1
          ext a c
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, scaledUnit, Matrix.of_apply]
          have hsq : ∀ b : Q,
              star (if b = p.2 ∧ a = p.1 then (Real.sqrt (P p.1 p.2) : ℂ) else 0) *
              (if b = p.2 ∧ c = p.1 then (Real.sqrt (P p.1 p.2) : ℂ) else 0) =
              if b = p.2 then if a = p.1 ∧ c = p.1 then (P p.1 p.2 : ℂ) else 0 else 0 := by
            intro b
            by_cases hb : b = p.2 <;> by_cases ha : a = p.1 <;> by_cases hc : c = p.1
            · subst hb ha hc
              simp only [and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg _ _)]
            all_goals simp [hb, ha, hc]
          simp_rw [hsq]; simp
    rw [List.map_map]
    change ((Finset.univ : Finset (Q × Q)).toList.map fun p =>
      (scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ))ᴴ *
        scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ)).sum = 1
    rw [hlist, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change ∑ p : Q × Q, scaledUnit p.1 p.1 (P p.1 p.2 : ℂ) = 1
    ext a c
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, scaledUnit, Matrix.of_apply, Matrix.one_apply]
    by_cases hac : a = c
    · subst hac
      have hterm : ∀ i : Q, (∑ j : Q, if a = i ∧ a = i then (P i j : ℂ) else 0) =
          if i = a then 1 else 0 := by
        intro i; by_cases hi : i = a
        · subst hi; simp only [and_self, ↓reduceIte, ← Complex.ofReal_sum, hrow i, Complex.ofReal_one]
        · simp [Ne.symm hi, hi]
      simp_rw [hterm]; simp
    · rw [show (if a = c then (1 : ℂ) else 0) = 0 from by simp [hac]]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hx : a = x
      · subst hx; simp [Ne.symm hac]
      · simp [hx]

/-- Diagonal action of `KrausChannel.ofStochastic`: maps `diag d` to `diag (fun j => ∑ i, d i * P i j)`. -/
theorem KrausChannel.ofStochastic_diagonal {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Q → Q → ℝ) (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j : Q, P i j = 1)
    (d : Q → ℂ) :
    (KrausChannel.ofStochastic P hnonneg hrow).toCPTP.toLinear (Matrix.diagonal d) =
      Matrix.diagonal (fun j => ∑ i : Q, d i * (P i j : ℂ)) := by
  change krausSum ((KrausChannel.ofStochastic P hnonneg hrow).ops) (Matrix.diagonal d) = _
  unfold krausSum KrausChannel.ofStochastic
  rw [List.map_map]
  change ((Finset.univ : Finset (Q × Q)).toList.map fun p : Q × Q =>
    scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ) * Matrix.diagonal d *
      (scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ))ᴴ).sum = _
  have hsingle : ∀ p : Q × Q,
      scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ) * Matrix.diagonal d *
        (scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ))ᴴ =
      scaledUnit p.2 p.2 (d p.1 * (P p.1 p.2 : ℂ)) := by
    intro ⟨i, j⟩; ext a c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, scaledUnit,
      Matrix.of_apply]
    by_cases ha : a = j <;> by_cases hc : c = j
    · simp only [ha, hc, true_and, ↓reduceIte, Complex.star_def]
      rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr]) (by simp)]
      rw [Finset.sum_eq_single i (fun s _ hs => by simp [hs]) (by simp)]
      simp only [↓reduceIte, Complex.conj_ofReal]
      rw [mul_comm (Real.sqrt (P i j) : ℂ) (d i), mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hnonneg i j)]
    · simp [ha, hc]
    · simp [ha, hc]
    · simp [ha, hc]
  have hlist : ∀ l : List (Q × Q),
      (l.map fun p => scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ) * Matrix.diagonal d *
        (scaledUnit p.2 p.1 (Real.sqrt (P p.1 p.2) : ℂ))ᴴ).sum =
      (l.map fun p => scaledUnit p.2 p.2 (d p.1 * (P p.1 p.2 : ℂ))).sum := by
    intro l; induction l with | nil => simp | cons p l ih => simp [hsingle p, ih]
  rw [hlist, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ p : Q × Q, scaledUnit p.2 p.2 (d p.1 * (P p.1 p.2 : ℂ)) = _
  ext a c
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, scaledUnit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  · rw [show (if a = c then ∑ i : Q, d i * (P i a : ℂ) else 0) = 0 from by simp [hac]]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : a = j
    · subst hj; simp [Ne.symm hac]
    · simp [hj]

/-- Restriction matrix projecting `Fin k × (Q ⊕ R)` onto `Fin k × Q`. -/
def restrictLeft {k : ℕ} {Q R : Type*} [DecidableEq Q] [DecidableEq R] :
    Matrix (Fin k × Q) (Fin k × (Q ⊕ R)) ℂ :=
  Matrix.of fun (a, q) (b, x) => if a = b ∧ x = Sum.inl q then 1 else 0

/-- Restriction matrix projecting `Fin k × (Q ⊕ R)` onto `Fin k × R`. -/
def restrictRight {k : ℕ} {Q R : Type*} [DecidableEq Q] [DecidableEq R] :
    Matrix (Fin k × R) (Fin k × (Q ⊕ R)) ℂ :=
  Matrix.of fun (a, r) (b, x) => if a = b ∧ x = Sum.inr r then 1 else 0

/-- Linear block-extension operator behind `CPTPMap.extendSum`. -/
private def extendSumLinear {Q : Type*} (R : Type*) [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] (Φ : CPTPMap Q) :
    Matrix (Q ⊕ R) (Q ⊕ R) ℂ →ₗ[ℂ] Matrix (Q ⊕ R) (Q ⊕ R) ℂ where
  toFun M := Matrix.fromBlocks (Φ.toLinear M.toBlocks₁₁) 0 0 M.toBlocks₂₂
  map_add' M N := by
    have h1 : (M + N).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ := by ext i j; rfl
    have h2 : (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := by ext i j; rfl
    rw [h1, h2, Φ.toLinear.map_add]
    ext x y; cases x <;> cases y <;> simp
  map_smul' c M := by
    have h1 : (c • M).toBlocks₁₁ = c • M.toBlocks₁₁ := by ext i j; rfl
    have h2 : (c • M).toBlocks₂₂ = c • M.toBlocks₂₂ := by ext i j; rfl
    rw [h1, h2, Φ.toLinear.map_smul]
    ext x y; cases x <;> cases y <;> simp

/-- Extends a `CPTPMap Q` to `CPTPMap (Q ⊕ R)` by projective `{Q, R}` dephasing, applying `Φ`
on the `Q`-block and the identity on the `R`-block. -/
def CPTPMap.extendSum {Q : Type*} (R : Type*) [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] (Φ : CPTPMap Q) : CPTPMap (Q ⊕ R) where
  toLinear := extendSumLinear R Φ
  map_trace M := by
    change (Matrix.fromBlocks (Φ.toLinear M.toBlocks₁₁) 0 0 M.toBlocks₂₂).trace = M.trace
    have h1 : (Matrix.fromBlocks (Φ.toLinear M.toBlocks₁₁) 0 0 M.toBlocks₂₂).trace =
        (Φ.toLinear M.toBlocks₁₁).trace + M.toBlocks₂₂.trace := by
      simp [Matrix.trace, Fintype.sum_sum_type]
    have h2 : M.trace = M.toBlocks₁₁.trace + M.toBlocks₂₂.trace := by
      simp [Matrix.trace, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
    rw [h1, Φ.map_trace, h2]
  map_posSemidef {M} hM := by
    let P1 : Matrix Q (Q ⊕ R) ℂ := Matrix.of fun q x => if x = Sum.inl q then 1 else 0
    let P2 : Matrix R (Q ⊕ R) ℂ := Matrix.of fun r x => if x = Sum.inr r then 1 else 0
    have hQQ : M.toBlocks₁₁ = P1 * M * P1ᴴ := by
      ext q₁ q₂
      simp only [P1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.toBlocks₁₁]
      rw [Finset.sum_eq_single (Sum.inl q₂) (fun x _ hx => by simp [hx]) (by simp)]
      rw [Finset.sum_eq_single (Sum.inl q₁) (fun y _ hy => by simp [hy]) (by simp)]
      simp
    have hRR : M.toBlocks₂₂ = P2 * M * P2ᴴ := by
      ext r₁ r₂
      simp only [P2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.toBlocks₂₂]
      rw [Finset.sum_eq_single (Sum.inr r₂) (fun x _ hx => by simp [hx]) (by simp)]
      rw [Finset.sum_eq_single (Sum.inr r₁) (fun y _ hy => by simp [hy]) (by simp)]
      simp
    have hP1 : M.toBlocks₁₁.PosSemidef := by rw [hQQ]; exact hM.mul_mul_conjTranspose_same P1
    have hP2 : M.toBlocks₂₂.PosSemidef := by rw [hRR]; exact hM.mul_mul_conjTranspose_same P2
    have heq : extendSumLinear R Φ M =
        P1ᴴ * (Φ.toLinear M.toBlocks₁₁) * P1 + P2ᴴ * M.toBlocks₂₂ * P2 := by
      ext x y
      simp only [extendSumLinear, LinearMap.coe_mk, AddHom.coe_mk, P1, P2,
        Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      cases x <;> cases y <;> simp [Matrix.fromBlocks]
    rw [heq]
    exact ((Φ.map_posSemidef hP1).conjTranspose_mul_mul_same P1).add
      (hP2.conjTranspose_mul_mul_same P2)
  map_cp k N hN := by
    let RL : Matrix (Fin k × Q) (Fin k × (Q ⊕ R)) ℂ := restrictLeft
    let RR : Matrix (Fin k × R) (Fin k × (Q ⊕ R)) ℂ := restrictRight
    let NQQ : Matrix (Fin k × Q) (Fin k × Q) ℂ := RL * N * RLᴴ
    let NRR : Matrix (Fin k × R) (Fin k × R) ℂ := RR * N * RRᴴ
    have hL : (blockLift Φ.toLinear NQQ).PosSemidef := Φ.map_cp k (hN.mul_mul_conjTranspose_same RL)
    have hNRR : NRR.PosSemidef := hN.mul_mul_conjTranspose_same RR
    have hNQQ_entry : ∀ a b q₁ q₂, NQQ (a, q₁) (b, q₂) = N (a, Sum.inl q₁) (b, Sum.inl q₂) := by
      intro a b q₁ q₂
      simp only [NQQ, RL, restrictLeft, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (b, Sum.inl q₂) (fun ⟨b', x⟩ _ hx => by
        have h : ¬ (b = b' ∧ x = Sum.inl q₂) := fun ⟨hb, hq⟩ => hx (Prod.ext hb.symm hq)
        simp [h]) (by simp)]
      rw [Finset.sum_eq_single (a, Sum.inl q₁) (fun ⟨a', y⟩ _ hy => by
        have h : ¬ (a = a' ∧ y = Sum.inl q₁) := fun ⟨ha, hq⟩ => hy (Prod.ext ha.symm hq)
        simp [h]) (by simp)]
      simp
    have hNRR_entry : ∀ a b r₁ r₂, NRR (a, r₁) (b, r₂) = N (a, Sum.inr r₁) (b, Sum.inr r₂) := by
      intro a b r₁ r₂
      simp only [NRR, RR, restrictRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (b, Sum.inr r₂) (fun ⟨b', x⟩ _ hx => by
        have h : ¬ (b = b' ∧ x = Sum.inr r₂) := fun ⟨hb, hq⟩ => hx (Prod.ext hb.symm hq)
        simp [h]) (by simp)]
      rw [Finset.sum_eq_single (a, Sum.inr r₁) (fun ⟨a', y⟩ _ hy => by
        have h : ¬ (a = a' ∧ y = Sum.inr r₁) := fun ⟨ha, hq⟩ => hy (Prod.ext ha.symm hq)
        simp [h]) (by simp)]
      simp
    have hLterm : ∀ a b x y, (RLᴴ * blockLift Φ.toLinear NQQ * RL) (a, x) (b, y) =
        match x, y with
        | Sum.inl q₁, Sum.inl q₂ => blockLift Φ.toLinear NQQ (a, q₁) (b, q₂)
        | _, _ => 0 := by
      intro a b x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RL, restrictLeft, Matrix.of_apply]
      rcases x with q₁ | r₁ <;> rcases y with q₂ | r₂
      · rw [Finset.sum_eq_single (b, q₂) (fun ⟨b', q₂'⟩ _ hx => by
          by_cases hb : b' = b <;> by_cases hq : q₂ = q₂' <;> simp_all [Prod.ext_iff]) (by simp)]
        rw [Finset.sum_eq_single (a, q₁) (fun ⟨a', q₁'⟩ _ hy => by
          by_cases ha : a' = a <;> by_cases hq : q₁ = q₁' <;> simp_all [Prod.ext_iff]) (by simp)]
        simp
      · simp
      · simp
      · simp
    have hRterm : ∀ a b x y, (RRᴴ * NRR * RR) (a, x) (b, y) =
        match x, y with
        | Sum.inr r₁, Sum.inr r₂ => NRR (a, r₁) (b, r₂)
        | _, _ => 0 := by
      intro a b x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RR, restrictRight, Matrix.of_apply]
      rcases x with q₁ | r₁ <;> rcases y with q₂ | r₂
      · simp
      · simp
      · simp
      · rw [Finset.sum_eq_single (b, r₂) (fun ⟨b', r₂'⟩ _ hx => by
          by_cases hb : b' = b <;> by_cases hq : r₂ = r₂' <;> simp_all [Prod.ext_iff]) (by simp)]
        rw [Finset.sum_eq_single (a, r₁) (fun ⟨a', r₁'⟩ _ hy => by
          by_cases ha : a' = a <;> by_cases hq : r₁ = r₁' <;> simp_all [Prod.ext_iff]) (by simp)]
        simp
    have hfull : blockLift (extendSumLinear R Φ) N =
        RLᴴ * blockLift Φ.toLinear NQQ * RL + RRᴴ * NRR * RR := by
      ext ⟨a, x⟩ ⟨b, y⟩
      rw [Matrix.add_apply, hLterm, hRterm]
      cases x <;> cases y <;> simp [blockLift, extendSumLinear, Matrix.fromBlocks]
      · exact congrArg (fun M => Φ.toLinear M _ _) (by ext r s; exact (hNQQ_entry a b r s).symm)
      · exact (hNRR_entry a b _ _).symm
    change (blockLift (extendSumLinear R Φ) N).PosSemidef
    rw [hfull]
    exact (hL.conjTranspose_mul_mul_same RL).add (hNRR.conjTranspose_mul_mul_same RR)

/-! ## Section 3: One-Way QFA Semantics & `acceptance_probability` -/

/-- Extended tape alphabet `Σ ∪ {⊢, ⊣}`, where `Sum.inr false` is `⊢` and `Sum.inr true` is `⊣`. -/
abbrev TapeSymbol (α : Type*) := α ⊕ Bool

/-- Wraps an input word `w` between left end-marker `⊢` (`Sum.inr false`) and right end-marker `⊣`
(`Sum.inr true`). -/
def markedWord {α : Type*} (w : List α) : List (TapeSymbol α) :=
  Sum.inr false :: w.map Sum.inl ++ [Sum.inr true]

/-- Evolution dynamics distinguishing the three canonical one-way QFA models. -/
inductive Dynamics (Q α : Type*) [Fintype Q] [DecidableEq Q] where
  -- Measure-Once (`MO-1QFA`): unitary transitions with a single projective measurement after `⊣`.
  | measureOnce (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept : Finset Q)
  -- Measure-Many (`MM-1QFA`): unitary transitions with a `{Q_acc, Q_rej, Q_non}` measurement
  -- after every symbol (`accept` and `reject` disjoint).
  | measureMany (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
      (disjoint : Disjoint accept reject)
  -- General Mixed-State (`Mixed 1QFA`): CPTP superoperator transitions with a final measurement.
  | mixed (step : TapeSymbol α → CPTPMap Q) (accept : Finset Q)

/-- A finite-state one-way quantum finite automaton with initial basis state `init` and model
dynamics `dynamics`. -/
structure OneWayQFA (Q α : Type*) [Fintype Q] [DecidableEq Q] where
  -- Initial classical basis state `q₀`.
  init : Q
  -- Transition and measurement dynamics.
  dynamics : Dynamics Q α

/-- Pure-state unitary evolution `U_{x_k} ... U_{x_1} v` for `MO-1QFA`. -/
def moRun {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) :
    (Q → ℂ) → List (TapeSymbol α) → (Q → ℂ)
  | v, [] => v
  | v, a :: xs => moRun step ((step a).val *ᵥ v) xs

/-- `moRun` on `xs ++ ys` decomposes into two sequential runs. -/
theorem moRun_append {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (v : Q → ℂ) (xs ys : List (TapeSymbol α)) :
    moRun step v (xs ++ ys) = moRun step (moRun step v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- `moRun` preserves squared `ℓ₂` norm. -/
theorem moRun_normSq {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (v : Q → ℂ) (xs : List (TapeSymbol α)) :
    vecNormSq (moRun step v xs) = vecNormSq v := by
  induction xs generalizing v with
  | nil => rfl
  | cons a xs ih => rw [moRun, ih, unitary_mulVec_normSq]

/-- Single step of `MM-1QFA` dynamics updating `(non-halting ket, accepted mass, rejected mass)`. -/
def mmStep {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (cfg : (Q → ℂ) × ℝ × ℝ) (a : TapeSymbol α) : (Q → ℂ) × ℝ × ℝ :=
  let v' := (step a).val *ᵥ cfg.1
  (projVec (accept ∪ reject)ᶜ v', cfg.2.1 + subsetWeight accept v', cfg.2.2 + subsetWeight reject v')

/-- Multi-step `MM-1QFA` execution over a tape word. -/
def mmRun {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q) :
    (Q → ℂ) × ℝ × ℝ → List (TapeSymbol α) → (Q → ℂ) × ℝ × ℝ
  | cfg, [] => cfg
  | cfg, a :: xs => mmRun step accept reject (mmStep step accept reject cfg a) xs

/-- `mmRun` decomposes across list concatenation `xs ++ ys`. -/
theorem mmRun_append {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (cfg : (Q → ℂ) × ℝ × ℝ) (xs ys : List (TapeSymbol α)) :
    mmRun step accept reject cfg (xs ++ ys) =
      mmRun step accept reject (mmRun step accept reject cfg xs) ys := by
  induction xs generalizing cfg with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- Zero non-halting state remains fixed under `mmStep`. -/
@[simp]
theorem mmStep_zero {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (a0 r0 : ℝ) (x : TapeSymbol α) :
    mmStep step accept reject (0, a0, r0) x = (0, a0, r0) := by
  refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_) <;>
    simp [mmStep, Matrix.mulVec_zero, projVec]

/-- Zero non-halting state remains fixed under `mmRun`. -/
@[simp]
theorem mmRun_zero {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (a0 r0 : ℝ) (xs : List (TapeSymbol α)) :
    mmRun step accept reject (0, a0, r0) xs = (0, a0, r0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mmRun, mmStep_zero, ih]

/-- Total probability conservation invariant `‖ψ‖² + p_acc + p_rej` along `mmRun`. -/
theorem mmRun_invariant {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) {accept reject : Finset Q}
    (hdisj : Disjoint accept reject) (cfg : (Q → ℂ) × ℝ × ℝ) (xs : List (TapeSymbol α)) :
    let out := mmRun step accept reject cfg xs
    vecNormSq out.1 + out.2.1 + out.2.2 = vecNormSq cfg.1 + cfg.2.1 + cfg.2.2 ∧
      cfg.2.1 ≤ out.2.1 ∧ cfg.2.2 ≤ out.2.2 := by
  induction xs generalizing cfg with
  | nil => exact ⟨rfl, le_rfl, le_rfl⟩
  | cons a xs ih =>
      have hstep : vecNormSq (mmStep step accept reject cfg a).1 +
          (mmStep step accept reject cfg a).2.1 + (mmStep step accept reject cfg a).2.2 =
          vecNormSq cfg.1 + cfg.2.1 + cfg.2.2 := by
        dsimp [mmStep]
        rw [vecNormSq_projVec]
        have hpart : subsetWeight (accept ∪ reject)ᶜ ((step a).val *ᵥ cfg.1) +
            (subsetWeight accept ((step a).val *ᵥ cfg.1) +
             subsetWeight reject ((step a).val *ᵥ cfg.1)) =
            vecNormSq ((step a).val *ᵥ cfg.1) := by
          rw [← subsetWeight_union_disjoint hdisj, add_comm, subsetWeight_add_compl]
        rw [unitary_mulVec_normSq] at hpart
        linarith
      have hacc : cfg.2.1 ≤ (mmStep step accept reject cfg a).2.1 := by
        dsimp [mmStep]; linarith [subsetWeight_nonneg accept ((step a).val *ᵥ cfg.1)]
      have hrej : cfg.2.2 ≤ (mmStep step accept reject cfg a).2.2 := by
        dsimp [mmStep]; linarith [subsetWeight_nonneg reject ((step a).val *ᵥ cfg.1)]
      obtain ⟨hsum, ha, hr⟩ := ih (mmStep step accept reject cfg a)
      exact ⟨hsum.trans hstep, hacc.trans ha, hrej.trans hr⟩

/-- `mmRun` shifts accumulated acceptance and rejection probabilities additively. -/
theorem mmRun_shift_acc {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (v : Q → ℂ) (a0 r0 : ℝ) (xs : List (TapeSymbol α)) :
    mmRun step accept reject (v, a0, r0) xs =
      let res := mmRun step accept reject (v, 0, 0) xs
      (res.1, a0 + res.2.1, r0 + res.2.2) := by
  induction xs generalizing v a0 r0 with
  | nil => simp [mmRun]
  | cons a xs ih =>
      dsimp only [mmRun, mmStep]
      rw [ih (projVec (accept ∪ reject)ᶜ ((step a).val *ᵥ v))
          (a0 + subsetWeight accept ((step a).val *ᵥ v))
          (r0 + subsetWeight reject ((step a).val *ᵥ v)),
        ih (projVec (accept ∪ reject)ᶜ ((step a).val *ᵥ v))
          (0 + subsetWeight accept ((step a).val *ᵥ v))
          (0 + subsetWeight reject ((step a).val *ᵥ v))]
      ext <;> simp <;> ring

/-- Multi-step density-matrix evolution under CPTP maps. -/
def mixedRun {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → CPTPMap Q) :
    DensityState Q → List (TapeSymbol α) → DensityState Q
  | ρ, [] => ρ
  | ρ, a :: xs => mixedRun step ((step a).applyState ρ) xs

/-- `mixedRun` decomposes across word concatenation. -/
theorem mixedRun_append {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → CPTPMap Q) (ρ : DensityState Q) (xs ys : List (TapeSymbol α)) :
    mixedRun step ρ (xs ++ ys) = mixedRun step (mixedRun step ρ xs) ys := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- Final `MM-1QFA` acceptance probability on word `w` (any surviving non-halting amplitude
after `⊣` implicitly rejects). -/
def measureManyWeight {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (init : Q) (w : List α) : ℝ :=
  (mmRun step accept reject (basisKet init, 0, 0) (markedWord w)).2.1

/-- Total acceptance probability of a `OneWayQFA` on input word `w`. -/
def OneWayQFA.acceptanceWeight {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (w : List α) : ℝ :=
  match M.dynamics with
  | .measureOnce step accept => subsetWeight accept (moRun step (basisKet M.init) (markedWord w))
  | .measureMany step accept reject _ => measureManyWeight step accept reject M.init w
  | .mixed step accept =>
      (mixedRun step (pureDensity (basisKet M.init) (basisKet_normSq M.init))
        (markedWord w)).subsetTrace accept

/-- Every `OneWayQFA` acceptance weight is nonnegative. -/
theorem OneWayQFA.acceptanceWeight_nonneg {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (w : List α) : 0 ≤ M.acceptanceWeight w := by
  cases h : M.dynamics with
  | measureOnce step accept =>
      simp only [OneWayQFA.acceptanceWeight, h]; exact subsetWeight_nonneg accept _
  | measureMany step accept reject hdisj =>
      simp only [OneWayQFA.acceptanceWeight, h, measureManyWeight]
      exact (mmRun_invariant step hdisj (basisKet M.init, 0, 0) (markedWord w)).2.1
  | mixed step accept =>
      simp only [OneWayQFA.acceptanceWeight, h]; exact DensityState.subsetTrace_nonneg _ accept

/-- Every `OneWayQFA` acceptance weight is at most `1`. -/
theorem OneWayQFA.acceptanceWeight_le_one {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (w : List α) : M.acceptanceWeight w ≤ 1 := by
  cases h : M.dynamics with
  | measureOnce step accept =>
      simp only [OneWayQFA.acceptanceWeight, h]
      calc subsetWeight accept (moRun step (basisKet M.init) (markedWord w))
          ≤ vecNormSq (moRun step (basisKet M.init) (markedWord w)) :=
            subsetWeight_le_vecNormSq _ _
        _ = vecNormSq (basisKet M.init) := moRun_normSq _ _ _
        _ = 1 := basisKet_normSq M.init
  | measureMany step accept reject hdisj =>
      simp only [OneWayQFA.acceptanceWeight, h, measureManyWeight]
      rcases mmRun_invariant step hdisj (basisKet M.init, 0, 0) (markedWord w) with
        ⟨hsum, ha, hr⟩
      have h1 : 0 ≤ vecNormSq (mmRun step accept reject (basisKet M.init, 0, 0) (markedWord w)).1 :=
        vecNormSq_nonneg _
      rw [basisKet_normSq] at hsum
      linarith
  | mixed step accept =>
      simp only [OneWayQFA.acceptanceWeight, h]; exact DensityState.subsetTrace_le_one _ accept

/-- Bounded-error language recognition with two-sided error margin `ε < 1 / 2`. -/
def OneWayQFA.RecognizesWithBoundedError {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (L : Set (List α)) : Prop :=
  ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w, w ∈ L → 1 - ε ≤ M.acceptanceWeight w) ∧
    (∀ w, w ∉ L → M.acceptanceWeight w ≤ ε)

/-- Cut-point language `{w | λ < M.acceptanceWeight w}` induced by threshold `λ`. -/
def OneWayQFA.cutPointLang {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (lam : ℝ) : Set (List α) :=
  { w | lam < M.acceptanceWeight w }

/-- Predicate asserting that `λ` is `δ`-isolated for `M`: every word keeps distance `≥ δ > 0`
from `λ`. -/
def OneWayQFA.IsIsolatedCutPoint {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (lam δ : ℝ) : Prop :=
  0 < δ ∧ ∀ w : List α, δ ≤ |M.acceptanceWeight w - lam|

/-- Exact acceptance probability assignment `List α → Prob` witnessing bounded-error
recognition for `OneWayQFA` across all three models (`OneWayQuantumFiniteAutomataWanted`). -/
def acceptance_probability {Q α : Type*} [Fintype Q] [DecidableEq Q] (M : OneWayQFA Q α) :
    { f : List α → Prob //
      (∀ w, (f w : ℝ) = M.acceptanceWeight w) ∧
      (∀ L : Set (List α), M.RecognizesWithBoundedError L ↔
        ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
          (∀ w, w ∈ L → 1 - ε ≤ (f w : ℝ)) ∧
          (∀ w, w ∉ L → (f w : ℝ) ≤ ε)) } :=
  ⟨fun w => ⟨M.acceptanceWeight w, M.acceptanceWeight_nonneg w, M.acceptanceWeight_le_one w⟩,
    ⟨fun _ => rfl, fun _ => Iff.rfl⟩⟩

/-- Predicate identifying Measure-Once (`MO-1QFA`) dynamics. -/
def OneWayQFA.IsMeasureOnce {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) : Prop :=
  ∃ step accept, M.dynamics = .measureOnce step accept

/-- Predicate identifying Measure-Many (`MM-1QFA`) dynamics. -/
def OneWayQFA.IsMeasureMany {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) : Prop :=
  ∃ step accept reject hdisj, M.dynamics = .measureMany step accept reject hdisj

/-- Predicate identifying General Mixed-State (`Mixed 1QFA`) dynamics. -/
def OneWayQFA.IsMixed {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) : Prop :=
  ∃ step accept, M.dynamics = .mixed step accept

/-- Bounded-error language class `MO-1QFA`. -/
def InMO1QFA {α : Type*} (L : Set (List α)) : Prop :=
  ∃ (n : ℕ) (M : OneWayQFA (Fin n) α), M.IsMeasureOnce ∧ M.RecognizesWithBoundedError L

/-- Bounded-error language class `MM-1QFA`. -/
def InMM1QFA {α : Type*} (L : Set (List α)) : Prop :=
  ∃ (n : ℕ) (M : OneWayQFA (Fin n) α), M.IsMeasureMany ∧ M.RecognizesWithBoundedError L

/-- Bounded-error language class `Mixed 1QFA`. -/
def InMixed1QFA {α : Type*} (L : Set (List α)) : Prop :=
  ∃ (n : ℕ) (M : OneWayQFA (Fin n) α), M.IsMixed ∧ M.RecognizesWithBoundedError L

/-- Helper conjugating a unitary matrix by an equivalence `e : Q ≃ Q'`. -/
noncomputable def reindexUnitary {Q Q' : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (U : Matrix.unitaryGroup Q ℂ) :
    Matrix.unitaryGroup Q' ℂ where
  val := Matrix.reindex e e U.val
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have hU := Matrix.mem_unitaryGroup_iff'.mp U.prop
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun k => star (U.val k (e.symm i)) * U.val k (e.symm j))]
    have hentry := congrArg (fun M => M (e.symm i) (e.symm j)) hU
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
    simpa [e.symm.injective.eq_iff] using hentry

/-- Linear reindexing operator behind `reindexCPTP`. -/
private def reindexLinear {Q Q' : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (Φ : CPTPMap Q) :
    Matrix Q' Q' ℂ →ₗ[ℂ] Matrix Q' Q' ℂ where
  toFun M := Matrix.reindex e e (Φ.toLinear (Matrix.reindex e.symm e.symm M))
  map_add' M N := by simp [Matrix.reindex, Matrix.submatrix_add, Φ.toLinear.map_add]
  map_smul' c M := by simp [Matrix.reindex, Matrix.submatrix_smul, Φ.toLinear.map_smul]

/-- Helper transporting a `CPTPMap` along an equivalence `e : Q ≃ Q'`. -/
noncomputable def reindexCPTP {Q Q' : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (Φ : CPTPMap Q) : CPTPMap Q' where
  toLinear := reindexLinear e Φ
  map_trace M := by
    change (∑ x : Q', Φ.toLinear (M.submatrix e e) (e.symm x) (e.symm x)) = ∑ x : Q', M x x
    let f : Q → ℂ := fun q => Φ.toLinear (M.submatrix e e) q q
    have hf : (∑ x : Q', f (e.symm x)) = ∑ q : Q, f q := Equiv.sum_comp e.symm f
    have htr := Φ.map_trace (M.submatrix e e)
    change (∑ q : Q, f q) = ∑ q : Q, M (e q) (e q) at htr
    rw [show (∑ x : Q', Φ.toLinear (M.submatrix e e) (e.symm x) (e.symm x)) =
      ∑ x : Q', f (e.symm x) from rfl, hf, htr, Equiv.sum_comp e (fun x => M x x)]
  map_posSemidef {M} hM := by
    let P1 : Matrix Q Q' ℂ := Matrix.of fun q q' => if e q = q' then 1 else 0
    have hM' : Matrix.reindex e.symm e.symm M = P1 * M * P1ᴴ := by
      ext q₁ q₂
      simp only [P1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rw [Finset.sum_eq_single (e q₂) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      rw [Finset.sum_eq_single (e q₁) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
    have hpos : (Matrix.reindex e.symm e.symm M).PosSemidef := by
      rw [hM']; exact hM.mul_mul_conjTranspose_same P1
    have hL := Φ.map_posSemidef hpos
    have hback : reindexLinear e Φ M = P1ᴴ * Φ.toLinear (Matrix.reindex e.symm e.symm M) * P1 := by
      ext q₁' q₂'
      simp only [reindexLinear, LinearMap.coe_mk, AddHom.coe_mk, P1, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Finset.sum_eq_single (e.symm q₂') (fun x _ hx => by
        simp [show ¬ (e x = q₂') from fun hq => hx (by rw [← hq, Equiv.symm_apply_apply])]) (by simp)]
      rw [Finset.sum_eq_single (e.symm q₁') (fun y _ hy => by
        simp [show ¬ (e y = q₁') from fun hq => hy (by rw [← hq, Equiv.symm_apply_apply])]) (by simp)]
      simp
    rw [hback]; exact hL.conjTranspose_mul_mul_same P1
  map_cp k N hN := by
    let P1 : Matrix (Fin k × Q) (Fin k × Q') ℂ :=
      Matrix.of fun (i, q) (j, q') => if i = j ∧ e q = q' then 1 else 0
    let N' : Matrix (Fin k × Q) (Fin k × Q) ℂ := P1 * N * P1ᴴ
    have hL := Φ.map_cp k (hN.mul_mul_conjTranspose_same P1)
    have hN'_eq : ∀ i j q₁ q₂, N' (i, q₁) (j, q₂) = N (i, e q₁) (j, e q₂) := by
      intro i j q₁ q₂
      simp only [N', P1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (j, e q₂) (fun ⟨b', q₂'⟩ _ hx => by
        have h : ¬ (j = b' ∧ e q₂ = q₂') := fun ⟨hb, hq⟩ => hx (Prod.ext hb.symm hq.symm)
        simp [h]) (by simp)]
      rw [Finset.sum_eq_single (i, e q₁) (fun ⟨a', q₁'⟩ _ hy => by
        have h : ¬ (i = a' ∧ e q₁ = q₁') := fun ⟨ha, hq⟩ => hy (Prod.ext ha.symm hq.symm)
        simp [h]) (by simp)]
      simp
    have hlift : blockLift (reindexLinear e Φ) N = P1ᴴ * blockLift Φ.toLinear N' * P1 := by
      ext ⟨i, q₁'⟩ ⟨j, q₂'⟩
      simp only [blockLift, reindexLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.mul_apply, Matrix.conjTranspose_apply, P1]
      have hblk : Matrix.reindex e.symm e.symm (Matrix.of fun r' s' => N (i, r') (j, s')) =
          Matrix.of fun r s => N' (i, r) (j, s) := by ext r s; simp [hN'_eq]
      simp only [Matrix.reindex_apply, Equiv.symm_symm] at hblk
      rw [hblk]
      rw [Finset.sum_eq_single (j, e.symm q₂') (fun ⟨b', q₂⟩ _ hx => by
        have h : ¬ (b' = j ∧ e q₂ = q₂') := fun ⟨hb, hq⟩ =>
          hx (Prod.ext hb (by rw [← hq, Equiv.symm_apply_apply]))
        simp [h]) (by simp)]
      rw [Finset.sum_eq_single (i, e.symm q₁') (fun ⟨a', q₁⟩ _ hy => by
        have h : ¬ (a' = i ∧ e q₁ = q₁') := fun ⟨ha, hq⟩ =>
          hy (Prod.ext ha (by rw [← hq, Equiv.symm_apply_apply]))
        simp [h]) (by simp)]
      simp
    change (blockLift (reindexLinear e Φ) N).PosSemidef
    rw [hlift]; exact hL.conjTranspose_mul_mul_same P1

/-- Reindexes a `Dynamics` specification along an equivalence `Q ≃ Q'`. -/
noncomputable def reindexDynamics {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') : Dynamics Q α → Dynamics Q' α
  | .measureOnce step accept =>
      .measureOnce (fun a => reindexUnitary e (step a)) (accept.map e.toEmbedding)
  | .measureMany step accept reject hdisj =>
      .measureMany (fun a => reindexUnitary e (step a))
        (accept.map e.toEmbedding) (reject.map e.toEmbedding)
        (Finset.disjoint_map e.toEmbedding |>.mpr hdisj)
  | .mixed step accept =>
      .mixed (fun a => reindexCPTP e (step a)) (accept.map e.toEmbedding)

/-- Reindexes a `OneWayQFA Q α` into `OneWayQFA Q' α` along an equivalence `Q ≃ Q'`. -/
noncomputable def reindexOneWayQFA {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (M : OneWayQFA Q α) : OneWayQFA Q' α where
  init := e M.init
  dynamics := reindexDynamics e M.dynamics

/-- Reindexing preserves `IsMeasureOnce`. -/
theorem reindexOneWayQFA_isMeasureOnce {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (M : OneWayQFA Q α)
    (h : M.IsMeasureOnce) : (reindexOneWayQFA e M).IsMeasureOnce := by
  rcases h with ⟨s, a, hd⟩
  exact ⟨_, _, by dsimp [reindexOneWayQFA]; rw [hd]; rfl⟩

/-- Reindexing preserves `IsMeasureMany`. -/
theorem reindexOneWayQFA_isMeasureMany {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (M : OneWayQFA Q α)
    (h : M.IsMeasureMany) : (reindexOneWayQFA e M).IsMeasureMany := by
  rcases h with ⟨s, a, r, d, hd⟩
  exact ⟨_, _, _, _, by dsimp [reindexOneWayQFA]; rw [hd]; rfl⟩

/-- Reindexing preserves `IsMixed`. -/
theorem reindexOneWayQFA_isMixed {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (M : OneWayQFA Q α)
    (h : M.IsMixed) : (reindexOneWayQFA e M).IsMixed := by
  rcases h with ⟨s, a, hd⟩
  exact ⟨_, _, by dsimp [reindexOneWayQFA]; rw [hd]; rfl⟩

/-- Reindexing preserves exact acceptance probability on every word. -/
theorem reindexOneWayQFA_acceptanceWeight {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') (M : OneWayQFA Q α) (w : List α) :
    (reindexOneWayQFA e M).acceptanceWeight w = M.acceptanceWeight w := by
  cases h : M.dynamics with
  | measureOnce step accept =>
      simp only [OneWayQFA.acceptanceWeight, reindexOneWayQFA, h, reindexDynamics]
      have hrun : ∀ (v : Q → ℂ) (xs : List (TapeSymbol α)),
          moRun (fun a => reindexUnitary e (step a)) (v ∘ e.symm) xs =
            (moRun step v xs) ∘ e.symm := by
        intro v xs
        induction xs generalizing v with
        | nil => rfl
        | cons a xs ih =>
            dsimp only [moRun]
            have hmv : (reindexUnitary e (step a)).val *ᵥ (v ∘ e.symm) = ((step a).val *ᵥ v) ∘ e.symm := by
              ext q'
              simp only [reindexUnitary, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
                Matrix.submatrix_apply, Function.comp_apply]
              rw [Equiv.sum_comp e.symm (fun k => (step a).val (e.symm q') k * v k)]
            rw [hmv]; exact ih _
      have hb : (basisKet (e M.init) : Q' → ℂ) = basisKet M.init ∘ e.symm := by
        ext q'; by_cases hq : q' = e M.init <;> simp [basisKet, hq, Equiv.symm_apply_eq]
      rw [hb, hrun]
      simp [subsetWeight, Finset.sum_map]
  | measureMany step accept reject hdisj =>
      simp only [OneWayQFA.acceptanceWeight, reindexOneWayQFA, h, reindexDynamics, measureManyWeight]
      let acc' := accept.map e.toEmbedding
      let rej' := reject.map e.toEmbedding
      have hrun : ∀ (v : Q → ℂ) (a0 r0 : ℝ) (xs : List (TapeSymbol α)),
          mmRun (fun a => reindexUnitary e (step a)) acc' rej' (v ∘ e.symm, a0, r0) xs =
            let out := mmRun step accept reject (v, a0, r0) xs
            (out.1 ∘ e.symm, out.2.1, out.2.2) := by
        intro v a0 r0 xs
        induction xs generalizing v a0 r0 with
        | nil => rfl
        | cons a xs ih =>
            dsimp only [mmRun, mmStep]
            have hmv : (reindexUnitary e (step a)).val *ᵥ (v ∘ e.symm) = ((step a).val *ᵥ v) ∘ e.symm := by
              ext q'
              simp only [reindexUnitary, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
                Matrix.submatrix_apply, Function.comp_apply]
              rw [Equiv.sum_comp e.symm (fun k => (step a).val (e.symm q') k * v k)]
            have hproj : projVec (acc' ∪ rej')ᶜ (((step a).val *ᵥ v) ∘ e.symm) =
                (projVec (accept ∪ reject)ᶜ ((step a).val *ᵥ v)) ∘ e.symm := by
              ext q'; simp [acc', rej', projVec]
            have hw1 : subsetWeight acc' (((step a).val *ᵥ v) ∘ e.symm) =
                subsetWeight accept ((step a).val *ᵥ v) := by
              simp [acc', subsetWeight, Finset.sum_map]
            have hw2 : subsetWeight rej' (((step a).val *ᵥ v) ∘ e.symm) =
                subsetWeight reject ((step a).val *ᵥ v) := by
              simp [rej', subsetWeight, Finset.sum_map]
            rw [hmv, hproj, hw1, hw2]; exact ih _ _ _
      have hb : (basisKet (e M.init) : Q' → ℂ) = basisKet M.init ∘ e.symm := by
        ext q'; by_cases hq : q' = e M.init <;> simp [basisKet, hq, Equiv.symm_apply_eq]
      rw [hb]
      exact congrArg (fun x => x.2.1) (hrun (basisKet M.init) 0 0 (markedWord w))
  | mixed step accept =>
      simp only [OneWayQFA.acceptanceWeight, reindexOneWayQFA, h, reindexDynamics]
      have hrun : ∀ (ρ : DensityState Q) (ρ' : DensityState Q')
          (hρ : ρ'.mat = Matrix.reindex e e ρ.mat) (xs : List (TapeSymbol α)),
          (mixedRun (fun a => reindexCPTP e (step a)) ρ' xs).mat =
            Matrix.reindex e e (mixedRun step ρ xs).mat := by
        intro ρ ρ' hρ xs
        induction xs generalizing ρ ρ' with
        | nil => exact hρ
        | cons a xs ih =>
            apply ih ((step a).applyState ρ) _ _
            change Matrix.reindex e e ((step a).toLinear (Matrix.reindex e.symm e.symm ρ'.mat)) =
              Matrix.reindex e e ((step a).toLinear ρ.mat)
            rw [hρ]; congr 2; ext q₁ q₂; simp
      have hb : (pureDensity (basisKet (e M.init)) (basisKet_normSq (e M.init))).mat =
          Matrix.reindex e e (pureDensity (basisKet M.init) (basisKet_normSq M.init)).mat := by
        ext q₁' q₂'
        by_cases h1 : q₁' = e M.init <;> by_cases h2 : q₂' = e M.init <;>
          simp [pureDensity, pureMat, basisKet, h1, h2, Equiv.symm_apply_eq]
      have hm := hrun _ _ hb (markedWord w)
      unfold DensityState.subsetTrace
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq := congrArg (fun M => (M (e q) (e q)).re) hm
      simpa using hq

/-- `InMO1QFA` witness lifted from any finite state type. -/
theorem inMO1QFA_of_fintype {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (hmo : M.IsMeasureOnce) {L : Set (List α)}
    (hrec : M.RecognizesWithBoundedError L) : InMO1QFA L := by
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, reindexOneWayQFA e M, reindexOneWayQFA_isMeasureOnce e M hmo, ?_⟩
  rcases hrec with ⟨ε, h0, h1, hL, hLc⟩
  exact ⟨ε, h0, h1, fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hL w hw,
    fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hLc w hw⟩

/-- `InMM1QFA` witness lifted from any finite state type. -/
theorem inMM1QFA_of_fintype {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (hmm : M.IsMeasureMany) {L : Set (List α)}
    (hrec : M.RecognizesWithBoundedError L) : InMM1QFA L := by
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, reindexOneWayQFA e M, reindexOneWayQFA_isMeasureMany e M hmm, ?_⟩
  rcases hrec with ⟨ε, h0, h1, hL, hLc⟩
  exact ⟨ε, h0, h1, fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hL w hw,
    fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hLc w hw⟩

/-- `InMixed1QFA` witness lifted from any finite state type. -/
theorem inMixed1QFA_of_fintype {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (hmix : M.IsMixed) {L : Set (List α)}
    (hrec : M.RecognizesWithBoundedError L) : InMixed1QFA L := by
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, reindexOneWayQFA e M, reindexOneWayQFA_isMixed e M hmix, ?_⟩
  rcases hrec with ⟨ε, h0, h1, hL, hLc⟩
  exact ⟨ε, h0, h1, fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hL w hw,
    fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hLc w hw⟩

/-! ## Section 4: Isolated Cut-Point Shift and Model Embeddings -/

/-- Block-diagonal unitary matrix `diag(U, V)` on `Q ⊕ R`. -/
def blockDiagUnitary {Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (U : Matrix.unitaryGroup Q ℂ) (V : Matrix.unitaryGroup R ℂ) :
    Matrix.unitaryGroup (Q ⊕ R) ℂ where
  val := Matrix.fromBlocks U.val 0 0 V.val
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    have hU := Matrix.mem_unitaryGroup_iff'.mp U.prop
    have hV := Matrix.mem_unitaryGroup_iff'.mp V.prop
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
    · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix Q Q ℂ => M i j) hU
    · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix R R ℂ => M i j) hV

/-- Multiplication of `blockDiagUnitary U V` against a block-split vector. -/
theorem blockDiagUnitary_mulVec {Q R : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] (U : Matrix.unitaryGroup Q ℂ) (V : Matrix.unitaryGroup R ℂ)
    (v₁ : Q → ℂ) (v₂ : R → ℂ) :
    (blockDiagUnitary U V).val *ᵥ Sum.elim v₁ v₂ = Sum.elim (U.val *ᵥ v₁) (V.val *ᵥ v₂) := by
  ext x
  cases x <;>
    simp [blockDiagUnitary, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Elementary two-state Givens rotation unitary on `R` mixing distinct coordinates `(x₀, x₁)`
by `|x₀⟩ ↦ √θ |x₀⟩ + √(1 - θ) |x₁⟩` and `|x₁⟩ ↦ √(1 - θ) |x₀⟩ - √θ |x₁⟩`. -/
noncomputable def givensPair {R : Type*} [Fintype R] [DecidableEq R] (x₀ x₁ : R) (hne : x₀ ≠ x₁)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Matrix.unitaryGroup R ℂ where
  val := Matrix.of fun i j =>
    if j = x₀ then (if i = x₀ then (Real.sqrt θ : ℂ) else if i = x₁ then (Real.sqrt (1 - θ) : ℂ) else 0)
    else if j = x₁ then (if i = x₀ then (Real.sqrt (1 - θ) : ℂ) else if i = x₁ then -(Real.sqrt θ : ℂ) else 0)
    else if i = j then 1 else 0
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hsθ : (Real.sqrt θ : ℂ) * (Real.sqrt θ : ℂ) = (θ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    have hs1 : (Real.sqrt (1 - θ) : ℂ) * (Real.sqrt (1 - θ) : ℂ) = ((1 - θ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∀ f : R → ℂ, (∑ k : R, f k) =
        f x₀ + f x₁ + ∑ k ∈ (Finset.univ \ {x₀, x₁}), f k := by
      intro f
      have hd : Disjoint ({x₀, x₁} : Finset R) (Finset.univ \ {x₀, x₁}) := disjoint_sdiff_self_right
      calc ∑ k : R, f k
          = ∑ k ∈ {x₀, x₁} ∪ (Finset.univ \ {x₀, x₁}), f k := by
              rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        _ = f x₀ + f x₁ + ∑ k ∈ Finset.univ \ {x₀, x₁}, f k := by
              rw [Finset.sum_union hd, Finset.sum_pair hne]
    rw [hsum]
    have hz_of : ∀ {a b : R → ℂ}, (∀ k ∈ Finset.univ \ {x₀, x₁}, a k = 0 ∨ b k = 0) →
        (∑ k ∈ Finset.univ \ {x₀, x₁}, a k * b k) = 0 := fun h =>
      Finset.sum_eq_zero fun k hk => by rcases h k hk with h0 | h0 <;> simp [h0]
    have hnot : ∀ k ∈ Finset.univ \ {x₀, x₁}, k ≠ x₀ ∧ k ≠ x₁ := fun k hk => by
      simpa using (Finset.mem_sdiff.mp hk).2
    by_cases hi0 : i = x₀ <;> by_cases hi1 : i = x₁ <;>
    by_cases hj0 : j = x₀ <;> by_cases hj1 : j = x₁
    all_goals try exact absurd (hi0.symm.trans hi1) hne
    all_goals try exact absurd (hj0.symm.trans hj1) hne
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inl (by simp [hi0, (hnot k hk).1, (hnot k hk).2])
      simp only [hi0, hj0, hne.symm, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [hsθ, hs1]; push_cast; ring
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inl (by simp [hi0, (hnot k hk).1, (hnot k hk).2])
      simp [hi0, hj1, hne, hne.symm, Complex.conj_ofReal]; ring
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inl (by simp [hi0, (hnot k hk).1, (hnot k hk).2])
      simp [hi0, hj0, hj1, Ne.symm hj0, Ne.symm hj1, hne.symm]
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inl (by simp [hi1, (hnot k hk).1, (hnot k hk).2])
      simp [hi1, hj0, hne.symm, Complex.conj_ofReal]; ring
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inl (by simp [hi1, (hnot k hk).1, (hnot k hk).2])
      simp only [hi1, hj1, hne.symm, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal,
        neg_mul, mul_neg, neg_neg]
      rw [hs1, hsθ]; push_cast; ring
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inl (by simp [hi1, (hnot k hk).1, (hnot k hk).2])
      simp [hi1, hj0, hj1, Ne.symm hj0, Ne.symm hj1, hne.symm]
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inr (by simp [hj0, (hnot k hk).1, (hnot k hk).2])
      simp [hi0, hi1, hj0, Ne.symm hi0, Ne.symm hi1, hne.symm]
    · rw [hz_of fun k hk => ?_]; swap; exact Or.inr (by simp [hj1, (hnot k hk).1, (hnot k hk).2])
      simp [hi0, hi1, hj1, Ne.symm hi0, Ne.symm hi1, hne.symm]
    · have him : i ∈ Finset.univ \ {x₀, x₁} := by simp [hi0, hi1]
      simp only [hi0, hi1, hj0, hj1, Ne.symm hi0, Ne.symm hi1, Ne.symm hj0, Ne.symm hj1, ↓reduceIte]
      have hterm : ∀ k ∈ Finset.univ \ {x₀, x₁},
          star (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0) =
          if k = i then (if i = j then 1 else 0) else 0 := fun k _ => by
        by_cases hki : k = i <;> by_cases hij : i = j <;> simp [hki, hij]
      rw [Finset.sum_congr rfl hterm]
      simp [him]

/-- Unitary operator on `Q ⊕ Fin 2` preparing `√θ |inl q₀⟩ + √(1 - θ) |inr 1⟩` from `|inr 0⟩`. -/
noncomputable def cutPointMixer {Q : Type*} [Fintype Q] [DecidableEq Q]
    (q0 : Q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Matrix.unitaryGroup (Q ⊕ Fin 2) ℂ :=
  permUnitary (Equiv.swap (Sum.inl q0) (Sum.inr (0 : Fin 2))) *
    givensPair (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) (by simp) θ h0 h1

/-- Action of `cutPointMixer q0 θ` on `|inr 0⟩`. -/
theorem cutPointMixer_mulVec_inr0 {Q : Type*} [Fintype Q] [DecidableEq Q]
    (q0 : Q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (cutPointMixer q0 θ h0 h1).val *ᵥ basisKet (Sum.inr (0 : Fin 2)) =
      Sum.elim (fun q => if q = q0 then (Real.sqrt θ : ℂ) else 0)
        ![0, (Real.sqrt (1 - θ) : ℂ)] := by
  rw [cutPointMixer, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  have hgiv : (givensPair (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) (by simp) θ h0 h1).val *ᵥ
      basisKet (Sum.inr (0 : Fin 2)) =
      (Real.sqrt θ : ℂ) • basisKet (Sum.inr (0 : Fin 2) : Q ⊕ Fin 2) +
        (Real.sqrt (1 - θ) : ℂ) • basisKet (Sum.inr (1 : Fin 2) : Q ⊕ Fin 2) := by
    ext x
    simp only [givensPair, basisKet, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Sum.inr (0 : Fin 2)) (fun k _ hk => by simp [hk]) (by simp)]
    rcases x with q | f <;> [simp; fin_cases f <;> simp]
  rw [hgiv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    permUnitary_mulVec_basis, permUnitary_mulVec_basis]
  have hs1 : Equiv.swap (Sum.inl q0) (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) =
      Sum.inr (1 : Fin 2) := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [Equiv.swap_apply_right, hs1]
  ext x; rcases x with q | f
  · by_cases h : q = q0 <;> simp [basisKet, h, mul_comm]
  · fin_cases f <;> simp [basisKet]

/-- Constant-`1` or constant-`0` `1`-state `MO-1QFA`. -/
def trivialConstMO1QFA (α : Type*) (b : Bool) : OneWayQFA Unit α where
  init := ()
  dynamics := .measureOnce (fun _ => 1) (if b then {()} else ∅)

/-- Acceptance weight of `trivialConstMO1QFA`. -/
theorem trivialConstMO1QFA_weight {α : Type*} (b : Bool) (w : List α) :
    (trivialConstMO1QFA α b).acceptanceWeight w = if b then 1 else 0 := by
  have hrun : ∀ xs : List (TapeSymbol α),
      moRun (fun (_ : TapeSymbol α) => (1 : Matrix.unitaryGroup Unit ℂ))
        (basisKet ()) xs = basisKet () := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih => simpa [moRun] using ih
  simp only [OneWayQFA.acceptanceWeight, trivialConstMO1QFA, hrun]
  cases b <;> simp [subsetWeight, basisKet]

/-- Constant-`1` or constant-`0` `1`-state `MM-1QFA`. -/
def trivialConstMM1QFA (α : Type*) (b : Bool) : OneWayQFA Unit α where
  init := ()
  dynamics := .measureMany (fun _ => 1)
    (if b then {()} else ∅) (if b then ∅ else {()}) (by cases b <;> simp)

/-- Acceptance weight of `trivialConstMM1QFA`. -/
theorem trivialConstMM1QFA_weight {α : Type*} (b : Bool) (w : List α) :
    (trivialConstMM1QFA α b).acceptanceWeight w = if b then 1 else 0 := by
  simp only [OneWayQFA.acceptanceWeight, trivialConstMM1QFA, measureManyWeight, markedWord,
    List.cons_append]
  cases b
  · have h1 : mmStep (fun (_ : TapeSymbol α) => (1 : Matrix.unitaryGroup Unit ℂ)) ∅ {()}
        (basisKet (), 0, 0) (Sum.inr false) = (0, 0, 1) :=
      Prod.ext (funext fun q => by cases q; simp [mmStep, projVec])
        (Prod.ext (by simp [mmStep, subsetWeight, basisKet])
          (by simp [mmStep, subsetWeight, basisKet]))
    simp only [Bool.false_eq_true, ↓reduceIte, mmRun, h1, mmRun_zero]
  · have h1 : mmStep (fun (_ : TapeSymbol α) => (1 : Matrix.unitaryGroup Unit ℂ)) {()} ∅
        (basisKet (), 0, 0) (Sum.inr false) = (0, 1, 0) :=
      Prod.ext (funext fun q => by cases q; simp [mmStep, projVec])
        (Prod.ext (by simp [mmStep, subsetWeight, basisKet])
          (by simp [mmStep, subsetWeight, basisKet]))
    simp only [↓reduceIte, mmRun, h1, mmRun_zero]

/-- Constant-`1` or constant-`0` `1`-state `Mixed 1QFA`. -/
def trivialConstMixed1QFA (α : Type*) (b : Bool) : OneWayQFA Unit α where
  init := ()
  dynamics := .mixed (fun _ => CPTPMap.id Unit) (if b then {()} else ∅)

/-- Acceptance weight of `trivialConstMixed1QFA`. -/
theorem trivialConstMixed1QFA_weight {α : Type*} (b : Bool) (w : List α) :
    (trivialConstMixed1QFA α b).acceptanceWeight w = if b then 1 else 0 := by
  have hrun : ∀ xs : List (TapeSymbol α),
      mixedRun (fun (_ : TapeSymbol α) => CPTPMap.id Unit)
        (pureDensity (basisKet ()) (basisKet_normSq ())) xs =
      pureDensity (basisKet ()) (basisKet_normSq ()) := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih =>
        dsimp only [mixedRun]
        have hid : (CPTPMap.id Unit).applyState (pureDensity (basisKet ()) (basisKet_normSq ())) =
            pureDensity (basisKet ()) (basisKet_normSq ()) := by ext i j; rfl
        rw [hid]; exact ih
  simp only [OneWayQFA.acceptanceWeight, trivialConstMixed1QFA, hrun, pureDensity_subsetTrace]
  cases b <;> simp [subsetWeight, basisKet]

/-- Shared bounded-error margin arithmetic for affine cut-point rescaling. -/
theorem boundedError_of_affine_shift {α : Type*} {L : Set (List α)} {p p' : List α → ℝ}
    {lam δ θ : ℝ} (hδ : 0 < δ) (hθpos : 0 < θ)
    (hw1 : ∃ w₁, w₁ ∈ L) (hw0 : ∃ w₀, w₀ ∉ L)
    (hle1 : ∀ w, p w ≤ 1) (hge0 : ∀ w, 0 ≤ p w)
    (hsep : ∀ w, (w ∈ L → lam + δ ≤ p w) ∧ (w ∉ L → p w ≤ lam - δ))
    (hθeq : θ = if lam ≤ 1 / 2 then 1 / (2 * (1 - lam)) else 1 / (2 * lam))
    (hp' : ∀ w, p' w = θ * p w + (if lam ≤ 1 / 2 then 1 - θ else 0)) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
      (∀ w, w ∈ L → 1 - ε ≤ p' w) ∧ (∀ w, w ∉ L → p' w ≤ ε) := by
  rcases hw1 with ⟨w₁, hw₁⟩
  rcases hw0 with ⟨w₀, hw₀⟩
  have h1 : lam + δ ≤ 1 := (hsep w₁).1 hw₁ |>.trans (hle1 w₁)
  have h0 : 0 ≤ lam - δ := (hge0 w₀).trans ((hsep w₀).2 hw₀)
  set ε : ℝ := 1 / 2 - θ * δ
  have hεdef : ε = 1 / 2 - θ * δ := rfl
  have hθδ : θ * δ ≤ 1 / 2 := by
    by_cases hhalf : lam ≤ 1 / 2
    · have hθv : θ = 1 / (2 * (1 - lam)) := by rw [hθeq]; simp only [hhalf, ↓reduceIte]
      have hpos : 0 < 1 - lam := by linarith
      calc θ * δ = (1 / (2 * (1 - lam))) * δ := by rw [hθv]
        _ ≤ (1 / (2 * (1 - lam))) * (1 - lam) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp
    · have hθv : θ = 1 / (2 * lam) := by rw [hθeq]; simp only [hhalf, ↓reduceIte]
      have hpos : 0 < lam := by linarith
      calc θ * δ = (1 / (2 * lam)) * δ := by rw [hθv]
        _ ≤ (1 / (2 * lam)) * lam := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp
  refine ⟨ε, by linarith [hεdef], by linarith [hεdef, mul_pos hθpos hδ], fun w hw => ?_, fun w hw => ?_⟩
  · rw [hp' w]
    have hlow : lam + δ ≤ p w := (hsep w).1 hw
    have hml := mul_le_mul_of_nonneg_left hlow (le_of_lt hθpos)
    by_cases hhalf : lam ≤ 1 / 2
    · have hθv : θ = 1 / (2 * (1 - lam)) := by rw [hθeq]; simp only [hhalf, ↓reduceIte]
      have h1ml : 1 - lam ≠ 0 := by linarith
      have hcalc : θ * (lam + δ) + (1 - θ) = 1 / 2 + θ * δ := by rw [hθv]; field_simp; ring
      simp only [hhalf, ↓reduceIte]; linarith [hcalc, hml, hεdef]
    · have hθv : θ = 1 / (2 * lam) := by rw [hθeq]; simp only [hhalf, ↓reduceIte]
      have hlam0 : lam ≠ 0 := by linarith
      have hcalc : θ * (lam + δ) = 1 / 2 + θ * δ := by rw [hθv]; field_simp
      simp only [hhalf, ↓reduceIte, add_zero]; linarith [hcalc, hml, hεdef]
  · rw [hp' w]
    have hhigh : p w ≤ lam - δ := (hsep w).2 hw
    have hmh := mul_le_mul_of_nonneg_left hhigh (le_of_lt hθpos)
    by_cases hhalf : lam ≤ 1 / 2
    · have hθv : θ = 1 / (2 * (1 - lam)) := by rw [hθeq]; simp only [hhalf, ↓reduceIte]
      have h1ml : 1 - lam ≠ 0 := by linarith
      have hcalc : θ * (lam - δ) + (1 - θ) = 1 / 2 - θ * δ := by rw [hθv]; field_simp; ring
      simp only [hhalf, ↓reduceIte]; linarith [hcalc, hmh, hεdef]
    · have hθv : θ = 1 / (2 * lam) := by rw [hθeq]; simp only [hhalf, ↓reduceIte]
      have hlam0 : lam ≠ 0 := by linarith
      have hcalc : θ * (lam - δ) = 1 / 2 - θ * δ := by rw [hθv]; field_simp
      simp only [hhalf, ↓reduceIte, add_zero]; linarith [hcalc, hmh, hεdef]

private theorem cutPoint_shift_const {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (L : Set (List α)) (b : Bool)
    (hconst : ∀ w, if b then w ∈ L else w ∉ L) :
    ∃ (n : ℕ) (M' : OneWayQFA (Fin n) α),
      M'.RecognizesWithBoundedError L ∧
      (M.IsMeasureOnce → M'.IsMeasureOnce) ∧
      (M.IsMeasureMany → M'.IsMeasureMany) ∧
      (M.IsMixed → M'.IsMixed) := by
  let e : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => (),
      left_inv := fun _ => rfl, right_inv := fun i => Subsingleton.elim 0 i }
  have hbt : ∀ (M0 : OneWayQFA Unit α), (∀ w, M0.acceptanceWeight w = if b then 1 else 0) →
      (reindexOneWayQFA e M0).RecognizesWithBoundedError L := by
    intro M0 hM0; refine ⟨0, le_rfl, by norm_num, fun w hw => ?_, fun w hw => ?_⟩
    · have hb : b = true := by cases b <;> simp_all
      subst hb; rw [reindexOneWayQFA_acceptanceWeight, hM0]; simp
    · have hb : b = false := by cases b <;> simp_all
      subst hb; rw [reindexOneWayQFA_acceptanceWeight, hM0]; simp
  cases hd : M.dynamics with
  | measureOnce _ _ =>
      refine ⟨1, reindexOneWayQFA e (trivialConstMO1QFA α b),
        hbt _ (trivialConstMO1QFA_weight b),
        fun _ => reindexOneWayQFA_isMeasureOnce _ _ ⟨_, _, rfl⟩,
        (by rintro ⟨_, _, _, _, h⟩; rw [hd] at h; cases h),
        (by rintro ⟨_, _, h⟩; rw [hd] at h; cases h)⟩
  | measureMany _ _ _ _ =>
      refine ⟨1, reindexOneWayQFA e (trivialConstMM1QFA α b),
        hbt _ (trivialConstMM1QFA_weight b),
        (by rintro ⟨_, _, h⟩; rw [hd] at h; cases h),
        fun _ => reindexOneWayQFA_isMeasureMany _ _ ⟨_, _, _, _, rfl⟩,
        (by rintro ⟨_, _, h⟩; rw [hd] at h; cases h)⟩
  | mixed _ _ =>
      refine ⟨1, reindexOneWayQFA e (trivialConstMixed1QFA α b),
        hbt _ (trivialConstMixed1QFA_weight b),
        (by rintro ⟨_, _, h⟩; rw [hd] at h; cases h),
        (by rintro ⟨_, _, _, _, h⟩; rw [hd] at h; cases h),
        fun _ => reindexOneWayQFA_isMixed _ _ ⟨_, _, rfl⟩⟩

/-- Shifts any `δ`-isolated cut-point `λ` on a `OneWayQFA` to bounded-error recognition while
preserving the machine's model family (`MO`, `MM`, or `Mixed`). -/
theorem cutPoint_shift_to_boundedError {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) {lam δ : ℝ} (hiso : M.IsIsolatedCutPoint lam δ) :
    ∃ (n : ℕ) (M' : OneWayQFA (Fin n) α),
      M'.RecognizesWithBoundedError (M.cutPointLang lam) ∧
      (M.IsMeasureOnce → M'.IsMeasureOnce) ∧
      (M.IsMeasureMany → M'.IsMeasureMany) ∧
      (M.IsMixed → M'.IsMixed) := by
  rcases hiso with ⟨hδ, hiso_dist⟩
  have hsep : ∀ w, (w ∈ M.cutPointLang lam → lam + δ ≤ M.acceptanceWeight w) ∧
      (w ∉ M.cutPointLang lam → M.acceptanceWeight w ≤ lam - δ) := by
    intro w
    have hd := hiso_dist w
    rw [le_abs'] at hd
    constructor
    · intro hw; have : lam < M.acceptanceWeight w := hw; rcases hd with h1 | h2 <;> linarith
    · intro hw; have : M.acceptanceWeight w ≤ lam := not_lt.mp hw; rcases hd with h1 | h2 <;> linarith
  by_cases hempty : ∀ w, w ∉ M.cutPointLang lam
  · exact cutPoint_shift_const M _ false (fun w => hempty w)
  by_cases huniv : ∀ w, w ∈ M.cutPointLang lam
  · exact cutPoint_shift_const M _ true (fun w => huniv w)
  push Not at hempty huniv
  rcases hempty with ⟨w₁, hw₁⟩
  rcases huniv with ⟨w₀, hw₀⟩
  have h1 : lam + δ ≤ 1 := (hsep w₁).1 hw₁ |>.trans (M.acceptanceWeight_le_one w₁)
  have h0 : 0 ≤ lam - δ := (M.acceptanceWeight_nonneg w₀).trans ((hsep w₀).2 hw₀)
  have hlam0 : 0 < lam := by linarith
  have h1ml : 0 < 1 - lam := by linarith
  let θ : ℝ := if lam ≤ 1 / 2 then 1 / (2 * (1 - lam)) else 1 / (2 * lam)
  have hθ0 : 0 ≤ θ := by
    by_cases h : lam ≤ 1 / 2 <;> [simp only [θ, h, ↓reduceIte]; simp only [θ, h, ↓reduceIte]] <;> positivity
  have hθpos : 0 < θ := by
    by_cases h : lam ≤ 1 / 2 <;> [simp only [θ, h, ↓reduceIte]; simp only [θ, h, ↓reduceIte]] <;> positivity
  have hθ1 : θ ≤ 1 := by
    by_cases h : lam ≤ 1 / 2
    · simp only [θ, h, ↓reduceIte]; rw [div_le_one (by linarith)]; linarith
    · simp only [θ, h, ↓reduceIte]; rw [div_le_one (by linarith)]; linarith
  let mixer := cutPointMixer M.init θ hθ0 hθ1
  cases hd : M.dynamics with
  | measureOnce step accept =>
      let step' : TapeSymbol α → Matrix.unitaryGroup (Q ⊕ Fin 2) ℂ
        | Sum.inr false => blockDiagUnitary (step (Sum.inr false)) 1 * mixer
        | a => blockDiagUnitary (step a) 1
      let accept' : Finset (Q ⊕ Fin 2) :=
        accept.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (if lam ≤ 1 / 2 then {Sum.inr 1} else ∅)
      let Mq : OneWayQFA (Q ⊕ Fin 2) α := ⟨Sum.inr 0, .measureOnce step' accept'⟩
      have hrun_inv : ∀ (v : Q → ℂ) (xs : List (TapeSymbol α)), (∀ x ∈ xs, x ≠ Sum.inr false) →
          moRun step' (Sum.elim ((Real.sqrt θ : ℂ) • v) ![0, (Real.sqrt (1 - θ) : ℂ)]) xs =
            Sum.elim ((Real.sqrt θ : ℂ) • moRun step v xs) ![0, (Real.sqrt (1 - θ) : ℂ)] := by
        intro v xs hno; induction xs generalizing v with
        | nil => rfl
        | cons x xs ih =>
            have hxne : x ≠ Sum.inr false := hno x (by simp)
            have hstep' : step' x = blockDiagUnitary (step x) 1 := by
              rcases x with c | (_ | _) <;> first | rfl | exact absurd rfl hxne
            dsimp only [moRun]
            rw [hstep', blockDiagUnitary_mulVec]
            have h1id : (1 : Matrix.unitaryGroup (Fin 2) ℂ).val *ᵥ ![0, (Real.sqrt (1 - θ) : ℂ)] =
                ![0, (Real.sqrt (1 - θ) : ℂ)] := by simp
            rw [h1id, Matrix.mulVec_smul]
            exact ih ((step x).val *ᵥ v) fun y hy => hno y (by simp [hy])
      have hwt : ∀ w, Mq.acceptanceWeight w =
          θ * M.acceptanceWeight w + (if lam ≤ 1 / 2 then 1 - θ else 0) := by
        intro w
        have hstart : (step' (Sum.inr false)).val *ᵥ basisKet (Sum.inr (0 : Fin 2)) =
            Sum.elim ((Real.sqrt θ : ℂ) • ((step (Sum.inr false)).val *ᵥ basisKet M.init))
              ![0, (Real.sqrt (1 - θ) : ℂ)] := by
          change (blockDiagUnitary (step (Sum.inr false)) 1 * mixer).val *ᵥ basisKet (Sum.inr 0) = _
          rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, show mixer = cutPointMixer M.init θ hθ0 hθ1 from rfl,
            cutPointMixer_mulVec_inr0, blockDiagUnitary_mulVec]
          have hbk : (fun q => if q = M.init then (Real.sqrt θ : ℂ) else 0) = (Real.sqrt θ : ℂ) • basisKet M.init := by
            ext q; simp [basisKet, mul_comm]
          rw [hbk, Matrix.mulVec_smul]; simp
        have hno : ∀ x ∈ w.map Sum.inl ++ [Sum.inr true], x ≠ Sum.inr false := by
          intro x hx; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
          rcases hx with ⟨_, _, rfl⟩ | rfl <;> simp
        have hmo_end : moRun step' (basisKet Mq.init) (markedWord w) =
            Sum.elim ((Real.sqrt θ : ℂ) • moRun step (basisKet M.init) (markedWord w))
              ![0, (Real.sqrt (1 - θ) : ℂ)] := by
          dsimp only [Mq, markedWord]; rw [List.cons_append, moRun.eq_2, hstart, hrun_inv _ _ hno]; rfl
        change subsetWeight accept' (moRun step' (basisKet Mq.init) (markedWord w)) = _
        rw [hmo_end]
        have hda : Disjoint (accept.map ⟨Sum.inl, Sum.inl_injective⟩)
            (if lam ≤ 1 / 2 then {Sum.inr (1 : Fin 2)} else ∅) := by split_ifs <;> simp
        dsimp only [accept']; rw [subsetWeight_union_disjoint hda]
        have hleft : subsetWeight (accept.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Sum.elim ((Real.sqrt θ : ℂ) • moRun step (basisKet M.init) (markedWord w))
              ![0, (Real.sqrt (1 - θ) : ℂ)]) = θ * M.acceptanceWeight w := by
          simp only [subsetWeight, Finset.sum_map, Function.Embedding.coeFn_mk, Sum.elim_inl]
          have hwtM : M.acceptanceWeight w = subsetWeight accept (moRun step (basisKet M.init) (markedWord w)) := by
            simp [OneWayQFA.acceptanceWeight, hd]
          rw [hwtM]; change subsetWeight accept ((Real.sqrt θ : ℂ) • _) = _
          rw [subsetWeight_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hθ0]
        have hright : subsetWeight (if lam ≤ 1 / 2 then {Sum.inr (1 : Fin 2)} else ∅)
            (Sum.elim ((Real.sqrt θ : ℂ) • moRun step (basisKet M.init) (markedWord w))
              ![0, (Real.sqrt (1 - θ) : ℂ)]) = if lam ≤ 1 / 2 then 1 - θ else 0 := by
          split_ifs
          · simp [subsetWeight, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 1 - θ)]
          · simp [subsetWeight]
        rw [hleft, hright]
      have hrec := boundedError_of_affine_shift hδ hθpos ⟨w₁, hw₁⟩ ⟨w₀, hw₀⟩
        M.acceptanceWeight_le_one M.acceptanceWeight_nonneg hsep rfl hwt
      let e := Fintype.equivFin (Q ⊕ Fin 2)
      refine ⟨Fintype.card (Q ⊕ Fin 2), reindexOneWayQFA e Mq, ?_, ?_, ?_, ?_⟩
      · rcases hrec with ⟨ε, hε0, hε1, hL, hLc⟩
        exact ⟨ε, hε0, hε1,
          fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hL w hw,
          fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hLc w hw⟩
      · intro _; exact reindexOneWayQFA_isMeasureOnce _ _ ⟨_, _, rfl⟩
      · intro hmm; rcases hmm with ⟨_, _, _, _, h⟩; rw [hd] at h; cases h
      · intro hmix; rcases hmix with ⟨_, _, h⟩; rw [hd] at h; cases h
  | measureMany step accept reject hdisj =>
      let step' : TapeSymbol α → Matrix.unitaryGroup (Q ⊕ Fin 2) ℂ
        | Sum.inr false => blockDiagUnitary (step (Sum.inr false)) 1 * mixer
        | a => blockDiagUnitary (step a) 1
      let accept' : Finset (Q ⊕ Fin 2) :=
        accept.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (if lam ≤ 1 / 2 then {Sum.inr 1} else ∅)
      let reject' : Finset (Q ⊕ Fin 2) :=
        reject.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (if lam ≤ 1 / 2 then ∅ else {Sum.inr 1})
      have hdisj' : Disjoint accept' reject' := by
        rw [Finset.disjoint_left]; intro x hx hy; dsimp only [accept', reject'] at hx hy
        split_ifs at hx hy <;> simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.notMem_empty, or_false, Finset.mem_singleton] at hx hy
        · rcases hy with ⟨q, hq, rfl⟩; rcases hx with ⟨q', hq', hqq⟩ | hfalse
          · exact Finset.disjoint_left.mp hdisj (by cases hqq; exact hq') hq
          · cases hfalse
        · rcases hx with ⟨q, hq, rfl⟩; rcases hy with ⟨q', hq', hqq⟩ | hfalse
          · exact Finset.disjoint_left.mp hdisj hq (by cases hqq; exact hq')
          · cases hfalse
      let Mq : OneWayQFA (Q ⊕ Fin 2) α := ⟨Sum.inr 0, .measureMany step' accept' reject' hdisj'⟩
      have hmem_inl : ∀ q, (Sum.inl q ∉ accept' ∧ Sum.inl q ∉ reject') ↔ (q ∉ accept ∧ q ∉ reject) := fun q => by
        dsimp only [accept', reject']
        simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        split_ifs <;> simp
      have hmem_inr1 : Sum.inr (1 : Fin 2) ∈ accept' ∨ Sum.inr (1 : Fin 2) ∈ reject' := by
        dsimp only [accept', reject']
        simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        split_ifs <;> simp
      have hrun_inv : ∀ (v : Q → ℂ) (a0 r0 : ℝ) (xs : List (TapeSymbol α)), (∀ x ∈ xs, x ≠ Sum.inr false) →
          mmRun step' accept' reject' (Sum.elim ((Real.sqrt θ : ℂ) • v) 0, a0, r0) xs =
            let res := mmRun step accept reject (v, 0, 0) xs
            (Sum.elim ((Real.sqrt θ : ℂ) • res.1) 0, a0 + θ * res.2.1, r0 + θ * res.2.2) := by
        intro v a0 r0 xs hno; induction xs generalizing v a0 r0 with
        | nil => simp [mmRun]
        | cons x xs ih =>
            have hxne : x ≠ Sum.inr false := hno x (by simp)
            have hstep' : step' x = blockDiagUnitary (step x) 1 := by
              rcases x with c | (_ | _) <;> first | rfl | exact absurd rfl hxne
            dsimp only [mmRun, mmStep]
            rw [hstep', blockDiagUnitary_mulVec, Matrix.mulVec_zero, Matrix.mulVec_smul]
            have hproj : projVec (accept' ∪ reject')ᶜ
                (Sum.elim ((Real.sqrt θ : ℂ) • ((step x).val *ᵥ v)) 0) =
                Sum.elim ((Real.sqrt θ : ℂ) • projVec (accept ∪ reject)ᶜ ((step x).val *ᵥ v)) 0 := by
              ext z; rcases z with q | f
              · by_cases hL : q ∉ accept ∧ q ∉ reject
                · have hL' := (hmem_inl q).mpr hL
                  simp [projVec, Finset.mem_compl, hL, hL']
                · have hL' := mt (hmem_inl q).mp hL
                  simp [projVec, Finset.mem_compl, hL, hL']
              · fin_cases f
                · simp only [projVec, Sum.elim_inr]; split_ifs <;> simp
                · rcases hmem_inr1 with h | h <;> simp [projVec, h]
            have hsw : ∀ (S : Finset Q),
                subsetWeight (S.map ⟨Sum.inl, Sum.inl_injective⟩)
                  (Sum.elim ((Real.sqrt θ : ℂ) • ((step x).val *ᵥ v)) (0 : Fin 2 → ℂ)) =
                  θ * subsetWeight S ((step x).val *ᵥ v) := fun S => by
              simp only [subsetWeight, Finset.sum_map, Function.Embedding.coeFn_mk, Sum.elim_inl]
              change subsetWeight S ((Real.sqrt θ : ℂ) • ((step x).val *ᵥ v)) = _
              rw [subsetWeight_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hθ0]; rfl
            have hwA : subsetWeight accept' (Sum.elim ((Real.sqrt θ : ℂ) • ((step x).val *ᵥ v)) 0) =
                θ * subsetWeight accept ((step x).val *ᵥ v) := by
              have hda : Disjoint (accept.map ⟨Sum.inl, Sum.inl_injective⟩)
                  (if lam ≤ 1 / 2 then {Sum.inr (1 : Fin 2)} else ∅) := by split_ifs <;> simp
              dsimp only [accept']; rw [subsetWeight_union_disjoint hda, hsw accept]
              split_ifs <;> simp [subsetWeight]
            have hwR : subsetWeight reject' (Sum.elim ((Real.sqrt θ : ℂ) • ((step x).val *ᵥ v)) 0) =
                θ * subsetWeight reject ((step x).val *ᵥ v) := by
              have hdr : Disjoint (reject.map ⟨Sum.inl, Sum.inl_injective⟩)
                  (if lam ≤ 1 / 2 then ∅ else {Sum.inr (1 : Fin 2)}) := by split_ifs <;> simp
              dsimp only [reject']; rw [subsetWeight_union_disjoint hdr, hsw reject]
              split_ifs <;> simp [subsetWeight]
            rw [hproj, hwA, hwR]
            have ih' := ih (projVec (accept ∪ reject)ᶜ ((step x).val *ᵥ v))
              (a0 + θ * subsetWeight accept ((step x).val *ᵥ v))
              (r0 + θ * subsetWeight reject ((step x).val *ᵥ v)) fun y hy => hno y (by simp [hy])
            rw [ih']
            dsimp only [mmStep]; simp only [zero_add]
            rw [mmRun_shift_acc step accept reject (projVec (accept ∪ reject)ᶜ ((step x).val *ᵥ v))
              (subsetWeight accept ((step x).val *ᵥ v)) (subsetWeight reject ((step x).val *ᵥ v)) xs]
            ext <;> simp [add_assoc, mul_add]
      have hwt : ∀ w, Mq.acceptanceWeight w =
          θ * M.acceptanceWeight w + (if lam ≤ 1 / 2 then 1 - θ else 0) := by
        intro w
        have hstart_mv : (step' (Sum.inr false)).val *ᵥ basisKet (Sum.inr (0 : Fin 2)) =
            Sum.elim ((Real.sqrt θ : ℂ) • ((step (Sum.inr false)).val *ᵥ basisKet M.init))
              ![0, (Real.sqrt (1 - θ) : ℂ)] := by
          change (blockDiagUnitary (step (Sum.inr false)) 1 * mixer).val *ᵥ basisKet (Sum.inr 0) = _
          rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, show mixer = cutPointMixer M.init θ hθ0 hθ1 from rfl,
            cutPointMixer_mulVec_inr0, blockDiagUnitary_mulVec]
          have hbk : (fun q => if q = M.init then (Real.sqrt θ : ℂ) else 0) = (Real.sqrt θ : ℂ) • basisKet M.init := by
            ext q; simp [basisKet, mul_comm]
          rw [hbk, Matrix.mulVec_smul]; simp
        have hstep0 : mmStep step' accept' reject' (basisKet Mq.init, 0, 0) (Sum.inr false) =
            (Sum.elim ((Real.sqrt θ : ℂ) • projVec (accept ∪ reject)ᶜ
                ((step (Sum.inr false)).val *ᵥ basisKet M.init)) 0,
              θ * subsetWeight accept ((step (Sum.inr false)).val *ᵥ basisKet M.init) +
                (if lam ≤ 1 / 2 then 1 - θ else 0),
              θ * subsetWeight reject ((step (Sum.inr false)).val *ᵥ basisKet M.init) +
                (if lam ≤ 1 / 2 then 0 else 1 - θ)) := by
          dsimp only [mmStep]
          rw [hstart_mv]
          have hproj : projVec (accept' ∪ reject')ᶜ (Sum.elim ((Real.sqrt θ : ℂ) •
                ((step (Sum.inr false)).val *ᵥ basisKet M.init)) ![0, (Real.sqrt (1 - θ) : ℂ)]) =
              Sum.elim ((Real.sqrt θ : ℂ) • projVec (accept ∪ reject)ᶜ
                ((step (Sum.inr false)).val *ᵥ basisKet M.init)) 0 := by
            ext z; rcases z with q | f
            · by_cases hL : q ∉ accept ∧ q ∉ reject
              · have hL' := (hmem_inl q).mpr hL
                simp [projVec, Finset.mem_compl, hL, hL']
              · have hL' := mt (hmem_inl q).mp hL
                simp [projVec, Finset.mem_compl, hL, hL']
            · fin_cases f
              · simp only [projVec, Sum.elim_inr]; split_ifs <;> simp
              · rcases hmem_inr1 with h | h <;> simp [projVec, h]
          have hsw0 : ∀ (S : Finset Q), subsetWeight (S.map ⟨Sum.inl, Sum.inl_injective⟩)
              (Sum.elim ((Real.sqrt θ : ℂ) • ((step (Sum.inr false)).val *ᵥ basisKet M.init))
                ![0, (Real.sqrt (1 - θ) : ℂ)]) =
              θ * subsetWeight S ((step (Sum.inr false)).val *ᵥ basisKet M.init) := fun S => by
            simp only [subsetWeight, Finset.sum_map, Function.Embedding.coeFn_mk, Sum.elim_inl]
            change subsetWeight S ((Real.sqrt θ : ℂ) • _) = _
            rw [subsetWeight_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hθ0]; rfl
          have hwA : subsetWeight accept' (Sum.elim ((Real.sqrt θ : ℂ) •
                ((step (Sum.inr false)).val *ᵥ basisKet M.init)) ![0, (Real.sqrt (1 - θ) : ℂ)]) =
              θ * subsetWeight accept ((step (Sum.inr false)).val *ᵥ basisKet M.init) +
                (if lam ≤ 1 / 2 then 1 - θ else 0) := by
            have hda : Disjoint (accept.map ⟨Sum.inl, Sum.inl_injective⟩)
                (if lam ≤ 1 / 2 then {Sum.inr (1 : Fin 2)} else ∅) := by split_ifs <;> simp
            dsimp only [accept']; rw [subsetWeight_union_disjoint hda, hsw0 accept]; congr 1
            split_ifs
            · simp [subsetWeight, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 1 - θ)]
            · simp [subsetWeight]
          have hwR : subsetWeight reject' (Sum.elim ((Real.sqrt θ : ℂ) •
                ((step (Sum.inr false)).val *ᵥ basisKet M.init)) ![0, (Real.sqrt (1 - θ) : ℂ)]) =
              θ * subsetWeight reject ((step (Sum.inr false)).val *ᵥ basisKet M.init) +
                (if lam ≤ 1 / 2 then 0 else 1 - θ) := by
            have hdr : Disjoint (reject.map ⟨Sum.inl, Sum.inl_injective⟩)
                (if lam ≤ 1 / 2 then ∅ else {Sum.inr (1 : Fin 2)}) := by split_ifs <;> simp
            dsimp only [reject']; rw [subsetWeight_union_disjoint hdr, hsw0 reject]; congr 1
            split_ifs
            · simp [subsetWeight]
            · simp [subsetWeight, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 1 - θ)]
          rw [hproj, hwA, hwR]; simp [zero_add]
        have hno : ∀ x ∈ w.map Sum.inl ++ [Sum.inr true], x ≠ Sum.inr false := by
          intro x hx; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
          rcases hx with ⟨_, _, rfl⟩ | rfl <;> simp
        conv_lhs => dsimp only [OneWayQFA.acceptanceWeight, Mq, measureManyWeight, markedWord]
        rw [List.cons_append, mmRun.eq_2, hstep0, hrun_inv _ _ _ _ hno]
        have hsh := mmRun_shift_acc step accept reject
          (projVec (accept ∪ reject)ᶜ ((step (Sum.inr false)).val *ᵥ basisKet M.init))
          (subsetWeight accept ((step (Sum.inr false)).val *ᵥ basisKet M.init))
          (subsetWeight reject ((step (Sum.inr false)).val *ᵥ basisKet M.init)) (w.map Sum.inl ++ [Sum.inr true])
        have hwtM : M.acceptanceWeight w =
            (mmRun step accept reject (basisKet M.init, 0, 0) (markedWord w)).2.1 := by
          simp [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
        rw [hwtM, markedWord, List.cons_append, mmRun.eq_2]
        have hsh' := congrArg (fun x => x.2.1) hsh
        dsimp only [mmStep] at hsh' ⊢
        simp only [zero_add]
        rw [hsh']
        ring
      have hrec := boundedError_of_affine_shift hδ hθpos ⟨w₁, hw₁⟩ ⟨w₀, hw₀⟩
        M.acceptanceWeight_le_one M.acceptanceWeight_nonneg hsep rfl hwt
      let e := Fintype.equivFin (Q ⊕ Fin 2)
      refine ⟨Fintype.card (Q ⊕ Fin 2), reindexOneWayQFA e Mq, ?_, ?_, ?_, ?_⟩
      · rcases hrec with ⟨ε, hε0, hε1, hL, hLc⟩
        exact ⟨ε, hε0, hε1,
          fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hL w hw,
          fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hLc w hw⟩
      · intro hmo; rcases hmo with ⟨_, _, h⟩; rw [hd] at h; cases h
      · intro _; exact reindexOneWayQFA_isMeasureMany _ _ ⟨_, _, _, _, rfl⟩
      · intro hmix; rcases hmix with ⟨_, _, h⟩; rw [hd] at h; cases h
  | mixed step accept =>
      let step' : TapeSymbol α → CPTPMap (Q ⊕ Fin 2)
        | Sum.inr false => (CPTPMap.extendSum (Fin 2) (step (Sum.inr false))).comp (CPTPMap.ofUnitary mixer)
        | a => CPTPMap.extendSum (Fin 2) (step a)
      let accept' : Finset (Q ⊕ Fin 2) :=
        accept.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (if lam ≤ 1 / 2 then {Sum.inr 1} else ∅)
      let Mq : OneWayQFA (Q ⊕ Fin 2) α := ⟨Sum.inr 0, .mixed step' accept'⟩
      let mkSt : DensityState Q → DensityState (Q ⊕ Fin 2) := fun ρ =>
        { mat := Matrix.fromBlocks ((θ : ℂ) • ρ.mat) 0 0 (Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)])
          posSemidef := by
            let P1 : Matrix (Q ⊕ Fin 2) Q ℂ := Matrix.of fun x q => if x = Sum.inl q then 1 else 0
            let P2 : Matrix (Q ⊕ Fin 2) (Fin 2) ℂ := Matrix.of fun x r => if x = Sum.inr r then 1 else 0
            have hA : ((θ : ℂ) • ρ.mat).PosSemidef := ρ.posSemidef.smul (Complex.zero_le_real.mpr hθ0)
            have hB : (Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)]).PosSemidef := by
              rw [Matrix.posSemidef_diagonal_iff]
              intro i; fin_cases i <;> [exact le_rfl; exact Complex.zero_le_real.mpr (by linarith)]
            have heq : Matrix.fromBlocks ((θ : ℂ) • ρ.mat) 0 0 (Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)]) =
                P1 * ((θ : ℂ) • ρ.mat) * P1ᴴ + P2 * (Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)]) * P2ᴴ := by
              ext x y; cases x <;> cases y <;>
                simp [P1, P2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.fromBlocks]
            rw [heq]; exact (hA.mul_mul_conjTranspose_same P1).add (hB.mul_mul_conjTranspose_same P2)
          trace_one := by
            simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
              Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
            have htr : ρ.mat.trace = 1 := ρ.trace_one
            rw [Matrix.trace] at htr; simp only [Matrix.diag_apply] at htr
            rw [htr, mul_one]; push_cast; ring }
      have hrun_inv : ∀ (ρ : DensityState Q) (xs : List (TapeSymbol α)), (∀ x ∈ xs, x ≠ Sum.inr false) →
          (mixedRun step' (mkSt ρ) xs).mat = (mkSt (mixedRun step ρ xs)).mat := by
        intro ρ xs hno; induction xs generalizing ρ with
        | nil => rfl
        | cons x xs ih =>
            have hxne : x ≠ Sum.inr false := hno x (by simp)
            have hstep' : step' x = CPTPMap.extendSum (Fin 2) (step x) := by
              rcases x with c | (_ | _) <;> first | rfl | exact absurd rfl hxne
            dsimp only [mixedRun]
            have hst : (step' x).applyState (mkSt ρ) = mkSt ((step x).applyState ρ) := by
              apply DensityState.ext; rw [hstep']
              change (extendSumLinear (Fin 2) (step x)) (mkSt ρ).mat = (mkSt ((step x).applyState ρ)).mat
              dsimp only [extendSumLinear, LinearMap.coe_mk, AddHom.coe_mk, mkSt, CPTPMap.applyState]
              have h1 : (Matrix.fromBlocks ((θ : ℂ) • ρ.mat) 0 0
                  (Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)])).toBlocks₁₁ = (θ : ℂ) • ρ.mat := by ext i j; rfl
              have h2 : (Matrix.fromBlocks ((θ : ℂ) • ρ.mat) 0 0
                  (Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)])).toBlocks₂₂ =
                  Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)] := by ext i j; rfl
              rw [h1, h2, (step x).toLinear.map_smul]
            rw [hst]; exact ih ((step x).applyState ρ) fun y hy => hno y (by simp [hy])
      have hwt : ∀ w, Mq.acceptanceWeight w =
          θ * M.acceptanceWeight w + (if lam ≤ 1 / 2 then 1 - θ else 0) := by
        intro w
        have hstart_mat : ((step' (Sum.inr false)).applyState
            (pureDensity (basisKet (Sum.inr (0 : Fin 2))) (basisKet_normSq (Sum.inr (0 : Fin 2))))).mat =
            (mkSt ((step (Sum.inr false)).applyState
              (pureDensity (basisKet M.init) (basisKet_normSq M.init)))).mat := by
          change (CPTPMap.extendSum (Fin 2) (step (Sum.inr false))).toLinear
            ((CPTPMap.ofUnitary mixer).applyState _).mat = _
          rw [CPTPMap.ofUnitary_pure, show mixer = cutPointMixer M.init θ hθ0 hθ1 from rfl,
            cutPointMixer_mulVec_inr0]
          have hblk1 : (pureMat (Sum.elim (fun q => if q = M.init then (Real.sqrt θ : ℂ) else 0)
              ![0, (Real.sqrt (1 - θ) : ℂ)])).toBlocks₁₁ = (θ : ℂ) • pureMat (basisKet M.init) := by
            ext i j
            simp only [Matrix.toBlocks₁₁, pureMat, Matrix.of_apply, Sum.elim_inl, Matrix.smul_apply,
              smul_eq_mul, basisKet]
            by_cases hi : i = M.init <;> by_cases hj : j = M.init <;> simp [hi, hj, Complex.conj_ofReal]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hθ0]
          have hblk2 : (pureMat (Sum.elim (fun q => if q = M.init then (Real.sqrt θ : ℂ) else 0)
              ![0, (Real.sqrt (1 - θ) : ℂ)])).toBlocks₂₂ = Matrix.diagonal ![0, ((1 - θ : ℝ) : ℂ)] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₂₂, pureMat, Complex.conj_ofReal]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; simp
          change (extendSumLinear (Fin 2) (step (Sum.inr false))) _ = _
          dsimp only [extendSumLinear, LinearMap.coe_mk, AddHom.coe_mk, mkSt, CPTPMap.applyState]
          rw [hblk1, hblk2, (step (Sum.inr false)).toLinear.map_smul]; rfl
        have hno : ∀ x ∈ w.map Sum.inl ++ [Sum.inr true], x ≠ Sum.inr false := by
          intro x hx; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
          rcases hx with ⟨_, _, rfl⟩ | rfl <;> simp
        conv_lhs => dsimp only [OneWayQFA.acceptanceWeight, Mq, markedWord]
        have hst0 : (step' (Sum.inr false)).applyState
            (pureDensity (basisKet (Sum.inr (0 : Fin 2))) (basisKet_normSq (Sum.inr (0 : Fin 2)))) =
            mkSt ((step (Sum.inr false)).applyState
              (pureDensity (basisKet M.init) (basisKet_normSq M.init))) := DensityState.ext hstart_mat
        have hmat_eq := hrun_inv ((step (Sum.inr false)).applyState
          (pureDensity (basisKet M.init) (basisKet_normSq M.init))) (w.map Sum.inl ++ [Sum.inr true]) hno
        rw [List.cons_append, mixedRun.eq_2, hst0]
        unfold DensityState.subsetTrace
        have hda : Disjoint (accept.map ⟨Sum.inl, Sum.inl_injective⟩)
            (if lam ≤ 1 / 2 then {Sum.inr (1 : Fin 2)} else ∅) := by split_ifs <;> simp
        dsimp only [accept']; rw [Finset.sum_union hda]
        have hl : (∑ q ∈ accept.map ⟨Sum.inl, Sum.inl_injective⟩,
            ((mixedRun step' (mkSt ((step (Sum.inr false)).applyState
              (pureDensity (basisKet M.init) (basisKet_normSq M.init))))
              (w.map Sum.inl ++ [Sum.inr true])).mat q q).re) = θ * M.acceptanceWeight w := by
          rw [Finset.sum_map]
          have hwtM : M.acceptanceWeight w =
              (mixedRun step (pureDensity (basisKet M.init) (basisKet_normSq M.init))
                (markedWord w)).subsetTrace accept := by simp [OneWayQFA.acceptanceWeight, hd]
          rw [hwtM, DensityState.subsetTrace, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hq := congrArg (fun M => (M (Sum.inl q) (Sum.inl q)).re) hmat_eq
          dsimp only [Function.Embedding.coeFn_mk]
          rw [hq]
          simp [mkSt, markedWord, List.cons_append, mixedRun.eq_2]
        have hr : (∑ q ∈ (if lam ≤ 1 / 2 then {Sum.inr (1 : Fin 2)} else ∅),
            ((mixedRun step' (mkSt ((step (Sum.inr false)).applyState
              (pureDensity (basisKet M.init) (basisKet_normSq M.init))))
              (w.map Sum.inl ++ [Sum.inr true])).mat q q).re) = if lam ≤ 1 / 2 then 1 - θ else 0 := by
          split_ifs
          · rw [Finset.sum_singleton]
            have hq := congrArg (fun M => (M (Sum.inr (1 : Fin 2)) (Sum.inr (1 : Fin 2))).re) hmat_eq
            rw [hq]; simp [mkSt]
          · simp
        rw [hl, hr]
      have hrec := boundedError_of_affine_shift hδ hθpos ⟨w₁, hw₁⟩ ⟨w₀, hw₀⟩
        M.acceptanceWeight_le_one M.acceptanceWeight_nonneg hsep rfl hwt
      let e := Fintype.equivFin (Q ⊕ Fin 2)
      refine ⟨Fintype.card (Q ⊕ Fin 2), reindexOneWayQFA e Mq, ?_, ?_, ?_, ?_⟩
      · rcases hrec with ⟨ε, hε0, hε1, hL, hLc⟩
        exact ⟨ε, hε0, hε1,
          fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hL w hw,
          fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact hLc w hw⟩
      · intro hmo; rcases hmo with ⟨_, _, h⟩; rw [hd] at h; cases h
      · intro hmm; rcases hmm with ⟨_, _, _, _, h⟩; rw [hd] at h; cases h
      · intro _; exact reindexOneWayQFA_isMixed _ _ ⟨_, _, rfl⟩

/-- Unitary operator swapping the two copies in `Q ⊕ Q`. -/
def swapSumUnitary (Q : Type*) [Fintype Q] [DecidableEq Q] : Matrix.unitaryGroup (Q ⊕ Q) ℂ :=
  permUnitary (Equiv.sumComm Q Q)

/-- Action of `swapSumUnitary Q` on a block-split vector `Sum.elim v₁ v₂`. -/
theorem swapSumUnitary_mulVec {Q : Type*} [Fintype Q] [DecidableEq Q] (v₁ v₂ : Q → ℂ) :
    (swapSumUnitary Q).val *ᵥ Sum.elim v₁ v₂ = Sum.elim v₂ v₁ := by
  ext z; rcases z with q | q
  · simp only [swapSumUnitary, permUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.sumComm_apply]
    rw [Finset.sum_eq_single (Sum.inr q) (fun x _ hx => by
      simp [show ¬ (Sum.inl q = Sum.swap x) from fun hq => hx (by cases x <;> simp_all)]) (by simp)]
    simp
  · simp only [swapSumUnitary, permUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.sumComm_apply]
    rw [Finset.sum_eq_single (Sum.inl q) (fun x _ hx => by
      simp [show ¬ (Sum.inr q = Sum.swap x) from fun hq => hx (by cases x <;> simp_all)]) (by simp)]
    simp

/-- Embedding an `MO-1QFA` over `Q` into an exact-probability `MM-1QFA` over `Q ⊕ Q`. -/
def mo1qfa_embed_mm1qfa {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept : Finset Q) (init : Q) :
    { M' : OneWayQFA (Q ⊕ Q) α //
      M'.IsMeasureMany ∧
      ∀ w : List α,
        M'.acceptanceWeight w =
          subsetWeight accept (moRun step (basisKet init) (markedWord w)) } :=
  let accept' : Finset (Q ⊕ Q) := accept.map ⟨Sum.inr, Sum.inr_injective⟩
  let reject' : Finset (Q ⊕ Q) := (Finset.univ \ accept).map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint accept' reject' := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [accept', reject', Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨q₁, hq₁, rfl⟩; rcases hy with ⟨q₂, hq₂, hqq⟩
    exact hq₂ (by cases hqq; exact hq₁)
  let step' : TapeSymbol α → Matrix.unitaryGroup (Q ⊕ Q) ℂ
    | Sum.inr true => swapSumUnitary Q * blockDiagUnitary (step (Sum.inr true)) 1
    | a => blockDiagUnitary (step a) 1
  let M' : OneWayQFA (Q ⊕ Q) α := ⟨Sum.inl init, .measureMany step' accept' reject' hdisj⟩
  ⟨M', ⟨_, _, _, _, rfl⟩, fun w => by
    have hrun_mid : ∀ (v : Q → ℂ) (xs : List (TapeSymbol α)), (∀ x ∈ xs, x ≠ Sum.inr true) →
        mmRun step' accept' reject' (Sum.elim v 0, 0, 0) xs = (Sum.elim (moRun step v xs) 0, 0, 0) := by
      intro v xs hno; induction xs generalizing v with
      | nil => rfl
      | cons x xs ih =>
          have hxne : x ≠ Sum.inr true := hno x (by simp)
          have hstep' : step' x = blockDiagUnitary (step x) 1 := by
            rcases x with c | (_ | _) <;> first | rfl | exact absurd rfl hxne
          dsimp only [mmRun, mmStep, moRun]
          rw [hstep', blockDiagUnitary_mulVec, Matrix.mulVec_zero]
          have hproj : projVec (accept' ∪ reject')ᶜ (Sum.elim ((step x).val *ᵥ v) 0) =
              Sum.elim ((step x).val *ᵥ v) 0 := by ext z; cases z <;> simp [projVec, accept', reject']
          have hwA : subsetWeight accept' (Sum.elim ((step x).val *ᵥ v) 0) = 0 := by simp [accept', subsetWeight]
          have hwR : subsetWeight reject' (Sum.elim ((step x).val *ᵥ v) 0) = 0 := by simp [reject', subsetWeight]
          rw [hproj, hwA, hwR, zero_add]
          exact ih ((step x).val *ᵥ v) fun y hy => hno y (by simp [hy])
    have hpre : markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] := rfl
    have hno : ∀ x ∈ Sum.inr false :: w.map Sum.inl, x ≠ Sum.inr true := by
      intro x hx; simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp
    have hinit : (basisKet (Sum.inl init) : Q ⊕ Q → ℂ) = Sum.elim (basisKet init) 0 := by
      ext z; cases z <;> simp [basisKet]
    dsimp only [OneWayQFA.acceptanceWeight, M', measureManyWeight]
    rw [hpre, mmRun_append, hinit, hrun_mid _ _ hno, moRun_append]
    dsimp only [mmRun, mmStep]
    have hswap : (step' (Sum.inr true)).val *ᵥ Sum.elim (moRun step (basisKet init)
        (Sum.inr false :: w.map Sum.inl)) 0 =
        Sum.elim (0 : Q → ℂ) (moRun step (basisKet init) (markedWord w)) := by
      have hst_true : step' (Sum.inr true) = swapSumUnitary Q * blockDiagUnitary (step (Sum.inr true)) 1 := rfl
      rw [hst_true, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, blockDiagUnitary_mulVec, Matrix.mulVec_zero,
        swapSumUnitary_mulVec]
      conv_rhs => rw [hpre, moRun_append, moRun.eq_2, moRun.eq_1]
    rw [hswap, zero_add]
    simp only [accept', subsetWeight, Finset.sum_map, Function.Embedding.coeFn_mk, Sum.elim_inr]
    rw [hpre, moRun_append]⟩

/-- Every `MO-1QFA` language belongs to `MM-1QFA`. -/
theorem mo_recognizes_implies_mm {α : Type*} {L : Set (List α)} (h : InMO1QFA L) :
    InMM1QFA L := by
  rcases h with ⟨n, M, ⟨step, accept, hd⟩, ⟨ε, h0, h1, hL, hLc⟩⟩
  obtain ⟨M', hmm', heq⟩ := mo1qfa_embed_mm1qfa step accept M.init
  refine inMM1QFA_of_fintype M' hmm' ⟨ε, h0, h1, fun w hw => ?_, fun w hw => ?_⟩ <;>
    rw [heq w, show subsetWeight accept (moRun step (basisKet M.init) (markedWord w)) =
      M.acceptanceWeight w by simp [OneWayQFA.acceptanceWeight, hd]]
  · exact hL w hw
  · exact hLc w hw

/-- Kraus channel implementing one `MM-1QFA` measurement-and-sink collapse step on `Q ⊕ Bool`,
moving `Sum.inl '' accept → Sum.inr true` and `Sum.inl '' reject → Sum.inr false`. -/
noncomputable def mmCollapseKraus {Q : Type*} [Fintype Q] [DecidableEq Q]
    (accept reject : Finset Q) (hdisj : Disjoint accept reject) : KrausChannel (Q ⊕ Bool) where
  ops :=
    let Knon : Matrix (Q ⊕ Bool) (Q ⊕ Bool) ℂ :=
      Matrix.of fun x y => if x = y ∧ ∃ q ∈ (accept ∪ reject)ᶜ, x = Sum.inl q then 1 else 0
    [Knon, scaledUnit (Sum.inr true) (Sum.inr true) 1, scaledUnit (Sum.inr false) (Sum.inr false) 1] ++
      (accept.toList.map fun q => scaledUnit (Sum.inr true) (Sum.inl q) 1) ++
      (reject.toList.map fun q => scaledUnit (Sum.inr false) (Sum.inl q) 1)
  trace_preserving := by
    have hsink : ∀ (b0 : Bool) (l : List Q),
        (l.map fun q => (scaledUnit (Sum.inr b0) (Sum.inl q) (1 : ℂ))ᴴ *
          scaledUnit (Sum.inr b0) (Sum.inl q) 1).sum =
        (l.map fun q => scaledUnit (Sum.inl q : Q ⊕ Bool) (Sum.inl q) 1).sum := by
      intro b0 l; induction l with
      | nil => simp
      | cons q l ih =>
          simp only [List.map_cons, List.sum_cons, ih]; congr 1
          ext x y; simp [scaledUnit, Matrix.mul_apply, Matrix.conjTranspose_apply]; aesop
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, add_zero, List.map_map, Function.comp_def]
    rw [hsink true, hsink false, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList,
      ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    have hfin : ∀ (s : Finset Q) (f : Q → Matrix (Q ⊕ Bool) (Q ⊕ Bool) ℂ),
        (Multiset.map f s.1).sum = ∑ q ∈ s, f q := fun _ _ => rfl
    have hmat_sum : ∀ (s : Finset Q) (F : Q → Matrix (Q ⊕ Bool) (Q ⊕ Bool) ℂ) (a b : Q ⊕ Bool),
        (∑ q ∈ s, F q) a b = ∑ q ∈ s, F q a b := fun s F a b =>
      Finset.induction (by simp) (fun _ _ ha ih => by simp [ha, ih]) s
    rw [hfin accept, hfin reject]
    ext x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      scaledUnit, Matrix.one_apply]
    rw [hmat_sum accept _ x y, hmat_sum reject _ x y]; simp only [Matrix.of_apply]
    rcases x with q₁ | b₁ <;> rcases y with q₂ | b₂
    · by_cases hq : q₁ = q₂
      · subst hq
        have h1 : (∑ z : Q ⊕ Bool,
            star (if z = Sum.inl q₁ ∧ ∃ q ∈ (accept ∪ reject)ᶜ, z = Sum.inl q then (1 : ℂ) else 0) *
            if z = Sum.inl q₁ ∧ ∃ q ∈ (accept ∪ reject)ᶜ, z = Sum.inl q then 1 else 0) =
            if q₁ ∈ (accept ∪ reject)ᶜ then 1 else 0 := by
          have hpt : ∀ z : Q ⊕ Bool,
              star (if z = Sum.inl q₁ ∧ ∃ q ∈ (accept ∪ reject)ᶜ, z = Sum.inl q then (1 : ℂ) else 0) *
                (if z = Sum.inl q₁ ∧ ∃ q ∈ (accept ∪ reject)ᶜ, z = Sum.inl q then 1 else 0) =
              if z = Sum.inl q₁ then (if q₁ ∈ (accept ∪ reject)ᶜ then (1 : ℂ) else 0) else 0 := fun z => by
            by_cases hz : z = Sum.inl q₁
            · subst hz
              have heq : (∃ q ∈ (accept ∪ reject)ᶜ, q₁ = q) ↔ q₁ ∈ (accept ∪ reject)ᶜ :=
                ⟨fun ⟨_, hq, h⟩ => h ▸ hq, fun h => ⟨q₁, h, rfl⟩⟩
              simp only [Sum.inl.injEq, true_and, heq]; split_ifs <;> norm_num
            · simp [hz]
          rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_ite_eq']; simp
        rw [h1]
        have hsum_id : ∀ s : Finset Q, (∑ q ∈ s, (if (Sum.inl q₁ : Q ⊕ Bool) = Sum.inl q ∧
            (Sum.inl q₁ : Q ⊕ Bool) = Sum.inl q then (1 : ℂ) else 0)) = if q₁ ∈ s then 1 else 0 := fun s => by
          by_cases hmem : q₁ ∈ s
          · rw [Finset.sum_eq_single q₁ (fun q _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]; simp [hmem]
          · rw [Finset.sum_eq_zero (fun q hq => by simp [show q₁ ≠ q from fun h => hmem (h ▸ hq)])]; simp [hmem]
        rw [hsum_id accept, hsum_id reject]
        by_cases hA : q₁ ∈ accept <;> by_cases hR : q₁ ∈ reject
        · exact absurd hR (Finset.disjoint_left.mp hdisj hA)
        all_goals simp [hA, hR, Finset.mem_compl]
      · simp only [Sum.inl.injEq, hq, ↓reduceIte]
        have h1 : ∀ z : Q ⊕ Bool, star (if z = Sum.inl q₁ ∧ ∃ q ∈ (accept ∪ reject)ᶜ, z = Sum.inl q
            then (1 : ℂ) else 0) * (if z = Sum.inl q₂ ∧ ∃ q ∈ (accept ∪ reject)ᶜ, z = Sum.inl q
            then (1 : ℂ) else 0) = 0 := fun z => by by_cases hz : z = Sum.inl q₁ <;> simp [hz, hq]
        have h23 : ∀ s : Finset Q, ∀ q ∈ s, (if q₁ = q ∧ q₂ = q then (1 : ℂ) else 0) = 0 := fun _ q _ => by
          by_cases h : q₁ = q
          · subst h; simp [Ne.symm hq]
          · simp [h]
        rw [Finset.sum_eq_zero fun z _ => h1 z, Finset.sum_eq_zero (h23 accept), Finset.sum_eq_zero (h23 reject)]; simp
    · simp
    · simp
    · cases b₁ <;> cases b₂ <;> simp

/-- Exact block-matrix action of `mmCollapseKraus`. -/
theorem mmCollapseKraus_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (accept reject : Finset Q) (hdisj : Disjoint accept reject)
    (v : Q → ℂ) (acc rej : ℝ) :
    (mmCollapseKraus accept reject hdisj).toCPTP.toLinear
        (Matrix.fromBlocks (pureMat v) 0 0
          (Matrix.diagonal fun b : Bool => if b then (acc : ℂ) else (rej : ℂ))) =
      Matrix.fromBlocks (pureMat (projVec (accept ∪ reject)ᶜ v)) 0 0
        (Matrix.diagonal fun b : Bool =>
          if b then (acc + subsetWeight accept v : ℂ) else (rej + subsetWeight reject v : ℂ)) := by
  change krausSum (mmCollapseKraus accept reject hdisj).ops _ = _
  unfold krausSum mmCollapseKraus
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, List.map_map, Function.comp_def]
  have hsink : ∀ (b0 : Bool) (l : List Q),
      (l.map fun q => scaledUnit (Sum.inr b0) (Sum.inl q) (1 : ℂ) *
        Matrix.fromBlocks (pureMat v) 0 0
          (Matrix.diagonal fun b : Bool => if b then (acc : ℂ) else (rej : ℂ)) *
        (scaledUnit (Sum.inr b0) (Sum.inl q) 1)ᴴ).sum =
      (l.map fun q => scaledUnit (Sum.inr b0 : Q ⊕ Bool) (Sum.inr b0)
        (Complex.normSq (v q) : ℂ)).sum := by
    intro b0 l; induction l with
    | nil => simp
    | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, ih]; congr 1
        ext x y; rcases x with q₁ | b₁ <;> rcases y with q₂ | b₂ <;>
          simp [scaledUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, pureMat]
        cases b₁ <;> cases b₂ <;> cases b0 <;> simp
        all_goals rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
  rw [hsink true, hsink false, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList,
    ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  have hfin : ∀ (s : Finset Q) (f : Q → Matrix (Q ⊕ Bool) (Q ⊕ Bool) ℂ), (Multiset.map f s.1).sum = ∑ q ∈ s, f q :=
    fun _ _ => rfl
  have hmat_sum : ∀ (s : Finset Q) (F : Q → Matrix (Q ⊕ Bool) (Q ⊕ Bool) ℂ) (a b : Q ⊕ Bool),
      (∑ q ∈ s, F q) a b = ∑ q ∈ s, F q a b := fun s F a b =>
    Finset.induction (by simp) (fun _ _ ha ih => by simp [ha, ih]) s
  rw [hfin accept, hfin reject]
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, scaledUnit, Fintype.sum_sum_type]
  rw [hmat_sum accept _ x y, hmat_sum reject _ x y]; simp only [Matrix.of_apply]
  rcases x with q₁ | b₁ <;> rcases y with q₂ | b₂
  · by_cases h1 : q₁ ∈ (accept ∪ reject)ᶜ <;> by_cases h2 : q₂ ∈ (accept ∪ reject)ᶜ
    · have h1' := not_or.mp (by simpa [Finset.mem_compl, Finset.mem_union] using h1)
      have h2' := not_or.mp (by simpa [Finset.mem_compl, Finset.mem_union] using h2)
      simp [projVec, pureMat, h1'.1, h1'.2, h2'.1, h2'.2]
    · have h2' : ¬ (q₂ ∉ accept ∧ q₂ ∉ reject) := fun h => h2 (Finset.mem_compl.mpr (by simp [h]))
      simp [projVec, pureMat, h2', Finset.mem_compl]
    all_goals
      have h1' : ¬ (q₁ ∉ accept ∧ q₁ ∉ reject) := fun h => h1 (Finset.mem_compl.mpr (by simp [h]))
      simp [projVec, pureMat, h1', Finset.mem_compl]
  · simp
  · simp
  · cases b₁ <;> cases b₂ <;> simp [subsetWeight, Complex.ofReal_sum, add_comm]

/-- Embedding an `MM-1QFA` over `Q` into an exact-probability `Mixed 1QFA` over `Q ⊕ Bool`. -/
noncomputable def mm1qfa_embed_mixed1qfa {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (hdisj : Disjoint accept reject) (init : Q) :
    { M' : OneWayQFA (Q ⊕ Bool) α //
      M'.IsMixed ∧
      ∀ w : List α, M'.acceptanceWeight w = measureManyWeight step accept reject init w } :=
  let collapse := (mmCollapseKraus accept reject hdisj).toCPTP
  let step' : TapeSymbol α → CPTPMap (Q ⊕ Bool) := fun a =>
    collapse.comp (CPTPMap.ofUnitary (blockDiagUnitary (step a) 1))
  let M' : OneWayQFA (Q ⊕ Bool) α := ⟨Sum.inl init, .mixed step' {Sum.inr true}⟩
  ⟨M', ⟨_, _, rfl⟩, fun w => by
    have hunit : ∀ (U : Matrix.unitaryGroup Q ℂ) (v : Q → ℂ) (d : Bool → ℂ),
        (CPTPMap.ofUnitary (blockDiagUnitary U 1)).toLinear
          (Matrix.fromBlocks (pureMat v) 0 0 (Matrix.diagonal d)) =
        Matrix.fromBlocks (pureMat (U.val *ᵥ v)) 0 0 (Matrix.diagonal d) := by
      intro U v d
      change krausSum [(blockDiagUnitary U 1).val]
          (Matrix.fromBlocks (pureMat v) 0 0 (Matrix.diagonal d)) = _
      simp only [krausSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ext x y; rcases x with q₁ | b₁ <;> rcases y with q₂ | b₂
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDiagUnitary,
          Matrix.fromBlocks_apply₁₁, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, pureMat, Matrix.of_apply, Matrix.mulVec, dotProduct, star_sum, star_mul,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_; ring
      · simp [Matrix.mul_apply, blockDiagUnitary, Fintype.sum_sum_type]
      · simp [Matrix.mul_apply, blockDiagUnitary, Fintype.sum_sum_type]
      · cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply, blockDiagUnitary, Fintype.sum_sum_type]
    have hrun : ∀ (v : Q → ℂ) (acc rej : ℝ) (ρ : DensityState (Q ⊕ Bool))
        (hmat : ρ.mat = Matrix.fromBlocks (pureMat v) 0 0
          (Matrix.diagonal fun b : Bool => if b then (acc : ℂ) else (rej : ℂ)))
        (xs : List (TapeSymbol α)),
        let out := mmRun step accept reject (v, acc, rej) xs
        (mixedRun step' ρ xs).mat = Matrix.fromBlocks (pureMat out.1) 0 0
          (Matrix.diagonal fun b : Bool => if b then (out.2.1 : ℂ) else (out.2.2 : ℂ)) := by
      intro v acc rej ρ hmat xs; induction xs generalizing v acc rej ρ with
      | nil => exact hmat
      | cons a xs ih =>
          dsimp only [mmRun, mmStep, mixedRun]
          apply ih _ _ _ ((step' a).applyState ρ)
          change collapse.toLinear ((CPTPMap.ofUnitary (blockDiagUnitary (step a) 1)).toLinear ρ.mat) = _
          rw [hmat, hunit, mmCollapseKraus_apply]; simp only [Complex.ofReal_add]
    have hinit_mat : (pureDensity (basisKet (Sum.inl init : Q ⊕ Bool))
        (basisKet_normSq (Sum.inl init))).mat =
        Matrix.fromBlocks (pureMat (basisKet init)) 0 0
          (Matrix.diagonal fun b : Bool => if b then ((0 : ℝ) : ℂ) else ((0 : ℝ) : ℂ)) := by
      ext x y; cases x <;> cases y <;> simp [pureDensity, pureMat, basisKet]
    have hres := hrun (basisKet init) 0 0 _ hinit_mat (markedWord w)
    dsimp only [OneWayQFA.acceptanceWeight, M', DensityState.subsetTrace, measureManyWeight]
    rw [Finset.sum_singleton]
    have hq := congrArg (fun M => M (Sum.inr true) (Sum.inr true)) hres
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, ↓reduceIte] at hq
    rw [hq]; simp⟩

/-- Every `MM-1QFA` language belongs to `Mixed 1QFA`. -/
theorem mm_recognizes_implies_mixed {α : Type*} {L : Set (List α)} (h : InMM1QFA L) :
    InMixed1QFA L := by
  rcases h with ⟨n, M, ⟨step, accept, reject, hdisj, hd⟩, ⟨ε, h0, h1, hL, hLc⟩⟩
  obtain ⟨M', hmix', heq⟩ := mm1qfa_embed_mixed1qfa step accept reject hdisj M.init
  refine inMixed1QFA_of_fintype M' hmix' ⟨ε, h0, h1, fun w hw => ?_, fun w hw => ?_⟩ <;>
    rw [heq w, show measureManyWeight step accept reject M.init w = M.acceptanceWeight w by
      simp [OneWayQFA.acceptanceWeight, hd]]
  · exact hL w hw
  · exact hLc w hw

/-- Embedding any `n`-state probabilistic finite automaton `PFA n α` into an exact-probability
`n`-state `Mixed 1QFA` via stochastic Kraus channels. -/
noncomputable def pfa_embed_mixed1qfa {n : ℕ} {α : Type} (A : PFA n α) :
    { M : OneWayQFA (Fin n) α //
      M.IsMixed ∧ ∀ w : List α, M.acceptanceWeight w = A.acceptProb w } :=
  let initCh := KrausChannel.ofStochastic (fun _ j => A.init j)
    (fun _ j => A.init_stoch.1 j) (fun _ => A.init_stoch.2) |>.toCPTP
  let step : TapeSymbol α → CPTPMap (Fin n)
    | Sum.inr false => initCh
    | Sum.inl c => (KrausChannel.ofStochastic (A.trans c)
        (fun i j => (A.trans_stoch c).1 i j) (fun i => (A.trans_stoch c).2 i)).toCPTP
    | Sum.inr true => CPTPMap.id (Fin n)
  let M : OneWayQFA (Fin n) α := ⟨⟨0, A.states_pos⟩, .mixed step A.accept⟩
  ⟨M, ⟨_, _, rfl⟩, fun w => by
    have hdiag : ∀ (v : Fin n → ℝ) (ρ : DensityState (Fin n))
        (hmat : ρ.mat = Matrix.diagonal (fun i => (v i : ℂ))) (u : List α),
        (mixedRun step ρ (u.map Sum.inl)).mat =
          Matrix.diagonal (fun j => (A.distFrom v u j : ℂ)) := by
      intro v ρ hmat u; induction u generalizing v ρ with
      | nil => exact hmat
      | cons c u ih =>
          simp only [List.map_cons, mixedRun, PFA.distFrom_cons]
          apply ih (PNP.Rabin63ProbAutomataCore.vecMatMul v (A.trans c)) ((step (Sum.inl c)).applyState ρ)
          change (KrausChannel.ofStochastic (A.trans c : Fin n → Fin n → ℝ) _ _).toCPTP.toLinear ρ.mat = _
          rw [hmat, KrausChannel.ofStochastic_diagonal (A.trans c : Fin n → Fin n → ℝ)]
          congr 1; funext j; simp [PNP.Rabin63ProbAutomataCore.vecMatMul, Complex.ofReal_sum]
    have hinit : (pureDensity (basisKet (⟨0, A.states_pos⟩ : Fin n)) (basisKet_normSq _)).mat =
        Matrix.diagonal (fun i => if i = ⟨0, A.states_pos⟩ then (1 : ℂ) else 0) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [pureDensity, pureMat, basisKet]
      · simp [pureDensity, pureMat, basisKet, hij]; intro h; subst h; simp [hij]
    have hstart : ((step (Sum.inr false)).applyState
        (pureDensity (basisKet (⟨0, A.states_pos⟩ : Fin n)) (basisKet_normSq _))).mat =
        Matrix.diagonal (fun j => (A.init j : ℂ)) := by
      change initCh.toLinear _ = _; rw [hinit, KrausChannel.ofStochastic_diagonal]
      congr 1; funext j; simp
    have hfull : (mixedRun step (pureDensity (basisKet M.init) (basisKet_normSq M.init))
        (markedWord w)).mat = Matrix.diagonal (fun j => (A.dist w j : ℂ)) := by
      dsimp only [markedWord, M]
      rw [List.cons_append, mixedRun.eq_2, mixedRun_append, mixedRun.eq_2, mixedRun.eq_1]
      change (mixedRun step _ (w.map Sum.inl)).mat = _
      exact hdiag A.init _ hstart w
    dsimp only [OneWayQFA.acceptanceWeight, M, DensityState.subsetTrace]
    rw [hfull]
    change ∑ q ∈ A.accept, ((Matrix.diagonal fun j => (A.dist w j : ℂ)) q q).re = A.acceptProb w
    simp [PFA.acceptProb]⟩

/-- Every deterministic finite automaton embeds into an exact `{0, 1}`-valued `Mixed 1QFA`. -/
noncomputable def dfa_to_mixed1qfa {Q : Type} {α : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) :
    { M : OneWayQFA (Fin (Fintype.card Q)) α //
      M.IsMixed ∧ ∀ w : List α, M.acceptanceWeight w = by
        classical exact if w ∈ D.accepts then 1 else 0 } :=
  let D' := reindexDFA D
  let p := pfa_embed_mixed1qfa (dfaToPFA D')
  ⟨p.1, p.2.1, fun w => by rw [p.2.2 w, dfaToPFA_acceptProb, reindexDFA_accepts]⟩

/-- Every regular language belongs to `Mixed 1QFA` with error `0`. -/
theorem regular_implies_mixed1qfa {α : Type} {L : Language α} (hL : L.IsRegular) :
    InMixed1QFA L := by
  obtain ⟨Q, hfin, D, hacc⟩ := hL
  let _ : Fintype Q := hfin
  classical
  obtain ⟨M, hmix, heq⟩ := dfa_to_mixed1qfa D
  refine ⟨Fintype.card Q, M, hmix, 0, le_rfl, by norm_num, fun w hw => ?_, fun w hw => ?_⟩
  · rw [heq w, hacc]; split_ifs <;> [norm_num; contradiction]
  · rw [heq w, hacc]; split_ifs <;> [contradiction; norm_num]

/-! ## Section 5: Spectral Frobenius Packing and `Mixed 1QFA = REG` -/

/-- Composed CPTP superoperator corresponding to reading a tape word `xs`. -/
def cptpWordMap {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → CPTPMap Q) : List (TapeSymbol α) → CPTPMap Q
  | [] => CPTPMap.id Q
  | a :: xs => (cptpWordMap step xs).comp (step a)

/-- `mixedRun` equals application of `cptpWordMap`. -/
theorem mixedRun_eq_cptpWordMap {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → CPTPMap Q) (ρ : DensityState Q) (xs : List (TapeSymbol α)) :
    mixedRun step ρ xs = (cptpWordMap step xs).applyState ρ := by
  induction xs generalizing ρ with
  | nil => ext i j; rfl
  | cons a xs ih => rw [mixedRun, ih ((step a).applyState ρ)]; ext i j; rfl

/-- Any positive semidefinite Hermitian matrix `ρ` satisfies `frobNormSq ρ ≤ (ρ.trace.re) ^ 2`. -/
theorem posSemidef_frobNormSq_le_trace_sq {Q : Type*} [Fintype Q] [DecidableEq Q]
    {ρ : Matrix Q Q ℂ} (hρ : ρ.PosSemidef) :
    frobNormSq ρ ≤ (ρ.trace.re) ^ 2 := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix Q Q ℂ)
  let ev := hH.eigenvalues
  have hspec : ρ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hsq : ρᴴ * ρ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH.eq, hspec]
    calc (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
            (Uᴴ * U * Matrix.diagonal (fun i => (ev i : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
          rw [hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          congr 2; ext i; ring
  have htr_eq : ρ.trace = ∑ i : Q, (ev i : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.trace_diagonal]
  have hfrob_eq : (frobNormSq ρ : ℂ) = ∑ i : Q, ((ev i) ^ 2 : ℂ) := by
    rw [frobNormSq_eq_trace_re, hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1,
      Matrix.one_mul, Matrix.trace_diagonal]
  have htr_re : ρ.trace.re = ∑ i : Q, ev i := by simpa using congrArg Complex.re htr_eq
  have hfrob_re : frobNormSq ρ = ∑ i : Q, (ev i) ^ 2 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hfrob_eq
  rw [htr_re, hfrob_re]
  have hnonneg : ∀ i, 0 ≤ ev i := fun i => hρ.eigenvalues_nonneg i
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  have hsingle : ev i * ev i ≤ ∑ j : Q, ev i * ev j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hnonneg i) (hnonneg j)) (Finset.mem_univ i)
  simpa [sq] using hsingle

/-- Spectral split of a traceless Hermitian difference `Δ = ρ₁ - ρ₂ = P - N` with `P, N ≽ 0`,
`Tr(P) = Tr(N)`, and `4 * (Tr P)² ≤ |Q| * ‖Δ‖_F²`. -/
theorem hermitian_trace_zero_split {Q : Type*} [Fintype Q] [DecidableEq Q]
    {Δ : Matrix Q Q ℂ} (hH : Δ.IsHermitian) (htr : Δ.trace = 0) :
    ∃ (P N : Matrix Q Q ℂ),
      P.PosSemidef ∧ N.PosSemidef ∧ Δ = P - N ∧ P.trace = N.trace ∧
      4 * (P.trace.re) ^ 2 ≤ (Fintype.card Q : ℝ) * frobNormSq Δ := by
  let U := (hH.eigenvectorUnitary : Matrix Q Q ℂ)
  let ev := hH.eigenvalues
  have hspec : Δ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hU1 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  let dpos : Q → ℝ := fun i => max (ev i) 0
  let dneg : Q → ℝ := fun i => max (-ev i) 0
  let P : Matrix Q Q ℂ := U * Matrix.diagonal (fun i => (dpos i : ℂ)) * Uᴴ
  let N : Matrix Q Q ℂ := U * Matrix.diagonal (fun i => (dneg i : ℂ)) * Uᴴ
  have hP : P.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => (dpos i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; exact Complex.zero_le_real.mpr (le_max_right _ _)
    exact hd.mul_mul_conjTranspose_same U
  have hN : N.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => (dneg i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; exact Complex.zero_le_real.mpr (le_max_right _ _)
    exact hd.mul_mul_conjTranspose_same U
  have hsub : Δ = P - N := by
    rw [hspec]
    have hdiag : Matrix.diagonal (fun i => (ev i : ℂ)) =
        Matrix.diagonal (fun i => (dpos i : ℂ)) - Matrix.diagonal (fun i => (dneg i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [dpos, dneg, hij]
      have : ev j = max (ev j) 0 - max (-ev j) 0 := by
        rcases le_total 0 (ev j) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      exact_mod_cast this
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
  have htrPN : P.trace = N.trace := by
    have h1 : P.trace - N.trace = Δ.trace := by rw [← Matrix.trace_sub, hsub]
    rw [htr, sub_eq_zero] at h1; exact h1
  have htrP : P.trace.re = ∑ i : Q, dpos i := by
    have h : P.trace = ∑ i : Q, (dpos i : ℂ) := by
      dsimp only [P]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.trace_diagonal]
    simpa using congrArg Complex.re h
  have htrN : N.trace.re = ∑ i : Q, dneg i := by
    have h : N.trace = ∑ i : Q, (dneg i : ℂ) := by
      dsimp only [N]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.trace_diagonal]
    simpa using congrArg Complex.re h
  have hsum_abs : P.trace.re + N.trace.re = ∑ i : Q, |ev i| := by
    rw [htrP, htrN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (ev i) with h | h
    · simp [dpos, dneg, abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -ev i ≤ 0)]
    · simp [dpos, dneg, abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : 0 ≤ -ev i)]
  have hfrob : frobNormSq Δ = ∑ i : Q, (ev i) ^ 2 := by
    have hsq : Δᴴ * Δ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
      conv_lhs => rw [hH.eq, hspec]
      calc (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
              (Uᴴ * U * Matrix.diagonal (fun i => (ev i : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
            rw [hU1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            congr 2; ext i; ring
    have hf : (frobNormSq Δ : ℂ) = ∑ i : Q, ((ev i) ^ 2 : ℂ) := by
      rw [frobNormSq_eq_trace_re, hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1,
        Matrix.one_mul, Matrix.trace_diagonal]
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hf
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
    (fun _ => (1 : ℝ)) (fun i => |ev i|)
  have hcs' : (P.trace.re + N.trace.re) ^ 2 ≤ (Fintype.card Q : ℝ) * frobNormSq Δ := by
    have h1 : (∑ _i : Q, (1 : ℝ) ^ 2) = Fintype.card Q := by simp
    have h2 : (∑ i : Q, |ev i| ^ 2) = frobNormSq Δ := by
      rw [hfrob]; refine Finset.sum_congr rfl fun i _ => sq_abs _
    have h3 : (∑ i : Q, 1 * |ev i|) = P.trace.re + N.trace.re := by simpa using hsum_abs.symm
    rw [h1, h2, h3] at hcs; exact hcs
  have hsame : P.trace.re = N.trace.re := congrArg Complex.re htrPN
  refine ⟨P, N, hP, hN, hsub, htrPN, ?_⟩
  rw [← hsame] at hcs'; linarith

/-- Every `δ`-isolated cut-point language recognized by a `Mixed 1QFA` is regular. -/
theorem mixed1qfa_isolated_regular {Q : Type*} {α : Type} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) {step : TapeSymbol α → CPTPMap Q} {accept : Finset Q}
    (hd : M.dynamics = .mixed step accept) {lam δ : ℝ}
    (hiso : M.IsIsolatedCutPoint lam δ) : Language.IsRegular (M.cutPointLang lam) := by
  rcases hiso with ⟨hδ, hiso_dist⟩
  let L : Language α := M.cutPointLang lam
  have hsep : ∀ w, (w ∈ L → lam + δ ≤ M.acceptanceWeight w) ∧
      (w ∉ L → M.acceptanceWeight w ≤ lam - δ) := by
    intro w; have hd' := hiso_dist w; rw [le_abs'] at hd'; constructor
    · intro hw; have : lam < M.acceptanceWeight w := hw; rcases hd' with h1 | h2 <;> linarith
    · intro hw; have : M.acceptanceWeight w ≤ lam := not_lt.mp hw; rcases hd' with h1 | h2 <;> linarith
  have : Nonempty Q := ⟨M.init⟩
  let ρ0 : DensityState Q := pureDensity (basisKet M.init) (basisKet_normSq M.init)
  let prefState : List α → DensityState Q := fun u =>
    mixedRun step ρ0 (Sum.inr false :: u.map Sum.inl)
  have hwt_split : ∀ u z : List α,
      M.acceptanceWeight (u ++ z) =
        ∑ q ∈ accept, ((cptpWordMap step (z.map Sum.inl ++ [Sum.inr true])).toLinear
          (prefState u).mat q q).re := by
    intro u z
    simp only [OneWayQFA.acceptanceWeight, hd, DensityState.subsetTrace]
    have hmw : markedWord (u ++ z) =
        (Sum.inr false :: u.map Sum.inl) ++ (z.map Sum.inl ++ [Sum.inr true]) := by
      simp [markedWord, List.map_append]
    rw [hmw, mixedRun_append, mixedRun_eq_cptpWordMap]; rfl
  set qcard : ℕ := Fintype.card Q
  have hqpos : 0 < (qcard : ℝ) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (8 * (qcard : ℝ) ^ 3) / (4 * δ))
  have hbucket_bound : (qcard : ℝ) * (2 * (qcard : ℝ) ^ 2 * (2 / (N + 1 : ℝ)) ^ 2) <
      16 * δ ^ 2 := by
    have h1 : Real.sqrt (8 * (qcard : ℝ) ^ 3) < 4 * δ * (N + 1 : ℝ) := by
      have hlt : Real.sqrt (8 * (qcard : ℝ) ^ 3) / (4 * δ) < (N + 1 : ℝ) := hN.trans (by linarith)
      calc Real.sqrt (8 * (qcard : ℝ) ^ 3)
          = (Real.sqrt (8 * (qcard : ℝ) ^ 3) / (4 * δ)) * (4 * δ) := by field_simp
        _ < (N + 1 : ℝ) * (4 * δ) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 4 * δ * (N + 1 : ℝ) := by ring
    have hsq : 8 * (qcard : ℝ) ^ 3 < (4 * δ * (N + 1 : ℝ)) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 * (qcard : ℝ) ^ 3)]
      exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide)
    have hrew : (qcard : ℝ) * (2 * (qcard : ℝ) ^ 2 * (2 / (N + 1 : ℝ)) ^ 2) =
        8 * (qcard : ℝ) ^ 3 / (N + 1 : ℝ) ^ 2 := by field_simp; ring
    rw [hrew, div_lt_iff₀ (by positivity)]
    linarith [show (4 * δ * (N + 1 : ℝ)) ^ 2 = 16 * δ ^ 2 * (N + 1 : ℝ) ^ 2 by ring]
  let bucket : List α → (Q × Q × Bool) → Fin (N + 1) := fun u t =>
    match t.2.2 with
    | true => realBucket 1 N ((prefState u).mat t.1 t.2.1).re
    | false => realBucket 1 N ((prefState u).mat t.1 t.2.1).im
  have hentry : ∀ u i j, |((prefState u).mat i j).re| ≤ 1 ∧ |((prefState u).mat i j).im| ≤ 1 := by
    intro u i j
    have hf := posSemidef_frobNormSq_le_trace_sq (prefState u).posSemidef
    have htr1 : (prefState u).mat.trace.re = 1 := by rw [(prefState u).trace_one]; simp
    rw [htr1, one_pow] at hf
    have hns : Complex.normSq ((prefState u).mat i j) ≤ 1 := by
      have h1 : Complex.normSq ((prefState u).mat i j) ≤
          ∑ j', Complex.normSq ((prefState u).mat i j') :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ j', Complex.normSq ((prefState u).mat i j')) ≤ frobNormSq (prefState u).mat :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
          (Finset.mem_univ i)
      exact (h1.trans h2).trans hf
    rw [Complex.normSq_apply] at hns
    constructor
    · rw [← Real.sqrt_sq_eq_abs, show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((prefState u).mat i j).im])
    · rw [← Real.sqrt_sq_eq_abs, show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((prefState u).mat i j).re])
  have hsame_mn : ∀ u v : List α, bucket u = bucket v → mnSetoid L u v := by
    intro u v hbeq z; by_contra hneq
    have hdiff_acc : 2 * δ ≤ |M.acceptanceWeight (u ++ z) - M.acceptanceWeight (v ++ z)| := by
      have hu := hsep (u ++ z); have hv := hsep (v ++ z)
      by_cases huz : u ++ z ∈ L
      · have hvz : v ++ z ∉ L := fun h => hneq (iff_of_true huz h)
        exact le_trans (by linarith [hu.1 huz, hv.2 hvz]) (le_abs_self _)
      · have hvz : v ++ z ∈ L := by by_contra hvz'; exact hneq (iff_of_false huz hvz')
        exact le_trans (by linarith [hu.2 huz, hv.1 hvz]) (neg_le_abs _)
    let Δ := (prefState u).mat - (prefState v).mat
    have hΔH : Δ.IsHermitian := (prefState u).posSemidef.isHermitian.sub (prefState v).posSemidef.isHermitian
    have hΔtr : Δ.trace = 0 := by rw [Matrix.trace_sub, (prefState u).trace_one, (prefState v).trace_one, sub_self]
    obtain ⟨P, Nmat, hP, hNmat, hsub, htrPN, hquad⟩ := hermitian_trace_zero_split hΔH hΔtr
    let Φ := cptpWordMap step (z.map Sum.inl ++ [Sum.inr true])
    have hΦP := Φ.map_posSemidef hP; have hΦN := Φ.map_posSemidef hNmat
    let aP : ℝ := ∑ q ∈ accept, ((Φ.toLinear P) q q).re
    let aN : ℝ := ∑ q ∈ accept, ((Φ.toLinear Nmat) q q).re
    have haP0 : 0 ≤ aP := Finset.sum_nonneg fun q _ => (posSemidef_diag_nonneg_im_zero hΦP q).1
    have haN0 : 0 ≤ aN := Finset.sum_nonneg fun q _ => (posSemidef_diag_nonneg_im_zero hΦN q).1
    have haPle : aP ≤ P.trace.re := by
      have hle : aP ≤ ∑ q : Q, ((Φ.toLinear P) q q).re :=
        Finset.sum_le_univ_sum_of_nonneg fun q => (posSemidef_diag_nonneg_im_zero hΦP q).1
      have hre : (∑ q : Q, ((Φ.toLinear P) q q).re) = (Φ.toLinear P).trace.re := by
        rw [Matrix.trace, Complex.re_sum]; rfl
      rw [hre, Φ.map_trace] at hle; exact hle
    have haNle : aN ≤ P.trace.re := by
      have hle : aN ≤ ∑ q : Q, ((Φ.toLinear Nmat) q q).re :=
        Finset.sum_le_univ_sum_of_nonneg fun q => (posSemidef_diag_nonneg_im_zero hΦN q).1
      have hre : (∑ q : Q, ((Φ.toLinear Nmat) q q).re) = (Φ.toLinear Nmat).trace.re := by
        rw [Matrix.trace, Complex.re_sum]; rfl
      rw [hre, Φ.map_trace, ← htrPN] at hle; exact hle
    have hdiff_eq : M.acceptanceWeight (u ++ z) - M.acceptanceWeight (v ++ z) = aP - aN := by
      rw [hwt_split u z, hwt_split v z, ← Finset.sum_sub_distrib]
      dsimp only [aP, aN]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Complex.sub_re, ← Matrix.sub_apply, ← Φ.toLinear.map_sub,
        show (prefState u).mat - (prefState v).mat = P - Nmat from hsub,
        Φ.toLinear.map_sub, Matrix.sub_apply, Complex.sub_re]
    have habs_le : |aP - aN| ≤ P.trace.re := by rw [abs_le]; constructor <;> linarith
    have hlow : 16 * δ ^ 2 ≤ (qcard : ℝ) * frobNormSq Δ := by
      have h2δ : 2 * δ ≤ P.trace.re := hdiff_acc.trans (by rw [hdiff_eq]; exact habs_le)
      have hsq : 4 * δ ^ 2 ≤ (P.trace.re) ^ 2 := by nlinarith
      exact (by linarith : 16 * δ ^ 2 ≤ 4 * (P.trace.re) ^ 2).trans hquad
    have hfrob_ub : frobNormSq Δ ≤ 2 * (qcard : ℝ) ^ 2 * (2 / (N + 1 : ℝ)) ^ 2 := by
      unfold frobNormSq
      have hpt : ∀ i j : Q, Complex.normSq (Δ i j) ≤ 2 * (2 / (N + 1 : ℝ)) ^ 2 := by
        intro i j
        have heqRe := congrFun hbeq (i, j, true); have heqIm := congrFun hbeq (i, j, false)
        dsimp [bucket] at heqRe heqIm
        have hre := realBucket_dist zero_lt_one N (hentry u i j).1 (hentry v i j).1 heqRe
        have him := realBucket_dist zero_lt_one N (hentry u i j).2 (hentry v i j).2 heqIm
        rw [Complex.normSq_apply]
        simp only [Δ, Matrix.sub_apply, Complex.sub_re, Complex.sub_im, two_mul, one_add_one_eq_two] at *
        have hs1 : (((prefState u).mat i j).re - ((prefState v).mat i j).re) ^ 2 ≤ (2 / (N + 1 : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hre) 2
        have hs2 : (((prefState u).mat i j).im - ((prefState v).mat i j).im) ^ 2 ≤ (2 / (N + 1 : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using him) 2
        nlinarith
      calc ∑ i : Q, ∑ j : Q, Complex.normSq (Δ i j)
          ≤ ∑ _i : Q, ∑ _j : Q, (2 * (2 / (N + 1 : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = 2 * (qcard : ℝ) ^ 2 * (2 / (N + 1 : ℝ)) ^ 2 := by simp [qcard]; ring
    linarith [(mul_le_mul_of_nonneg_left hfrob_ub (le_of_lt hqpos)).trans_lt hbucket_bound]
  have : Finite (Quotient (mnSetoid L)) := by
    refine Finite.of_injective (fun q : Quotient (mnSetoid L) => bucket q.out) fun q₁ q₂ h => ?_
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, Quotient.eq]
    exact hsame_mn _ _ h
  exact ⟨Quotient (mnSetoid L), Fintype.ofFinite _, myhillNerodeDFA L, myhillNerodeDFA_accepts L⟩

/-- Exact equivalence `Mixed 1QFA = REG` for bounded-error recognition. -/
theorem mixed1qfa_iff_regular {α : Type} (L : Language α) :
    InMixed1QFA L ↔ L.IsRegular := by
  constructor
  · rintro ⟨n, M, ⟨step, accept, hd⟩, ⟨ε, h0, h1, hL, hLc⟩⟩
    have hiso : M.IsIsolatedCutPoint (1 / 2) (1 / 2 - ε) := by
      refine ⟨by linarith, fun w => ?_⟩
      by_cases hw : w ∈ L
      · exact le_trans (by linarith [hL w hw]) (le_abs_self _)
      · exact le_trans (by linarith [hLc w hw]) (neg_le_abs _)
    have hlang : M.cutPointLang (1 / 2) = L := by
      ext w; change (1 / 2 : ℝ) < M.acceptanceWeight w ↔ w ∈ L
      constructor
      · intro hgt; by_contra hw; linarith [hLc w hw]
      · intro hw; linarith [hL w hw]
    rw [← hlang]; exact mixed1qfa_isolated_regular M hd hiso
  · exact regular_implies_mixed1qfa

/-! ## Section 6: Strict Hierarchy `MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG` -/

/-- No finite nonempty language over a nonempty alphabet is recognized by any `MO-1QFA`. -/
theorem finite_nonempty_not_mo1qfa {α : Type*} [Nonempty α] {L : Set (List α)}
    (hfin : L.Finite) (hne : L.Nonempty) : ¬ InMO1QFA L := by
  classical
  rintro ⟨n, M, ⟨step, accept, hd⟩, ⟨ε, hε0, hε1, hL, hLc⟩⟩
  have : Nonempty (Fin n) := ⟨M.init⟩
  let S := hfin.toFinset
  have hSne : S.Nonempty := by obtain ⟨w, hw⟩ := hne; exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image List.length hSne
  have hwL : w ∈ L := hfin.mem_toFinset.mp hwS
  obtain ⟨a⟩ := ‹Nonempty α›
  have hgap : 0 < (1 / 2 - ε) := by linarith
  obtain ⟨k, hkpos, hk⟩ := unitary_pow_close_one (step (Sum.inl a)) hgap
  let w' : List α := w ++ List.replicate k a
  have hw'notin : w' ∉ L := by
    intro hw'; have hle := hwmax w' (hfin.mem_toFinset.mpr hw')
    simp [w', List.length_append, List.length_replicate] at hle; omega
  have h1 : 1 - ε ≤ M.acceptanceWeight w := hL w hwL
  have h2 : M.acceptanceWeight w' ≤ ε := hLc w' hw'notin
  let ψ : Fin n → ℂ := moRun step (basisKet M.init) (Sum.inr false :: w.map Sum.inl)
  have hψnorm : vecNormSq ψ = 1 := by rw [moRun_normSq, basisKet_normSq]
  have hpow : moRun step ψ ((List.replicate k a).map Sum.inl) =
      ((step (Sum.inl a)).val ^ k) *ᵥ ψ := by
    have hpow_gen : ∀ (m : ℕ) (v : Fin n → ℂ),
        moRun step v ((List.replicate m a).map Sum.inl) = ((step (Sum.inl a)).val ^ m) *ᵥ v := by
      intro m; induction m with
      | zero => intro v; simp [moRun]
      | succ m ih =>
          intro v; simp only [List.replicate_succ, List.map_cons, moRun]
          rw [ih ((step (Sum.inl a)).val *ᵥ v), Matrix.mulVec_mulVec, ← pow_succ]
    exact hpow_gen k ψ
  have hm_w : moRun step (basisKet M.init) (markedWord w) = (step (Sum.inr true)).val *ᵥ ψ := by
    change moRun step (basisKet M.init) ((Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true]) = _
    rw [moRun_append]; rfl
  have hm_w' : moRun step (basisKet M.init) (markedWord w') =
      (step (Sum.inr true)).val *ᵥ (((step (Sum.inl a)).val ^ k) *ᵥ ψ) := by
    have hmw' : markedWord w' =
        (Sum.inr false :: w.map Sum.inl) ++ (List.replicate k a).map Sum.inl ++ [Sum.inr true] := by
      simp [markedWord, w', List.map_append, List.append_assoc]
    rw [hmw', moRun_append, moRun_append, hpow]; rfl
  have hdiff : |M.acceptanceWeight w' - M.acceptanceWeight w| ≤
      2 * Real.sqrt (vecNormSq ((((step (Sum.inl a)).val ^ k) - 1) *ᵥ ψ)) := by
    simp only [OneWayQFA.acceptanceWeight, hd, hm_w, hm_w']
    have hn1 : vecNormSq ((step (Sum.inr true)).val *ᵥ (((step (Sum.inl a)).val ^ k) *ᵥ ψ)) ≤ 1 := by
      rw [unitary_mulVec_normSq]
      have hU := unitary_mulVec_normSq (step (Sum.inl a) ^ k) ψ
      have : ((step (Sum.inl a) ^ k : Matrix.unitaryGroup (Fin n) ℂ).val) = (step (Sum.inl a)).val ^ k := by simp
      rw [this] at hU; rw [hU, hψnorm]
    have hn2 : vecNormSq ((step (Sum.inr true)).val *ᵥ ψ) ≤ 1 := by rw [unitary_mulVec_normSq, hψnorm]
    have hs := subsetWeight_diff_le_two_sqrt accept hn1 hn2
    have hsub : (step (Sum.inr true)).val *ᵥ (((step (Sum.inl a)).val ^ k) *ᵥ ψ) -
        (step (Sum.inr true)).val *ᵥ ψ =
        (step (Sum.inr true)).val *ᵥ ((((step (Sum.inl a)).val ^ k) - 1) *ᵥ ψ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    rw [hsub, unitary_mulVec_normSq] at hs; exact hs
  have hbound : 2 * Real.sqrt (vecNormSq ((((step (Sum.inl a)).val ^ k) - 1) *ᵥ ψ)) < 1 - 2 * ε := by
    have hm := mulVec_normSq_le_frobNormSq (((step (Sum.inl a)).val ^ k) - 1) ψ
    rw [hψnorm, mul_one] at hm
    have hlt : Real.sqrt (vecNormSq ((((step (Sum.inl a)).val ^ k) - 1) *ᵥ ψ)) < 1 / 2 - ε :=
      (Real.sqrt_lt' hgap).mpr (hm.trans_lt hk)
    linarith
  have hsep_w : 1 - 2 * ε ≤ |M.acceptanceWeight w' - M.acceptanceWeight w| :=
    (by linarith : 1 - 2 * ε ≤ -(M.acceptanceWeight w' - M.acceptanceWeight w)).trans (neg_le_abs _)
  linarith

/-- Singleton language `{[false]}` over `Bool`. -/
def singletonFalse : Set (List Bool) := { [false] }

/-- Explicit `5`-state exact `MM-1QFA` recognizing `{[false]}` with error `0`. -/
theorem singletonFalse_in_mm1qfa : InMM1QFA singletonFalse := by
  let step : TapeSymbol Bool → Matrix.unitaryGroup (Fin 5) ℂ
    | Sum.inr false => 1
    | Sum.inl false => permUnitary
        { toFun := ![1, 3, 0, 2, 4], invFun := ![2, 0, 3, 1, 4]
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
    | Sum.inl true => permUnitary
        { toFun := ![3, 4, 0, 1, 2], invFun := ![2, 3, 4, 0, 1]
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
    | Sum.inr true => permUnitary
        { toFun := ![3, 2, 0, 1, 4], invFun := ![2, 3, 1, 0, 4]
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
  have hdisj : Disjoint ({2} : Finset (Fin 5)) {3, 4} := by decide
  let M : OneWayQFA (Fin 5) Bool := ⟨0, .measureMany step {2} {3, 4} hdisj⟩
  have hst : ∀ a q r, (step a).val *ᵥ basisKet q = basisKet r →
      mmStep step {2} {3, 4} (basisKet q, 0, 0) a =
        (if r ∈ ({2, 3, 4} : Finset (Fin 5)) then 0 else basisKet r,
         if r = 2 then 1 else 0, if r ∈ ({3, 4} : Finset (Fin 5)) then 1 else 0) := by
    intro a q r hmv
    refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
    · fin_cases r <;> fin_cases x <;> simp [mmStep, hmv, projVec, basisKet]
    · fin_cases r <;> simp [mmStep, hmv, subsetWeight, basisKet]
    · fin_cases r <;> simp [mmStep, hmv, subsetWeight, basisKet]
  have h0 := hst (Sum.inr false) 0 0 (by simp [step])
  have hf := hst (Sum.inl false) 0 1 (by simp [step])
  have he := hst (Sum.inr true) 1 2 (by simp [step])
  have hstep_0_true := hst (Sum.inl true) 0 3 (by simp [step])
  have hstep_1_false := hst (Sum.inl false) 1 3 (by simp [step])
  have hstep_1_true := hst (Sum.inl true) 1 4 (by simp [step])
  have hstep_0_end := hst (Sum.inr true) 0 3 (by simp [step])
  have hdone : ∀ l, mmRun step {2} {3, 4} (0, 0, 1) l = (0, 0, 1) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
        have hz : mmStep step {2} {3, 4} (0, 0, 1) a = (0, 0, 1) := by
          refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_) <;> simp [mmStep, projVec, subsetWeight]
        rw [mmRun.eq_2, hz, ih]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, or_false,
    or_true, ↓reduceIte] at h0 hf he hstep_0_true hstep_1_false hstep_1_true hstep_0_end
  refine ⟨5, M, ⟨_, _, _, _, rfl⟩, 0, le_rfl, by norm_num, fun w hw => ?_, fun w hw => ?_⟩
  · rcases hw with rfl
    simp [OneWayQFA.acceptanceWeight, M, measureManyWeight, markedWord, mmRun, h0, hf, he]
  · dsimp only [OneWayQFA.acceptanceWeight, M, measureManyWeight, markedWord]
    rw [List.cons_append, mmRun.eq_2, h0]
    rcases w with _ | ⟨b, w⟩
    · simp [mmRun, hstep_0_end]
    · cases b
      · rw [List.map_cons, List.cons_append, mmRun.eq_2, hf]
        rcases w with _ | ⟨b2, w2⟩
        · exact False.elim (hw rfl)
        · cases b2 <;> simp [mmRun, hstep_1_false, hstep_1_true, hdone]
      · simp [mmRun, hstep_0_true, hdone]

/-- `{[false]}` is not recognized by any `MO-1QFA`. -/
theorem singletonFalse_not_in_mo1qfa : ¬ InMO1QFA singletonFalse :=
  finite_nonempty_not_mo1qfa (Set.finite_singleton _) ⟨[false], rfl⟩

/-- Language `{a, b}^* a` over `Bool` (`{w | ∃ u, w = u ++ [true]}`). -/
def endsWithTrue : Set (List Bool) := { w | ∃ u, w = u ++ [true] }

/-- `{a, b}^* a` is regular, hence belongs to `Mixed 1QFA`. -/
theorem endsWithTrue_in_mixed1qfa : InMixed1QFA endsWithTrue := by
  let D : DFA Bool Bool := { start := false, step := fun _ b => b, accept := {true} }
  refine regular_implies_mixed1qfa (L := endsWithTrue) ⟨Bool, inferInstance, D, ?_⟩
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  change D.evalFrom D.start w = true ↔ ∃ u, w = u ++ [true]
  induction w using List.reverseRecOn with
  | nil => simp [D]
  | append_singleton u b _ =>
      rw [DFA.evalFrom_of_append]
      cases b with
      | false =>
          simp only [D, DFA.evalFrom]
          constructor
          · intro hf; exact False.elim (Bool.false_ne_true hf)
          · rintro ⟨v, hv⟩; have := congrArg List.getLast? hv; simp at this
      | true => simp [D]

/-- `{a, b}^* a` is NOT recognized by any `MM-1QFA` with bounded error (Kondacs–Watrous 1997). -/
theorem endsWithTrue_not_in_mm1qfa : ¬ InMM1QFA endsWithTrue := by
  rintro ⟨n, M, ⟨step, accept, reject, hdisj, hd⟩, ⟨ε, hε0, hε1, hL, hLc⟩⟩
  let V : Matrix (Fin n) (Fin n) ℂ := (step (Sum.inl true)).val
  let non : Finset (Fin n) := (accept ∪ reject)ᶜ
  let toEuc : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  let ofEuc : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) := fun x => x.ofLp
  have hnorm_eq : ∀ v : Fin n → ℂ, ‖toEuc v‖ ^ 2 = vecNormSq v := fun v => by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => Complex.sq_norm (v i)
  let T_lin : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun x => toEuc (projVec non (V *ᵥ ofEuc x))
      map_add' := fun x y => by ext i; simp [toEuc, ofEuc, projVec, Matrix.mulVec_add]; split_ifs <;> simp
      map_smul' := fun c x => by ext i; simp [toEuc, ofEuc, projVec, Matrix.mulVec_smul] }
  have hTit_add : ∀ j x y, T_lin^[j] (x + y) = T_lin^[j] x + T_lin^[j] y := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro x y; simp only [Function.iterate_succ_apply', ih, T_lin.map_add]
  have hTit_smul : ∀ j (c : ℂ) x, T_lin^[j] (c • x) = c • T_lin^[j] x := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro c x; simp only [Function.iterate_succ_apply', ih, T_lin.map_smul]
  let Enon : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    { carrier := { x | ∀ q ∉ non, x.ofLp q = 0 }
      add_mem' := fun hx hy q hq => by simp [hx q hq, hy q hq]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hx q hq => by simp [hx q hq] }
  have hproj_add : ∀ x y : EuclideanSpace ℂ (Fin n),
      projVec (accept ∪ reject) (V *ᵥ ofEuc x) = 0 →
      projVec (accept ∪ reject) (V *ᵥ ofEuc y) = 0 →
      projVec (accept ∪ reject) (V *ᵥ ofEuc (x + y)) = 0 := fun x y hx hy => by
    ext q; have h1 := congrFun hx q; have h2 := congrFun hy q
    dsimp only [Pi.zero_apply, projVec] at h1 h2 ⊢
    by_cases hm : q ∈ accept ∪ reject
    · simp only [hm, ↓reduceIte] at h1 h2 ⊢
      rw [show ofEuc (x + y) = ofEuc x + ofEuc y from rfl, Matrix.mulVec_add, Pi.add_apply, h1, h2, add_zero]
    · simp [hm]
  have hproj_smul : ∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin n)),
      projVec (accept ∪ reject) (V *ᵥ ofEuc x) = 0 →
      projVec (accept ∪ reject) (V *ᵥ ofEuc (c • x)) = 0 := fun c x hx => by
    ext q; have h1 := congrFun hx q; dsimp only [Pi.zero_apply, projVec] at h1 ⊢
    by_cases hm : q ∈ accept ∪ reject
    · simp only [hm, ↓reduceIte] at h1 ⊢
      rw [show ofEuc (c • x) = c • ofEuc x from rfl, Matrix.mulVec_smul, Pi.smul_apply, h1, smul_zero]
    · simp [hm]
  let W : ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun k =>
    { carrier := { x | x ∈ Enon ∧ ∀ j < k, projVec (accept ∪ reject) (V *ᵥ ofEuc (T_lin^[j] x)) = 0 }
      add_mem' := fun hx hy => ⟨Enon.add_mem hx.1 hy.1, fun j hj =>
        by rw [hTit_add]; exact hproj_add _ _ (hx.2 j hj) (hy.2 j hj)⟩
      zero_mem' := ⟨Enon.zero_mem, fun j _ => by ext q; simp [ofEuc, projVec]⟩
      smul_mem' := fun c _ hx => ⟨Enon.smul_mem c hx.1, fun j hj =>
        by rw [hTit_smul]; exact hproj_smul c _ (hx.2 j hj)⟩ }
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    { carrier := { x | x ∈ Enon ∧ ∀ j : ℕ, projVec (accept ∪ reject) (V *ᵥ ofEuc (T_lin^[j] x)) = 0 }
      add_mem' := fun hx hy => ⟨Enon.add_mem hx.1 hy.1, fun j =>
        by rw [hTit_add]; exact hproj_add _ _ (hx.2 j) (hy.2 j)⟩
      zero_mem' := ⟨Enon.zero_mem, fun j => by ext q; simp [ofEuc, projVec]⟩
      smul_mem' := fun c _ hx => ⟨Enon.smul_mem c hx.1, fun j =>
        by rw [hTit_smul]; exact hproj_smul c _ (hx.2 j)⟩ }
  have hW_anti : ∀ k, W (k + 1) ≤ W k := fun k x hx => ⟨hx.1, fun j hj => hx.2 j (Nat.lt_succ_of_lt hj)⟩
  have hW_stab : ∃ k ≤ n, W k = W (k + 1) := by
    by_contra hnone; push Not at hnone
    have hlt : ∀ k ≤ n, Module.finrank ℂ (W (k + 1)) < Module.finrank ℂ (W k) := by
      intro k hk; have hne' := hnone k hk; by_contra hge
      exact hne' (Submodule.eq_of_le_of_finrank_eq (hW_anti k)
        (le_antisymm (Submodule.finrank_mono (hW_anti k)) (not_lt.mp hge))).symm
    have hdec : ∀ k ≤ n + 1, Module.finrank ℂ (W k) + k ≤ Module.finrank ℂ (W 0) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih => have h1 := hlt k (by omega); have h2 := ih (by omega); omega
    have h0le : Module.finrank ℂ (W 0) ≤ n := by
      simpa [finrank_euclideanSpace] using Submodule.finrank_le (W 0)
    have hfinal := hdec (n + 1) le_rfl; omega
  obtain ⟨k0, hk0_le, hk0⟩ := hW_stab
  have hT_W : ∀ x ∈ W k0, T_lin x ∈ W k0 := by
    intro x hx; rw [hk0] at hx
    refine ⟨fun q hq => by simp [T_lin, toEuc, projVec, hq], fun j hj => ?_⟩
    simpa [Function.iterate_succ_apply] using hx.2 (j + 1) (Nat.succ_lt_succ hj)
  have hU_eq_Wk0 : U = W k0 := by
    apply le_antisymm
    · exact fun x hx => ⟨hx.1, fun j _ => hx.2 j⟩
    · intro x hx; refine ⟨hx.1, fun j => ?_⟩
      have hiter : ∀ m : ℕ, T_lin^[m] x ∈ W k0 := fun m => by
        induction m with | zero => exact hx | succ m ih => rw [Function.iterate_succ_apply']; exact hT_W _ ih
      have hm := hiter j; rw [hk0] at hm; simpa using hm.2 0 (Nat.zero_lt_succ k0)
  have hU_eq_Wn : U = W n := by
    apply le_antisymm
    · exact fun x hx => ⟨hx.1, fun j _ => hx.2 j⟩
    · rw [hU_eq_Wk0]
      have hanti : ∀ a b, a ≤ b → W b ≤ W a := fun a b hab => by
        induction hab with | refl => exact le_rfl | step _ ih => exact (hW_anti _).trans ih
      exact hanti k0 n hk0_le
  have hT_U : ∀ u ∈ U, T_lin u ∈ U ∧ ‖T_lin u‖ = ‖u‖ := by
    intro u hu
    have hTu : T_lin u ∈ U := by rw [hU_eq_Wk0]; exact hT_W u (by rw [← hU_eq_Wk0]; exact hu)
    refine ⟨hTu, ?_⟩
    have heq : ofEuc (T_lin u) = V *ᵥ ofEuc u := by
      ext q; by_cases hq : q ∈ non
      · simp [T_lin, toEuc, ofEuc, projVec, hq]
      · have hqr : q ∈ accept ∪ reject := not_not.mp (mt Finset.mem_compl.mpr hq)
        have hz := congrFun (hu.2 0) q; simp only [projVec, hqr, ↓reduceIte, Pi.zero_apply] at hz
        simp [T_lin, toEuc, ofEuc, projVec, hq, hz.symm]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hns : ∀ x : EuclideanSpace ℂ (Fin n), (∑ i, ‖x.ofLp i‖ ^ 2) = vecNormSq x.ofLp :=
      fun x => Finset.sum_congr rfl fun i _ => Complex.sq_norm _
    rw [hns, hns, show (T_lin u).ofLp = ofEuc (T_lin u) from rfl, heq,
      unitary_mulVec_normSq (step (Sum.inl true)) u.ofLp]
  have hTU_it : ∀ (m : ℕ) (u : EuclideanSpace ℂ (Fin n)), u ∈ U → T_lin^[m] u ∈ U ∧ ‖T_lin^[m] u‖ = ‖u‖ := by
    intro m u hu; induction m with
    | zero => exact ⟨hu, rfl⟩
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hT_U (T_lin^[m] u) ih.1
        exact ⟨h1.1, h1.2.trans ih.2⟩
  have hU_surj : ∀ z ∈ U, ∃ u ∈ U, T_lin u = z := by
    let TU : U →ₗ[ℂ] U :=
      { toFun := fun u => ⟨T_lin u.1, (hT_U u.1 u.2).1⟩
        map_add' := fun u v => Subtype.ext (T_lin.map_add u.1 v.1)
        map_smul' := fun c u => Subtype.ext (T_lin.map_smul c u.1) }
    have hinj : Function.Injective TU := by
      intro u₁ u₂ h
      have hdiff : T_lin (u₁.1 - u₂.1) = 0 := by
        have hval : T_lin u₁.1 = T_lin u₂.1 := congrArg (fun z : U => z.1) h
        rw [T_lin.map_sub, hval, sub_self]
      have hn : ‖u₁.1 - u₂.1‖ = 0 := by rw [← (hT_U _ (U.sub_mem u₁.2 u₂.2)).2, hdiff, norm_zero]
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))
    intro z hz; obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨z, hz⟩
    exact ⟨u.1, u.2, Subtype.ext_iff.mp hu⟩
  let D : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Enon ⊓ Uᗮ
  have hT_D : ∀ d ∈ D, T_lin d ∈ D := by
    intro d hdD; refine ⟨fun q hq => by simp [T_lin, toEuc, projVec, hq], ?_⟩
    change T_lin d ∈ Uᗮ; rw [Submodule.mem_orthogonal]; intro z hz; obtain ⟨u, hu, rfl⟩ := hU_surj z hz
    have hTu_eq : (T_lin u).ofLp = V *ᵥ u.ofLp := by
      ext q; by_cases hq : q ∈ non
      · simp [T_lin, toEuc, ofEuc, projVec, hq]
      · have hqr : q ∈ accept ∪ reject := not_not.mp (mt Finset.mem_compl.mpr hq)
        have hz0 := congrFun (hu.2 0) q; simp only [projVec, hqr, ↓reduceIte, Pi.zero_apply] at hz0
        simp [T_lin, toEuc, ofEuc, projVec, hq, hz0.symm]
    have hV : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (step (Sum.inl true)).prop
    have hinner_eq : inner ℂ (T_lin u) (T_lin d) = inner ℂ u d := by
      have h1 : inner ℂ (T_lin u) (T_lin d) = star (T_lin u).ofLp ⬝ᵥ (T_lin d).ofLp := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have h2 : star (T_lin u).ofLp ⬝ᵥ (T_lin d).ofLp = star (V *ᵥ u.ofLp) ⬝ᵥ (V *ᵥ d.ofLp) := by
        rw [hTu_eq]; refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q ∈ non
        · simp [T_lin, toEuc, ofEuc, projVec, hq]
        · have hqr : q ∈ accept ∪ reject := not_not.mp (mt Finset.mem_compl.mpr hq)
          have hz0 := congrFun (hu.2 0) q
          simp only [projVec, hqr, ↓reduceIte, Pi.zero_apply, ofEuc, Function.iterate_zero_apply] at hz0
          rw [Pi.star_apply, hz0]; simp
      have h3 : star (V *ᵥ u.ofLp) ⬝ᵥ (V *ᵥ d.ofLp) = star u.ofLp ⬝ᵥ d.ofLp := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      have h4 : star u.ofLp ⬝ᵥ d.ofLp = inner ℂ u d := by simp [PiLp.inner_apply, dotProduct, mul_comm]
      exact h1.trans (h2.trans (h3.trans h4))
    rw [hinner_eq]; exact (Submodule.mem_orthogonal U d).mp hdD.2 u hu
  have hTD_it : ∀ (m : ℕ) (d : EuclideanSpace ℂ (Fin n)), d ∈ D → T_lin^[m] d ∈ D := fun m d hd =>
    Nat.rec hd (fun _ hm => by rw [Function.iterate_succ_apply']; exact hT_D _ hm) m
  have hT_step_norm : ∀ x : EuclideanSpace ℂ (Fin n),
      ‖T_lin x‖ ^ 2 + vecNormSq (projVec (accept ∪ reject) (V *ᵥ x.ofLp)) = ‖x‖ ^ 2 := by
    intro x
    change ‖toEuc (projVec non (V *ᵥ x.ofLp))‖ ^ 2 +
        vecNormSq (projVec (accept ∪ reject) (V *ᵥ x.ofLp)) = ‖x‖ ^ 2
    rw [hnorm_eq, vecNormSq_projVec, vecNormSq_projVec, show non = (accept ∪ reject)ᶜ from rfl,
      add_comm, subsetWeight_add_compl, unitary_mulVec_normSq (step (Sum.inl true)), ← hnorm_eq]
  have hT_le : ∀ (m : ℕ) (x : EuclideanSpace ℂ (Fin n)), ‖T_lin^[m] x‖ ≤ ‖x‖ := fun m x => by
    have h1 : ∀ j, ‖T_lin^[j + 1] x‖ ≤ ‖T_lin^[j] x‖ := fun j => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Function.iterate_succ_apply']
      linarith [hT_step_norm (T_lin^[j] x), vecNormSq_nonneg (projVec (accept ∪ reject) (V *ᵥ (T_lin^[j] x).ofLp))]
    induction m with | zero => exact le_rfl | succ m ih => exact (h1 m).trans ih
  have hD_strict : ∀ d ∈ D, d ≠ 0 → ‖T_lin^[n] d‖ < ‖d‖ := by
    intro d hdD hd0
    have hle : ∀ j, ‖T_lin^[j + 1] d‖ ≤ ‖T_lin^[j] d‖ := fun j => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Function.iterate_succ_apply']
      linarith [hT_step_norm (T_lin^[j] d), vecNormSq_nonneg (projVec (accept ∪ reject) (V *ᵥ (T_lin^[j] d).ofLp))]
    have hanti : ∀ a b, a ≤ b → ‖T_lin^[b] d‖ ≤ ‖T_lin^[a] d‖ := fun a b hab => by
      induction hab with | refl => exact le_rfl | step _ ih => exact (hle _).trans ih
    refine lt_of_le_of_ne (hanti 0 n (Nat.zero_le _)) fun heq => ?_
    have hall : ∀ j < n, projVec (accept ∪ reject) (V *ᵥ (T_lin^[j] d).ofLp) = 0 := by
      intro j hj
      have hj0 : ‖T_lin^[j] d‖ ≤ ‖T_lin^[n] d‖ := (hanti 0 j (Nat.zero_le _)).trans_eq heq.symm
      have hsqj : ‖T_lin^[j + 1] d‖ = ‖T_lin^[j] d‖ := by linarith [hle j, hanti (j + 1) n hj, hj0]
      have hs := hT_step_norm (T_lin^[j] d)
      rw [← Function.iterate_succ_apply' T_lin j d, hsqj] at hs
      have hz : vecNormSq (projVec (accept ∪ reject) (V *ᵥ (T_lin^[j] d).ofLp)) = 0 := by linarith
      ext q; exact Complex.normSq_eq_zero.mp (le_antisymm
        ((Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ q)).trans_eq hz)
        (Complex.normSq_nonneg _))
    exact hd0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal U d).mp hdD.2 d
      (by rw [hU_eq_Wn]; exact ⟨hdD.1, hall⟩)))
  have hD_pow : ∃ m0 : ℕ, 0 < m0 ∧ ∀ d ∈ D, ‖T_lin^[m0] d‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    by_cases hbot : D = ⊥
    · refine ⟨1, zero_lt_one, fun d hd => ?_⟩; rw [hbot, Submodule.mem_bot] at hd; subst hd; simp
    · have hneD : ∃ d₀ ∈ D, d₀ ≠ 0 := by by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr h)
      obtain ⟨d₀, hd₀D, hd₀0⟩ := hneD
      let S_D : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere 0 1 ∩ (D : Set _)
      have hS_compact : IsCompact S_D :=
        (isCompact_sphere 0 1).inter_right D.closed_of_finiteDimensional
      have hS_ne : S_D.Nonempty := ⟨(((‖d₀‖ : ℝ)⁻¹ : ℂ)) • d₀,
        by simp [norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd₀0)],
        D.smul_mem _ hd₀D⟩
      have hcont : ∀ m : ℕ, Continuous (fun x : EuclideanSpace ℂ (Fin n) => T_lin^[m] x) := fun m => by
        induction m with
        | zero => exact continuous_id
        | succ m ih =>
            simpa only [Function.iterate_succ_apply', Function.comp_def] using
              T_lin.continuous_of_finiteDimensional.comp ih
      obtain ⟨x_max, hx_mem, hxmax⟩ := hS_compact.exists_isMaxOn hS_ne (hcont n).norm.continuousOn
      set c : ℝ := ‖T_lin^[n] x_max‖
      have hc0 : 0 ≤ c := norm_nonneg _
      have hc1 : c < 1 := by
        have hx1 : ‖x_max‖ = 1 := by simpa [S_D, Metric.mem_sphere] using hx_mem.1
        have hx0 : x_max ≠ 0 := fun h => by rw [h, norm_zero] at hx1; norm_num at hx1
        simpa [c, hx1] using hD_strict x_max hx_mem.2 hx0
      have hscale : ∀ d ∈ D, ‖T_lin^[n] d‖ ≤ c * ‖d‖ := fun d hdD => by
        by_cases hd0 : d = 0
        · simp [hd0]
        · have hn0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
          have huS : (((‖d‖ : ℝ)⁻¹ : ℂ)) • d ∈ S_D :=
            ⟨by simp [norm_smul, Complex.norm_real, inv_mul_cancel₀ hn0], D.smul_mem _ hdD⟩
          have hum : ‖T_lin^[n] ((((‖d‖ : ℝ)⁻¹ : ℂ)) • d)‖ ≤ c := hxmax huS
          rw [hTit_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm] at hum
          calc ‖T_lin^[n] d‖ = ‖d‖ * (‖d‖⁻¹ * ‖T_lin^[n] d‖) := (mul_inv_cancel_left₀ hn0 _).symm
            _ ≤ ‖d‖ * c := mul_le_mul_of_nonneg_left hum (norm_nonneg d)
            _ = c * ‖d‖ := mul_comm _ _
      have hnpos : 0 < n := by
        by_contra hn0; have : n = 0 := Nat.eq_zero_of_not_pos hn0; subst this; exact Fin.elim0 M.init
      obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < Real.sqrt (1 / 2) by positivity) hc1
      refine ⟨(r + 1) * n, by positivity, fun d hdD => ?_⟩
      have hiter_c : ∀ k : ℕ, ∀ d ∈ D, ‖T_lin^[k * n] d‖ ≤ c ^ k * ‖d‖ := fun k => by
        induction k with
        | zero => intro d _; simp
        | succ k ih =>
            intro d hdD
            have hDk : T_lin^[k * n] d ∈ D := hTD_it (k * n) d hdD
            rw [show (k + 1) * n = n + k * n by ring, Function.iterate_add_apply]
            exact (hscale _ hDk).trans ((mul_le_mul_of_nonneg_left (ih d hdD) hc0).trans_eq (by ring))
      have hrle : c ^ (r + 1) ≤ Real.sqrt (1 / 2) :=
        (pow_le_pow_of_le_one hc0 (le_of_lt hc1) (Nat.le_succ r)).trans (le_of_lt hr)
      have hmul := (hiter_c (r + 1) d hdD).trans (mul_le_mul_of_nonneg_right hrle (norm_nonneg d))
      calc ‖T_lin^[(r + 1) * n] d‖ ^ 2 ≤ (Real.sqrt (1 / 2) * ‖d‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hmul 2
        _ = (1 / 2 : ℝ) * ‖d‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨m0, hm0_pos, hm0⟩ := hD_pow
  let δ : ℝ := 1 / 2 - ε
  have hδ : 0 < δ := by simp only [δ]; linarith
  let η : ℝ := min (1 / 2) (δ / 4)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hrun_true : ∀ (ψ : EuclideanSpace ℂ (Fin n)) (a0 r0 : ℝ) (k : ℕ),
      mmRun step accept reject (ψ.ofLp, a0, r0) ((List.replicate k true).map Sum.inl) =
        ((T_lin^[k] ψ).ofLp,
         (mmRun step accept reject (ψ.ofLp, a0, r0) ((List.replicate k true).map Sum.inl)).2.1,
         (mmRun step accept reject (ψ.ofLp, a0, r0) ((List.replicate k true).map Sum.inl)).2.2) := by
    intro ψ a0 r0 k; induction k generalizing ψ a0 r0 with
    | zero => simp [mmRun]
    | succ k ih =>
        simp only [List.replicate_succ, List.map_cons, mmRun, mmStep]
        have hih := ih (T_lin ψ) (a0 + subsetWeight accept (V *ᵥ ψ.ofLp))
          (r0 + subsetWeight reject (V *ᵥ ψ.ofLp))
        have hT : (T_lin ψ).ofLp = projVec (accept ∪ reject)ᶜ ((step (Sum.inl true)).val *ᵥ ψ.ofLp) := rfl
        rw [← hT, hih]; rw [Function.iterate_succ_apply T_lin]
  have htele : ∀ (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ∈ Enon) (k : ℕ),
      (mmRun step accept reject (ψ.ofLp, 0, 0) ((List.replicate k true).map Sum.inl)).2.1 ≤
        ‖ψ - U.starProjection ψ‖ ^ 2 := by
    intro ψ hψ k
    let u := U.starProjection ψ; let d := ψ - u
    have huU : u ∈ U := (U.orthogonalProjectionOnto ψ).2
    have hsplit : ψ = u + d := by simp [d]
    have hdD : d ∈ D := ⟨Enon.sub_mem hψ huU.1, U.sub_starProjection_mem_orthogonal ψ⟩
    have hrec_acc : ∀ k : ℕ,
        (mmRun step accept reject (ψ.ofLp, 0, 0) ((List.replicate k true).map Sum.inl)).2.1 ≤
          ‖d‖ ^ 2 - ‖T_lin^[k] d‖ ^ 2 := by
      intro k; induction k with
      | zero => simp [mmRun]
      | succ k ih =>
          have hrew : ((List.replicate (k + 1) true).map Sum.inl : List (TapeSymbol Bool)) =
              (List.replicate k true).map Sum.inl ++ [Sum.inl true] := by
            rw [List.replicate_succ', List.map_append]; rfl
          rw [hrew, mmRun_append, hrun_true ψ 0 0 k]
          simp only [mmRun, mmStep]
          have hTlin : T_lin^[k] ψ = T_lin^[k] u + T_lin^[k] d := by rw [hsplit, hTit_add]
          have hhalt_u : projVec (accept ∪ reject) (V *ᵥ (T_lin^[k] u).ofLp) = 0 := huU.2 k
          have hacc_eq : subsetWeight accept (V *ᵥ (T_lin^[k] ψ).ofLp) =
              subsetWeight accept (V *ᵥ (T_lin^[k] d).ofLp) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqu := congrFun hhalt_u q
            simp only [projVec, Finset.mem_union, hq, true_or, ↓reduceIte, Pi.zero_apply] at hqu
            have hqadd : (V *ᵥ (T_lin^[k] ψ).ofLp) q =
                (V *ᵥ (T_lin^[k] u).ofLp) q + (V *ᵥ (T_lin^[k] d).ofLp) q := by
              rw [hTlin]; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
            rw [hqadd, hqu, zero_add]
          rw [hacc_eq]
          have hdrop : subsetWeight accept (V *ᵥ (T_lin^[k] d).ofLp) ≤
              ‖T_lin^[k] d‖ ^ 2 - ‖T_lin^[k + 1] d‖ ^ 2 := by
            have hs := hT_step_norm (T_lin^[k] d); rw [← Function.iterate_succ_apply' T_lin k d] at hs
            have hle : subsetWeight accept (V *ᵥ (T_lin^[k] d).ofLp) ≤
                vecNormSq (projVec (accept ∪ reject) (V *ᵥ (T_lin^[k] d).ofLp)) := by
              rw [vecNormSq_projVec, subsetWeight_union_disjoint hdisj]
              linarith [subsetWeight_nonneg reject (V *ᵥ (T_lin^[k] d).ofLp)]
            linarith
          linarith
    exact (hrec_acc k).trans (by linarith [sq_nonneg ‖T_lin^[k] d‖])
  let K : ℕ := Nat.floor (2 / η ^ 2) + 2
  let seq : ℕ → List Bool := Nat.rec [false] fun _ acc => acc ++ List.replicate m0 true ++ [false]
  have hseq_notin : ∀ i, seq i ∉ endsWithTrue := by
    intro i ⟨u, hu⟩; have hlast := congrArg List.getLast? hu
    cases i <;> simp [seq, List.append_assoc] at hlast
  let cfg : List Bool → (Fin n → ℂ) × ℝ × ℝ := fun w =>
    mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)
  have hcfg_le1 : ∀ u : List Bool, ‖toEuc (cfg u).1‖ ^ 2 ≤ 1 := fun u => by
    rw [hnorm_eq]
    have hinv := mmRun_invariant step hdisj (basisKet M.init, 0, 0) (Sum.inr false :: u.map Sum.inl)
    dsimp only at hinv; rw [basisKet_normSq] at hinv
    change vecNormSq (cfg u).1 + (cfg u).2.1 + (cfg u).2.2 = 1 + 0 + 0 ∧ 0 ≤ (cfg u).2.1 ∧ 0 ≤ (cfg u).2.2 at hinv
    linarith
  have hcfg_Enon : ∀ w : List Bool, toEuc (cfg w).1 ∈ Enon := fun w => by
    have hcons : ∀ xs : List (TapeSymbol Bool), xs ≠ [] →
        ∀ c0 : (Fin n → ℂ) × ℝ × ℝ, toEuc (mmRun step accept reject c0 xs).1 ∈ Enon := by
      intro xs hne c0; induction xs using List.reverseRecOn with
      | nil => exact absurd rfl hne
      | append_singleton xs x _ =>
          rw [mmRun_append, mmRun.eq_2, mmRun.eq_1]; dsimp only [mmStep]; intro q hq
          simp only [toEuc, projVec, ite_eq_right_iff]; intro hq'; exact absurd hq' hq
    exact hcons _ (by simp) _
  have hno_small_d : ∃ i ≤ K, ‖toEuc (cfg (seq i)).1 - U.starProjection (toEuc (cfg (seq i)).1)‖ < η := by
    by_contra hall; push Not at hall
    have hdrop : ∀ i ≤ K, ‖toEuc (cfg (seq (i + 1))).1‖ ^ 2 ≤ ‖toEuc (cfg (seq i)).1‖ ^ 2 - η ^ 2 / 2 := by
      intro i hi
      let ψ := toEuc (cfg (seq i)).1; let u := U.starProjection ψ; let d := ψ - u
      have huU : u ∈ U := (U.orthogonalProjectionOnto ψ).2
      have hdD : d ∈ D := ⟨Enon.sub_mem (hcfg_Enon (seq i)) huU.1, U.sub_starProjection_mem_orthogonal ψ⟩
      have hsplit : ψ = u + d := by simp [d]
      have hψ_sq : ‖ψ‖ ^ 2 = ‖u‖ ^ 2 + ‖d‖ ^ 2 := by
        simpa [← hsplit, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u d
          ((Submodule.mem_orthogonal U d).mp hdD.2 u huU)
      have hnext_seq : Sum.inr false :: (seq (i + 1)).map Sum.inl =
          (Sum.inr false :: (seq i).map Sum.inl) ++ (List.replicate m0 true).map Sum.inl ++ [Sum.inl false] := by
        simp [seq, List.map_append, List.append_assoc]
      have hmid_vec : (mmRun step accept reject (cfg (seq i)) ((List.replicate m0 true).map Sum.inl)).1 =
          (T_lin^[m0] ψ).ofLp := congrArg Prod.fst (hrun_true ψ (cfg (seq i)).2.1 (cfg (seq i)).2.2 m0)
      have hTψ_sq : ‖T_lin^[m0] ψ‖ ^ 2 = ‖T_lin^[m0] u‖ ^ 2 + ‖T_lin^[m0] d‖ ^ 2 := by
        have hu' : T_lin^[m0] u ∈ U := (hTU_it m0 u huU).1
        have hd' : T_lin^[m0] d ∈ D := hTD_it m0 d hdD
        rw [hsplit, hTit_add]
        simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          ((Submodule.mem_orthogonal U _).mp hd'.2 _ hu')
      have hTu_eq : ‖T_lin^[m0] u‖ ^ 2 = ‖u‖ ^ 2 := congrArg (· ^ 2) (hTU_it m0 u huU).2
      have hfalse_le : ‖toEuc (cfg (seq (i + 1))).1‖ ^ 2 ≤ ‖T_lin^[m0] ψ‖ ^ 2 := by
        rw [hnorm_eq]; simp only [cfg]
        have hfst : ∀ c a, (mmRun step accept reject c [a]).1 = projVec (accept ∪ reject)ᶜ ((step a).val *ᵥ c.1) :=
          fun _ _ => rfl
        rw [hnext_seq, mmRun_append, mmRun_append,
          show mmRun step accept reject (basisKet M.init, 0, 0)
            (Sum.inr false :: (seq i).map Sum.inl) = cfg (seq i) from rfl, hfst, hmid_vec, vecNormSq_projVec]
        calc subsetWeight (accept ∪ reject)ᶜ ((step (Sum.inl false)).val *ᵥ (T_lin^[m0] ψ).ofLp)
            ≤ vecNormSq ((step (Sum.inl false)).val *ᵥ (T_lin^[m0] ψ).ofLp) := subsetWeight_le_vecNormSq _ _
          _ = vecNormSq (T_lin^[m0] ψ).ofLp := unitary_mulVec_normSq _ _
          _ = ‖T_lin^[m0] ψ‖ ^ 2 := (hnorm_eq _).symm
      have hd_lb : η ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (le_of_lt hη) (hall i hi) 2
      linarith [hfalse_le, hTψ_sq, hTu_eq, hψ_sq, hm0 d hdD, hd_lb]
    have htele_drop : ∀ k ≤ K + 1, ‖toEuc (cfg (seq k)).1‖ ^ 2 + (k : ℝ) * (η ^ 2 / 2) ≤ 1 := by
      intro k hk; induction k with
      | zero => rw [Nat.cast_zero, zero_mul, add_zero]; exact hcfg_le1 (seq 0)
      | succ k ih => have h1 := hdrop k (by omega); have h2 := ih (by omega); push_cast; linarith
    have hK := htele_drop (K + 1) le_rfl
    have hK_lt : 2 < ((K + 1 : ℕ) : ℝ) * η ^ 2 := by
      have hfl : 2 / η ^ 2 < ((K + 1 : ℕ) : ℝ) := by
        dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (2 / η ^ 2)]
      calc 2 = (2 / η ^ 2) * η ^ 2 := by field_simp
        _ < ((K + 1 : ℕ) : ℝ) * η ^ 2 := mul_lt_mul_of_pos_right hfl (by positivity)
    linarith [sq_nonneg ‖toEuc (cfg (seq (K + 1))).1‖]
  obtain ⟨i, _, hi⟩ := hno_small_d
  let w := seq i; have hw_notin : w ∉ endsWithTrue := hseq_notin i
  let ψ := toEuc (cfg w).1; let u := U.starProjection ψ; let d := ψ - u
  have huU : u ∈ U := (U.orthogonalProjectionOnto ψ).2; have hd_norm : ‖d‖ < η := hi
  have : Nonempty (Fin n) := ⟨M.init⟩
  obtain ⟨k, hkpos, hk⟩ := unitary_pow_close_one (step (Sum.inl true)) hη
  let w' := w ++ List.replicate k true
  have hw'_in : w' ∈ endsWithTrue := ⟨w ++ List.replicate (k - 1) true, by
    simp [w', List.append_assoc]; conv_lhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ']⟩
  have hacc_w : M.acceptanceWeight w ≤ ε := hLc w hw_notin
  have hacc_w' : 1 - ε ≤ M.acceptanceWeight w' := hL w' hw'_in
  have hVpow_u : (T_lin^[k] u).ofLp = (V ^ k) *ᵥ u.ofLp := by
    clear hacc_w hacc_w' hw'_in hw_notin hi hd_norm hk hkpos htele hT_step_norm hD_strict
    induction k with
    | zero => simp
    | succ k ih =>
        have huk : T_lin^[k] u ∈ U := (hTU_it k u huU).1
        rw [Function.iterate_succ_apply']
        have heq : (T_lin (T_lin^[k] u)).ofLp = V *ᵥ (T_lin^[k] u).ofLp := by
          ext q; by_cases hq : q ∈ non
          · simp [T_lin, toEuc, ofEuc, projVec, hq]
          · have hqr : q ∈ accept ∪ reject := not_not.mp (mt Finset.mem_compl.mpr hq)
            have hz := congrFun (huk.2 0) q; simp only [projVec, hqr, ↓reduceIte, Pi.zero_apply] at hz
            simp [T_lin, toEuc, ofEuc, projVec, hq, hz.symm]
        rw [heq, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hu_diff : ‖T_lin^[k] u - u‖ < η := by
    have hns : ‖T_lin^[k] u - u‖ ^ 2 = vecNormSq ((V ^ k - 1) *ᵥ u.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : (T_lin^[k] u - u).ofLp = (V ^ k - 1) *ᵥ u.ofLp := by
        simp [hVpow_u, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [show (∑ q, ‖(T_lin^[k] u - u).ofLp q‖ ^ 2) = vecNormSq (T_lin^[k] u - u).ofLp from
        Finset.sum_congr rfl fun _ _ => Complex.sq_norm _, hsub]
    have hu_le : vecNormSq u.ofLp ≤ 1 := by
      have hsq : ‖ψ‖ ^ 2 = ‖u‖ ^ 2 + ‖d‖ ^ 2 := by
        simpa [d, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u d
          ((Submodule.mem_orthogonal U d).mp (U.sub_starProjection_mem_orthogonal ψ) u huU)
      rw [← hnorm_eq]; change ‖u‖ ^ 2 ≤ 1; linarith [hcfg_le1 w, sq_nonneg ‖d‖]
    have hm := (mulVec_normSq_le_frobNormSq (V ^ k - 1) u.ofLp).trans
      (mul_le_mul_of_nonneg_left hu_le (frobNormSq_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg _), hns, Real.sqrt_lt' hη]
    exact hm.trans_lt (by simpa [V] using hk)
  have hd_k : ‖T_lin^[k] d‖ ≤ ‖d‖ := hT_le k d
  have hmid_run : mmRun step accept reject (cfg w) ((List.replicate k true).map Sum.inl) =
      ((T_lin^[k] ψ).ofLp, (cfg w).2.1 + (mmRun step accept reject (ψ.ofLp, 0, 0)
        ((List.replicate k true).map Sum.inl)).2.1,
       (cfg w).2.2 + (mmRun step accept reject (ψ.ofLp, 0, 0)
        ((List.replicate k true).map Sum.inl)).2.2) := by
    have hsh := mmRun_shift_acc step accept reject ψ.ofLp (cfg w).2.1 (cfg w).2.2 ((List.replicate k true).map Sum.inl)
    have hf : (mmRun step accept reject (ψ.ofLp, 0, 0) ((List.replicate k true).map Sum.inl)).1 =
        (T_lin^[k] ψ).ofLp := by rw [hrun_true]
    rw [hsh]; dsimp only; rw [hf]
  have hacc_diff : M.acceptanceWeight w' - M.acceptanceWeight w ≤ η ^ 2 + 6 * η := by
    have hmw : markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] := rfl
    have hmw' : markedWord w' =
        (Sum.inr false :: w.map Sum.inl) ++ (List.replicate k true).map Sum.inl ++ [Sum.inr true] := by
      simp [markedWord, w', List.map_append, List.append_assoc]
    simp only [OneWayQFA.acceptanceWeight, hd, measureManyWeight]
    rw [hmw, hmw', mmRun_append, mmRun_append, mmRun_append,
      show mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl) = cfg w from rfl, hmid_run]
    dsimp only [mmRun, mmStep]
    have ht := htele ψ (hcfg_Enon w) k
    have hψ_le1 : ‖ψ‖ ≤ 1 := by
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]; exact hcfg_le1 w
    have hTψ_le1 : ‖T_lin^[k] ψ‖ ≤ 1 := (hT_le k ψ).trans hψ_le1
    have hw_end : |subsetWeight accept ((step (Sum.inr true)).val *ᵥ (T_lin^[k] ψ).ofLp) -
        subsetWeight accept ((step (Sum.inr true)).val *ᵥ ψ.ofLp)| ≤ 2 * ‖T_lin^[k] ψ - ψ‖ := by
      have hn1 : vecNormSq ((step (Sum.inr true)).val *ᵥ (T_lin^[k] ψ).ofLp) ≤ 1 := by
        rw [unitary_mulVec_normSq, ← hnorm_eq]; nlinarith [norm_nonneg (T_lin^[k] ψ)]
      have hn2 : vecNormSq ((step (Sum.inr true)).val *ᵥ ψ.ofLp) ≤ 1 := by
        rw [unitary_mulVec_normSq, ← hnorm_eq]; nlinarith [norm_nonneg ψ]
      have hs := subsetWeight_diff_le_two_sqrt accept hn1 hn2
      have hsub : (step (Sum.inr true)).val *ᵥ (T_lin^[k] ψ).ofLp - (step (Sum.inr true)).val *ᵥ ψ.ofLp =
          (step (Sum.inr true)).val *ᵥ (T_lin^[k] ψ - ψ).ofLp := by rw [← Matrix.mulVec_sub]; rfl
      rw [hsub, unitary_mulVec_normSq, ← hnorm_eq, Real.sqrt_sq (norm_nonneg _)] at hs; exact hs
    have hdiff_tri : ‖T_lin^[k] ψ - ψ‖ < 3 * η := by
      have hrew : T_lin^[k] ψ - ψ = (T_lin^[k] u - u) + T_lin^[k] d - d := by
        have : ψ = u + d := by simp [d]
        rw [this, hTit_add]; abel
      rw [hrew]; linarith [norm_sub_le ((T_lin^[k] u - u) + T_lin^[k] d) d, norm_add_le (T_lin^[k] u - u) (T_lin^[k] d)]
    have htele' : (mmRun step accept reject (ψ.ofLp, 0, 0) ((List.replicate k true).map Sum.inl)).2.1 ≤ η ^ 2 :=
      ht.trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hd_norm) 2)
    linarith [(abs_le.mp hw_end).2]
  have hη_bound : η ^ 2 + 6 * η < 2 * δ := by
    have h1 : η ≤ 1 / 2 := min_le_left _ _; have h2 : η ≤ δ / 4 := min_le_right _ _
    nlinarith [sq_nonneg η]
  have h2δ : 2 * δ = 1 - 2 * ε := by simp only [δ]; ring
  linarith [h2δ]

/-- Strict hierarchy of one-way quantum finite automata:
`MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG`. -/
theorem oneway_qfa_strict_hierarchy :
    (∀ {α : Type*} (L : Set (List α)), InMO1QFA L → InMM1QFA L) ∧
    (∃ (L : Set (List Bool)), InMM1QFA L ∧ ¬ InMO1QFA L) ∧
    (∀ {α : Type*} (L : Set (List α)), InMM1QFA L → InMixed1QFA L) ∧
    (∃ (L : Set (List Bool)), InMixed1QFA L ∧ ¬ InMM1QFA L) ∧
    (∀ {α : Type} (L : Language α), InMixed1QFA L ↔ L.IsRegular) :=
  ⟨fun _ h => mo_recognizes_implies_mm h,
   ⟨singletonFalse, singletonFalse_in_mm1qfa, singletonFalse_not_in_mo1qfa⟩,
   fun _ h => mm_recognizes_implies_mixed h,
   ⟨endsWithTrue, endsWithTrue_in_mixed1qfa, endsWithTrue_not_in_mm1qfa⟩,
   fun L => mixed1qfa_iff_regular L⟩

end PNP.OneWayQuantumAutomata
