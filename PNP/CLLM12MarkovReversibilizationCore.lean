/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Reversibilization, `π`-Inner-Product Space, and Mixing-to-Spectral Bounds (`CLLM '12`)

This module formalizes the foundational Markov-chain geometry, multiplicative reversibilization,
total-variation contraction, and mixing-time-to-spectral-expansion bridge from Chung, Lam, Liu,
and Mitzenmacher (*Chernoff-Hoeffding Bounds for Markov Chains: Generalized and Simplified*,
*STACS 2012*, pp. 124–135, `https://doi.org/10.4230/LIPIcs.STACS.2012.124`; full proof version
`arXiv:1201.0559v2`, `https://doi.org/10.48550/arXiv.1201.0559`):

1. **Finite-State Markov Chains & Strictly Positive Stationary Measures (`MarkovChain`):**
   Models row-stochastic transition matrices `M : Matrix (Fin n) (Fin n) ℝ` paired with a
   strictly positive stationary distribution `π` (`∀ x, 0 < π x`, `∑ x, π x = 1`, `π ᵥ* M = π`),
   closed under matrix powers `C.pow k`, time reversal `C.timeRev` (`M̃`), and multiplicative
   reversibilization `C.revMult` (`M * M̃`), enforcing strict positivity `[CLLM12-E4]`.
2. **`π`-Kernel Inner Product Space & Parallel/Perpendicular Decomposition (`piInner`, `piNorm`):**
   Defines `⟨u, v⟩_π = ∑ i, u i * v i / π i`, `‖u‖_π = √⟨u, u⟩_π`, `x^∥ = ⟨x, π⟩_π • π`, and
   `x^⊥ = x - x^∥`, proving Cauchy–Schwarz, triangle inequality, Pythagorean orthogonality, and
   unconditional `L₂(π)` non-expansiveness `‖x ᵥ* M‖_π ≤ ‖x‖_π`.
3. **Spectral Expansion `λ(M)` & Inline Fill Bound (`spectralExp`, `fill_spectralExp_sq_eq`):**
   Defines `λ(M)` via `sInf`, proves `0 ≤ λ(M) ≤ 1`, `π`-adjointness
   `⟨u ᵥ* M, v⟩_π = ⟨u, v ᵥ* M̃⟩_π`, `λ(M̃) = λ(M)`, and the inline 3-line Fill (1991) inequality
   `λ(M)^2 ≤ λ(M * M̃)` (upgraded to `λ(M)^2 = λ(M * M̃)` via symmetric spectral decomposition).
4. **TV-Split Contraction (`Claim 3.3`), Reversible Spectral Bound (`Lemma 3.2`), & General
   Mixing-to-Spectral Bound (`Claim 3.1`):**
   Proves `Claim 3.3` (`‖x M^T - π‖_TV ≤ 2 ε ‖x - π‖_TV`), `Lemma 3.2` for reversible chains
   using Mathlib's `Matrix.IsHermitian.eigenvectorUnitary` with absolute-value eigenvalue and
   `∀ j, 0 < π j` scaling guards (fixing `[CLLM12-E4]`), and `Claim 3.1`
   (`λ(M^{T(ε)}) ≤ √(2ε)` for general irreversible chains, with zero circular self-reference).
-/

set_option autoImplicit false

namespace PNP.CLLM12MarkovReversibilizationCore

open scoped BigOperators Matrix
open Finset

/-! ## Section 1: Finite-State Markov Chains, Powers, Time Reversal, and Distributions -/

/-- A finite-state discrete-time Markov chain on `Fin n` with row-stochastic transition matrix
`mat` and strictly positive stationary distribution `stat` (`∀ i, 0 < stat i`, `stat ᵥ* mat = stat`).
Strict positivity enforces the stationary positivity invariant required by the `π`-kernel geometry
and eigenvector scaling in `Lemma 3.2`. -/
structure MarkovChain (n : ℕ) where
  -- Row-stochastic transition matrix (`mat i j` is transition probability `i → j`).
  mat : Matrix (Fin n) (Fin n) ℝ
  -- Entrywise nonnegativity of transition probabilities.
  nonneg : ∀ i j : Fin n, 0 ≤ mat i j
  -- Every row sums to `1`.
  row_sum : ∀ i : Fin n, ∑ j : Fin n, mat i j = 1
  -- Stationary probability distribution `π`.
  stat : Fin n → ℝ
  -- Strict positivity `0 < π i` across the entire state space.
  stat_pos : ∀ i : Fin n, 0 < stat i
  -- Total stationary probability equals `1`.
  stat_sum : ∑ i : Fin n, stat i = 1
  -- Stationarity condition `π ᵥ* M = π`.
  stat_inv : stat ᵥ* mat = stat

/-- Any `MarkovChain n` has nonempty state space `0 < n` because `∑ i : Fin n, stat i = 1`. -/
theorem MarkovChain.n_pos {n : ℕ} (C : MarkovChain n) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have hs := C.stat_sum
  simp at hs

/-- Nonnegativity of `C.stat`. -/
theorem MarkovChain.stat_nonneg {n : ℕ} (C : MarkovChain n) (i : Fin n) : 0 ≤ C.stat i :=
  (C.stat_pos i).le

/-- Every stationary weight is at most `1`. -/
theorem MarkovChain.stat_le_one {n : ℕ} (C : MarkovChain n) (i : Fin n) : C.stat i ≤ 1 := by
  calc C.stat i ≤ ∑ j : Fin n, C.stat j :=
        Finset.single_le_sum (fun j _ => C.stat_nonneg j) (Finset.mem_univ i)
    _ = 1 := C.stat_sum

/-- Predicate asserting that `x : Fin n → ℝ` is a probability distribution (`∀ i, 0 ≤ x i` and
`∑ i, x i = 1`). -/
def IsProbDist {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1

/-- The stationary distribution `C.stat` is a valid probability distribution. -/
theorem MarkovChain.stat_isProbDist {n : ℕ} (C : MarkovChain n) : IsProbDist C.stat :=
  ⟨C.stat_nonneg, C.stat_sum⟩

/-- Point-mass (Dirac) distribution supported at state `i : Fin n`. -/
def diracDist {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

/-- `diracDist i` is a valid probability distribution. -/
theorem diracDist_isProbDist {n : ℕ} (i : Fin n) : IsProbDist (diracDist i) := by
  refine ⟨fun j => by unfold diracDist; split_ifs <;> norm_num, ?_⟩
  simp [diracDist]

/-- Every matrix entry of `C.mat ^ k` is nonnegative. -/
theorem MarkovChain.matPow_nonneg {n : ℕ} (C : MarkovChain n) :
    ∀ (k : ℕ) (i j : Fin n), 0 ≤ (C.mat ^ k) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (C.nonneg i m) (C.matPow_nonneg k m j)

/-- Every row of `C.mat ^ k` sums to `1`. -/
theorem MarkovChain.matPow_rowSum {n : ℕ} (C : MarkovChain n) :
    ∀ (k : ℕ) (i : Fin n), ∑ j : Fin n, (C.mat ^ k) i j = 1
  | 0, i => by simp [pow_zero, Matrix.one_apply]
  | k + 1, i => by
      simp_rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ m : Fin n, ∑ j : Fin n, C.mat i m * (C.mat ^ k) m j
          = ∑ m : Fin n, C.mat i m * ∑ j : Fin n, (C.mat ^ k) m j := by
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ m : Fin n, C.mat i m := by
            refine Finset.sum_congr rfl fun m _ => by rw [C.matPow_rowSum k m, mul_one]
        _ = 1 := C.row_sum i

/-- `C.stat` is stationary for `C.mat ^ k`. -/
theorem MarkovChain.stat_inv_pow {n : ℕ} (C : MarkovChain n) :
    ∀ k : ℕ, C.stat ᵥ* C.mat ^ k = C.stat
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, ← Matrix.vecMul_vecMul, C.stat_inv_pow k, C.stat_inv]

/-- Row-stochastic pushforward `x ᵥ* C.mat` preserves total sum `∑ j, (x ᵥ* C.mat) j = ∑ i, x i`. -/
theorem MarkovChain.sum_vecMul {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    ∑ j : Fin n, (x ᵥ* C.mat) j = ∑ i : Fin n, x i := by
  simp_rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, C.row_sum i, mul_one]

/-- Row-stochastic pushforward preserves `IsProbDist`. -/
theorem MarkovChain.isProbDist_vecMul {n : ℕ} (C : MarkovChain n) {x : Fin n → ℝ}
    (hx : IsProbDist x) : IsProbDist (x ᵥ* C.mat) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) (C.nonneg i j)
  · rw [C.sum_vecMul, hx.2]

/-- The `k`-step power chain `M^k` sharing stationary distribution `C.stat`. -/
def MarkovChain.pow {n : ℕ} (C : MarkovChain n) (k : ℕ) : MarkovChain n where
  mat := C.mat ^ k
  nonneg := C.matPow_nonneg k
  row_sum := C.matPow_rowSum k
  stat := C.stat
  stat_pos := C.stat_pos
  stat_sum := C.stat_sum
  stat_inv := C.stat_inv_pow k

/-- Composition `C.mul D` of two chains sharing the same stationary distribution `C.stat = D.stat`. -/
def MarkovChain.mul {n : ℕ} (C D : MarkovChain n) (hstat : D.stat = C.stat) : MarkovChain n where
  mat := C.mat * D.mat
  nonneg i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (C.nonneg i k) (D.nonneg k j)
  row_sum i := by
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ j : Fin n, C.mat i k * D.mat k j
        = ∑ k : Fin n, C.mat i k * ∑ j : Fin n, D.mat k j := by
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin n, C.mat i k := by
          refine Finset.sum_congr rfl fun k _ => by rw [D.row_sum k, mul_one]
      _ = 1 := C.row_sum i
  stat := C.stat
  stat_pos := C.stat_pos
  stat_sum := C.stat_sum
  stat_inv := by
    rw [← Matrix.vecMul_vecMul, C.stat_inv, ← hstat, D.stat_inv]

/-- Time-reversal Markov chain `M̃` of `C`, defined by `M̃(x, y) = π(y) M(y, x) / π(x)`. -/
noncomputable def MarkovChain.timeRev {n : ℕ} (C : MarkovChain n) : MarkovChain n where
  mat i j := C.stat j * C.mat j i / C.stat i
  nonneg i j := div_nonneg (mul_nonneg (C.stat_nonneg j) (C.nonneg j i)) (C.stat_nonneg i)
  row_sum i := by
    rw [← Finset.sum_div]
    have hinv : ∑ j : Fin n, C.stat j * C.mat j i = C.stat i := congrFun C.stat_inv i
    rw [hinv, div_self (C.stat_pos i).ne']
  stat := C.stat
  stat_pos := C.stat_pos
  stat_sum := C.stat_sum
  stat_inv := by
    ext j
    simp only [Matrix.vecMul, dotProduct]
    have hterm : ∀ i : Fin n, C.stat i * (C.stat j * C.mat j i / C.stat i) = C.stat j * C.mat j i :=
      fun i => by
        have hne : C.stat i ≠ 0 := (C.stat_pos i).ne'
        field_simp [hne]
    simp_rw [hterm, ← Finset.mul_sum, C.row_sum j, mul_one]

/-- Double time reversal equals the original Markov chain: `C.timeRev.timeRev = C`. -/
theorem MarkovChain.timeRev_timeRev {n : ℕ} (C : MarkovChain n) :
    C.timeRev.timeRev.mat = C.mat := by
  ext i j
  dsimp only [MarkovChain.timeRev]
  have hi : C.stat i ≠ 0 := (C.stat_pos i).ne'
  have hj : C.stat j ≠ 0 := (C.stat_pos j).ne'
  field_simp [hi, hj]

/-- Multiplicative reversibilization `R(M) := M * M̃` of `C`. -/
noncomputable def MarkovChain.revMult {n : ℕ} (C : MarkovChain n) : MarkovChain n :=
  C.mul C.timeRev rfl

/-- Time-reversibility predicate `π(i) M(i, j) = π(j) M(j, i)` (equivalently `C.timeRev.mat = C.mat`). -/
def MarkovChain.IsReversible {n : ℕ} (C : MarkovChain n) : Prop :=
  C.timeRev.mat = C.mat

/-- Reversibility is equivalent to detailed balance `π(i) M(i, j) = π(j) M(j, i)`. -/
theorem MarkovChain.isReversible_iff_detailedBalance {n : ℕ} (C : MarkovChain n) :
    C.IsReversible ↔ ∀ i j : Fin n, C.stat i * C.mat i j = C.stat j * C.mat j i := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    dsimp only [MarkovChain.timeRev] at hij
    have hi : C.stat i ≠ 0 := (C.stat_pos i).ne'
    have heq := (div_eq_iff hi).mp hij
    rw [mul_comm (C.mat i j)] at heq
    exact heq.symm
  · intro h
    ext i j
    dsimp only [MarkovChain.timeRev]
    have hi : C.stat i ≠ 0 := (C.stat_pos i).ne'
    rw [div_eq_iff hi, mul_comm (C.mat i j)]
    exact (h i j).symm

/-- Multiplicative reversibilization `C.revMult = M * M̃` is always reversible. -/
theorem MarkovChain.revMult_isReversible {n : ℕ} (C : MarkovChain n) :
    C.revMult.IsReversible := by
  rw [MarkovChain.isReversible_iff_detailedBalance]
  intro i j
  change C.stat i * (C.mat * C.timeRev.mat) i j = C.stat j * (C.mat * C.timeRev.mat) j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  dsimp only [MarkovChain.timeRev]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi : C.stat i ≠ 0 := (C.stat_pos i).ne'
  have hj : C.stat j ≠ 0 := (C.stat_pos j).ne'
  have hk : C.stat k ≠ 0 := (C.stat_pos k).ne'
  field_simp [hi, hj, hk]

/-- Any power `C.pow k` of a reversible chain is reversible. -/
theorem MarkovChain.IsReversible.pow {n : ℕ} {C : MarkovChain n} (hrev : C.IsReversible) :
    ∀ k : ℕ, (C.pow k).IsReversible := by
  have hdb : ∀ i j : Fin n, C.stat i * C.mat i j = C.stat j * C.mat j i :=
    (C.isReversible_iff_detailedBalance).mp hrev
  intro k
  rw [MarkovChain.isReversible_iff_detailedBalance]
  induction k with
  | zero =>
      intro i j
      simp only [MarkovChain.pow, pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  | succ k ih =>
      intro i j
      dsimp only [MarkovChain.pow] at ih ⊢
      conv_lhs => rw [pow_succ']
      conv_rhs => rw [pow_succ]
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc C.stat i * (C.mat i m * (C.mat ^ k) m j)
          = (C.stat i * C.mat i m) * (C.mat ^ k) m j := by ring
        _ = (C.stat m * C.mat m i) * (C.mat ^ k) m j := by rw [hdb i m]
        _ = C.mat m i * (C.stat m * (C.mat ^ k) m j) := by ring
        _ = C.mat m i * (C.stat j * (C.mat ^ k) j m) := by rw [ih m j]
        _ = C.stat j * ((C.mat ^ k) j m * C.mat m i) := by ring

/-! ## Section 2: `π`-Kernel Inner Product Space, `∥·∥_π`, and Orthogonal Decomposition -/

/-- `π`-kernel inner product `⟨u, v⟩_π = ∑ i, u i * v i / π i`. -/
noncomputable def piInner {n : ℕ} (π u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i / π i

/-- `π`-kernel Euclidean norm `∥u∥_π = √⟨u, u⟩_π`. -/
noncomputable def piNorm {n : ℕ} (π u : Fin n → ℝ) : ℝ :=
  Real.sqrt (piInner π u u)

/-- Parallel projection along `π`: `x^∥ = ⟨x, π⟩_π • π`. -/
noncomputable def piPar {n : ℕ} (π x : Fin n → ℝ) : Fin n → ℝ :=
  (piInner π x π) • π

/-- Perpendicular component relative to `π`: `x^⊥ = x - x^∥`. -/
noncomputable def piPerp {n : ℕ} (π x : Fin n → ℝ) : Fin n → ℝ :=
  x - piPar π x

/-- Symmetry of `piInner`. -/
theorem piInner_symm {n : ℕ} (π u v : Fin n → ℝ) :
    piInner π u v = piInner π v u := by
  unfold piInner
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Left additivity of `piInner`. -/
theorem piInner_add_left {n : ℕ} (π u₁ u₂ v : Fin n → ℝ) :
    piInner π (u₁ + u₂) v = piInner π u₁ v + piInner π u₂ v := by
  unfold piInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply]
    ring

/-- Right additivity of `piInner`. -/
theorem piInner_add_right {n : ℕ} (π u v₁ v₂ : Fin n → ℝ) :
    piInner π u (v₁ + v₂) = piInner π u v₁ + piInner π u v₂ := by
  rw [piInner_symm, piInner_add_left, piInner_symm π v₁ u, piInner_symm π v₂ u]

/-- Left scalar linearity of `piInner`. -/
theorem piInner_smul_left {n : ℕ} (π : Fin n → ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    piInner π (c • u) v = c * piInner π u v := by
  unfold piInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Right scalar linearity of `piInner`. -/
theorem piInner_smul_right {n : ℕ} (π : Fin n → ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    piInner π u (c • v) = c * piInner π u v := by
  rw [piInner_symm, piInner_smul_left, piInner_symm]

/-- Left subtraction linearity of `piInner`. -/
theorem piInner_sub_left {n : ℕ} (π u₁ u₂ v : Fin n → ℝ) :
    piInner π (u₁ - u₂) v = piInner π u₁ v - piInner π u₂ v := by
  rw [sub_eq_add_neg, piInner_add_left, ← neg_one_smul ℝ u₂, piInner_smul_left]
  ring

/-- Right subtraction linearity of `piInner`. -/
theorem piInner_sub_right {n : ℕ} (π u v₁ v₂ : Fin n → ℝ) :
    piInner π u (v₁ - v₂) = piInner π u v₁ - piInner π u v₂ := by
  rw [piInner_symm, piInner_sub_left, piInner_symm π v₁ u, piInner_symm π v₂ u]

/-- Nonnegativity of `piInner π u u` when `0 < π`. -/
theorem piInner_self_nonneg {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u : Fin n → ℝ) :
    0 ≤ piInner π u u := by
  unfold piInner
  refine Finset.sum_nonneg fun i _ => div_nonneg (mul_self_nonneg (u i)) (hπ i).le

/-- Positive-definiteness of `piInner π`: `⟨u, u⟩_π = 0 ↔ u = 0` when `0 < π`. -/
theorem piInner_self_eq_zero_iff {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u : Fin n → ℝ) :
    piInner π u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold piInner at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (mul_self_nonneg (u i)) (hπ i).le] at h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at hi
    rcases hi with hmul | hpi
    · exact mul_self_eq_zero.mp hmul
    · exact absurd hpi (hπ i).ne'
  · rintro rfl
    simp [piInner]

/-- Nonnegativity of `piNorm`. -/
theorem piNorm_nonneg {n : ℕ} (π u : Fin n → ℝ) : 0 ≤ piNorm π u :=
  Real.sqrt_nonneg _

/-- Squared norm identity `‖u‖_π^2 = ⟨u, u⟩_π`. -/
theorem piNorm_sq {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u : Fin n → ℝ) :
    piNorm π u ^ 2 = piInner π u u :=
  Real.sq_sqrt (piInner_self_nonneg hπ u)

/-- `‖u‖_π = 0 ↔ u = 0` when `0 < π`. -/
theorem piNorm_eq_zero_iff {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u : Fin n → ℝ) :
    piNorm π u = 0 ↔ u = 0 := by
  rw [← piInner_self_eq_zero_iff hπ u]
  unfold piNorm
  exact Real.sqrt_eq_zero (piInner_self_nonneg hπ u)

/-- `0 < ‖u‖_π` whenever `u ≠ 0` and `0 < π`. -/
theorem piNorm_pos_of_ne_zero {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) {u : Fin n → ℝ}
    (hu : u ≠ 0) : 0 < piNorm π u :=
  lt_of_le_of_ne (piNorm_nonneg π u) (Ne.symm (mt (piNorm_eq_zero_iff hπ u).mp hu))

/-- Norm homogeneity: `‖c • u‖_π = |c| * ‖u‖_π`. -/
theorem piNorm_smul {n : ℕ} {π : Fin n → ℝ} (_hπ : ∀ i, 0 < π i) (c : ℝ) (u : Fin n → ℝ) :
    piNorm π (c • u) = |c| * piNorm π u := by
  unfold piNorm
  rw [piInner_smul_left, piInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Cauchy–Schwarz inequality for `piInner`:** `⟨u, v⟩_π ^ 2 ≤ ‖u‖_π ^ 2 * ‖v‖_π ^ 2`. -/
theorem piInner_sq_le {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u v : Fin n → ℝ) :
    piInner π u v ^ 2 ≤ piInner π u u * piInner π v v := by
  let a : Fin n → ℝ := fun i => u i / Real.sqrt (π i)
  let b : Fin n → ℝ := fun i => v i / Real.sqrt (π i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h1 : ∑ i : Fin n, a i * b i = piInner π u v := by
    unfold piInner a b
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (hπ i).le]
  have h2 : ∑ i : Fin n, a i ^ 2 = piInner π u u := by
    unfold piInner a
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hπ i).le, sq]
  have h3 : ∑ i : Fin n, b i ^ 2 = piInner π v v := by
    unfold piInner b
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hπ i).le, sq]
  rwa [h1, h2, h3] at hcs

/-- **Cauchy–Schwarz inequality (norm form):** `|⟨u, v⟩_π| ≤ ‖u‖_π * ‖v‖_π`. -/
theorem abs_piInner_le {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u v : Fin n → ℝ) :
    |piInner π u v| ≤ piNorm π u * piNorm π v := by
  unfold piNorm
  rw [← Real.sqrt_mul (piInner_self_nonneg hπ u)]
  exact Real.abs_le_sqrt (piInner_sq_le hπ u v)

/-- **Triangle inequality for `piNorm`:** `‖u + v‖_π ≤ ‖u‖_π + ‖v‖_π`. -/
theorem piNorm_add_le {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u v : Fin n → ℝ) :
    piNorm π (u + v) ≤ piNorm π u + piNorm π v := by
  have hcs := abs_piInner_le hπ u v
  have hsq : piInner π (u + v) (u + v) ≤ (piNorm π u + piNorm π v) ^ 2 := by
    rw [piInner_add_left, piInner_add_right, piInner_add_right, piInner_symm π v u,
      ← piNorm_sq hπ u, ← piNorm_sq hπ v]
    nlinarith [le_abs_self (piInner π u v)]
  unfold piNorm at hsq ⊢
  calc Real.sqrt (piInner π (u + v) (u + v))
      ≤ Real.sqrt ((piNorm π u + piNorm π v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = piNorm π u + piNorm π v :=
        Real.sqrt_sq (add_nonneg (piNorm_nonneg π u) (piNorm_nonneg π v))

/-- **Pythagorean theorem for `piInner`:** if `⟨u, v⟩_π = 0`, then
`‖u + v‖_π^2 = ‖u‖_π^2 + ‖v‖_π^2`. -/
theorem piNorm_add_sq_of_orthog {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) {u v : Fin n → ℝ}
    (horth : piInner π u v = 0) :
    piNorm π (u + v) ^ 2 = piNorm π u ^ 2 + piNorm π v ^ 2 := by
  rw [piNorm_sq hπ, piNorm_sq hπ, piNorm_sq hπ,
    piInner_add_left, piInner_add_right, piInner_add_right, piInner_symm π v u, horth]
  ring

/-- Inner product with strictly positive `π` on the right simplifies to unweighted coordinate sum:
`⟨u, π⟩_π = ∑ i, u i`. -/
theorem piInner_stat_right {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (u : Fin n → ℝ) :
    piInner π u π = ∑ i : Fin n, u i := by
  unfold piInner
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : π i ≠ 0 := (hπ i).ne'
  field_simp [hi]

/-- Inner product with strictly positive `π` on the left equals `∑ i, v i`. -/
theorem piInner_stat_left {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (v : Fin n → ℝ) :
    piInner π π v = ∑ i : Fin n, v i := by
  rw [piInner_symm, piInner_stat_right hπ]

/-- `⟨π, π⟩_π = 1` and `‖π‖_π = 1` for any `C : MarkovChain n`. -/
theorem MarkovChain.piNorm_stat {n : ℕ} (C : MarkovChain n) :
    piInner C.stat C.stat C.stat = 1 ∧ piNorm C.stat C.stat = 1 := by
  have h1 : piInner C.stat C.stat C.stat = 1 := by
    rw [piInner_stat_right C.stat_pos, C.stat_sum]
  exact ⟨h1, by unfold piNorm; rw [h1, Real.sqrt_one]⟩

/-- Every probability distribution `φ` satisfies `⟨φ, π⟩_π = 1`, `φ^∥ = π`, and `‖φ^∥‖_π = 1`. -/
theorem MarkovChain.piPar_of_isProbDist {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) :
    piInner C.stat φ C.stat = 1 ∧
    piPar C.stat φ = C.stat ∧
    piNorm C.stat (piPar C.stat φ) = 1 := by
  have hi : piInner C.stat φ C.stat = 1 := by
    rw [piInner_stat_right C.stat_pos, hφ.2]
  have hp : piPar C.stat φ = C.stat := by
    unfold piPar
    rw [hi, one_smul]
  exact ⟨hi, hp, by rw [hp]; exact C.piNorm_stat.2⟩

/-- Decomposition identity `x^∥ + x^⊥ = x`. -/
theorem piPar_add_piPerp {n : ℕ} (π x : Fin n → ℝ) :
    piPar π x + piPerp π x = x := by
  unfold piPerp
  abel

/-- Orthogonality of `x^∥` and `x^⊥`: `⟨x^∥, x^⊥⟩_π = 0` and `⟨x^⊥, π⟩_π = 0`. -/
theorem MarkovChain.piPerp_orthog {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piInner C.stat (piPerp C.stat x) C.stat = 0 ∧
    piInner C.stat (piPar C.stat x) (piPerp C.stat x) = 0 := by
  have h1 : piInner C.stat (piPerp C.stat x) C.stat = 0 := by
    unfold piPerp piPar
    rw [piInner_sub_left, piInner_smul_left, C.piNorm_stat.1, mul_one, sub_self]
  have h2 : piInner C.stat (piPar C.stat x) (piPerp C.stat x) = 0 := by
    unfold piPar
    rw [piInner_smul_left, piInner_symm C.stat C.stat (piPerp C.stat x), h1, mul_zero]
  exact ⟨h1, h2⟩

/-- Pythagorean identity for parallel/perpendicular decomposition:
`‖x‖_π^2 = ‖x^∥‖_π^2 + ‖x^⊥‖_π^2`. -/
theorem MarkovChain.piNorm_sq_eq_par_add_perp {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piNorm C.stat x ^ 2 = piNorm C.stat (piPar C.stat x) ^ 2 + piNorm C.stat (piPerp C.stat x) ^ 2 := by
  conv_lhs => rw [← piPar_add_piPerp C.stat x]
  exact piNorm_add_sq_of_orthog C.stat_pos (C.piPerp_orthog x).2

/-- Norm of parallel projection: `‖x^∥‖_π = |∑ i, x i|`. -/
theorem MarkovChain.piNorm_par {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piNorm C.stat (piPar C.stat x) = |∑ i : Fin n, x i| := by
  unfold piPar
  rw [piNorm_smul C.stat_pos, C.piNorm_stat.2, mul_one, piInner_stat_right C.stat_pos]

/-- `‖x^⊥‖_π ≤ ‖x‖_π` and `‖x^∥‖_π ≤ ‖x‖_π`. -/
theorem MarkovChain.piNorm_par_perp_le {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piNorm C.stat (piPar C.stat x) ≤ piNorm C.stat x ∧
    piNorm C.stat (piPerp C.stat x) ≤ piNorm C.stat x := by
  have hsq := C.piNorm_sq_eq_par_add_perp x
  have hp2 : piNorm C.stat (piPar C.stat x) ^ 2 ≤ piNorm C.stat x ^ 2 := by
    nlinarith [sq_nonneg (piNorm C.stat (piPerp C.stat x))]
  have hq2 : piNorm C.stat (piPerp C.stat x) ^ 2 ≤ piNorm C.stat x ^ 2 := by
    nlinarith [sq_nonneg (piNorm C.stat (piPar C.stat x))]
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (piNorm_nonneg _ _) hp2,
    le_of_pow_le_pow_left₀ two_ne_zero (piNorm_nonneg _ _) hq2⟩

/-- If `x` is nonnegative, `‖x^∥‖_π = ∑ i, x i = ⟨x, π⟩_π`. -/
theorem MarkovChain.piNorm_par_of_nonneg {n : ℕ} (C : MarkovChain n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    piNorm C.stat (piPar C.stat x) = ∑ i : Fin n, x i := by
  rw [C.piNorm_par, abs_of_nonneg (Finset.sum_nonneg fun i _ => hx i)]

/-- Orthogonal projection properties: if `y ⊥ π`, then `y^∥ = 0` and `y^⊥ = y`. -/
theorem piPar_piPerp_of_orthog {n : ℕ} {π y : Fin n → ℝ} (hy : piInner π y π = 0) :
    piPar π y = 0 ∧ piPerp π y = y := by
  have hp : piPar π y = 0 := by unfold piPar; rw [hy, zero_smul]
  exact ⟨hp, by unfold piPerp; rw [hp, sub_zero]⟩

/-- Parallel invariance: `(c • π)^∥ = c • π` and `(c • π)^⊥ = 0`. -/
theorem MarkovChain.piPar_piPerp_smul_stat {n : ℕ} (C : MarkovChain n) (c : ℝ) :
    piPar C.stat (c • C.stat) = c • C.stat ∧ piPerp C.stat (c • C.stat) = 0 := by
  have hp : piPar C.stat (c • C.stat) = c • C.stat := by
    unfold piPar
    rw [piInner_smul_left, C.piNorm_stat.1, mul_one]
  exact ⟨hp, by unfold piPerp; rw [hp, sub_self]⟩

/-- **`π`-Adjointness of Time Reversal:** `⟨u ᵥ* M, v⟩_π = ⟨u, v ᵥ* M̃⟩_π`. -/
theorem MarkovChain.piInner_vecMul_eq_timeRev {n : ℕ} (C : MarkovChain n) (u v : Fin n → ℝ) :
    piInner C.stat (u ᵥ* C.mat) v = piInner C.stat u (v ᵥ* C.timeRev.mat) := by
  unfold piInner
  simp only [Matrix.vecMul, dotProduct, MarkovChain.timeRev]
  simp_rw [Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : C.stat i ≠ 0 := (C.stat_pos i).ne'
  have hj : C.stat j ≠ 0 := (C.stat_pos j).ne'
  field_simp [hi, hj]

/-- Self-adjointness of a reversible chain with respect to `⟨·, ·⟩_π`:
`⟨u ᵥ* M, v⟩_π = ⟨u, v ᵥ* M⟩_π`. -/
theorem MarkovChain.IsReversible.piInner_vecMul_self {n : ℕ} {C : MarkovChain n}
    (hrev : C.IsReversible) (u v : Fin n → ℝ) :
    piInner C.stat (u ᵥ* C.mat) v = piInner C.stat u (v ᵥ* C.mat) := by
  rw [C.piInner_vecMul_eq_timeRev, hrev]

/-- `C.mat` preserves orthogonality to `π`: if `y ⊥ π`, then `(y ᵥ* M) ⊥ π`. -/
theorem MarkovChain.piInner_vecMul_stat_of_orthog {n : ℕ} (C : MarkovChain n) {y : Fin n → ℝ}
    (hy : piInner C.stat y C.stat = 0) :
    piInner C.stat (y ᵥ* C.mat) C.stat = 0 := by
  rw [piInner_stat_right C.stat_pos, C.sum_vecMul, ← piInner_stat_right C.stat_pos, hy]

/-- Unconditional `L₂(π)` contraction of every Markov transition matrix:
`‖x ᵥ* M‖_π ≤ ‖x‖_π` for ALL `x : Fin n → ℝ`. -/
theorem MarkovChain.piNorm_vecMul_le {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piNorm C.stat (x ᵥ* C.mat) ≤ piNorm C.stat x := by
  have hsq : piInner C.stat (x ᵥ* C.mat) (x ᵥ* C.mat) ≤ piInner C.stat x x := by
    have hcol : ∀ j : Fin n, ((x ᵥ* C.mat) j) ^ 2 / C.stat j ≤
        ∑ i : Fin n, (x i ^ 2 / C.stat i) * C.mat i j := by
      intro j
      let a : Fin n → ℝ := fun i => (x i / Real.sqrt (C.stat i)) * Real.sqrt (C.mat i j)
      let b : Fin n → ℝ := fun i => Real.sqrt (C.stat i) * Real.sqrt (C.mat i j)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      have hab : ∑ i : Fin n, a i * b i = (x ᵥ* C.mat) j := by
        simp only [Matrix.vecMul, dotProduct, a, b]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
        calc (x i / Real.sqrt (C.stat i) * Real.sqrt (C.mat i j)) *
              (Real.sqrt (C.stat i) * Real.sqrt (C.mat i j))
            = x i * (Real.sqrt (C.stat i) / Real.sqrt (C.stat i)) *
              (Real.sqrt (C.mat i j) * Real.sqrt (C.mat i j)) := by ring
          _ = x i * 1 * C.mat i j := by
              rw [div_self hsi, Real.mul_self_sqrt (C.nonneg i j)]
          _ = x i * C.mat i j := by ring
      have ha2 : ∑ i : Fin n, a i ^ 2 = ∑ i : Fin n, (x i ^ 2 / C.stat i) * C.mat i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [a]
        rw [mul_pow, div_pow, Real.sq_sqrt (C.stat_pos i).le, Real.sq_sqrt (C.nonneg i j)]
      have hb2 : ∑ i : Fin n, b i ^ 2 = C.stat j := by
        have hinv : ∑ i : Fin n, C.stat i * C.mat i j = C.stat j := congrFun C.stat_inv j
        rw [← hinv]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b]
        rw [mul_pow, Real.sq_sqrt (C.stat_pos i).le, Real.sq_sqrt (C.nonneg i j)]
      rw [hab, ha2, hb2] at hcs
      exact (div_le_iff₀ (C.stat_pos j)).mpr hcs
    calc piInner C.stat (x ᵥ* C.mat) (x ᵥ* C.mat)
        = ∑ j : Fin n, ((x ᵥ* C.mat) j) ^ 2 / C.stat j := by
          unfold piInner
          refine Finset.sum_congr rfl fun j _ => by rw [sq]
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, (x i ^ 2 / C.stat i) * C.mat i j :=
          Finset.sum_le_sum fun j _ => hcol j
      _ = ∑ i : Fin n, ∑ j : Fin n, (x i ^ 2 / C.stat i) * C.mat i j := Finset.sum_comm
      _ = ∑ i : Fin n, (x i ^ 2 / C.stat i) * ∑ j : Fin n, C.mat i j := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = piInner C.stat x x := by
          unfold piInner
          refine Finset.sum_congr rfl fun i _ => by rw [C.row_sum i, mul_one, sq]
  exact Real.sqrt_le_sqrt hsq

/-! ## Section 3: Spectral Expansion `λ(M)`, `Lemma 3.4` (`M`), and Fill's Reversibilization Bound -/

/-- Spectral expansion `λ(M)` of a finite-state Markov chain `C`, defined as the infimum of all
`c ≥ 0` contracting the `π`-norm on the subspace orthogonal to `π`:
`λ(M) = inf { c ≥ 0 | ∀ y ⊥ π, ‖y ᵥ* M‖_π ≤ c * ‖y‖_π }`. -/
noncomputable def spectralExp {n : ℕ} (C : MarkovChain n) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ ∀ y : Fin n → ℝ,
    piInner C.stat y C.stat = 0 → piNorm C.stat (y ᵥ* C.mat) ≤ c * piNorm C.stat y }

/-- Set of admissible contraction constants defining `spectralExp C`. -/
private def spectralExpSet {n : ℕ} (C : MarkovChain n) : Set ℝ :=
  { c : ℝ | 0 ≤ c ∧ ∀ y : Fin n → ℝ,
    piInner C.stat y C.stat = 0 → piNorm C.stat (y ᵥ* C.mat) ≤ c * piNorm C.stat y }

private theorem one_mem_spectralExpSet {n : ℕ} (C : MarkovChain n) :
    (1 : ℝ) ∈ spectralExpSet C :=
  ⟨zero_le_one, fun y _ => by simpa using C.piNorm_vecMul_le y⟩

private theorem spectralExpSet_bddBelow {n : ℕ} (C : MarkovChain n) :
    BddBelow (spectralExpSet C) :=
  ⟨0, fun _ hc => hc.1⟩

/-- `0 ≤ spectralExp C`. -/
theorem spectralExp_nonneg {n : ℕ} (C : MarkovChain n) : 0 ≤ spectralExp C :=
  le_csInf ⟨1, one_mem_spectralExpSet C⟩ fun _ hc => hc.1

/-- `spectralExp C ≤ 1`. -/
theorem spectralExp_le_one {n : ℕ} (C : MarkovChain n) : spectralExp C ≤ 1 :=
  csInf_le (spectralExpSet_bddBelow C) (one_mem_spectralExpSet C)

/-- Upper bound introduction: if `0 ≤ c` and `∀ y ⊥ π, ‖y ᵥ* M‖_π ≤ c * ‖y‖_π`, then
`spectralExp C ≤ c`. -/
theorem spectralExp_le_of_forall {n : ℕ} (C : MarkovChain n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ y : Fin n → ℝ, piInner C.stat y C.stat = 0 →
      piNorm C.stat (y ᵥ* C.mat) ≤ c * piNorm C.stat y) :
    spectralExp C ≤ c :=
  csInf_le (spectralExpSet_bddBelow C) ⟨hc0, hc⟩

/-- Contraction on `π^⊥`: for every `y ⊥ π`, `‖y ᵥ* M‖_π ≤ λ(M) * ‖y‖_π`. -/
theorem piNorm_vecMul_le_spectralExp_mul {n : ℕ} (C : MarkovChain n) {y : Fin n → ℝ}
    (hy : piInner C.stat y C.stat = 0) :
    piNorm C.stat (y ᵥ* C.mat) ≤ spectralExp C * piNorm C.stat y := by
  by_cases hy0 : y = 0
  · subst hy0; simp [piNorm, piInner]
  · have hpos : 0 < piNorm C.stat y := piNorm_pos_of_ne_zero C.stat_pos hy0
    have hle : piNorm C.stat (y ᵥ* C.mat) / piNorm C.stat y ≤ spectralExp C := by
      refine le_csInf ⟨1, one_mem_spectralExpSet C⟩ fun c hc => ?_
      exact (div_le_iff₀ hpos).mpr (hc.2 y hy)
    exact (div_le_iff₀ hpos).mp hle

/-- Lower bound witness for `spectralExp`: if `y ≠ 0`, `y ⊥ π`, and `‖y ᵥ* M‖_π ≥ c * ‖y‖_π`,
then `c ≤ spectralExp C`. -/
theorem le_spectralExp_of_witness {n : ℕ} (C : MarkovChain n) {y : Fin n → ℝ} (hy_ne : y ≠ 0)
    (hy : piInner C.stat y C.stat = 0) {c : ℝ}
    (hge : c * piNorm C.stat y ≤ piNorm C.stat (y ᵥ* C.mat)) :
    c ≤ spectralExp C := by
  have hpos : 0 < piNorm C.stat y := piNorm_pos_of_ne_zero C.stat_pos hy_ne
  have hle := piNorm_vecMul_le_spectralExp_mul C hy
  exact le_of_mul_le_mul_right (hge.trans hle) hpos

/-- **`CLLM '12` Lemma 3.4 (Effect of `M` Operator, `lem:M-operator`):**
1. `π ᵥ* M = π`;
2. For every `y ⊥ π`, `(y ᵥ* M) ⊥ π` and `‖y ᵥ* M‖_π ≤ λ(M) * ‖y‖_π`. -/
theorem lemma_3_4_M_operator {n : ℕ} (C : MarkovChain n) :
    C.stat ᵥ* C.mat = C.stat ∧
    ∀ y : Fin n → ℝ, piInner C.stat y C.stat = 0 →
      piInner C.stat (y ᵥ* C.mat) C.stat = 0 ∧
      piNorm C.stat (y ᵥ* C.mat) ≤ spectralExp C * piNorm C.stat y :=
  ⟨C.stat_inv, fun _ hy => ⟨C.piInner_vecMul_stat_of_orthog hy, piNorm_vecMul_le_spectralExp_mul C hy⟩⟩

/-- Parallel/perpendicular action of `M`: `(x ᵥ* M)^∥ = x^∥` and `(x ᵥ* M)^⊥ = x^⊥ ᵥ* M`. -/
theorem MarkovChain.piPar_piPerp_vecMul {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piPar C.stat (x ᵥ* C.mat) = piPar C.stat x ∧
    piPerp C.stat (x ᵥ* C.mat) = piPerp C.stat x ᵥ* C.mat := by
  have hpar : piPar C.stat (x ᵥ* C.mat) = piPar C.stat x := by
    unfold piPar
    rw [piInner_stat_right C.stat_pos, C.sum_vecMul, piInner_stat_right C.stat_pos]
  refine ⟨hpar, ?_⟩
  unfold piPerp
  rw [hpar]
  have hdec : x = piPar C.stat x + piPerp C.stat x := (piPar_add_piPerp C.stat x).symm
  have hsub : (piPar C.stat x + piPerp C.stat x) ᵥ* C.mat =
      piPar C.stat x ᵥ* C.mat + piPerp C.stat x ᵥ* C.mat := Matrix.add_vecMul _ _ _
  have hpi : piPar C.stat x ᵥ* C.mat = piPar C.stat x := by
    unfold piPar
    rw [Matrix.smul_vecMul, C.stat_inv]
  have hmul_eq : x ᵥ* C.mat = (piPar C.stat x + piPerp C.stat x) ᵥ* C.mat := by
    rw [← hdec]
  calc x ᵥ* C.mat - piPar C.stat x
      = (piPar C.stat x + piPerp C.stat x) ᵥ* C.mat - piPar C.stat x := by rw [hmul_eq]
    _ = (piPar C.stat x + piPerp C.stat x ᵥ* C.mat) - piPar C.stat x := by rw [hsub, hpi]
    _ = piPerp C.stat x ᵥ* C.mat := by abel

/-- Contraction of vector norm under `M`:
`‖x ᵥ* M‖_π^2 ≤ ‖x^∥‖_π^2 + (λ(M) * ‖x^⊥‖_π)^2`. -/
theorem MarkovChain.piNorm_vecMul_sq_le {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    piNorm C.stat (x ᵥ* C.mat) ^ 2 ≤
      piNorm C.stat (piPar C.stat x) ^ 2 +
        (spectralExp C * piNorm C.stat (piPerp C.stat x)) ^ 2 := by
  rw [C.piNorm_sq_eq_par_add_perp (x ᵥ* C.mat),
    (C.piPar_piPerp_vecMul x).1, (C.piPar_piPerp_vecMul x).2]
  have hcon := piNorm_vecMul_le_spectralExp_mul C (C.piPerp_orthog x).1
  have hsq : piNorm C.stat (piPerp C.stat x ᵥ* C.mat) ^ 2 ≤
      (spectralExp C * piNorm C.stat (piPerp C.stat x)) ^ 2 :=
    pow_le_pow_left₀ (piNorm_nonneg _ _) hcon 2
  linarith

/-- Submultiplicativity for chain powers: `λ(M^k) ≤ λ(M)^k`. -/
theorem spectralExp_pow_le {n : ℕ} (C : MarkovChain n) :
    ∀ k : ℕ, spectralExp (C.pow k) ≤ spectralExp C ^ k
  | 0 => by
      refine spectralExp_le_of_forall _ zero_le_one fun y _ => ?_
      simp [MarkovChain.pow]
  | k + 1 => by
      refine spectralExp_le_of_forall _ (pow_nonneg (spectralExp_nonneg C) (k + 1)) fun y hy => ?_
      dsimp only [MarkovChain.pow]
      rw [pow_succ', ← Matrix.vecMul_vecMul]
      have h1 := piNorm_vecMul_le_spectralExp_mul (C.pow k) (C.piInner_vecMul_stat_of_orthog hy)
      have hk := spectralExp_pow_le C k
      have h2 := piNorm_vecMul_le_spectralExp_mul C hy
      calc piNorm C.stat ((y ᵥ* C.mat) ᵥ* C.mat ^ k)
          ≤ spectralExp (C.pow k) * piNorm C.stat (y ᵥ* C.mat) := h1
        _ ≤ spectralExp C ^ k * (spectralExp C * piNorm C.stat y) := by
            exact mul_le_mul hk h2 (piNorm_nonneg _ _) (pow_nonneg (spectralExp_nonneg C) k)
        _ = spectralExp C ^ (k + 1) * piNorm C.stat y := by rw [pow_succ']; ring

/-- Spectral expansion is invariant under time reversal: `λ(M̃) = λ(M)`. -/
theorem spectralExp_timeRev_eq {n : ℕ} (C : MarkovChain n) :
    spectralExp C.timeRev = spectralExp C := by
  have hdir : ∀ D : MarkovChain n, spectralExp D.timeRev ≤ spectralExp D := by
    intro D
    refine spectralExp_le_of_forall D.timeRev (spectralExp_nonneg D) fun v hv => ?_
    have hv' : piInner D.stat (v ᵥ* D.timeRev.mat) D.stat = 0 :=
      D.timeRev.piInner_vecMul_stat_of_orthog hv
    have hsq : piNorm D.stat (v ᵥ* D.timeRev.mat) ^ 2 ≤
        (spectralExp D * piNorm D.stat v) * piNorm D.stat (v ᵥ* D.timeRev.mat) := by
      calc piNorm D.stat (v ᵥ* D.timeRev.mat) ^ 2
          = piInner D.stat (v ᵥ* D.timeRev.mat) (v ᵥ* D.timeRev.mat) := piNorm_sq D.stat_pos _
        _ = piInner D.stat ((v ᵥ* D.timeRev.mat) ᵥ* D.mat) v := by
            rw [piInner_symm, ← D.piInner_vecMul_eq_timeRev, piInner_symm]
        _ ≤ piNorm D.stat ((v ᵥ* D.timeRev.mat) ᵥ* D.mat) * piNorm D.stat v :=
            (le_abs_self _).trans (abs_piInner_le D.stat_pos _ _)
        _ ≤ (spectralExp D * piNorm D.stat (v ᵥ* D.timeRev.mat)) * piNorm D.stat v :=
            mul_le_mul_of_nonneg_right (piNorm_vecMul_le_spectralExp_mul D hv') (piNorm_nonneg _ _)
        _ = (spectralExp D * piNorm D.stat v) * piNorm D.stat (v ᵥ* D.timeRev.mat) := by ring
    change piNorm D.stat (v ᵥ* D.timeRev.mat) ≤ spectralExp D * piNorm D.stat v
    by_cases h0 : piNorm D.stat (v ᵥ* D.timeRev.mat) = 0
    · rw [h0]; exact mul_nonneg (spectralExp_nonneg D) (piNorm_nonneg _ _)
    · have hpos : 0 < piNorm D.stat (v ᵥ* D.timeRev.mat) :=
        lt_of_le_of_ne (piNorm_nonneg _ _) (Ne.symm h0)
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  have h1 := hdir C
  have h2 := hdir C.timeRev
  have heq : spectralExp C.timeRev.timeRev = spectralExp C := by
    unfold spectralExp
    simp only [C.timeRev_timeRev]
    rfl
  linarith

/-- **Inline 3-Line Fill (1991) Bound (`fill_spectralExp_sq_le`):**
From `‖y ᵥ* M‖_π^2 = ⟨y ᵥ* (M M̃), y⟩_π ≤ λ(M M̃) ‖y‖_π^2`, we obtain
`λ(M)^2 ≤ λ(M M̃)` and `λ(M) ≤ √(λ(M M̃))`. -/
theorem fill_spectralExp_sq_le {n : ℕ} (C : MarkovChain n) :
    spectralExp C ^ 2 ≤ spectralExp C.revMult ∧
    spectralExp C ≤ Real.sqrt (spectralExp C.revMult) := by
  have hle : spectralExp C ≤ Real.sqrt (spectralExp C.revMult) := by
    refine spectralExp_le_of_forall C (Real.sqrt_nonneg _) fun y hy => ?_
    have h1 : piNorm C.stat (y ᵥ* C.mat) ^ 2 ≤ spectralExp C.revMult * piNorm C.stat y ^ 2 := by
      calc piNorm C.stat (y ᵥ* C.mat) ^ 2
          = piInner C.stat (y ᵥ* C.mat) (y ᵥ* C.mat) := piNorm_sq C.stat_pos _
        _ = piInner C.stat y ((y ᵥ* C.mat) ᵥ* C.timeRev.mat) := C.piInner_vecMul_eq_timeRev _ _
        _ = piInner C.stat (y ᵥ* C.revMult.mat) y := by
            rw [piInner_symm]
            change piInner C.stat ((y ᵥ* C.mat) ᵥ* C.timeRev.mat) y =
              piInner C.stat (y ᵥ* (C.mat * C.timeRev.mat)) y
            rw [← Matrix.vecMul_vecMul]
        _ ≤ piNorm C.stat (y ᵥ* C.revMult.mat) * piNorm C.stat y :=
            (le_abs_self _).trans (abs_piInner_le C.stat_pos _ _)
        _ ≤ (spectralExp C.revMult * piNorm C.stat y) * piNorm C.stat y :=
            mul_le_mul_of_nonneg_right (piNorm_vecMul_le_spectralExp_mul C.revMult hy)
              (piNorm_nonneg _ _)
        _ = spectralExp C.revMult * piNorm C.stat y ^ 2 := by ring
    calc piNorm C.stat (y ᵥ* C.mat)
        = Real.sqrt (piNorm C.stat (y ᵥ* C.mat) ^ 2) :=
          (Real.sqrt_sq (piNorm_nonneg _ _)).symm
      _ ≤ Real.sqrt (spectralExp C.revMult * piNorm C.stat y ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (spectralExp C.revMult) * piNorm C.stat y := by
          rw [Real.sqrt_mul (spectralExp_nonneg _), Real.sqrt_sq (piNorm_nonneg _ _)]
  have hsq : spectralExp C ^ 2 ≤ spectralExp C.revMult := by
    calc spectralExp C ^ 2 ≤ Real.sqrt (spectralExp C.revMult) ^ 2 :=
          pow_le_pow_left₀ (spectralExp_nonneg C) hle 2
      _ = spectralExp C.revMult := Real.sq_sqrt (spectralExp_nonneg _)
  exact ⟨hsq, hle⟩

/-! ## Section 4: Total Variation, `Claim 3.3`, Reversible `Lemma 3.2`, and `Claim 3.1` -/

/-- Total variation distance `‖u - w‖_TV = (1/2) ∑ i, |u i - w i|`. -/
noncomputable def tvDist {n : ℕ} (u w : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, |u i - w i|

/-- Nonnegativity of `tvDist`. -/
theorem tvDist_nonneg {n : ℕ} (u w : Fin n → ℝ) : 0 ≤ tvDist u w := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Symmetry of `tvDist`. -/
theorem tvDist_symm {n : ℕ} (u w : Fin n → ℝ) : tvDist u w = tvDist w u := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

/-- Triangle inequality for `tvDist`. -/
theorem tvDist_triangle {n : ℕ} (u v w : Fin n → ℝ) :
    tvDist u w ≤ tvDist u v + tvDist v w := by
  unfold tvDist
  have hsum : ∑ i : Fin n, |u i - w i| ≤ ∑ i : Fin n, (|u i - v i| + |v i - w i|) :=
    Finset.sum_le_sum fun i _ => abs_sub_le (u i) (v i) (w i)
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Any two probability distributions have `tvDist u w ≤ 1`. -/
theorem tvDist_le_one_of_isProbDist {n : ℕ} {u w : Fin n → ℝ} (hu : IsProbDist u)
    (hw : IsProbDist w) : tvDist u w ≤ 1 := by
  unfold tvDist
  have hsum : ∑ i : Fin n, |u i - w i| ≤ 2 := by
    calc ∑ i : Fin n, |u i - w i|
        ≤ ∑ i : Fin n, (u i + w i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hu.1 i), abs_of_nonneg (hw.1 i)])
      _ = 2 := by rw [Finset.sum_add_distrib, hu.2, hw.2]; norm_num
  linarith

/-- `L₁` contraction for any Markov chain: `∑ j, |(x ᵥ* M) j| ≤ ∑ i, |x i|`. -/
theorem MarkovChain.l1_vecMul_le {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    ∑ j : Fin n, |(x ᵥ* C.mat) j| ≤ ∑ i : Fin n, |x i| := by
  calc ∑ j : Fin n, |(x ᵥ* C.mat) j|
      = ∑ j : Fin n, |∑ i : Fin n, x i * C.mat i j| := rfl
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, |x i| * C.mat i j := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (C.nonneg i j)])
    _ = ∑ i : Fin n, ∑ j : Fin n, |x i| * C.mat i j := Finset.sum_comm
    _ = ∑ i : Fin n, |x i| * ∑ j : Fin n, C.mat i j := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin n, |x i| := by
        refine Finset.sum_congr rfl fun i _ => by rw [C.row_sum i, mul_one]

/-- Total-variation contraction: `tvDist (x ᵥ* M) C.stat ≤ tvDist x C.stat`. -/
theorem MarkovChain.tvDist_vecMul_stat_le {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    tvDist (x ᵥ* C.mat) C.stat ≤ tvDist x C.stat := by
  unfold tvDist
  have hdiff : x ᵥ* C.mat - C.stat = (x - C.stat) ᵥ* C.mat := by
    rw [Matrix.sub_vecMul, C.stat_inv]
  have hl1 := C.l1_vecMul_le (x - C.stat)
  change (1 / 2 : ℝ) * ∑ j : Fin n, |(x ᵥ* C.mat - C.stat) j| ≤
    (1 / 2 : ℝ) * ∑ i : Fin n, |(x - C.stat) i|
  rw [hdiff]
  linarith

/-- Total-variation distance to stationary is non-increasing along powers `C.mat ^ k`. -/
theorem MarkovChain.tvDist_vecMul_pow_le {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → tvDist (x ᵥ* C.mat ^ k₂) C.stat ≤ tvDist (x ᵥ* C.mat ^ k₁) C.stat
  | _, _, Nat.le.refl => le_rfl
  | k₁, _, Nat.le.step hle => by
      have ih := C.tvDist_vecMul_pow_le x hle
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact (C.tvDist_vecMul_stat_le _).trans ih

/-- Predicate certifying that `T : ℕ` is an `eps`-mixing horizon for `C`:
every initial distribution `x` satisfies `‖x M^T - π‖_TV ≤ eps`. -/
def IsMixingTime {n : ℕ} (C : MarkovChain n) (eps : ℝ) (T : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, IsProbDist x → tvDist (x ᵥ* C.mat ^ T) C.stat ≤ eps

/-- If `IsMixingTime C eps T`, then `T' ≥ T` is also an `eps`-mixing horizon. -/
theorem IsMixingTime.mono {n : ℕ} {C : MarkovChain n} {eps : ℝ} {T T' : ℕ}
    (hT : IsMixingTime C eps T) (hle : T ≤ T') : IsMixingTime C eps T' :=
  fun x hx => (C.tvDist_vecMul_pow_le x hle).trans (hT x hx)

/-- **Claim 3.3 (`claim_3_3_tv_split_contraction`):**
If `IsMixingTime C eps T`, then every probability distribution `x` satisfies
`‖x M^T - π‖_TV ≤ 2 * eps * ‖x - π‖_TV`. -/
theorem claim_3_3_tv_split_contraction {n : ℕ} (C : MarkovChain n) {eps : ℝ} {T : ℕ}
    (hT : IsMixingTime C eps T) (x : Fin n → ℝ) (hx : IsProbDist x) :
    tvDist (x ᵥ* C.mat ^ T) C.stat ≤ 2 * eps * tvDist x C.stat := by
  set d := tvDist x C.stat with hd_def
  by_cases hd0 : d = 0
  · have hxeq : x = C.stat := by
      dsimp only [d] at hd0
      unfold tvDist at hd0
      have hl1 : ∑ i : Fin n, |x i - C.stat i| = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _] at hl1
      ext i
      exact sub_eq_zero.mp (abs_eq_zero.mp (hl1 i (Finset.mem_univ i)))
    rw [hxeq, C.stat_inv_pow, hd0, mul_zero]
    unfold tvDist
    simp
  · have hd_pos : 0 < d := lt_of_le_of_ne (tvDist_nonneg x C.stat) (Ne.symm hd0)
    let y : Fin n → ℝ := fun i => x i - C.stat i
    let yp : Fin n → ℝ := fun i => max (y i) 0
    let ym : Fin n → ℝ := fun i => max (-y i) 0
    have hsplit : ∀ i : Fin n, yp i - ym i = y i ∧ yp i + ym i = |y i| := fun i => by
      dsimp only [yp, ym]
      rcases le_total (y i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
        constructor <;> ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
        constructor <;> ring
    have hysum : ∑ i : Fin n, y i = 0 := by
      simp only [y, Finset.sum_sub_distrib, hx.2, C.stat_sum, sub_self]
    have hdiff_sum : ∑ i : Fin n, yp i - ∑ i : Fin n, ym i = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [fun i => (hsplit i).1] using hysum
    have hadd_sum : ∑ i : Fin n, yp i + ∑ i : Fin n, ym i = 2 * d := by
      rw [← Finset.sum_add_distrib]
      have hl1 : ∑ i : Fin n, |y i| = 2 * d := by
        unfold tvDist at hd_def
        linarith
      rw [← hl1]
      exact Finset.sum_congr rfl fun i _ => (hsplit i).2
    have hyp_sum : ∑ i : Fin n, yp i = d := by linarith
    have hym_sum : ∑ i : Fin n, ym i = d := by linarith
    let zp : Fin n → ℝ := fun i => yp i / d
    let zm : Fin n → ℝ := fun i => ym i / d
    have hzp : IsProbDist zp := by
      refine ⟨fun i => div_nonneg (le_max_right _ _) hd_pos.le, ?_⟩
      simp only [zp, ← Finset.sum_div, hyp_sum, div_self hd_pos.ne']
    have hzm : IsProbDist zm := by
      refine ⟨fun i => div_nonneg (le_max_right _ _) hd_pos.le, ?_⟩
      simp only [zm, ← Finset.sum_div, hym_sum, div_self hd_pos.ne']
    have hx_split : x - C.stat = d • (zp - zm) := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zp, zm]
      have hdne : d ≠ 0 := hd_pos.ne'
      have hsi := (hsplit i).1
      dsimp only [y] at hsi
      field_simp [hdne]
      linarith
    have hpow_diff : x ᵥ* C.mat ^ T - C.stat =
        d • ((zp ᵥ* C.mat ^ T - C.stat) - (zm ᵥ* C.mat ^ T - C.stat)) := by
      calc x ᵥ* C.mat ^ T - C.stat
          = (x - C.stat) ᵥ* C.mat ^ T := by rw [Matrix.sub_vecMul, C.stat_inv_pow]
        _ = (d • (zp - zm)) ᵥ* C.mat ^ T := by rw [hx_split]
        _ = d • ((zp - zm) ᵥ* C.mat ^ T) := Matrix.smul_vecMul _ _ _
        _ = d • ((zp ᵥ* C.mat ^ T - C.stat) - (zm ᵥ* C.mat ^ T - C.stat)) := by
            congr 1
            rw [Matrix.sub_vecMul]
            ext i; simp only [Pi.sub_apply]; ring
    have htri : ∑ i : Fin n, |(x ᵥ* C.mat ^ T - C.stat) i| ≤
        d * (∑ i : Fin n, |(zp ᵥ* C.mat ^ T - C.stat) i| +
          ∑ i : Fin n, |(zm ᵥ* C.mat ^ T - C.stat) i|) := by
      calc ∑ i : Fin n, |(x ᵥ* C.mat ^ T - C.stat) i|
          = ∑ i : Fin n, |d * ((zp ᵥ* C.mat ^ T - C.stat) i - (zm ᵥ* C.mat ^ T - C.stat) i)| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hpow_diff]
            rfl
        _ = d * ∑ i : Fin n, |(zp ᵥ* C.mat ^ T - C.stat) i - (zm ᵥ* C.mat ^ T - C.stat) i| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos hd_pos]
        _ ≤ d * ∑ i : Fin n, (|(zp ᵥ* C.mat ^ T - C.stat) i| +
              |(zm ᵥ* C.mat ^ T - C.stat) i|) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_sub _ _) hd_pos.le
        _ = d * (∑ i : Fin n, |(zp ᵥ* C.mat ^ T - C.stat) i| +
              ∑ i : Fin n, |(zm ᵥ* C.mat ^ T - C.stat) i|) := by rw [Finset.sum_add_distrib]
    have hzp_tv : ∑ i : Fin n, |(zp ᵥ* C.mat ^ T - C.stat) i| ≤ 2 * eps := by
      have h := hT zp hzp
      unfold tvDist at h
      simp only [Pi.sub_apply]
      linarith
    have hzm_tv : ∑ i : Fin n, |(zm ᵥ* C.mat ^ T - C.stat) i| ≤ 2 * eps := by
      have h := hT zm hzm
      unfold tvDist at h
      simp only [Pi.sub_apply]
      linarith
    have hprod : ∑ i : Fin n, |(x ᵥ* C.mat ^ T - C.stat) i| ≤ d * (2 * eps + 2 * eps) :=
      htri.trans (mul_le_mul_of_nonneg_left (add_le_add hzp_tv hzm_tv) hd_pos.le)
    unfold tvDist
    change (1 / 2 : ℝ) * ∑ i : Fin n, |(x ᵥ* C.mat ^ T - C.stat) i| ≤ 2 * eps * d
    linarith

/-- Symmetric `π`-similarity matrix `S_{j, i} = √(π_i) M_{i, j} / √(π_j)` representing
`u ↦ u ᵥ* M` under the isometry `(Φ u)_i = u_i / √(π_i)`. -/
noncomputable def symmMat {n : ℕ} (C : MarkovChain n) : Matrix (Fin n) (Fin n) ℝ :=
  fun j i => Real.sqrt (C.stat i) * C.mat i j / Real.sqrt (C.stat j)

/-- Isometric coordinate map `Φ(u)_i = u_i / √(π_i)` from `π`-inner space to `ℝ^n`. -/
noncomputable def piToEucl {n : ℕ} (C : MarkovChain n) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => u i / Real.sqrt (C.stat i)

/-- Inverse isometry `Φ⁻¹(z)_i = √(π_i) z_i`. -/
noncomputable def euclToPi {n : ℕ} (C : MarkovChain n) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.sqrt (C.stat i) * z i

private theorem piToEucl_euclToPi {n : ℕ} (C : MarkovChain n) (z : Fin n → ℝ) :
    piToEucl C (euclToPi C z) = z := by
  ext i
  have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
  simp only [piToEucl, euclToPi]
  field_simp [hsi]

private theorem euclToPi_piToEucl {n : ℕ} (C : MarkovChain n) (u : Fin n → ℝ) :
    euclToPi C (piToEucl C u) = u := by
  ext i
  have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
  simp only [piToEucl, euclToPi]
  field_simp [hsi]

private theorem dotProduct_piToEucl {n : ℕ} (C : MarkovChain n) (u v : Fin n → ℝ) :
    piToEucl C u ⬝ᵥ piToEucl C v = piInner C.stat u v := by
  unfold piToEucl dotProduct piInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt (C.stat_pos i).le]

private theorem piToEucl_vecMul {n : ℕ} (C : MarkovChain n) (u : Fin n → ℝ) :
    piToEucl C (u ᵥ* C.mat) = symmMat C *ᵥ piToEucl C u := by
  ext j
  simp only [piToEucl, Matrix.vecMul, Matrix.mulVec, dotProduct, symmMat]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
  have hsj : Real.sqrt (C.stat j) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos j)
  field_simp [hsi, hsj]

private theorem symmMat_pow {n : ℕ} (C : MarkovChain n) :
    ∀ k : ℕ, symmMat (C.pow k) = symmMat C ^ k
  | 0 => by
      ext j i
      simp only [symmMat, MarkovChain.pow, pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
        simp [div_self hsi]
      · simp [hij, Ne.symm hij]
  | k + 1 => by
      have ih := symmMat_pow C k
      ext j i
      conv_rhs => rw [pow_succ']
      rw [Matrix.mul_apply, ← ih]
      dsimp only [symmMat, MarkovChain.pow]
      rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsm : Real.sqrt (C.stat m) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos m)
      have hsj : Real.sqrt (C.stat j) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos j)
      field_simp [hsm, hsj]

/-- When `C` is reversible, `symmMat C` is real symmetric (`IsHermitian`). -/
theorem MarkovChain.IsReversible.symmMat_isHermitian {n : ℕ} {C : MarkovChain n}
    (hrev : C.IsReversible) : (symmMat C).IsHermitian := by
  have hdb := (C.isReversible_iff_detailedBalance).mp hrev
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symmMat]
  have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
  have hsj : Real.sqrt (C.stat j) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos j)
  rw [div_eq_div_iff hsj hsi]
  calc Real.sqrt (C.stat i) * C.mat i j * Real.sqrt (C.stat i)
      = (Real.sqrt (C.stat i) * Real.sqrt (C.stat i)) * C.mat i j := by ring
    _ = C.stat i * C.mat i j := by rw [Real.mul_self_sqrt (C.stat_pos i).le]
    _ = C.stat j * C.mat j i := hdb i j
    _ = (Real.sqrt (C.stat j) * Real.sqrt (C.stat j)) * C.mat j i := by
        rw [Real.mul_self_sqrt (C.stat_pos j).le]
    _ = Real.sqrt (C.stat j) * C.mat j i * Real.sqrt (C.stat j) := by ring

/-- Mixing-time eigenvector eigenvalue bound (enforcing strict `∀ j, 0 < π j` and bounding `|μ|`):
if `IsMixingTime A eps 1` (`eps ≥ 0`) and `v ≠ 0` satisfies `v ⊥ π` and `v ᵥ* A = μ • v`,
then `|μ| ≤ 2 * eps`. -/
private theorem abs_eigval_le_two_eps_of_mixing {n : ℕ} (A : MarkovChain n) {eps : ℝ}
    (hT : IsMixingTime A eps 1) {v : Fin n → ℝ} (hv_ne : v ≠ 0)
    (hv_orth : piInner A.stat v A.stat = 0) {μ : ℝ} (hv_eig : v ᵥ* A.mat = μ • v) :
    |μ| ≤ 2 * eps := by
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    rw [← piInner_stat_right A.stat_pos, hv_orth]
  have hneg_ne : (Finset.univ.filter fun i : Fin n => v i < 0).Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hnonneg : ∀ i : Fin n, 0 ≤ v i := by
      intro i
      by_contra hlt
      push Not at hlt
      have hmem : i ∈ Finset.univ.filter fun j : Fin n => v j < 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hnone] at hmem
      exact Finset.notMem_empty i hmem
    have hv0 : ∀ i : Fin n, v i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hv_sum i (Finset.mem_univ i)
    exact hv_ne (funext hv0)
  let S_neg := Finset.univ.filter fun i : Fin n => v i < 0
  let α : ℝ := S_neg.inf' hneg_ne fun i => A.stat i / (-v i)
  have hα_pos : 0 < α := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    have hvi : v i < 0 := (Finset.mem_filter.mp hi).2
    exact div_pos (A.stat_pos i) (neg_pos.mpr hvi)
  let w : Fin n → ℝ := α • v
  let x : Fin n → ℝ := w + A.stat
  have hx : IsProbDist x := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [x, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hvi : v i < 0
      · have hi : i ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
        have hle : α ≤ A.stat i / (-v i) := Finset.inf'_le _ hi
        have hmul : α * (-v i) ≤ A.stat i := (le_div_iff₀ (neg_pos.mpr hvi)).mp hle
        linarith
      · push Not at hvi
        exact add_nonneg (mul_nonneg hα_pos.le hvi) (A.stat_nonneg i)
    · simp only [x, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv_sum, mul_zero, A.stat_sum, zero_add]
  have hcontr := claim_3_3_tv_split_contraction A hT x hx
  have hx_sub : x - A.stat = w := by simp [x]
  have hx_step : x ᵥ* A.mat ^ 1 - A.stat = μ • w := by
    rw [pow_one]
    calc (w + A.stat) ᵥ* A.mat - A.stat
        = (w ᵥ* A.mat + A.stat ᵥ* A.mat) - A.stat := by rw [Matrix.add_vecMul]
      _ = w ᵥ* A.mat := by rw [A.stat_inv]; abel
      _ = (α • v) ᵥ* A.mat := rfl
      _ = α • (v ᵥ* A.mat) := Matrix.smul_vecMul _ _ _
      _ = α • (μ • v) := by rw [hv_eig]
      _ = μ • (α • v) := smul_comm _ _ _
  have hl1_pos : 0 < ∑ i : Fin n, |w i| := by
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_ne
      ext i
      have hwi := congrFun hw0 i
      simp only [w, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hwi
      exact hwi.resolve_left hα_pos.ne'
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    have h0 : 0 < |w i₀| := abs_pos.mpr hi₀
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun j _ => abs_nonneg (w j))
      (Finset.mem_univ i₀))
  have hl1_le : |μ| * ∑ i : Fin n, |w i| ≤ (2 * eps) * ∑ i : Fin n, |w i| := by
    unfold tvDist at hcontr
    simp_rw [← Pi.sub_apply (x ᵥ* A.mat ^ 1) A.stat, ← Pi.sub_apply x A.stat,
      hx_step, hx_sub] at hcontr
    have hsum_eq : ∑ i : Fin n, |(μ • w) i| = |μ| * ∑ i : Fin n, |w i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [abs_mul]
    rw [← hsum_eq]
    linarith
  exact le_of_mul_le_mul_right hl1_le hl1_pos

private theorem symmMat_eigUnitary_orth {n : ℕ} {C : MarkovChain n} (hrev : C.IsReversible) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hrev.symmMat_isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      symmMat C = U * Matrix.diagonal hrev.symmMat_isHermitian.eigenvalues * Uᵀ := by
  have hH := hrev.symmMat_isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hstar : star U = Uᵀ := rfl
  rw [hstar] at hU1 hU2
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal hH.eigenvalues := rfl
  have hspec' : symmMat C = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    calc symmMat C
        = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := hspec
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := rfl
  exact ⟨hU1, hU2, hspec'⟩

private theorem symmMat_quadForm_sq {n : ℕ} {C : MarkovChain n} (hrev : C.IsReversible)
    (z : Fin n → ℝ) :
    let hH := hrev.symmMat_isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
    (symmMat C *ᵥ z) ⬝ᵥ (symmMat C *ᵥ z) =
      ∑ k : Fin n, hH.eigenvalues k ^ 2 * (Uᵀ *ᵥ z) k ^ 2 ∧
    z ⬝ᵥ z = ∑ k : Fin n, (Uᵀ *ᵥ z) k ^ 2 := by
  have hH := hrev.symmMat_isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
  obtain ⟨hU1, hU2, hspec⟩ := symmMat_eigUnitary_orth hrev
  let c : Fin n → ℝ := Uᵀ *ᵥ z
  have hSz : Uᵀ *ᵥ (symmMat C *ᵥ z) = Matrix.diagonal hH.eigenvalues *ᵥ c := by
    calc Uᵀ *ᵥ (symmMat C *ᵥ z)
        = (Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ)) *ᵥ z := by
          rw [← hspec, Matrix.mulVec_mulVec]
      _ = ((Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ z := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ z := by rw [hU2, Matrix.one_mul]
      _ = Matrix.diagonal hH.eigenvalues *ᵥ c := by rw [Matrix.mulVec_mulVec]
  have hdot_ortho : ∀ a b : Fin n → ℝ, (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ b) = a ⬝ᵥ b := fun a b => by
    calc (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ b)
        = (a ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ b) := by rw [Matrix.mulVec_transpose]
      _ = a ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ b)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = a ⬝ᵥ ((U * Uᵀ) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
      _ = a ⬝ᵥ b := by rw [hU1, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · rw [← hdot_ortho (symmMat C *ᵥ z) (symmMat C *ᵥ z), hSz]
    simp only [dotProduct, Matrix.mulVec_diagonal, c]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [← hdot_ortho z z]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ => by rw [sq]

private theorem symmMat_eig_props {n : ℕ} {C : MarkovChain n} (hrev : C.IsReversible) :
    let hH := hrev.symmMat_isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
    let p : Fin n → ℝ := piToEucl C C.stat
    (∀ k : Fin n, hH.eigenvalues k ≠ 1 →
      let ek : Fin n → ℝ := U *ᵥ Pi.single k 1
      ek ≠ 0 ∧ ek ⬝ᵥ p = 0 ∧ symmMat C *ᵥ ek = hH.eigenvalues k • ek) ∧
    (∀ z : Fin n → ℝ, z ⬝ᵥ p = 0 →
      let c := Uᵀ *ᵥ z
      let z1 : Fin n → ℝ := U *ᵥ fun k => if hH.eigenvalues k = 1 then c k else 0
      z1 ⬝ᵥ p = 0 ∧ symmMat C *ᵥ z1 = z1 ∧
      z1 ⬝ᵥ z1 = ∑ k : Fin n, if hH.eigenvalues k = 1 then c k ^ 2 else 0) := by
  have hH := hrev.symmMat_isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
  let p : Fin n → ℝ := piToEucl C C.stat
  obtain ⟨hU1, hU2, hspec⟩ := symmMat_eigUnitary_orth hrev
  have hp_eig : symmMat C *ᵥ p = p := by
    dsimp only [p]
    rw [← piToEucl_vecMul, C.stat_inv]
  have hUp_eig : ∀ k : Fin n, hH.eigenvalues k * (Uᵀ *ᵥ p) k = (Uᵀ *ᵥ p) k := by
    intro k
    have h1 : Uᵀ *ᵥ (symmMat C *ᵥ p) = Uᵀ *ᵥ p := congrArg (Uᵀ *ᵥ ·) hp_eig
    have h2 : Uᵀ *ᵥ (symmMat C *ᵥ p) = Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ p) := by
      calc Uᵀ *ᵥ (symmMat C *ᵥ p)
          = (Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ)) *ᵥ p := by
            rw [← hspec, Matrix.mulVec_mulVec]
        _ = ((Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ p := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ p) := by
            rw [hU2, Matrix.one_mul, Matrix.mulVec_mulVec]
    have h3 := congrFun (h2.symm.trans h1) k
    simpa only [Matrix.mulVec_diagonal] using h3
  have hUp_zero : ∀ k : Fin n, hH.eigenvalues k ≠ 1 → (Uᵀ *ᵥ p) k = 0 := by
    intro k hne
    have hk := hUp_eig k
    have hmul : (hH.eigenvalues k - 1) * (Uᵀ *ᵥ p) k = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hdot_ortho : ∀ a b : Fin n → ℝ, (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ b) = a ⬝ᵥ b := fun a b => by
    calc (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ b)
        = (a ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ b) := by rw [Matrix.mulVec_transpose]
      _ = a ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ b)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = a ⬝ᵥ ((U * Uᵀ) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
      _ = a ⬝ᵥ b := by rw [hU1, Matrix.one_mulVec]
  refine ⟨fun k hne => ?_, fun z hz => ?_⟩
  · let ek : Fin n → ℝ := U *ᵥ Pi.single k 1
    have hUek : Uᵀ *ᵥ ek = Pi.single k 1 := by
      rw [show ek = U *ᵥ Pi.single k 1 from rfl, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    have hek_norm : ek ⬝ᵥ ek = 1 := by
      rw [← hdot_ortho ek ek, hUek]
      simp [dotProduct, Pi.single_apply]
    have hek_ne : ek ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hek_norm; norm_num at hek_norm
    have hek_orth : ek ⬝ᵥ p = 0 := by
      rw [← hdot_ortho ek p, hUek]
      simp [dotProduct, Pi.single_apply, hUp_zero k hne]
    have hek_eig : symmMat C *ᵥ ek = hH.eigenvalues k • ek := by
      have hdiag : Matrix.diagonal hH.eigenvalues *ᵥ Pi.single k (1 : ℝ) =
          hH.eigenvalues k • Pi.single k 1 := by
        rw [Matrix.diagonal_mulVec_single, mul_one]
        ext i
        simp [Pi.single_apply]
      calc symmMat C *ᵥ ek
          = (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ ek := by rw [← hspec]
        _ = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ ek)) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ Pi.single k 1) := by rw [hUek]
        _ = U *ᵥ (hH.eigenvalues k • Pi.single k 1) := by rw [hdiag]
        _ = hH.eigenvalues k • ek := by rw [Matrix.mulVec_smul]
    exact ⟨hek_ne, hek_orth, hek_eig⟩
  · let c := Uᵀ *ᵥ z
    let v1 : Fin n → ℝ := fun k => if hH.eigenvalues k = 1 then c k else 0
    let z1 : Fin n → ℝ := U *ᵥ v1
    have hUz1 : Uᵀ *ᵥ z1 = v1 := by
      rw [show z1 = U *ᵥ v1 from rfl, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    have hz1_orth : z1 ⬝ᵥ p = 0 := by
      rw [← hdot_ortho z1 p, hUz1]
      have hsum_eq : v1 ⬝ᵥ (Uᵀ *ᵥ p) = c ⬝ᵥ (Uᵀ *ᵥ p) := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [v1]
        split_ifs with h1
        · rfl
        · rw [hUp_zero k h1, mul_zero, mul_zero]
      rw [hsum_eq, show c = Uᵀ *ᵥ z from rfl, hdot_ortho z p, hz]
    have hz1_eig : symmMat C *ᵥ z1 = z1 := by
      calc symmMat C *ᵥ z1
          = (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ z1 := by rw [← hspec]
        _ = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ v1) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hUz1]
        _ = U *ᵥ v1 := by
            congr 1
            ext k
            simp only [Matrix.mulVec_diagonal, v1]
            split_ifs with h1
            · rw [h1, one_mul]
            · rw [mul_zero]
        _ = z1 := rfl
    have hz1_norm : z1 ⬝ᵥ z1 = ∑ k : Fin n, if hH.eigenvalues k = 1 then c k ^ 2 else 0 := by
      rw [← hdot_ortho z1 z1, hUz1]
      unfold dotProduct
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v1]
      split_ifs <;> simp [sq]
    exact ⟨hz1_orth, hz1_eig, hz1_norm⟩

/-- Shared reversible eigenmode reduction: if every `π`-orthogonal eigenvector `u` with
`u ᵥ* C.mat = μ • u` satisfies `|μ| ≤ B` (`0 ≤ B`), then `spectralExp C ≤ B`. -/
private theorem reversible_spectralExp_le_of_eig_bound {n : ℕ} (C : MarkovChain n)
    (hrev : C.IsReversible) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (μ : ℝ) (u : Fin n → ℝ), u ≠ 0 → piInner C.stat u C.stat = 0 →
      u ᵥ* C.mat = μ • u → |μ| ≤ B) :
    spectralExp C ≤ B := by
  have hH := hrev.symmMat_isHermitian
  obtain ⟨hek_prop, hz1_prop⟩ := symmMat_eig_props hrev
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
  refine spectralExp_le_of_forall C hB fun y hy => ?_
  let z := piToEucl C y
  have hz_orth : z ⬝ᵥ piToEucl C C.stat = 0 := by
    rw [dotProduct_piToEucl]; exact hy
  obtain ⟨hqf, hzn⟩ := symmMat_quadForm_sq hrev z
  obtain ⟨hz1_orth, hz1_eig, hz1_norm⟩ := hz1_prop z hz_orth
  let c := Uᵀ *ᵥ z
  let v1 : Fin n → ℝ := fun j => if hH.eigenvalues j = 1 then c j else 0
  let z1 : Fin n → ℝ := U *ᵥ v1
  have hlift : ∀ {μ : ℝ} {w : Fin n → ℝ}, w ≠ 0 → w ⬝ᵥ piToEucl C C.stat = 0 →
      symmMat C *ᵥ w = μ • w → |μ| ≤ B := by
    intro μ w hw_ne hw_orth hw_eig
    let u := euclToPi C w
    have hu_ne : u ≠ 0 := fun h0 => by
      apply hw_ne
      have h0' := congrArg (piToEucl C) h0
      rw [show piToEucl C u = w from piToEucl_euclToPi C w] at h0'
      ext i
      rw [congrFun h0' i]
      simp [piToEucl]
    have hu_orth : piInner C.stat u C.stat = 0 := by
      rw [← dotProduct_piToEucl, piToEucl_euclToPi]; exact hw_orth
    have hu_eig : u ᵥ* C.mat = μ • u := by
      have hsmul : piToEucl C (μ • u) = μ • w := by
        ext i
        simp only [piToEucl, Pi.smul_apply, smul_eq_mul, u, euclToPi]
        have hsi : Real.sqrt (C.stat i) ≠ 0 := Real.sqrt_ne_zero'.mpr (C.stat_pos i)
        field_simp [hsi]
      have hs : piToEucl C (u ᵥ* C.mat) = piToEucl C (μ • u) := by
        rw [piToEucl_vecMul, show piToEucl C u = w from piToEucl_euclToPi C w, hw_eig, hsmul]
      calc u ᵥ* C.mat = euclToPi C (piToEucl C (u ᵥ* C.mat)) := (euclToPi_piToEucl C _).symm
        _ = euclToPi C (piToEucl C (μ • u)) := by rw [hs]
        _ = μ • u := euclToPi_piToEucl C _
    exact hbound μ u hu_ne hu_orth hu_eig
  have hterm : ∀ j : Fin n, hH.eigenvalues j ^ 2 * c j ^ 2 ≤ B ^ 2 * c j ^ 2 := by
    intro j
    by_cases h1 : hH.eigenvalues j = 1
    · by_cases hcj : c j = 0
      · simp [hcj]
      · have hz1_pos : 0 < z1 ⬝ᵥ z1 := by
          rw [hz1_norm]
          have hk_pos : 0 < if hH.eigenvalues j = 1 then c j ^ 2 else 0 := by
            simp [h1, sq_pos_iff.mpr hcj]
          exact lt_of_lt_of_le hk_pos
            (Finset.single_le_sum (f := fun m => if hH.eigenvalues m = 1 then c m ^ 2 else 0)
              (fun m _ => by split_ifs <;> positivity) (Finset.mem_univ j))
        have hz1_ne : z1 ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hz1_pos; linarith
        have hbd := hlift (μ := 1) hz1_ne hz1_orth (by rw [one_smul]; exact hz1_eig)
        rw [abs_one] at hbd
        rw [h1, one_pow, one_mul]
        exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
    · obtain ⟨hek_ne, hek_orth, hek_eig⟩ := hek_prop j h1
      have hbd := hlift hek_ne hek_orth hek_eig
      have hsq : hH.eigenvalues j ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (hH.eigenvalues j)]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hnorm_sq : piNorm C.stat (y ᵥ* C.mat) ^ 2 ≤ B ^ 2 * piNorm C.stat y ^ 2 := by
    rw [piNorm_sq C.stat_pos, piNorm_sq C.stat_pos, ← dotProduct_piToEucl, ← dotProduct_piToEucl,
      piToEucl_vecMul, hqf, hzn, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  calc piNorm C.stat (y ᵥ* C.mat)
      = Real.sqrt (piNorm C.stat (y ᵥ* C.mat) ^ 2) := (Real.sqrt_sq (piNorm_nonneg _ _)).symm
    _ ≤ Real.sqrt (B ^ 2 * piNorm C.stat y ^ 2) := Real.sqrt_le_sqrt hnorm_sq
    _ = B * piNorm C.stat y := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB, Real.sqrt_sq (piNorm_nonneg _ _)]

/-- **Reversible 1-Step Spectral Expansion Bound (`lemma_3_2_reversible_one_step`):**
If `C` is reversible and `IsMixingTime C eps 1` (`0 ≤ eps`), then `λ(C) ≤ 2 * eps`. -/
theorem lemma_3_2_reversible_one_step {n : ℕ} (C : MarkovChain n) (hrev : C.IsReversible)
    {eps : ℝ} (heps : 0 ≤ eps) (hT : IsMixingTime C eps 1) :
    spectralExp C ≤ 2 * eps :=
  reversible_spectralExp_le_of_eig_bound C hrev (by linarith) fun _ _ hu_ne hu_orth hu_eig =>
    abs_eigval_le_two_eps_of_mixing C hT hu_ne hu_orth hu_eig

/-- Exact power law for reversible spectral expansion: for every reversible `C` and `k ≥ 1`,
`λ(C^k) = λ(C)^k`. -/
theorem spectralExp_reversible_pow {n : ℕ} (C : MarkovChain n) (hrev : C.IsReversible)
    {k : ℕ} (hk : 1 ≤ k) :
    spectralExp (C.pow k) = spectralExp C ^ k := by
  refine le_antisymm (spectralExp_pow_le C k) ?_
  have hPow_eig : ∀ (μ : ℝ) (u : Fin n → ℝ) (m : ℕ),
      u ᵥ* C.mat = μ • u → u ᵥ* (C.pow m).mat = (μ ^ m) • u := by
    intro μ u m heig
    induction m with
    | zero => simp [MarkovChain.pow]
    | succ m ih =>
        dsimp only [MarkovChain.pow] at ih ⊢
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, heig, smul_smul,
          pow_succ, mul_comm]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let r : ℝ := spectralExp (C.pow k) ^ (1 / (k : ℝ))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (spectralExp_nonneg _) _
  have hr_pow : r ^ k = spectralExp (C.pow k) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (spectralExp_nonneg _)]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    simp [hk_ne]
  have hC_le_r : spectralExp C ≤ r := by
    refine reversible_spectralExp_le_of_eig_bound C hrev hr_nonneg fun μ u hu_ne hu_orth hu_eig => ?_
    have hpow_le : |μ| ^ k ≤ r ^ k := by
      rw [hr_pow, ← abs_pow]
      refine le_spectralExp_of_witness (C.pow k) hu_ne hu_orth ?_
      change |μ ^ k| * piNorm C.stat u ≤ piNorm C.stat (u ᵥ* (C.pow k).mat)
      rw [hPow_eig μ u k hu_eig, piNorm_smul C.stat_pos]
    exact le_of_pow_le_pow_left₀ (by omega) hr_nonneg hpow_le
  calc spectralExp C ^ k ≤ r ^ k := pow_le_pow_left₀ (spectralExp_nonneg C) hC_le_r k
    _ = spectralExp (C.pow k) := hr_pow

/-- **`CLLM '12` Lemma 3.2 (`lem:mixing-expansion-reversible`):**
If `C` is reversible, `0 ≤ eps`, `1 ≤ T`, and `IsMixingTime C eps T`, then
`λ(C)^T ≤ 2 * eps` and `λ(C) ≤ (2 * eps) ^ (1 / T)`. -/
theorem lemma_3_2_reversible {n : ℕ} (C : MarkovChain n) (hrev : C.IsReversible)
    {eps : ℝ} (heps : 0 ≤ eps) {T : ℕ} (hT_pos : 1 ≤ T) (hT : IsMixingTime C eps T) :
    spectralExp C ^ T ≤ 2 * eps ∧ spectralExp C ≤ (2 * eps) ^ (1 / (T : ℝ)) := by
  have hmix1 : IsMixingTime (C.pow T) eps 1 := by
    intro x hx
    have h := hT x hx
    simpa [MarkovChain.pow, pow_one] using h
  have hle := lemma_3_2_reversible_one_step (C.pow T) (hrev.pow T) heps hmix1
  rw [spectralExp_reversible_pow C hrev hT_pos] at hle
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hrpow : spectralExp C ≤ (2 * eps) ^ (1 / (T : ℝ)) := by
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos (spectralExp_nonneg C) (by linarith) hTp).mpr (by
      simpa only [Real.rpow_natCast] using hle)
  exact ⟨hle, hrpow⟩

/-- **`CLLM '12` Claim 3.1 / General Mixing-to-Spectral Contraction (`claim_3_1_mixing_to_spectral`):**
For ANY (reversible or irreversible) `C : MarkovChain n`, `0 ≤ eps`, and `T : ℕ`,
if `IsMixingTime C eps T`, then `λ(M^T) ≤ √(2 * eps)` (with zero circular self-reference). -/
theorem claim_3_1_mixing_to_spectral {n : ℕ} (C : MarkovChain n) {eps : ℝ} (heps : 0 ≤ eps)
    {T : ℕ} (hT : IsMixingTime C eps T) :
    spectralExp (C.pow T) ≤ Real.sqrt (2 * eps) := by
  let N := C.pow T
  let R := N.revMult
  have hmixR : IsMixingTime R eps 1 := by
    intro x hx
    rw [pow_one]
    have hstep : tvDist (x ᵥ* R.mat) R.stat ≤ tvDist (x ᵥ* N.mat) N.stat := by
      have h1 := N.timeRev.tvDist_vecMul_stat_le (x ᵥ* N.mat)
      change tvDist (x ᵥ* (N.mat * N.timeRev.mat)) N.stat ≤ tvDist (x ᵥ* N.mat) N.stat
      rw [← Matrix.vecMul_vecMul]
      exact h1
    exact hstep.trans (by simpa only [N, MarkovChain.pow] using hT x hx)
  have hR_le := lemma_3_2_reversible_one_step R N.revMult_isReversible heps hmixR
  exact (fill_spectralExp_sq_le N).2.trans (Real.sqrt_le_sqrt hR_le)

/-- **Exact Fill Identity (`fill_spectralExp_sq_eq`):**
`λ(M)^2 = λ(M M̃)` and `λ(M) = √(λ(M M̃))` for every finite-state Markov chain `C`. -/
theorem fill_spectralExp_sq_eq {n : ℕ} (C : MarkovChain n) :
    spectralExp C ^ 2 = spectralExp C.revMult ∧
    spectralExp C = Real.sqrt (spectralExp C.revMult) := by
  have hge : spectralExp C.revMult ≤ spectralExp C ^ 2 := by
    refine reversible_spectralExp_le_of_eig_bound C.revMult C.revMult_isReversible
      (sq_nonneg _) fun μ u hu_ne hu_orth hu_eig => ?_
    have hpos : 0 < piNorm C.stat u ^ 2 :=
      sq_pos_iff.mpr (piNorm_pos_of_ne_zero C.stat_pos hu_ne).ne'
    have hinner : |piInner C.stat (u ᵥ* C.revMult.mat) u| = |μ| * piNorm C.stat u ^ 2 := by
      have habs : |piNorm C.stat u ^ 2| = piNorm C.stat u ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [hu_eig, piInner_smul_left, ← piNorm_sq C.stat_pos, abs_mul, habs]
    have hM : piInner C.stat (u ᵥ* C.revMult.mat) u = piNorm C.stat (u ᵥ* C.mat) ^ 2 := by
      calc piInner C.stat (u ᵥ* C.revMult.mat) u
          = piInner C.stat ((u ᵥ* C.mat) ᵥ* C.timeRev.mat) u := by
            change piInner C.stat (u ᵥ* (C.mat * C.timeRev.mat)) u = _
            rw [← Matrix.vecMul_vecMul]
        _ = piInner C.stat u ((u ᵥ* C.mat) ᵥ* C.timeRev.mat) := piInner_symm _ _ _
        _ = piInner C.stat (u ᵥ* C.mat) (u ᵥ* C.mat) := (C.piInner_vecMul_eq_timeRev _ _).symm
        _ = piNorm C.stat (u ᵥ* C.mat) ^ 2 := (piNorm_sq C.stat_pos _).symm
    have hle : |piInner C.stat (u ᵥ* C.revMult.mat) u| ≤ (spectralExp C ^ 2) * piNorm C.stat u ^ 2 := by
      rw [hM, abs_of_nonneg (sq_nonneg _)]
      have hc := pow_le_pow_left₀ (piNorm_nonneg _ _) (piNorm_vecMul_le_spectralExp_mul C hu_orth) 2
      linarith [show (spectralExp C * piNorm C.stat u) ^ 2 =
        spectralExp C ^ 2 * piNorm C.stat u ^ 2 by ring]
    rw [hinner] at hle
    exact le_of_mul_le_mul_right hle hpos
  have hsq : spectralExp C ^ 2 = spectralExp C.revMult :=
    le_antisymm (fill_spectralExp_sq_le C).1 hge
  refine ⟨hsq, ?_⟩
  rw [← hsq, Real.sqrt_sq (spectralExp_nonneg C)]

end PNP.CLLM12MarkovReversibilizationCore

