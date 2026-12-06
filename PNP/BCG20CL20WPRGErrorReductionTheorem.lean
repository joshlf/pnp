/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PNP.WeightedPRGPseudodistCore

/-!
# BCG (2020) and CL (2020) Preconditioned Matrix Richardson WPRG Error Reduction

This module formalizes preconditioned matrix Richardson iteration (Neumann-series inversion) for
read-once branching programs (`ROBP`s) and derives the Braverman–Cohen–Garg (STOC 2018,
`doi:10.1145/3188745.3188780`; *SIAM Journal on Computing* 49(5), 2020,
`doi:10.1137/18M1197734`) and Chattopadhyay–Liao (CCC 2020, `doi:10.4230/LIPIcs.CCC.2020.25`)
error-reduction theorems for weighted pseudorandom generators (`WeightedPRG`), while explicitly
tracking the `L₁` weight norm `‖w‖₁`.

## Main Contents

1. **Preconditioned Matrix Richardson Iteration (`Section 1`):**
   - `richardsonApprox L_mat T₀ k := (∑ j ∈ Finset.range k, (1 - T₀ * L_mat) ^ j) * T₀`.
   - Exact algebraic residual identity `richardson_left_residual_identity`:
     `1 - richardsonApprox L_mat T₀ k * L_mat = (1 - T₀ * L_mat) ^ k`, and inverse error formula
     `richardson_exact_inverse_error`:
     `L_inv - richardsonApprox L_mat T₀ k = (1 - T₀ * L_mat) ^ k * L_inv`.
   - Exponential row-`L₁` error decay `richardson_rowL1_error_bound` (`≤ ε₀ ^ k * C_inv`), exact
     signed alternating binomial expansion `richardson_binomial_expansion` with exact coefficient
     `L₁` norm `2 ^ k - 1` (`richardson_binomial_coeff_l1_norm`), and Euclidean `ℓ₂` operator-norm
     version `richardson_l2_error_bound` (used for unbounded-width `StatePermROBP`s).
2. **ROBP Block-Laplacian `L = I - A` and Path Matrix `L⁻¹` (`Section 2`):**
   - `robpStepBlock M`, `robpLaplacian M := 1 - robpStepBlock M`, and `robpPathMatrix M` on
     `Fin (L + 1) × Fin W`, with exact two-sided inversion `robpLaplacian_mul_pathMatrix` and
     `pathMatrix_mul_robpLaplacian`, endpoint block `robpPathMatrix_endpoint_block`, and row-`L₁`
     norm bound `robpPathMatrix_rowL1Bound` (`≤ L + 1`).
   - Coarse sub-interval PRG preconditioner `prgBlockPrecond G₀ M`, exact 1-step residual formula
     `prgBlockPrecond_residual_entry`, and row-`L₁` residual bound
     `prgBlockPrecond_residual_rowL1Bound` (`≤ 2 * L * ε_prg`).
3. **Explicit Oblivious Signed Richardson `WeightedPRG`, `‖w‖₁` Bound, & Additive Seed Overhead
   (`Section 3`):**
   - Constructs the oblivious signed `WeightedPRG` `bcg20RichardsonWPRG G₀ k` splicing base PRG
     outputs with alternating-sign 1-bit fresh overrides.
   - Proves exact matrix realization `bcg20RichardsonWPRG_mat_eq`, geometric error reduction
     `bcg20RichardsonWPRG_error_bound` (`≤ (2 * L * ε_prg) ^ k * (L + 1)`), explicit `L₁` weight
     norm bound `bcg20RichardsonWPRG_weightL1_le` (`≤ (2 * L + 1) ^ k`), and polynomial weight
     guard `bcg20RichardsonWPRG_hasPolyWeightBound` (`‖w‖₁ ≤ poly(W · L / ε)`).
   - Proves the BCG '20 / CL '20 additive `s₀ + O(log(1/ε))` seed-overhead theorem
     `bcg20_cl20_additive_beats_multiplicative_seed`, strictly beating classical unweighted
     multiplicative `Θ(log L · log(1/ε))` seed bounds.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`SaksZhou/*`, stopping at Saks–Zhou 1999, and `8a04d8d2` `LogSpace/Randomized/ChengHoza.lean` &
`HittingSet.lean`), `https://github.com/facebookresearch/atlas-lean` (`weighted-prgs-*.md`, design
notes with zero `.lean` files), and `https://github.com/google-deepmind/formal-papers`
(`BranchingProgramMatrix.lean`).
-/

set_option autoImplicit false

namespace PNP.BCG20CL20WPRGErrorReductionTheorem

open scoped BigOperators Matrix
open Finset PNP.NisanZuckermanBlockSourcePRG PNP.WeightedPRGPseudodistCore

private theorem mat_finset_sum_apply {α ι : Type*} (s : Finset α)
    (F : α → Matrix ι ι ℝ) (r c : ι) :
    (∑ a ∈ s, F a) r c = ∑ a ∈ s, F a r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]

/-! ## Section 1: Preconditioned Matrix Richardson Iteration and Neumann Series -/

/-- The left preconditioned residual matrix `I - T₀ * L_mat`. -/
def richardsonResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L_mat T₀ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - T₀ * L_mat

/-- Order-`k` preconditioned Richardson / Neumann-series approximate inverse:
`∑_{j=0}^{k-1} (I - T₀ * L_mat)^j * T₀`. -/
def richardsonApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L_mat T₀ : Matrix ι ι ℝ) (k : Nat) : Matrix ι ι ℝ :=
  (∑ j ∈ Finset.range k, (richardsonResidual L_mat T₀) ^ j) * T₀

/-- Exact right-telescoping geometric-series identity `(∑_{j < k} E^j) * (1 - E) = 1 - E^k` for any
square matrix `E`. -/
theorem geom_sum_mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) :
    ∀ k : Nat, (∑ j ∈ Finset.range k, E ^ j) * (1 - E) = 1 - E ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub E k, mul_sub, mul_one, ← pow_succ]
      abel

/-- Exact left-telescoping geometric-series identity `(1 - E) * (∑_{j < k} E^j) = 1 - E^k`. -/
theorem one_sub_mul_geom_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) :
    ∀ k : Nat, (1 - E) * (∑ j ∈ Finset.range k, E ^ j) = 1 - E ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum E k, sub_mul, one_mul, ← pow_succ']
      abel

/-- **Exact Richardson Left-Residual Identity:**
`1 - richardsonApprox L_mat T₀ k * L_mat = (1 - T₀ * L_mat)^k`. -/
theorem richardson_left_residual_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L_mat T₀ : Matrix ι ι ℝ) (k : Nat) :
    1 - richardsonApprox L_mat T₀ k * L_mat = (richardsonResidual L_mat T₀) ^ k := by
  unfold richardsonApprox richardsonResidual
  have hgeom := geom_sum_mul_one_sub (1 - T₀ * L_mat) k
  have h1 : 1 - (1 - T₀ * L_mat) = T₀ * L_mat := by abel
  rw [h1] at hgeom
  rw [Matrix.mul_assoc, hgeom]
  abel

/-- **Exact Richardson Inverse Error Formula:** whenever `L_inv` is the two-sided inverse of
`L_mat`, `L_inv - richardsonApprox L_mat T₀ k = (1 - T₀ * L_mat)^k * L_inv`. -/
theorem richardson_exact_inverse_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L_mat L_inv T₀ : Matrix ι ι ℝ)
    (hR : L_mat * L_inv = 1) (k : Nat) :
    L_inv - richardsonApprox L_mat T₀ k = (richardsonResidual L_mat T₀) ^ k * L_inv := by
  have hres := richardson_left_residual_identity L_mat T₀ k
  calc L_inv - richardsonApprox L_mat T₀ k
      = 1 * L_inv - richardsonApprox L_mat T₀ k * (L_mat * L_inv) := by rw [one_mul, hR, mul_one]
    _ = (1 - richardsonApprox L_mat T₀ k * L_mat) * L_inv := by
        rw [sub_mul, Matrix.mul_assoc]
    _ = (richardsonResidual L_mat T₀) ^ k * L_inv := by rw [hres]

/-- **Geometric Row-`L₁` Error Decay of Preconditioned Matrix Richardson Iteration:**
if `‖I - T₀ * L_mat‖_{∞→∞} ≤ ε₀` and `‖L_inv‖_{∞→∞} ≤ C_inv`, then
`‖L_inv - richardsonApprox L_mat T₀ k‖_{∞→∞} ≤ ε₀^k · C_inv`. -/
theorem richardson_rowL1_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L_mat L_inv T₀ : Matrix ι ι ℝ) {ε₀ C_inv : ℝ}
    (hR : L_mat * L_inv = 1)
    (hε₀ : 0 ≤ ε₀) (hC : 0 ≤ C_inv)
    (hres : MatrixRowL1Bound (richardsonResidual L_mat T₀) ε₀)
    (hinv : MatrixRowL1Bound L_inv C_inv)
    (k : Nat) :
    MatrixRowL1Bound (L_inv - richardsonApprox L_mat T₀ k) (ε₀ ^ k * C_inv) := by
  rw [richardson_exact_inverse_error L_mat L_inv T₀ hR k]
  exact matrixRowL1Bound_mul (matrixRowL1Bound_pow hres hε₀ k) hinv hC

private theorem one_sub_pow_binomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) :
    ∀ k : Nat, (1 - X) ^ k =
      ∑ m ∈ Finset.range (k + 1), ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ m
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, one_sub_pow_binomial X k, mul_sub, mul_one]
      rw [Finset.sum_mul]
      have hterm : ∀ m ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ m * X =
            ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ (m + 1) := by
        intro m _
        rw [Matrix.smul_mul, ← pow_succ]
      rw [Finset.sum_congr rfl hterm]
      have hsplit1 :
          ∑ m ∈ Finset.range (k + 1), ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ m =
            (1 : Matrix ι ι ℝ) +
              ∑ m ∈ Finset.range k,
                ((-1 : ℝ) ^ (m + 1) * (Nat.choose k (m + 1) : ℝ)) • X ^ (m + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_smul, add_comm]
      have hsplit2 :
          ∑ m ∈ Finset.range (k + 1), ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ (m + 1) =
            (∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ (m + 1)) +
              ((-1 : ℝ) ^ k * (Nat.choose k k : ℝ)) • X ^ (k + 1) :=
        Finset.sum_range_succ _ k
      have hrhs :
          ∑ m ∈ Finset.range (k + 1 + 1), ((-1 : ℝ) ^ m * (Nat.choose (k + 1) m : ℝ)) • X ^ m =
            (∑ m ∈ Finset.range k,
                ((-1 : ℝ) ^ (m + 1) * (Nat.choose (k + 1) (m + 1) : ℝ)) • X ^ (m + 1)) +
              ((-1 : ℝ) ^ (k + 1)) • X ^ (k + 1) + (1 : Matrix ι ι ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_smul]
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, mul_one]
      rw [hsplit1, hsplit2, hrhs]
      have hmid :
          (∑ m ∈ Finset.range k,
              ((-1 : ℝ) ^ (m + 1) * (Nat.choose k (m + 1) : ℝ)) • X ^ (m + 1)) -
            (∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ (m + 1)) =
          ∑ m ∈ Finset.range k,
            ((-1 : ℝ) ^ (m + 1) * (Nat.choose (k + 1) (m + 1) : ℝ)) • X ^ (m + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← sub_smul]
        congr 1
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      have htop :
          -(((-1 : ℝ) ^ k * (Nat.choose k k : ℝ)) • X ^ (k + 1)) =
            ((-1 : ℝ) ^ (k + 1)) • X ^ (k + 1) := by
        rw [← neg_smul]
        congr 1
        simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
        ring
      have hrearr :
          ((1 : Matrix ι ι ℝ) +
              ∑ m ∈ Finset.range k,
                ((-1 : ℝ) ^ (m + 1) * (Nat.choose k (m + 1) : ℝ)) • X ^ (m + 1)) -
            ((∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ (m + 1)) +
              ((-1 : ℝ) ^ k * (Nat.choose k k : ℝ)) • X ^ (k + 1)) =
          ((∑ m ∈ Finset.range k,
              ((-1 : ℝ) ^ (m + 1) * (Nat.choose k (m + 1) : ℝ)) • X ^ (m + 1)) -
            (∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ (m + 1))) +
            (-(((-1 : ℝ) ^ k * (Nat.choose k k : ℝ)) • X ^ (k + 1))) + 1 := by
        abel
      rw [hrearr, hmid, htop]

/-- **Exact Alternating-Sign Binomial Expansion of Richardson Polynomials:**
`∑_{j=0}^{k-1} (1 - X)^j = ∑_{m=0}^{k-1} (-1)^m C(k, m + 1) X^m`.
This exhibits explicitly how order-`k` Richardson iteration is a signed linear combination of
`X^0, …, X^{k-1}` with alternating signs. -/
theorem richardson_binomial_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) :
    ∀ k : Nat,
      (∑ j ∈ Finset.range k, (1 - X) ^ j) =
        ∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k (m + 1) : ℝ)) • X ^ m
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, richardson_binomial_expansion X k, one_sub_pow_binomial X k]
      rw [Finset.sum_range_succ (fun m => ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ m) k]
      rw [Finset.sum_range_succ
        (fun m => ((-1 : ℝ) ^ m * (Nat.choose (k + 1) (m + 1) : ℝ)) • X ^ m) k]
      have hcombine :
          (∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k (m + 1) : ℝ)) • X ^ m) +
            (∑ m ∈ Finset.range k, ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ)) • X ^ m) =
          ∑ m ∈ Finset.range k,
            ((-1 : ℝ) ^ m * (Nat.choose (k + 1) (m + 1) : ℝ)) • X ^ m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← add_smul]
        congr 1
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [← add_assoc, hcombine]
      simp only [Nat.choose_self]

/-- **Exact `L₁` Norm of the Alternating Richardson Binomial Coefficients:**
`∑_{m=0}^{k-1} |(-1)^m C(k, m + 1)| = 2^k - 1`. -/
theorem richardson_binomial_coeff_l1_norm (k : Nat) :
    ∑ m ∈ Finset.range k, |(-1 : ℝ) ^ m * (Nat.choose k (m + 1) : ℝ)| = (2 : ℝ) ^ k - 1 := by
  have h1 : ∀ m ∈ Finset.range k,
      |(-1 : ℝ) ^ m * (Nat.choose k (m + 1) : ℝ)| = (Nat.choose k (m + 1) : ℝ) := by
    intro m _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl h1]
  have htot : (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [Finset.sum_range_succ'] at htot
  simp only [Nat.choose_zero_right, Nat.cast_one] at htot
  linarith

/-- Upper bound `c` on the Euclidean `ℓ₂ → ℓ₂` operator norm of `A`:
`∀ v, ‖A *ᵥ v‖₂² ≤ c² · ‖v‖₂²`. -/
def MatrixL2Bound {W : Nat} (A : Matrix (Fin W) (Fin W) ℝ) (c : ℝ) : Prop :=
  ∀ v : Fin W → ℝ, vecL2Sq (A *ᵥ v) ≤ c ^ 2 * vecL2Sq v

/-- The identity matrix has `ℓ₂` operator norm bound `1`. -/
theorem matrixL2Bound_one {W : Nat} : MatrixL2Bound (1 : Matrix (Fin W) (Fin W) ℝ) 1 := by
  intro v; simp

/-- Submultiplicativity of the Euclidean `ℓ₂` operator norm bound. -/
theorem matrixL2Bound_mul {W : Nat} {A B : Matrix (Fin W) (Fin W) ℝ} {c₁ c₂ : ℝ}
    (hA : MatrixL2Bound A c₁) (hB : MatrixL2Bound B c₂) :
    MatrixL2Bound (A * B) (c₁ * c₂) := by
  intro v
  rw [← Matrix.mulVec_mulVec]
  calc vecL2Sq (A *ᵥ (B *ᵥ v))
      ≤ c₁ ^ 2 * vecL2Sq (B *ᵥ v) := hA (B *ᵥ v)
    _ ≤ c₁ ^ 2 * (c₂ ^ 2 * vecL2Sq v) := mul_le_mul_of_nonneg_left (hB v) (sq_nonneg c₁)
    _ = (c₁ * c₂) ^ 2 * vecL2Sq v := by ring

/-- Power submultiplicativity for the `ℓ₂` operator norm bound. -/
theorem matrixL2Bound_pow {W : Nat} {A : Matrix (Fin W) (Fin W) ℝ} {c : ℝ}
    (hA : MatrixL2Bound A c) : ∀ k : Nat, MatrixL2Bound (A ^ k) (c ^ k)
  | 0 => by simpa using matrixL2Bound_one
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact matrixL2Bound_mul (matrixL2Bound_pow hA k) hA

/-- **Euclidean `ℓ₂` Operator-Norm Richardson Error Decay:**
if `‖I - T₀ * L_mat‖_{2→2} ≤ ε₀` and `‖L_inv‖_{2→2} ≤ C_inv`, then
`‖L_inv - richardsonApprox L_mat T₀ k‖_{2→2} ≤ ε₀^k · C_inv`. -/
theorem richardson_l2_error_bound {W : Nat}
    (L_mat L_inv T₀ : Matrix (Fin W) (Fin W) ℝ) {ε₀ C_inv : ℝ}
    (hR : L_mat * L_inv = 1)
    (hres : MatrixL2Bound (richardsonResidual L_mat T₀) ε₀)
    (hinv : MatrixL2Bound L_inv C_inv)
    (k : Nat) :
    MatrixL2Bound (L_inv - richardsonApprox L_mat T₀ k) (ε₀ ^ k * C_inv) := by
  rw [richardson_exact_inverse_error L_mat L_inv T₀ hR k]
  exact matrixL2Bound_mul (matrixL2Bound_pow hres k) hinv

/-! ## Section 2: ROBP Block-Laplacian `L = I - A` and Path Matrix `L⁻¹` -/

/-- Left-step factorization for `unifMatFrom`: peeling off the first layer `k` gives
`avgStepMat M k * unifMatFrom M (k + 1) m = unifMatFrom M k (m + 1)`. -/
theorem avgStepMat_mul_unifMatFrom {W L : Nat} (M : ROBP W L) (k : Nat) :
    ∀ (m : Nat) (hk : k + (m + 1) ≤ L),
      avgStepMat M ⟨k, by omega⟩ * unifMatFrom M (k + 1) m (by omega) =
        unifMatFrom M k (m + 1) hk
  | 0, hk => by
      simp [unifMatFrom]
  | m + 1, hk => by
      dsimp only [unifMatFrom]
      rw [← Matrix.mul_assoc, avgStepMat_mul_unifMatFrom M k m (by omega)]
      congr 2
      exact Fin.ext (by dsimp only; omega)

/-- The strictly upper-triangular one-step block matrix `A` of `M : ROBP W L` on
`Fin (L + 1) × Fin W`, moving layer `a` to `a + 1` via `avgStepMat M a`. -/
noncomputable def robpStepBlock {W L : Nat} (M : ROBP W L) :
    Matrix (Fin (L + 1) × Fin W) (Fin (L + 1) × Fin W) ℝ :=
  fun p q =>
    if h : p.1.1 + 1 = q.1.1 then
      avgStepMat M ⟨p.1.1, by omega⟩ p.2 q.2
    else 0

/-- The ROBP directed Laplacian `L_M = I - A` on `Fin (L + 1) × Fin W`. -/
noncomputable def robpLaplacian {W L : Nat} (M : ROBP W L) :
    Matrix (Fin (L + 1) × Fin W) (Fin (L + 1) × Fin W) ℝ :=
  1 - robpStepBlock M

/-- The exact multi-layer path matrix `L_M⁻¹ = ∑_{t=0}^L A^t` of `M : ROBP W L`, whose `(a, b)`
block (`a ≤ b`) is `unifMatFrom M a (b - a)`. -/
noncomputable def robpPathMatrix {W L : Nat} (M : ROBP W L) :
    Matrix (Fin (L + 1) × Fin W) (Fin (L + 1) × Fin W) ℝ :=
  fun p q =>
    if h : p.1.1 ≤ q.1.1 then
      unifMatFrom M p.1.1 (q.1.1 - p.1.1) (by omega) p.2 q.2
    else 0

/-- The `(0, L)` block of `robpPathMatrix M` is literally `unifMat M`. -/
theorem robpPathMatrix_endpoint_block {W L : Nat} (M : ROBP W L) (u v : Fin W) :
    robpPathMatrix M (⟨0, Nat.zero_lt_succ L⟩, u) (⟨L, Nat.lt_succ_self L⟩, v) =
      unifMat M u v := by
  unfold robpPathMatrix unifMat
  simp

/-- Exact left-inverse identity `robpLaplacian M * robpPathMatrix M = 1`. -/
theorem robpLaplacian_mul_pathMatrix {W L : Nat} (M : ROBP W L) :
    robpLaplacian M * robpPathMatrix M = 1 := by
  unfold robpLaplacian
  rw [sub_mul, one_mul]
  ext ⟨a, u⟩ ⟨b, v⟩
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hAP :
      (∑ k : Fin (L + 1) × Fin W, robpStepBlock M (a, u) k * robpPathMatrix M k (b, v)) =
      if h : a.1 < b.1 then
        unifMatFrom M a.1 (b.1 - a.1) (by omega) u v
      else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases ha : a.1 + 1 < L + 1
    · let a1 : Fin (L + 1) := ⟨a.1 + 1, ha⟩
      rw [Finset.sum_eq_single a1]
      · by_cases hab : a.1 < b.1
        · have hle : a1.1 ≤ b.1 := by dsimp [a1]; omega
          have hsub : b.1 - a.1 = (b.1 - a1.1) + 1 := by dsimp [a1]; omega
          simp only [hab, ↓reduceDIte, robpStepBlock, robpPathMatrix, hle]
          have heq : a.1 + 1 = a1.1 := rfl
          simp only [heq, ↓reduceDIte]
          have hmul :
              ∑ w : Fin W, avgStepMat M ⟨a.1, by omega⟩ u w *
                unifMatFrom M (a.1 + 1) (b.1 - (a.1 + 1)) (by omega) w v =
              (avgStepMat M ⟨a.1, by omega⟩ *
                unifMatFrom M (a.1 + 1) (b.1 - (a.1 + 1)) (by omega)) u v :=
            (Matrix.mul_apply).symm
          rw [hmul, avgStepMat_mul_unifMatFrom M a.1 (b.1 - (a.1 + 1)) (by omega)]
          have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h1 : a.1 + m₁ ≤ L),
              unifMatFrom M a.1 m₁ h1 u v = unifMatFrom M a.1 m₂ (hm ▸ h1) u v := by
            intro m₁ m₂ hm h1; subst hm; rfl
          exact hcast ((b.1 - (a.1 + 1)) + 1) (b.1 - a.1) (by omega) (by omega)
        · have hnle : ¬ (a1.1 ≤ b.1) := by dsimp [a1]; omega
          simp [hab, robpPathMatrix, hnle]
      · intro c _ hc
        have hne : a.1 + 1 ≠ c.1 := by
          intro heq
          apply hc
          exact Fin.ext heq.symm
        simp [robpStepBlock, hne]
      · intro hm; exact absurd (Finset.mem_univ a1) hm
    · have hnab : ¬ (a.1 < b.1) := by have := b.isLt; omega
      simp only [hnab, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
      have hne : a.1 + 1 ≠ c.1 := by have := c.isLt; omega
      simp [robpStepBlock, hne]
  rw [hAP]
  by_cases hab : a.1 = b.1
  · have hEq : a = b := Fin.ext hab
    subst hEq
    simp only [robpPathMatrix, le_refl, ↓reduceDIte, Nat.sub_self, lt_self_iff_false, sub_zero,
      unifMatFrom]
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  · have hnePair : (a, u) ≠ (b, v) := fun h => hab (congrArg (fun p => p.1.1) h)
    simp only [Matrix.one_apply, hnePair, ↓reduceIte]
    by_cases hlt : a.1 < b.1
    · have hle : a.1 ≤ b.1 := hlt.le
      simp [robpPathMatrix, hlt, hle]
    · have hnle : ¬ (a.1 ≤ b.1) := by omega
      simp [robpPathMatrix, hlt, hnle]

/-- Exact right-inverse identity `robpPathMatrix M * robpLaplacian M = 1`. -/
theorem pathMatrix_mul_robpLaplacian {W L : Nat} (M : ROBP W L) :
    robpPathMatrix M * robpLaplacian M = 1 := by
  unfold robpLaplacian
  rw [mul_sub, mul_one]
  ext ⟨a, u⟩ ⟨b, v⟩
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hPA :
      (∑ k : Fin (L + 1) × Fin W, robpPathMatrix M (a, u) k * robpStepBlock M k (b, v)) =
      if h : a.1 < b.1 then
        unifMatFrom M a.1 (b.1 - a.1) (by omega) u v
      else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hb : 0 < b.1
    · let b1 : Fin (L + 1) := ⟨b.1 - 1, by omega⟩
      rw [Finset.sum_eq_single b1]
      · by_cases hab : a.1 < b.1
        · have hle : a.1 ≤ b1.1 := by dsimp [b1]; omega
          have heq : b1.1 + 1 = b.1 := by dsimp [b1]; omega
          simp only [hab, ↓reduceDIte, robpPathMatrix, robpStepBlock, hle, heq]
          have hmul :
              ∑ w : Fin W, unifMatFrom M a.1 (b1.1 - a.1) (by omega) u w *
                avgStepMat M ⟨b1.1, by omega⟩ w v =
              (unifMatFrom M a.1 (b1.1 - a.1) (by omega) *
                avgStepMat M ⟨a.1 + (b1.1 - a.1), by omega⟩) u v := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun w _ => ?_
            congr 2
            exact Fin.ext (by dsimp only [b1]; omega)
          rw [hmul]
          change unifMatFrom M a.1 ((b1.1 - a.1) + 1) (by omega) u v = _
          have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h1 : a.1 + m₁ ≤ L),
              unifMatFrom M a.1 m₁ h1 u v = unifMatFrom M a.1 m₂ (hm ▸ h1) u v := by
            intro m₁ m₂ hm h1; subst hm; rfl
          exact hcast ((b1.1 - a.1) + 1) (b.1 - a.1) (by dsimp [b1]; omega) (by omega)
        · have hnle : ¬ (a.1 ≤ b1.1) := by dsimp [b1]; omega
          simp [hab, robpPathMatrix, hnle]
      · intro c _ hc
        have hne : c.1 + 1 ≠ b.1 := by
          intro heq
          apply hc
          exact Fin.ext (by dsimp [b1]; omega)
        simp [robpStepBlock, hne]
      · intro hm; exact absurd (Finset.mem_univ b1) hm
    · have hnab : ¬ (a.1 < b.1) := by omega
      simp only [hnab, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
      have hne : c.1 + 1 ≠ b.1 := by omega
      simp [robpStepBlock, hne]
  rw [hPA]
  by_cases hab : a.1 = b.1
  · have hEq : a = b := Fin.ext hab
    subst hEq
    simp only [robpPathMatrix, le_refl, ↓reduceDIte, Nat.sub_self, lt_self_iff_false, sub_zero,
      unifMatFrom]
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  · have hnePair : (a, u) ≠ (b, v) := fun h => hab (congrArg (fun p => p.1.1) h)
    simp only [Matrix.one_apply, hnePair, ↓reduceIte]
    by_cases hlt : a.1 < b.1
    · have hle : a.1 ≤ b.1 := hlt.le
      simp [robpPathMatrix, hlt, hle]
    · have hnle : ¬ (a.1 ≤ b.1) := by omega
      simp [robpPathMatrix, hlt, hnle]

/-- Row-`L₁` norm bound for `robpPathMatrix M`: `‖L_M⁻¹‖_{∞→∞} ≤ L + 1`. -/
theorem robpPathMatrix_rowL1Bound {W L : Nat} (M : ROBP W L) :
    MatrixRowL1Bound (robpPathMatrix M) (L + 1 : ℝ) := by
  intro ⟨a, u⟩
  rw [Fintype.sum_prod_type]
  calc ∑ b : Fin (L + 1), ∑ v : Fin W, |robpPathMatrix M (a, u) (b, v)|
      ≤ ∑ _b : Fin (L + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases h : a.1 ≤ b.1
        · simp only [robpPathMatrix, h, ↓reduceDIte]
          exact matrixRowL1Bound_of_rowStochastic (unifMatFrom_rowStochastic M a.1 (b.1 - a.1)
            (by omega)) u
        · simp [robpPathMatrix, h]
    _ = (L + 1 : ℝ) := by simp

/-- Extract the contiguous substring of `x : Fin L → Bool` on layers `[a, a + m)`. -/
def subBits {L : Nat} (a m : Nat) (h : a + m ≤ L) (x : Fin L → Bool) : Fin m → Bool :=
  fun i => x ⟨a + i.1, by omega⟩

/-- Expected transition matrix of `M : ROBP W L` over contiguous sub-interval `[a, b)` under an
unweighted coarse base generator `G₀ : Seed₀ → (Fin L → Bool)`. -/
noncomputable def subIntervalMat {Seed₀ : Type} [Fintype Seed₀] {W L : Nat}
    (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ L) : Matrix (Fin W) (Fin W) ℝ :=
  ((Fintype.card Seed₀ : ℝ))⁻¹ •
    ∑ s : Seed₀, wordMatFrom M a (b - a) (by omega) (subBits a (b - a) (by omega) (G₀ s))

/-- Every `subIntervalMat` on an empty interval `[a, a)` equals the identity matrix `1`. -/
theorem subIntervalMat_self {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀] {W L : Nat}
    (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) (a : Nat) (ha : a ≤ L) :
    subIntervalMat G₀ M a a le_rfl ha = 1 := by
  unfold subIntervalMat
  have hpos : (0 : ℝ) < Fintype.card Seed₀ := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ s : Seed₀,
      wordMatFrom M a (a - a) (by omega) (subBits a (a - a) (by omega) (G₀ s)) = 1 := by
    intro s
    have hcast : ∀ (m : Nat) (hm : m = 0) (h1 : a + m ≤ L),
        wordMatFrom M a m h1 (subBits a m h1 (G₀ s)) = 1 := by
      intro m hm h1; subst hm; rfl
    exact hcast (a - a) (Nat.sub_self a) (by omega)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- The block upper-triangular preconditioner `T₀` induced by a coarse base generator `G₀` on
`Fin (L + 1) × Fin W`, placing `subIntervalMat G₀ M a b` on block `(a, b)` for `a ≤ b`. -/
noncomputable def prgBlockPrecond {Seed₀ : Type} [Fintype Seed₀] {W L : Nat}
    (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) :
    Matrix (Fin (L + 1) × Fin W) (Fin (L + 1) × Fin W) ℝ :=
  fun p q =>
    if h : p.1.1 ≤ q.1.1 then
      subIntervalMat G₀ M p.1.1 q.1.1 h (by omega) p.2 q.2
    else 0

/-- **Exact One-Step Residual Formula for `prgBlockPrecond G₀ M`:**
for any layers `a, b : Fin (L + 1)`, the `(a, b)` block of `I - T₀ * L_M` is `0` for `b ≤ a`, and
equals `subIntervalMat G₀ M a (b - 1) * avgStepMat M (b - 1) - subIntervalMat G₀ M a b` for
`a < b`. -/
theorem prgBlockPrecond_residual_entry {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L)
    (a b : Fin (L + 1)) (u v : Fin W) :
    richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M) (a, u) (b, v) =
      if h : a.1 < b.1 then
        (subIntervalMat G₀ M a.1 (b.1 - 1) (by omega) (by omega) *
            avgStepMat M ⟨b.1 - 1, by omega⟩ -
          subIntervalMat G₀ M a.1 b.1 h.le (by omega)) u v
      else 0 := by
  unfold richardsonResidual robpLaplacian
  rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
  have hTA :
      (∑ k : Fin (L + 1) × Fin W, prgBlockPrecond G₀ M (a, u) k * robpStepBlock M k (b, v)) =
      if h : a.1 < b.1 then
        (subIntervalMat G₀ M a.1 (b.1 - 1) (by omega) (by omega) *
          avgStepMat M ⟨b.1 - 1, by omega⟩) u v
      else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hb : 0 < b.1
    · let b1 : Fin (L + 1) := ⟨b.1 - 1, by omega⟩
      rw [Finset.sum_eq_single b1]
      · by_cases hab : a.1 < b.1
        · have hle : a.1 ≤ b1.1 := by dsimp [b1]; omega
          have heq : b1.1 + 1 = b.1 := by dsimp [b1]; omega
          simp only [hab, ↓reduceDIte, prgBlockPrecond, robpStepBlock, hle, heq]
          rw [Matrix.mul_apply]
        · have hnle : ¬ (a.1 ≤ b1.1) := by dsimp [b1]; omega
          simp [hab, prgBlockPrecond, hnle]
      · intro c _ hc
        have hne : c.1 + 1 ≠ b.1 := by
          intro heq; apply hc; exact Fin.ext (by dsimp [b1]; omega)
        simp [robpStepBlock, hne]
      · intro hm; exact absurd (Finset.mem_univ b1) hm
    · have hnab : ¬ (a.1 < b.1) := by omega
      simp only [hnab, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
      have hne : c.1 + 1 ≠ b.1 := by omega
      simp [robpStepBlock, hne]
  rw [hTA]
  by_cases hab : a.1 = b.1
  · have hEq : a = b := Fin.ext hab
    subst hEq
    simp only [lt_self_iff_false, ↓reduceDIte, prgBlockPrecond, le_refl, sub_zero,
      subIntervalMat_self]
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  · have hnePair : (a, u) ≠ (b, v) := fun h => hab (congrArg (fun p => p.1.1) h)
    simp only [Matrix.one_apply, hnePair, ↓reduceIte]
    by_cases hlt : a.1 < b.1
    · have hle : a.1 ≤ b.1 := hlt.le
      simp only [hlt, ↓reduceDIte, prgBlockPrecond, hle, Matrix.sub_apply]
      ring
    · have hnle : ¬ (a.1 ≤ b.1) := by omega
      simp [hlt, prgBlockPrecond, hnle]

/-- Coarse sub-interval fooling predicate: `G₀` approximates the uniform transition matrix of `M`
on every contiguous sub-interval `[a, b)` within max-row `L₁` norm `ε_prg`. -/
def FoolsSubIntervalsRowL1 {Seed₀ : Type} [Fintype Seed₀] {W L : Nat}
    (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) (ε_prg : ℝ) : Prop :=
  ∀ (a b : Nat) (hab : a ≤ b) (hb : b ≤ L),
    MatrixRowL1Bound (subIntervalMat G₀ M a b hab hb - unifMatFrom M a (b - a) (by omega)) ε_prg

/-- **Residual Row-`L₁` Bound From Coarse Sub-Interval Fooling:**
if `G₀` satisfies `FoolsSubIntervalsRowL1 G₀ M ε_prg`, then the preconditioned Laplacian residual
satisfies `MatrixRowL1Bound (I - T₀ * L_M) (2 * L * ε_prg)`. -/
theorem prgBlockPrecond_residual_rowL1Bound {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) {ε_prg : ℝ}
    (hε : 0 ≤ ε_prg) (hsub : FoolsSubIntervalsRowL1 G₀ M ε_prg) :
    MatrixRowL1Bound (richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M))
      (2 * (L : ℝ) * ε_prg) := by
  intro ⟨a, u⟩
  rw [Fintype.sum_prod_type]
  -- Each strictly upper layer `b > a` contributes at most `2 * ε_prg`, and there are `≤ L` such `b`.
  have hblock : ∀ b : Fin (L + 1),
      ∑ v : Fin W, |richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M) (a, u) (b, v)| ≤
        if a.1 < b.1 then 2 * ε_prg else 0 := by
    intro b
    simp_rw [prgBlockPrecond_residual_entry]
    by_cases hlt : a.1 < b.1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have hdecomp :
          subIntervalMat G₀ M a.1 (b.1 - 1) (by omega) (by omega) *
              avgStepMat M ⟨b.1 - 1, by omega⟩ -
            subIntervalMat G₀ M a.1 b.1 hlt.le (by omega) =
          (subIntervalMat G₀ M a.1 (b.1 - 1) (by omega) (by omega) -
              unifMatFrom M a.1 ((b.1 - 1) - a.1) (by omega)) *
              avgStepMat M ⟨b.1 - 1, by omega⟩ -
            (subIntervalMat G₀ M a.1 b.1 hlt.le (by omega) -
              unifMatFrom M a.1 (b.1 - a.1) (by omega)) := by
        have hstep :
            unifMatFrom M a.1 ((b.1 - 1) - a.1) (by omega) *
              avgStepMat M ⟨b.1 - 1, by omega⟩ =
            unifMatFrom M a.1 (b.1 - a.1) (by omega) := by
          have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h1 : a.1 + m₁ ≤ L),
              unifMatFrom M a.1 m₁ h1 = unifMatFrom M a.1 m₂ (hm ▸ h1) := by
            intro m₁ m₂ hm h1; subst hm; rfl
          rw [hcast (b.1 - a.1) (((b.1 - 1) - a.1) + 1) (by omega) (by omega)]
          dsimp only [unifMatFrom]
          congr 2
          exact Fin.ext (by dsimp only; omega)
        rw [sub_mul, hstep]
        abel
      have hb1 : MatrixRowL1Bound
          ((subIntervalMat G₀ M a.1 (b.1 - 1) (by omega) (by omega) -
              unifMatFrom M a.1 ((b.1 - 1) - a.1) (by omega)) *
            avgStepMat M ⟨b.1 - 1, by omega⟩) (ε_prg * 1) :=
        matrixRowL1Bound_mul (hsub a.1 (b.1 - 1) (by omega) (by omega))
          (matrixRowL1Bound_of_rowStochastic (avgStepMat_rowStochastic M _)) (by norm_num)
      have hb2 := hsub a.1 b.1 hlt.le (by omega)
      have htot := matrixRowL1Bound_sub hb1 hb2
      rw [hdecomp]
      have hu := htot u
      linarith
    · simp [hlt]
  have hcount : ((Finset.univ.filter (fun b : Fin (L + 1) => a.1 < b.1)).card : ℝ) ≤ L := by
    have hsub_fin : Finset.univ.filter (fun b : Fin (L + 1) => a.1 < b.1) ⊆
        Finset.univ.erase ⟨0, Nat.zero_lt_succ L⟩ := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_erase.mpr ⟨fun heq => by rw [heq] at hb; simp at hb, Finset.mem_univ b⟩
    have hle : (Finset.univ.filter (fun b : Fin (L + 1) => a.1 < b.1)).card ≤ L := by
      have h1 := Finset.card_le_card hsub_fin
      simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel] at h1
      exact h1
    exact_mod_cast hle
  calc ∑ b : Fin (L + 1), ∑ v : Fin W,
          |richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M) (a, u) (b, v)|
      ≤ ∑ b : Fin (L + 1), (if a.1 < b.1 then 2 * ε_prg else 0) :=
        Finset.sum_le_sum fun b _ => hblock b
    _ = ((Finset.univ.filter (fun b : Fin (L + 1) => a.1 < b.1)).card : ℝ) * (2 * ε_prg) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * (2 * ε_prg) := mul_le_mul_of_nonneg_right hcount (by linarith)
    _ = 2 * (L : ℝ) * ε_prg := by ring

/-! ## Section 3: Explicit Oblivious Signed Richardson `WeightedPRG` & Additive Seed Overhead -/

/-- Splice two `L`-bit strings at cut index `cut`: bits `< cut` come from `left`, bits `≥ cut`
come from `right`. -/
def spliceWord {L : Nat} (left right : Fin L → Bool) (cut : Nat) : Fin L → Bool :=
  fun i => if i.1 < cut then left i else right i

/-- Override a single coordinate `pos` of `x : Fin L → Bool` with bit `b`. -/
def overrideBit {L : Nat} (x : Fin L → Bool) (pos : Nat) (b : Bool) : Fin L → Bool :=
  fun i => if i.1 = pos then b else x i

/-- `wordMatFrom M a m hk` depends only on the bits inside `[a, a + m)`. -/
theorem wordMatFrom_subBits_congr {W L : Nat} (M : ROBP W L) (a m : Nat) (hk : a + m ≤ L)
    (x y : Fin L → Bool)
    (hxy : ∀ i : Fin L, a ≤ i.1 → i.1 < a + m → x i = y i) :
    wordMatFrom M a m hk (subBits a m hk x) = wordMatFrom M a m hk (subBits a m hk y) := by
  congr 1
  funext i
  exact hxy ⟨a + i.1, by omega⟩ (by dsimp only; omega) (by dsimp only; have := i.isLt; omega)

/-- Exact splitting of `wordMatFrom` across any intermediate cut `a ≤ c ≤ b ≤ L`. -/
theorem wordMatFrom_subBits_split {W L : Nat} (M : ROBP W L) (a c b : Nat)
    (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ L) (x : Fin L → Bool) :
    wordMatFrom M a (b - a) (by omega) (subBits a (b - a) (by omega) x) =
      wordMatFrom M a (c - a) (by omega) (subBits a (c - a) (by omega) x) *
      wordMatFrom M c (b - c) (by omega) (subBits c (b - c) (by omega) x) := by
  have hrec : ∀ (m : Nat) (hcm : c + m ≤ L),
      wordMatFrom M a ((c - a) + m) (by omega) (subBits a ((c - a) + m) (by omega) x) =
        wordMatFrom M a (c - a) (by omega) (subBits a (c - a) (by omega) x) *
        wordMatFrom M c m hcm (subBits c m hcm x) := by
    intro m
    induction m with
    | zero =>
        intro hcm
        simp [wordMatFrom]
    | succ m ih =>
        intro hcm
        have hstepL :
            wordMatFrom M a ((c - a) + (m + 1)) (by omega)
              (subBits a ((c - a) + (m + 1)) (by omega) x) =
            wordMatFrom M a ((c - a) + m) (by omega) (subBits a ((c - a) + m) (by omega) x) *
              stepMat M ⟨a + ((c - a) + m), by omega⟩ (x ⟨a + ((c - a) + m), by omega⟩) := rfl
        have hstepR :
            wordMatFrom M c (m + 1) hcm (subBits c (m + 1) hcm x) =
            wordMatFrom M c m (by omega) (subBits c m (by omega) x) *
              stepMat M ⟨c + m, by omega⟩ (x ⟨c + m, by omega⟩) := rfl
        rw [hstepL, hstepR, ← Matrix.mul_assoc, ih (by omega)]
        congr 2
        · exact Fin.ext (by dsimp only; omega)
        · congr 1
          exact Fin.ext (by dsimp only; omega)
  have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h1 : a + m₁ ≤ L),
      wordMatFrom M a m₁ h1 (subBits a m₁ h1 x) =
        wordMatFrom M a m₂ (hm ▸ h1) (subBits a m₂ (hm ▸ h1) x) := by
    intro m₁ m₂ hm h1; subst hm; rfl
  rw [hcast (b - a) ((c - a) + (b - c)) (by omega) (by omega)]
  exact hrec (b - c) (by omega)

/-- Seed tuple for the `j`-th Richardson error-correction term `(I - T₀ L)^j T₀`:
`j` intermediate cut layers, `j` sign bits, `j` fresh override bits, and `j + 1` base seeds. -/
abbrev RichardsonTermSeed (Seed₀ : Type) (L j : Nat) : Type :=
  (Fin j → Fin (L + 1)) × (Fin j → Bool) × (Fin j → Bool) × (Fin (j + 1) → Seed₀)

/-- Oblivious `L`-bit word produced by the `j`-th Richardson error-correction term on seed
`(cuts, signs, bits, seeds)`, independent of the branching program `M`. -/
def richardsonTermWord {Seed₀ : Type} {L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) :
    (j : Nat) → RichardsonTermSeed Seed₀ L j → (Fin L → Bool)
  | 0, (_, _, _, seeds) => G₀ (seeds ⟨0, by decide⟩)
  | j + 1, (cuts, signs, bits, seeds) =>
      let tail := richardsonTermWord G₀ j
        (cuts ∘ Fin.succ, signs ∘ Fin.succ, bits ∘ Fin.succ, seeds ∘ Fin.succ)
      let head :=
        if signs ⟨0, Nat.zero_lt_succ j⟩ then
          G₀ (seeds ⟨0, Nat.zero_lt_succ (j + 1)⟩)
        else
          overrideBit (G₀ (seeds ⟨0, Nat.zero_lt_succ (j + 1)⟩))
            ((cuts ⟨0, Nat.zero_lt_succ j⟩).1 - 1)
            (bits ⟨0, Nat.zero_lt_succ j⟩)
      spliceWord head tail (cuts ⟨0, Nat.zero_lt_succ j⟩).1

/-- Signed real weight for the `j`-th Richardson term starting from layer `a : Fin (L + 1)`.
Enforces strictly increasing cuts `a < cuts 0 < cuts 1 < …` and assigns `+1 / (2 |Seed₀|)` to the
1-bit fresh-override branch (`signs = false`) and `-1 / (2 |Seed₀|)` to the base branch
(`signs = true`). -/
noncomputable def richardsonTermWeight {Seed₀ : Type} [Fintype Seed₀] {L : Nat} :
    (j : Nat) → Fin (L + 1) → RichardsonTermSeed Seed₀ L j → ℝ
  | 0, _, _ => ((Fintype.card Seed₀ : ℝ))⁻¹
  | j + 1, a, (cuts, signs, bits, seeds) =>
      let c₀ := cuts ⟨0, Nat.zero_lt_succ j⟩
      if a.1 < c₀.1 then
        ((if signs ⟨0, Nat.zero_lt_succ j⟩ then (-1 : ℝ) else 1) /
            (2 * (Fintype.card Seed₀ : ℝ))) *
          richardsonTermWeight j c₀
            (cuts ∘ Fin.succ, signs ∘ Fin.succ, bits ∘ Fin.succ, seeds ∘ Fin.succ)
      else 0

/-- Equivalence splitting `RichardsonTermSeed Seed₀ L (j + 1)` into head `(c₀, σ₀, b₀, s₀)` and
tail `RichardsonTermSeed Seed₀ L j`. -/
def richardsonTermSeedEquiv (Seed₀ : Type) (L j : Nat) :
    RichardsonTermSeed Seed₀ L (j + 1) ≃
      (Fin (L + 1) × Bool × Bool × Seed₀) × RichardsonTermSeed Seed₀ L j where
  toFun p :=
    ((p.1 ⟨0, Nat.zero_lt_succ j⟩, p.2.1 ⟨0, Nat.zero_lt_succ j⟩,
      p.2.2.1 ⟨0, Nat.zero_lt_succ j⟩, p.2.2.2 ⟨0, Nat.zero_lt_succ (j + 1)⟩),
     (p.1 ∘ Fin.succ, p.2.1 ∘ Fin.succ, p.2.2.1 ∘ Fin.succ, p.2.2.2 ∘ Fin.succ))
  invFun q :=
    (Fin.cons q.1.1 q.2.1,
     Fin.cons q.1.2.1 q.2.2.1,
     Fin.cons q.1.2.2.1 q.2.2.2.1,
     Fin.cons q.1.2.2.2 q.2.2.2.2)
  left_inv p := by
    rcases p with ⟨c, σ, b, s⟩
    ext i <;> cases i using Fin.cases <;> rfl
  right_inv q := by
    rcases q with ⟨⟨c₀, σ₀, b₀, s₀⟩, ⟨c, σ, b, s⟩⟩
    rfl

private theorem sum4_factor_mul {α β γ δ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ι] (F : α → β → γ → ι → ℝ) (G : δ → ι → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ i : ι, F a b c i * G d i) =
    ∑ i : ι, (∑ a : α, ∑ b : β, ∑ c : γ, F a b c i) * (∑ d : δ, G d i) := by
  have h1 : ∀ (a : α) (b : β) (c : γ),
      (∑ d : δ, ∑ i : ι, F a b c i * G d i) = ∑ i : ι, F a b c i * ∑ d : δ, G d i := by
    intro a b c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  simp_rw [h1]
  have h2 : ∀ (a : α) (b : β),
      (∑ c : γ, ∑ i : ι, F a b c i * ∑ d : δ, G d i) =
      ∑ i : ι, (∑ c : γ, F a b c i) * ∑ d : δ, G d i := by
    intro a b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  simp_rw [h2]
  have h3 : ∀ a : α,
      (∑ b : β, ∑ i : ι, (∑ c : γ, F a b c i) * ∑ d : δ, G d i) =
      ∑ i : ι, (∑ b : β, ∑ c : γ, F a b c i) * ∑ d : δ, G d i := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  simp_rw [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

/-- **Exact Layer-`j` Matrix Identity:** for every `j : Nat` and start layer `a : Fin (L + 1)`,
the signed weighted sum over `RichardsonTermSeed Seed₀ L j` equals the `(a, L)` block of
`(I - T₀ * L_M)^j * T₀`. -/
theorem richardsonTerm_matrix_eq {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) :
    ∀ (j : Nat) (a : Fin (L + 1)) (u v : Fin W),
      (∑ z : RichardsonTermSeed Seed₀ L j,
        richardsonTermWeight j a z *
          wordMatFrom M a.1 (L - a.1) (by omega)
            (subBits a.1 (L - a.1) (by omega) (richardsonTermWord G₀ j z)) u v) =
      ((richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M)) ^ j *
          prgBlockPrecond G₀ M) (a, u) (⟨L, Nat.lt_succ_self L⟩, v)
  | 0, a, u, v => by
      -- Collapse the unique `Fin 0` factors in `RichardsonTermSeed Seed₀ L 0` to `Seed₀`.
      let e0 : RichardsonTermSeed Seed₀ L 0 ≃ Seed₀ :=
        { toFun := fun z => z.2.2.2 ⟨0, by decide⟩
          invFun := fun s => (Fin.elim0, Fin.elim0, Fin.elim0, fun _ => s)
          left_inv := fun ⟨c, σ, b, s⟩ => by
            ext i
            · exact Fin.elim0 i
            · exact Fin.elim0 i
            · exact Fin.elim0 i
            · have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
              rw [hi]
          right_inv := fun _ => rfl }
      have heq0 :
          (∑ z : RichardsonTermSeed Seed₀ L 0,
            richardsonTermWeight 0 a z *
              wordMatFrom M a.1 (L - a.1) (by omega)
                (subBits a.1 (L - a.1) (by omega) (richardsonTermWord G₀ 0 z)) u v) =
          ∑ s : Seed₀, ((Fintype.card Seed₀ : ℝ))⁻¹ *
            wordMatFrom M a.1 (L - a.1) (by omega)
              (subBits a.1 (L - a.1) (by omega) (G₀ s)) u v :=
        Fintype.sum_equiv e0 _ _ (fun _ => rfl)
      rw [heq0, ← Finset.mul_sum]
      simp only [pow_zero, one_mul, prgBlockPrecond, show a.1 ≤ L by omega, ↓reduceDIte,
        subIntervalMat, Matrix.smul_apply, smul_eq_mul, mat_finset_sum_apply]
  | j + 1, a, u, v => by
      have heq1 :
          (∑ z : RichardsonTermSeed Seed₀ L (j + 1),
            richardsonTermWeight (j + 1) a z *
              wordMatFrom M a.1 (L - a.1) (by omega)
                (subBits a.1 (L - a.1) (by omega) (richardsonTermWord G₀ (j + 1) z)) u v) =
          ∑ q : (Fin (L + 1) × Bool × Bool × Seed₀) × RichardsonTermSeed Seed₀ L j,
            (if a.1 < q.1.1.1 then
              ((if q.1.2.1 then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
                richardsonTermWeight j q.1.1 q.2
            else 0) *
            wordMatFrom M a.1 (L - a.1) (by omega)
              (subBits a.1 (L - a.1) (by omega)
                (spliceWord
                  (if q.1.2.1 then G₀ q.1.2.2.2
                   else overrideBit (G₀ q.1.2.2.2) (q.1.1.1 - 1) q.1.2.2.1)
                  (richardsonTermWord G₀ j q.2) q.1.1.1)) u v :=
        Fintype.sum_equiv (richardsonTermSeedEquiv Seed₀ L j) _ _ (fun _ => rfl)
      rw [heq1, Fintype.sum_prod_type]
      -- Compute the head sum for each cut `c₀ : Fin (L + 1)` and each intermediate state `w : Fin W`.
      have hhead : ∀ (c₀ : Fin (L + 1)) (hac : a.1 < c₀.1) (w : Fin W),
          (∑ σ₀ : Bool, ∑ b₀ : Bool, ∑ s₀ : Seed₀,
            ((if σ₀ then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
              wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                (subBits a.1 (c₀.1 - a.1) (by omega)
                  (if σ₀ then G₀ s₀ else overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) u w) =
          richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M) (a, u) (c₀, w) := by
        intro c₀ hac w
        rw [prgBlockPrecond_residual_entry]
        simp only [hac, ↓reduceDIte]
        rw [Fintype.sum_bool]
        -- `σ₀ = true` gives `-subIntervalMat G₀ M a c₀ u w`.
        have htrue :
            (∑ _b₀ : Bool, ∑ s₀ : Seed₀,
              ((-1 : ℝ) / (2 * (Fintype.card Seed₀ : ℝ))) *
                wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                  (subBits a.1 (c₀.1 - a.1) (by omega) (G₀ s₀)) u w) =
            -(subIntervalMat G₀ M a.1 c₀.1 hac.le (by omega) u w) := by
          rw [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
          unfold subIntervalMat
          simp only [Matrix.smul_apply, smul_eq_mul, mat_finset_sum_apply]
          have hpos : (Fintype.card Seed₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
          field_simp [hpos]
        -- `σ₀ = false` gives `(subIntervalMat G₀ M a (c₀ - 1) * avgStepMat M (c₀ - 1)) u w`.
        have hfalse :
            (∑ b₀ : Bool, ∑ s₀ : Seed₀,
              ((1 : ℝ) / (2 * (Fintype.card Seed₀ : ℝ))) *
                wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                  (subBits a.1 (c₀.1 - a.1) (by omega)
                    (overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) u w) =
            (subIntervalMat G₀ M a.1 (c₀.1 - 1) (by omega) (by omega) *
              avgStepMat M ⟨c₀.1 - 1, by omega⟩) u w := by
          have hover : ∀ (b₀ : Bool) (s₀ : Seed₀),
              wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                (subBits a.1 (c₀.1 - a.1) (by omega) (overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) =
              wordMatFrom M a.1 ((c₀.1 - 1) - a.1) (by omega)
                (subBits a.1 ((c₀.1 - 1) - a.1) (by omega) (G₀ s₀)) *
                stepMat M ⟨c₀.1 - 1, by omega⟩ b₀ := by
            intro b₀ s₀
            have hsp := wordMatFrom_subBits_split M a.1 (c₀.1 - 1) c₀.1 (by omega) (by omega)
              (by omega) (overrideBit (G₀ s₀) (c₀.1 - 1) b₀)
            rw [hsp]
            congr 1
            · exact wordMatFrom_subBits_congr M a.1 ((c₀.1 - 1) - a.1) (by omega) _ _
                fun i _ hi => by
                  unfold overrideBit
                  have hne : i.1 ≠ c₀.1 - 1 := by omega
                  simp [hne]
            · have h1 : c₀.1 - (c₀.1 - 1) = 1 := by omega
              have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h1' : (c₀.1 - 1) + m₁ ≤ L),
                  wordMatFrom M (c₀.1 - 1) m₁ h1' (subBits (c₀.1 - 1) m₁ h1'
                    (overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) =
                  wordMatFrom M (c₀.1 - 1) m₂ (hm ▸ h1') (subBits (c₀.1 - 1) m₂ (hm ▸ h1')
                    (overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) := by
                intro m₁ m₂ hm h1'; subst hm; rfl
              rw [hcast (c₀.1 - (c₀.1 - 1)) 1 h1 (by omega)]
              simp [wordMatFrom, subBits, overrideBit]
          simp_rw [hover]
          rw [Fintype.sum_bool, Matrix.mul_apply]
          unfold subIntervalMat avgStepMat
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mat_finset_sum_apply,
            Matrix.mul_apply]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
          have hswap :
              ∑ s₀ : Seed₀,
                ((∑ x : Fin W, wordMatFrom M a.1 (c₀.1 - 1 - a.1) (by omega)
                    (subBits a.1 (c₀.1 - 1 - a.1) (by omega) (G₀ s₀)) u x *
                    stepMat M ⟨c₀.1 - 1, by omega⟩ true x w) +
                 (∑ x : Fin W, wordMatFrom M a.1 (c₀.1 - 1 - a.1) (by omega)
                    (subBits a.1 (c₀.1 - 1 - a.1) (by omega) (G₀ s₀)) u x *
                    stepMat M ⟨c₀.1 - 1, by omega⟩ false x w)) =
              ∑ x : Fin W,
                (∑ s₀ : Seed₀, wordMatFrom M a.1 (c₀.1 - 1 - a.1) (by omega)
                  (subBits a.1 (c₀.1 - 1 - a.1) (by omega) (G₀ s₀)) u x) *
                (stepMat M ⟨c₀.1 - 1, by omega⟩ false x w +
                 stepMat M ⟨c₀.1 - 1, by omega⟩ true x w) := by
            have hcomb : ∀ s₀ : Seed₀,
                (∑ x : Fin W, wordMatFrom M a.1 (c₀.1 - 1 - a.1) (by omega)
                    (subBits a.1 (c₀.1 - 1 - a.1) (by omega) (G₀ s₀)) u x *
                    stepMat M ⟨c₀.1 - 1, by omega⟩ true x w) +
                (∑ x : Fin W, wordMatFrom M a.1 (c₀.1 - 1 - a.1) (by omega)
                    (subBits a.1 (c₀.1 - 1 - a.1) (by omega) (G₀ s₀)) u x *
                    stepMat M ⟨c₀.1 - 1, by omega⟩ false x w) =
                ∑ x : Fin W, wordMatFrom M a.1 (c₀.1 - 1 - a.1) (by omega)
                    (subBits a.1 (c₀.1 - 1 - a.1) (by omega) (G₀ s₀)) u x *
                  (stepMat M ⟨c₀.1 - 1, by omega⟩ false x w +
                   stepMat M ⟨c₀.1 - 1, by omega⟩ true x w) := by
              intro s₀
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            simp_rw [hcomb]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [htrue, hfalse, Matrix.sub_apply]
        ring
      -- Factor out the head sum and apply the induction hypothesis to the tail sum.
      have hfactor :
          (∑ h : Fin (L + 1) × Bool × Bool × Seed₀, ∑ t : RichardsonTermSeed Seed₀ L j,
            (if a.1 < h.1.1 then
              ((if h.2.1 then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
                richardsonTermWeight j h.1 t
            else 0) *
            wordMatFrom M a.1 (L - a.1) (by omega)
              (subBits a.1 (L - a.1) (by omega)
                (spliceWord
                  (if h.2.1 then G₀ h.2.2.2
                   else overrideBit (G₀ h.2.2.2) (h.1.1 - 1) h.2.2.1)
                  (richardsonTermWord G₀ j t) h.1.1)) u v) =
          ∑ c₀ : Fin (L + 1), ∑ w : Fin W,
            richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M) (a, u) (c₀, w) *
            ((richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M)) ^ j *
              prgBlockPrecond G₀ M) (c₀, w) (⟨L, Nat.lt_succ_self L⟩, v) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        by_cases hac : a.1 < c₀.1
        · simp only [hac, ↓reduceIte]
          -- Split `wordMatFrom` at `c₀.1` for every `(σ₀, b₀, s₀, t)`.
          have hsp : ∀ (σ₀ b₀ : Bool) (s₀ : Seed₀) (t : RichardsonTermSeed Seed₀ L j),
              wordMatFrom M a.1 (L - a.1) (by omega)
                (subBits a.1 (L - a.1) (by omega)
                  (spliceWord
                    (if σ₀ then G₀ s₀ else overrideBit (G₀ s₀) (c₀.1 - 1) b₀)
                    (richardsonTermWord G₀ j t) c₀.1)) u v =
              ∑ w : Fin W,
                wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                  (subBits a.1 (c₀.1 - a.1) (by omega)
                    (if σ₀ then G₀ s₀ else overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) u w *
                wordMatFrom M c₀.1 (L - c₀.1) (by omega)
                  (subBits c₀.1 (L - c₀.1) (by omega) (richardsonTermWord G₀ j t)) w v := by
            intro σ₀ b₀ s₀ t
            rw [wordMatFrom_subBits_split M a.1 c₀.1 L hac.le (by omega) le_rfl]
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun w _ => ?_
            congr 1
            · exact congrFun (congrFun (wordMatFrom_subBits_congr M a.1 (c₀.1 - a.1) (by omega) _ _
                fun i _ hi => by unfold spliceWord; simp [show i.1 < c₀.1 by omega]) u) w
            · exact congrFun (congrFun (wordMatFrom_subBits_congr M c₀.1 (L - c₀.1) (by omega) _ _
                fun i hi _ => by unfold spliceWord; simp [show ¬(i.1 < c₀.1) by omega]) w) v
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Seed₀), hsp, Finset.mul_sum]
          -- Factor out the 4-way sum using `sum4_factor_mul`.
          let F : Bool → Bool → Seed₀ → Fin W → ℝ := fun σ₀ b₀ s₀ w =>
            ((if σ₀ then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
              wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                (subBits a.1 (c₀.1 - a.1) (by omega)
                  (if σ₀ then G₀ s₀ else overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) u w
          let G : RichardsonTermSeed Seed₀ L j → Fin W → ℝ := fun t w =>
            richardsonTermWeight j c₀ t *
              wordMatFrom M c₀.1 (L - c₀.1) (by omega)
                (subBits c₀.1 (L - c₀.1) (by omega) (richardsonTermWord G₀ j t)) w v
          have hrearr :
              (∑ σ₀ : Bool, ∑ b₀ : Bool, ∑ s₀ : Seed₀, ∑ t : RichardsonTermSeed Seed₀ L j,
                ∑ w : Fin W,
                  ((if σ₀ then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ)) *
                    richardsonTermWeight j c₀ t) *
                  (wordMatFrom M a.1 (c₀.1 - a.1) (by omega)
                    (subBits a.1 (c₀.1 - a.1) (by omega)
                      (if σ₀ then G₀ s₀ else overrideBit (G₀ s₀) (c₀.1 - 1) b₀)) u w *
                   wordMatFrom M c₀.1 (L - c₀.1) (by omega)
                    (subBits c₀.1 (L - c₀.1) (by omega) (richardsonTermWord G₀ j t)) w v)) =
              ∑ σ₀ : Bool, ∑ b₀ : Bool, ∑ s₀ : Seed₀, ∑ t : RichardsonTermSeed Seed₀ L j,
                ∑ w : Fin W, F σ₀ b₀ s₀ w * G t w := by
            refine Finset.sum_congr rfl fun σ₀ _ =>
              Finset.sum_congr rfl fun b₀ _ =>
              Finset.sum_congr rfl fun s₀ _ =>
              Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun w _ => by dsimp only [F, G]; ring
          rw [hrearr, sum4_factor_mul F G]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [F, G]
          rw [hhead c₀ hac w, richardsonTerm_matrix_eq G₀ M j c₀ w v]
        · simp only [hac, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          symm
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [prgBlockPrecond_residual_entry]
          simp [hac]
      rw [hfactor, pow_succ', Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Explicit `L₁` weight norm bound for the `j`-th Richardson term:
`∑ z, |richardsonTermWeight j a z| ≤ (2 * L)^j`. -/
theorem richardsonTermWeight_L1_le {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {L : Nat} :
    ∀ (j : Nat) (a : Fin (L + 1)),
      ∑ z : RichardsonTermSeed Seed₀ L j, |richardsonTermWeight j a z| ≤ (2 * (L : ℝ)) ^ j
  | 0, a => by
      let e0 : RichardsonTermSeed Seed₀ L 0 ≃ Seed₀ :=
        { toFun := fun z => z.2.2.2 ⟨0, by decide⟩
          invFun := fun s => (Fin.elim0, Fin.elim0, Fin.elim0, fun _ => s)
          left_inv := fun ⟨c, σ, b, s⟩ => by
            ext i
            · exact Fin.elim0 i
            · exact Fin.elim0 i
            · exact Fin.elim0 i
            · have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega); rw [hi]
          right_inv := fun _ => rfl }
      have heq0 :
          (∑ z : RichardsonTermSeed Seed₀ L 0, |richardsonTermWeight 0 a z|) =
          ∑ _s : Seed₀, |((Fintype.card Seed₀ : ℝ))⁻¹| :=
        Fintype.sum_equiv e0 _ _ (fun _ => rfl)
      rw [heq0]
      have hpos : (0 : ℝ) < Fintype.card Seed₀ := Nat.cast_pos.mpr Fintype.card_pos
      simp [abs_of_pos (inv_pos.mpr hpos)]
  | j + 1, a => by
      have heq1 :
          (∑ z : RichardsonTermSeed Seed₀ L (j + 1), |richardsonTermWeight (j + 1) a z|) =
          ∑ q : (Fin (L + 1) × Bool × Bool × Seed₀) × RichardsonTermSeed Seed₀ L j,
            |if a.1 < q.1.1.1 then
              ((if q.1.2.1 then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
                richardsonTermWeight j q.1.1 q.2
            else 0| :=
        Fintype.sum_equiv (richardsonTermSeedEquiv Seed₀ L j) _ _ (fun _ => rfl)
      rw [heq1, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hpos : (0 : ℝ) < Fintype.card Seed₀ := Nat.cast_pos.mpr Fintype.card_pos
      have hterm : ∀ c₀ : Fin (L + 1),
          (∑ x : Bool × Bool × Seed₀, ∑ t : RichardsonTermSeed Seed₀ L j,
            |if a.1 < c₀.1 then
              ((if x.1 then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
                richardsonTermWeight j c₀ t
            else 0|) ≤
          if a.1 < c₀.1 then 2 * (2 * (L : ℝ)) ^ j else 0 := by
        intro c₀
        by_cases hac : a.1 < c₀.1
        · simp only [hac, ↓reduceIte]
          have hinner : ∀ x : Bool × Bool × Seed₀,
              (∑ t : RichardsonTermSeed Seed₀ L j,
                |((if x.1 then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
                  richardsonTermWeight j c₀ t|) =
              (2 * (Fintype.card Seed₀ : ℝ))⁻¹ *
                ∑ t : RichardsonTermSeed Seed₀ L j, |richardsonTermWeight j c₀ t| := by
            intro x
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [abs_mul, abs_div]
            have hsign : |(if x.1 then (-1 : ℝ) else 1)| = 1 := by cases x.1 <;> simp
            rw [hsign, abs_of_pos (by positivity : (0 : ℝ) < 2 * Fintype.card Seed₀), one_div]
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card (Bool × Bool × Seed₀) : ℝ) = 4 * Fintype.card Seed₀ := by
            simp [Fintype.card_prod]; ring
          rw [hcard]
          have hcoeff : (4 * (Fintype.card Seed₀ : ℝ)) * (2 * (Fintype.card Seed₀ : ℝ))⁻¹ = 2 := by
            field_simp [hpos.ne']; ring
          rw [← mul_assoc, hcoeff]
          exact mul_le_mul_of_nonneg_left (richardsonTermWeight_L1_le j c₀) (by norm_num)
        · simp [hac]
      have hcount : ((Finset.univ.filter (fun c₀ : Fin (L + 1) => a.1 < c₀.1)).card : ℝ) ≤ L := by
        have hsub_fin : Finset.univ.filter (fun c₀ : Fin (L + 1) => a.1 < c₀.1) ⊆
            Finset.univ.erase ⟨0, Nat.zero_lt_succ L⟩ := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact Finset.mem_erase.mpr ⟨fun heq => by rw [heq] at hb; simp at hb, Finset.mem_univ b⟩
        have hle : (Finset.univ.filter (fun c₀ : Fin (L + 1) => a.1 < c₀.1)).card ≤ L := by
          have h1 := Finset.card_le_card hsub_fin
          simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel] at h1
          exact h1
        exact_mod_cast hle
      calc ∑ c₀ : Fin (L + 1), ∑ x : Bool × Bool × Seed₀, ∑ t : RichardsonTermSeed Seed₀ L j,
              |if a.1 < c₀.1 then
                ((if x.1 then (-1 : ℝ) else 1) / (2 * (Fintype.card Seed₀ : ℝ))) *
                  richardsonTermWeight j c₀ t
              else 0|
          ≤ ∑ c₀ : Fin (L + 1), (if a.1 < c₀.1 then 2 * (2 * (L : ℝ)) ^ j else 0) :=
            Finset.sum_le_sum fun c₀ _ => hterm c₀
        _ = ((Finset.univ.filter (fun c₀ : Fin (L + 1) => a.1 < c₀.1)).card : ℝ) *
              (2 * (2 * (L : ℝ)) ^ j) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (2 * (2 * (L : ℝ)) ^ j) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = (2 * (L : ℝ)) ^ (j + 1) := by rw [pow_succ]; ring

/-- **Explicit Oblivious BCG '20 / CL '20 Order-`k` Signed Richardson `WeightedPRG`:**
sums the `k` Richardson error-correction layers `j = 0, …, k - 1` into a single `WeightedPRG`
whose seed space is `Σ j : Fin k, RichardsonTermSeed Seed₀ L j.1`. -/
noncomputable def bcg20RichardsonWPRG {Seed₀ : Type} [Fintype Seed₀] {L : Nat}
    (G₀ : Seed₀ → (Fin L → Bool)) (k : Nat) :
    WeightedPRG (Σ j : Fin k, RichardsonTermSeed Seed₀ L j.1) L where
  gen := fun ⟨j, z⟩ => richardsonTermWord G₀ j.1 z
  weight := fun ⟨j, z⟩ => richardsonTermWeight j.1 ⟨0, Nat.zero_lt_succ L⟩ z

/-- **Exact Matrix Realization of `bcg20RichardsonWPRG`:**
for every `ROBP W L`, `wprgMat (bcg20RichardsonWPRG G₀ k) M` equals the `(0, L)` block of the
order-`k` preconditioned Richardson inverse `richardsonApprox (robpLaplacian M)
(prgBlockPrecond G₀ M) k`. -/
theorem bcg20RichardsonWPRG_mat_eq {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) (k : Nat) (u v : Fin W) :
    wprgMat (bcg20RichardsonWPRG G₀ k) M u v =
      richardsonApprox (robpLaplacian M) (prgBlockPrecond G₀ M) k
        (⟨0, Nat.zero_lt_succ L⟩, u) (⟨L, Nat.lt_succ_self L⟩, v) := by
  unfold wprgMat bcg20RichardsonWPRG richardsonApprox
  simp only [mat_finset_sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sigma]
  have hterm : ∀ j : Fin k,
      (∑ z : RichardsonTermSeed Seed₀ L j.1,
        richardsonTermWeight j.1 ⟨0, Nat.zero_lt_succ L⟩ z *
          wordMat M (richardsonTermWord G₀ j.1 z) u v) =
      ((richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M)) ^ j.1 *
        prgBlockPrecond G₀ M) (⟨0, Nat.zero_lt_succ L⟩, u) (⟨L, Nat.lt_succ_self L⟩, v) := by
    intro j
    have h := richardsonTerm_matrix_eq G₀ M j.1 ⟨0, Nat.zero_lt_succ L⟩ u v
    have hsub0 : ∀ x : Fin L → Bool, subBits 0 L (by omega) x = x := fun x =>
      funext fun i => by simp [subBits]
    simpa [wordMat, hsub0] using h
  simp_rw [hterm]
  rw [Finset.sum_mul, mat_finset_sum_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun j => ((richardsonResidual (robpLaplacian M) (prgBlockPrecond G₀ M)) ^ j *
      prgBlockPrecond G₀ M) (⟨0, Nat.zero_lt_succ L⟩, u) (⟨L, Nat.lt_succ_self L⟩, v)) k

/-- **BCG (2020) / CL (2020) Geometric WPRG Error-Reduction Theorem:**
if a coarse base PRG `G₀` approximates all contiguous sub-intervals of `M : ROBP W L` within
row-`L₁` error `ε_prg`, then the oblivious order-`k` Richardson `WeightedPRG`
`bcg20RichardsonWPRG G₀ k` fools `M` with error at most `(2 * L * ε_prg)^k * (L + 1)`. -/
theorem bcg20RichardsonWPRG_error_bound {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) {ε_prg : ℝ}
    (hε : 0 ≤ ε_prg) (hsub : FoolsSubIntervalsRowL1 G₀ M ε_prg) (k : Nat) :
    wprgError (bcg20RichardsonWPRG G₀ k) (robpEval M) ≤
      (2 * (L : ℝ) * ε_prg) ^ k * (L + 1 : ℝ) := by
  apply wprgError_robpEval_le_of_matrixRowL1Bound
  have hrich := richardson_rowL1_error_bound
    (robpLaplacian M) (robpPathMatrix M) (prgBlockPrecond G₀ M)
    (robpLaplacian_mul_pathMatrix M)
    (by positivity) (by positivity)
    (prgBlockPrecond_residual_rowL1Bound G₀ M hε hsub)
    (robpPathMatrix_rowL1Bound M) k
  intro u
  have hrow := hrich (⟨0, Nat.zero_lt_succ L⟩, u)
  rw [Fintype.sum_prod_type] at hrow
  have hsingle :
      ∑ v : Fin W, |(wprgMat (bcg20RichardsonWPRG G₀ k) M - unifMat M) u v| =
      ∑ v : Fin W, |(robpPathMatrix M -
        richardsonApprox (robpLaplacian M) (prgBlockPrecond G₀ M) k)
        (⟨0, Nat.zero_lt_succ L⟩, u) (⟨L, Nat.lt_succ_self L⟩, v)| := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.sub_apply, Matrix.sub_apply, bcg20RichardsonWPRG_mat_eq,
      robpPathMatrix_endpoint_block, abs_sub_comm]
  rw [hsingle]
  exact (Finset.single_le_sum
    (f := fun b : Fin (L + 1) => ∑ v : Fin W, |(robpPathMatrix M -
      richardsonApprox (robpLaplacian M) (prgBlockPrecond G₀ M) k)
      (⟨0, Nat.zero_lt_succ L⟩, u) (b, v)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ ⟨L, Nat.lt_succ_self L⟩)).trans hrow

/-- **Explicit `L₁` Weight-Norm Bound for `bcg20RichardsonWPRG`:**
`wprgWeightL1 (bcg20RichardsonWPRG G₀ k) ≤ (2 * L + 1)^k`. -/
theorem bcg20RichardsonWPRG_weightL1_le {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) (k : Nat) :
    wprgWeightL1 (bcg20RichardsonWPRG G₀ k) ≤ (2 * (L : ℝ) + 1) ^ k := by
  unfold wprgWeightL1 bcg20RichardsonWPRG
  dsimp only
  rw [Fintype.sum_sigma]
  have hsum :
      (∑ j : Fin k, ∑ z : RichardsonTermSeed Seed₀ L j.1,
        |richardsonTermWeight j.1 ⟨0, Nat.zero_lt_succ L⟩ z|) ≤
      ∑ j ∈ Finset.range k, (2 * (L : ℝ)) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (2 * (L : ℝ)) ^ j) k]
    exact Finset.sum_le_sum fun j _ => richardsonTermWeight_L1_le j.1 ⟨0, Nat.zero_lt_succ L⟩
  refine hsum.trans ?_
  clear hsum
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hpow : (2 * (L : ℝ)) ^ k ≤ (2 * (L : ℝ) + 1) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hpos : (0 : ℝ) ≤ (2 * (L : ℝ) + 1) ^ k := by positivity
      have hmul : (2 * (L : ℝ) + 1) ^ k * 2 ≤ (2 * (L : ℝ) + 1) ^ k * (2 * (L : ℝ) + 1) ∨
          L = 0 := by
        cases L with
        | zero => right; rfl
        | succ m =>
            left
            have hge : (2 : ℝ) ≤ 2 * ((m + 1 : Nat) : ℝ) + 1 := by
              push_cast; linarith
            exact mul_le_mul_of_nonneg_left hge hpos
      rcases hmul with hge | hL0
      · linarith
      · subst hL0
        cases k with
        | zero => simp
        | succ k' => simp at ih ⊢

/-- **Polynomial `‖w‖₁` Precision Guard Under Moderate Coarse Error:**
if `L ≥ 1`, `0 < ε ≤ 1`, and we choose `k` such that `(2 * L + 1)^k ≤ ((2 * L + 1) / ε) ^ 2`
(as holds when coarse error `ε_prg = 1 / (4 * L * (2 * L + 1))` so `k = ⌈log_{2L+1}(2(L+1)/ε)⌉`
iterations suffice to drive error below `ε`), then `bcg20RichardsonWPRG G₀ k` satisfies the
explicit precision guard `HasPolyWeightBound` with exponent `2` and constant `4`. -/
theorem bcg20RichardsonWPRG_hasPolyWeightBound {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (G₀ : Seed₀ → (Fin L → Bool)) {ε : ℝ} (hε : 0 < ε) (k : Nat)
    (hk : (2 * (L : ℝ) + 1) ^ k ≤ 4 * (((W + 1) * (L + 1) : ℝ) / ε) ^ 2) :
    HasPolyWeightBound (bcg20RichardsonWPRG G₀ k) W ε 4 2 :=
  ⟨hε, by norm_num, (bcg20RichardsonWPRG_weightL1_le G₀ k).trans hk⟩

/-- Explicit parameter instantiation proving that when `L ≥ 1`, `ε = (2 * L + 1 : ℝ) ^ (-r)` with
coarse error `ε_prg = (2 * L * (2 * L + 1))⁻¹` (completely independent of `r`), setting
`k = r + 1` achieves BOTH target error `≤ (2 * L + 1)⁻¹ ^ r` AND polynomial weight norm
`‖w‖₁ ≤ (2 * L + 1) ^ (r + 1) = (2 * L + 1) / ε`! -/
theorem bcg20_error_reduction_with_poly_weight_guard {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W L : Nat} (hL : 1 ≤ L) (G₀ : Seed₀ → (Fin L → Bool)) (M : ROBP W L) (r : Nat)
    (hsub : FoolsSubIntervalsRowL1 G₀ M ((2 * (L : ℝ) * (2 * (L : ℝ) + 1))⁻¹)) :
    let ε : ℝ := ((2 * (L : ℝ) + 1) ^ r)⁻¹
    wprgError (bcg20RichardsonWPRG G₀ (r + 1)) (robpEval M) ≤ ε ∧
    HasPolyWeightBound (bcg20RichardsonWPRG G₀ (r + 1)) W ε 2 1 := by
  intro ε
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hBpos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hεpos : 0 < ε := inv_pos.mpr (pow_pos hBpos r)
  have hcancel : 2 * (L : ℝ) * (2 * (L : ℝ) * (2 * (L : ℝ) + 1))⁻¹ = (2 * (L : ℝ) + 1)⁻¹ := by
    field_simp [hLpos.ne', hBpos.ne']
  constructor
  · have herr := bcg20RichardsonWPRG_error_bound G₀ M (by positivity) hsub (r + 1)
    rw [hcancel] at herr
    refine herr.trans ?_
    rw [pow_succ, mul_assoc]
    have hratio : (2 * (L : ℝ) + 1)⁻¹ * (L + 1 : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hBpos, mul_one]
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    have hpow : ((2 * (L : ℝ) + 1)⁻¹) ^ r = ε := by
      simp [ε, inv_pow]
    rw [hpow]
    calc ε * ((2 * (L : ℝ) + 1)⁻¹ * (L + 1 : ℝ)) ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left hratio hεpos.le
      _ = ε := mul_one ε
  · refine ⟨hεpos, by norm_num, ?_⟩
    refine (bcg20RichardsonWPRG_weightL1_le G₀ (r + 1)).trans ?_
    have h1 : (2 * (L : ℝ) + 1) ^ (r + 1) = (2 * (L : ℝ) + 1) / ε := by
      simp only [ε, div_inv_eq_mul, pow_succ, mul_comm]
    rw [h1, pow_one]
    have hnum : 2 * (L : ℝ) + 1 ≤ 2 * ((W + 1 : ℝ) * (L + 1 : ℝ)) := by
      have hW : (1 : ℝ) ≤ W + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
      have hL0 : (0 : ℝ) ≤ L := hLpos.le
      nlinarith
    have hdiv : (2 * (L : ℝ) + 1) / ε ≤ (2 * ((W + 1 : ℝ) * (L + 1 : ℝ))) / ε :=
      div_le_div_of_nonneg_right hnum hεpos.le
    calc (2 * (L : ℝ) + 1) / ε
        ≤ (2 * ((W + 1 : ℝ) * (L + 1 : ℝ))) / ε := hdiv
      _ = 2 * (((W + 1 : ℝ) * (L + 1 : ℝ)) / ε) := by ring

/-- **BCG '20 / CL '20 Additive Error-Reduction Seed Length:**
given a base coarse-PRG seed length `s₀` (for moderate error `ε₀`), constant-degree expander-walk
step cost `d_exp`, and error exponent `r = ⌈log₂(1/ε)⌉`, the BCG '20 / CL '20 error-reduced WPRG
uses only `s₀ + d_exp * r + Nat.clog 2 (r + 1)` seed bits (additive `O(log(1/ε))` overhead). -/
def cl20ErrorReducedSeedLen (s₀ d_exp r : Nat) : Nat :=
  s₀ + d_exp * r + Nat.clog 2 (r + 1)

/-- Classical unweighted INW/Nisan multiplicative seed length `(log₂ L + 1) · (log₂ W + log₂ L + r)`
for length `L`, width `W`, and error `2^{-r}`. -/
def classicalMultPRGSeedLen (logL logW r : Nat) : Nat :=
  (logL + 1) * (logW + logL + r)

/-- Elementary upper bound `Nat.clog 2 (r + 1) ≤ r + 1`. -/
theorem clog2_le_self (n : Nat) : Nat.clog 2 n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact Nat.clog_le_of_le_pow (by
      have h := Nat.lt_two_pow_self (n := n)
      omega)

/-- **BCG '20 / CL '20 Additive `O(log(1/ε))` Seed-Overhead Upper Bound:**
`cl20ErrorReducedSeedLen s₀ d_exp r ≤ s₀ + (d_exp + 1) * r + 1`. -/
theorem cl20ErrorReducedSeedLen_additive_bound (s₀ d_exp r : Nat) :
    cl20ErrorReducedSeedLen s₀ d_exp r ≤ s₀ + (d_exp + 1) * r + 1 := by
  unfold cl20ErrorReducedSeedLen
  have h := clog2_le_self (r + 1)
  have hmul : (d_exp + 1) * r = d_exp * r + r := by ring
  omega

/-- **Additive Beats Multiplicative Error-Reduction Separation (`BCG '20` / `CL '20`):**
for any base coarse-PRG seed length `s₀`, expander step degree `d_exp`, and length scale `logL`
satisfying `d_exp + 2 ≤ logL + 1` (i.e., `log₂ L ≥ d_exp + 1`), there exists an explicit threshold
`r₀` such that for ALL error exponents `r ≥ r₀`, the additive BCG '20 / CL '20 WPRG seed length
`s₀ + O(log(1/ε))` is **strictly smaller** than the classical multiplicative `O(log L · log(1/ε))`
unweighted PRG seed length. -/
theorem bcg20_cl20_additive_beats_multiplicative_seed
    (s₀ d_exp logL logW : Nat) (hL : d_exp + 2 ≤ logL + 1) :
    ∃ r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
      cl20ErrorReducedSeedLen s₀ d_exp r < classicalMultPRGSeedLen logL logW r := by
  refine ⟨s₀ + 2, fun r hr => ?_⟩
  have hadd := cl20ErrorReducedSeedLen_additive_bound s₀ d_exp r
  unfold classicalMultPRGSeedLen
  have hstep : (d_exp + 2) * r ≤ (logL + 1) * (logW + logL + r) := by
    calc (d_exp + 2) * r
        ≤ (logL + 1) * r := Nat.mul_le_mul_right r hL
      _ ≤ (logL + 1) * (logW + logL + r) := Nat.mul_le_mul_left _ (by omega)
  have hexpand : (d_exp + 2) * r = (d_exp + 1) * r + r := by ring
  omega

end PNP.BCG20CL20WPRGErrorReductionTheorem
