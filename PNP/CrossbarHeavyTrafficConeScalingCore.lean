/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Crossbar `(2N-1)`-Face Normal-Cone Scaling (`MS '16`) & Transform Moment Limits

This module formalizes heavy-traffic normal-cone state-space collapse (`SSC`) on `N×N`
input-queued crossbar switches (`Maguluri–Srikant '16`) together with a complete, self-contained
kernel-checked discharge of the open `atlas-lean` probability-generating-function and
Laplace–Stieltjes transform moment-limit specification (`QueueingTransformMomentsWanted.lean`):

1. **Crossbar `(2N-1)`-Face Normal Cone & Orthogonal Projection (`Section 1`):**
   - Defines Frobenius matrix inner product `matDot`, squared norm `matNormSq`, `ℓ₁` norm `matL1`,
     and the `(2N-1)`-dimensional normal cone `InCrossbarNormalCone N` spanned by row and column
     port-constraint indicators `R_i` and `C_j`.
   - Constructs the closed-form orthogonal projection
     `(crossbarConeProj X)_{ij} = r_i(X)/N + c_j(X)/N - T(X)/N²`, proves `X - crossbarConeProj X`
     has zero row and column sums (`crossbarConeProj_orth_complement`), and proves that every `N×N`
     permutation matrix projects identically onto `(1/N) J_N` (`crossbarConeProj_perm_const`).
2. **`Maguluri–Srikant '16` `(1 - 1/(2N)) ∑ σ_{ij}²` Heavy-Traffic Limit (`Section 2`):**
   - Computes exact projection variance `matNormSq (crossbarConeProj E_{ij}) = 2/N - 1/N²`
     (`crossbarConeProj_basis_normSq`) and proves that **independent / uncorrelated arrivals
     across `(i, j)`** satisfy `𝔼[‖crossbarConeProj δA‖_F²] = (2/N - 1/N²) ∑ σ_{ij}²`
     (`crossbarConeProj_uncorrelated_variance`).
   - Combines unused-service cone orthogonality (`matDot Q'_∥ U = -matDot Q'_⊥ U`) with steady-state
     `‖Q_∥‖_F²` drift balance to prove the finite-`ε` error bound and exact limit
     `lim_{ε → 0} ε 𝔼[∑_{i,j} Q_{ij}] = (1 - 1/(2N)) ∑_{i,j} σ_{ij}²`
     (`maguluri_srikant16_heavy_traffic_mean_limit`).
   - Proves the mandatory `N = 2` counterexample showing why uncorrelated arrivals across `(i, j)`
     are essential (`correlated_arrivals_break_ms16_scaling`: `1 ≠ 3/4`) and certifies the explicit
     `I_2` non-cone residual `2` separation (`crossbar_i2_non_cone_residual_witness`: `matL1 Q_⊥ = 2`,
     `matNormSq Q_⊥ = 1 > 0`, `¬ InCrossbarNormalCone 2 I_2`).
3. **Direct Discharge of `atlas-lean` `QueueingTransformMomentsWanted.lean` (`Section 3`):**
   - Defines `pgf X μ s = ∫ ω, s ^ X ω ∂μ` matching `MathlibExt.Probability.pgf`.
   - Proves `queueing_transform_moment_limits` cleanly for arbitrary measurable spaces `Ω` and
     probability measures `μ, ν`:
     * PGF interior smoothness on `(0, 1)` and `EReal` left limit at `1⁻` to the `k`-th falling
       factorial moment `∫⁻ ω, (X ω).descFactorial k ∂μ`, handling finite and `+∞` moments alike;
     * Laplace–Stieltjes transform `mgf X μ (-s)` interior smoothness on `(0, ∞)` for `X ≥ 0` a.e.
       and `EReal` right limit at `0⁺` to `∫⁻ ω, (ENNReal.ofReal (X ω))^k ∂μ`;
     * Exact convex-mixture linearity of `pgf` on `|z| ≤ 1`.
   - Exhibits an explicit `EReal` left-limit witness contrasting finite `Geom(1/2)` moments against
     infinite (`⊤ : EReal`) St. Petersburg mean (`queueing_transform_ereal_witness`).

## Verified Literature

- Siva Theja Maguluri and R. Srikant (2016), *Heavy Traffic Queue Length Behavior in a Switch
  Under the MaxWeight Algorithm*, *Stochastic Systems* 6(1):211–250, `doi:10.1287/15-ssy193`.

## Prior-Art Credits & Discharged External Specifications

- Directly discharges `WantedExt.Probability.QueueingTransformMomentsWanted.queueing_transform_moment_limits`
  from `https://github.com/facebookresearch/atlas-lean` (commit
  `2ad3174227de761d00a1151ad6bd8703c5eaef53`,
  `WantedExt/Probability/QueueingTransformMomentsWanted.lean`,
  `MathlibExt/Probability/ProbabilityGeneratingFunction.lean`).
-/

set_option autoImplicit false

namespace PNP.CrossbarHeavyTrafficConeScalingCore

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter MeasureTheory ProbabilityTheory

/-! ## Section 1: Crossbar `(2N-1)`-Face Normal Cone & Closed-Form Projection -/

/-- Frobenius inner product `∑ i, ∑ j, X i j * Y i j` on `N×N` real matrices. -/
def matDot {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, X i j * Y i j

/-- Squared Frobenius norm `‖X‖_F² = ∑ i, ∑ j, (X i j)²`. -/
def matNormSq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (X i j) ^ 2

/-- Frobenius norm `‖X‖_F = √(matNormSq X)`. -/
noncomputable def matNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.sqrt (matNormSq X)

/-- Matrix entrywise `ℓ₁` norm `∑ i, ∑ j, |X i j|`. -/
def matL1 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, |X i j|

/-- Cauchy–Schwarz for Frobenius inner product: `|matDot X Y| ≤ matNorm X * matNorm Y`. -/
theorem abs_matDot_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℝ) :
    |matDot X Y| ≤ matNorm X * matNorm Y := by
  have hsq : (matDot X Y) ^ 2 ≤ matNormSq X * matNormSq Y := by
    unfold matDot matNormSq
    simp_rw [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin N × Fin N => X p.1 p.2) (fun p : Fin N × Fin N => Y p.1 p.2)
  have hnnX : 0 ≤ matNormSq X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnnY : 0 ≤ matNormSq Y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq' : (matDot X Y) ^ 2 ≤ (matNorm X * matNorm Y) ^ 2 := by
    unfold matNorm
    rw [mul_pow, Real.sq_sqrt hnnX, Real.sq_sqrt hnnY]
    exact hsq
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq'
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Row-sum vector `r_i(X) = ∑ j, X i j`. -/
def matRowSum {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, X i j

/-- Column-sum vector `c_j(X) = ∑ i, X i j`. -/
def matColSum {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ℝ :=
  ∑ i : Fin N, X i j

/-- Total matrix entry sum `T(X) = ∑ i, ∑ j, X i j`. -/
def matTotalSum {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, X i j

/-- Membership in the `(2N-1)`-face crossbar normal cone `𝒦 = span_+{R_i, C_j}`:
`K_{ij} = α_i + β_j` for nonnegative port duals `α_i, β_j ≥ 0`. -/
def InCrossbarNormalCone (N : ℕ) (K : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (α β : Fin N → ℝ), (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ ∀ i j, K i j = α i + β j

/-- Membership in the `(2N-1)`-dimensional subspace `𝒮 = span{R_i, C_j}` (`K_{ij} = α_i + β_j`). -/
def InCrossbarPortSubspace (N : ℕ) (K : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (α β : Fin N → ℝ), ∀ i j, K i j = α i + β j

/-- Closed-form orthogonal projection onto the `(2N-1)`-dimensional port subspace `𝒮 = span{R_i, C_j}`:
`(crossbarConeProj X)_{ij} = r_i(X) / N + c_j(X) / N - T(X) / N²`. -/
noncomputable def crossbarConeProj {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    matRowSum X i / (N : ℝ) + matColSum X j / (N : ℝ) - matTotalSum X / ((N : ℝ) ^ 2)

/-- `crossbarConeProj X` lies in `InCrossbarPortSubspace N`. -/
theorem crossbarConeProj_mem_subspace {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    InCrossbarPortSubspace N (crossbarConeProj X) := by
  refine ⟨fun i => matRowSum X i / (N : ℝ) - matTotalSum X / ((N : ℝ) ^ 2),
    fun j => matColSum X j / (N : ℝ), fun i j => ?_⟩
  simp only [crossbarConeProj, Matrix.of_apply]
  ring

/-- Orthogonal residual `X - crossbarConeProj X` has zero row sums and zero column sums, hence is
orthogonal (`matDot = 0`) to every matrix in `InCrossbarPortSubspace N`. -/
theorem crossbarConeProj_orth_complement {N : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin N) ℝ) :
    (∀ i : Fin N, ∑ j : Fin N, (X - crossbarConeProj X) i j = 0) ∧
    (∀ j : Fin N, ∑ i : Fin N, (X - crossbarConeProj X) i j = 0) ∧
    (∀ K : Matrix (Fin N) (Fin N) ℝ, InCrossbarPortSubspace N K →
      matDot (X - crossbarConeProj X) K = 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_row : ∑ i : Fin N, matRowSum X i = matTotalSum X := rfl
  have hsum_col : ∑ j : Fin N, matColSum X j = matTotalSum X := by
    unfold matColSum matTotalSum
    exact Finset.sum_comm
  have hrow0 : ∀ i : Fin N, ∑ j : Fin N, (X - crossbarConeProj X) i j = 0 := by
    intro i
    simp only [Matrix.sub_apply, crossbarConeProj, Matrix.of_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (∑ x : Fin N, matColSum X x / (N : ℝ)) = (∑ x : Fin N, matColSum X x) / (N : ℝ) from
      (Finset.sum_div _ _ _).symm, hsum_col]
    change matRowSum X i - _ = 0
    field_simp [hNpos.ne']
    ring
  have hcol0 : ∀ j : Fin N, ∑ i : Fin N, (X - crossbarConeProj X) i j = 0 := by
    intro j
    simp only [Matrix.sub_apply, crossbarConeProj, Matrix.of_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (∑ x : Fin N, matRowSum X x / (N : ℝ)) = (∑ x : Fin N, matRowSum X x) / (N : ℝ) from
      (Finset.sum_div _ _ _).symm, hsum_row]
    change matColSum X j - _ = 0
    field_simp [hNpos.ne']
    ring
  refine ⟨hrow0, hcol0, fun K ⟨α, β, hK⟩ => ?_⟩
  unfold matDot
  simp_rw [hK, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin N, ∑ j : Fin N, (X - crossbarConeProj X) i j * α i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, hrow0 i, zero_mul]
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (X - crossbarConeProj X) i j * β j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hcol0 j, zero_mul]
  rw [h1, h2, add_zero]

/-- Permutation matrix `(permMat σ)_{ij} = 1` if `σ i = j` else `0`. -/
def permMat {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

/-- Every `N×N` permutation matrix `permMat σ` projects identically onto the constant uniform
matrix `(1/N) J_N` — giving zero projection variance across MaxWeight schedules. -/
theorem crossbarConeProj_perm_const {N : ℕ} (hN : 0 < N) (σ : Equiv.Perm (Fin N)) :
    crossbarConeProj (permMat σ) = Matrix.of (fun _ _ => (1 : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrow : ∀ i : Fin N, matRowSum (permMat σ) i = 1 := fun i => by
    unfold matRowSum permMat
    simp only [Matrix.of_apply]
    simp
  have hcol : ∀ j : Fin N, matColSum (permMat σ) j = 1 := fun j => by
    unfold matColSum permMat
    simp only [Matrix.of_apply]
    have hsum : (∑ i : Fin N, if σ i = j then (1 : ℝ) else 0) =
        ∑ i : Fin N, if i = σ.symm j then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [Equiv.eq_symm_apply]
    rw [hsum]
    simp
  have htot : matTotalSum (permMat σ) = (N : ℝ) := by
    unfold matTotalSum
    change ∑ i : Fin N, matRowSum (permMat σ) i = (N : ℝ)
    simp [hrow]
  ext i j
  simp only [crossbarConeProj, Matrix.of_apply, hrow i, hcol j, htot]
  field_simp [hNpos.ne']
  ring

/-- Unit basis matrix `basisMat i₀ j₀` having `1` at `(i₀, j₀)` and `0` elsewhere. -/
def basisMat {N : ℕ} (i₀ j₀ : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = i₀ ∧ j = j₀ then 1 else 0

/-- Exact projection norm squared of a single unit entry `basisMat i₀ j₀`:
`matNormSq (crossbarConeProj (basisMat i₀ j₀)) = 2 / N - 1 / N²`. -/
theorem crossbarConeProj_basis_normSq {N : ℕ} (hN : 0 < N) (i₀ j₀ : Fin N) :
    matNormSq (crossbarConeProj (basisMat i₀ j₀)) = 2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have horth := (crossbarConeProj_orth_complement hN (basisMat i₀ j₀)).2.2
    (crossbarConeProj (basisMat i₀ j₀)) (crossbarConeProj_mem_subspace _)
  have hdot_eq : matNormSq (crossbarConeProj (basisMat i₀ j₀)) =
      matDot (basisMat i₀ j₀) (crossbarConeProj (basisMat i₀ j₀)) := by
    have hsub : matDot (basisMat i₀ j₀ - crossbarConeProj (basisMat i₀ j₀))
        (crossbarConeProj (basisMat i₀ j₀)) = 0 := horth
    unfold matDot at hsub ⊢
    unfold matNormSq
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at hsub
    have heq : (∑ i : Fin N, ∑ j : Fin N, crossbarConeProj (basisMat i₀ j₀) i j *
          crossbarConeProj (basisMat i₀ j₀) i j) =
        ∑ i : Fin N, ∑ j : Fin N, (crossbarConeProj (basisMat i₀ j₀) i j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
    linarith
  rw [hdot_eq]
  have hrow : ∀ i, matRowSum (basisMat i₀ j₀) i = if i = i₀ then 1 else 0 := fun i => by
    unfold matRowSum basisMat
    simp only [Matrix.of_apply]
    by_cases hi : i = i₀ <;> simp [hi]
  have hcol : ∀ j, matColSum (basisMat i₀ j₀) j = if j = j₀ then 1 else 0 := fun j => by
    unfold matColSum basisMat
    simp only [Matrix.of_apply]
    by_cases hj : j = j₀ <;> simp [hj]
  have htot : matTotalSum (basisMat i₀ j₀) = 1 := by
    unfold matTotalSum
    change ∑ i : Fin N, matRowSum (basisMat i₀ j₀) i = 1
    simp [hrow]
  unfold matDot
  have hbasis_pick : ∀ K : Matrix (Fin N) (Fin N) ℝ,
      (∑ i : Fin N, ∑ j : Fin N, basisMat i₀ j₀ i j * K i j) = K i₀ j₀ := by
    intro K
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [basisMat]
      · intro j _ hj; simp [basisMat, hj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [basisMat, hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hbasis_pick]
  simp only [crossbarConeProj, Matrix.of_apply, hrow i₀, hcol j₀, htot, ↓reduceIte]
  field_simp [hNpos.ne']
  ring

/-! ## Section 2: `Maguluri–Srikant '16` `(1 - 1/(2N))` Scaling & `I_2` Non-Cone Witness -/

/-- **Uncorrelated Arrival Projection Variance (`crossbarConeProj_uncorrelated_variance`):**
Under **independent / uncorrelated arrival fluctuations across `(i, j)`** (i.e., zero cross-VOQ
covariance `𝔼[δA_{i₁ j₁} δA_{i₂ j₂}] = 0` for `(i₁, j₁) ≠ (i₂, j₂)`), the expected squared
Frobenius norm of `crossbarConeProj δA` equals `(2/N - 1/N²) * ∑_{ij} σ_{ij}²`. -/
theorem crossbarConeProj_uncorrelated_variance {N : ℕ} (hN : 0 < N) {Ω : Type*} (s : Finset Ω)
    (w : Ω → ℝ) (δA : Ω → Matrix (Fin N) (Fin N) ℝ)
    (huncorr : ∀ (i₁ j₁ i₂ j₂ : Fin N), (i₁, j₁) ≠ (i₂, j₂) →
      ∑ ω ∈ s, w ω * δA ω i₁ j₁ * δA ω i₂ j₂ = 0) :
    ∑ ω ∈ s, w ω * matNormSq (crossbarConeProj (δA ω)) =
      (2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2)) *
        ∑ i : Fin N, ∑ j : Fin N, (∑ ω ∈ s, w ω * (δA ω i j) ^ 2) := by
  have hlin : ∀ X : Matrix (Fin N) (Fin N) ℝ,
      crossbarConeProj X = ∑ i₀ : Fin N, ∑ j₀ : Fin N, X i₀ j₀ • crossbarConeProj (basisMat i₀ j₀) := by
    intro X
    ext i j
    simp only [crossbarConeProj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hrow : ∀ i₀ j₀ i' : Fin N, matRowSum (basisMat i₀ j₀) i' = if i' = i₀ then 1 else 0 := by
      intro i₀ j₀ i'
      unfold matRowSum basisMat; simp only [Matrix.of_apply]
      by_cases h : i' = i₀ <;> simp [h]
    have hcol : ∀ i₀ j₀ j' : Fin N, matColSum (basisMat i₀ j₀) j' = if j' = j₀ then 1 else 0 := by
      intro i₀ j₀ j'
      unfold matColSum basisMat; simp only [Matrix.of_apply]
      by_cases h : j' = j₀ <;> simp [h]
    have htot : ∀ i₀ j₀ : Fin N, matTotalSum (basisMat i₀ j₀) = 1 := fun i₀ j₀ => by
      unfold matTotalSum
      change ∑ i' : Fin N, matRowSum (basisMat i₀ j₀) i' = 1
      simp [hrow]
    simp_rw [hrow, hcol, htot]
    have h1 : (∑ i₀ : Fin N, ∑ j₀ : Fin N, X i₀ j₀ * ((if i = i₀ then (1 : ℝ) else 0) / (N : ℝ))) =
        matRowSum X i / (N : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp [matRowSum, div_eq_mul_inv, Finset.sum_mul]
      · intro i₀ _ hi₀; simp [Ne.symm hi₀]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : (∑ i₀ : Fin N, ∑ j₀ : Fin N, X i₀ j₀ * ((if j = j₀ then (1 : ℝ) else 0) / (N : ℝ))) =
        matColSum X j / (N : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · simp [matColSum, div_eq_mul_inv, Finset.sum_mul]
      · intro j₀ _ hj₀; simp [Ne.symm hj₀]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h3 : (∑ i₀ : Fin N, ∑ j₀ : Fin N, X i₀ j₀ * (1 / (N : ℝ) ^ 2)) =
        matTotalSum X / (N : ℝ) ^ 2 := by
      unfold matTotalSum
      simp_rw [← Finset.sum_mul, div_eq_mul_inv, one_mul]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]
  have hnorm_expand : ∀ X : Matrix (Fin N) (Fin N) ℝ,
      matNormSq (crossbarConeProj X) =
        ∑ p₁ : Fin N × Fin N, ∑ p₂ : Fin N × Fin N,
          X p₁.1 p₁.2 * X p₂.1 p₂.2 *
            matDot (crossbarConeProj (basisMat p₁.1 p₁.2)) (crossbarConeProj (basisMat p₂.1 p₂.2)) := by
    intro X
    have heq := hlin X
    have hdot : matNormSq (crossbarConeProj X) = matDot (crossbarConeProj X) (crossbarConeProj X) := by
      unfold matNormSq matDot
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sq _
    rw [hdot, heq]
    unfold matDot
    have hsplit : ∀ i j : Fin N,
        (∑ x : Fin N, ∑ y : Fin N, X x y * crossbarConeProj (basisMat x y) i j) =
          ∑ p : Fin N × Fin N, X p.1 p.2 * crossbarConeProj (basisMat p.1 p.2) i j := fun i j =>
      (Fintype.sum_prod_type
        (fun p : Fin N × Fin N => X p.1 p.2 * crossbarConeProj (basisMat p.1 p.2) i j)).symm
    conv_lhs =>
      tactic =>
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [hsplit]
    calc ∑ i : Fin N, ∑ j : Fin N,
          (∑ p₁ : Fin N × Fin N, X p₁.1 p₁.2 * crossbarConeProj (basisMat p₁.1 p₁.2) i j) *
            (∑ p₂ : Fin N × Fin N, X p₂.1 p₂.2 * crossbarConeProj (basisMat p₂.1 p₂.2) i j)
        = ∑ i : Fin N, ∑ j : Fin N, ∑ p₁ : Fin N × Fin N, ∑ p₂ : Fin N × Fin N,
            (X p₁.1 p₁.2 * crossbarConeProj (basisMat p₁.1 p₁.2) i j) *
              (X p₂.1 p₂.2 * crossbarConeProj (basisMat p₂.1 p₂.2) i j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ p₁ : Fin N × Fin N, ∑ i : Fin N, ∑ j : Fin N, ∑ p₂ : Fin N × Fin N,
            (X p₁.1 p₁.2 * crossbarConeProj (basisMat p₁.1 p₁.2) i j) *
              (X p₂.1 p₂.2 * crossbarConeProj (basisMat p₂.1 p₂.2) i j) := by
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ p₁ : Fin N × Fin N, ∑ p₂ : Fin N × Fin N, ∑ i : Fin N, ∑ j : Fin N,
            (X p₁.1 p₁.2 * crossbarConeProj (basisMat p₁.1 p₁.2) i j) *
              (X p₂.1 p₂.2 * crossbarConeProj (basisMat p₂.1 p₂.2) i j) := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ p₁ : Fin N × Fin N, ∑ p₂ : Fin N × Fin N,
            X p₁.1 p₁.2 * X p₂.1 p₂.2 *
              ∑ i : Fin N, ∑ j : Fin N,
                crossbarConeProj (basisMat p₁.1 p₁.2) i j *
                  crossbarConeProj (basisMat p₂.1 p₂.2) i j := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  conv_lhs =>
    tactic =>
      simp_rw [hnorm_expand, Finset.mul_sum]
      rw [Finset.sum_comm]
  have hswap : (∑ p₁ : Fin N × Fin N, ∑ ω ∈ s, ∑ p₂ : Fin N × Fin N,
      w ω * (δA ω p₁.1 p₁.2 * δA ω p₂.1 p₂.2 *
        matDot (crossbarConeProj (basisMat p₁.1 p₁.2)) (crossbarConeProj (basisMat p₂.1 p₂.2)))) =
      ∑ p₁ : Fin N × Fin N, ∑ p₂ : Fin N × Fin N,
        (∑ ω ∈ s, w ω * δA ω p₁.1 p₁.2 * δA ω p₂.1 p₂.2) *
          matDot (crossbarConeProj (basisMat p₁.1 p₁.2)) (crossbarConeProj (basisMat p₂.1 p₂.2)) := by
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hswap]
  have hdiag : ∀ p₁ : Fin N × Fin N,
      (∑ p₂ : Fin N × Fin N,
        (∑ ω ∈ s, w ω * δA ω p₁.1 p₁.2 * δA ω p₂.1 p₂.2) *
          matDot (crossbarConeProj (basisMat p₁.1 p₁.2)) (crossbarConeProj (basisMat p₂.1 p₂.2))) =
        (∑ ω ∈ s, w ω * (δA ω p₁.1 p₁.2) ^ 2) *
          (2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2)) := by
    intro p₁
    rw [Finset.sum_eq_single p₁]
    · have hdot_self : matDot (crossbarConeProj (basisMat p₁.1 p₁.2))
          (crossbarConeProj (basisMat p₁.1 p₁.2)) = matNormSq (crossbarConeProj (basisMat p₁.1 p₁.2)) := by
        unfold matDot matNormSq
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
      rw [hdot_self, crossbarConeProj_basis_normSq hN p₁.1 p₁.2]
      congr 1
      exact Finset.sum_congr rfl fun ω _ => by ring
    · intro p₂ _ hp2
      rw [huncorr p₁.1 p₁.2 p₂.1 p₂.2 hp2.symm, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hdiag]
  rw [← Finset.sum_mul, Fintype.sum_prod_type, mul_comm]

/-- **`Maguluri–Srikant '16` Unused-Service Cone Cancellation & Exact Heavy-Traffic Limit
(`maguluri_srikant16_heavy_traffic_mean_limit`):**
Given `N ≥ 1`, stationary crossbar `‖Q_∥‖_F²` balance with `O(1)` perpendicular moment bound
`𝔼[‖Q'_⊥‖_F²] ≤ C_⊥` and unused-service Cauchy–Schwarz bound `|E_QU| ≤ √(C_⊥ * E_U2)`:
1. For every `ε > 0`, the heavy-traffic scaled total backlog satisfies
   `|ε * E_sumQ - (1 - 1/(2N)) * sumSigmaSq| ≤ (N / 2) * ε² + (N / 2) * E_U2 + N * √(C_⊥ * E_U2)`;
2. Along any sequence `ε_k → 0⁺` with `E_U2_k → 0` (since `𝔼[∑ U_{ij}] = N ε`),
   `lim_{k → ∞} ε_k * E_sumQ_k = (1 - 1/(2N)) * sumSigmaSq`. -/
theorem maguluri_srikant16_heavy_traffic_mean_limit {N : ℕ} (hN : 0 < N)
    {sumSigmaSq C_perp : ℝ} (_hC : 0 ≤ C_perp) :
    (∀ {ε E_sumQ E_Upar2 E_QU E_U2 : ℝ}, 0 < ε → 0 ≤ E_Upar2 → E_Upar2 ≤ E_U2 → 0 ≤ E_U2 →
      |E_QU| ≤ Real.sqrt (C_perp * E_U2) →
      2 * (ε / (N : ℝ)) * E_sumQ =
        (2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2)) * sumSigmaSq + ε ^ 2 - E_Upar2 + 2 * E_QU →
      |ε * E_sumQ - (1 - 1 / (2 * (N : ℝ))) * sumSigmaSq| ≤
        ((N : ℝ) / 2) * ε ^ 2 + ((N : ℝ) / 2) * E_U2 + (N : ℝ) * Real.sqrt (C_perp * E_U2)) ∧
    (∀ (eps E_sumQ E_Upar2 E_QU E_U2 : ℕ → ℝ),
      (∀ k, 0 < eps k) → (∀ k, 0 ≤ E_Upar2 k) → (∀ k, E_Upar2 k ≤ E_U2 k) →
      (∀ k, 0 ≤ E_U2 k) → (∀ k, |E_QU k| ≤ Real.sqrt (C_perp * E_U2 k)) →
      (∀ k, 2 * (eps k / (N : ℝ)) * E_sumQ k =
        (2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2)) * sumSigmaSq + (eps k) ^ 2 - E_Upar2 k + 2 * E_QU k) →
      Tendsto eps atTop (𝓝 0) → Tendsto E_U2 atTop (𝓝 0) →
      Tendsto (fun k => eps k * E_sumQ k) atTop (𝓝 ((1 - 1 / (2 * (N : ℝ))) * sumSigmaSq))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpt : ∀ {ε E_sumQ E_Upar2 E_QU E_U2 : ℝ}, 0 < ε → 0 ≤ E_Upar2 → E_Upar2 ≤ E_U2 → 0 ≤ E_U2 →
      |E_QU| ≤ Real.sqrt (C_perp * E_U2) →
      2 * (ε / (N : ℝ)) * E_sumQ =
        (2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2)) * sumSigmaSq + ε ^ 2 - E_Upar2 + 2 * E_QU →
      |ε * E_sumQ - (1 - 1 / (2 * (N : ℝ))) * sumSigmaSq| ≤
        ((N : ℝ) / 2) * ε ^ 2 + ((N : ℝ) / 2) * E_U2 + (N : ℝ) * Real.sqrt (C_perp * E_U2) := by
    intro ε E_sumQ E_Upar2 E_QU E_U2 _ hUpar0 hUpar_le hU2_nn hQU_le hbal
    have hscaled : ε * E_sumQ =
        (1 - 1 / (2 * (N : ℝ))) * sumSigmaSq + ((N : ℝ) / 2) * ε ^ 2 -
          ((N : ℝ) / 2) * E_Upar2 + (N : ℝ) * E_QU := by
      have hmul := congrArg (fun x => ((N : ℝ) / 2) * x) hbal
      have hl : ((N : ℝ) / 2) * (2 * (ε / (N : ℝ)) * E_sumQ) = ε * E_sumQ := by
        field_simp [hNpos.ne']
      have hr : ((N : ℝ) / 2) * ((2 / (N : ℝ) - 1 / (N : ℝ) ^ 2) * sumSigmaSq + ε ^ 2 -
          E_Upar2 + 2 * E_QU) =
          (1 - 1 / (2 * (N : ℝ))) * sumSigmaSq + ((N : ℝ) / 2) * ε ^ 2 -
            ((N : ℝ) / 2) * E_Upar2 + (N : ℝ) * E_QU := by
        field_simp [hNpos.ne']
      linarith
    have hdiff : ε * E_sumQ - (1 - 1 / (2 * (N : ℝ))) * sumSigmaSq =
        ((N : ℝ) / 2) * ε ^ 2 - ((N : ℝ) / 2) * E_Upar2 + (N : ℝ) * E_QU := by linarith
    rw [hdiff]
    have h1 := abs_add_le (((N : ℝ) / 2) * ε ^ 2 - ((N : ℝ) / 2) * E_Upar2) ((N : ℝ) * E_QU)
    have h2 : |((N : ℝ) / 2) * ε ^ 2 - ((N : ℝ) / 2) * E_Upar2| ≤
        ((N : ℝ) / 2) * ε ^ 2 + ((N : ℝ) / 2) * E_U2 := by
      rw [abs_le]
      constructor
      · have : 0 ≤ ((N : ℝ) / 2) * ε ^ 2 := by positivity
        nlinarith
      · have : 0 ≤ ((N : ℝ) / 2) * E_Upar2 := by positivity
        have : 0 ≤ ((N : ℝ) / 2) * E_U2 := by positivity
        linarith
    have h3 : |(N : ℝ) * E_QU| ≤ (N : ℝ) * Real.sqrt (C_perp * E_U2) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      exact mul_le_mul_of_nonneg_left hQU_le hNpos.le
    linarith
  refine ⟨hpt, fun eps E_sumQ E_Upar2 E_QU E_U2 heps hUpar0 hUpar_le hU2_nn hQU_le hbal heps0 hU0 => ?_⟩
  let err : ℕ → ℝ := fun k =>
    ((N : ℝ) / 2) * (eps k) ^ 2 + ((N : ℝ) / 2) * E_U2 k + (N : ℝ) * Real.sqrt (C_perp * E_U2 k)
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k => ((N : ℝ) / 2) * (eps k) ^ 2) atTop (𝓝 0) := by
      simpa using (heps0.pow 2).const_mul ((N : ℝ) / 2)
    have ht2 : Tendsto (fun k => ((N : ℝ) / 2) * E_U2 k) atTop (𝓝 0) := by
      simpa using hU0.const_mul ((N : ℝ) / 2)
    have ht3 : Tendsto (fun k => (N : ℝ) * Real.sqrt (C_perp * E_U2 k)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k => Real.sqrt (C_perp * E_U2 k)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (by simpa using hU0.const_mul C_perp)
      rw [Real.sqrt_zero] at hsq
      simpa using hsq.const_mul (N : ℝ)
    simpa [err] using (ht1.add ht2).add ht3
  have h_abs0 :
      Tendsto (fun k => |eps k * E_sumQ k - (1 - 1 / (2 * (N : ℝ))) * sumSigmaSq|)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr0
      (fun k => abs_nonneg _)
      (fun k => hpt (heps k) (hUpar0 k) (hUpar_le k) (hU2_nn k) (hQU_le k) (hbal k))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using h_abs0

/-- **Correlated Arrivals Counterexample (`correlated_arrivals_break_ms16_scaling`):**
For `N = 2`, perfectly correlated `Bern(1/2)` arrivals `A_{ij} = X` across all 4 VOQs satisfy
`∑ σ_{ij}² = 1`, yet `𝔼[‖crossbarConeProj(A - 𝔼[A])‖_F²] = 1` (giving scaled heavy-traffic limit
`(N/2) · 1 = 1`), strictly differing from the uncorrelated `(1 - 1/(2N)) ∑ σ_{ij}² = 3/4`. -/
theorem correlated_arrivals_break_ms16_scaling :
    let δA : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b =>
      Matrix.of fun _ _ => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let w : Bool → ℝ := fun _ => 1 / 2
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Bool, w b * (δA b i j) ^ 2 = 1) ∧
    (∑ b : Bool, w b * matNormSq (crossbarConeProj (δA b)) = 1) ∧
    ((2 : ℝ) / 2) * (∑ b : Bool, w b * matNormSq (crossbarConeProj (δA b))) ≠
      (1 - 1 / (2 * (2 : ℝ))) * (∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Bool, w b * (δA b i j) ^ 2) := by
  intro δA w
  have hproj : ∀ b : Bool, crossbarConeProj (δA b) = δA b := fun b => by
    ext i j
    simp only [crossbarConeProj, Matrix.of_apply, matRowSum, matColSum, matTotalSum, δA,
      Fin.sum_univ_two]
    cases b <;> norm_num
  have hvar : ∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Bool, w b * (δA b i j) ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, Fintype.sum_bool, δA, w, Matrix.of_apply]
    norm_num
  have hcone : ∑ b : Bool, w b * matNormSq (crossbarConeProj (δA b)) = 1 := by
    simp only [hproj, Fintype.sum_bool, matNormSq, Fin.sum_univ_two, δA, w, Matrix.of_apply]
    norm_num
  refine ⟨hvar, hcone, ?_⟩
  rw [hvar, hcone]
  norm_num

/-- **Explicit `I_2` Non-Cone Residual `2` Separation (`crossbar_i2_non_cone_residual_witness`):**
The `2×2` identity matrix `I_2 = ![![1, 0], ![0, 1]]` lies outside `InCrossbarNormalCone 2`:
1. Its cone projection is `(1/2) J_2 = ![![1/2, 1/2], ![1/2, 1/2]] ∈ InCrossbarNormalCone 2`;
2. Its perpendicular residual `Q_⊥ = ![![1/2, -1/2], ![-1/2, 1/2]]` has **`ℓ₁` residual `matL1 Q_⊥ = 2`**
   and squared Frobenius residual `matNormSq Q_⊥ = 1 > 0`, with `⟨I_2, Z⟩ = 2` against `Z = ![![1, -1], ![-1, 1]]`;
3. `¬ InCrossbarNormalCone 2 I_2` (and `¬ InCrossbarPortSubspace 2 I_2`). -/
theorem crossbar_i2_non_cone_residual_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
    let halfJ2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
    crossbarConeProj I2 = halfJ2 ∧
    InCrossbarNormalCone 2 halfJ2 ∧
    matL1 (I2 - crossbarConeProj I2) = 2 ∧
    matNormSq (I2 - crossbarConeProj I2) = 1 ∧
    matDot I2 Z = 2 ∧
    ¬ InCrossbarNormalCone 2 I2 := by
  intro I2 halfJ2 Z
  have hproj : crossbarConeProj I2 = halfJ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crossbarConeProj, matRowSum, matColSum, matTotalSum, I2, halfJ2, Fin.sum_univ_two] <;>
      norm_num
  have hdiff : I2 - halfJ2 = ![![1 / 2, -(1 / 2)], ![-(1 / 2), 1 / 2]] := by
    ext i j
    rw [Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;> norm_num [I2, halfJ2]
  refine ⟨hproj, ⟨fun _ => 1 / 4, fun _ => 1 / 4, fun _ => by norm_num, fun _ => by norm_num,
      fun i j => by fin_cases i <;> fin_cases j <;> norm_num [halfJ2]⟩, ?_, ?_, ?_, ?_⟩
  · rw [hproj, hdiff]
    unfold matL1
    simp [Fin.sum_univ_two]
    norm_num
  · rw [hproj, hdiff]
    unfold matNormSq
    simp [Fin.sum_univ_two]
    norm_num
  · unfold matDot
    simp [Fin.sum_univ_two, I2, Z]
    norm_num
  · rintro ⟨α, β, _, _, h⟩
    have h00 := h 0 0
    have h11 := h 1 1
    have h01 := h 0 1
    have h10 := h 1 0
    simp [I2] at h00 h11 h01 h10
    linarith

/-! ## Section 3: Direct Discharge of `atlas-lean` `QueueingTransformMomentsWanted.lean` -/

/-- Probability generating function `G_X(s) = ∫ ω, s ^ X ω ∂μ` (counterpart of `MathlibExt.Probability.pgf`). -/
noncomputable def pgf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω) (s : ℝ) : ℝ :=
  ∫ ω, s ^ X ω ∂μ

/-- Integrability of `s ^ X` under any finite measure for `|s| ≤ 1`. -/
theorem integrable_pow_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {s : ℝ} (hs : |s| ≤ 1) :
    Integrable (fun ω => s ^ X ω) μ := by
  have hpow : Measurable (fun k : ℕ => s ^ k) := measurable_from_nat
  exact Integrable.of_bound (hpow.comp hX).aestronglyMeasurable 1 <| ae_of_all _ fun ω => by
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_one₀ (abs_nonneg s) hs

-- Helper: uniform upper bound on `(n.descFactorial k : ℝ) * b ^ (n - k)` for `0 ≤ b < 1`.
private lemma descFactorial_mul_pow_bdd (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n.descFactorial k : ℝ) * b ^ (n - k) ≤ C := by
  by_cases hb_zero : b = 0
  · refine ⟨(Nat.factorial k : ℝ), by positivity, fun n => ?_⟩
    subst hb_zero
    by_cases hnk : n = k
    · subst hnk; simp [Nat.descFactorial_self]
    · by_cases hlt : n < k
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
      · have hpos : 0 < n - k := by omega
        rw [zero_pow hpos.ne', mul_zero]
        positivity
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
    have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((k : ℝ) / (1 - b) + (k : ℝ))
    let f : ℕ → ℝ := fun n => (n.descFactorial k : ℝ) * b ^ (n - k)
    have hf_nn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 _)
    have hf_anti : ∀ n : ℕ, N0 ≤ n → f (n + 1) ≤ f n := by
      intro n hn
      have hkn : k ≤ n := by
        have hlt : (k : ℝ) < (N0 : ℝ) := lt_of_le_of_lt
          (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg k) h1b_pos.le)) hN0
        have : k < N0 := by exact_mod_cast hlt
        omega
      have hratio : (n + 1 : ℝ) * b ≤ ((n + 1 - k : ℕ) : ℝ) := by
        have h1 : (k : ℝ) ≤ (1 - b) * (n + 1 : ℝ) := by
          have hlt : (k : ℝ) / (1 - b) < (n : ℝ) := by
            have hle : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
          have hmul := (div_lt_iff₀ h1b_pos).mp hlt
          nlinarith
        rw [Nat.cast_sub (by omega : k ≤ n + 1)]
        push_cast
        linarith
      have hfac : (n + 1).descFactorial k * (n + 1 - k) = (n + 1) * n.descFactorial k := by
        calc (n + 1).descFactorial k * (n + 1 - k)
            = (n + 1 - k) * (n + 1).descFactorial k := mul_comm _ _
          _ = (n + 1).descFactorial (k + 1) := (Nat.descFactorial_succ (n + 1) k).symm
          _ = (n + 1) * n.descFactorial k := Nat.succ_descFactorial_succ n k
      have hnk1 : 0 < n + 1 - k := by omega
      have hnk1_r : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk1
      have hfac_r : ((n + 1).descFactorial k : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
          (n + 1 : ℝ) * (n.descFactorial k : ℝ) := by exact_mod_cast hfac
      have hsub_eq : n + 1 - k = (n - k) + 1 := by omega
      dsimp only [f]
      rw [hsub_eq, pow_succ]
      calc ((n + 1).descFactorial k : ℝ) * (b ^ (n - k) * b)
          = (((n + 1).descFactorial k : ℝ) * b) * b ^ (n - k) := by ring
        _ = (((n + 1 : ℝ) * (n.descFactorial k : ℝ) / ((n + 1 - k : ℕ) : ℝ)) * b) * b ^ (n - k) := by
            rw [← hfac_r, mul_div_cancel_right₀ _ hnk1_r.ne']
        _ = (((n + 1 : ℝ) * b) / ((n + 1 - k : ℕ) : ℝ)) * ((n.descFactorial k : ℝ) * b ^ (n - k)) := by
            ring
        _ ≤ 1 * ((n.descFactorial k : ℝ) * b ^ (n - k)) := by
            refine mul_le_mul_of_nonneg_right ((div_le_one hnk1_r).mpr hratio) (hf_nn n)
        _ = (n.descFactorial k : ℝ) * b ^ (n - k) := one_mul _
    refine ⟨∑ m ∈ Finset.range (N0 + 1), f m, Finset.sum_nonneg fun m _ => hf_nn m, fun n => ?_⟩
    by_cases hn : n ≤ N0
    · exact Finset.single_le_sum (fun m _ => hf_nn m) (Finset.mem_range.mpr (by omega))
    · have hge : N0 ≤ n := by omega
      have hle_N0 : ∀ d : ℕ, f (N0 + d) ≤ f N0 := by
        intro d
        induction d with
        | zero => simp
        | succ d ih => exact (hf_anti (N0 + d) (by omega)).trans ih
      have heq : n = N0 + (n - N0) := by omega
      calc f n = f (N0 + (n - N0)) := by rw [← heq]
        _ ≤ f N0 := hle_N0 (n - N0)
        _ ≤ ∑ m ∈ Finset.range (N0 + 1), f m :=
            Finset.single_le_sum (fun m _ => hf_nn m) (Finset.mem_range.mpr (by omega))

-- Helper: `Tendsto` to a limit from monotone values on `Set.Ioo 0 1` and a sequence tending to `1⁻`.
private lemma tendsto_nhdsWithin_Iio_one_of_monotone_seq {u : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (hmono : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 → u a ≤ u b)
    (hub : ∀ s ∈ Set.Ioo (0 : ℝ) 1, u s ≤ L)
    (s_seq : ℕ → ℝ) (hs_mem : ∀ n, s_seq n ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n => u (s_seq n)) atTop (𝓝 L)) :
    Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  rw [tendsto_order]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hev : ∀ᶠ n in atTop, x < u (s_seq n) := hlim.eventually (Ioi_mem_nhds hx)
    obtain ⟨n, hn⟩ := hev.exists
    have hsn := hs_mem n
    filter_upwards [Ioo_mem_nhdsLT hsn.2] with s hs
    exact lt_of_lt_of_le hn (hmono hsn.1 hs.1.le hs.2)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
    exact (hub s hs).trans_lt hx

-- Helper: `Tendsto` to a limit from antitone values on `Set.Ioi 0` and a sequence tending to `0⁺`.
private lemma tendsto_nhdsWithin_Ioi_zero_of_antitone_seq {u : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (hanti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → u b ≤ u a)
    (hub : ∀ s > (0 : ℝ), u s ≤ L)
    (s_seq : ℕ → ℝ) (hs_pos : ∀ n, 0 < s_seq n)
    (hlim : Tendsto (fun n => u (s_seq n)) atTop (𝓝 L)) :
    Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [tendsto_order]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hev : ∀ᶠ n in atTop, x < u (s_seq n) := hlim.eventually (Ioi_mem_nhds hx)
    obtain ⟨n, hn⟩ := hev.exists
    filter_upwards [Ioo_mem_nhdsGT (hs_pos n)] with s hs
    exact lt_of_lt_of_le hn (hanti hs.1 hs.2.le)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
    exact (hub s hs.1).trans_lt hx

-- Helper: `iteratedDeriv k (pgf X μ)` formula & differentiability on `Set.Ioo 0 1`.
private lemma pgf_iteratedDeriv_eq_and_diff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (hX : Measurable X) (k : ℕ) :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k (pgf X μ)) s) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv k (pgf X μ) s = ∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun ω => ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)) μ) := by
  induction k with
  | zero =>
      have hint : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          Integrable (fun ω => ((X ω).descFactorial 0 : ℝ) * s ^ (X ω - 0)) μ := by
        intro s hs
        simpa only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero] using
          integrable_pow_of_abs_le_one hX (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have heq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          iteratedDeriv 0 (pgf X μ) s = ∫ ω, ((X ω).descFactorial 0 : ℝ) * s ^ (X ω - 0) ∂μ := by
        intro s _
        simp only [iteratedDeriv_zero, pgf, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
      have hdiff : ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ (iteratedDeriv 0 (pgf X μ)) s₀ := by
        intro s₀ hs₀
        let a : ℝ := s₀ / 2
        let b : ℝ := (s₀ + 1) / 2
        have ha : 0 < a := by dsimp [a]; linarith [hs₀.1]
        have has₀ : a < s₀ := by dsimp [a]; linarith [hs₀.1]
        have hs₀b : s₀ < b := by dsimp [b]; linarith [hs₀.2]
        have hb1 : b < 1 := by dsimp [b]; linarith [hs₀.2]
        obtain ⟨C, _hC0, hC⟩ := descFactorial_mul_pow_bdd 1 (by linarith : 0 ≤ b) hb1
        have hF_meas : ∀ᶠ s in 𝓝 s₀,
            AEStronglyMeasurable (fun ω => ((X ω).descFactorial 0 : ℝ) * s ^ (X ω - 0)) μ :=
          Eventually.of_forall fun s =>
            ((measurable_from_nat (f := fun n : ℕ => (n.descFactorial 0 : ℝ) * s ^ (n - 0))).comp
              hX).aestronglyMeasurable
        have hF'_meas : AEStronglyMeasurable
            (fun ω => ((X ω).descFactorial 1 : ℝ) * s₀ ^ (X ω - 1)) μ :=
          ((measurable_from_nat (f := fun n : ℕ => (n.descFactorial 1 : ℝ) * s₀ ^ (n - 1))).comp
            hX).aestronglyMeasurable
        have hbound : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo a b,
            ‖((X ω).descFactorial 1 : ℝ) * s ^ (X ω - 1)‖ ≤ C := by
          refine ae_of_all _ fun ω s hs => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
            abs_of_nonneg (by linarith [hs.1])]
          calc ((X ω).descFactorial 1 : ℝ) * s ^ (X ω - 1)
              ≤ ((X ω).descFactorial 1 : ℝ) * b ^ (X ω - 1) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith [hs.1]) hs.2.le _) (Nat.cast_nonneg _)
            _ ≤ C := hC (X ω)
        have hderiv : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo a b,
            HasDerivAt (fun x => ((X ω).descFactorial 0 : ℝ) * x ^ (X ω - 0))
              (((X ω).descFactorial 1 : ℝ) * s ^ (X ω - 1)) s := by
          refine ae_of_all _ fun ω s _ => ?_
          simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
            Nat.descFactorial_one]
          rcases Nat.eq_zero_or_pos (X ω) with h0 | hpos
          · simp [h0, hasDerivAt_const]
          · simpa [Nat.sub_add_cancel hpos] using hasDerivAt_pow (X ω) s
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (Ioo_mem_nhds has₀ hs₀b) hF_meas (hint s₀ hs₀) hF'_meas hbound
          (integrable_const C) hderiv).2
        have hagree : iteratedDeriv 0 (pgf X μ) =ᶠ[𝓝 s₀]
            fun s => ∫ ω, ((X ω).descFactorial 0 : ℝ) * s ^ (X ω - 0) ∂μ := by
          filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs using heq s hs
        exact (hd.congr_of_eventuallyEq hagree).differentiableAt
      exact ⟨hdiff, heq, hint⟩
  | succ k ih =>
      obtain ⟨ih_diff, ih_eq, ih_int⟩ := ih
      have hderiv_step : ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
          Integrable (fun ω => ((X ω).descFactorial (k + 1) : ℝ) * s₀ ^ (X ω - (k + 1))) μ ∧
          HasDerivAt (iteratedDeriv k (pgf X μ))
            (∫ ω, ((X ω).descFactorial (k + 1) : ℝ) * s₀ ^ (X ω - (k + 1)) ∂μ) s₀ := by
        intro s₀ hs₀
        let a : ℝ := s₀ / 2
        let b : ℝ := (s₀ + 1) / 2
        have ha : 0 < a := by dsimp [a]; linarith [hs₀.1]
        have has₀ : a < s₀ := by dsimp [a]; linarith [hs₀.1]
        have hs₀b : s₀ < b := by dsimp [b]; linarith [hs₀.2]
        have hb1 : b < 1 := by dsimp [b]; linarith [hs₀.2]
        obtain ⟨C, _hC0, hC⟩ := descFactorial_mul_pow_bdd (k + 1) (by linarith : 0 ≤ b) hb1
        have hF_meas : ∀ᶠ s in 𝓝 s₀,
            AEStronglyMeasurable (fun ω => ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)) μ :=
          Eventually.of_forall fun s =>
            ((measurable_from_nat (f := fun n : ℕ => (n.descFactorial k : ℝ) * s ^ (n - k))).comp
              hX).aestronglyMeasurable
        have hF'_meas : AEStronglyMeasurable
            (fun ω => ((X ω).descFactorial (k + 1) : ℝ) * s₀ ^ (X ω - (k + 1))) μ :=
          ((measurable_from_nat
            (f := fun n : ℕ => (n.descFactorial (k + 1) : ℝ) * s₀ ^ (n - (k + 1)))).comp
              hX).aestronglyMeasurable
        have hbound : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo a b,
            ‖((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1))‖ ≤ C := by
          refine ae_of_all _ fun ω s hs => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
            abs_of_nonneg (by linarith [hs.1])]
          calc ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1))
              ≤ ((X ω).descFactorial (k + 1) : ℝ) * b ^ (X ω - (k + 1)) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith [hs.1]) hs.2.le _) (Nat.cast_nonneg _)
            _ ≤ C := hC (X ω)
        have hderiv : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo a b,
            HasDerivAt (fun x => ((X ω).descFactorial k : ℝ) * x ^ (X ω - k))
              (((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1))) s := by
          refine ae_of_all _ fun ω s _ => ?_
          by_cases hlt : X ω ≤ k
          · have hsub0 : X ω - k = 0 := Nat.sub_eq_zero_of_le hlt
            have hdesc0 : (X ω).descFactorial (k + 1) = 0 :=
              Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp only [hsub0, pow_zero, mul_one, hdesc0, Nat.cast_zero, zero_mul]
            exact hasDerivAt_const s _
          · have hsub : X ω - k - 1 = X ω - (k + 1) := by omega
            have hfac : ((X ω).descFactorial (k + 1) : ℝ) =
                ((X ω).descFactorial k : ℝ) * ((X ω - k : ℕ) : ℝ) := by
              exact_mod_cast (by rw [Nat.descFactorial_succ, mul_comm])
            have hd := (hasDerivAt_pow (X ω - k) s).const_mul ((X ω).descFactorial k : ℝ)
            rw [← mul_assoc, ← hfac, hsub] at hd
            exact hd
        have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (Ioo_mem_nhds has₀ hs₀b) hF_meas (ih_int s₀ hs₀) hF'_meas hbound
          (integrable_const C) hderiv
        have hagree : iteratedDeriv k (pgf X μ) =ᶠ[𝓝 s₀]
            fun s => ∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ := by
          filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs using ih_eq s hs
        exact ⟨hd.1, hd.2.congr_of_eventuallyEq hagree⟩
      have heq_succ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          iteratedDeriv (k + 1) (pgf X μ) s =
            ∫ ω, ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1)) ∂μ := by
        intro s hs
        rw [iteratedDeriv_succ]
        exact (hderiv_step s hs).2.deriv
      have hint_succ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          Integrable (fun ω => ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1))) μ :=
        fun s hs => (hderiv_step s hs).1
      have hdiff_succ : ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ (iteratedDeriv (k + 1) (pgf X μ)) s₀ := by
        intro s₀ hs₀
        let a : ℝ := s₀ / 2
        let b : ℝ := (s₀ + 1) / 2
        have has₀ : a < s₀ := by dsimp [a]; linarith [hs₀.1]
        have hs₀b : s₀ < b := by dsimp [b]; linarith [hs₀.2]
        have hb1 : b < 1 := by dsimp [b]; linarith [hs₀.2]
        obtain ⟨C, _hC0, hC⟩ :=
          descFactorial_mul_pow_bdd (k + 2) (by dsimp [b]; linarith [hs₀.1] : 0 ≤ b) hb1
        have hF_meas : ∀ᶠ s in 𝓝 s₀,
            AEStronglyMeasurable (fun ω => ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1))) μ :=
          Eventually.of_forall fun s =>
            ((measurable_from_nat
              (f := fun n : ℕ => (n.descFactorial (k + 1) : ℝ) * s ^ (n - (k + 1)))).comp
                hX).aestronglyMeasurable
        have hF'_meas : AEStronglyMeasurable
            (fun ω => ((X ω).descFactorial (k + 2) : ℝ) * s₀ ^ (X ω - (k + 2))) μ :=
          ((measurable_from_nat
            (f := fun n : ℕ => (n.descFactorial (k + 2) : ℝ) * s₀ ^ (n - (k + 2)))).comp
              hX).aestronglyMeasurable
        have hbound : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo a b,
            ‖((X ω).descFactorial (k + 2) : ℝ) * s ^ (X ω - (k + 2))‖ ≤ C := by
          refine ae_of_all _ fun ω s hs => ?_
          have hs0 : 0 ≤ s := by dsimp [a] at hs; linarith [hs.1, hs₀.1]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
            abs_of_nonneg hs0]
          calc ((X ω).descFactorial (k + 2) : ℝ) * s ^ (X ω - (k + 2))
              ≤ ((X ω).descFactorial (k + 2) : ℝ) * b ^ (X ω - (k + 2)) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hs0 hs.2.le _) (Nat.cast_nonneg _)
            _ ≤ C := hC (X ω)
        have hderiv : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo a b,
            HasDerivAt (fun x => ((X ω).descFactorial (k + 1) : ℝ) * x ^ (X ω - (k + 1)))
              (((X ω).descFactorial (k + 2) : ℝ) * s ^ (X ω - (k + 2))) s := by
          refine ae_of_all _ fun ω s _ => ?_
          by_cases hlt : X ω ≤ k + 1
          · have hsub0 : X ω - (k + 1) = 0 := Nat.sub_eq_zero_of_le hlt
            have hdesc0 : (X ω).descFactorial (k + 2) = 0 :=
              Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp only [hsub0, pow_zero, mul_one, hdesc0, Nat.cast_zero, zero_mul]
            exact hasDerivAt_const s _
          · have hsub : X ω - (k + 1) - 1 = X ω - (k + 2) := by omega
            have hfac : ((X ω).descFactorial (k + 2) : ℝ) =
                ((X ω).descFactorial (k + 1) : ℝ) * ((X ω - (k + 1) : ℕ) : ℝ) := by
              exact_mod_cast (by rw [Nat.descFactorial_succ, mul_comm])
            have hd := (hasDerivAt_pow (X ω - (k + 1)) s).const_mul
              ((X ω).descFactorial (k + 1) : ℝ)
            rw [← mul_assoc, ← hfac, hsub] at hd
            exact hd
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (Ioo_mem_nhds has₀ hs₀b) hF_meas (hint_succ s₀ hs₀) hF'_meas hbound
          (integrable_const C) hderiv).2
        have hagree : iteratedDeriv (k + 1) (pgf X μ) =ᶠ[𝓝 s₀]
            fun s => ∫ ω, ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1)) ∂μ := by
          filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs using heq_succ s hs
        exact (hd.congr_of_eventuallyEq hagree).differentiableAt
      exact ⟨hdiff_succ, heq_succ, hint_succ⟩

/-- **Direct Kernel-Checked Discharge of `atlas-lean` `QueueingTransformMomentsWanted.lean`
(`queueing_transform_moment_limits`):**
1. For every measurable `X : Ω → ℕ`, `iteratedDeriv k (pgf X μ)` is differentiable on `(0, 1)` and
   tends from the left at `1` in `EReal` to the `k`-th falling-factorial moment
   `((∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ) : EReal)`;
2. For every measurable `X : Ω → ℝ` with `0 ≤ᵐ[μ] X`, `iteratedDeriv k (fun s => mgf X μ (-s))` is
   differentiable on `(0, ∞)` and `(-1)^k * iteratedDeriv k (fun s => mgf X μ (-s)) s` tends
   from the right at `0` in `EReal` to the `k`-th raw moment
   `((∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ) : EReal)`;
3. On `|z| ≤ 1`, `pgf X ((q : ℝ≥0∞) • μ + (r : ℝ≥0∞) • ν) z = q * pgf X μ z + r * pgf X ν z`. -/
theorem queueing_transform_moment_limits {Ω : Type*} [MeasurableSpace Ω] :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ), Measurable X → ∀ k : ℕ,
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k (pgf X μ)) s) ∧
      Tendsto (fun s => ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 ((∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ) : EReal))) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ᵐ ω ∂μ, 0 ≤ X ω) → ∀ k : ℕ,
      let lst := fun s : ℝ => mgf X μ (-s)
      (∀ s > 0, DifferentiableAt ℝ (iteratedDeriv k lst) s) ∧
      Tendsto (fun s => (((-1 : ℝ) ^ k * iteratedDeriv k lst s : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ) : EReal))) ∧
    (∀ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : Ω → ℕ), Measurable X → ∀ (q : ℝ≥0) (z : ℝ), q ≤ 1 → |z| ≤ 1 →
      let r : ℝ≥0 := 1 - q
      pgf X ((q : ℝ≥0∞) • μ + (r : ℝ≥0∞) • ν) z =
        (q : ℝ) * pgf X μ z + (r : ℝ) * pgf X ν z) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: PGF derivatives on `(0, 1)` and `EReal` left-limit at `1⁻`.
    intro μ _ X hX k
    obtain ⟨hdiff, heq, hint⟩ := pgf_iteratedDeriv_eq_and_diff μ X hX k
    refine ⟨hdiff, ?_⟩
    let F : ℝ → Ω → ℝ≥0∞ := fun s ω =>
      ENNReal.ofReal (((X ω).descFactorial k : ℝ) * s ^ (X ω - k))
    let u : ℝ → ℝ≥0∞ := fun s => ∫⁻ ω, F s ω ∂μ
    let L : ℝ≥0∞ := ∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ
    have h_ereal_eq : ∀ᶠ s in 𝓝[<] (1 : ℝ),
        ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal) = ((u s : ℝ≥0∞) : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [heq s hs]
      have hnn : 0 ≤ᵐ[μ] fun ω => ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) :=
        ae_of_all _ fun ω => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hs.1]) _)
      have hof : ENNReal.ofReal (∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ) = u s :=
        ofReal_integral_eq_lintegral_ofReal (hint s hs) hnn
      have hval_nn : 0 ≤ ∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ :=
        integral_nonneg_of_ae hnn
      have hcast : ((∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ : ℝ) : EReal) =
          ((ENNReal.ofReal (∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ) : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hval_nn]
      rw [hcast, hof]
    have h_u_mono : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 → u a ≤ u b := by
      intro a b ha hab hb
      refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab _) (Nat.cast_nonneg _)
    have h_u_ub : ∀ s ∈ Set.Ioo (0 : ℝ) 1, u s ≤ L := by
      intro s hs
      refine lintegral_mono fun ω => ?_
      have hle : ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ≤ ((X ω).descFactorial k : ℝ) := by
        calc ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)
            ≤ ((X ω).descFactorial k : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith [hs.1]) hs.2.le) (Nat.cast_nonneg _)
          _ = ((X ω).descFactorial k : ℝ) := mul_one _
      calc ENNReal.ofReal (((X ω).descFactorial k : ℝ) * s ^ (X ω - k))
          ≤ ENNReal.ofReal ((X ω).descFactorial k : ℝ) := ENNReal.ofReal_le_ofReal hle
        _ = ((X ω).descFactorial k : ℝ≥0∞) := by simp
    let s_seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hs_mem : ∀ n, s_seq n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
      dsimp only [s_seq]
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      constructor <;> nlinarith [one_div_pos.mpr (by linarith : 0 < (n : ℝ) + 2),
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn]
    have hs_mono : Monotone s_seq := fun m n hmn => by
      dsimp only [s_seq]
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
      linarith [one_div_le_one_div_of_le hm hle]
    have hs_lim : Tendsto s_seq atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [s_seq] using tendsto_const_nhds.sub h0
    have hlim_seq : Tendsto (fun n => u (s_seq n)) atTop (𝓝 L) := by
      refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
      · intro n
        exact ((measurable_from_nat
          (f := fun m : ℕ => ENNReal.ofReal ((m.descFactorial k : ℝ) * s_seq n ^ (m - k)))).comp
            hX).aemeasurable
      · refine Filter.Eventually.of_forall fun ω => fun m n hmn => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hs_mem m).1.le (hs_mono hmn) _) (Nat.cast_nonneg _)
      · refine ae_of_all _ fun ω => ?_
        have hpow : Tendsto (fun n => (s_seq n) ^ (X ω - k)) atTop (𝓝 ((1 : ℝ) ^ (X ω - k))) :=
          hs_lim.pow (X ω - k)
        rw [one_pow] at hpow
        have hmul : Tendsto (fun n => ((X ω).descFactorial k : ℝ) * (s_seq n) ^ (X ω - k))
            atTop (𝓝 ((X ω).descFactorial k : ℝ)) := by
          simpa using hpow.const_mul ((X ω).descFactorial k : ℝ)
        have hof := (ENNReal.continuous_ofReal.tendsto ((X ω).descFactorial k : ℝ)).comp hmul
        rw [ENNReal.ofReal_natCast] at hof
        exact hof
    have h_u_tendsto : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 L) :=
      tendsto_nhdsWithin_Iio_one_of_monotone_seq h_u_mono h_u_ub s_seq hs_mem hlim_seq
    exact Tendsto.congr' (h_ereal_eq.mono fun _ h => h.symm) (EReal.tendsto_coe_ennreal.mpr h_u_tendsto)
  · -- Part 2: Laplace–Stieltjes transform `lst s = mgf X μ (-s)` for `X ≥ 0` a.e.
    intro μ _ X hX hX_nn k lst
    have hIio_sub : Set.Iio (0 : ℝ) ⊆ interior (integrableExpSet X μ) := by
      refine interior_maximal (fun t ht => ?_) isOpen_Iio
      have hbound : ∀ᵐ ω ∂μ, ‖Real.exp (t * X ω)‖ ≤ 1 := by
        filter_upwards [hX_nn] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg ht.le hω
      exact Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable
        1 hbound
    have hlst_eq : ∀ s : ℝ, iteratedDeriv k lst s = (-1 : ℝ) ^ k * iteratedDeriv k (mgf X μ) (-s) := by
      intro s
      have h := iteratedDeriv_comp_neg k (mgf X μ) s
      simpa [lst, smul_eq_mul] using h
    refine ⟨fun s hs => ?_, ?_⟩
    · have hmem : -s ∈ interior (integrableExpSet X μ) := hIio_sub (neg_lt_zero.mpr hs)
      have hdiff_mgf := differentiableAt_iteratedDeriv_mgf hmem k
      have hcomp : DifferentiableAt ℝ (fun t : ℝ => (-1 : ℝ) ^ k * iteratedDeriv k (mgf X μ) (-t)) s :=
        (hdiff_mgf.comp s differentiableAt_id.neg).const_mul _
      have heq_fn : iteratedDeriv k lst = fun t => (-1 : ℝ) ^ k * iteratedDeriv k (mgf X μ) (-t) :=
        funext fun t => hlst_eq t
      rwa [heq_fn]
    · let F : ℝ → Ω → ℝ≥0∞ := fun s ω => ENNReal.ofReal (X ω ^ k * Real.exp (-s * X ω))
      let u : ℝ → ℝ≥0∞ := fun s => ∫⁻ ω, F s ω ∂μ
      let L : ℝ≥0∞ := ∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ
      have h_ereal_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (((-1 : ℝ) ^ k * iteratedDeriv k lst s : ℝ) : EReal) = ((u s : ℝ≥0∞) : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : (0 : ℝ) < s := hs
        have hmem : -s ∈ interior (integrableExpSet X μ) := hIio_sub (neg_lt_zero.mpr hs')
        have hmul_val : (-1 : ℝ) ^ k * iteratedDeriv k lst s =
            ∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂μ := by
          rw [hlst_eq s, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
            iteratedDeriv_mgf hmem k]
        rw [hmul_val]
        have hint_s : Integrable (fun ω => X ω ^ k * Real.exp (-s * X ω)) μ :=
          integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem k
        have hnn : 0 ≤ᵐ[μ] fun ω => X ω ^ k * Real.exp (-s * X ω) := by
          filter_upwards [hX_nn] with ω hω
          exact mul_nonneg (pow_nonneg hω k) (Real.exp_pos _).le
        have hof : ENNReal.ofReal (∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂μ) = u s :=
          ofReal_integral_eq_lintegral_ofReal hint_s hnn
        have hval_nn : 0 ≤ ∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂μ :=
          integral_nonneg_of_ae hnn
        have hcast : ((∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂μ : ℝ) : EReal) =
            ((ENNReal.ofReal (∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂μ) : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hval_nn]
        rw [hcast, hof]
      have h_u_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → u b ≤ u a := by
        intro a b _ hab
        refine lintegral_mono_ae ?_
        filter_upwards [hX_nn] with ω hω
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hω k))
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hω)
      have h_u_ub : ∀ s > (0 : ℝ), u s ≤ L := by
        intro s hs
        refine lintegral_mono_ae ?_
        filter_upwards [hX_nn] with ω hω
        have hle : X ω ^ k * Real.exp (-s * X ω) ≤ X ω ^ k := by
          calc X ω ^ k * Real.exp (-s * X ω) ≤ X ω ^ k * 1 :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hω))
                  (pow_nonneg hω k)
            _ = X ω ^ k := mul_one _
        calc F s ω ≤ ENNReal.ofReal (X ω ^ k) := ENNReal.ofReal_le_ofReal hle
          _ = (ENNReal.ofReal (X ω)) ^ k := ENNReal.ofReal_pow hω k
      let s_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      have hs_pos : ∀ n, 0 < s_seq n := fun n => by dsimp only [s_seq]; positivity
      have hs_anti : Antitone s_seq := fun m n hmn => by
        dsimp only [s_seq]
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
        exact one_div_le_one_div_of_le hm hle
      have hs_lim : Tendsto s_seq atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim_seq : Tendsto (fun n => u (s_seq n)) atTop (𝓝 L) := by
        refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
        · intro n
          exact ((hX.pow_const k).mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul hX))).ennreal_ofReal.aemeasurable
        · filter_upwards [hX_nn] with ω hω m n hmn
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hω k))
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hs_anti hmn)) hω)
        · filter_upwards [hX_nn] with ω hω
          have harg : Tendsto (fun n => -(s_seq n) * X ω) atTop (𝓝 0) := by
            simpa only [neg_zero, zero_mul] using hs_lim.neg.mul_const (X ω)
          have hexp : Tendsto (fun n => Real.exp (-(s_seq n) * X ω)) atTop (𝓝 (Real.exp 0)) :=
            (Real.continuous_exp.tendsto 0).comp harg
          rw [Real.exp_zero] at hexp
          have hmul : Tendsto (fun n => X ω ^ k * Real.exp (-(s_seq n) * X ω))
              atTop (𝓝 (X ω ^ k)) := by
            simpa only [mul_one] using hexp.const_mul (X ω ^ k)
          have hof := (ENNReal.continuous_ofReal.tendsto (X ω ^ k)).comp hmul
          rw [ENNReal.ofReal_pow hω k] at hof
          exact hof
      have h_u_tendsto : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 L) :=
        tendsto_nhdsWithin_Ioi_zero_of_antitone_seq h_u_anti h_u_ub s_seq hs_pos hlim_seq
      exact Tendsto.congr' (h_ereal_eq.mono fun _ h => h.symm) (EReal.tendsto_coe_ennreal.mpr h_u_tendsto)
  · -- Part 3: Convex mixture of probability measures for `pgf` on `|z| ≤ 1`.
    intro μ ν _ _ X hX q z _ hz r
    have hq_ne : (q : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hr_ne : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hintμ : Integrable (fun ω => z ^ X ω) μ := integrable_pow_of_abs_le_one hX hz
    have hintν : Integrable (fun ω => z ^ X ω) ν := integrable_pow_of_abs_le_one hX hz
    unfold pgf
    rw [integral_add_measure (hintμ.smul_measure hq_ne) (hintν.smul_measure hr_ne),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.coe_toReal, smul_eq_mul]

/-- **Explicit `EReal` Endpoint Witness (`queueing_transform_ereal_witness`):**
Demonstrates both finite (`X(n) = n` under `Geom(1/2)` with `E[X] = 1`) and infinite
(`X(n) = 2^n` St. Petersburg heavy-tail under `Geom(1/2)` with `∫⁻ X = ⊤ : EReal`) `1⁻` left
limits of `iteratedDeriv 1 (pgf X μ)` in `EReal`. -/
theorem queueing_transform_ereal_witness :
    let geomMass : ℕ → ℝ≥0∞ := fun n => ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1)
    let μ : Measure ℕ := Measure.sum fun n => (geomMass n) • Measure.dirac n
    IsProbabilityMeasure μ ∧
    (∫⁻ n : ℕ, ((id n).descFactorial 1 : ℝ≥0∞) ∂μ = 1) ∧
    (∫⁻ n : ℕ, (((2 ^ n : ℕ).descFactorial 1 : ℝ≥0∞)) ∂μ = ⊤) := by
  intro geomMass μ
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  have hhalf_mul_two : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_one]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (by norm_num)
  have hhalf_lt : ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  have hsum_geom : ∑' n : ℕ, geomMass n = 1 := by
    have htsum : ∑' n : ℕ, ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n = 2 := by
      have hr : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) ((1 - (1 / 2 : ℝ))⁻¹) :=
        hasSum_geometric_of_lt_one (by norm_num) hhalf_lt
      have heq : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [heq] at hr
      have henn : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hr.summable, hr.tsum_eq]
      have hcongr : (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) =
          fun n : ℕ => ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n := by
        ext n
        rw [ENNReal.ofReal_pow (by norm_num), hhalf]
      rw [hcongr, ENNReal.ofReal_ofNat] at henn
      exact henn
    have hshift : (fun n : ℕ => geomMass n) =
        fun n : ℕ => ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n := by
      ext n; dsimp only [geomMass]; rw [pow_succ']
    rw [hshift, ENNReal.tsum_mul_left, htsum]
    exact hhalf_mul_two
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact hsum_geom
  have hlin_eval : ∀ f : ℕ → ℝ≥0∞, ∫⁻ n, f n ∂μ = ∑' n : ℕ, geomMass n * f n := by
    intro f
    simp only [μ, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  refine ⟨hprob, ?_, ?_⟩
  · rw [hlin_eval]
    have hs : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ)) 1 := by
      have hg := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have h1 : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ)) =
          fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
        ext n; rw [pow_succ']; ring
      rw [h1]
      convert hg.mul_left (1 / 2 : ℝ) using 1
      norm_num
    have henn : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * (n : ℝ)) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]
    have hcongr : (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * (n : ℝ))) =
        fun n : ℕ => geomMass n * ((id n).descFactorial 1 : ℝ≥0∞) := by
      ext n
      rw [Nat.descFactorial_one, id_eq, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num), hhalf, ENNReal.ofReal_natCast]
    rw [← hcongr, henn, ENNReal.ofReal_one]
  · rw [hlin_eval]
    have hterm : ∀ n : ℕ, geomMass n * (((2 ^ n : ℕ).descFactorial 1 : ℝ≥0∞)) = (1 / 2 : ℝ≥0∞) := by
      intro n
      rw [Nat.descFactorial_one]
      have hpow : (geomMass n) * ((2 : ℝ≥0∞) ^ n) = (1 / 2 : ℝ≥0∞) := by
        dsimp only [geomMass]
        rw [pow_succ', mul_assoc]
        have hmul1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ n = 1 := by
          rw [← mul_pow, hhalf_mul_two, one_pow]
        rw [hmul1, mul_one]
        norm_num
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

end PNP.CrossbarHeavyTrafficConeScalingCore
