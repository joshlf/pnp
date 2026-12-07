/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DerksenMakamMatrixSemiInvariantsCore
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Star
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Brascamp–Lieb Polytope, Operator Scaling, Reverse BL, and Separation (`GGOW '17/'18`)

This module formalizes the rational weighted Brascamp–Lieb (`BL`) polytope `P_B`, exact geometric
characterization, `(1 + ε)` forward and Barthe reverse BL approximation, weak separation oracle,
and non-axis subspace trap following Ankit Garg, Leonid Gurvits, Rafael Oliveira, and Avi
Wigderson (*STOC '16* / *FOCS '17* / *GAFA* 28:100–145, 2018, `doi:10.1145/3055399.3055458`,
`doi:10.1007/s00039-018-0434-2`):

1. **Rational BL Polytope `P_B` & Orthogonal Projectors over `ℚ` (`Section 1`):**
   - Defines `BLDatum n m d` (`B_j ∈ ℚ^{d_j × n}`), the rational Brascamp–Lieb polytope
     `InBLPolytope B p` (`0 ≤ p`, `∑ p_j d_j = n`, `dim V ≤ ∑ p_j dim(B_j V)`), convexity
     (`inBLPolytope_convex`), exact geometric position `IsGeometricBL`, and `ε`-doubly-balanced
     position `IsEpsGeometricBL`.
   - Constructs rational orthogonal complements `orthComp V` and orthogonal projectors
     `projMat V : Matrix (Fin n) (Fin n) ℚ` (`P² = P`, `Pᵀ = P`, `P.PosSemidef`,
     `(1 - P).PosSemidef`, `P.trace = finrank ℚ V`) without eigenvalues.
   - Proves `epsGeometricBL_weak_polytope` (`(1 - ε) dim V ≤ (1 + ε) ∑ p_j dim(B_j V)`),
     `geometricBL_implies_inBLPolytope` (`ε = 0`), and `epsGeometricBL_of_lt_margin_implies_inBLPolytope`
     (GGOW rational-denominator rounding `2 ε n < 1 / D ⇒ p ∈ P_B`).
2. **Weighted Operator Scaling Reduction to `DerksenMakam` Doubly Stochastic Form (`Section 2`):**
   - Replicates each rational weight `p_j = c_j / D` (`∑ c_j d_j = D n`) into the explicit square
     `(D n) × (D n)` tuple `blLiftTuple`, proving exact correspondence between `IsGeometricBL` and
     the completely positive operator fixed point (`completelyPosOp` / `completelyPosDual`) of
     `PNP.DerksenMakamMatrixSemiInvariantsCore` and exact shrunk-subspace transfer.
3. **Ball–Barthe–Lieb Inequality, Reverse BL, and `(1 + ε)` Scaling Approximation (`Section 3`):**
   - Proves Cauchy–Binet for weighted rank-1 outer-product sums (`det_sum_smul_vecOuter`) and the
     Weinstein–Aronszajn marginal identity (`sum_mem_powersetCard_cbCoeff_eq`), yielding a
     self-contained proof of Ball–Barthe–Lieb's `BL(B, p) = 1` bound over `ℝ`
     (`realGeometricBL_ineq`, `realGeometricBL_ineq_posSemidef`):
     `∏_j (det A_j)^{p_j} ≤ det(∑_j p_j B_jᵀ A_j B_j)`.
   - Derives general scaled forward BL (`scaled_geometric_forward_bl`), **Barthe's Reverse BL**
     (`barthe_reverse_bl_of_geometric`, `scaled_geometric_reverse_bl`), and `(1 + ε)` forward &
     reverse BL approximation (`approxGeometricScaling_bl_approx`).
4. **Weak Separation Oracle & Concrete Non-Axis Diagonal Trap (`Section 4`):**
   - Proves `exists_weak_separation_of_not_inBLPolytope` (constructive hyperplane separating any
     infeasible `p ∉ P_B` from `P_B`).
   - Constructs `blDiagTrapDatum` (`n = 3, m = 3, d_j = 2`, `B'_j = [[1, -1, 0], [0, 1, -1]]`,
     `p = (1/2, 1/2, 1/2)`) and proves (`bl_diag_trap_witness`) that **all `7`** nonempty coordinate
     subspaces satisfy `dim V ≤ ∑ p_j dim(B'_j V)` (`decide`-checked minors), yet the diagonal
     subspace `span(1, 1, 1)` violates it (`1 > 0`), showing why coordinate-basis checks fail.

## Prior Art and Partitioning

This module builds on `PNP.DerksenMakamMatrixSemiInvariantsCore` and is cleanly partitioned from
`https://github.com/google-deepmind/formal-papers` (`OperatorScaling/*`, `DirichletBrascampLieb/*`)
and `https://github.com/cslib-community/cslib-frontier` (`OperatorScaling.lean`).
-/

set_option autoImplicit false

namespace PNP.BrascampLiebPolytopeOperatorScalingCore

open scoped BigOperators Matrix
open PNP.DerksenMakamMatrixSemiInvariantsCore

/-! ## Section 1: Rational BL Polytope `P_B` and Orthogonal Projectors over `ℚ` -/

/-- A rational **Brascamp–Lieb datum** on `ℚ^n` consisting of `m` surjective-target linear maps
`B j : Matrix (Fin (d j)) (Fin n) ℚ`. -/
structure BLDatum (n m : Nat) (d : Fin m → Nat) where
  -- Linear map matrices `B_j : ℚ^{d_j × n}`.
  B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℚ

/-- Ambient rational polytope hyperplane predicate `∑ j, p j * (d j : ℚ) = n` with nonnegativity. -/
def IsBLWeight {n m : Nat} (d : Fin m → Nat) (p : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 0 ≤ p j) ∧ ∑ j : Fin m, p j * (d j : ℚ) = (n : ℚ)

/-- Membership in the **rational weighted Brascamp–Lieb polytope** `P_B`:
nonnegativity `0 ≤ p`, trace normalization `∑ p_j d_j = n`, and Lie–Brascamp subspace
constraints `(dim V : ℚ) ≤ ∑ j, p j * (dim (B_j V) : ℚ)` for all `V ≤ ℚ^n`. -/
def InBLPolytope {n m : Nat} {d : Fin m → Nat} (datum : BLDatum n m d) (p : Fin m → ℚ) : Prop :=
  IsBLWeight (n := n) d p ∧
  ∀ V : Submodule ℚ (Fin n → ℚ),
    (Module.finrank ℚ V : ℚ) ≤
      ∑ j : Fin m, p j * (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ)

/-- Strict interior feasibility of `P_B` (strict inequality on every proper nontrivial `V`). -/
def IsStrictlyFeasibleBL {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (p : Fin m → ℚ) : Prop :=
  InBLPolytope datum p ∧
  ∀ V : Submodule ℚ (Fin n → ℚ),
    0 < Module.finrank ℚ V → Module.finrank ℚ V < n →
    (Module.finrank ℚ V : ℚ) <
      ∑ j : Fin m, p j * (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ)

/-- Convexity of the rational Brascamp–Lieb polytope `P_B`. -/
theorem inBLPolytope_convex {n m : Nat} {d : Fin m → Nat} {datum : BLDatum n m d}
    {p q : Fin m → ℚ} (hp : InBLPolytope datum p) (hq : InBLPolytope datum q)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InBLPolytope datum (fun j => t * p j + (1 - t) * q j) := by
  refine ⟨⟨fun j => add_nonneg (mul_nonneg ht0 (hp.1.1 j))
      (mul_nonneg (sub_nonneg.mpr ht1) (hq.1.1 j)), ?_⟩, fun V => ?_⟩
  · calc ∑ j : Fin m, (t * p j + (1 - t) * q j) * (d j : ℚ)
        = t * ∑ j : Fin m, p j * (d j : ℚ) + (1 - t) * ∑ j : Fin m, q j * (d j : ℚ) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ = t * (n : ℚ) + (1 - t) * (n : ℚ) := by rw [hp.1.2, hq.1.2]
      _ = (n : ℚ) := by ring
  · have hV1 := hp.2 V
    have hV2 := hq.2 V
    have h1 := mul_le_mul_of_nonneg_left hV1 ht0
    have h2 := mul_le_mul_of_nonneg_left hV2 (sub_nonneg.mpr ht1)
    have hsum := add_le_add h1 h2
    have hlhs : t * (Module.finrank ℚ V : ℚ) + (1 - t) * (Module.finrank ℚ V : ℚ) =
        (Module.finrank ℚ V : ℚ) := by ring
    have hrhs : t * (∑ j : Fin m, p j * (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ)) +
        (1 - t) * (∑ j : Fin m, q j * (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ)) =
        ∑ j : Fin m, (t * p j + (1 - t) * q j) *
          (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith

/-- Exact rational **geometric position** (`IsGeometricBL`):
`B_j B_jᵀ = I_{d_j}` for every `j`, and `∑_j p_j B_jᵀ B_j = I_n`. -/
def IsGeometricBL {n m : Nat} {d : Fin m → Nat} (datum : BLDatum n m d) (p : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 0 ≤ p j) ∧
  (∀ j : Fin m, datum.B j * (datum.B j)ᵀ = 1) ∧
  (∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j) = 1)

/-- Rational **`ε`-doubly-balanced geometric position** (`IsEpsGeometricBL`, `0 ≤ ε < 1`):
`(1 - ε) I ≤ B_j B_jᵀ ≤ (1 + ε) I` and `(1 - ε) I ≤ ∑ p_j B_jᵀ B_j ≤ (1 + ε) I`
in the Loewner `.PosSemidef` order over `ℚ`. -/
def IsEpsGeometricBL {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (p : Fin m → ℚ) (ε : ℚ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧
  IsBLWeight (n := n) d p ∧
  (∀ j : Fin m,
    ((1 + ε) • (1 : Matrix (Fin (d j)) (Fin (d j)) ℚ) - datum.B j * (datum.B j)ᵀ).PosSemidef ∧
    (datum.B j * (datum.B j)ᵀ - (1 - ε) • (1 : Matrix (Fin (d j)) (Fin (d j)) ℚ)).PosSemidef) ∧
  (((1 + ε) • (1 : Matrix (Fin n) (Fin n) ℚ) -
      ∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j)).PosSemidef ∧
   ((∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j)) -
      (1 - ε) • (1 : Matrix (Fin n) (Fin n) ℚ)).PosSemidef)

/-- Orthogonal complement `V^⊥` in `Fin n → ℚ` with respect to the standard dot product. -/
def orthComp {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) where
  carrier := { w : Fin n → ℚ | ∀ v ∈ V, dotProduct v w = 0 }
  zero_mem' := fun v _ => by simp
  add_mem' := fun hx hy v hv => by rw [dotProduct_add, hx v hv, hy v hv, add_zero]
  smul_mem' := fun c x hx v hv => by rw [dotProduct_smul, smul_eq_mul, hx v hv, mul_zero]

/-- Membership in `orthComp V`. -/
@[simp]
theorem mem_orthComp_iff {n : Nat} {V : Submodule ℚ (Fin n → ℚ)} {w : Fin n → ℚ} :
    w ∈ orthComp V ↔ ∀ v ∈ V, dotProduct v w = 0 :=
  Iff.rfl

/-- `V` and `orthComp V` form a direct-sum complement in `Fin n → ℚ`. -/
theorem orthComp_isCompl {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    IsCompl V (orthComp V) := by
  classical
  have hdisj : V ⊓ orthComp V = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_orthComp_iff] at hv
    have hdot : dotProduct v v = 0 := hv.2 v hv.1
    rw [Submodule.mem_bot]
    funext i
    have hsq : ∑ j : Fin n, v j * v j = 0 := hdot
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp hsq i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h0
  let k := Module.finrank ℚ V
  let bV : Module.Basis (Fin k) ℚ V := Module.finBasis ℚ V
  let φ : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun w r => dotProduct (bV r).1 w
      map_add' := fun x y => by ext r; simp [dotProduct_add]
      map_smul' := fun c x => by ext r; simp [dotProduct_smul] }
  have hker_eq : LinearMap.ker φ = orthComp V := by
    ext w
    rw [LinearMap.mem_ker, mem_orthComp_iff]
    constructor
    · intro hw v hv
      have hlin : ∑ r : Fin k, (bV.repr ⟨v, hv⟩ r) • (bV r).1 = v := by
        have hsum := congrArg Subtype.val (bV.sum_repr ⟨v, hv⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
        exact hsum
      rw [← hlin, sum_dotProduct]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hwr := congrFun hw r
      change dotProduct (bV r).1 w = 0 at hwr
      rw [smul_dotProduct, smul_eq_mul, hwr, mul_zero]
    · intro hw
      ext r
      exact hw (bV r).1 (bV r).2
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker_eq] at hrn
  have hrange_le : Module.finrank ℚ (LinearMap.range φ) ≤ k := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_pi, Fintype.card_fin] at hle
  have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq V (orthComp V)
  have hinf0 : Module.finrank ℚ (↥(V ⊓ orthComp V : Submodule ℚ (Fin n → ℚ))) = 0 := by
    rw [hdisj, finrank_bot]
  have hsup_le : Module.finrank ℚ (↥(V ⊔ orthComp V : Submodule ℚ (Fin n → ℚ))) ≤ n := by
    have hle := Submodule.finrank_le (V ⊔ orthComp V)
    rwa [hdom] at hle
  have hsup_eq : Module.finrank ℚ (↥(V ⊔ orthComp V : Submodule ℚ (Fin n → ℚ))) = n := by
    have hk_eq : k = Module.finrank ℚ V := rfl
    omega
  have htop : V ⊔ orthComp V = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hdom, hsup_eq]
  exact ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr htop⟩

/-- Linear orthogonal projection `(Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)` onto `V`. -/
noncomputable def orthProjLin {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  Submodule.projection V (orthComp V) (orthComp_isCompl V)

/-- Image of `orthProjLin V` lies in `V`. -/
theorem orthProjLin_mem {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    orthProjLin V x ∈ V :=
  Submodule.projection_apply_mem (orthComp_isCompl V) x

/-- Residual `x - orthProjLin V x` lies in `orthComp V`. -/
theorem sub_orthProjLin_mem {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    x - orthProjLin V x ∈ orthComp V := by
  rw [← Submodule.projection_apply_eq_zero_iff (orthComp_isCompl V)]
  rw [map_sub]
  have hid : (V.projection (orthComp V) (orthComp_isCompl V)) (orthProjLin V x) = orthProjLin V x :=
    Submodule.projection_apply_of_mem_left (orthComp_isCompl V) (orthProjLin_mem V x)
  rw [hid]
  exact sub_self _

/-- `orthProjLin V` fixes every vector in `V`. -/
theorem orthProjLin_eq_self {n : Nat} {V : Submodule ℚ (Fin n → ℚ)} {v : Fin n → ℚ} (hv : v ∈ V) :
    orthProjLin V v = v :=
  Submodule.projection_apply_of_mem_left (orthComp_isCompl V) hv

/-- `orthProjLin V` vanishes on `orthComp V`. -/
theorem orthProjLin_eq_zero {n : Nat} {V : Submodule ℚ (Fin n → ℚ)} {w : Fin n → ℚ}
    (hw : w ∈ orthComp V) :
    orthProjLin V w = 0 :=
  Submodule.projection_apply_of_mem_right (orthComp_isCompl V) hw

/-- Explicit orthogonal projection matrix `projMat V : Matrix (Fin n) (Fin n) ℚ`. -/
noncomputable def projMat {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    Matrix (Fin n) (Fin n) ℚ :=
  LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin n)) (orthProjLin V)

/-- `projMat V *ᵥ x = orthProjLin V x`. -/
@[simp]
theorem projMat_mulVec {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    (projMat V).mulVec x = orthProjLin V x := by
  have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin n))
    (orthProjLin V) x
  have hr : ∀ y : Fin n → ℚ, ⇑((Pi.basisFun ℚ (Fin n)).repr y) = y := fun y =>
    funext fun i => Pi.basisFun_repr ℚ (Fin n) y i
  change (projMat V).mulVec ⇑((Pi.basisFun ℚ (Fin n)).repr x) =
    ⇑((Pi.basisFun ℚ (Fin n)).repr (orthProjLin V x)) at h
  rwa [hr x, hr (orthProjLin V x)] at h

/-- Symmetry `(projMat V)ᵀ = projMat V`. -/
theorem projMat_transpose {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    (projMat V)ᵀ = projMat V := by
  have hsymm : ∀ x y : Fin n → ℚ, dotProduct (orthProjLin V x) y = dotProduct x (orthProjLin V y) := by
    intro x y
    have hrx := sub_orthProjLin_mem V x
    have hry := sub_orthProjLin_mem V y
    have hpx := orthProjLin_mem V x
    have hpy := orthProjLin_mem V y
    have h0y : dotProduct (orthProjLin V x) (y - orthProjLin V y) = 0 := hry _ hpx
    have h0x : dotProduct (orthProjLin V y) (x - orthProjLin V x) = 0 := hrx _ hpy
    rw [dotProduct_sub] at h0y h0x
    have h1 : dotProduct (orthProjLin V x) y = dotProduct (orthProjLin V x) (orthProjLin V y) :=
      sub_eq_zero.mp h0y
    have h2 : dotProduct (orthProjLin V y) x = dotProduct (orthProjLin V y) (orthProjLin V x) :=
      sub_eq_zero.mp h0x
    rw [h1, dotProduct_comm (orthProjLin V x), ← h2, dotProduct_comm]
  ext i j
  have hij := hsymm (Pi.single i 1) (Pi.single j 1)
  have hlhs : dotProduct (orthProjLin V (Pi.single i 1)) (Pi.single j 1) = projMat V j i := by
    rw [← projMat_mulVec, dotProduct_single, mul_one, Matrix.mulVec_single_one]
    rfl
  have hrhs : dotProduct (Pi.single i 1) (orthProjLin V (Pi.single j 1)) = projMat V i j := by
    rw [← projMat_mulVec, single_dotProduct, one_mul, Matrix.mulVec_single_one]
    rfl
  rw [hlhs, hrhs] at hij
  exact hij

/-- `projMat V` is Hermitian (`IsHermitian` over `ℚ`). -/
theorem projMat_isHermitian {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    (projMat V).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    projMat_transpose V

/-- Idempotency `projMat V * projMat V = projMat V`. -/
theorem projMat_mul_self {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    projMat V * projMat V = projMat V := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, projMat_mulVec, projMat_mulVec,
    orthProjLin_eq_self (orthProjLin_mem V _)]

/-- `(projMat V).PosSemidef`. -/
theorem projMat_posSemidef {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    (projMat V).PosSemidef := by
  have heq : (projMat V)ᴴ * projMat V = projMat V := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projMat_transpose, projMat_mul_self]
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (projMat V)

/-- `(1 - projMat V).PosSemidef`. -/
theorem one_sub_projMat_posSemidef {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    ((1 : Matrix (Fin n) (Fin n) ℚ) - projMat V).PosSemidef := by
  have h1 : (1 - projMat V)ᴴ * (1 - projMat V) = 1 - projMat V := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, projMat_transpose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, projMat_mul_self]
    abel
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - projMat V)

/-- Trace of `projMat V` equals `(Module.finrank ℚ V : ℚ)`. -/
theorem projMat_trace {n : Nat} (V : Submodule ℚ (Fin n → ℚ)) :
    (projMat V).trace = (Module.finrank ℚ V : ℚ) := by
  classical
  let k := Module.finrank ℚ V
  let l := Module.finrank ℚ (orthComp V)
  let bV : Module.Basis (Fin k) ℚ V := Module.finBasis ℚ V
  let bO : Module.Basis (Fin l) ℚ (orthComp V) := Module.finBasis ℚ (orthComp V)
  let eCompl : (V × orthComp V) ≃ₗ[ℚ] (Fin n → ℚ) :=
    Submodule.prodEquivOfIsCompl V (orthComp V) (orthComp_isCompl V)
  let bSum : Module.Basis (Fin k ⊕ Fin l) ℚ (Fin n → ℚ) :=
    (bV.prod bO).map eCompl
  let C : Matrix (Fin n) (Fin k ⊕ Fin l) ℚ :=
    (Pi.basisFun ℚ (Fin n)).toMatrix bSum
  let C' : Matrix (Fin k ⊕ Fin l) (Fin n) ℚ :=
    bSum.toMatrix (Pi.basisFun ℚ (Fin n))
  have hCC' : C * C' = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℚ (Fin n)) bSum
  have htr : (projMat V).trace = (C' * projMat V * C).trace := by
    calc (projMat V).trace
        = ((C * C') * projMat V).trace := by rw [hCC', Matrix.one_mul]
      _ = (C * (C' * projMat V)).trace := by rw [Matrix.mul_assoc]
      _ = ((C' * projMat V) * C).trace := Matrix.trace_mul_comm C (C' * projMat V)
      _ = (C' * projMat V * C).trace := by rw [Matrix.mul_assoc]
  have hdiag : ∀ s : Fin k ⊕ Fin l, (C' * projMat V * C) s s =
      match s with | Sum.inl _ => 1 | Sum.inr _ => 0 := by
    intro s
    have hmul_C : C.mulVec (Pi.single s (1 : ℚ)) = bSum s := by
      ext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      simp only [C, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    have hvec : (C' * projMat V * C).mulVec (Pi.single s (1 : ℚ)) =
        bSum.repr (orthProjLin V (bSum s)) := by
      rw [← Matrix.mulVec_mulVec, hmul_C, ← Matrix.mulVec_mulVec, projMat_mulVec]
      have hrepr := Module.Basis.toMatrix_mulVec_repr (Pi.basisFun ℚ (Fin n)) bSum
        (orthProjLin V (bSum s))
      have hr : ⇑((Pi.basisFun ℚ (Fin n)).repr (orthProjLin V (bSum s))) =
          orthProjLin V (bSum s) :=
        funext fun i => Pi.basisFun_repr ℚ (Fin n) (orthProjLin V (bSum s)) i
      change C'.mulVec ⇑((Pi.basisFun ℚ (Fin n)).repr (orthProjLin V (bSum s))) =
        ⇑(bSum.repr (orthProjLin V (bSum s))) at hrepr
      rwa [hr] at hrepr
    have hent : (C' * projMat V * C) s s = (bSum.repr (orthProjLin V (bSum s))) s := by
      have hs := congrFun hvec s
      rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hs
    rw [hent]
    cases s with
    | inl a =>
        have hba : bSum (Sum.inl a) ∈ V := by
          have heq : bSum (Sum.inl a) = (bV a : Fin n → ℚ) := by
            simp only [bSum, Module.Basis.map_apply, eCompl, Submodule.coe_prodEquivOfIsCompl',
              Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
              ZeroMemClass.coe_zero, add_zero]
          rw [heq]
          exact (bV a).2
        rw [orthProjLin_eq_self hba, bSum.repr_self, Finsupp.single_eq_same]
    | inr b =>
        have hbb : bSum (Sum.inr b) ∈ orthComp V := by
          have heq : bSum (Sum.inr b) = (bO b : Fin n → ℚ) := by
            simp only [bSum, Module.Basis.map_apply, eCompl, Submodule.coe_prodEquivOfIsCompl',
              Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd,
              ZeroMemClass.coe_zero, zero_add]
          rw [heq]
          exact (bO b).2
        rw [orthProjLin_eq_zero hbb, map_zero, Finsupp.zero_apply]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Fintype.sum_sum_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rfl

/-- Trace of `projMat V * Q` is nonnegative whenever `Q.PosSemidef`. -/
theorem projMat_mul_posSemidef_trace_nonneg {n : Nat} (V : Submodule ℚ (Fin n → ℚ))
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q.PosSemidef) :
    0 ≤ (projMat V * Q).trace := by
  have hcycle : (projMat V * Q).trace = (projMat V * Q * (projMat V)ᴴ).trace := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projMat_transpose,
      Matrix.trace_mul_cycle, projMat_mul_self]
  rw [hcycle]
  exact (hQ.mul_mul_conjTranspose_same (projMat V)).trace_nonneg

/-- Loewner monotonicity under `projMat V`: if `(A - B).PosSemidef`, then
`(projMat V * B).trace ≤ (projMat V * A).trace`. -/
theorem projMat_mul_trace_le_of_posSemidef_sub {n : Nat} (V : Submodule ℚ (Fin n → ℚ))
    {A B : Matrix (Fin n) (Fin n) ℚ} (hAB : (A - B).PosSemidef) :
    (projMat V * B).trace ≤ (projMat V * A).trace := by
  have hnonneg := projMat_mul_posSemidef_trace_nonneg V hAB
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- **`GGOW '18` Approximate Geometric-to-Polytope Inequality (`epsGeometricBL_weak_polytope`):**
Every `ε`-doubly-balanced rational BL datum (`0 ≤ ε < 1`) satisfies
`(1 - ε) * dim V ≤ (1 + ε) * ∑ j, p j * dim(B_j V)` for every subspace `V ≤ ℚ^n`. -/
theorem epsGeometricBL_weak_polytope {n m : Nat} {d : Fin m → Nat}
    {datum : BLDatum n m d} {p : Fin m → ℚ} {ε : ℚ}
    (heps : IsEpsGeometricBL datum p ε) (V : Submodule ℚ (Fin n → ℚ)) :
    (1 - ε) * (Module.finrank ℚ V : ℚ) ≤
      (1 + ε) * ∑ j : Fin m, p j * (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ) := by
  rcases heps with ⟨_, _, ⟨hp_nonneg, _⟩, hrow, hcol⟩
  let P : Matrix (Fin n) (Fin n) ℚ := projMat V
  let W : (j : Fin m) → Submodule ℚ (Fin (d j) → ℚ) :=
    fun j => Submodule.map (datum.B j).mulVecLin V
  let Q : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℚ :=
    fun j => projMat (W j)
  have hlow : (1 - ε) * (Module.finrank ℚ V : ℚ) ≤
      (P * ∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j)).trace := by
    have hle := projMat_mul_trace_le_of_posSemidef_sub V hcol.2
    simpa only [P, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      projMat_trace] using hle
  have hterm : ∀ j : Fin m,
      (P * ((datum.B j)ᵀ * datum.B j)).trace ≤ (1 + ε) * (Module.finrank ℚ (W j) : ℚ) := by
    intro j
    have hQj : Q j * (datum.B j * P) = datum.B j * P := by
      apply Matrix.ext_of_mulVec_single
      intro col
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, projMat_mulVec, projMat_mulVec]
      exact orthProjLin_eq_self ⟨orthProjLin V (Pi.single col 1),
        orthProjLin_mem V _, rfl⟩
    have hPP : P * P = P := projMat_mul_self V
    have hcyc : (P * ((datum.B j)ᵀ * datum.B j)).trace =
        (Q j * (datum.B j * P * (datum.B j)ᵀ)).trace := by
      calc (P * ((datum.B j)ᵀ * datum.B j)).trace
          = ((P * P) * ((datum.B j)ᵀ * datum.B j)).trace := by rw [hPP]
        _ = ((P * ((datum.B j)ᵀ * datum.B j)) * P).trace := by
            rw [Matrix.mul_assoc P P _, Matrix.trace_mul_comm P _]
        _ = (P * (datum.B j)ᵀ * (datum.B j * P)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((datum.B j * P) * (P * (datum.B j)ᵀ)).trace :=
            Matrix.trace_mul_comm (P * (datum.B j)ᵀ) (datum.B j * P)
        _ = ((Q j * (datum.B j * P)) * (P * (datum.B j)ᵀ)).trace := by rw [hQj]
        _ = (Q j * (datum.B j * (P * P) * (datum.B j)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Q j * (datum.B j * P * (datum.B j)ᵀ)).trace := by rw [hPP]
    have hIsubP : ((datum.B j * (datum.B j)ᵀ) - datum.B j * P * (datum.B j)ᵀ).PosSemidef := by
      have hid : datum.B j * (datum.B j)ᵀ - datum.B j * P * (datum.B j)ᵀ =
          datum.B j * (1 - P) * (datum.B j)ᴴ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one]
      rw [hid]
      exact (one_sub_projMat_posSemidef V).mul_mul_conjTranspose_same (datum.B j)
    have hbound1 := projMat_mul_trace_le_of_posSemidef_sub (W j) hIsubP
    have hbound2 := projMat_mul_trace_le_of_posSemidef_sub (W j) (hrow j).1
    have hbound3 := hbound1.trans hbound2
    simpa only [Q, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      projMat_trace, hcyc] using hbound3
  calc (1 - ε) * (Module.finrank ℚ V : ℚ)
      ≤ (P * ∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j)).trace := hlow
    _ = ∑ j : Fin m, p j * (P * ((datum.B j)ᵀ * datum.B j)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    _ ≤ ∑ j : Fin m, p j * ((1 + ε) * (Module.finrank ℚ (W j) : ℚ)) := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hterm j) (hp_nonneg j)
    _ = (1 + ε) * ∑ j : Fin m, p j * (Module.finrank ℚ (W j) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

/-- **Exact Geometric Position Implies `InBLPolytope` (`geometricBL_implies_inBLPolytope`):**
If `(datum, p)` is in exact geometric position (`IsGeometricBL datum p`), then `InBLPolytope datum p`. -/
theorem geometricBL_implies_inBLPolytope {n m : Nat} {d : Fin m → Nat}
    {datum : BLDatum n m d} {p : Fin m → ℚ} (hgeo : IsGeometricBL datum p) :
    InBLPolytope datum p := by
  rcases hgeo with ⟨hp0, hrow, hcol⟩
  have hwt : ∑ j : Fin m, p j * (d j : ℚ) = (n : ℚ) := by
    calc ∑ j : Fin m, p j * (d j : ℚ)
        = ∑ j : Fin m, p j * ((1 : Matrix (Fin (d j)) (Fin (d j)) ℚ).trace) := by
          simp [Matrix.trace_one]
      _ = ∑ j : Fin m, p j * (datum.B j * (datum.B j)ᵀ).trace := by
          refine Finset.sum_congr rfl fun j _ => by rw [hrow j]
      _ = ∑ j : Fin m, p j * ((datum.B j)ᵀ * datum.B j).trace := by
          refine Finset.sum_congr rfl fun j _ => by rw [Matrix.trace_mul_comm]
      _ = (∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j)).trace := by
          rw [Matrix.trace_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [Matrix.trace_smul, smul_eq_mul]
      _ = (1 : Matrix (Fin n) (Fin n) ℚ).trace := by rw [hcol]
      _ = (n : ℚ) := by simp [Matrix.trace_one]
  have heps : IsEpsGeometricBL datum p 0 := by
    refine ⟨le_rfl, zero_lt_one, ⟨hp0, hwt⟩, fun j => ?_, ?_⟩
    · rw [add_zero, sub_zero, one_smul, hrow j, sub_self]
      exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
    · rw [add_zero, sub_zero, one_smul, hcol, sub_self]
      exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  refine ⟨⟨hp0, hwt⟩, fun V => ?_⟩
  have hw := epsGeometricBL_weak_polytope heps V
  simpa using hw

/-- **GGOW Denominator-Gap Rounding (`epsGeometricBL_of_lt_margin_implies_inBLPolytope`):**
If `p j = (c j : ℚ) / D` has positive integer common denominator `D ≥ 1` and `(datum, p)` is
`ε`-doubly-balanced with `(2 * ε) * (n : ℚ) < (1 + ε) / D`, then **`InBLPolytope datum p`**
holds **without slack**. -/
theorem epsGeometricBL_of_lt_margin_implies_inBLPolytope {n m : Nat} {d : Fin m → Nat}
    {datum : BLDatum n m d} (c : Fin m → Nat) {D : Nat} (hD : 0 < D) {ε : ℚ}
    (heps : IsEpsGeometricBL datum (fun j => (c j : ℚ) / (D : ℚ)) ε)
    (hgap : 2 * ε * (n : ℚ) < (1 + ε) / (D : ℚ)) :
    InBLPolytope datum (fun j => (c j : ℚ) / (D : ℚ)) := by
  refine ⟨heps.2.2.1, fun V => ?_⟩
  have hw := epsGeometricBL_weak_polytope heps V
  let lhs : Int := (D : Int) * (Module.finrank ℚ V : Int)
  let rhs : Int := ∑ j : Fin m, (c j : Int) *
    (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : Int)
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hV_le : (Module.finrank ℚ V : ℚ) ≤ (n : ℚ) := by
    have hle := Submodule.finrank_le V
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    exact_mod_cast hle
  have h1pe : (0 : ℚ) < 1 + ε := by linarith [heps.1]
  have hrhs_cast : (rhs : ℚ) / (D : ℚ) =
      ∑ j : Fin m, ((c j : ℚ) / (D : ℚ)) *
        (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ) := by
    simp only [rhs, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdiff_q : ((lhs - rhs : Int) : ℚ) < 1 := by
    have h1 : (1 - ε) * (Module.finrank ℚ V : ℚ) ≤ (1 + ε) * ((rhs : ℚ) / (D : ℚ)) := by
      rwa [hrhs_cast]
    have h2 : (1 + ε) * ((Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ)) ≤
        2 * ε * (Module.finrank ℚ V : ℚ) := by
      linarith
    have h3 : (1 + ε) * ((Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ)) ≤ 2 * ε * (n : ℚ) :=
      h2.trans (mul_le_mul_of_nonneg_left hV_le (mul_nonneg (by norm_num) heps.1))
    have h4 : (Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ) < 1 / (D : ℚ) := by
      have h5 : (1 + ε) * ((Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ)) <
          (1 + ε) * (1 / (D : ℚ)) := by
        calc (1 + ε) * ((Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ))
            ≤ 2 * ε * (n : ℚ) := h3
          _ < (1 + ε) / (D : ℚ) := hgap
          _ = (1 + ε) * (1 / (D : ℚ)) := by ring
      exact (mul_lt_mul_iff_right₀ h1pe).mp h5
    have h6 : (D : ℚ) * ((Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ)) < 1 := by
      have hmul := mul_lt_mul_of_pos_left h4 hD_pos
      simpa [mul_inv_cancel₀ hD_pos.ne'] using hmul
    have h7 : ((lhs - rhs : Int) : ℚ) =
        (D : ℚ) * ((Module.finrank ℚ V : ℚ) - (rhs : ℚ) / (D : ℚ)) := by
      simp only [lhs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp [hD_pos.ne']
    linarith
  have hle_int : lhs ≤ rhs := by
    have hlt_int : lhs - rhs < 1 := by exact_mod_cast hdiff_q
    omega
  have hle_q : ((lhs : ℚ) / (D : ℚ)) ≤ ((rhs : ℚ) / (D : ℚ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle_int) hD_pos.le
  rw [hrhs_cast] at hle_q
  have hlhs_eq : (lhs : ℚ) / (D : ℚ) = (Module.finrank ℚ V : ℚ) := by
    simp only [lhs, Int.cast_mul, Int.cast_natCast]
    field_simp [hD_pos.ne']
  rwa [hlhs_eq] at hle_q

/-! ## Section 2: Reduction of Weighted BL Scaling to `DerksenMakam` Doubly Stochastic Operators -/

private noncomputable def blLiftRowEquiv {n m : Nat} {d : Fin m → Nat}
    (c : Fin m → Nat) (D : Nat) (hsum : ∑ j : Fin m, c j * d j = D * n) :
    ((j : Fin m) × (Fin (c j) × Fin (d j))) ≃ Fin (D * n) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact hsum)

private noncomputable def blLiftIdxEquiv {m : Nat} (c : Fin m → Nat) (D : Nat) :
    ((j : Fin m) × (Fin (c j) × Fin D)) ≃
      Fin (Fintype.card ((j : Fin m) × (Fin (c j) × Fin D))) :=
  Fintype.equivFin _

private def blLiftEntry {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) (D : Nat) :
    ((j : Fin m) × (Fin (c j) × Fin (d j))) →
    ((j : Fin m) × (Fin (c j) × Fin D)) →
    (Fin D × Fin n) → ℚ
  | ⟨j₁, cp₁, a₁⟩, ⟨j₂, cp₂, t⟩, ⟨t', col⟩ =>
      if hj : j₁ = j₂ then
        if cp₁ = (hj ▸ cp₂) then
          if t' = t then datum.B j₁ a₁ col else 0
        else 0
      else 0

/-- Exact embedding of rational weights `p_j = c_j / D` (`∑ j, c j * d j = D * n`) into a
square `(D * n) × (D * n)` matrix tuple indexed by `(j : Fin m) × Fin (c j) × Fin D` over `ℚ`.
Each atom places `B_j` into row-block `(j, copy)` of height `d_j` and column-block `t` of
width `n`, matching the Gurvits / Derksen–Makam operator-scaling reduction. -/
noncomputable def blLiftTuple {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) (D : Nat)
    (hsum : ∑ j : Fin m, c j * d j = D * n) :
    MatrixTuple ℚ (Fintype.card ((j : Fin m) × (Fin (c j) × Fin D))) (D * n) :=
  let eRow := blLiftRowEquiv c D hsum
  let eCol : (Fin D × Fin n) ≃ Fin (D * n) := finProdFinEquiv
  let eIdx := blLiftIdxEquiv c D
  fun k =>
    Matrix.of fun r s =>
      blLiftEntry datum c D (eRow.symm r) (eIdx.symm k) (eCol.symm s)

private theorem blLiftTuple_eRow_eq {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) (D : Nat)
    (hsum : ∑ j : Fin m, c j * d j = D * n)
    (j : Fin m) (cp : Fin (c j)) (t : Fin D) (a : Fin (d j)) (col : Fin n) :
    blLiftTuple datum c D hsum (blLiftIdxEquiv c D ⟨j, cp, t⟩)
      (blLiftRowEquiv c D hsum ⟨j, cp, a⟩) (finProdFinEquiv (t, col)) =
      datum.B j a col := by
  dsimp only [blLiftTuple]
  rw [Matrix.of_apply, (blLiftRowEquiv c D hsum).symm_apply_apply,
    (blLiftIdxEquiv c D).symm_apply_apply, finProdFinEquiv.symm_apply_apply]
  simp [blLiftEntry]

private theorem blLiftTuple_eRow_ne_col {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) (D : Nat)
    (hsum : ∑ j : Fin m, c j * d j = D * n)
    (j : Fin m) (cp : Fin (c j)) (t t' : Fin D) (a : Fin (d j)) (col : Fin n)
    (hne : t' ≠ t) :
    blLiftTuple datum c D hsum (blLiftIdxEquiv c D ⟨j, cp, t⟩)
      (blLiftRowEquiv c D hsum ⟨j, cp, a⟩) (finProdFinEquiv (t', col)) = 0 := by
  dsimp only [blLiftTuple]
  rw [Matrix.of_apply, (blLiftRowEquiv c D hsum).symm_apply_apply,
    (blLiftIdxEquiv c D).symm_apply_apply, finProdFinEquiv.symm_apply_apply]
  simp [blLiftEntry, hne]

private theorem blLiftTuple_eRow_ne_copy {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) (D : Nat)
    (hsum : ∑ j : Fin m, c j * d j = D * n)
    (j : Fin m) (cp cp' : Fin (c j)) (t : Fin D) (a : Fin (d j)) (s : Fin (D * n))
    (hne : cp' ≠ cp) :
    blLiftTuple datum c D hsum (blLiftIdxEquiv c D ⟨j, cp, t⟩)
      (blLiftRowEquiv c D hsum ⟨j, cp', a⟩) s = 0 := by
  dsimp only [blLiftTuple]
  rw [Matrix.of_apply, (blLiftRowEquiv c D hsum).symm_apply_apply,
    (blLiftIdxEquiv c D).symm_apply_apply]
  simp [blLiftEntry, hne]

private theorem blLiftTuple_eRow_ne_j {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) (D : Nat)
    (hsum : ∑ j : Fin m, c j * d j = D * n)
    (j j' : Fin m) (cp : Fin (c j)) (cp' : Fin (c j')) (t : Fin D) (a' : Fin (d j'))
    (s : Fin (D * n)) (hne : j' ≠ j) :
    blLiftTuple datum c D hsum (blLiftIdxEquiv c D ⟨j, cp, t⟩)
      (blLiftRowEquiv c D hsum ⟨j', cp', a'⟩) s = 0 := by
  dsimp only [blLiftTuple]
  rw [Matrix.of_apply, (blLiftRowEquiv c D hsum).symm_apply_apply,
    (blLiftIdxEquiv c D).symm_apply_apply]
  simp [blLiftEntry, hne]

/-- **Doubly-Balanced Operator Reduction (`blLiftTuple_completelyPos_iff`):**
For `0 < D` and `∀ j, 0 < c j`, the rational lifted tuple `blLiftTuple` satisfies
`completelyPosOp A 1 = D • 1` and `completelyPosDual A 1 = D • 1` **if and only if**
`(datum, fun j => (c j : ℚ) / D)` is in exact geometric BL position (`IsGeometricBL`). -/
theorem blLiftTuple_completelyPos_iff {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) {D : Nat} (hD : 0 < D)
    (hc_pos : ∀ j : Fin m, 0 < c j) (hsum : ∑ j : Fin m, c j * d j = D * n) :
    (completelyPosOp (blLiftTuple datum c D hsum) 1 = (D : ℚ) • 1 ∧
     completelyPosDual (blLiftTuple datum c D hsum) 1 = (D : ℚ) • 1) ↔
      IsGeometricBL datum (fun j => (c j : ℚ) / (D : ℚ)) := by
  classical
  let RowBlock := (j : Fin m) × (Fin (c j) × Fin (d j))
  let eRow := blLiftRowEquiv c D hsum
  let eCol : (Fin D × Fin n) ≃ Fin (D * n) := finProdFinEquiv
  let eIdx := blLiftIdxEquiv c D
  have hrow_eq : completelyPosOp (blLiftTuple datum c D hsum) 1 = (D : ℚ) • 1 ↔
      ∀ j : Fin m, datum.B j * (datum.B j)ᵀ = 1 := by
    have hentry_p : ∀ p₁ p₂ : RowBlock,
        (completelyPosOp (blLiftTuple datum c D hsum) 1) (eRow p₁) (eRow p₂) =
          if hj : p₁.1 = p₂.1 then
            if p₁.2.1 = (hj ▸ p₂.2.1) then
              (D : ℚ) * (datum.B p₁.1 * (datum.B p₁.1)ᵀ) p₁.2.2 (hj ▸ p₂.2.2)
            else 0
          else 0 := by
      rintro ⟨j₁, cp₁, a₁⟩ ⟨j₂, cp₂, a₂⟩
      simp only [completelyPosOp, Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      rw [← Equiv.sum_comp eIdx, Fintype.sum_sigma]
      by_cases hj12 : j₁ = j₂
      · subst hj12
        rw [Finset.sum_eq_single j₁]
        · rw [Fintype.sum_prod_type]
          by_cases hcp12 : cp₁ = cp₂
          · subst hcp12
            rw [Finset.sum_eq_single cp₁]
            · simp only [↓reduceDIte, ↓reduceIte]
              have hinner : ∀ t : Fin D,
                  (∑ s : Fin (D * n),
                    blLiftTuple datum c D hsum (eIdx ⟨j₁, cp₁, t⟩) (eRow ⟨j₁, cp₁, a₁⟩) s *
                    blLiftTuple datum c D hsum (eIdx ⟨j₁, cp₁, t⟩) (eRow ⟨j₁, cp₁, a₂⟩) s) =
                    (datum.B j₁ * (datum.B j₁)ᵀ) a₁ a₂ := by
                intro t
                rw [← Equiv.sum_comp eCol, Fintype.sum_prod_type, Finset.sum_eq_single t]
                · simp only [eRow, eCol, eIdx, blLiftTuple_eRow_eq, Matrix.mul_apply,
                    Matrix.transpose_apply]
                · intro t' _ hne
                  exact Finset.sum_eq_zero fun col _ => by
                    rw [blLiftTuple_eRow_ne_col datum c D hsum j₁ cp₁ t t' a₁ col hne, zero_mul]
                · intro h; exact absurd (Finset.mem_univ t) h
              rw [Finset.sum_congr rfl fun t _ => hinner t, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            · intro cp _ hne
              exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun s _ => by
                rw [blLiftTuple_eRow_ne_copy datum c D hsum j₁ cp cp₁ t a₁ s hne.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ cp₁) h
          · simp only [↓reduceDIte, hcp12, ↓reduceIte]
            exact Finset.sum_eq_zero fun cp _ => Finset.sum_eq_zero fun t _ =>
              Finset.sum_eq_zero fun s _ => by
                by_cases hc : cp = cp₁
                · subst hc
                  rw [blLiftTuple_eRow_ne_copy datum c D hsum j₁ cp cp₂ t a₂ s
                    (Ne.symm hcp12), mul_zero]
                · rw [blLiftTuple_eRow_ne_copy datum c D hsum j₁ cp cp₁ t a₁ s (Ne.symm hc),
                    zero_mul]
        · intro j _ hne
          exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
            rw [blLiftTuple_eRow_ne_j datum c D hsum j j₁ p.1 cp₁ p.2 a₁ s hne.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · simp only [hj12, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun s _ => ?_
        by_cases hj : j = j₁
        · subst hj
          rw [blLiftTuple_eRow_ne_j datum c D hsum j j₂ p.1 cp₂ p.2 a₂ s (Ne.symm hj12),
            mul_zero]
        · rw [blLiftTuple_eRow_ne_j datum c D hsum j j₁ p.1 cp₁ p.2 a₁ s (Ne.symm hj), zero_mul]
    have hD_ne : (D : ℚ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    constructor
    · intro h j
      ext a b
      let p1 : RowBlock := ⟨j, ⟨⟨0, hc_pos j⟩, a⟩⟩
      let p2 : RowBlock := ⟨j, ⟨⟨0, hc_pos j⟩, b⟩⟩
      have hcon := congrFun (congrFun h (eRow p1)) (eRow p2)
      rw [hentry_p] at hcon
      simp only [p1, p2, ↓reduceDIte, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply] at hcon
      have heq1 : (eRow p1 = eRow p2) ↔ (a = b) := by
        rw [eRow.apply_eq_iff_eq]
        simp [p1, p2]
      by_cases hab : a = b
      · subst hab
        have hif : (if eRow p1 = eRow p2 then (1 : ℚ) else 0) = 1 := by simp [heq1.mpr rfl]
        rw [hif] at hcon
        rw [Matrix.one_apply_eq]
        exact mul_left_cancel₀ hD_ne hcon
      · have hne12 : eRow p1 ≠ eRow p2 := fun he => hab (heq1.mp he)
        have hif : (if eRow p1 = eRow p2 then (1 : ℚ) else 0) = 0 := by simp [hne12]
        rw [hif, mul_zero] at hcon
        rw [Matrix.one_apply_ne hab]
        exact (mul_eq_zero.mp hcon).resolve_left hD_ne
    · intro hrow_id
      ext r₁ r₂
      rcases eRow.surjective r₁ with ⟨⟨j₁, cp₁, a₁⟩, rfl⟩
      rcases eRow.surjective r₂ with ⟨⟨j₂, cp₂, a₂⟩, rfl⟩
      rw [hentry_p]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hc : cp₁ = cp₂
        · subst hc
          have heq : (eRow ⟨j₁, cp₁, a₁⟩ = eRow ⟨j₁, cp₁, a₂⟩) ↔ (a₁ = a₂) := by
            rw [eRow.apply_eq_iff_eq]
            simp
          simp [↓reduceDIte, ↓reduceIte, hrow_id, Matrix.one_apply, heq, mul_ite]
        · have hne : eRow ⟨j₁, cp₁, a₁⟩ ≠ eRow ⟨j₁, cp₂, a₂⟩ := by
            intro h
            have h_eq := eRow.injective h
            simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] at h_eq
            exact hc h_eq.1
          simp [↓reduceDIte, hc, hne]
      · have hne : eRow ⟨j₁, cp₁, a₁⟩ ≠ eRow ⟨j₂, cp₂, a₂⟩ := by
          intro h
          have h' := congrArg Sigma.fst (eRow.injective h)
          exact hj h'
        simp [hj, hne]
  have hcol_eq : completelyPosDual (blLiftTuple datum c D hsum) 1 = (D : ℚ) • 1 ↔
      ∑ j : Fin m, ((c j : ℚ) / (D : ℚ)) • ((datum.B j)ᵀ * datum.B j) = 1 := by
    have hentry : ∀ s₁ s₂ : Fin (D * n),
        (completelyPosDual (blLiftTuple datum c D hsum) 1) s₁ s₂ =
          let p₁ := eCol.symm s₁
          let p₂ := eCol.symm s₂
          if p₁.1 = p₂.1 then
            (∑ j : Fin m, (c j : ℚ) • ((datum.B j)ᵀ * datum.B j)) p₁.2 p₂.2
          else 0 := by
      intro s₁ s₂
      rcases eCol.surjective s₁ with ⟨⟨t₁, col₁⟩, rfl⟩
      rcases eCol.surjective s₂ with ⟨⟨t₂, col₂⟩, rfl⟩
      simp only [Equiv.symm_apply_apply, completelyPosDual, Matrix.mul_one, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Equiv.sum_comp eIdx, Fintype.sum_sigma]
      simp_rw [Fintype.sum_prod_type]
      simp only [Matrix.smul_apply, smul_eq_mul]
      by_cases ht12 : t₁ = t₂
      · subst ht12
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcp_term : ∀ cp : Fin (c j),
            (∑ t : Fin D, ∑ r : Fin (D * n),
              blLiftTuple datum c D hsum (eIdx ⟨j, cp, t⟩) r (eCol (t₁, col₁)) *
              blLiftTuple datum c D hsum (eIdx ⟨j, cp, t⟩) r (eCol (t₁, col₂))) =
              ((datum.B j)ᵀ * datum.B j) col₁ col₂ := by
          intro cp
          rw [Finset.sum_eq_single t₁]
          · rw [← Equiv.sum_comp eRow, Fintype.sum_sigma, Finset.sum_eq_single j]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single cp]
              · dsimp only [eRow, eCol, eIdx]
                simp only [blLiftTuple_eRow_eq, Matrix.mul_apply, Matrix.transpose_apply]
              · intro cp' _ hne
                exact Finset.sum_eq_zero fun a' _ => by
                  dsimp only [eRow, eCol, eIdx]
                  rw [blLiftTuple_eRow_ne_copy datum c D hsum j cp cp' t₁ a' (eCol (t₁, col₁))
                    hne, zero_mul]
              · intro h; exact absurd (Finset.mem_univ cp) h
            · intro j' _ hne
              exact Finset.sum_eq_zero fun p _ => by
                dsimp only [eRow, eCol, eIdx]
                rw [blLiftTuple_eRow_ne_j datum c D hsum j j' cp p.1 t₁ p.2 (eCol (t₁, col₁))
                  hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ j) h
          · intro t' _ hne
            rw [← Equiv.sum_comp eRow, Fintype.sum_sigma]
            refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun p _ => ?_
            dsimp only [eRow, eCol, eIdx]
            by_cases hj' : j' = j
            · subst hj'
              by_cases hcp' : p.1 = cp
              · subst hcp'
                rw [blLiftTuple_eRow_ne_col datum c D hsum j' p.1 t' t₁ p.2 col₁ hne.symm,
                  zero_mul]
              · rw [blLiftTuple_eRow_ne_copy datum c D hsum j' cp p.1 t' p.2 (eCol (t₁, col₁))
                  hcp', zero_mul]
            · rw [blLiftTuple_eRow_ne_j datum c D hsum j j' cp p.1 t' p.2 (eCol (t₁, col₁)) hj',
                zero_mul]
          · intro h; exact absurd (Finset.mem_univ t₁) h
        rw [Finset.sum_congr rfl fun cp _ => hcp_term cp, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      · simp only [ht12, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun cp _ =>
          Finset.sum_eq_zero fun t _ => ?_
        dsimp only [eRow, eCol, eIdx]
        rw [← Equiv.sum_comp (blLiftRowEquiv c D hsum), Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun q _ => ?_
        by_cases hj' : j' = j
        · subst hj'
          by_cases hcp' : q.1 = cp
          · subst hcp'
            by_cases ht'1 : t₁ = t
            · subst ht'1
              rw [blLiftTuple_eRow_ne_col datum c D hsum j' q.1 t₁ t₂ q.2 col₂ (Ne.symm ht12),
                mul_zero]
            · rw [blLiftTuple_eRow_ne_col datum c D hsum j' q.1 t t₁ q.2 col₁ ht'1, zero_mul]
          · rw [blLiftTuple_eRow_ne_copy datum c D hsum j' cp q.1 t q.2 (eCol (t₁, col₁)) hcp',
              zero_mul]
        · rw [blLiftTuple_eRow_ne_j datum c D hsum j j' cp q.1 t q.2 (eCol (t₁, col₁)) hj',
            zero_mul]
    have hD_ne : (D : ℚ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    have hscale : (∑ j : Fin m, ((c j : ℚ) / (D : ℚ)) • ((datum.B j)ᵀ * datum.B j) = 1) ↔
        (∑ j : Fin m, (c j : ℚ) • ((datum.B j)ᵀ * datum.B j) = (D : ℚ) • 1) := by
      have hdiv : (∑ j : Fin m, ((c j : ℚ) / (D : ℚ)) • ((datum.B j)ᵀ * datum.B j)) =
          (D : ℚ)⁻¹ • (∑ j : Fin m, (c j : ℚ) • ((datum.B j)ᵀ * datum.B j)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, div_eq_inv_mul]
      rw [hdiv]
      constructor
      · intro h
        have hm := congrArg ((D : ℚ) • ·) h
        simpa [smul_smul, mul_inv_cancel₀ hD_ne] using hm
      · intro h
        rw [h, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
    rw [hscale]
    constructor
    · intro h
      ext a b
      have hcon := congrFun (congrFun h (eCol (⟨0, hD⟩, a))) (eCol (⟨0, hD⟩, b))
      rw [hentry] at hcon
      simp only [Equiv.symm_apply_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply] at hcon
      have heq : (eCol (⟨0, hD⟩, a) = eCol (⟨0, hD⟩, b)) ↔ (a = b) := by
        rw [eCol.apply_eq_iff_eq]; simp
      by_cases hab : a = b
      · subst hab
        have hif : (if eCol (⟨0, hD⟩, a) = eCol (⟨0, hD⟩, a) then (1 : ℚ) else 0) = 1 := by simp
        rw [hif, mul_one] at hcon
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
        exact hcon
      · have hne : eCol (⟨0, hD⟩, a) ≠ eCol (⟨0, hD⟩, b) := fun he => hab (heq.mp he)
        have hif : (if eCol (⟨0, hD⟩, a) = eCol (⟨0, hD⟩, b) then (1 : ℚ) else 0) = 0 := by
          simp [hne]
        rw [hif, mul_zero] at hcon
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hab, mul_zero]
        exact hcon
    · intro heq
      ext s₁ s₂
      rw [hentry]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases ht : (eCol.symm s₁).1 = (eCol.symm s₂).1
      · simp only [ht, ↓reduceIte, heq, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        have heq_s : (s₁ = s₂) ↔ ((eCol.symm s₁).2 = (eCol.symm s₂).2) := by
          rw [← eCol.symm.apply_eq_iff_eq, Prod.ext_iff]
          simp [ht]
        by_cases hs : s₁ = s₂
        · simp [hs]
        · have hnd : (eCol.symm s₁).2 ≠ (eCol.symm s₂).2 := fun h => hs (heq_s.mpr h)
          simp [hs, hnd]
      · simp only [ht, ↓reduceIte]
        have hne : s₁ ≠ s₂ := fun h => ht (by rw [h])
        simp [hne]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      hrow_eq.mp hr, hcol_eq.mp hc⟩
  · rintro ⟨_, hr, hc⟩
    exact ⟨hrow_eq.mpr hr, hcol_eq.mpr hc⟩

/-- `D`-fold block-diagonal lift of a subspace `V ≤ ℚ^n` into `ℚ^{D * n}`: vectors whose
`t`-th `n`-coordinate slice belongs to `V` for every `t : Fin D`. -/
noncomputable def diagLiftSubspace {n : Nat} (D : Nat)
    (V : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Fin (D * n) → ℚ) where
  carrier := { x | ∀ t : Fin D, (fun i => x (finProdFinEquiv (t, i))) ∈ V }
  zero_mem' := fun _ => V.zero_mem
  add_mem' := fun hx hy t => V.add_mem (hx t) (hy t)
  smul_mem' := fun c _ hx t => V.smul_mem c (hx t)

/-- Dimension of `diagLiftSubspace D V` is `D * Module.finrank ℚ V`. -/
theorem finrank_diagLiftSubspace {n : Nat} (D : Nat) (V : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ (diagLiftSubspace D V) = D * Module.finrank ℚ V := by
  let e : diagLiftSubspace D V ≃ₗ[ℚ] (Fin D → V) :=
    { toFun := fun x t => ⟨fun i => x.1 (finProdFinEquiv (t, i)), x.2 t⟩
      invFun := fun f =>
        ⟨fun s => (f (finProdFinEquiv.symm s).1).1 (finProdFinEquiv.symm s).2, fun t => by
          have hmem := (f t).2
          have heq : (fun i => (f (finProdFinEquiv.symm (finProdFinEquiv (t, i))).1).1
              (finProdFinEquiv.symm (finProdFinEquiv (t, i))).2) = (f t).1 := by
            ext i
            simp only [Equiv.symm_apply_apply]
          rw [heq]
          exact hmem⟩
      left_inv := fun x => Subtype.ext (funext fun s => by
        change x.1 (finProdFinEquiv ((finProdFinEquiv.symm s).1, (finProdFinEquiv.symm s).2)) = x.1 s
        simp only [Prod.mk.eta, Equiv.apply_symm_apply])
      right_inv := fun f => by
        ext t i
        simp only [Equiv.symm_apply_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact image subspace dimension under `blLiftTuple` on `diagLiftSubspace D V`. -/
theorem finrank_image_blLiftTuple_diagLift {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) {D : Nat} (hD : 0 < D)
    (hsum : ∑ j : Fin m, c j * d j = D * n) (V : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ
        (imageSubspace (blLiftTuple datum c D hsum) (diagLiftSubspace D V)) =
      ∑ j : Fin m, c j * Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) := by
  classical
  let eRow := blLiftRowEquiv c D hsum
  let eIdx := blLiftIdxEquiv c D
  let TargetSub : Submodule ℚ (Fin (D * n) → ℚ) :=
    { carrier := { y | ∀ (j : Fin m) (cp : Fin (c j)),
        (fun a : Fin (d j) => y (eRow ⟨j, cp, a⟩)) ∈ Submodule.map (datum.B j).mulVecLin V }
      zero_mem' := fun _ _ => Submodule.zero_mem _
      add_mem' := fun hx hy j cp => Submodule.add_mem _ (hx j cp) (hy j cp)
      smul_mem' := fun s _ hx j cp => Submodule.smul_mem _ s (hx j cp) }
  have heq : imageSubspace (blLiftTuple datum c D hsum) (diagLiftSubspace D V) = TargetSub := by
    apply le_antisymm
    · refine iSup_le fun k => ?_
      rcases eIdx.surjective k with ⟨⟨j₀, cp₀, t₀⟩, rfl⟩
      rintro y ⟨x, hx, rfl⟩
      intro j cp
      by_cases hj : j = j₀
      · subst hj
        by_cases hcp : cp = cp₀
        · subst hcp
          let xslice : Fin n → ℚ := fun s => x (finProdFinEquiv (t₀, s))
          refine ⟨xslice, hx t₀, ?_⟩
          ext a
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single t₀]
          · refine Finset.sum_congr rfl fun s _ => ?_
            rw [blLiftTuple_eRow_eq]
          · intro t _ hne
            exact Finset.sum_eq_zero fun s _ => by
              rw [blLiftTuple_eRow_ne_col datum c D hsum j cp t₀ t a s hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ t₀) h
        · have hzero : (fun a : Fin (d j) =>
              (blLiftTuple datum c D hsum (eIdx ⟨j, cp₀, t₀⟩)).mulVec x (eRow ⟨j, cp, a⟩)) = 0 := by
            ext a
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            exact Finset.sum_eq_zero fun s _ => by
              rw [blLiftTuple_eRow_ne_copy datum c D hsum j cp₀ cp t₀ a s hcp, zero_mul]
          change (fun a : Fin (d j) =>
            (blLiftTuple datum c D hsum (eIdx ⟨j, cp₀, t₀⟩)).mulVec x (eRow ⟨j, cp, a⟩)) ∈
            Submodule.map (datum.B j).mulVecLin V
          rw [hzero]
          exact Submodule.zero_mem _
      · have hzero : (fun a : Fin (d j) =>
            (blLiftTuple datum c D hsum (eIdx ⟨j₀, cp₀, t₀⟩)).mulVec x (eRow ⟨j, cp, a⟩)) = 0 := by
          ext a
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          exact Finset.sum_eq_zero fun s _ => by
            rw [blLiftTuple_eRow_ne_j datum c D hsum j₀ j cp₀ cp t₀ a s hj, zero_mul]
        change (fun a : Fin (d j) =>
          (blLiftTuple datum c D hsum (eIdx ⟨j₀, cp₀, t₀⟩)).mulVec x (eRow ⟨j, cp, a⟩)) ∈
          Submodule.map (datum.B j).mulVecLin V
        rw [hzero]
        exact Submodule.zero_mem _
    · intro y hy
      have hchoice : ∀ (j : Fin m) (cp : Fin (c j)),
          ∃ v ∈ V, (datum.B j).mulVec v = fun a => y (eRow ⟨j, cp, a⟩) := fun j cp =>
        hy j cp
      choose v hvV hvEq using hchoice
      have hy_sum : y = ∑ j : Fin m, ∑ cp : Fin (c j),
          (blLiftTuple datum c D hsum (eIdx ⟨j, cp, ⟨0, hD⟩⟩)).mulVec
            (fun s => if (finProdFinEquiv.symm s).1 = ⟨0, hD⟩ then
              v j cp (finProdFinEquiv.symm s).2 else 0) := by
        ext r
        rw [Finset.sum_apply]
        rcases eRow.surjective r with ⟨⟨jp, cpp, ap⟩, rfl⟩
        rw [Finset.sum_eq_single jp]
        · rw [Finset.sum_apply, Finset.sum_eq_single cpp]
          · simp only [Matrix.mulVec, dotProduct]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hD⟩]
            · have hfun := congrFun (hvEq jp cpp) ap
              simp only [Matrix.mulVec, dotProduct] at hfun
              rw [← hfun]
              refine Finset.sum_congr rfl fun col _ => ?_
              dsimp only [eRow, eIdx]
              rw [blLiftTuple_eRow_eq]
              simp only [Equiv.symm_apply_apply, ↓reduceIte]
            · intro t _ hne
              exact Finset.sum_eq_zero fun s _ => by
                simp only [Equiv.symm_apply_apply, hne, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro cp _ hne
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_eq_zero fun s _ => by
              dsimp only [eRow, eIdx]
              rw [blLiftTuple_eRow_ne_copy datum c D hsum jp cp cpp ⟨0, hD⟩ ap s hne.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ cpp) h
        · intro j _ hne
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun cp _ => ?_
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun s _ => by
            dsimp only [eRow, eIdx]
            rw [blLiftTuple_eRow_ne_j datum c D hsum j jp cp cpp ⟨0, hD⟩ ap s hne.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ jp) h
      rw [hy_sum]
      refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun cp _ => ?_
      refine mulVec_mem_imageSubspace _ _ _ fun t => ?_
      by_cases ht : t = ⟨0, hD⟩
      · subst ht
        simpa [Equiv.symm_apply_apply] using hvV j cp
      · have hz : (fun i : Fin n => if (finProdFinEquiv.symm (finProdFinEquiv (t, i))).1 = ⟨0, hD⟩
            then v j cp (finProdFinEquiv.symm (finProdFinEquiv (t, i))).2 else 0) = 0 := by
          ext i
          simp [Equiv.symm_apply_apply, ht]
        rw [hz]
        exact V.zero_mem
  rw [heq]
  let equivProd : TargetSub ≃ₗ[ℚ]
      ((j : Fin m) → Fin (c j) → Submodule.map (datum.B j).mulVecLin V) :=
    { toFun := fun y j cp => ⟨fun a => y.1 (eRow ⟨j, cp, a⟩), y.2 j cp⟩
      invFun := fun g =>
        ⟨fun r => (g (eRow.symm r).1 (eRow.symm r).2.1).1 (eRow.symm r).2.2, fun j cp => by
          have heq_f : (fun a : Fin (d j) =>
              (g (eRow.symm (eRow ⟨j, cp, a⟩)).1 (eRow.symm (eRow ⟨j, cp, a⟩)).2.1).1
                (eRow.symm (eRow ⟨j, cp, a⟩)).2.2) = (g j cp).1 := by
            ext a
            rw [eRow.symm_apply_apply]
          rw [heq_f]
          exact (g j cp).2⟩
      left_inv := fun y => by ext r; simp [Equiv.apply_symm_apply]
      right_inv := fun g => by
        ext j cp a
        change (g (eRow.symm (eRow ⟨j, cp, a⟩)).1 (eRow.symm (eRow ⟨j, cp, a⟩)).2.1).1
          (eRow.symm (eRow ⟨j, cp, a⟩)).2.2 = (g j cp).1 a
        rw [eRow.symm_apply_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [equivProd.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Weighted-Subspace vs. Lifted Shrunk-Subspace Identity (`blLiftTuple_diagonal_shrink`):**
For positive denominator `0 < D`, a subspace `V ≤ ℚ^n` strictly violates `dim V ≤ ∑ (c_j / D) dim(B_j V)`
**if and only if** the lifted `D`-fold diagonal subspace `diagLiftSubspace D V` has shrunk image
under `blLiftTuple datum c D hsum`. -/
theorem blLiftTuple_diagonal_shrink {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (c : Fin m → Nat) {D : Nat} (hD : 0 < D)
    (hsum : ∑ j : Fin m, c j * d j = D * n) (V : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ (imageSubspace (blLiftTuple datum c D hsum) (diagLiftSubspace D V)) <
        Module.finrank ℚ (diagLiftSubspace D V) ↔
      ∑ j : Fin m, c j * Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) <
        D * Module.finrank ℚ V := by
  rw [finrank_image_blLiftTuple_diagLift datum c hD hsum V, finrank_diagLiftSubspace D V]

/-! ## Section 3: Analytic BL Constant, Ball–Barthe–Lieb (`BL = 1`), Reverse BL, and `(1+ε)` Scaling -/

/-- Rank-1 symmetric outer product `(v ⊗ vᵀ)_{a,b} = v_a * v_b` over any ring `R`. -/
def vecOuter {R : Type*} [Mul R] {n : Nat} (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => v a * v b

/-- `vecOuter v` written via `replicateCol * replicateRow`. -/
theorem vecOuter_eq_replicate {R : Type*} [CommRing R] {n : Nat} (v : Fin n → R) :
    vecOuter v = Matrix.replicateCol Unit v * Matrix.replicateRow Unit v := by
  ext a b
  simp [vecOuter, Matrix.mul_apply]

/-- Canonical `n × n` row-selection submatrix from `w : ι → Fin n → R` on an `n`-element subset `S`. -/
noncomputable def subsetRowMatrix {ι R : Type*} {n : Nat}
    (w : ι → Fin n → R) (S : Finset ι) (hS : S.card = n) :
    Matrix (Fin n) (Fin n) R :=
  let b : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = n)).symm
  Matrix.of fun i j => w (b i).1 j

/-- Non-dependent squared subdeterminant `(subsetRowMatrix w S hS).det ^ 2` when `S.card = n`. -/
noncomputable def subsetRowSqDet {ι R : Type*} [CommRing R] {n : Nat}
    (w : ι → Fin n → R) (S : Finset ι) : R :=
  if hS : S.card = n then (subsetRowMatrix w S hS).det ^ 2 else 0

/-- Nonnegativity of `subsetRowSqDet w S` over ordered rings. -/
theorem subsetRowSqDet_nonneg {ι : Type*} {n : Nat} (w : ι → Fin n → ℝ) (S : Finset ι) :
    0 ≤ subsetRowSqDet w S := by
  dsimp only [subsetRowSqDet]
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Cauchy–Binet coefficient `(∏ e ∈ S, α e) * subsetRowSqDet w S`. -/
noncomputable def cbCoeff {ι R : Type*} [CommRing R] {n : Nat}
    (α : ι → R) (w : ι → Fin n → R) (S : Finset ι) : R :=
  (∏ e ∈ S, α e) * subsetRowSqDet w S

/-- **Weighted Rank-1 Cauchy–Binet Determinant Formula (`det_sum_smul_vecOuter`):**
For any finite family of weights `α : ι → R` and vectors `w : ι → Fin n → R` over `[CommRing R]`,
`(∑ e, α e • vecOuter (w e)).det = ∑ S ∈ univ.powersetCard n, cbCoeff α w S`. -/
theorem det_sum_smul_vecOuter {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : Nat}
    (α : ι → R) (w : ι → Fin n → R) :
    (∑ e : ι, α e • vecOuter (w e)).det =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard n, cbCoeff α w S := by
  classical
  have hleib : (∑ e : ι, α e • vecOuter (w e)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) *
        ∏ i : Fin n, ∑ e : ι, α e * w e (σ i) * w e i := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuter, Matrix.of_apply]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hexpand : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, ∑ e : ι, α e * w e (σ i) * w e i) =
        ∑ φ : Fin n → ι, (∏ i : Fin n, α (φ i)) *
          (∏ i : Fin n, w (φ i) (σ i)) * (∏ i : Fin n, w (φ i) i) := by
    intro σ
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [Finset.prod_mul_distrib]
  simp_rw [hleib, hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow_det : ∀ φ : Fin n → ι,
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) *
        ((∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) (σ i)) *
          (∏ i : Fin n, w (φ i) i))) =
      (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
        (Matrix.of fun i j => w (φ i) j).det := by
    intro φ
    have hpull : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : R) *
          ((∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) (σ i)) * (∏ i : Fin n, w (φ i) i)) =
        (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
          ((Equiv.Perm.sign σ : R) * (∏ i : Fin n, w (φ i) (σ i))) := fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [← Matrix.det_transpose (Matrix.of fun i j => w (φ i) j), Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [hrow_det]
  let InjSet : Finset (Fin n → ι) := Finset.univ.filter Function.Injective
  have hfilter : ∑ φ : Fin n → ι,
      (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
        (Matrix.of fun i j => w (φ i) j).det =
      ∑ φ ∈ InjSet,
        (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
          (Matrix.of fun i j => w (φ i) j).det := by
    rw [← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ)]
    intro φ _ hnot
    have hnot_inj : ¬ Function.Injective φ := fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h⟩)
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot_inj
    have hrow : (Matrix.of fun r c => w (φ r) c) i = (Matrix.of fun r c => w (φ r) c) j := by
      ext c; simp [hij]
    rw [Matrix.det_zero_of_row_eq hne hrow, mul_zero]
  rw [hfilter]
  let PairType := Σ S : ↥((Finset.univ : Finset ι).powersetCard n), Equiv.Perm (Fin n)
  let canonEquiv (S : Finset ι) (hS : S.card = n) : Fin n ≃ S :=
    (Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = n)).symm
  let toFunPair : PairType → (Fin n → ι) := fun p =>
    let hS := (Finset.mem_powersetCard.mp p.1.2).2
    fun i => (canonEquiv p.1.1 hS (p.2 i)).1
  have toFun_mem : ∀ p ∈ (Finset.univ : Finset PairType), toFunPair p ∈ InjSet := by
    rintro ⟨⟨S, hS_mem⟩, π⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    have hS := (Finset.mem_powersetCard.mp hS_mem).2
    have h1 : canonEquiv S hS (π a) = canonEquiv S hS (π b) := Subtype.ext hab
    exact π.injective ((canonEquiv S hS).injective h1)
  let invFunInj : ∀ φ ∈ InjSet, PairType := fun φ hφ =>
    let hinj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    let S := Finset.univ.image φ
    have hScard : S.card = n := by
      simpa [S] using Finset.card_image_of_injective Finset.univ hinj
    have hS_mem : S ∈ (Finset.univ : Finset ι).powersetCard n :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    let ePhi : Fin n ≃ S := Equiv.ofBijective
      (fun i => ⟨φ i, Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩)
      ⟨fun a b hab => hinj (congrArg Subtype.val hab), by
        rintro ⟨e, he⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
        exact ⟨i, Subtype.ext hi⟩⟩
    ⟨⟨S, hS_mem⟩, ePhi.trans (canonEquiv S hScard).symm⟩
  have hbij : ∑ φ ∈ InjSet,
      (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
        (Matrix.of fun i j => w (φ i) j).det =
      ∑ p : PairType,
        let hS := (Finset.mem_powersetCard.mp p.1.2).2
        let φ := fun i => (canonEquiv p.1.1 hS (p.2 i)).1
        (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
          (Matrix.of fun i j => w (φ i) j).det := by
    symm
    refine Finset.sum_bij (fun p _ => toFunPair p) toFun_mem ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨S1, hS1_mem⟩, π1⟩ _ ⟨⟨S2, hS2_mem⟩, π2⟩ _ heq
      have hS1 := (Finset.mem_powersetCard.mp hS1_mem).2
      have hS2 := (Finset.mem_powersetCard.mp hS2_mem).2
      have hSet : S1 = S2 := by
        ext e
        simp only [toFunPair] at heq
        constructor
        · intro he
          let i := (canonEquiv S1 hS1).symm ⟨e, he⟩
          have hi := congrFun heq (π1.symm i)
          simp only [Equiv.apply_symm_apply] at hi
          have he2 : e = (canonEquiv S2 hS2 (π2 (π1.symm i))).1 := by simpa [i] using hi
          rw [he2]
          exact (canonEquiv S2 hS2 (π2 (π1.symm i))).2
        · intro he
          let i := (canonEquiv S2 hS2).symm ⟨e, he⟩
          have hi := congrFun heq (π2.symm i)
          simp only [Equiv.apply_symm_apply] at hi
          have he1 : e = (canonEquiv S1 hS1 (π1 (π2.symm i))).1 := by simpa [i] using hi.symm
          rw [he1]
          exact (canonEquiv S1 hS1 (π1 (π2.symm i))).2
      cases hSet
      have hpi : π1 = π2 := by
        ext i
        have hi := congrFun heq i
        have hsub : canonEquiv S1 hS1 (π1 i) = canonEquiv S1 hS1 (π2 i) := Subtype.ext hi
        exact congrArg Fin.val ((canonEquiv S1 hS1).injective hsub)
      cases hpi
      rfl
    · intro φ hφ
      refine ⟨invFunInj φ hφ, Finset.mem_univ _, ?_⟩
      ext i
      dsimp only [invFunInj, toFunPair]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl
  rw [hbij, Fintype.sum_sigma, Finset.sum_coe_sort_eq_attach]
  have hterm : ∑ S ∈ ((Finset.univ : Finset ι).powersetCard n).attach,
      (∑ π : Equiv.Perm (Fin n),
        let hS := (Finset.mem_powersetCard.mp S.2).2
        let φ := fun i => (canonEquiv S.1 hS (π i)).1
        (∏ i : Fin n, α (φ i)) * (∏ i : Fin n, w (φ i) i) *
          (Matrix.of fun i j => w (φ i) j).det) =
      ∑ S ∈ ((Finset.univ : Finset ι).powersetCard n).attach, cbCoeff α w S.1 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : S.1.card = n := (Finset.mem_powersetCard.mp S.2).2
    have hsub_sq : subsetRowSqDet w S.1 = (subsetRowMatrix w S.1 hS).det ^ 2 := by
      simp [subsetRowSqDet, hS]
    rw [cbCoeff, hsub_sq]
    have hperm_sum : ∑ π : Equiv.Perm (Fin n),
        (∏ i : Fin n, α ((canonEquiv S.1 hS (π i)).1)) *
        (∏ i : Fin n, w ((canonEquiv S.1 hS (π i)).1) i) *
        (Matrix.of fun i j => w ((canonEquiv S.1 hS (π i)).1) j).det =
        (∏ e ∈ S.1, α e) * (subsetRowMatrix w S.1 hS).det ^ 2 := by
      have hprod_alpha : ∀ π : Equiv.Perm (Fin n),
          (∏ i : Fin n, α ((canonEquiv S.1 hS (π i)).1)) = ∏ e ∈ S.1, α e := by
        intro π
        have hinj : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ b ∈ (Finset.univ : Finset (Fin n)),
            (canonEquiv S.1 hS (π a)).1 = (canonEquiv S.1 hS (π b)).1 → a = b := fun a _ b _ h =>
          π.injective ((canonEquiv S.1 hS).injective (Subtype.ext h))
        have himg : (Finset.univ : Finset (Fin n)).image (fun i => (canonEquiv S.1 hS (π i)).1) = S.1 := by
          ext e
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (canonEquiv S.1 hS (π i)).2
          · intro he
            exact ⟨π.symm ((canonEquiv S.1 hS).symm ⟨e, he⟩), by simp⟩
        have himg_prod : (∏ e ∈ S.1, α e) =
            ∏ e ∈ (Finset.univ : Finset (Fin n)).image (fun i => (canonEquiv S.1 hS (π i)).1), α e := by
          rw [himg]
        rw [himg_prod, Finset.prod_image hinj]
      have hdet_pi : ∀ π : Equiv.Perm (Fin n),
          (Matrix.of fun i j => w ((canonEquiv S.1 hS (π i)).1) j).det =
            (Equiv.Perm.sign π : R) * (subsetRowMatrix w S.1 hS).det := by
        intro π
        have hmat : (Matrix.of fun i j => w ((canonEquiv S.1 hS (π i)).1) j) =
            (subsetRowMatrix w S.1 hS).submatrix π id := by
          ext i j; rfl
        rw [hmat, Matrix.det_permute]
      simp_rw [hprod_alpha, hdet_pi]
      have hpull_pi : ∀ π : Equiv.Perm (Fin n),
          (∏ e ∈ S.1, α e) * (∏ i : Fin n, w ((canonEquiv S.1 hS (π i)).1) i) *
            ((Equiv.Perm.sign π : R) * (subsetRowMatrix w S.1 hS).det) =
          ((∏ e ∈ S.1, α e) * (subsetRowMatrix w S.1 hS).det) *
            ((Equiv.Perm.sign π : R) * ∏ i : Fin n, subsetRowMatrix w S.1 hS (π i) i) := by
        intro π
        simp only [subsetRowMatrix, Matrix.of_apply]
        ring
      simp_rw [hpull_pi, ← Finset.mul_sum]
      have hsum_det : (∑ π : Equiv.Perm (Fin n),
          (Equiv.Perm.sign π : R) * ∏ i : Fin n, subsetRowMatrix w S.1 hS (π i) i) =
          (subsetRowMatrix w S.1 hS).det := by
        rw [Matrix.det_apply']
      rw [hsum_det]
      ring
    exact hperm_sum
  rw [hterm, Finset.sum_attach ((Finset.univ : Finset ι).powersetCard n) (fun S => cbCoeff α w S)]

/-- **Weinstein–Aronszajn Cauchy–Binet Marginal Identity (`sum_mem_powersetCard_cbCoeff_eq`):**
If `∑ e, p e • vecOuter (w e) = 1` and `∀ e, w e ⬝ᵥ w e = 1` over `ℝ`, then the Cauchy–Binet
probability weights `c S = cbCoeff p w S` sum to `1` and satisfy the exact marginal law
`∑ S ∈ univ.powersetCard n with e₀ ∈ S, cbCoeff p w S = p e₀` for every `e₀ : ι`. -/
theorem sum_mem_powersetCard_cbCoeff_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Nat}
    (p : ι → ℝ) (w : ι → Fin n → ℝ)
    (hsum : ∑ e : ι, p e • vecOuter (w e) = 1)
    (hnorm : ∀ e : ι, dotProduct (w e) (w e) = 1) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard n, cbCoeff p w S = 1) ∧
    (∀ e₀ : ι,
      ∑ S ∈ ((Finset.univ : Finset ι).powersetCard n).filter (fun S => e₀ ∈ S),
        cbCoeff p w S = p e₀) := by
  have htot : ∑ S ∈ (Finset.univ : Finset ι).powersetCard n, cbCoeff p w S = 1 := by
    rw [← det_sum_smul_vecOuter p w, hsum, Matrix.det_one]
  refine ⟨htot, fun e₀ => ?_⟩
  let p' : ι → ℝ := Function.update p e₀ 0
  have hsum' : ∑ e : ι, p' e • vecOuter (w e) =
      1 + Matrix.replicateCol Unit ((- p e₀) • w e₀) * Matrix.replicateRow Unit (w e₀) := by
    have hsplit : ∑ e : ι, p e • vecOuter (w e) =
        p e₀ • vecOuter (w e₀) + ∑ e ∈ Finset.univ.erase e₀, p e • vecOuter (w e) :=
      (Finset.add_sum_erase Finset.univ (fun e => p e • vecOuter (w e)) (Finset.mem_univ e₀)).symm
    have hsplit' : ∑ e : ι, p' e • vecOuter (w e) =
        p' e₀ • vecOuter (w e₀) + ∑ e ∈ Finset.univ.erase e₀, p' e • vecOuter (w e) :=
      (Finset.add_sum_erase Finset.univ (fun e => p' e • vecOuter (w e)) (Finset.mem_univ e₀)).symm
    have herase : ∑ e ∈ Finset.univ.erase e₀, p' e • vecOuter (w e) =
        ∑ e ∈ Finset.univ.erase e₀, p e • vecOuter (w e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp [p', Function.update_of_ne (Finset.mem_erase.mp he).1]
    have hrep : Matrix.replicateCol Unit ((- p e₀) • w e₀) * Matrix.replicateRow Unit (w e₀) =
        - (p e₀ • vecOuter (w e₀)) := by
      ext a b
      simp [vecOuter, Matrix.mul_apply]
      ring
    rw [hsplit', herase, show p' e₀ = 0 by simp [p'], zero_smul, zero_add]
    have hsum_split : 1 = p e₀ • vecOuter (w e₀) + ∑ e ∈ Finset.univ.erase e₀, p e • vecOuter (w e) :=
      hsum.symm.trans hsplit
    have hr : ∑ e ∈ Finset.univ.erase e₀, p e • vecOuter (w e) =
        1 - p e₀ • vecOuter (w e₀) :=
      eq_sub_of_add_eq' hsum_split.symm
    rw [hr, hrep, sub_eq_add_neg]
  have hdet' : (∑ e : ι, p' e • vecOuter (w e)).det = 1 - p e₀ := by
    rw [hsum', Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      smul_eq_mul, hnorm e₀]
    ring
  have hcb' : (∑ e : ι, p' e • vecOuter (w e)).det =
      ∑ S ∈ ((Finset.univ : Finset ι).powersetCard n).filter (fun S => e₀ ∉ S), cbCoeff p w S := by
    rw [det_sum_smul_vecOuter p' w]
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset ι).powersetCard n)
      (fun S => e₀ ∈ S) (cbCoeff p' w)]
    have hzero_in : ∑ S ∈ ((Finset.univ : Finset ι).powersetCard n).filter (fun S => e₀ ∈ S),
        cbCoeff p' w S = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have he0 : e₀ ∈ S := (Finset.mem_filter.mp hS).2
      simp only [cbCoeff]
      rw [Finset.prod_eq_zero he0 (by simp [p']), zero_mul]
    rw [hzero_in, zero_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hnot : e₀ ∉ S := (Finset.mem_filter.mp hS).2
    simp only [cbCoeff]
    congr 1
    refine Finset.prod_congr rfl fun e he => ?_
    have hne : e ≠ e₀ := fun h => hnot (h ▸ he)
    simp [p', hne]
  have hpart := (Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset ι).powersetCard n)
    (fun S => e₀ ∈ S) (cbCoeff p w)).symm
  rw [htot] at hpart
  have hnot_eq : ∑ S ∈ ((Finset.univ : Finset ι).powersetCard n).filter (fun S => e₀ ∉ S),
      cbCoeff p w S = 1 - p e₀ := hcb'.symm.trans hdet'
  linarith

/-- Helper: positive semidefinite real matrix with positive determinant is positive definite. -/
private theorem posDef_of_posSemidef_of_det_pos {d : Nat} {A : Matrix (Fin d) (Fin d) ℝ}
    (hpsd : A.PosSemidef) (hdet : 0 < A.det) : A.PosDef := by
  rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hnonneg := hpsd.eigenvalues_nonneg i
  by_contra hle
  have h0 : hpsd.isHermitian.eigenvalues i = 0 := le_antisymm (not_lt.mp hle) hnonneg
  rw [hpsd.isHermitian.det_eq_prod_eigenvalues] at hdet
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hprod0 : (∏ j : Fin d, hpsd.isHermitian.eigenvalues j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hprod0] at hdet
  exact lt_irrefl 0 hdet

/-- Real-cast embedding of a rational `BLDatum` into `ℝ`. -/
def BLDatum.toReal {n m : Nat} {d : Fin m → Nat} (datum : BLDatum n m d) (j : Fin m) :
    Matrix (Fin (d j)) (Fin n) ℝ :=
  (datum.B j).map (Rat.cast)

/-- Exact real **geometric BL position** (`B_j ∈ ℝ^{d_j × n}`): `B_j B_jᵀ = 1` and
`∑ j, p_j B_jᵀ B_j = 1`. -/
def IsRealGeometricBL {n m : Nat} {d : Fin m → Nat}
    (B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ) (p : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 ≤ p j) ∧
  (∀ j : Fin m, B j * (B j)ᵀ = 1) ∧
  (∑ j : Fin m, p j • ((B j)ᵀ * B j) = 1)

/-- Rational geometric position implies real geometric position after `Rat.cast`. -/
theorem isGeometricBL_toReal {n m : Nat} {d : Fin m → Nat}
    {datum : BLDatum n m d} {p : Fin m → ℚ} (hgeo : IsGeometricBL datum p) :
    IsRealGeometricBL datum.toReal (fun j => (p j : ℝ)) := by
  refine ⟨fun j => Rat.cast_nonneg.mpr (hgeo.1 j), fun j => ?_, ?_⟩
  · have hm : datum.toReal j * (datum.toReal j)ᵀ = (datum.B j * (datum.B j)ᵀ).map Rat.cast := by
      ext a b
      simp [BLDatum.toReal, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hm, hgeo.2.1 j]
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp
  · have hm : ∑ j : Fin m, (p j : ℝ) • ((datum.toReal j)ᵀ * datum.toReal j) =
        (∑ j : Fin m, p j • ((datum.B j)ᵀ * datum.B j)).map Rat.cast := by
      ext a b
      simp [BLDatum.toReal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply]
    rw [hm, hgeo.2.2]
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp

/-- **`Ball–Barthe–Lieb` Inequality in Exact Geometric Position (`realGeometricBL_ineq`):**
For every real geometric datum (`IsRealGeometricBL B p`) and positive-definite covariance matrices
`A j : Matrix (Fin (d j)) (Fin (d j)) ℝ`,
`∏ j, (A j).det ^ (p j) ≤ (∑ j, p j • ((B j)ᵀ * A j * B j)).det`, i.e., `BL(B, p) ≤ 1`. -/
theorem realGeometricBL_ineq {n m : Nat} {d : Fin m → Nat}
    {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hgeo : IsRealGeometricBL B p)
    (A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hA : ∀ j : Fin m, (A j).PosDef) :
    ∏ j : Fin m, (A j).det ^ (p j) ≤
      (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := by
  classical
  let EIdx := (j : Fin m) × Fin (d j)
  let lam : EIdx → ℝ := fun e => (hA e.1).isHermitian.eigenvalues e.2
  have hlam_pos : ∀ e : EIdx, 0 < lam e := fun e => (hA e.1).eigenvalues_pos e.2
  let U : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ :=
    fun j => ((hA j).isHermitian.eigenvectorUnitary : Matrix (Fin (d j)) (Fin (d j)) ℝ)
  let uVec : (j : Fin m) → Fin (d j) → (Fin (d j) → ℝ) := fun j r s => U j s r
  let w : EIdx → (Fin n → ℝ) := fun e => (B e.1)ᵀ *ᵥ uVec e.1 e.2
  have hU_ortho : ∀ j : Fin m, (U j)ᵀ * U j = 1 := fun j => by
    have h' : (U j)ᴴ * U j = 1 := Unitary.coe_star_mul_self (hA j).isHermitian.eigenvectorUnitary
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h'
    exact h'
  have hU_ortho' : ∀ j : Fin m, U j * (U j)ᵀ = 1 := fun j => by
    have h' : U j * (U j)ᴴ = 1 := Unitary.coe_mul_star_self (hA j).isHermitian.eigenvectorUnitary
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h'
    exact h'
  have hnorm : ∀ e : EIdx, dotProduct (w e) (w e) = 1 := by
    intro ⟨j, r⟩
    calc dotProduct (w ⟨j, r⟩) (w ⟨j, r⟩)
        = dotProduct ((B j)ᵀ *ᵥ uVec j r) ((B j)ᵀ *ᵥ uVec j r) := rfl
      _ = dotProduct (uVec j r) (B j *ᵥ ((B j)ᵀ *ᵥ uVec j r)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      _ = dotProduct (uVec j r) ((B j * (B j)ᵀ) *ᵥ uVec j r) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct (uVec j r) (uVec j r) := by rw [hgeo.2.1 j, Matrix.one_mulVec]
      _ = ((U j)ᵀ * U j) r r := by
          simp [dotProduct, Matrix.mul_apply, uVec, Matrix.transpose_apply]
      _ = 1 := by rw [hU_ortho j, Matrix.one_apply_eq]
  have hspec : ∀ j : Fin m, A j = ∑ r : Fin (d j), lam ⟨j, r⟩ • vecOuter (uVec j r) := by
    intro j
    have hs := (hA j).isHermitian.spectral_theorem
    have hs' : A j = U j * Matrix.diagonal (fun r => lam ⟨j, r⟩) * (U j)ᵀ := by
      simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_def, RCLike.ofReal_real_eq_id] using hs
    rw [hs']
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuter, Matrix.of_apply, uVec]
    calc ∑ k : Fin (d j), (∑ r : Fin (d j), U j a r * if r = k then lam ⟨j, r⟩ else 0) * U j b k
        = ∑ k : Fin (d j), (U j a k * lam ⟨j, k⟩) * U j b k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ k) h
      _ = ∑ r : Fin (d j), lam ⟨j, r⟩ * (U j a r * U j b r) := by
          refine Finset.sum_congr rfl fun r _ => by ring
  have hterm_mat : ∀ j : Fin m,
      (B j)ᵀ * A j * B j = ∑ r : Fin (d j), lam ⟨j, r⟩ • vecOuter (w ⟨j, r⟩) := by
    intro j
    rw [hspec j, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext a b
    simp only [vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, w, Matrix.mulVec,
      dotProduct, uVec]
    calc ∑ k : Fin (d j), (∑ s : Fin (d j), B j s a * (U j s r * U j k r)) * B j k b
        = ∑ k : Fin (d j), ∑ s : Fin (d j), (B j s a * U j s r) * (B j k b * U j k r) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin (d j), B j s a * U j s r) * (∑ k : Fin (d j), B j k b * U j k r) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
  have hsum_I : ∑ e : EIdx, p e.1 • vecOuter (w e) = 1 := by
    rw [Fintype.sum_sigma]
    rw [← hgeo.2.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← Finset.smul_sum]
    congr 1
    have h1 := hU_ortho' j
    ext a b
    simp only [Matrix.sum_apply, vecOuter, Matrix.of_apply, w, Matrix.mulVec, dotProduct, uVec,
      Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ r : Fin (d j), (∑ s : Fin (d j), B j s a * U j s r) *
            (∑ k : Fin (d j), B j k b * U j k r)
        = ∑ s : Fin (d j), B j s a * ∑ k : Fin (d j), B j k b * (U j * (U j)ᵀ) s k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ s : Fin (d j), B j s a * B j s b := by
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          rw [h1]
          rw [Finset.sum_eq_single s]
          · simp
          · intro k _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ s) h
  have hsum_M : ∑ j : Fin m, p j • ((B j)ᵀ * A j * B j) =
      ∑ e : EIdx, (p e.1 * lam e) • vecOuter (w e) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm_mat j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
  have hmarg := sum_mem_powersetCard_cbCoeff_eq (fun e : EIdx => p e.1) w hsum_I hnorm
  let S₀ := (Finset.univ : Finset EIdx).powersetCard n
  let c : Finset EIdx → ℝ := fun S => cbCoeff (fun e => p e.1) w S
  let z : Finset EIdx → ℝ := fun S => ∏ e ∈ S, lam e
  have hc_nonneg : ∀ S ∈ S₀, 0 ≤ c S := fun S _ =>
    mul_nonneg (Finset.prod_nonneg fun e _ => hgeo.1 e.1) (subsetRowSqDet_nonneg w S)
  have hz_nonneg : ∀ S ∈ S₀, 0 ≤ z S := fun S _ =>
    Finset.prod_nonneg fun e _ => (hlam_pos e).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted S₀ c z hc_nonneg hmarg.1 hz_nonneg
  have hrhs : ∑ S ∈ S₀, c S * z S = (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := by
    rw [hsum_M, det_sum_smul_vecOuter]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [c, z, cbCoeff, Finset.prod_mul_distrib]
    ring
  have hlhs : ∏ S ∈ S₀, z S ^ c S = ∏ j : Fin m, (A j).det ^ (p j) := by
    have hprod_in : ∀ S ∈ S₀, z S ^ c S = ∏ e ∈ S, lam e ^ c S := fun S _ =>
      (Real.finsetProd_rpow S lam (fun e _ => (hlam_pos e).le) (c S)).symm
    rw [Finset.prod_congr rfl hprod_in]
    let f : Finset EIdx → EIdx → ℝ := fun S e => if e ∈ S then lam e ^ c S else 1
    have hrewrite : ∀ S ∈ S₀, (∏ e ∈ S, lam e ^ c S) = ∏ e : EIdx, f S e := by
      intro S _
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e ∈ S) (f S)]
      have h1 : (∏ e ∈ Finset.univ.filter (fun e => e ∈ S), f S e) = ∏ e ∈ S, lam e ^ c S := by
        have hfeq : Finset.univ.filter (fun e => e ∈ S) = S := by ext e; simp
        rw [hfeq]
        refine Finset.prod_congr rfl fun e he => by simp [f, he]
      have h2 : (∏ e ∈ Finset.univ.filter (fun e => e ∉ S), f S e) = 1 :=
        Finset.prod_eq_one fun e he => by simp [f, (Finset.mem_filter.mp he).2]
      rw [h1, h2, mul_one]
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_comm]
    have heach : ∀ e : EIdx, (∏ S ∈ S₀, f S e) = lam e ^ (p e.1) := by
      intro e
      rw [← Finset.prod_filter_mul_prod_filter_not S₀ (fun S => e ∈ S) (fun S => f S e)]
      have hnot : (∏ S ∈ S₀.filter (fun S => e ∉ S), f S e) = 1 :=
        Finset.prod_eq_one fun S hS => by simp [f, (Finset.mem_filter.mp hS).2]
      have hin : (∏ S ∈ S₀.filter (fun S => e ∈ S), f S e) =
          ∏ S ∈ S₀.filter (fun S => e ∈ S), lam e ^ c S :=
        Finset.prod_congr rfl fun S hS => by simp [f, (Finset.mem_filter.mp hS).2]
      rw [hnot, mul_one, hin]
      have hrpow_sum : ∀ (T : Finset (Finset EIdx)),
          (∏ S ∈ T, lam e ^ c S) = lam e ^ (∑ S ∈ T, c S) := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert S T' hST ih =>
            rw [Finset.prod_insert hST, Finset.sum_insert hST, ih, Real.rpow_add (hlam_pos e)]
      rw [hrpow_sum, hmarg.2 e]
    rw [Finset.prod_congr rfl (fun e _ => heach e), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [Real.finsetProd_rpow Finset.univ (fun r => lam ⟨j, r⟩)
      (fun r _ => (hlam_pos ⟨j, r⟩).le) (p j)]
    congr 1
    rw [(hA j).isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rfl
  rwa [← hlhs, ← hrhs]

/-- Extension of `realGeometricBL_ineq` to positive-semidefinite covariance matrices `A_j`. -/
theorem realGeometricBL_ineq_posSemidef {n m : Nat} {d : Fin m → Nat}
    {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hgeo : IsRealGeometricBL B p)
    (A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hA : ∀ j : Fin m, (A j).PosSemidef) :
    ∏ j : Fin m, (A j).det ^ (p j) ≤
      (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := by
  by_cases hsing : ∃ j : Fin m, p j ≠ 0 ∧ (A j).det = 0
  · obtain ⟨j₀, hp0, hdet0⟩ := hsing
    have hlhs : ∏ j : Fin m, (A j).det ^ (p j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hdet0, Real.zero_rpow hp0])
    have hrhs_psd : (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).PosSemidef := by
      refine Matrix.posSemidef_sum Finset.univ fun j _ => ?_
      refine Matrix.PosSemidef.smul ?_ (hgeo.1 j)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA j).conjTranspose_mul_mul_same (B j)
    rw [hlhs]
    exact hrhs_psd.det_nonneg
  · push Not at hsing
    let A' : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ :=
      fun j => if p j = 0 then 1 else A j
    have hA' : ∀ j : Fin m, (A' j).PosDef := by
      intro j
      by_cases hp0 : p j = 0
      · simp only [A', hp0, ↓reduceIte]; exact Matrix.PosDef.one
      · simp only [A', hp0, ↓reduceIte]
        have hpos : 0 < (A j).det := lt_of_le_of_ne (hA j).det_nonneg (Ne.symm (hsing j hp0))
        exact posDef_of_posSemidef_of_det_pos (hA j) hpos
    have hmain := realGeometricBL_ineq hgeo A' hA'
    have hlhs_eq : ∏ j : Fin m, (A' j).det ^ (p j) = ∏ j : Fin m, (A j).det ^ (p j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hp0 : p j = 0
      · simp [hp0]
      · simp [A', hp0]
    have hrhs_eq : ∑ j : Fin m, p j • ((B j)ᵀ * A' j * B j) =
        ∑ j : Fin m, p j • ((B j)ᵀ * A j * B j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hp0 : p j = 0
      · simp [hp0]
      · simp [A', hp0]
    rwa [hlhs_eq, hrhs_eq] at hmain

/-- **Exact Geometric Barthe Reverse Brascamp–Lieb Inequality (`barthe_reverse_bl_of_geometric`):**
For every real geometric datum (`IsRealGeometricBL B p`) and positive-definite covariance matrices
`A j > 0`, dualizing `A j ↦ (A j)⁻¹` gives
`(∑ j, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ ≤ ∏ j, (A j).det ^ (p j)`. -/
theorem barthe_reverse_bl_of_geometric {n m : Nat} {d : Fin m → Nat}
    {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hgeo : IsRealGeometricBL B p)
    (A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hA : ∀ j : Fin m, (A j).PosDef) :
    (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ ≤
      ∏ j : Fin m, (A j).det ^ (p j) := by
  have hAinv : ∀ j : Fin m, ((A j)⁻¹).PosDef := fun j => (hA j).inv
  have hfwd := realGeometricBL_ineq hgeo (fun j => (A j)⁻¹) hAinv
  have hdet_inv : ∀ j : Fin m, ((A j)⁻¹).det ^ (p j) = ((A j).det ^ (p j))⁻¹ := by
    intro j
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Real.inv_rpow (hA j).det_pos.le]
  simp_rw [hdet_inv] at hfwd
  have hlhs_pos : 0 < ∏ j : Fin m, (A j).det ^ (p j) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hA j).det_pos _
  have hprod_inv : (∏ j : Fin m, ((A j).det ^ (p j))⁻¹) =
      (∏ j : Fin m, (A j).det ^ (p j))⁻¹ := by
    rw [Finset.prod_inv_distrib]
  rw [hprod_inv] at hfwd
  have hM_pos : 0 < (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det :=
    lt_of_lt_of_le (inv_pos.mpr hlhs_pos) hfwd
  rw [inv_le_iff_one_le_mul₀ hM_pos]
  calc (1 : ℝ) = (∏ j : Fin m, (A j).det ^ (p j))⁻¹ * (∏ j : Fin m, (A j).det ^ (p j)) :=
        (inv_mul_cancel₀ hlhs_pos.ne').symm
    _ ≤ (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det *
          ∏ j : Fin m, (A j).det ^ (p j) :=
        mul_le_mul_of_nonneg_right hfwd hlhs_pos.le
    _ = (∏ j : Fin m, (A j).det ^ (p j)) *
          (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det :=
        mul_comm _ _

/-- **General Scaled Forward BL Bound (`scaled_geometric_forward_bl`):**
If invertible linear maps `g : GL_n(ℝ)` and `L j : GL_{d_j}(ℝ)` bring `B` into geometric position
`B̃_j := L_j * B_j * g`, then for **every** positive-definite `(A_j)`,
`∏ j, (A j).det ^ (p j) ≤ (g.det ^ 2 * ∏ j, ((L j).det ^ 2) ^ (p j)) * det(∑ j, p_j B_jᵀ A_j B_j)`,
with exact equality at `A_j := (L_j)ᵀ * L_j`. -/
theorem scaled_geometric_forward_bl {n m : Nat} {d : Fin m → Nat}
    {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ} {p : Fin m → ℝ}
    (g : Matrix (Fin n) (Fin n) ℝ) (L : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hg : IsUnit g.det) (hL : ∀ j : Fin m, IsUnit (L j).det)
    (hgeo : IsRealGeometricBL (fun j => L j * B j * g) p) :
    (∀ A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ, (∀ j, (A j).PosDef) →
      ∏ j : Fin m, (A j).det ^ (p j) ≤
        (g.det ^ 2 * ∏ j : Fin m, ((L j).det ^ 2) ^ (p j)) *
          (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det) ∧
    (∏ j : Fin m, ((L j)ᵀ * L j).det ^ (p j) =
      (g.det ^ 2 * ∏ j : Fin m, ((L j).det ^ 2) ^ (p j)) *
        (∑ j : Fin m, p j • ((B j)ᵀ * ((L j)ᵀ * L j) * B j)).det) := by
  let Btilde : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ := fun j => L j * B j * g
  have hunit_L : ∀ j : Fin m, IsUnit (L j) := fun j => (Matrix.isUnit_iff_isUnit_det _).mpr (hL j)
  have hinv_L : ∀ j : Fin m, (L j)ᵀ⁻¹ * (L j)ᵀ = 1 := fun j =>
    Matrix.nonsing_inv_mul _ ((Matrix.det_transpose (L j)).symm ▸ hL j)
  have hinv_L' : ∀ j : Fin m, (L j)ᵀ * (L j)ᵀ⁻¹ = 1 := fun j =>
    Matrix.mul_nonsing_inv _ ((Matrix.det_transpose (L j)).symm ▸ hL j)
  have hinv_r : ∀ j : Fin m, L j * (L j)⁻¹ = 1 := fun j => Matrix.mul_nonsing_inv _ (hL j)
  have hinv_r' : ∀ j : Fin m, (L j)⁻¹ * L j = 1 := fun j => Matrix.nonsing_inv_mul _ (hL j)
  have hgt : IsUnit gᵀ.det := (Matrix.det_transpose g).symm ▸ hg
  have hM_rel : ∀ A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ,
      gᵀ * (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)) * g =
        ∑ j : Fin m, p j • ((Btilde j)ᵀ * (((L j)ᵀ⁻¹) * A j * (L j)⁻¹) * Btilde j) := by
    intro A
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hid1 : (L j)ᵀ * ((L j)ᵀ⁻¹ * (A j * ((L j)⁻¹ * (L j * (B j * g))))) =
        A j * (B j * g) := by
      rw [← Matrix.mul_assoc (L j)ᵀ (L j)ᵀ⁻¹, hinv_L' j, Matrix.one_mul,
        ← Matrix.mul_assoc (L j)⁻¹ (L j) (B j * g), hinv_r' j, Matrix.one_mul]
    simp only [Btilde, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hid1]
  constructor
  · intro A hA
    let Atilde : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ :=
      fun j => (L j)ᵀ⁻¹ * A j * (L j)⁻¹
    have hAtilde : ∀ j : Fin m, (Atilde j).PosDef := by
      intro j
      have hinj : Function.Injective ((L j)⁻¹).mulVec :=
        Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr (hunit_L j))
      have hconj : ((L j)⁻¹)ᴴ * A j * (L j)⁻¹ = Atilde j := by
        simp only [Atilde, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
      rw [← hconj]
      exact (hA j).conjTranspose_mul_mul_same hinj
    have hbl := realGeometricBL_ineq hgeo Atilde hAtilde
    have hdet_A : ∀ j : Fin m, (Atilde j).det ^ (p j) =
        ((L j).det ^ 2) ^ (-p j) * (A j).det ^ (p j) := by
      intro j
      have hdet_eq : (Atilde j).det = ((L j).det ^ 2)⁻¹ * (A j).det := by
        simp only [Atilde, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose,
          Ring.inverse_eq_inv]
        ring
      have hL2_pos : 0 < (L j).det ^ 2 := sq_pos_of_ne_zero (hL j).ne_zero
      rw [hdet_eq, Real.mul_rpow (inv_nonneg.mpr hL2_pos.le) (hA j).det_pos.le,
        Real.inv_rpow hL2_pos.le, Real.rpow_neg hL2_pos.le]
    have hdet_M : (∑ j : Fin m, p j • ((Btilde j)ᵀ * Atilde j * Btilde j)).det =
        g.det ^ 2 * (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := by
      rw [← hM_rel A, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [hdet_M] at hbl
    simp_rw [hdet_A] at hbl
    rw [Finset.prod_mul_distrib] at hbl
    have hLprod_pos : 0 < ∏ j : Fin m, ((L j).det ^ 2) ^ (p j) :=
      Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hL j).ne_zero) _
    have hneg_prod : (∏ j : Fin m, ((L j).det ^ 2) ^ (-p j)) =
        (∏ j : Fin m, ((L j).det ^ 2) ^ (p j))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => Real.rpow_neg (sq_nonneg _) _
    rw [hneg_prod] at hbl
    calc ∏ j : Fin m, (A j).det ^ (p j)
        = (∏ j : Fin m, ((L j).det ^ 2) ^ (p j)) *
            ((∏ j : Fin m, ((L j).det ^ 2) ^ (p j))⁻¹ * ∏ j : Fin m, (A j).det ^ (p j)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hLprod_pos.ne', one_mul]
      _ ≤ (∏ j : Fin m, ((L j).det ^ 2) ^ (p j)) *
            (g.det ^ 2 * (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det) :=
          mul_le_mul_of_nonneg_left hbl hLprod_pos.le
      _ = (g.det ^ 2 * ∏ j : Fin m, ((L j).det ^ 2) ^ (p j)) *
            (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := by ring
  · have hAtilde1 : ∀ j : Fin m, (L j)ᵀ⁻¹ * ((L j)ᵀ * L j) * (L j)⁻¹ = 1 := by
      intro j
      calc (L j)ᵀ⁻¹ * ((L j)ᵀ * L j) * (L j)⁻¹
          = ((L j)ᵀ⁻¹ * (L j)ᵀ) * (L j * (L j)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [hinv_L j, hinv_r j]
        _ = 1 := Matrix.one_mul 1
    have hM1 : ∑ j : Fin m, p j • ((B j)ᵀ * ((L j)ᵀ * L j) * B j) = gᵀ⁻¹ * 1 * g⁻¹ := by
      have hm := hM_rel (fun j => (L j)ᵀ * L j)
      simp_rw [hAtilde1, Matrix.mul_one] at hm
      rw [hgeo.2.2] at hm
      have hgl : gᵀ⁻¹ * (gᵀ * (∑ j : Fin m, p j • ((B j)ᵀ * ((L j)ᵀ * L j) * B j)) * g) * g⁻¹ =
          gᵀ⁻¹ * 1 * g⁻¹ := by rw [hm]
      calc ∑ j : Fin m, p j • ((B j)ᵀ * ((L j)ᵀ * L j) * B j)
          = (gᵀ⁻¹ * gᵀ) * (∑ j : Fin m, p j • ((B j)ᵀ * ((L j)ᵀ * L j) * B j)) * (g * g⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hgt, Matrix.mul_nonsing_inv _ hg,
              Matrix.one_mul, Matrix.mul_one]
        _ = gᵀ⁻¹ * 1 * g⁻¹ := by simpa only [Matrix.mul_assoc] using hgl
    have hdet_eq : ∀ j : Fin m, ((L j)ᵀ * L j).det = (L j).det ^ 2 := fun j => by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    simp_rw [hdet_eq]
    simp only [hM1, Matrix.det_mul, Matrix.det_one, Matrix.det_nonsing_inv,
      Matrix.det_transpose, Ring.inverse_eq_inv]
    have hg0 : g.det ≠ 0 := hg.ne_zero
    have hginv : g.det ^ 2 * (g.det⁻¹ * 1 * g.det⁻¹) = 1 := by
      calc g.det ^ 2 * (g.det⁻¹ * 1 * g.det⁻¹)
          = (g.det * g.det⁻¹) * (g.det * g.det⁻¹) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hg0]
        _ = 1 := one_mul 1
    calc ∏ j : Fin m, ((L j).det ^ 2) ^ p j
        = (∏ j : Fin m, ((L j).det ^ 2) ^ p j) * 1 := (mul_one _).symm
      _ = (∏ j : Fin m, ((L j).det ^ 2) ^ p j) * (g.det ^ 2 * (g.det⁻¹ * 1 * g.det⁻¹)) := by
          rw [hginv]
      _ = (g.det ^ 2 * ∏ j : Fin m, ((L j).det ^ 2) ^ p j) * (g.det⁻¹ * 1 * g.det⁻¹) := by
          ring

/-- **General Scaled Barthe Reverse BL Bound (`scaled_geometric_reverse_bl`):**
Under geometric scaling `L_j B_j g`, for all `A_j > 0`,
`(g.det ^ 2 * ∏ j, ((L j).det ^ 2) ^ (p j))⁻¹ * (∑ j, p_j B_jᵀ A_j⁻¹ B_j).det⁻¹ ≤ ∏ j, (A j).det ^ (p j)`. -/
theorem scaled_geometric_reverse_bl {n m : Nat} {d : Fin m → Nat}
    {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ} {p : Fin m → ℝ}
    (g : Matrix (Fin n) (Fin n) ℝ) (L : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hg : IsUnit g.det) (hL : ∀ j : Fin m, IsUnit (L j).det)
    (hgeo : IsRealGeometricBL (fun j => L j * B j * g) p)
    (A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hA : ∀ j : Fin m, (A j).PosDef) :
    (g.det ^ 2 * ∏ j : Fin m, ((L j).det ^ 2) ^ (p j))⁻¹ *
        (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ ≤
      ∏ j : Fin m, (A j).det ^ (p j) := by
  have hfwd := (scaled_geometric_forward_bl g L hg hL hgeo).1 (fun j => (A j)⁻¹)
    (fun j => (hA j).inv)
  let C : ℝ := g.det ^ 2 * ∏ j : Fin m, ((L j).det ^ 2) ^ (p j)
  have hC_pos : 0 < C := mul_pos (sq_pos_of_ne_zero hg.ne_zero)
    (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hL j).ne_zero) _)
  have hdet_inv : (∏ j : Fin m, ((A j)⁻¹).det ^ (p j)) = (∏ j : Fin m, (A j).det ^ (p j))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.inv_rpow (hA j).det_pos.le]
  rw [hdet_inv] at hfwd
  have hlhs_pos : 0 < ∏ j : Fin m, (A j).det ^ (p j) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hA j).det_pos _
  have hM_pos : 0 < (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det := by
    have hprod_pos : 0 < C * (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det :=
      lt_of_lt_of_le (inv_pos.mpr hlhs_pos) hfwd
    exact (mul_pos_iff_of_pos_left hC_pos).mp hprod_pos
  have hcm := mul_pos hC_pos hM_pos
  rw [← mul_inv, inv_le_iff_one_le_mul₀ hcm]
  calc (1 : ℝ) = (∏ j : Fin m, (A j).det ^ (p j))⁻¹ * (∏ j : Fin m, (A j).det ^ (p j)) :=
        (inv_mul_cancel₀ hlhs_pos.ne').symm
    _ ≤ (C * (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det) *
          ∏ j : Fin m, (A j).det ^ (p j) :=
        mul_le_mul_of_nonneg_right hfwd hlhs_pos.le
    _ = (∏ j : Fin m, (A j).det ^ (p j)) *
          (C * (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det) :=
        mul_comm _ _

/-- **`(1 + ε)` Forward and Reverse BL Approximation (`approxGeometricScaling_bl_approx`):**
If `C_exact = g*² ∏ L*^{2p}` is the geometric scaling constant (`IsRealGeometricBL (L* B g*) p`) and
an approximate scaling `(g, L)` satisfies determinant ratio bounds `1 / (1 + ε) ≤ C / C_exact ≤ 1 + ε`
(`0 ≤ ε`), then `C` approximates BOTH the forward BL upper bound and Barthe reverse BL dual within
the multiplicative factor `(1 + ε)`. -/
theorem approxGeometricScaling_bl_approx {n m : Nat} {d : Fin m → Nat}
    {B : (j : Fin m) → Matrix (Fin (d j)) (Fin n) ℝ} {p : Fin m → ℝ}
    (gStar gApprox : Matrix (Fin n) (Fin n) ℝ)
    (LStar LApprox : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hgS : IsUnit gStar.det) (hLS : ∀ j : Fin m, IsUnit (LStar j).det)
    (hgeo : IsRealGeometricBL (fun j => LStar j * B j * gStar) p)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlow : (1 + ε)⁻¹ * (gStar.det ^ 2 * ∏ j : Fin m, ((LStar j).det ^ 2) ^ (p j)) ≤
      (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)))
    (_hhigh : (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)) ≤
      (1 + ε) * (gStar.det ^ 2 * ∏ j : Fin m, ((LStar j).det ^ 2) ^ (p j))) :
    (∀ A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ, (∀ j, (A j).PosDef) →
      ∏ j : Fin m, (A j).det ^ (p j) ≤
        (1 + ε) * (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)) *
          (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det) ∧
    (∀ A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℝ, (∀ j, (A j).PosDef) →
      (1 + ε)⁻¹ * (gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j))⁻¹ *
          (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ ≤
        ∏ j : Fin m, (A j).det ^ (p j)) := by
  let CS := gStar.det ^ 2 * ∏ j : Fin m, ((LStar j).det ^ 2) ^ (p j)
  let CA := gApprox.det ^ 2 * ∏ j : Fin m, ((LApprox j).det ^ 2) ^ (p j)
  have h1p : (0 : ℝ) < 1 + ε := by linarith
  have hCS_pos : 0 < CS := mul_pos (sq_pos_of_ne_zero hgS.ne_zero)
    (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hLS j).ne_zero) _)
  have hCA_pos : 0 < CA := lt_of_lt_of_le (mul_pos (inv_pos.mpr h1p) hCS_pos) hlow
  constructor
  · intro A hA
    have hfwd := (scaled_geometric_forward_bl gStar LStar hgS hLS hgeo).1 A hA
    have hM_nonneg : 0 ≤ (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := by
      refine Matrix.PosSemidef.det_nonneg ?_
      refine Matrix.posSemidef_sum Finset.univ fun j _ =>
        Matrix.PosSemidef.smul (by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hA j).posSemidef.conjTranspose_mul_mul_same (B j)) (hgeo.1 j)
    have hCS_le : CS ≤ (1 + ε) * CA := by
      have hm := mul_le_mul_of_nonneg_left hlow h1p.le
      change (1 + ε) * ((1 + ε)⁻¹ * CS) ≤ (1 + ε) * CA at hm
      rwa [← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul] at hm
    calc ∏ j : Fin m, (A j).det ^ (p j)
        ≤ CS * (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det := hfwd
      _ ≤ ((1 + ε) * CA) * (∑ j : Fin m, p j • ((B j)ᵀ * A j * B j)).det :=
          mul_le_mul_of_nonneg_right hCS_le hM_nonneg
  · intro A hA
    have hrev := scaled_geometric_reverse_bl gStar LStar hgS hLS hgeo A hA
    have hCA_inv : (1 + ε)⁻¹ * CA⁻¹ ≤ CS⁻¹ := by
      have h1 : CS ≤ (1 + ε) * CA := by
        have hm := mul_le_mul_of_nonneg_left hlow h1p.le
        change (1 + ε) * ((1 + ε)⁻¹ * CS) ≤ (1 + ε) * CA at hm
        rwa [← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul] at hm
      calc (1 + ε)⁻¹ * CA⁻¹ = ((1 + ε) * CA)⁻¹ := (mul_inv _ _).symm
        _ ≤ CS⁻¹ := by
            rw [inv_le_inv₀ (mul_pos h1p hCA_pos) hCS_pos]
            exact h1
    have hM_psd : (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun j _ =>
        Matrix.PosSemidef.smul (by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hA j).inv.posSemidef.conjTranspose_mul_mul_same (B j)) (hgeo.1 j)
    have hMinv_nonneg : 0 ≤ (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ :=
      inv_nonneg.mpr hM_psd.det_nonneg
    calc (1 + ε)⁻¹ * CA⁻¹ * (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹
        ≤ CS⁻¹ * (∑ j : Fin m, p j • ((B j)ᵀ * (A j)⁻¹ * B j)).det⁻¹ :=
          mul_le_mul_of_nonneg_right hCA_inv hMinv_nonneg
      _ ≤ ∏ j : Fin m, (A j).det ^ (p j) := hrev

/-! ## Section 4: Weak Separation Oracle and Concrete Non-Axis Diagonal Subspace Trap `B'` -/

/-- A separating hyperplane `(a, b)` for `InBLPolytope datum` against candidate `p`:
every feasible weight `q ∈ P_B` satisfies `b ≤ ∑ j, a j * q j`, whereas `p` strictly violates it
(`∑ j, a j * p j < b`). -/
structure BLSeparationCertificate {n m : Nat} {d : Fin m → Nat}
    (datum : BLDatum n m d) (p : Fin m → ℚ) where
  -- Normal vector `a : Fin m → ℚ` of the separating halfspace.
  normal : Fin m → ℚ
  -- Threshold `b : ℚ`.
  rhs : ℚ
  -- Every weight `q ∈ P_B` satisfies `rhs ≤ ∑ j, normal j * q j`.
  valid_on_polytope : ∀ q : Fin m → ℚ, InBLPolytope datum q → rhs ≤ ∑ j : Fin m, normal j * q j
  -- Candidate `p` strictly violates the halfspace with positive margin `0 < rhs - ∑ j, normal j * p j`.
  strictly_violated : ∑ j : Fin m, normal j * p j < rhs

/-- **Weak Separation Oracle Dichotomy (`exists_weak_separation_of_not_inBLPolytope`):**
For any rational `BLDatum` and ambient weight `IsBLWeight d p`, either `InBLPolytope datum p`
holds, **or** there exists an explicit subspace-induced hyperplane `BLSeparationCertificate datum p`
strictly separating `p` from the entire Brascamp–Lieb polytope `P_B`. -/
theorem exists_weak_separation_of_not_inBLPolytope {n m : Nat} {d : Fin m → Nat}
    {datum : BLDatum n m d} {p : Fin m → ℚ} (hwt : IsBLWeight (n := n) d p)
    (hnot : ¬ InBLPolytope datum p) :
    Nonempty (BLSeparationCertificate datum p) := by
  have hex : ∃ V : Submodule ℚ (Fin n → ℚ),
      ∑ j : Fin m, p j * (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ) <
        (Module.finrank ℚ V : ℚ) := by
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hwt, hnone⟩
  obtain ⟨V, hV⟩ := hex
  refine ⟨{ normal := fun j => (Module.finrank ℚ (Submodule.map (datum.B j).mulVecLin V) : ℚ)
            rhs := (Module.finrank ℚ V : ℚ)
            valid_on_polytope := fun q hq => by
              have hqV := hq.2 V
              refine hqV.trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
            strictly_violated := by
              refine lt_of_eq_of_lt ?_ hV
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _ }⟩

/-- The shared `2 × 3` matrix `B'_j = [[1, -1, 0], [0, 1, -1]]` for the `GGOW '18` non-axis trap. -/
def trapMat : Matrix (Fin 2) (Fin 3) ℚ :=
  !![1, -1, 0; 0, 1, -1]

/-- **`GGOW '18` Non-Axis Diagonal Subspace Trap `BLDatum` (`blDiagTrapDatum`):**
`n = 3, m = 3, d_j = 2` with all three linear maps equal to `trapMat`. -/
def blDiagTrapDatum : BLDatum 3 3 (fun _ => 2) where
  B := fun _ => trapMat

/-- Uniform weight vector `p_trap = (1/2, 1/2, 1/2)` satisfying `∑ p_j d_j = 3/2 * 2 = 3`. -/
def blDiagTrapWeight : Fin 3 → ℚ :=
  fun _ => 1 / 2

/-- Coordinate subspace `span { e_i | i ∈ S } ≤ ℚ^3` generated by standard basis vectors in `S`. -/
def coordSubspace (S : Finset (Fin 3)) : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ (Set.image (fun i : Fin 3 => Pi.single i (1 : ℚ)) (S : Set (Fin 3)))

private theorem trapMat_mulVec_basis0 :
    trapMat.mulVec (Pi.single 0 (1 : ℚ)) = ![(1 : ℚ), 0] := by
  ext i; fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, trapMat]; try norm_num)

private theorem trapMat_mulVec_basis1 :
    trapMat.mulVec (Pi.single 1 (1 : ℚ)) = ![(-1 : ℚ), 1] := by
  ext i; fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, trapMat]; try norm_num)

private theorem trapMat_mulVec_basis2 :
    trapMat.mulVec (Pi.single 2 (1 : ℚ)) = ![(0 : ℚ), -1] := by
  ext i; fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, trapMat]; try norm_num)

private theorem finrank_coordSubspace_eq (S : Finset (Fin 3)) :
    Module.finrank ℚ (coordSubspace S) = S.card := by
  have hli : LinearIndependent ℚ (fun x : ↥S => (Pi.single x.1 (1 : ℚ) : Fin 3 → ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hcomp := congrFun hg x.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp
    rw [Finset.sum_eq_single x] at hcomp
    · simpa using hcomp
    · intro y _ hne
      have hne1 : y.1 ≠ x.1 := fun h => hne (Subtype.ext h)
      simp [hne1]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hrange : Set.range (fun x : ↥S => (Pi.single x.1 (1 : ℚ) : Fin 3 → ℚ)) =
      Set.image (fun i : Fin 3 => Pi.single i (1 : ℚ)) (S : Set (Fin 3)) := by
    ext v; simp
  rw [coordSubspace, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]

private theorem trapMat_coord_image_ge_min (S : Finset (Fin 3)) :
    min S.card 2 ≤ Module.finrank ℚ (Submodule.map trapMat.mulVecLin (coordSubspace S)) := by
  have hmem_img : ∀ i ∈ S, trapMat.mulVec (Pi.single i (1 : ℚ)) ∈
      Submodule.map trapMat.mulVecLin (coordSubspace S) := fun i hi =>
    ⟨Pi.single i 1, Submodule.subset_span ⟨i, hi, rfl⟩, rfl⟩
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hgt1
  · have : S.card = 0 := by omega
    simp [this]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hne : trapMat.mulVec (Pi.single i (1 : ℚ)) ≠ 0 := by
      fin_cases i <;> intro h0
      · have h0' : trapMat.mulVec (Pi.single (0 : Fin 3) 1) 0 = 0 := congrFun h0 0
        rw [trapMat_mulVec_basis0] at h0'; norm_num at h0'
      · have h0' : trapMat.mulVec (Pi.single (1 : Fin 3) 1) 0 = 0 := congrFun h0 0
        rw [trapMat_mulVec_basis1] at h0'; norm_num at h0'
      · have h0' : trapMat.mulVec (Pi.single (2 : Fin 3) 1) 1 = 0 := congrFun h0 1
        rw [trapMat_mulVec_basis2] at h0'; norm_num at h0'
    have hpos : 0 < Module.finrank ℚ
        (Submodule.map trapMat.mulVecLin (coordSubspace {i})) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_, hmem_img i (Finset.mem_singleton_self i)⟩, by simpa using hne⟩
    have hge1 : 1 ≤ Module.finrank ℚ
        (Submodule.map trapMat.mulVecLin (coordSubspace {i})) := hpos
    simp only [Finset.card_singleton]
    exact le_trans (min_le_left _ _) hge1
  · have h2 : 2 ≤ S.card := hgt1
    have hex_pair : ∃ a b : Fin 3, a ∈ S ∧ b ∈ S ∧ a < b := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨b, a, hb, ha, hlt⟩
      · exact ⟨a, b, ha, hb, hlt⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hex_pair
    let W := Submodule.map trapMat.mulVecLin (coordSubspace S)
    let f : Fin 2 → W := fun k =>
      if k = 0 then ⟨trapMat.mulVec (Pi.single a 1), hmem_img a ha⟩
      else ⟨trapMat.mulVec (Pi.single b 1), hmem_img b hb⟩
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 * trapMat.mulVec (Pi.single a 1) 0 +
          g 1 * trapMat.mulVec (Pi.single b 1) 0 = 0 := by
        have hcomp := congrArg (fun z : W => z.1 0) hg
        simpa [Fin.sum_univ_two, f] using hcomp
      have h1 : g 0 * trapMat.mulVec (Pi.single a 1) 1 +
          g 1 * trapMat.mulVec (Pi.single b 1) 1 = 0 := by
        have hcomp := congrArg (fun z : W => z.1 1) hg
        simpa [Fin.sum_univ_two, f] using hcomp
      have hzero : g 0 = 0 ∧ g 1 = 0 := by
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · change g 0 * trapMat.mulVec (Pi.single 0 1) 0 + g 1 * trapMat.mulVec (Pi.single 1 1) 0 = 0 at h0
          change g 0 * trapMat.mulVec (Pi.single 0 1) 1 + g 1 * trapMat.mulVec (Pi.single 1 1) 1 = 0 at h1
          rw [trapMat_mulVec_basis0, trapMat_mulVec_basis1] at h0 h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          exact ⟨by linarith, by linarith⟩
        · change g 0 * trapMat.mulVec (Pi.single 0 1) 0 + g 1 * trapMat.mulVec (Pi.single 2 1) 0 = 0 at h0
          change g 0 * trapMat.mulVec (Pi.single 0 1) 1 + g 1 * trapMat.mulVec (Pi.single 2 1) 1 = 0 at h1
          rw [trapMat_mulVec_basis0, trapMat_mulVec_basis2] at h0 h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          exact ⟨by linarith, by linarith⟩
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · change g 0 * trapMat.mulVec (Pi.single 1 1) 0 + g 1 * trapMat.mulVec (Pi.single 2 1) 0 = 0 at h0
          change g 0 * trapMat.mulVec (Pi.single 1 1) 1 + g 1 * trapMat.mulVec (Pi.single 2 1) 1 = 0 at h1
          rw [trapMat_mulVec_basis1, trapMat_mulVec_basis2] at h0 h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          exact ⟨by linarith, by linarith⟩
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
      intro k; fin_cases k <;> simp [hzero.1, hzero.2]
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    exact le_trans (min_le_right _ _) hle

/-- **Concrete Non-Axis Diagonal Subspace Trap (`bl_diag_trap_witness`):**
For `blDiagTrapDatum` (`n = 3, m = 3, d_j = 2, B'_j = [[1,-1,0],[0,1,-1]]`) and
`blDiagTrapWeight = (1/2, 1/2, 1/2)`:
1. `IsBLWeight (fun _ => 2) blDiagTrapWeight` holds (`∑ p_j d_j = 3`).
2. Every coordinate subspace `coordSubspace S` (`S : Finset (Fin 3)`, all `7` nonempty
   coordinate-basis subspaces as well as `∅`) satisfies `dim(V) ≤ ∑ p_j dim(B'_j V)`.
3. The 1D diagonal subspace `V_diag = span(![1, 1, 1])` has `dim = 1` and lies in `ker(B'_j)` for
   all `j` (`dim(B'_j V_diag) = 0`), producing an explicit `BLSeparationCertificate` and proving
   `¬ InBLPolytope blDiagTrapDatum blDiagTrapWeight`. -/
theorem bl_diag_trap_witness :
    IsBLWeight (n := 3) (fun _ => 2) blDiagTrapWeight ∧
    (∀ S : Finset (Fin 3),
      (Module.finrank ℚ (coordSubspace S) : ℚ) ≤
        ∑ j : Fin 3, blDiagTrapWeight j *
          (Module.finrank ℚ (Submodule.map (blDiagTrapDatum.B j).mulVecLin (coordSubspace S)) : ℚ)) ∧
    ¬ InBLPolytope blDiagTrapDatum blDiagTrapWeight ∧
    ∃ cert : BLSeparationCertificate blDiagTrapDatum blDiagTrapWeight,
      cert.rhs - ∑ j : Fin 3, cert.normal j * blDiagTrapWeight j = 1 := by
  have hwt : IsBLWeight (n := 3) (fun _ => 2) blDiagTrapWeight := by
    refine ⟨fun j => by norm_num [blDiagTrapWeight], ?_⟩
    simp [blDiagTrapWeight]
  have hcoord : ∀ S : Finset (Fin 3),
      (Module.finrank ℚ (coordSubspace S) : ℚ) ≤
        ∑ j : Fin 3, blDiagTrapWeight j *
          (Module.finrank ℚ (Submodule.map (blDiagTrapDatum.B j).mulVecLin (coordSubspace S)) : ℚ) := by
    intro S
    rw [finrank_coordSubspace_eq S]
    have hge := trapMat_coord_image_ge_min S
    have hcard_le : S.card ≤ 3 := by
      have := Finset.card_le_univ S
      simpa using this
    have hlin_nat : 2 * S.card ≤
        3 * Module.finrank ℚ (Submodule.map trapMat.mulVecLin (coordSubspace S)) := by
      omega
    have hlin_q : (2 : ℚ) * (S.card : ℚ) ≤
        (3 : ℚ) * (Module.finrank ℚ (Submodule.map trapMat.mulVecLin (coordSubspace S)) : ℚ) := by
      exact_mod_cast hlin_nat
    have hfin : ∀ j : Fin 3,
        Module.finrank ℚ (Submodule.map (blDiagTrapDatum.B j).mulVecLin (coordSubspace S)) =
          Module.finrank ℚ (Submodule.map trapMat.mulVecLin (coordSubspace S)) := fun _ => rfl
    have hrhs : (∑ j : Fin 3, blDiagTrapWeight j *
          (Module.finrank ℚ (Submodule.map (blDiagTrapDatum.B j).mulVecLin (coordSubspace S)) : ℚ)) =
        (3 / 2 : ℚ) * (Module.finrank ℚ (Submodule.map trapMat.mulVecLin (coordSubspace S)) : ℚ) := by
      simp only [blDiagTrapWeight, hfin, Fin.sum_univ_three]
      ring
    rw [hrhs]
    linarith
  let vDiag : Fin 3 → ℚ := ![1, 1, 1]
  let Vdiag : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ ({vDiag} : Set (Fin 3 → ℚ))
  have hvDiag_nz : vDiag ≠ 0 := by decide
  have hdim_diag : Module.finrank ℚ Vdiag = 1 := finrank_span_singleton hvDiag_nz
  have htrap_ker : trapMat.mulVec vDiag = 0 := by
    ext i; fin_cases i <;> (simp [vDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_three, trapMat]; try norm_num)
  have himg_bot : ∀ j : Fin 3, Submodule.map (blDiagTrapDatum.B j).mulVecLin Vdiag = ⊥ := by
    intro j
    rw [Submodule.eq_bot_iff]
    rintro y ⟨x, hx, rfl⟩
    change x ∈ Submodule.span ℚ ({vDiag} : Set (Fin 3 → ℚ)) at hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp [blDiagTrapDatum, htrap_ker]
  have hsum0 : ∀ q : Fin 3 → ℚ,
      (∑ j : Fin 3, q j *
        (Module.finrank ℚ (Submodule.map (blDiagTrapDatum.B j).mulVecLin Vdiag) : ℚ)) = 0 :=
    fun q => Finset.sum_eq_zero fun j _ => by
      rw [himg_bot j, finrank_bot, Nat.cast_zero, mul_zero]
  have hnot_in : ¬ InBLPolytope blDiagTrapDatum blDiagTrapWeight := by
    intro hmem
    have hV := hmem.2 Vdiag
    rw [hdim_diag, hsum0 blDiagTrapWeight, Nat.cast_one] at hV
    linarith
  let cert : BLSeparationCertificate blDiagTrapDatum blDiagTrapWeight :=
    { normal := fun _ => 0
      rhs := 1
      valid_on_polytope := fun q hq => by
        have hV := hq.2 Vdiag
        rw [hdim_diag, hsum0 q, Nat.cast_one] at hV
        linarith
      strictly_violated := by simp }
  refine ⟨hwt, hcoord, hnot_in, cert, ?_⟩
  simp [cert]

end PNP.BrascampLiebPolytopeOperatorScalingCore

