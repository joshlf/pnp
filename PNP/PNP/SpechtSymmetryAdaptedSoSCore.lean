/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SymmetryRuleResolutionCore
import PNP.SumOfSquaresCoreAndDuality
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Representation-Theoretic Symmetry Reduction, Specht Modules, and Equivariant `SoS` Stabilization

This module develops finite-group symmetry reduction, Wedderburn block-diagonalization, Schur
multiplicity compression, Young/Specht combinatorics, and `S_n`-equivariant Sum-of-Squares (`SoS`)
stabilization over `PNP.SumOfSquaresCoreAndDuality` and `PNP.SymmetryRuleResolutionCore`:

1. **Reynolds Averaging & `SoS` Symmetrization (Gatermann–Parrilo '04):**
   - Defines `LinearRep G F V`, the finite-group Reynolds operator `reynoldsOp`, equivariance,
     idempotence, and fixed-point characterization whenever `(|G| : F) ≠ 0`.
   - Defines rational positive semidefinite matrices `PSDMatrix`, orthogonal matrix Reynolds
     averaging `reynoldsMatrixAvg` preserving symmetry, PSDness, and `G`-commutation.
   - Defines the variable-permutation action `Equiv.Perm (Fin n)` on `Monomial n` (`actMono`),
     `QMLPoly n` (`actQMLPoly`), `SoSProof`, and `SoSPseudoExpectation D cnf` (`symmetrizeSoSPseudo`),
     together with `varPermToSigned : Equiv.Perm (Fin n) → SignedPerm n`.
2. **Schur's Lemma & Wedderburn Block-Diagonalization (Riener–Theobald–Andrén–Lasserre '13):**
   - Proves Schur's lemma (`schur_lemma_ker_or_bijective` and eigenvalue scalar reduction
     `schur_lemma_scalar_of_eigenvalue`) for irreducible `G`-modules.
   - Proves orthogonal idempotent block-diagonalization `wedderburn_block_diagonalize_psd`
     (`PSDMatrix M ↔ ∀ k, PSDMatrix (P k * M * P k)`) and Schur multiplicity collapse
     `schur_multiplicity_kron_psd_iff` (`A ⊗ I_d` PSD iff `A` PSD).
   - Gives an explicit `S_3` degree-`1` Gram matrix diagonalization `M(a, b) = (a-b) I_3 + b J_3`
     into `[3]` (`a + 2b`) and `[2, 1]` (`a - b`), with choice-free `decide` witnesses.
3. **Young Partitions, Hook-Length Specht Dimensions, and `RSST '18` Stabilization:**
   - Defines computable `YoungPartition n`, `partitionsOf n`, Young diagram `cells`, `hookLengthAt`,
     and Frame–Robinson–Thrall hook-length dimension `spechtDim`.
   - Proves `rsst_tail_stabilization_bijection` (bijection between partitions of `n` with
     `n - λ₁ ≤ t` and `⋃_{k ≤ t} Partitions(k)` for `n ≥ 2 * t`, giving degree-`2d` stabilization
     at `n ≥ 4 * d`) and `rsst_small_n_collision_of_le_two_d` (`n ≤ 2 * d` collision contrast).
   - Verifies `S_3` (`[1, 2, 1]`, sum of squares `6 = 3!`), `S_4` (`[1, 3, 2, 3, 1]`, sum of
     squares `24 = 4!`), and `n = 4` vs `n = 8` degree-`2` stabilization counts (`5` vs `12`) via
     choice-free `decide`.

## References

- Karin Gatermann and Pablo A. Parrilo (2004), *Symmetry groups, semidefinite programs, and sums
  of squares*, J. Pure Appl. Algebra 192(1–3), 95–128 (`doi:10.1016/j.jpaa.2003.12.011`,
  `arXiv:math/0211450`).
- Cordian Riener, Thorsten Theobald, Lina Jansson Andrén, and Jean B. Lasserre (2013),
  *Exploiting symmetries in SDP-relaxations for polynomial optimization*, Math. Oper. Res. 38(1),
  122–141 (`doi:10.1287/moor.1120.0558`, `arXiv:1103.0486`).
- Annie Raymond, James Saunderson, Mohit Singh, and Rekha R. Thomas (2018), *Symmetric sums of
  squares over `k`-subset hypercubes*, Math. Program. 167(2), 315–354
  (`doi:10.1007/s10107-017-1127-6`, `arXiv:1606.05639`).
- **Scope note:** Symmetry breaking via VeriPB lex-leader dominance constraints is already treated
  externally in `cslib-frontier` (`PseudoBoolean/Symmetry.lean`) and omitted here; this module
  covers representation-theoretic symmetry adaptation for `SoS` and SDPs.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SpechtSymmetryAdaptedSoSCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore
open PNP.SymmetryRule
open PNP.SumOfSquaresCoreAndDuality
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open scoped BigOperators Matrix Kronecker

/-! ## Section 1: Finite-Group Linear Representations & Reynolds Averaging (GP '04) -/

/-- A linear representation of group `G` on an `F`-vector space `V`. -/
structure LinearRep (G F V : Type*) [Group G] [Field F] [AddCommGroup V] [Module F V] where
  -- Group action sending `g ∈ G` to an `F`-linear endomorphism of `V`.
  act : G → (V →ₗ[F] V)
  -- Identity group element acts trivially.
  act_one : act 1 = LinearMap.id
  -- Multiplication in `G` corresponds to composition of linear maps.
  act_mul : ∀ g h : G, act (g * h) = (act g).comp (act h)

/-- Pointwise evaluation of `ρ.act (g * h)` equals `ρ.act g (ρ.act h v)`. -/
@[simp] theorem LinearRep.act_mul_apply {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (g h : G) (v : V) :
    ρ.act (g * h) v = ρ.act g (ρ.act h v) := by
  rw [ρ.act_mul g h]
  rfl

/-- Pointwise evaluation of `ρ.act 1` equals `v`. -/
@[simp] theorem LinearRep.act_one_apply {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (v : V) : ρ.act 1 v = v := by
  rw [ρ.act_one]
  rfl

/-- Inverse action cancels forward action: `ρ.act g⁻¹ (ρ.act g v) = v`. -/
@[simp] theorem LinearRep.act_inv_act {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (g : G) (v : V) :
    ρ.act g⁻¹ (ρ.act g v) = v := by
  rw [← ρ.act_mul_apply, inv_mul_cancel, ρ.act_one_apply]

/-- Forward action cancels inverse action: `ρ.act g (ρ.act g⁻¹ v) = v`. -/
@[simp] theorem LinearRep.act_act_inv {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (g : G) (v : V) :
    ρ.act g (ρ.act g⁻¹ v) = v := by
  rw [← ρ.act_mul_apply, mul_inv_cancel, ρ.act_one_apply]

/-- Every element `g ∈ G` acts bijectively on `V`. -/
theorem LinearRep.act_bijective {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (g : G) : Function.Bijective (ρ.act g) := by
  refine ⟨fun u v h => ?_, fun v => ⟨ρ.act g⁻¹ v, ρ.act_act_inv g v⟩⟩
  calc
    u = ρ.act g⁻¹ (ρ.act g u) := (ρ.act_inv_act g u).symm
    _ = ρ.act g⁻¹ (ρ.act g v) := by rw [h]
    _ = v := ρ.act_inv_act g v

/-- Finite-group Reynolds averaging operator `R(v) = (1/|G|) ∑_{g ∈ G} ρ(g) v` over any field `F`
in which `|G| ≠ 0`. -/
def reynoldsOp {G F V : Type*} [Group G] [Fintype G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : LinearRep G F V) : V →ₗ[F] V :=
  ((Fintype.card G : F)⁻¹) • ∑ g : G, ρ.act g

/-- Evaluation formula for `reynoldsOp ρ v`. -/
theorem reynoldsOp_apply {G F V : Type*} [Group G] [Fintype G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (v : V) :
    reynoldsOp ρ v = ((Fintype.card G : F)⁻¹) • ∑ g : G, ρ.act g v := by
  simp [reynoldsOp]

/-- Left equivariance: every output of `reynoldsOp` is `G`-invariant (`ρ(h)(R v) = R v`). -/
theorem reynoldsOp_invariant {G F V : Type*} [Group G] [Fintype G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (h : G) (v : V) :
    ρ.act h (reynoldsOp ρ v) = reynoldsOp ρ v := by
  rw [reynoldsOp_apply, map_smul, map_sum]
  congr 1
  have hswap : (∑ g : G, ρ.act h (ρ.act g v)) = ∑ g : G, ρ.act (h * g) v := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ρ.act_mul_apply]
  rw [hswap]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl

/-- Right invariance: pre-composing by `ρ(h)` leaves `reynoldsOp` unchanged (`R(ρ(h) v) = R v`). -/
theorem reynoldsOp_comp_act {G F V : Type*} [Group G] [Fintype G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (h : G) (v : V) :
    reynoldsOp ρ (ρ.act h v) = reynoldsOp ρ v := by
  rw [reynoldsOp_apply, reynoldsOp_apply]
  congr 1
  have hswap : (∑ g : G, ρ.act g (ρ.act h v)) = ∑ g : G, ρ.act (g * h) v := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ρ.act_mul_apply]
  rw [hswap]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

/-- Whenever `(|G| : F) ≠ 0`, `reynoldsOp ρ` fixes every `G`-invariant vector. -/
theorem reynoldsOp_eq_self_of_invariant {G F V : Type*} [Group G] [Fintype G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : LinearRep G F V) (hnz : (Fintype.card G : F) ≠ 0)
    {v : V} (hinv : ∀ g : G, ρ.act g v = v) : reynoldsOp ρ v = v := by
  rw [reynoldsOp_apply]
  have hsum : (∑ g : G, ρ.act g v) = (Fintype.card G : F) • v := by
    calc
      (∑ g : G, ρ.act g v) = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hinv g
      _ = Fintype.card G • v := by simp
      _ = (Fintype.card G : F) • v := by rw [← Nat.cast_smul_eq_nsmul F (Fintype.card G) v]
  rw [hsum, smul_smul, inv_mul_cancel₀ hnz, one_smul]

/-- Idempotence of the Reynolds operator `R(R v) = R v` whenever `(|G| : F) ≠ 0`. -/
theorem reynoldsOp_idemp {G F V : Type*} [Group G] [Fintype G] [Field F] [AddCommGroup V]
    [Module F V] (ρ : LinearRep G F V) (hnz : (Fintype.card G : F) ≠ 0) (v : V) :
    reynoldsOp ρ (reynoldsOp ρ v) = reynoldsOp ρ v :=
  reynoldsOp_eq_self_of_invariant ρ hnz fun g => reynoldsOp_invariant ρ g v

/-- Exact characterization of the invariant subspace `V^G` as the image of `reynoldsOp`. -/
theorem isInvariant_iff_mem_range_reynolds {G F V : Type*} [Group G] [Fintype G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : LinearRep G F V) (hnz : (Fintype.card G : F) ≠ 0)
    (v : V) : (∀ g : G, ρ.act g v = v) ↔ ∃ w : V, reynoldsOp ρ w = v := by
  constructor
  · intro hinv
    exact ⟨v, reynoldsOp_eq_self_of_invariant ρ hnz hinv⟩
  · rintro ⟨w, rfl⟩ g
    exact reynoldsOp_invariant ρ g w

/-! ## Section 1B: Rational PSD Matrices & Orthogonal Matrix Averaging -/

/-- A square matrix `M : Matrix (Fin N) (Fin N) ℚ` is positive semidefinite if it is symmetric
and `v ⬝ᵥ (M *ᵥ v) ≥ 0` for all rational vectors `v : Fin N → ℚ`. -/
def PSDMatrix (N : Nat) (M : Matrix (Fin N) (Fin N) ℚ) : Prop :=
  M.IsSymm ∧ ∀ v : Fin N → ℚ, 0 ≤ dotProduct v (M *ᵥ v)

/-- A finite-group orthogonal matrix representation on `ℚ^N`: group homomorphism into orthogonal
matrices `(mat g)ᵀ = mat g⁻¹`. -/
structure OrthoMatrixRep (G : Type*) [Group G] (N : Nat) where
  -- Orthogonal `N × N` rational matrix assigned to `g ∈ G`.
  mat : G → Matrix (Fin N) (Fin N) ℚ
  -- Identity matrix at `1 : G`.
  mat_one : mat 1 = 1
  -- Multiplicativity `mat (g * h) = mat g * mat h`.
  mat_mul : ∀ g h : G, mat (g * h) = mat g * mat h
  -- Orthogonality `(mat g)ᵀ = mat g⁻¹`.
  mat_transpose_eq_inv : ∀ g : G, (mat g)ᵀ = mat g⁻¹

/-- In an `OrthoMatrixRep`, `(mat g)ᵀ * mat g = 1`. -/
theorem OrthoMatrixRep.transpose_mul_self {G : Type*} [Group G] {N : Nat}
    (ρ : OrthoMatrixRep G N) (g : G) : (ρ.mat g)ᵀ * ρ.mat g = 1 := by
  rw [ρ.mat_transpose_eq_inv g, ← ρ.mat_mul g⁻¹ g, inv_mul_cancel, ρ.mat_one]

/-- In an `OrthoMatrixRep`, `mat g * (mat g)ᵀ = 1`. -/
theorem OrthoMatrixRep.self_mul_transpose {G : Type*} [Group G] {N : Nat}
    (ρ : OrthoMatrixRep G N) (g : G) : ρ.mat g * (ρ.mat g)ᵀ = 1 := by
  rw [ρ.mat_transpose_eq_inv g, ← ρ.mat_mul g g⁻¹, mul_inv_cancel, ρ.mat_one]

/-- Reynolds matrix average `M_avg = (1/|G|) ∑_{g ∈ G} (mat g)ᵀ * M * mat g`. -/
def reynoldsMatrixAvg {G : Type*} [Group G] [Fintype G] {N : Nat}
    (ρ : OrthoMatrixRep G N) (M : Matrix (Fin N) (Fin N) ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, (ρ.mat g)ᵀ * M * ρ.mat g

/-- Averaging preserves matrix symmetry. -/
theorem reynoldsMatrixAvg_isSymm {G : Type*} [Group G] [Fintype G] [Nonempty G] {N : Nat}
    (ρ : OrthoMatrixRep G N) {M : Matrix (Fin N) (Fin N) ℚ} (hM : M.IsSymm) :
    (reynoldsMatrixAvg ρ M).IsSymm := by
  rw [Matrix.IsSymm, reynoldsMatrixAvg, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  calc
    ((ρ.mat g)ᵀ * M * ρ.mat g)ᵀ = (ρ.mat g)ᵀ * ((ρ.mat g)ᵀ * M)ᵀ := Matrix.transpose_mul _ _
    _ = (ρ.mat g)ᵀ * (Mᵀ * ((ρ.mat g)ᵀ)ᵀ) := by rw [Matrix.transpose_mul]
    _ = (ρ.mat g)ᵀ * M * ρ.mat g := by
      rw [hM.eq, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Quadratic-form congruence under `Pᵀ * M * P`. -/
theorem dotProduct_conj_mulVec {N : Nat} (P M : Matrix (Fin N) (Fin N) ℚ) (v : Fin N → ℚ) :
    dotProduct v ((Pᵀ * M * P) *ᵥ v) = dotProduct (P *ᵥ v) (M *ᵥ (P *ᵥ v)) := by
  calc
    dotProduct v ((Pᵀ * M * P) *ᵥ v)
        = dotProduct v ((Pᵀ * (M * P)) *ᵥ v) := by rw [Matrix.mul_assoc]
    _ = dotProduct v (Pᵀ *ᵥ (M *ᵥ (P *ᵥ v))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = dotProduct (P *ᵥ v) (M *ᵥ (P *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Gatermann–Parrilo Gram matrix averaging preserves PSDness (`PSDMatrix`). -/
theorem reynoldsMatrixAvg_psd {G : Type*} [Group G] [Fintype G] [Nonempty G] {N : Nat}
    (ρ : OrthoMatrixRep G N) {M : Matrix (Fin N) (Fin N) ℚ} (hM : PSDMatrix N M) :
    PSDMatrix N (reynoldsMatrixAvg ρ M) := by
  refine ⟨reynoldsMatrixAvg_isSymm ρ hM.1, fun v => ?_⟩
  unfold reynoldsMatrixAvg
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, smul_eq_mul]
  have hcard : (0 : ℚ) ≤ (Fintype.card G : ℚ)⁻¹ := by
    positivity
  refine mul_nonneg hcard ?_
  rw [dotProduct_sum]
  refine Finset.sum_nonneg fun g _ => ?_
  rw [dotProduct_conj_mulVec]
  exact hM.2 (ρ.mat g *ᵥ v)

/-- The averaged Gram matrix `reynoldsMatrixAvg ρ M` commutes with every group matrix `ρ.mat h`. -/
theorem reynoldsMatrixAvg_comm {G : Type*} [Group G] [Fintype G] {N : Nat}
    (ρ : OrthoMatrixRep G N) (M : Matrix (Fin N) (Fin N) ℚ) (h : G) :
    reynoldsMatrixAvg ρ M * ρ.mat h = ρ.mat h * reynoldsMatrixAvg ρ M := by
  unfold reynoldsMatrixAvg
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  have hrewrite : ∀ g : G,
      (ρ.mat g)ᵀ * M * ρ.mat g * ρ.mat h = ρ.mat h * ((ρ.mat (g * h))ᵀ * M * ρ.mat (g * h)) := by
    intro g
    calc
      (ρ.mat g)ᵀ * M * ρ.mat g * ρ.mat h
          = (ρ.mat h * (ρ.mat h)ᵀ) * ((ρ.mat g)ᵀ * M * (ρ.mat g * ρ.mat h)) := by
            rw [ρ.self_mul_transpose h, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = ρ.mat h * (((ρ.mat h)ᵀ * (ρ.mat g)ᵀ) * M * (ρ.mat g * ρ.mat h)) := by
            simp only [Matrix.mul_assoc]
      _ = ρ.mat h * ((ρ.mat (g * h))ᵀ * M * ρ.mat (g * h)) := by
            rw [ρ.mat_transpose_eq_inv h, ρ.mat_transpose_eq_inv g, ρ.mat_transpose_eq_inv (g * h),
              ← ρ.mat_mul h⁻¹ g⁻¹, ← mul_inv_rev, ρ.mat_mul g h]
  calc
    (∑ g : G, (ρ.mat g)ᵀ * M * ρ.mat g * ρ.mat h)
        = ∑ g : G, ρ.mat h * ((ρ.mat (g * h))ᵀ * M * ρ.mat (g * h)) :=
          Finset.sum_congr rfl fun g _ => hrewrite g
    _ = ∑ g : G, ρ.mat h * ((ρ.mat g)ᵀ * M * ρ.mat g) :=
          Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

/-- If `M` already commutes with every `ρ.mat g`, averaging leaves `M` unchanged. -/
theorem reynoldsMatrixAvg_eq_self_of_comm {G : Type*} [Group G] [Fintype G] [Nonempty G] {N : Nat}
    (ρ : OrthoMatrixRep G N) (M : Matrix (Fin N) (Fin N) ℚ)
    (hcomm : ∀ g : G, M * ρ.mat g = ρ.mat g * M) :
    reynoldsMatrixAvg ρ M = M := by
  unfold reynoldsMatrixAvg
  have hterm : ∀ g : G, (ρ.mat g)ᵀ * M * ρ.mat g = M := fun g => by
    calc
      (ρ.mat g)ᵀ * M * ρ.mat g = (ρ.mat g)ᵀ * (M * ρ.mat g) := Matrix.mul_assoc _ _ _
      _ = (ρ.mat g)ᵀ * (ρ.mat g * M) := by rw [hcomm g]
      _ = ((ρ.mat g)ᵀ * ρ.mat g) * M := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M := by rw [ρ.transpose_mul_self g]
      _ = M := Matrix.one_mul M
  rw [Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ (Fintype.card G) M, smul_smul]
  have hne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

/-! ## Section 1C: `S_n` Equivariance on `QMLPoly n`, `SoSProof`, and `SoSPseudoExpectation` -/

/-- Canonical embedding of a variable permutation `π : Equiv.Perm (Fin n)` into a sign-preserving
`SignedPerm n` from `PNP.SymmetryRule`. -/
def varPermToSigned {n : Nat} (π : Equiv.Perm (Fin n)) : SignedPerm n :=
  SignedPerm.ofVarPerm π π.symm π.symm_apply_apply π.apply_symm_apply

/-- Action of a variable permutation `π : Equiv.Perm (Fin n)` on a multilinear `Monomial n`. -/
def actMono {n : Nat} (π : Equiv.Perm (Fin n)) (m : Monomial n) : Monomial n :=
  Monomial.ofList (m.vars.map π)

/-- Variable membership in `actMono π m` characterizes `π.symm w ∈ m.vars`. -/
@[simp] theorem mem_actMono {n : Nat} (π : Equiv.Perm (Fin n)) (m : Monomial n) (w : Fin n) :
    w ∈ (actMono π m).vars ↔ π.symm w ∈ m.vars := by
  rw [actMono, Monomial.mem_ofList, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro hw
    exact ⟨π.symm w, hw, π.apply_symm_apply w⟩

/-- Identity permutation fixes every monomial. -/
@[simp] theorem actMono_one {n : Nat} (m : Monomial n) :
    actMono (1 : Equiv.Perm (Fin n)) m = m := by
  apply Monomial.ext_mem
  intro w
  rw [mem_actMono]
  rfl

/-- Multiplication of permutations composes `actMono`. -/
theorem actMono_mul {n : Nat} (g₁ g₂ : Equiv.Perm (Fin n)) (m : Monomial n) :
    actMono (g₁ * g₂) m = actMono g₁ (actMono g₂ m) := by
  apply Monomial.ext_mem
  intro w
  rw [mem_actMono, mem_actMono, mem_actMono]
  rfl

/-- Inverse permutation cancels `actMono`. -/
@[simp] theorem actMono_inv_cancel {n : Nat} (π : Equiv.Perm (Fin n)) (m : Monomial n) :
    actMono π⁻¹ (actMono π m) = m := by
  rw [← actMono_mul, inv_mul_cancel, actMono_one]

/-- Forward permutation cancels inverse `actMono`. -/
@[simp] theorem actMono_cancel_inv {n : Nat} (π : Equiv.Perm (Fin n)) (m : Monomial n) :
    actMono π (actMono π⁻¹ m) = m := by
  rw [← actMono_mul, mul_inv_cancel, actMono_one]

/-- Permutation action fixes the constant-`1` monomial. -/
@[simp] theorem actMono_monoOne {n : Nat} (π : Equiv.Perm (Fin n)) :
    actMono π (Monomial.one n) = Monomial.one n := by
  apply Monomial.ext_mem
  intro w
  simp [Monomial.one]

/-- Permutation action commutes with multilinear monomial multiplication. -/
theorem actMono_monoMul {n : Nat} (π : Equiv.Perm (Fin n)) (m₁ m₂ : Monomial n) :
    actMono π (m₁.mul m₂) = (actMono π m₁).mul (actMono π m₂) := by
  apply Monomial.ext_mem
  intro w
  simp

/-- Variable permutations preserve monomial degree `(actMono π m).deg = m.deg`. -/
theorem actMono_deg {n : Nat} (π : Equiv.Perm (Fin n)) (m : Monomial n) :
    (actMono π m).deg = m.deg := by
  classical
  have h1 : (actMono π m).vars.Nodup := nodup_of_isMonoSorted (actMono π m).sorted
  have h2 : (m.vars.map π).Nodup := (nodup_of_isMonoSorted m.sorted).map π.injective
  have hset : (actMono π m).vars.toFinset = (m.vars.map π).toFinset := by
    ext w
    simp [actMono]
  have hcard := congrArg Finset.card hset
  rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2, List.length_map] at hcard
  exact hcard

/-- Evaluation of `actMono π m` at `a` equals evaluation of `m` at `a ∘ π`. -/
theorem actMono_eval {n : Nat} (π : Equiv.Perm (Fin n)) (m : Monomial n) (a : Assignment n) :
    (actMono π m).eval a = m.eval (fun v => a (π v)) := by
  cases h : m.eval (fun v => a (π v)) with
  | true =>
      simp only [Monomial.eval, List.all_eq_true] at h ⊢
      intro v hv
      have := h (π.symm v) ((mem_actMono π m v).mp hv)
      simpa using this
  | false =>
      by_contra hne
      have ht : (actMono π m).eval a = true := Bool.eq_true_of_not_eq_false hne
      simp only [Monomial.eval, List.all_eq_true] at ht
      have hm : m.eval (fun v => a (π v)) = true := by
        simp only [Monomial.eval, List.all_eq_true]
        intro v hv
        exact ht (π v) ((mem_actMono π m (π v)).mpr (by simpa using hv))
      rw [hm] at h
      cases h

/-- Action of a variable permutation `π : Equiv.Perm (Fin n)` on `p : QMLPoly n`. -/
def actQMLPoly {n : Nat} (π : Equiv.Perm (Fin n)) (p : QMLPoly n) : QMLPoly n :=
  ⟨p.terms.map (fun mc => (actMono π mc.1, mc.2))⟩

/-- Coefficient identity `(actQMLPoly π p).coeff m = p.coeff (actMono π⁻¹ m)`. -/
theorem actQMLPoly_coeff {n : Nat} (π : Equiv.Perm (Fin n)) (p : QMLPoly n) (m : Monomial n) :
    (actQMLPoly π p).coeff m = p.coeff (actMono π⁻¹ m) := by
  unfold QMLPoly.coeff actQMLPoly
  rw [ratSum_map]
  apply ratSum_congr
  intro mc _
  have heq : (actMono π mc.1 = m) ↔ (mc.1 = actMono π⁻¹ m) := by
    constructor
    · intro h; subst h; simp
    · intro h; rw [h]; simp
  by_cases h : actMono π mc.1 = m
  · have h' := heq.mp h
    simp [h, h']
  · have h' : mc.1 ≠ actMono π⁻¹ m := fun e => h (heq.mpr e)
    simp [h, h']

/-- Coefficient at shifted monomial `(actQMLPoly π p).coeff (actMono π m) = p.coeff m`. -/
theorem actQMLPoly_coeff_act {n : Nat} (π : Equiv.Perm (Fin n)) (p : QMLPoly n) (m : Monomial n) :
    (actQMLPoly π p).coeff (actMono π m) = p.coeff m := by
  rw [actQMLPoly_coeff, actMono_inv_cancel]

/-- Equivalence congruence for `actQMLPoly`. -/
theorem actQMLPoly_equiv {n : Nat} (π : Equiv.Perm (Fin n)) {p q : QMLPoly n}
    (h : p.Equiv q) : (actQMLPoly π p).Equiv (actQMLPoly π q) := by
  intro m
  rw [actQMLPoly_coeff, actQMLPoly_coeff, h]

/-- `actQMLPoly 1 p ≡ p`. -/
theorem actQMLPoly_one_equiv {n : Nat} (p : QMLPoly n) :
    (actQMLPoly (1 : Equiv.Perm (Fin n)) p).Equiv p := by
  intro m
  rw [actQMLPoly_coeff]
  have h1 : (1 : Equiv.Perm (Fin n))⁻¹ = 1 := inv_one
  rw [h1, actMono_one]

/-- `actQMLPoly` respects group multiplication up to `QMLPoly.Equiv`. -/
theorem actQMLPoly_mul_group_equiv {n : Nat} (g₁ g₂ : Equiv.Perm (Fin n)) (p : QMLPoly n) :
    (actQMLPoly (g₁ * g₂) p).Equiv (actQMLPoly g₁ (actQMLPoly g₂ p)) := by
  intro m
  rw [actQMLPoly_coeff, actQMLPoly_coeff, actQMLPoly_coeff]
  have hinv : (g₁ * g₂)⁻¹ = g₂⁻¹ * g₁⁻¹ := mul_inv_rev g₁ g₂
  rw [hinv, actMono_mul]

/-- `actQMLPoly π` preserves `QMLPoly.add` up to `QMLPoly.Equiv`. -/
theorem actQMLPoly_add_equiv {n : Nat} (π : Equiv.Perm (Fin n)) (p q : QMLPoly n) :
    (actQMLPoly π (p.add q)).Equiv ((actQMLPoly π p).add (actQMLPoly π q)) := by
  intro m
  rw [QMLPoly.coeff_add, actQMLPoly_coeff, actQMLPoly_coeff, actQMLPoly_coeff, QMLPoly.coeff_add]

/-- `actQMLPoly π` preserves `QMLPoly.scale` up to `QMLPoly.Equiv`. -/
theorem actQMLPoly_scale_equiv {n : Nat} (π : Equiv.Perm (Fin n)) (c : ℚ) (p : QMLPoly n) :
    (actQMLPoly π (p.scale c)).Equiv ((actQMLPoly π p).scale c) := by
  intro m
  rw [QMLPoly.coeff_scale, actQMLPoly_coeff, QMLPoly.coeff_scale, actQMLPoly_coeff]

/-- `actQMLPoly π` preserves `QMLPoly.one` up to `QMLPoly.Equiv`. -/
theorem actQMLPoly_one_poly_equiv {n : Nat} (π : Equiv.Perm (Fin n)) :
    (actQMLPoly π (QMLPoly.one n)).Equiv (QMLPoly.one n) := by
  intro m
  rw [actQMLPoly_coeff, QMLPoly.coeff_one, QMLPoly.coeff_one]
  by_cases hm : m = Monomial.one n
  · subst hm; simp
  · have h' : actMono π⁻¹ m ≠ Monomial.one n := fun h => hm (by
      have := congrArg (actMono π) h
      simpa using this)
    simp [hm, h']

/-- `actQMLPoly π` distributes over multilinear multiplication `QMLPoly.mul` up to `Equiv`. -/
theorem actQMLPoly_mul_equiv {n : Nat} (π : Equiv.Perm (Fin n)) (p q : QMLPoly n) :
    (actQMLPoly π (p.mul q)).Equiv ((actQMLPoly π p).mul (actQMLPoly π q)) := by
  intro m
  rw [actQMLPoly_coeff, QMLPoly.coeff_mul, QMLPoly.coeff_mul]
  unfold actQMLPoly
  rw [ratSum_map]
  apply ratSum_congr
  intro mc₁ _
  rw [ratSum_map]
  apply ratSum_congr
  intro mc₂ _
  have heq : (mc₁.1.mul mc₂.1 = actMono π⁻¹ m) ↔
      ((actMono π mc₁.1).mul (actMono π mc₂.1) = m) := by
    rw [← actMono_monoMul]
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [← h]; simp
  by_cases h : mc₁.1.mul mc₂.1 = actMono π⁻¹ m
  · have h' := heq.mp h
    simp [h, h']
  · have h' : (actMono π mc₁.1).mul (actMono π mc₂.1) ≠ m := fun e => h (heq.mpr e)
    simp [h, h']

/-- `actQMLPoly π` never increases syntactic polynomial degree `maxDeg`. -/
theorem actQMLPoly_maxDeg_le {n : Nat} (π : Equiv.Perm (Fin n)) (p : QMLPoly n) :
    (actQMLPoly π p).maxDeg ≤ p.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_map.mp hmem with ⟨⟨m₀, c₀⟩, hmem₀, rfl⟩
  dsimp only
  rw [actMono_deg]
  exact QMLPoly.deg_le_maxDeg_of_mem hmem₀ hnz

/-- Evaluation of `actQMLPoly π p` under `evalLinearQ μ` matches `evalLinearQ (μ ∘ actMono π) p`. -/
theorem evalLinearQ_actQMLPoly {n : Nat} (μ : Monomial n → ℚ) (π : Equiv.Perm (Fin n))
    (p : QMLPoly n) : evalLinearQ μ (actQMLPoly π p) = evalLinearQ (fun m => μ (actMono π m)) p := by
  unfold evalLinearQ actQMLPoly
  rw [ratSum_map]

/-- Helper evaluating a rational sum of constants. -/
private theorem ratSum_const_local {α : Type} (xs : List α) (c : ℚ) :
    ratSum xs (fun _ => c) = (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp [ratSum]
  | cons x rest ih =>
      simp only [ratSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- Transport of literal polynomials under `varPermToSigned π`. -/
theorem actQMLPoly_ofLit_equiv {n : Nat} (π : Equiv.Perm (Fin n)) (l : Lit n) :
    (actQMLPoly π (QMLPoly.ofLit l)).Equiv (QMLPoly.ofLit ((varPermToSigned π).actLit l)) := by
  have hlit : ∀ l₀ : Lit n, (QMLPoly.ofLit l₀).Equiv
      (if l₀.sign then QMLPoly.var l₀.var else (QMLPoly.one n).sub (QMLPoly.var l₀.var)) := by
    intro ⟨v, s⟩ m
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, QMLPoly.ofLit, litPoly, MLPoly.var, MLPoly.one,
        QMLPoly.one, QMLPoly.var, QMLPoly.sub, QMLPoly.neg, QMLPoly.coeff_add, QMLPoly.coeff_scale,
        QMLPoly.coeff_ofMLPoly]
      unfold MLPoly.coeff
      simp only [intSum_cons, intSum_nil, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_neg,
        Int.cast_zero, QMLPoly.coeff, ratSum_cons, ratSum_nil]
      by_cases h1 : Monomial.one n = m <;> by_cases h2 : Monomial.var v = m <;>
        simp [h1, h2]
    · simp only [↓reduceIte, QMLPoly.ofLit, litPoly, MLPoly.var, QMLPoly.var, QMLPoly.coeff_ofMLPoly]
      unfold MLPoly.coeff QMLPoly.coeff
      simp only [intSum_cons, intSum_nil, ratSum_cons, ratSum_nil]
      by_cases h2 : Monomial.var v = m <;> simp [h2]
  have hvar_eq : (actQMLPoly π (QMLPoly.var l.var)).Equiv (QMLPoly.var (π l.var)) := by
    intro m
    rw [actQMLPoly_coeff]
    unfold QMLPoly.coeff QMLPoly.var
    simp only [ratSum_cons, ratSum_nil, add_zero]
    have heq : (Monomial.var l.var = actMono π⁻¹ m) ↔ (Monomial.var (π l.var) = m) := by
      constructor
      · intro h
        have h' := congrArg (actMono π) h
        simp only [actMono_cancel_inv] at h'
        rw [← h']
        apply Monomial.ext_mem
        intro w
        simp only [Monomial.var, List.mem_singleton, mem_actMono]
        constructor
        · intro hw; subst hw; simp
        · intro hw; rw [← hw, Equiv.apply_symm_apply]
      · intro h
        subst h
        apply Monomial.ext_mem
        intro w
        simp only [Monomial.var, List.mem_singleton, mem_actMono]
        have hpi : (π⁻¹).symm w = π w := rfl
        rw [hpi, π.apply_eq_iff_eq]
    by_cases h : Monomial.var l.var = actMono π⁻¹ m
    · have h' := heq.mp h
      simp [h, h']
    · have h' : Monomial.var (π l.var) ≠ m := fun e => h (heq.mpr e)
      simp [h, h']
  have hl_act : (varPermToSigned π).actLit l = ⟨π l.var, l.sign⟩ := by
    simp [varPermToSigned, SignedPerm.ofVarPerm, SignedPerm.actLit]
  rw [hl_act]
  cases hs : l.sign with
  | true =>
      have h1 := actQMLPoly_equiv π (hlit l)
      have h2 := hlit ⟨π l.var, true⟩
      rw [hs] at h1
      simp only [↓reduceIte] at h1 h2
      exact (h1.trans hvar_eq).trans h2.symm
  | false =>
      have h1 := actQMLPoly_equiv π (hlit l)
      have h2 := hlit ⟨π l.var, false⟩
      rw [hs] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hsub := actQMLPoly_add_equiv π (QMLPoly.one n) (QMLPoly.var l.var).neg
      have h3 : (actQMLPoly π ((QMLPoly.one n).sub (QMLPoly.var l.var))).Equiv
          ((QMLPoly.one n).sub (QMLPoly.var (π l.var))) := by
        refine hsub.trans ?_
        exact QMLPoly.equiv_add (actQMLPoly_one_poly_equiv π)
          ((actQMLPoly_scale_equiv π (-1) (QMLPoly.var l.var)).trans
            (QMLPoly.equiv_scale (-1) hvar_eq))
      exact (h1.trans h3).trans h2.symm

/-- Transport of clause polynomials under `varPermToSigned π`. -/
theorem actQMLPoly_ofClause_equiv {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n) :
    (actQMLPoly π (QMLPoly.ofClause c)).Equiv
      (QMLPoly.ofClause ((varPermToSigned π).actClause c)) := by
  have hev_clause : ∀ (xs : Clause n),
      (QMLPoly.ofClause xs).Equiv
        ((xs.foldr (fun l acc => (QMLPoly.ofLit l).add acc) (QMLPoly.zero n)).add
          (QMLPoly.const n (-1))) := by
    intro xs
    have hfold : ∀ ys : Clause n,
        (QMLPoly.ofMLPoly (ys.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n))).Equiv
          (ys.foldr (fun l acc => (QMLPoly.ofLit l).add acc) (QMLPoly.zero n)) := by
      intro ys
      induction ys with
      | nil =>
          intro m
          unfold QMLPoly.ofMLPoly MLPoly.zero QMLPoly.zero QMLPoly.coeff
          simp [ratSum]
      | cons l ls ih =>
          simp only [List.foldr_cons]
          exact (QMLPoly.ofMLPoly_add_equiv _ _).trans (QMLPoly.equiv_add (QMLPoly.Equiv.refl _) ih)
    intro m
    have hc : (QMLPoly.ofClause xs).Equiv
        (QMLPoly.ofMLPoly ((xs.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).add
          (MLPoly.const n (-1)))) := by
      unfold QMLPoly.ofClause clausePoly
      exact QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _)
    rw [hc m]
    have ha := QMLPoly.ofMLPoly_add_equiv
      (xs.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)) (MLPoly.const n (-1)) m
    rw [ha, QMLPoly.coeff_add, QMLPoly.coeff_add, hfold xs m,
      QMLPoly.ofMLPoly_const_equiv (-1) m]
    norm_num
  have hfold_act : ∀ ys : Clause n,
      (actQMLPoly π (ys.foldr (fun l acc => (QMLPoly.ofLit l).add acc) (QMLPoly.zero n))).Equiv
        (((varPermToSigned π).actClause ys).foldr
          (fun l acc => (QMLPoly.ofLit l).add acc) (QMLPoly.zero n)) := by
    intro ys
    induction ys with
    | nil =>
        intro m
        simp [actQMLPoly, SignedPerm.actClause, QMLPoly.zero, QMLPoly.coeff, ratSum]
    | cons l ls ih =>
        simp only [List.foldr_cons, SignedPerm.actClause, List.map_cons]
        exact (actQMLPoly_add_equiv π _ _).trans (QMLPoly.equiv_add (actQMLPoly_ofLit_equiv π l) ih)
  have h1 := actQMLPoly_equiv π (hev_clause c)
  have h2 := hev_clause ((varPermToSigned π).actClause c)
  have hconst : (actQMLPoly π (QMLPoly.const n (-1))).Equiv (QMLPoly.const n (-1)) := by
    intro m
    rw [actQMLPoly_coeff, QMLPoly.coeff_const, QMLPoly.coeff_const]
    by_cases hm : m = Monomial.one n
    · subst hm; simp
    · have h' : actMono π⁻¹ m ≠ Monomial.one n := fun h => hm (by
        have := congrArg (actMono π) h; simpa using this)
      simp [hm, h']
  exact h1.trans (((actQMLPoly_add_equiv π _ _).trans
    (QMLPoly.equiv_add (hfold_act c) hconst)).trans h2.symm)

/-- Permutation-equivalent clauses induce equivalent `QMLPoly.ofClause` polynomials. -/
theorem QMLPoly.ofClause_perm_equiv {n : Nat} {c₁ c₂ : Clause n} (hperm : List.Perm c₁ c₂) :
    (QMLPoly.ofClause c₁).Equiv (QMLPoly.ofClause c₂) := by
  have hml : (clausePoly c₁).Equiv (clausePoly c₂) := by
    unfold clausePoly
    refine ((MLPoly.compress_equiv _).trans (MLPoly.equiv_add ?_ (MLPoly.Equiv.refl _))).trans
      (MLPoly.compress_equiv _).symm
    intro m
    have hf : ∀ xs ys : Clause n, List.Perm xs ys →
        (xs.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).coeff m =
        (ys.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).coeff m := by
      intro xs ys hp
      induction hp with
      | nil => rfl
      | cons l _ ih => simp only [List.foldr_cons, MLPoly.coeff_add, ih]
      | swap x y zs =>
          simp only [List.foldr_cons, MLPoly.coeff_add]
          ring
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact hf c₁ c₂ hperm
  exact QMLPoly.ofMLPoly_equiv_of_equiv hml

/-- A finite subgroup of variable permutations preserving a CNF up to clause literal-list
permutation, supporting computable Reynolds averaging on `SoSPseudoExpectation`. -/
structure FiniteCNFVarGroup {n : Nat} (cnf : CNF n) where
  -- Duplicate-free list of variable permutations in the symmetry group.
  elems : List (Equiv.Perm (Fin n))
  -- No duplicate elements in `elems`.
  nodup : elems.Nodup
  -- Nonemptiness of the group (e.g. contains `1`).
  nonempty : elems ≠ []
  -- Closure under right multiplication by elements of the group.
  mul_mem : ∀ π ∈ elems, ∀ h ∈ elems, π * h ∈ elems
  -- Closure under group inverses.
  inv_mem : ∀ π ∈ elems, π⁻¹ ∈ elems
  -- Every group element preserves `cnf` up to literal permutation inside some clause of `cnf`.
  preserves_cnf : ∀ π ∈ elems, ∀ c ∈ cnf,
    ∃ c' ∈ cnf, List.Perm ((varPermToSigned π).actClause c) c'

/-- A `SoSPseudoExpectation D cnf` is `G`-invariant if its moment table satisfies
`E.mono (actMono π m) = E.mono m` for all `π ∈ G` and all monomials `m`. -/
def IsInvariantPseudoExpectation {n D : Nat} {cnf : CNF n} (G : List (Equiv.Perm (Fin n)))
    (E : SoSPseudoExpectation D cnf) : Prop :=
  ∀ π ∈ G, ∀ m : Monomial n, E.mono (actMono π m) = E.mono m

/-- Symmetrize any `SoSPseudoExpectation D cnf` by Reynolds averaging over `G : FiniteCNFVarGroup cnf`
(`E_sym[m] = (1/|G|) ∑_{π ∈ G} E[π · m]`). -/
noncomputable def symmetrizeSoSPseudo {n D : Nat} {cnf : CNF n} (G : FiniteCNFVarGroup cnf)
    (E : SoSPseudoExpectation D cnf) : SoSPseudoExpectation D cnf where
  mono := fun m => (1 / (G.elems.length : ℚ)) * ratSum G.elems (fun π => E.mono (actMono π m))
  norm_one := by
    rw [evalLinearQ_one]
    have hsum : ratSum G.elems (fun π => E.mono (actMono π (Monomial.one n))) =
        (G.elems.length : ℚ) := by
      have hc : ratSum G.elems (fun _ => (1 : ℚ)) = (G.elems.length : ℚ) * 1 :=
        ratSum_const_local G.elems 1
      have hcongr : ratSum G.elems (fun π => E.mono (actMono π (Monomial.one n))) =
          ratSum G.elems (fun _ => (1 : ℚ)) := by
        refine ratSum_congr fun π _ => ?_
        rw [actMono_monoOne, E.mono_one]
      rw [hcongr, hc, mul_one]
    have hlen : (G.elems.length : ℚ) ≠ 0 := by
      exact_mod_cast (List.length_pos_of_ne_nil G.nonempty).ne'
    rw [hsum]
    field_simp [hlen]
  sq_nonneg := by
    intro q hdeg
    have hlin : evalLinearQ
        (fun m => (1 / (G.elems.length : ℚ)) * ratSum G.elems (fun π => E.mono (actMono π m)))
        (q.mul q) =
        (1 / (G.elems.length : ℚ)) * ratSum G.elems (fun π => E.eval (actQMLPoly π (q.mul q))) := by
      calc
        evalLinearQ
            (fun m => (1 / (G.elems.length : ℚ)) * ratSum G.elems (fun π => E.mono (actMono π m)))
            (q.mul q)
            = ratSum (q.mul q).terms (fun mc => (1 / (G.elems.length : ℚ)) *
                ratSum G.elems (fun π => mc.2 * E.mono (actMono π mc.1))) := by
              unfold evalLinearQ
              refine ratSum_congr fun mc _ => ?_
              rw [mul_left_comm, ratSum_mul_left]
        _ = (1 / (G.elems.length : ℚ)) * ratSum (q.mul q).terms
                (fun mc => ratSum G.elems (fun π => mc.2 * E.mono (actMono π mc.1))) := by
              rw [ratSum_mul_left]
        _ = (1 / (G.elems.length : ℚ)) * ratSum G.elems
                (fun π => E.eval (actQMLPoly π (q.mul q))) := by
              rw [ratSum_comm]
              congr 1
              refine ratSum_congr fun π _ => ?_
              exact (evalLinearQ_actQMLPoly E.mono π (q.mul q)).symm
    rw [hlin]
    refine mul_nonneg (by positivity) (ratSum_nonneg fun π _ => ?_)
    have heq := E.eval_eq_of_equiv (actQMLPoly_mul_equiv π q q)
    rw [heq]
    exact E.sq_nonneg (actQMLPoly π q) (le_trans (Nat.mul_le_mul_left 2 (actQMLPoly_maxDeg_le π q)) hdeg)
  axiom_nonneg := by
    intro c hc r hrdeg
    have hlin : evalLinearQ
        (fun m => (1 / (G.elems.length : ℚ)) * ratSum G.elems (fun π => E.mono (actMono π m)))
        ((r.mul r).mul (QMLPoly.ofClause c)) =
        (1 / (G.elems.length : ℚ)) *
          ratSum G.elems (fun π => E.eval (actQMLPoly π ((r.mul r).mul (QMLPoly.ofClause c)))) := by
      calc
        evalLinearQ
            (fun m => (1 / (G.elems.length : ℚ)) * ratSum G.elems (fun π => E.mono (actMono π m)))
            ((r.mul r).mul (QMLPoly.ofClause c))
            = ratSum ((r.mul r).mul (QMLPoly.ofClause c)).terms
                (fun mc => (1 / (G.elems.length : ℚ)) *
                  ratSum G.elems (fun π => mc.2 * E.mono (actMono π mc.1))) := by
              unfold evalLinearQ
              refine ratSum_congr fun mc _ => ?_
              rw [mul_left_comm, ratSum_mul_left]
        _ = (1 / (G.elems.length : ℚ)) * ratSum ((r.mul r).mul (QMLPoly.ofClause c)).terms
                (fun mc => ratSum G.elems (fun π => mc.2 * E.mono (actMono π mc.1))) := by
              rw [ratSum_mul_left]
        _ = (1 / (G.elems.length : ℚ)) *
              ratSum G.elems (fun π => E.eval (actQMLPoly π ((r.mul r).mul (QMLPoly.ofClause c)))) := by
              rw [ratSum_comm]
              congr 1
              refine ratSum_congr fun π _ => ?_
              exact (evalLinearQ_actQMLPoly E.mono π _).symm
    rw [hlin]
    refine mul_nonneg (by positivity) (ratSum_nonneg fun π hπ => ?_)
    obtain ⟨c', hc', hperm⟩ := G.preserves_cnf π hπ c hc
    have heq1 : (actQMLPoly π ((r.mul r).mul (QMLPoly.ofClause c))).Equiv
        (((actQMLPoly π r).mul (actQMLPoly π r)).mul (QMLPoly.ofClause c')) := by
      refine (actQMLPoly_mul_equiv π (r.mul r) (QMLPoly.ofClause c)).trans ?_
      exact QMLPoly.equiv_mul (actQMLPoly_mul_equiv π r r)
        ((actQMLPoly_ofClause_equiv π c).trans (QMLPoly.ofClause_perm_equiv hperm))
    have hcdeg : clauseAxDeg c' ≤ clauseAxDeg c := by
      have hlen1 : ((varPermToSigned π).actClause c).length = c.length := by
        simp [SignedPerm.actClause]
      have hlen2 : c'.length = ((varPermToSigned π).actClause c).length := hperm.symm.length_eq
      have hlen_eq : c'.length = c.length := hlen2.trans hlen1
      unfold clauseAxDeg
      cases hc_eq : c with
      | nil =>
          have hnil' : c' = [] := List.eq_nil_of_length_eq_zero (by simpa [hc_eq] using hlen_eq)
          simp [hnil']
      | cons x xs =>
          cases hc'_eq : c' <;> simp
    rw [E.eval_eq_of_equiv heq1]
    exact E.axiom_nonneg c' hc' (actQMLPoly π r)
      (le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (actQMLPoly_maxDeg_le π r)) hcdeg) hrdeg)

/-- Every `symmetrizeSoSPseudo G E` is strictly `G`-invariant on all monomials. -/
theorem symmetrizeSoSPseudo_invariant {n D : Nat} {cnf : CNF n} (G : FiniteCNFVarGroup cnf)
    (E : SoSPseudoExpectation D cnf) :
    IsInvariantPseudoExpectation G.elems (symmetrizeSoSPseudo G E) := by
  intro h hh m
  dsimp only [symmetrizeSoSPseudo]
  congr 1
  have hshift : ratSum G.elems (fun π => E.mono (actMono π (actMono h m))) =
      ratSum (G.elems.map (· * h)) (fun π => E.mono (actMono π m)) := by
    rw [ratSum_map]
    refine ratSum_congr fun π _ => ?_
    rw [actMono_mul]
  rw [hshift]
  have hnodup_map : (G.elems.map (· * h)).Nodup := by
    refine G.nodup.map fun a b hab => ?_
    exact mul_right_cancel hab
  have hmem_iff : ∀ π : Equiv.Perm (Fin n), π ∈ G.elems.map (· * h) ↔ π ∈ G.elems := by
    intro π
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨σ, hσ, rfl⟩
      exact G.mul_mem σ hσ h hh
    · intro hp
      refine List.mem_map.mpr ⟨π * h⁻¹, G.mul_mem π hp h⁻¹ (G.inv_mem h hh), ?_⟩
      simp
  have hperm : List.Perm (G.elems.map (· * h)) G.elems :=
    (List.perm_ext_iff_of_nodup hnodup_map G.nodup).mpr hmem_iff
  have hsum : (G.elems.map (fun π => E.mono (actMono π m))).sum =
      ((G.elems.map (· * h)).map (fun π => E.mono (actMono π m))).sum :=
    (hperm.map _).sum_eq.symm
  have hrat : ∀ (xs : List (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → ℚ),
      ratSum xs f = (xs.map f).sum := by
    intro xs f
    induction xs with
    | nil => simp [ratSum]
    | cons x rest ih => simp [ratSum_cons, ih]
  rw [hrat, hrat, hsum]

/-- Whenever `cnf` admits a degree-`D` `SoSPseudoExpectation` and a finite symmetry group `G`, it
admits a `G`-invariant degree-`D` `SoSPseudoExpectation` blocking every `SoSProof` of degree `≤ D`. -/
theorem symmetric_sos_duality_no_loss {n D : Nat} {cnf : CNF n} (G : FiniteCNFVarGroup cnf)
    (E : SoSPseudoExpectation D cnf) (π : SoSProof cnf) (hdeg : π.degree ≤ D) :
    False :=
  sos_sound_via_pseudoExpectation (symmetrizeSoSPseudo G E) π hdeg

/-! ## Section 2: Schur's Lemma, Wedderburn Block-Diagonalization, and `S_3` Gram Matrix -/

/-- A `G`-representation `ρ` on `V` is irreducible if `V` is nontrivial and the only
`G`-invariant `F`-submodules of `V` are `⊥` and `⊤`. -/
def IsIrreducibleRep {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : LinearRep G F V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule F V, (∀ g : G, ∀ w ∈ W, ρ.act g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `φ : V₁ →ₗ[F] V₂` is `G`-equivariant between `ρ₁` and `ρ₂`. -/
def IsEquivariant {G F V₁ V₂ : Type*} [Group G] [Field F] [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (ρ₁ : LinearRep G F V₁) (ρ₂ : LinearRep G F V₂) (φ : V₁ →ₗ[F] V₂) : Prop :=
  ∀ g : G, ∀ v : V₁, φ (ρ₁.act g v) = ρ₂.act g (φ v)

/-- **Schur's Lemma:** Every `G`-equivariant linear map between irreducible representations is
either `0` or bijective. -/
theorem schur_lemma_ker_or_bijective {G F V₁ V₂ : Type*} [Group G] [Field F]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    {ρ₁ : LinearRep G F V₁} {ρ₂ : LinearRep G F V₂}
    (h₁ : IsIrreducibleRep ρ₁) (h₂ : IsIrreducibleRep ρ₂)
    (φ : V₁ →ₗ[F] V₂) (heq : IsEquivariant ρ₁ ρ₂ φ) :
    φ = 0 ∨ Function.Bijective φ := by
  have hker_inv : ∀ g : G, ∀ w ∈ LinearMap.ker φ, ρ₁.act g w ∈ LinearMap.ker φ := by
    intro g w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [heq g w, hw, map_zero]
  rcases h₁.2 (LinearMap.ker φ) hker_inv with hbot | htop
  · right
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
    refine ⟨hinj, ?_⟩
    have hrange_inv : ∀ g : G, ∀ y ∈ LinearMap.range φ, ρ₂.act g y ∈ LinearMap.range φ := by
      rintro g _ ⟨x, rfl⟩
      exact ⟨ρ₁.act g x, heq g x⟩
    have hrange_ne : LinearMap.range φ ≠ ⊥ := by
      rcases h₁.1 with ⟨a, b, hab⟩
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hφne : φ (a - b) ≠ 0 := fun h0 => hne (hinj (by rw [h0, map_zero]))
      intro hbot_r
      apply hφne
      have hmem : φ (a - b) ∈ (⊥ : Submodule F V₂) := hbot_r ▸ LinearMap.mem_range_self φ (a - b)
      simpa using hmem
    rcases h₂.2 (LinearMap.range φ) hrange_inv with hbot_r | htop_r
    · exact absurd hbot_r hrange_ne
    · exact LinearMap.range_eq_top.mp htop_r
  · left
    exact LinearMap.ker_eq_top.mp htop

/-- **Schur Scalar Lemma:** An equivariant endomorphism of an irreducible representation having
an eigenvalue `c : F` must equal `c • LinearMap.id`. -/
theorem schur_lemma_scalar_of_eigenvalue {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {ρ : LinearRep G F V} (hρ : IsIrreducibleRep ρ)
    (φ : V →ₗ[F] V) (heq : IsEquivariant ρ ρ φ) (c : F)
    (heig : ∃ v : V, v ≠ 0 ∧ φ v = c • v) : φ = c • LinearMap.id := by
  let ψ : V →ₗ[F] V := φ - c • LinearMap.id
  have hψeq : IsEquivariant ρ ρ ψ := by
    intro g v
    simp [ψ, heq g v, map_smul]
  rcases schur_lemma_ker_or_bijective hρ hρ ψ hψeq with h0 | hbij
  · exact sub_eq_zero.mp h0
  · exfalso
    rcases heig with ⟨v, hv0, hv⟩
    have hψv : ψ v = 0 := by simp [ψ, hv]
    exact hv0 (hbij.1 (by rw [hψv, map_zero]))

/-- A complete system of `K` pairwise orthogonal symmetric idempotent projectors `P k` in
`ℚ^{N × N}` (modeling the central isotypic projectors of a Wedderburn decomposition). -/
structure OrthoIdempotentDecomp (N K : Nat) (P : Fin K → Matrix (Fin N) (Fin N) ℚ) : Prop where
  -- Each projector is symmetric.
  symm : ∀ k : Fin K, (P k).IsSymm
  -- Each projector is idempotent.
  idemp : ∀ k : Fin K, P k * P k = P k
  -- Distinct projectors are pairwise orthogonal.
  ortho : ∀ j k : Fin K, j ≠ k → P j * P k = 0
  -- Projectors sum to the identity matrix.
  sum_eq_one : ∑ k : Fin K, P k = 1

/-- **Wedderburn Orthogonal Block-Diagonalization (`RTAL '13` / `GP '04`):** Any symmetric matrix `M`
commuting with a complete orthogonal symmetric idempotent decomposition `{P k}` splits as
`M = ∑ k, P k * M * P k`, and `M` is PSD iff each block `P k * M * P k` is PSD. -/
theorem wedderburn_block_diagonalize_psd {N K : Nat}
    {P : Fin K → Matrix (Fin N) (Fin N) ℚ} (hP : OrthoIdempotentDecomp N K P)
    {M : Matrix (Fin N) (Fin N) ℚ} (hMsymm : M.IsSymm)
    (hcomm : ∀ k : Fin K, M * P k = P k * M) :
    (M = ∑ k : Fin K, P k * M * P k) ∧
    (∀ k : Fin K, (P k * M * P k).IsSymm) ∧
    (PSDMatrix N M ↔ ∀ k : Fin K, PSDMatrix N (P k * M * P k)) := by
  have hsplit : M = ∑ k : Fin K, P k * M * P k := by
    calc
      M = (∑ k : Fin K, P k) * M := by rw [hP.sum_eq_one, Matrix.one_mul]
      _ = ∑ k : Fin K, P k * M := Matrix.sum_mul _ _ _
      _ = ∑ k : Fin K, (P k * P k) * M := by
          refine Finset.sum_congr rfl fun k _ => by rw [hP.idemp k]
      _ = ∑ k : Fin K, P k * (P k * M) := by
          refine Finset.sum_congr rfl fun k _ => Matrix.mul_assoc _ _ _
      _ = ∑ k : Fin K, P k * M * P k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc
            P k * (P k * M) = P k * (M * P k) := by rw [hcomm k]
            _ = P k * M * P k := (Matrix.mul_assoc _ _ _).symm
  have hsymm_blocks : ∀ k : Fin K, (P k * M * P k).IsSymm := by
    intro k
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (hP.symm k).eq, hMsymm.eq,
      Matrix.mul_assoc]
  refine ⟨hsplit, hsymm_blocks, ?_⟩
  constructor
  · intro hPSD k
    refine ⟨hsymm_blocks k, fun v => ?_⟩
    have hPeq : (P k)ᵀ = P k := (hP.symm k).eq
    calc
      0 ≤ dotProduct (P k *ᵥ v) (M *ᵥ (P k *ᵥ v)) := hPSD.2 (P k *ᵥ v)
      _ = dotProduct v (((P k)ᵀ * M * P k) *ᵥ v) := (dotProduct_conj_mulVec (P k) M v).symm
      _ = dotProduct v ((P k * M * P k) *ᵥ v) := by rw [hPeq]
  · intro hblocks
    refine ⟨hMsymm, fun v => ?_⟩
    have hval : dotProduct v (M *ᵥ v) = ∑ k : Fin K, dotProduct v ((P k * M * P k) *ᵥ v) := by
      nth_rw 1 [hsplit]
      rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [hval]
    exact Finset.sum_nonneg fun k _ => (hblocks k).2 v

/-- Rational PSD predicate on finite product indices `Fin m × Fin d`. -/
def PSDMatrixProd (m d : Nat) (M : Matrix (Fin m × Fin d) (Fin m × Fin d) ℚ) : Prop :=
  M.IsSymm ∧ ∀ v : Fin m × Fin d → ℚ, 0 ≤ dotProduct v (M *ᵥ v)

/-- **Schur Multiplicity Collapse (`RTAL '13`):** On an isotypic block of multiplicity `m` and
Specht/irrep dimension `d > 0`, a block-diagonal invariant Gram matrix `A ⊗ₖ I_d` is PSD on
`(m · d)` coordinates iff the compressed `m × m` matrix `A` is PSD. -/
theorem schur_multiplicity_kron_psd_iff {m d : Nat} (hd : 0 < d)
    (A : Matrix (Fin m) (Fin m) ℚ) :
    PSDMatrixProd m d (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℚ)) ↔ PSDMatrix m A := by
  have hquad : ∀ v : Fin m × Fin d → ℚ,
      dotProduct v ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℚ)) *ᵥ v) =
        ∑ j : Fin d, dotProduct (fun i => v (i, j)) (A *ᵥ (fun i => v (i, j))) := by
    intro v
    unfold dotProduct Matrix.mulVec
    calc
      ∑ p : Fin m × Fin d, v p * ∑ q : Fin m × Fin d,
          (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℚ)) p q * v q
          = ∑ i₁ : Fin m, ∑ j₁ : Fin d, v (i₁, j₁) *
              ∑ i₂ : Fin m, ∑ j₂ : Fin d,
                (A i₁ i₂ * (if j₁ = j₂ then (1 : ℚ) else 0)) * v (i₂, j₂) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => ?_
              rw [Fintype.sum_prod_type
                (f := fun q : Fin m × Fin d =>
                  (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℚ)) (i₁, j₁) q * v q)]
              simp [Matrix.kronecker, Matrix.one_apply]
      _ = ∑ j₁ : Fin d, ∑ i₁ : Fin m, v (i₁, j₁) * ∑ i₂ : Fin m, A i₁ i₂ * v (i₂, j₁) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₁ _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            have hinner :
                (∑ j₂ : Fin d, (A i₁ i₂ * (if j₁ = j₂ then (1 : ℚ) else 0)) * v (i₂, j₂)) =
                  A i₁ i₂ * v (i₂, j₁) := by
              rw [Finset.sum_eq_single j₁]
              · simp
              · intro j₂ _ hne
                simp [hne.symm]
              · intro hmem
                exact absurd (Finset.mem_univ j₁) hmem
            exact hinner
  have hsymm_iff : (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℚ)).IsSymm ↔ A.IsSymm := by
    constructor
    · intro h
      ext i₁ i₂
      let j0 : Fin d := ⟨0, hd⟩
      have hij := congrFun (congrFun h.eq (i₁, j0)) (i₂, j0)
      simpa [Matrix.transpose_apply, Matrix.kronecker] using hij
    · intro h
      rw [Matrix.IsSymm]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      have hA := congrFun (congrFun h.eq i₁) i₂
      simp [Matrix.transpose_apply, Matrix.kronecker, Matrix.one_apply, eq_comm]
      have hAe : A i₂ i₁ = A i₁ i₂ := by simpa [Matrix.transpose_apply] using hA
      rw [hAe]
  constructor
  · rintro ⟨hs, hpos⟩
    refine ⟨hsymm_iff.mp hs, fun u => ?_⟩
    let j0 : Fin d := ⟨0, hd⟩
    let v : Fin m × Fin d → ℚ := fun ⟨i, j⟩ => if j = j0 then u i else 0
    have hv := hpos v
    rw [hquad v] at hv
    have hsingle :
        (∑ j : Fin d, dotProduct (fun i => v (i, j)) (A *ᵥ (fun i => v (i, j)))) =
          dotProduct u (A *ᵥ u) := by
      rw [Finset.sum_eq_single j0]
      · simp [v]
      · intro j _ hne
        simp [v, hne, dotProduct]
      · intro hmem
        exact absurd (Finset.mem_univ j0) hmem
    rwa [hsingle] at hv
  · rintro ⟨hs, hpos⟩
    refine ⟨hsymm_iff.mpr hs, fun v => ?_⟩
    rw [hquad v]
    exact Finset.sum_nonneg fun j _ => hpos fun i => v (i, j)

/-- Concrete `S_3`-invariant degree-`1` Gram matrix `M(a, b) = (a - b) I_3 + b J_3` over `ℚ`. -/
def s3Degree1Gram (a b : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => if i = j then a else b

/-- Orthogonal isotypic projectors for `S_3` on `ℚ^3`: `k = 0` gives the `1`-dimensional trivial
Specht block `[3]` (`(1/3) J_3`), and `k = 1` gives the `2`-dimensional standard Specht block
`[2, 1]` (`I_3 - (1/3) J_3`). -/
def s3IsotypicProjector (k : Fin 2) : Matrix (Fin 3) (Fin 3) ℚ :=
  if k = 0 then Matrix.of fun _ _ => (1 : ℚ) / 3
  else Matrix.of fun i j => if i = j then (2 : ℚ) / 3 else -(1 : ℚ) / 3

/-- The two `S_3` Specht projectors on `ℚ^3` form a complete orthogonal symmetric idempotent
decomposition. -/
theorem s3IsotypicProjector_decomp : OrthoIdempotentDecomp 3 2 s3IsotypicProjector := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [s3IsotypicProjector]
  · intro k
    fin_cases k <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [s3IsotypicProjector, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · intro j k hne
    fin_cases j <;> fin_cases k
    · exact absurd rfl hne
    · ext i l
      fin_cases i <;> fin_cases l <;>
        simp [s3IsotypicProjector, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · ext i l
      fin_cases i <;> fin_cases l <;>
        simp [s3IsotypicProjector, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · exact absurd rfl hne
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, s3IsotypicProjector, Matrix.one_apply] <;> norm_num

/-- `s3Degree1Gram a b` is symmetric. -/
theorem s3Degree1Gram_isSymm (a b : ℚ) : (s3Degree1Gram a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s3Degree1Gram]

/-- `s3Degree1Gram a b` commutes with both `S_3` isotypic projectors. -/
theorem s3Degree1Gram_comm (a b : ℚ) (k : Fin 2) :
    s3Degree1Gram a b * s3IsotypicProjector k = s3IsotypicProjector k * s3Degree1Gram a b := by
  fin_cases k <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [s3Degree1Gram, s3IsotypicProjector, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Exact spectral block-diagonalization of `s3Degree1Gram a b` into the `[3]` trivial block
(eigenvalue `a + 2b`) and the `[2, 1]` standard block (eigenvalue `a - b`). -/
theorem s3Degree1Gram_spectral_blocks (a b : ℚ) :
    s3IsotypicProjector 0 * s3Degree1Gram a b * s3IsotypicProjector 0 =
      (a + 2 * b) • s3IsotypicProjector 0 ∧
    s3IsotypicProjector 1 * s3Degree1Gram a b * s3IsotypicProjector 1 =
      (a - b) • s3IsotypicProjector 1 ∧
    s3Degree1Gram a b =
      (a + 2 * b) • s3IsotypicProjector 0 + (a - b) • s3IsotypicProjector 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s3Degree1Gram, s3IsotypicProjector, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s3Degree1Gram, s3IsotypicProjector, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s3Degree1Gram, s3IsotypicProjector] <;> ring

/-- Wedderburn block-diagonalization reduces `3 × 3` PSDness of `s3Degree1Gram a b` to two scalar
linear inequalities `0 ≤ a + 2b` (trivial Specht `[3]`) and `0 ≤ a - b` (standard `[2, 1]`). -/
theorem s3_gram_wedderburn_psd_iff (a b : ℚ) :
    PSDMatrix 3 (s3Degree1Gram a b) ↔ 0 ≤ a + 2 * b ∧ 0 ≤ a - b := by
  have hspec := s3Degree1Gram_spectral_blocks a b
  have hwed := (wedderburn_block_diagonalize_psd s3IsotypicProjector_decomp
    (s3Degree1Gram_isSymm a b) (s3Degree1Gram_comm a b)).2.2
  constructor
  · intro hPSD
    have h0 := (hwed.mp hPSD) 0
    have h1 := (hwed.mp hPSD) 1
    rw [hspec.1] at h0
    rw [hspec.2.1] at h1
    have htriv : 0 ≤ a + 2 * b := by
      let u : Fin 3 → ℚ := fun _ => 1
      have hq := h0.2 u
      have hval : dotProduct u (((a + 2 * b) • s3IsotypicProjector 0) *ᵥ u) = 3 * (a + 2 * b) := by
        simp [dotProduct, Matrix.mulVec, u, s3IsotypicProjector, Fin.sum_univ_three]
        ring
      linarith
    have hstd : 0 ≤ a - b := by
      let u : Fin 3 → ℚ := fun i => if i = 0 then (1 : ℚ) else if i = 1 then -1 else 0
      have hq := h1.2 u
      have hval : dotProduct u (((a - b) • s3IsotypicProjector 1) *ᵥ u) = 2 * (a - b) := by
        simp [dotProduct, Matrix.mulVec, u, s3IsotypicProjector, Fin.sum_univ_three]
        ring
      linarith
    exact ⟨htriv, hstd⟩
  · rintro ⟨h0, h1⟩
    refine hwed.mpr fun k => ?_
    fin_cases k
    · change PSDMatrix 3 (s3IsotypicProjector 0 * s3Degree1Gram a b * s3IsotypicProjector 0)
      rw [hspec.1]
      refine ⟨(s3IsotypicProjector_decomp.symm 0).smul _, fun v => ?_⟩
      have hq : dotProduct v (((a + 2 * b) • s3IsotypicProjector 0) *ᵥ v) =
          ((a + 2 * b) / 3) * ((v 0 + v 1 + v 2) * (v 0 + v 1 + v 2)) := by
        simp [dotProduct, Matrix.mulVec, s3IsotypicProjector, Fin.sum_univ_three]
        ring
      rw [hq]
      exact mul_nonneg (by linarith) (mul_self_nonneg _)
    · change PSDMatrix 3 (s3IsotypicProjector 1 * s3Degree1Gram a b * s3IsotypicProjector 1)
      rw [hspec.2.1]
      refine ⟨(s3IsotypicProjector_decomp.symm 1).smul _, fun v => ?_⟩
      have hq : dotProduct v (((a - b) • s3IsotypicProjector 1) *ᵥ v) =
          ((a - b) / 3) * ((v 0 - v 1) * (v 0 - v 1) + (v 1 - v 2) * (v 1 - v 2) +
            (v 2 - v 0) * (v 2 - v 0)) := by
        simp [dotProduct, Matrix.mulVec, s3IsotypicProjector, Fin.sum_univ_three]
        ring
      rw [hq]
      refine mul_nonneg (by linarith) ?_
      nlinarith [mul_self_nonneg (v 0 - v 1), mul_self_nonneg (v 1 - v 2), mul_self_nonneg (v 2 - v 0)]

/-- Choice-free `decide` witness (with cleared integer denominators) verifying the `S_3` Gram
block eigenvalues at critical boundary points `(1, -1/2)` (both blocks `≥ 0`), `(1, -2/3)`
(`[3]` fails `< 0`), and `(1, 3/2)` (`[2, 1]` fails `< 0`). -/
theorem s3_gram_block_eigenvalue_witness_int :
    ((2 * (1 : Int) + 2 * (-1) = 0 ∧ 2 * (1 : Int) - (-1) = 3) ∧
     (3 * (1 : Int) + 2 * (-2) = -1) ∧
     (2 * (1 : Int) - 3 = -1)) := by
  decide

/-- Rational corollary verifying exact block eigenvalues for `s3Degree1Gram` at `(1, -1/2)`,
`(1, -2/3)`, and `(1, 3/2)`. -/
theorem s3_gram_block_eigenvalue_witness :
    ((1 : ℚ) + 2 * (-(1 : ℚ) / 2) = 0 ∧ (1 : ℚ) - (-(1 : ℚ) / 2) = 3 / 2) ∧
    ((1 : ℚ) + 2 * (-(2 : ℚ) / 3) = -1 / 3) ∧
    ((1 : ℚ) - (3 : ℚ) / 2 = -1 / 2) := by
  have hw := s3_gram_block_eigenvalue_witness_int
  norm_num

/-! ## Section 3: Young Partitions, Hook-Length Specht Dimensions, and `RSST '18` Stabilization -/

/-- Check whether a list of positive integers is weakly decreasing (`λ₁ ≥ λ₂ ≥ ... ≥ 1`). -/
def isPartitionList : List Nat → Bool
  | [] => true
  | [a] => decide (0 < a)
  | a :: b :: rest => decide (b ≤ a) && isPartitionList (b :: rest)

/-- In a valid `isPartitionList`, every entry is positive (`0 < a`). -/
theorem pos_of_isPartitionList : ∀ (ps : List Nat), isPartitionList ps = true →
    ∀ a ∈ ps, 0 < a := by
  intro ps
  induction ps with
  | nil => intro _ a ha; cases ha
  | cons x rest ih =>
      intro hps a ha
      cases rest with
      | nil =>
          simp only [isPartitionList, decide_eq_true_eq] at hps
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact hps
          · cases hmem
      | cons y ys =>
          simp only [isPartitionList, Bool.and_eq_true, decide_eq_true_eq] at hps
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact Nat.lt_of_lt_of_le (ih hps.2 y List.mem_cons_self) hps.1
          · exact ih hps.2 a hmem

/-- In a valid `isPartitionList (a :: rest)`, `a` dominates every element of `rest`. -/
theorem head_ge_of_isPartitionList : ∀ {a : Nat} {rest : List Nat},
    isPartitionList (a :: rest) = true → ∀ b ∈ rest, b ≤ a := by
  intro a rest hps b hb
  induction rest generalizing a with
  | nil => cases hb
  | cons x xs ih =>
      simp only [isPartitionList, Bool.and_eq_true, decide_eq_true_eq] at hps
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact hps.1
      · exact Nat.le_trans (ih hps.2 hmem) hps.1

/-- The tail of a valid `isPartitionList` is also a valid `isPartitionList`. -/
theorem tail_isPartitionList : ∀ {a : Nat} {rest : List Nat},
    isPartitionList (a :: rest) = true → isPartitionList rest = true := by
  intro a rest hps
  cases rest with
  | nil => rfl
  | cons x xs =>
      simp only [isPartitionList, Bool.and_eq_true] at hps
      exact hps.2

/-- A Young integer partition `λ ⊢ n` of `n` as a weakly decreasing list of positive parts
summing to `n`. -/
structure YoungPartition (n : Nat) where
  -- Weakly decreasing list of positive row lengths.
  parts : List Nat
  -- Predicate certifying weakly decreasing positive rows.
  valid : isPartitionList parts = true
  -- Sum of row lengths equals `n`.
  sum_eq : parts.sum = n
  deriving DecidableEq, Repr

/-- Extensionality for `YoungPartition n`. -/
theorem YoungPartition.ext {n : Nat} {μ ν : YoungPartition n} (h : μ.parts = ν.parts) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Heterogeneous equality helper for `YoungPartition` across equal indices. -/
private theorem youngPartition_heq_of_parts {a b : Nat} {x : YoungPartition a} {y : YoungPartition b}
    (h1 : a = b) (h2 : x.parts = y.parts) : HEq x y := by
  subst h1
  exact heq_of_eq (YoungPartition.ext h2)

/-- Every part of a `YoungPartition n` is positive. -/
theorem YoungPartition.pos_of_mem {n : Nat} (μ : YoungPartition n) {a : Nat} (ha : a ∈ μ.parts) :
    0 < a :=
  pos_of_isPartitionList μ.parts μ.valid a ha

/-- Every part of a `YoungPartition n` is at most its first row `μ.parts.headD 0`. -/
theorem YoungPartition.le_headD {n : Nat} (μ : YoungPartition n) {a : Nat} (ha : a ∈ μ.parts) :
    a ≤ μ.parts.headD 0 := by
  cases hp : μ.parts with
  | nil => rw [hp] at ha; cases ha
  | cons x rest =>
      rw [hp] at ha
      rcases List.mem_cons.mp ha with rfl | hr
      · exact Nat.le_refl _
      · exact head_ge_of_isPartitionList (by simpa [hp] using μ.valid) a hr

/-- The first row `μ.parts.headD 0` is at most `n`. -/
theorem YoungPartition.headD_le {n : Nat} (μ : YoungPartition n) : μ.parts.headD 0 ≤ n := by
  cases hp : μ.parts with
  | nil => simp
  | cons x rest =>
      have hs : (x :: rest).sum = n := by rw [← hp]; exact μ.sum_eq
      simp only [List.headD_cons]
      have : x ≤ x + rest.sum := Nat.le_add_right _ _
      simpa [List.sum_cons] using this.trans (le_of_eq hs)

/-- Structurally recursive partition generator bounded by `fuel`, `maxPart`, and `target`. -/
def partitionsBoundedFuel : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, m + 1, k + 1 =>
      (if m + 1 ≤ k + 1 then (partitionsBoundedFuel fuel (m + 1) (k + 1 - (m + 1))).map ((m + 1) :: ·)
        else []) ++
      partitionsBoundedFuel fuel m (k + 1)

/-- Computable raw partition list for `n` via `partitionsBoundedFuel`. -/
def partsRaw (n : Nat) : List (List Nat) :=
  partitionsBoundedFuel (2 * n + 1) n n

/-- Computable hook length on a raw partition list `ps` at `(i, j)`. -/
def hookLengthAtRaw (ps : List Nat) (i j : Nat) : Nat :=
  (ps.getD i 0 - j) + ((ps.filter (fun p => decide (j < p))).length - i) - 1

/-- Computable Frame–Robinson–Thrall Specht dimension on a raw partition list `ps` of `n`. -/
def spechtDimRaw (n : Nat) (ps : List Nat) : Nat :=
  let cells := (List.range ps.length).flatMap fun i =>
    (List.range (ps.getD i 0)).map fun j => (i, j)
  Nat.factorial n / (cells.map fun ij => hookLengthAtRaw ps ij.1 ij.2).prod

/-- Computable tail weight `n - λ₁` on a raw partition list `ps` of `n`. -/
def tailWeightRaw (n : Nat) (ps : List Nat) : Nat :=
  n - ps.headD 0

/-- Every list emitted by `partitionsBoundedFuel fuel m k` is a valid partition summing to `k` with
parts at most `m`. -/
theorem mem_partitionsBoundedFuel_sound : ∀ fuel m k : Nat, ∀ ps ∈ partitionsBoundedFuel fuel m k,
    isPartitionList ps = true ∧ ps.sum = k ∧ ∀ a ∈ ps, a ≤ m := by
  intro fuel
  induction fuel with
  | zero => intro m k ps hps; simp [partitionsBoundedFuel] at hps
  | succ fuel ih =>
      intro m k ps hps
      cases k with
      | zero =>
          simp only [partitionsBoundedFuel, List.mem_singleton] at hps
          subst hps
          exact ⟨rfl, rfl, fun _ h => nomatch h⟩
      | succ k =>
          cases m with
          | zero => simp [partitionsBoundedFuel] at hps
          | succ m =>
              rw [partitionsBoundedFuel, List.mem_append] at hps
              rcases hps with hleft | hright
              · by_cases hle : m + 1 ≤ k + 1
                · simp only [hle, ↓reduceIte, List.mem_map] at hleft
                  rcases hleft with ⟨tail, htail, rfl⟩
                  obtain ⟨ht_val, ht_sum, ht_le⟩ := ih (m + 1) (k + 1 - (m + 1)) tail htail
                  have hval : isPartitionList ((m + 1) :: tail) = true := by
                    cases tail with
                    | nil => simp [isPartitionList]
                    | cons y ys =>
                        simp only [isPartitionList, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨ht_le y List.mem_cons_self, ht_val⟩
                  refine ⟨hval, ?_, ?_⟩
                  · simp only [List.sum_cons, ht_sum]
                    omega
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | hr
                    · exact Nat.le_refl _
                    · exact ht_le a hr
                · simp [hle] at hleft
              · obtain ⟨hr_val, hr_sum, hr_le⟩ := ih m (k + 1) ps hright
                exact ⟨hr_val, hr_sum, fun a ha => Nat.le_trans (hr_le a ha) (Nat.le_succ m)⟩

/-- Completeness of `partitionsBoundedFuel fuel m k` whenever `m + k < fuel`. -/
theorem mem_partitionsBoundedFuel_complete : ∀ fuel m k : Nat, m + k < fuel →
    ∀ ps : List Nat, isPartitionList ps = true → ps.sum = k → (∀ a ∈ ps, a ≤ m) →
    ps ∈ partitionsBoundedFuel fuel m k := by
  intro fuel
  induction fuel with
  | zero => intro m k hlt; omega
  | succ fuel ih =>
      intro m k hlt ps hval hsum hle
      cases k with
      | zero =>
          have hnil : ps = [] := by
            cases ps with
            | nil => rfl
            | cons x xs =>
                have hpos := pos_of_isPartitionList (x :: xs) hval x List.mem_cons_self
                simp only [List.sum_cons] at hsum
                omega
          subst hnil
          simp [partitionsBoundedFuel]
      | succ k =>
          cases m with
          | zero =>
              exfalso
              cases ps with
              | nil => simp at hsum
              | cons x xs =>
                  have hx := hle x List.mem_cons_self
                  have hpos := pos_of_isPartitionList (x :: xs) hval x List.mem_cons_self
                  omega
          | succ m =>
              rw [partitionsBoundedFuel, List.mem_append]
              cases ps with
              | nil => simp at hsum
              | cons x xs =>
                  have hx_le := hle x List.mem_cons_self
                  by_cases hxm : x = m + 1
                  · subst hxm
                    left
                    have hle_k : m + 1 ≤ k + 1 := by
                      simp only [List.sum_cons] at hsum
                      omega
                    simp only [hle_k, ↓reduceIte]
                    refine List.mem_map.mpr ⟨xs, ?_, rfl⟩
                    refine ih (m + 1) (k + 1 - (m + 1)) (by omega) xs
                      (tail_isPartitionList hval) (by simp only [List.sum_cons] at hsum; omega)
                      fun b hb => head_ge_of_isPartitionList hval b hb
                  · right
                    refine ih m (k + 1) (by omega) (x :: xs) hval hsum fun b hb => ?_
                    rcases List.mem_cons.mp hb with rfl | hmem
                    · omega
                    · have hb_le := head_ge_of_isPartitionList hval b hmem
                      omega

/-- `partitionsBoundedFuel fuel m k` has no duplicate partitions. -/
theorem nodup_partitionsBoundedFuel : ∀ fuel m k : Nat, (partitionsBoundedFuel fuel m k).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro m k; simp [partitionsBoundedFuel]
  | succ fuel ih =>
      intro m k
      cases k with
      | zero => simp [partitionsBoundedFuel]
      | succ k =>
          cases m with
          | zero => simp [partitionsBoundedFuel]
          | succ m =>
              rw [partitionsBoundedFuel, List.nodup_append]
              refine ⟨?_, ih m (k + 1), ?_⟩
              · by_cases hle : m + 1 ≤ k + 1
                · simp only [hle, ↓reduceIte]
                  exact (ih (m + 1) (k + 1 - (m + 1))).map (fun a b h => (List.cons.inj h).2)
                · simp [hle]
              · intro ps h1 ps2 h2 heq
                subst heq
                by_cases hle : m + 1 ≤ k + 1
                · simp only [hle, ↓reduceIte, List.mem_map] at h1
                  rcases h1 with ⟨_, _, rfl⟩
                  have hm := (mem_partitionsBoundedFuel_sound fuel m (k + 1) _ h2).2.2
                    (m + 1) List.mem_cons_self
                  omega
                · simp [hle] at h1

/-- Computable list of all `YoungPartition n` for any `n : Nat`. -/
def partitionsOf (n : Nat) : List (YoungPartition n) :=
  (partsRaw n).attach.map fun ⟨ps, hps⟩ =>
    ⟨ps, (mem_partitionsBoundedFuel_sound (2 * n + 1) n n ps hps).1,
      (mem_partitionsBoundedFuel_sound (2 * n + 1) n n ps hps).2.1⟩

/-- Every `μ : YoungPartition n` appears in `partitionsOf n`. -/
theorem mem_partitionsOf (n : Nat) (μ : YoungPartition n) : μ ∈ partitionsOf n := by
  unfold partitionsOf partsRaw
  have hmem : μ.parts ∈ partitionsBoundedFuel (2 * n + 1) n n :=
    mem_partitionsBoundedFuel_complete (2 * n + 1) n n (by omega) μ.parts μ.valid μ.sum_eq
      fun a ha => le_trans (μ.le_headD ha) μ.headD_le
  exact List.mem_map.mpr ⟨⟨μ.parts, hmem⟩, List.mem_attach _ _, YoungPartition.ext rfl⟩

/-- `partitionsOf n` has no duplicate `YoungPartition n` entries. -/
theorem nodup_partitionsOf (n : Nat) : (partitionsOf n).Nodup := by
  unfold partitionsOf partsRaw
  refine List.Nodup.map ?_ (List.nodup_attach.mpr (nodup_partitionsBoundedFuel (2 * n + 1) n n))
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have heq : a = b := congrArg YoungPartition.parts hab
  subst heq
  rfl

/-- Number of boxes in column `j` of a Young partition `λ`. -/
def YoungPartition.colCount {n : Nat} (μ : YoungPartition n) (j : Nat) : Nat :=
  (μ.parts.filter (fun p => decide (j < p))).length

/-- Enumerate all diagram coordinates `(i, j)` of `λ` (`0 ≤ i < parts.length`, `0 ≤ j < parts[i]`). -/
def YoungPartition.cells {n : Nat} (μ : YoungPartition n) : List (Nat × Nat) :=
  (List.range μ.parts.length).flatMap fun i =>
    (List.range (μ.parts.getD i 0)).map fun j => (i, j)

/-- Hook length `h_λ(i, j) = (λ_i - j) + (λ'_j - i) - 1` at cell `(i, j)`. -/
def YoungPartition.hookLengthAt {n : Nat} (μ : YoungPartition n) (i j : Nat) : Nat :=
  (μ.parts.getD i 0 - j) + (μ.colCount j - i) - 1

/-- Product of all hook lengths across the Young diagram of `λ`. -/
def YoungPartition.hookProduct {n : Nat} (μ : YoungPartition n) : Nat :=
  (μ.cells.map fun ij => μ.hookLengthAt ij.1 ij.2).prod

/-- Frame–Robinson–Thrall Specht module dimension `f^λ = n! / ∏_{(i,j) ∈ λ} h_λ(i, j)`. -/
def YoungPartition.spechtDim {n : Nat} (μ : YoungPartition n) : Nat :=
  Nat.factorial n / μ.hookProduct

/-- `μ.spechtDim` coincides with `spechtDimRaw n μ.parts`. -/
theorem YoungPartition.spechtDim_eq_raw {n : Nat} (μ : YoungPartition n) :
    μ.spechtDim = spechtDimRaw n μ.parts := rfl

/-- Helper: every element `i' ≤ i` in a weakly decreasing `isPartitionList` satisfies `parts[i] ≤ parts[i']`. -/
private theorem getD_ge_of_le_isPartitionList : ∀ (ps : List Nat), isPartitionList ps = true →
    ∀ {i' i : Nat}, i' ≤ i → i < ps.length → ps.getD i 0 ≤ ps.getD i' 0 := by
  intro ps hps
  induction ps with
  | nil => intro i' i _ hi; simp at hi
  | cons x rest ih =>
      intro i' i hle hi
      cases i' with
      | zero =>
          cases i with
          | zero => exact Nat.le_refl _
          | succ i1 =>
              have hi1 : i1 < rest.length := by simpa using hi
              have hmem : rest.getD i1 0 ∈ rest := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
                exact List.getElem_mem hi1
              exact head_ge_of_isPartitionList hps _ hmem
      | succ i1' =>
          cases i with
          | zero => omega
          | succ i1 =>
              simp only [List.getD_cons_succ]
              exact ih (tail_isPartitionList hps) (Nat.le_of_succ_le_succ hle) (by simpa using hi)

/-- In any `isPartitionList`, if `j < ps.getD i 0` and `i < ps.length`, then `(ps.filter (j < ·)).length ≥ i + 1`. -/
private theorem colCount_ge_succ_of_cell : ∀ (ps : List Nat), isPartitionList ps = true →
    ∀ {i j : Nat}, i < ps.length → j < ps.getD i 0 →
    i + 1 ≤ (ps.filter (fun p => decide (j < p))).length := by
  intro ps hps
  induction ps with
  | nil => intro i _ hi _; simp at hi
  | cons x rest ih =>
      intro i j hi hj
      cases i with
      | zero =>
          simp only [List.getD_cons_zero] at hj
          simp [List.filter_cons, hj]
      | succ i1 =>
          simp only [List.getD_cons_succ] at hj
          have hx_ge : rest.getD i1 0 ≤ x :=
            getD_ge_of_le_isPartitionList (x :: rest) hps (Nat.zero_le (i1 + 1)) hi
          have hxj : decide (j < x) = true := decide_eq_true (Nat.lt_of_lt_of_le hj hx_ge)
          simp only [List.filter_cons, hxj, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ (ih (tail_isPartitionList hps) (by simpa using hi) hj)

/-- Every diagram cell `(i, j) ∈ μ.cells` has strictly positive hook length `1 ≤ μ.hookLengthAt i j`. -/
theorem YoungPartition.hookLengthAt_pos {n : Nat} (μ : YoungPartition n) {i j : Nat}
    (hij : (i, j) ∈ μ.cells) : 1 ≤ μ.hookLengthAt i j := by
  unfold YoungPartition.cells at hij
  rcases List.mem_flatMap.mp hij with ⟨i', hi', hinner⟩
  rcases List.mem_map.mp hinner with ⟨j', hj', heq⟩
  cases heq
  rw [List.mem_range] at hi' hj'
  have hcol := colCount_ge_succ_of_cell μ.parts μ.valid hi' hj'
  unfold YoungPartition.hookLengthAt YoungPartition.colCount
  omega

/-- Every Young partition has positive hook-length product `0 < μ.hookProduct`. -/
theorem YoungPartition.hookProduct_pos {n : Nat} (μ : YoungPartition n) : 0 < μ.hookProduct := by
  unfold YoungPartition.hookProduct
  have hprod : ∀ xs : List Nat, (∀ h ∈ xs, 0 < h) → 0 < xs.prod := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a rest ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hxs a List.mem_cons_self)
          (ih fun x hx => hxs x (List.mem_cons_of_mem _ hx))
  refine hprod _ fun h hh => ?_
  rcases List.mem_map.mp hh with ⟨ij, hij, rfl⟩
  exact μ.hookLengthAt_pos hij

/-- Tail weight `n - λ₁ = ∑_{i ≥ 2} λ_i` of a Young partition `λ ⊢ n` (boxes below the first row). -/
def YoungPartition.tailWeight {n : Nat} (μ : YoungPartition n) : Nat :=
  n - μ.parts.headD 0

/-- `μ.tailWeight` coincides with `tailWeightRaw n μ.parts`. -/
theorem YoungPartition.tailWeight_eq_raw {n : Nat} (μ : YoungPartition n) :
    μ.tailWeight = tailWeightRaw n μ.parts := rfl

/-- Tail weight equals the sum of all rows after row 1 (`μ.parts.tail.sum`). -/
theorem YoungPartition.tailWeight_eq_tail_sum {n : Nat} (μ : YoungPartition n) :
    μ.tailWeight = μ.parts.tail.sum := by
  unfold YoungPartition.tailWeight
  cases hp : μ.parts with
  | nil =>
      have h0 : n = 0 := by rw [← μ.sum_eq, hp]; rfl
      subst h0; simp
  | cons x rest =>
      have hs : x + rest.sum = n := by simpa [hp] using μ.sum_eq
      simp only [List.headD_cons, List.tail_cons]
      omega

/-- Tail partition extracted by dropping the first row of `μ : YoungPartition n`. -/
def YoungPartition.tailPart {n : Nat} (μ : YoungPartition n) : YoungPartition μ.tailWeight where
  parts := μ.parts.tail
  valid := by
    cases hp : μ.parts with
    | nil => simp [isPartitionList]
    | cons x rest => simpa using tail_isPartitionList (by simpa [hp] using μ.valid)
  sum_eq := μ.tailWeight_eq_tail_sum.symm

/-- Extend a smaller partition `τ ⊢ k` to a partition of `n` by prepending a top row `n - k`
whenever `2 * k ≤ n` (or `n = 0, k = 0`). -/
def YoungPartition.prependRow {n k : Nat} (τ : YoungPartition k) (hle : 2 * k ≤ n) :
    YoungPartition n where
  parts := if hn0 : n = 0 then [] else (n - k) :: τ.parts
  valid := by
    split_ifs with hn0
    · rfl
    · have htop_ge : τ.parts.headD 0 ≤ n - k := by
        have hk : τ.parts.headD 0 ≤ k := τ.headD_le
        omega
      have htop_pos : 0 < n - k := by omega
      cases hp : τ.parts with
      | nil => simp [isPartitionList, htop_pos]
      | cons y ys =>
          simp only [hp, List.headD_cons] at htop_ge
          simp only [isPartitionList, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨htop_ge, by simpa [hp] using τ.valid⟩
  sum_eq := by
    split_ifs with hn0
    · subst hn0; simp
    · simp only [List.sum_cons, τ.sum_eq]
      omega

/-- Total sum of `(k, τ)` tail pairs (`k ≤ t`, `τ ⊢ k`) for Raymond–Saunderson–Singh–Thomas
degree stabilization. -/
abbrev SmallTailPartition (t : Nat) : Type :=
  Σ k : Fin (t + 1), YoungPartition k.val

/-- **RSST '18 Partition-Tail Stabilization Bijection:** For every `n` and tail bound `t` with
`2 * t ≤ n`, prepending `n - k` gives an explicit bijection between bounded small partitions
`Σ k ≤ t, YoungPartition k` and `{ μ : YoungPartition n // μ.tailWeight ≤ t }`. Setting `t = d`
gives irrep stabilization at `n ≥ 2d`, and setting `t = 2d` gives degree-`2d` `SoS` irrep &
multiplicity stabilization at `n ≥ 4d`. -/
def rsst_tail_stabilization_bijection (n t : Nat) (hle : 2 * t ≤ n) :
    SmallTailPartition t ≃ { μ : YoungPartition n // μ.tailWeight ≤ t } where
  toFun := fun ⟨k, τ⟩ =>
    ⟨τ.prependRow (by have := Nat.lt_succ_iff.mp k.isLt; omega), by
      unfold YoungPartition.tailWeight YoungPartition.prependRow
      split_ifs with hn0
      · subst hn0; simp
      · simp only [List.headD_cons]
        have hk := Nat.lt_succ_iff.mp k.isLt
        omega⟩
  invFun := fun ⟨μ, htw⟩ =>
    ⟨⟨μ.tailWeight, Nat.lt_succ_of_le htw⟩, μ.tailPart⟩
  left_inv := by
    rintro ⟨k, τ⟩
    have hkv : k.val ≤ t := Nat.lt_succ_iff.mp k.isLt
    have hle_n : 2 * k.val ≤ n := by omega
    have hk_eq : (τ.prependRow hle_n).tailWeight = k.val := by
      unfold YoungPartition.tailWeight YoungPartition.prependRow
      split_ifs with hn0
      · subst hn0; omega
      · simp only [List.headD_cons]
        omega
    refine Sigma.ext (Fin.ext hk_eq) (youngPartition_heq_of_parts hk_eq ?_)
    dsimp only [YoungPartition.tailPart, YoungPartition.prependRow]
    split_ifs with hn0
    · subst hn0
      have hk0 : k.val = 0 := by omega
      cases hp : τ.parts with
      | nil => rfl
      | cons x xs =>
          have hx := τ.pos_of_mem (by rw [hp]; exact List.mem_cons_self)
          have hs := τ.sum_eq
          rw [hp, List.sum_cons] at hs
          omega
    · rfl
  right_inv := by
    rintro ⟨μ, htw⟩
    apply Subtype.ext
    apply YoungPartition.ext
    change (if n = 0 then [] else (n - μ.tailWeight) :: μ.parts.tail) = μ.parts
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]
      subst hn0
      cases hp : μ.parts with
      | nil => rfl
      | cons x xs =>
          have hx := μ.pos_of_mem (by rw [hp]; exact List.mem_cons_self)
          have hs := μ.sum_eq
          rw [hp, List.sum_cons] at hs
          omega
    · simp only [hn0, ↓reduceIte]
      cases hp : μ.parts with
      | nil =>
          have hs := μ.sum_eq
          rw [hp, List.sum_nil] at hs
          exact absurd hs.symm hn0
      | cons x rest =>
          have htw_val : μ.tailWeight = n - x := by simp [YoungPartition.tailWeight, hp]
          have hle_x : x ≤ n := by
            have := μ.headD_le
            simpa [hp] using this
          have hsub : n - (n - x) = x := by omega
          simp [htw_val, hsub]

/-- **RSST '18 Small-`n` Boundary Collision Contrast (`n ≤ 2d`):** Whenever `n < 2 * d`, any two
`d`-element subsets of `Fin n` (modeling degree-`d` monomial supports) are forced to overlap, so
disjoint orbit pairs (whose stabilization threshold is `n ≥ 4d`) strictly collide below `2d`. -/
theorem rsst_small_n_collision_of_le_two_d {n d : Nat} (_hd : 0 < d) (hlt : n < 2 * d)
    (A B : Finset (Fin n)) (hA : A.card = d) (hB : B.card = d) :
    (A ∩ B).Nonempty := by
  by_contra hdisj
  rw [Finset.not_nonempty_iff_eq_empty] at hdisj
  have hcard : (A ∪ B).card = A.card + B.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)
  have hle_univ : (A ∪ B).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
  omega

/-- Bridge linking raw partition computations to `(partitionsOf n)`. -/
theorem partitionsOf_map_parts (n : Nat) : (partitionsOf n).map YoungPartition.parts = partsRaw n := by
  unfold partitionsOf partsRaw
  rw [List.map_map]
  simp [Function.comp]

/-- Choice-free `decide` witness verifying Frame–Robinson–Thrall hook dimensions and Burnside
identity `∑ (f^λ)^2 = n!` on computable raw partitions for `S_3` (`[1, 2, 1]`, `1^2 + 2^2 + 1^2 = 6`)
and `S_4` (`[1, 3, 2, 3, 1]`, `1^2 + 3^2 + 2^2 + 3^2 + 1^2 = 24`). -/
theorem specht_s3_s4_hook_dim_burnside_raw_witness :
    (partsRaw 3).map (spechtDimRaw 3) = [1, 2, 1] ∧
    ((partsRaw 3).map (fun ps => (spechtDimRaw 3 ps) ^ 2)).sum = Nat.factorial 3 ∧
    (partsRaw 4).map (spechtDimRaw 4) = [1, 3, 2, 3, 1] ∧
    ((partsRaw 4).map (fun ps => (spechtDimRaw 4 ps) ^ 2)).sum = Nat.factorial 4 := by
  decide

/-- Lifted `YoungPartition` theorem for `S_3` and `S_4` hook dimensions and Burnside identity. -/
theorem specht_s3_s4_hook_dim_burnside_witness :
    (partitionsOf 3).map (fun μ => μ.spechtDim) = [1, 2, 1] ∧
    ((partitionsOf 3).map (fun μ => μ.spechtDim ^ 2)).sum = Nat.factorial 3 ∧
    (partitionsOf 4).map (fun μ => μ.spechtDim) = [1, 3, 2, 3, 1] ∧
    ((partitionsOf 4).map (fun μ => μ.spechtDim ^ 2)).sum = Nat.factorial 4 := by
  have h3 := partitionsOf_map_parts 3
  have h4 := partitionsOf_map_parts 4
  have hraw := specht_s3_s4_hook_dim_burnside_raw_witness
  have hm3 : (partitionsOf 3).map (fun μ => μ.spechtDim) = (partsRaw 3).map (spechtDimRaw 3) := by
    rw [← h3, List.map_map]; rfl
  have hs3 : ((partitionsOf 3).map (fun μ => μ.spechtDim ^ 2)) =
      (partsRaw 3).map (fun ps => (spechtDimRaw 3 ps) ^ 2) := by
    rw [← h3, List.map_map]; rfl
  have hm4 : (partitionsOf 4).map (fun μ => μ.spechtDim) = (partsRaw 4).map (spechtDimRaw 4) := by
    rw [← h4, List.map_map]; rfl
  have hs4 : ((partitionsOf 4).map (fun μ => μ.spechtDim ^ 2)) =
      (partsRaw 4).map (fun ps => (spechtDimRaw 4 ps) ^ 2) := by
    rw [← h4, List.map_map]; rfl
  rw [hm3, hs3, hm4, hs4]
  exact hraw

/-- Choice-free `decide` witness verifying `RSST '18` degree-`2` (`t = 4`) partition-tail
stabilization counts: at `n = 4 = 2d` only `5` partitions have `tailWeight ≤ 4`, at `n = 5` only `7`,
whereas at `n = 8 = 4d` all `12 = 1 + 1 + 2 + 3 + 5` partitions with `tailWeight ≤ 4` stabilize. -/
theorem rsst_deg2_stabilization_counts_raw_witness :
    ((partsRaw 4).filter (fun ps => decide (tailWeightRaw 4 ps ≤ 4))).length = 5 ∧
    ((partsRaw 5).filter (fun ps => decide (tailWeightRaw 5 ps ≤ 4))).length = 7 ∧
    ((partsRaw 8).filter (fun ps => decide (tailWeightRaw 8 ps ≤ 4))).length = 12 ∧
    ((List.range 5).map (fun k => (partsRaw k).length)).sum = 12 := by
  decide

/-- Lifted `YoungPartition` theorem for `RSST '18` degree-`2` stabilization counts (`5`, `7`, `12`). -/
theorem rsst_deg2_stabilization_counts_witness :
    ((partitionsOf 4).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 5 ∧
    ((partitionsOf 5).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 7 ∧
    ((partitionsOf 8).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 12 ∧
    ((List.range 5).map (fun k => (partitionsOf k).length)).sum = 12 := by
  have hfilt : ∀ n : Nat,
      ((partitionsOf n).filter (fun μ => decide (μ.tailWeight ≤ 4))).length =
      ((partsRaw n).filter (fun ps => decide (tailWeightRaw n ps ≤ 4))).length := by
    intro n
    have hmap := partitionsOf_map_parts n
    rw [← hmap, List.filter_map]
    simp only [List.length_map]
    rfl
  have hlen : ∀ k : Nat, (partitionsOf k).length = (partsRaw k).length := by
    intro k
    simpa [List.length_map] using congrArg List.length (partitionsOf_map_parts k)
  rw [hfilt 4, hfilt 5, hfilt 8]
  have hsum : ((List.range 5).map (fun k => (partitionsOf k).length)).sum =
      ((List.range 5).map (fun k => (partsRaw k).length)).sum :=
    congrArg List.sum (List.map_congr_left fun k _ => hlen k)
  rw [hsum]
  exact rsst_deg2_stabilization_counts_raw_witness

end PNP.SpechtSymmetryAdaptedSoSCore
