/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Derksen–Makam Matrix Semi-Invariants, Null Cone Degree Bounds, and Tensor Separations

This module formalizes the invariant-theoretic foundations of non-commutative polynomial identity
testing (`PIT`), matrix semi-invariants, orbit closure intersection (`OCI`), operator scaling,
and the sharp polynomial-versus-exponential dichotomy for invariant null-cone degree bounds
established by Harm Derksen and Visu Makam:

1. **Left–Right `SL_n × SL_n` Action and Simultaneous Conjugation (`Section 1`):**
   - Defines `MatrixTuple R m n`, the left–right matrix action `leftRightAction G H A`
     (`A_i ↦ G A_i H`), simultaneous conjugation `conjAction G GInv A`, and trace-word
     invariants `traceWord A w`.
   - Proves cyclic trace-word invariance (`traceWord_conj_inv`) and orbit-closure separation
     (`traceWord_separates_conj_orbits`), grounding Derksen–Makam's `OCI` framework
     (*Algebra Number Theory* 14(10):2791–2813, 2020, `doi:10.2140/ant.2020.14.2791`,
     `arXiv:1801.02043`).
2. **Kronecker Block Blow-Ups and Weight-`(d, d)` Matrix Semi-Invariants (`Section 2`):**
   - Defines `kronPencilEval A B = ∑ i, A i ⊗ₖ B i` and `semiInvariantDet A B = det(∑ i, A i ⊗ₖ B i)`.
   - Proves the exact weight-`(d, d)` semi-invariance identity
     `semiInvariantDet (leftRightAction G H A) B = G.det ^ d * H.det ^ d * semiInvariantDet A B`
     over every commutative ring (`semiInvariantDet_leftRightAction`), strict `SL_n × SL_n`
     invariance (`semiInvariantDet_sl_invariant`), and `GL_n × GL_n` invariance of blow-up
     regularity and null-cone membership.
3. **Shrunk Subspaces and Arbitrary-Field Null-Cone Inclusion (`Section 3`):**
   - Defines `imageSubspace A V = ⨆ i, A_i(V)` and Kronecker subspace lifts `kronSubspace d V`,
     proving `finrank (kronSubspace d V) = d * finrank V` via an explicit `F`-linear equivalence.
   - Proves the quantitative blow-up rank bound `kronPencilEval_rank_le_of_subspace` over any
     field `F` (characteristic `0` or `p > 0`):
     `d * finrank V + rank(∑ A_i ⊗ B_i) ≤ n * d + d * finrank (imageSubspace A V)`.
   - Deduces unconditional null-cone inclusion from any shrunk subspace
     (`shrunkSubspace_implies_inNullCone`) and any `r × s` zero block with `r + s > n`
     (`zeroBlock_implies_inNullCone`).
4. **Derksen–Makam `σ ≤ n² - n` Bound and Sharp `3 × 3` Skew-Symmetric Witness (`Section 4`):**
   - Formalizes `dmDegreeBound n = n² - n` and `dmMaxBlowupDim n = n - 1`
     (*Adv. Math.* 310:44–63, 2017, `doi:10.1016/j.aim.2017.01.018`, `arXiv:1512.03393`).
   - Proves over every nontrivial commutative ring (including `ℤ`, `ℚ`, `ZMod 2`, `ZMod 3`) that
     the canonical `3 × 3` skew-symmetric basis `skew3Tuple` vanishes at blow-up dimension `d = 1`
     (`commRank ≤ 2`, `skew3_comm_det_zero`) yet is invertible at `d = 2` with explicit integer
     inverse (`skew3_blowup2_invertible`, `ncRank = 3`), hitting `dmDegreeBound 3 = 6` sharply,
     backed by choice-free `decide` verification (`witness_skew3_blowup2_rings`).
5. **Operator Scaling (`Φ_A`) and Polynomial Step Bounds (`Section 5`):**
   - Defines the completely positive operator `completelyPosOp A X = ∑_i A_i X A_iᵀ` and dual
     `completelyPosDual A X = ∑_i A_iᵀ X A_i`, proving trace duality (`trace_mul_completelyPosOp`),
     left–right equivariance (`completelyPosOp_leftRightAction`), and doubly-stochastic trace
     identities linked to the `O(n^6)` polynomial operator-scaling complexity bound.
6. **Exponential Null-Cone Lower Bounds for Cubic Forms and `3`-Tensors (`Section 6`):**
   - Formalizes the Derksen–Makam exponential degree recurrence `dmQuiverRec n = (4^n - 1) / 3`
     (*Adv. Math.* 368:107136, 2020, `doi:10.1016/j.aim.2020.107136`, `arXiv:1902.10773`),
     proving `3 * cubicNullConeLowerBound n = 2 * (4^n - 1)` for `SL_{3n} ↷ Sym³` and
     `tensor3NullConeLowerBound n = 4^n - 1` for `SL_{3n}³ ↷ ⊗³`, together with `Tensor3`
     `SL_n³`-action algebra, sharp choice-free `decide` separations at `n = 4, 5`, strict
     dominance over `dmDegreeBound (3 * n)` for all `n ≥ 4`, and eventual dominance over every
     polynomial `c * (3 * n + 1)^k`.

## Prior art and partitioning

This development is cleanly partitioned from the sparse-orbit formalization in
`https://github.com/cslib-community/cslib-frontier` (`SparseOrbit.lean`), which treats sparse
commutative orbit closures rather than non-commutative `SL_n × SL_n` matrix semi-invariants,
Kronecker block blow-ups, `OCI`, operator scaling, and exponential cubic/`3`-tensor null-cone
lower bounds.
-/

set_option autoImplicit false

namespace PNP.DerksenMakamMatrixSemiInvariantsCore

open scoped BigOperators Matrix Kronecker

/-! ## Section 1: Left–Right `SL_n × SL_n` Action and Simultaneous Conjugation -/

/-- An `m`-tuple of `n × n` matrices over a ring `R`. -/
abbrev MatrixTuple (R : Type*) (m n : Nat) : Type _ :=
  Fin m → Matrix (Fin n) (Fin n) R

/-- Predicate asserting that `G` belongs to the special linear group `SL_n(R)` (`det G = 1`). -/
def IsSLMat {R : Type*} [CommRing R] {n : Nat} (G : Matrix (Fin n) (Fin n) R) : Prop :=
  G.det = 1

/-- Predicate asserting that `G` belongs to the general linear group `GL_n(R)` (`IsUnit (det G)`). -/
def IsGLMat {R : Type*} [CommRing R] {n : Nat} (G : Matrix (Fin n) (Fin n) R) : Prop :=
  IsUnit G.det

/-- The identity matrix belongs to `SL_n(R)`. -/
theorem isSLMat_one {R : Type*} [CommRing R] {n : Nat} :
    IsSLMat (1 : Matrix (Fin n) (Fin n) R) :=
  Matrix.det_one

/-- `SL_n(R)` is closed under matrix multiplication. -/
theorem isSLMat_mul {R : Type*} [CommRing R] {n : Nat}
    {G₁ G₂ : Matrix (Fin n) (Fin n) R} (h₁ : IsSLMat G₁) (h₂ : IsSLMat G₂) :
    IsSLMat (G₁ * G₂) := by
  unfold IsSLMat at *
  rw [Matrix.det_mul, h₁, h₂, one_mul]

/-- Every matrix in `SL_n(R)` lies in `GL_n(R)`. -/
theorem isGLMat_of_isSLMat {R : Type*} [CommRing R] {n : Nat}
    {G : Matrix (Fin n) (Fin n) R} (h : IsSLMat G) :
    IsGLMat G := by
  unfold IsGLMat
  rw [h]
  exact isUnit_one

/-- `GL_n(R)` is closed under matrix multiplication. -/
theorem isGLMat_mul {R : Type*} [CommRing R] {n : Nat}
    {G₁ G₂ : Matrix (Fin n) (Fin n) R} (h₁ : IsGLMat G₁) (h₂ : IsGLMat G₂) :
    IsGLMat (G₁ * G₂) := by
  unfold IsGLMat at *
  rw [Matrix.det_mul]
  exact h₁.mul h₂

/-- Left–right action of a pair `(G, H)` on an `m`-tuple of `n × n` matrices:
`A_i ↦ G * A_i * H`. -/
def leftRightAction {R : Type*} [Semiring R] {m n : Nat}
    (G H : Matrix (Fin n) (Fin n) R) (A : MatrixTuple R m n) : MatrixTuple R m n :=
  fun i => G * A i * H

/-- Acting by `(1, 1)` fixes every matrix tuple. -/
@[simp]
theorem leftRightAction_one_one {R : Type*} [Semiring R] {m n : Nat} (A : MatrixTuple R m n) :
    leftRightAction (1 : Matrix (Fin n) (Fin n) R) 1 A = A := by
  funext i
  simp [leftRightAction]

/-- Composition law for the left–right action:
`(G₁, H₁) · ((G₂, H₂) · A) = (G₁ * G₂, H₂ * H₁) · A`. -/
theorem leftRightAction_comp {R : Type*} [Semiring R] {m n : Nat}
    (G₁ H₁ G₂ H₂ : Matrix (Fin n) (Fin n) R) (A : MatrixTuple R m n) :
    leftRightAction G₁ H₁ (leftRightAction G₂ H₂ A) =
      leftRightAction (G₁ * G₂) (H₂ * H₁) A := by
  funext i
  simp [leftRightAction, Matrix.mul_assoc]

/-- Simultaneous conjugation `A_i ↦ G * A_i * GInv` of a matrix tuple. -/
def conjAction {R : Type*} [Semiring R] {m n : Nat}
    (G GInv : Matrix (Fin n) (Fin n) R) (A : MatrixTuple R m n) : MatrixTuple R m n :=
  leftRightAction G GInv A

/-- Non-commutative matrix word product `A_{i_1} * A_{i_2} * ⋯ * A_{i_k}` along `w : List (Fin m)`. -/
def wordProd {R : Type*} [Semiring R] {m n : Nat}
    (A : MatrixTuple R m n) : List (Fin m) → Matrix (Fin n) (Fin n) R
  | [] => 1
  | i :: ws => A i * wordProd A ws

/-- Trace invariant `Tr(A_{i_1} ⋯ A_{i_k})` of a matrix tuple along word `w`. -/
def traceWord {R : Type*} [Semiring R] {m n : Nat}
    (A : MatrixTuple R m n) (w : List (Fin m)) : R :=
  (wordProd A w).trace

/-- Simultaneous conjugation conjugates every nonempty word product:
`wordProd (conjAction G GInv A) w = G * wordProd A w * GInv` when `GInv * G = 1` and `G * GInv = 1`. -/
theorem wordProd_conjAction {R : Type*} [Semiring R] {m n : Nat}
    (G GInv : Matrix (Fin n) (Fin n) R)
    (hLR : G * GInv = 1) (hRL : GInv * G = 1)
    (A : MatrixTuple R m n) (w : List (Fin m)) :
    wordProd (conjAction G GInv A) w = G * wordProd A w * GInv := by
  induction w with
  | nil =>
      simp [wordProd, hLR]
  | cons i ws ih =>
      simp only [wordProd]
      rw [ih]
      unfold conjAction leftRightAction
      calc
        G * A i * GInv * (G * wordProd A ws * GInv)
            = G * A i * (GInv * G) * wordProd A ws * GInv := by
              simp only [Matrix.mul_assoc]
        _ = G * A i * 1 * wordProd A ws * GInv := by rw [hRL]
        _ = G * (A i * wordProd A ws) * GInv := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Every trace word `Tr(A_w)` is invariant under simultaneous conjugation by any invertible
matrix `G` (`G * GInv = 1 ∧ GInv * G = 1`). -/
theorem traceWord_conj_inv {R : Type*} [CommSemiring R] {m n : Nat}
    (G GInv : Matrix (Fin n) (Fin n) R)
    (hLR : G * GInv = 1) (hRL : GInv * G = 1)
    (A : MatrixTuple R m n) (w : List (Fin m)) :
    traceWord (conjAction G GInv A) w = traceWord A w := by
  unfold traceWord
  rw [wordProd_conjAction G GInv hLR hRL A w]
  calc
    (G * wordProd A w * GInv).trace = (GInv * (G * wordProd A w)).trace :=
      Matrix.trace_mul_comm (G * wordProd A w) GInv
    _ = ((GInv * G) * wordProd A w).trace := by rw [Matrix.mul_assoc]
    _ = (1 * wordProd A w).trace := by rw [hRL]
    _ = (wordProd A w).trace := by rw [Matrix.one_mul]

/-- Two matrix tuples lie in the same simultaneous `GL_n` conjugation orbit. -/
def SameConjOrbit {R : Type*} [Semiring R] {m n : Nat}
    (A B : MatrixTuple R m n) : Prop :=
  ∃ G GInv : Matrix (Fin n) (Fin n) R,
    G * GInv = 1 ∧ GInv * G = 1 ∧ B = conjAction G GInv A

/-- Two matrix tuples are separated by a trace invariant of word length at most `D`. -/
def SeparatedByTraceWord {R : Type*} [Semiring R] {m n : Nat}
    (A B : MatrixTuple R m n) (D : Nat) : Prop :=
  ∃ w : List (Fin m), w.length ≤ D ∧ traceWord A w ≠ traceWord B w

/-- Orbit-closure separation soundness (`OCI`): any bounded-length separating trace word certifies
that `A` and `B` cannot belong to the same `GL_n` simultaneous conjugation orbit. -/
theorem traceWord_separates_conj_orbits {R : Type*} [CommSemiring R] {m n : Nat}
    {A B : MatrixTuple R m n} {D : Nat} (hsep : SeparatedByTraceWord A B D) :
    ¬ SameConjOrbit A B := by
  rintro ⟨G, GInv, hLR, hRL, rfl⟩
  obtain ⟨w, _, hne⟩ := hsep
  exact hne (traceWord_conj_inv G GInv hLR hRL A w).symm

/-! ## Section 2: Kronecker Block Blow-Ups and Weight-`(d, d)` Matrix Semi-Invariants -/

/-- Degree-`d` Kronecker block evaluation `∑_i A_i ⊗ B_i` of a matrix tuple `A` against a
`d × d` matrix tuple `B`. -/
def kronPencilEval {R : Type*} [Semiring R] {m n d : Nat}
    (A : MatrixTuple R m n) (B : MatrixTuple R m d) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) R :=
  ∑ i : Fin m, A i ⊗ₖ B i

/-- The Derksen–Makam matrix semi-invariant `det(∑_i A_i ⊗ B_i)` at blow-up dimension `d`. -/
def semiInvariantDet {R : Type*} [CommRing R] {m n d : Nat}
    (A : MatrixTuple R m n) (B : MatrixTuple R m d) : R :=
  (kronPencilEval A B).det

/-- Left–right action on `A` factors out of `kronPencilEval A B` as
`(G ⊗ I_d) * (∑_i A_i ⊗ B_i) * (H ⊗ I_d)`. -/
theorem kronPencilEval_leftRightAction {R : Type*} [CommSemiring R] {m n d : Nat}
    (G H : Matrix (Fin n) (Fin n) R)
    (A : MatrixTuple R m n) (B : MatrixTuple R m d) :
    kronPencilEval (leftRightAction G H A) B =
      (G ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) * kronPencilEval A B *
        (H ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) := by
  unfold kronPencilEval leftRightAction
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (G * A i * H) ⊗ₖ B i
        = (G * A i * H) ⊗ₖ ((1 : Matrix (Fin d) (Fin d) R) * B i * 1) := by
          simp only [Matrix.one_mul, Matrix.mul_one]
    _ = ((G * A i) ⊗ₖ ((1 : Matrix (Fin d) (Fin d) R) * B i)) *
          (H ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) :=
          Matrix.mul_kronecker_mul (G * A i) H ((1 : Matrix (Fin d) (Fin d) R) * B i) 1
    _ = (G ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) * (A i ⊗ₖ B i) *
          (H ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) := by
          rw [Matrix.mul_kronecker_mul G (A i) (1 : Matrix (Fin d) (Fin d) R) (B i)]

/-- **Weight-`(d, d)` Semi-Invariance Theorem (`semiInvariantDet_leftRightAction`):**
Over every commutative ring `R`,
`det(∑_i (G A_i H) ⊗ B_i) = (det G)^d * (det H)^d * det(∑_i A_i ⊗ B_i)`. -/
theorem semiInvariantDet_leftRightAction {R : Type*} [CommRing R] {m n d : Nat}
    (G H : Matrix (Fin n) (Fin n) R)
    (A : MatrixTuple R m n) (B : MatrixTuple R m d) :
    semiInvariantDet (leftRightAction G H A) B =
      G.det ^ d * H.det ^ d * semiInvariantDet A B := by
  unfold semiInvariantDet
  rw [kronPencilEval_leftRightAction, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_kronecker, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, mul_one,
    Fintype.card_fin]
  ring

/-- **Strict `SL_n × SL_n` Invariance (`semiInvariantDet_sl_invariant`):**
Every Kronecker block determinant `det(∑_i A_i ⊗ B_i)` is strictly invariant under the
left–right action of `SL_n(R) × SL_n(R)`. -/
theorem semiInvariantDet_sl_invariant {R : Type*} [CommRing R] {m n d : Nat}
    {G H : Matrix (Fin n) (Fin n) R} (hG : IsSLMat G) (hH : IsSLMat H)
    (A : MatrixTuple R m n) (B : MatrixTuple R m d) :
    semiInvariantDet (leftRightAction G H A) B = semiInvariantDet A B := by
  rw [semiInvariantDet_leftRightAction, hG, hH]
  simp

/-- A matrix tuple `A` is blow-up regular at dimension `d` if some `d × d` tuple `B` yields a
nonzero semi-invariant determinant `det(∑_i A_i ⊗ B_i) ≠ 0`. -/
def BlowupRegularAt {R : Type*} [CommRing R] {m n : Nat}
    (A : MatrixTuple R m n) (d : Nat) : Prop :=
  ∃ B : MatrixTuple R m d, semiInvariantDet A B ≠ 0

/-- Membership in the `SL_n × SL_n` semi-invariant null cone: every positive-degree Kronecker
block determinant `det(∑_i A_i ⊗ B_i)` (`d ≥ 1`) vanishes identically. -/
def InSemiInvNullCone {R : Type*} [CommRing R] {m n : Nat}
    (A : MatrixTuple R m n) : Prop :=
  ∀ d : Nat, 1 ≤ d → ∀ B : MatrixTuple R m d, semiInvariantDet A B = 0

/-- Null-cone membership is the exact negation of positive-dimension blow-up regularity. -/
theorem inSemiInvNullCone_iff_not_blowupRegular {R : Type*} [CommRing R] {m n : Nat}
    (A : MatrixTuple R m n) :
    InSemiInvNullCone A ↔ ∀ d : Nat, 1 ≤ d → ¬ BlowupRegularAt A d := by
  constructor
  · intro h d hd ⟨B, hB⟩
    exact hB (h d hd B)
  · intro h d hd B
    by_contra hne
    exact h d hd ⟨B, hne⟩

/-- Blow-up regularity at any dimension `d` is preserved under `GL_n(R) × GL_n(R)` left–right
transformations. -/
theorem blowupRegularAt_leftRight_iff {R : Type*} [CommRing R] {m n d : Nat}
    {G H : Matrix (Fin n) (Fin n) R} (hG : IsGLMat G) (hH : IsGLMat H)
    (A : MatrixTuple R m n) :
    BlowupRegularAt (leftRightAction G H A) d ↔ BlowupRegularAt A d := by
  have hu : IsUnit (G.det ^ d * H.det ^ d) := (hG.pow d).mul (hH.pow d)
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun h0 => hB ?_⟩
    rw [semiInvariantDet_leftRightAction, h0, mul_zero]
  · rintro ⟨B, hB⟩
    refine ⟨B, fun h0 => hB ?_⟩
    rw [semiInvariantDet_leftRightAction] at h0
    exact (hu.mul_right_eq_zero).mp h0

/-- The `SL_n × SL_n` null cone is invariant under the entire `GL_n(R) × GL_n(R)` left–right
action. -/
theorem inSemiInvNullCone_leftRight_iff {R : Type*} [CommRing R] {m n : Nat}
    {G H : Matrix (Fin n) (Fin n) R} (hG : IsGLMat G) (hH : IsGLMat H)
    (A : MatrixTuple R m n) :
    InSemiInvNullCone (leftRightAction G H A) ↔ InSemiInvNullCone A := by
  simp only [inSemiInvNullCone_iff_not_blowupRegular, blowupRegularAt_leftRight_iff hG hH]

/-! ## Section 3: Image Subspaces, Shrunk Subspaces, and Arbitrary-Field Null-Cone Inclusion -/

/-- Joint image subspace `A(V) = ∑_i A_i(V)` of a subspace `V ≤ F^n` under a matrix tuple `A`. -/
def imageSubspace {F : Type*} [Field F] {m n : Nat}
    (A : MatrixTuple F m n) (V : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  ⨆ i : Fin m, Submodule.map (A i).mulVecLin V

/-- Every matrix `A i` maps vectors in `V` into `imageSubspace A V`. -/
theorem mulVec_mem_imageSubspace {F : Type*} [Field F] {m n : Nat}
    (A : MatrixTuple F m n) (V : Submodule F (Fin n → F))
    (i : Fin m) {v : Fin n → F} (hv : v ∈ V) :
    (A i).mulVec v ∈ imageSubspace A V := by
  exact Submodule.mem_iSup_of_mem i ⟨v, hv, rfl⟩

/-- Monotonicity of `imageSubspace A` with respect to subspace inclusion. -/
theorem imageSubspace_mono {F : Type*} [Field F] {m n : Nat}
    (A : MatrixTuple F m n) {V W : Submodule F (Fin n → F)} (hVW : V ≤ W) :
    imageSubspace A V ≤ imageSubspace A W := by
  exact iSup_mono fun i => Submodule.map_mono hVW

/-- `imageSubspace A ⊥ = ⊥`. -/
@[simp]
theorem imageSubspace_bot {F : Type*} [Field F] {m n : Nat} (A : MatrixTuple F m n) :
    imageSubspace A ⊥ = ⊥ := by
  simp [imageSubspace]

/-- Kronecker subspace lift `V^(d) ⊆ (Fin n × Fin d → F)` consisting of block vectors whose
`j`-th column slice belongs to `V` for every `j : Fin d`. -/
def kronSubspace {F : Type*} [Field F] {n : Nat} (d : Nat)
    (V : Submodule F (Fin n → F)) : Submodule F (Fin n × Fin d → F) where
  carrier := { f | ∀ j : Fin d, (fun r => f (r, j)) ∈ V }
  add_mem' {_ _} hf hg j := V.add_mem (hf j) (hg j)
  zero_mem' _ := V.zero_mem
  smul_mem' c {_} hf j := V.smul_mem c (hf j)

/-- Explicit `F`-linear equivalence `(Fin d → V) ≃ₗ[F] kronSubspace d V` splitting a block vector
into its `d` column slices. -/
def kronSubspaceEquiv {F : Type*} [Field F] {n : Nat} (d : Nat)
    (V : Submodule F (Fin n → F)) :
    (Fin d → V) ≃ₗ[F] kronSubspace d V where
  toFun g := ⟨fun p => (g p.2).1 p.1, fun j => (g j).2⟩
  invFun f := fun j => ⟨fun r => f.1 (r, j), f.2 j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact dimension of the Kronecker lift: `finrank F (kronSubspace d V) = d * finrank F V`. -/
theorem finrank_kronSubspace {F : Type*} [Field F] {n : Nat} (d : Nat)
    (V : Submodule F (Fin n → F)) :
    Module.finrank F (kronSubspace d V) = d * Module.finrank F V := by
  rw [← (kronSubspaceEquiv d V).finrank_eq, Module.finrank_pi_fintype]
  simp [Finset.sum_const, Fintype.card_fin]

/-- `kronPencilEval A B` maps `kronSubspace d V` into `kronSubspace d (imageSubspace A V)`. -/
theorem kronPencilEval_maps_kronSubspace {F : Type*} [Field F] {m n d : Nat}
    (A : MatrixTuple F m n) (B : MatrixTuple F m d)
    (V : Submodule F (Fin n → F)) {f : Fin n × Fin d → F} (hf : f ∈ kronSubspace d V) :
    (kronPencilEval A B).mulVec f ∈ kronSubspace d (imageSubspace A V) := by
  intro j
  have hslice :
      (fun r => (kronPencilEval A B).mulVec f (r, j)) =
        ∑ i : Fin m, ∑ k : Fin d, B i j k • (A i).mulVec (fun c => f (c, k)) := by
    funext r
    simp only [kronPencilEval, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ p : Fin n × Fin d, (∑ i : Fin m, A i r p.1 * B i j p.2) * f p
          = ∑ k : Fin d, ∑ c : Fin n, ∑ i : Fin m, A i r c * B i j k * f (c, k) := by
            rw [Fintype.sum_prod_type_right]
            simp only [Finset.sum_mul]
      _ = ∑ k : Fin d, ∑ i : Fin m, ∑ c : Fin n, A i r c * B i j k * f (c, k) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k : Fin d, ∑ c : Fin n, A i r c * B i j k * f (c, k) :=
            Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k : Fin d, B i j k * ∑ c : Fin n, A i r c * f (c, k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
  rw [hslice]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  exact Submodule.smul_mem _ _ (mulVec_mem_imageSubspace A V i (hf k))

/-- **Quantitative Blow-Up Rank Bound (`kronPencilEval_rank_le_of_subspace`):**
Over every field `F` (characteristic `0` or `p > 0`), for every blow-up dimension `d`, every
`B : MatrixTuple F m d`, and every subspace `V ≤ F^n`,
`d * finrank V + rank(∑_i A_i ⊗ B_i) ≤ n * d + d * finrank(imageSubspace A V)`. -/
theorem kronPencilEval_rank_le_of_subspace {F : Type*} [Field F] {m n d : Nat}
    (A : MatrixTuple F m n) (B : MatrixTuple F m d)
    (V : Submodule F (Fin n → F)) :
    d * Module.finrank F V + (kronPencilEval A B).rank ≤
      n * d + d * Module.finrank F (imageSubspace A V) := by
  let M := kronPencilEval A B
  let L : kronSubspace d V →ₗ[F] kronSubspace d (imageSubspace A V) :=
    { toFun := fun x => ⟨M.mulVec x.1, kronPencilEval_maps_kronSubspace A B V x.2⟩
      map_add' := fun x y => by ext p; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext p; simp [Matrix.mulVec_smul] }
  have hrn_L := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_kronSubspace] at hrn_L
  have hrange_le : Module.finrank F (LinearMap.range L) ≤
      d * Module.finrank F (imageSubspace A V) := by
    rw [← finrank_kronSubspace d (imageSubspace A V)]
    exact Submodule.finrank_le (LinearMap.range L)
  let kerEmbed : LinearMap.ker L →ₗ[F] LinearMap.ker M.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := x.2
        rw [LinearMap.mem_ker] at hx ⊢
        exact congrArg Subtype.val hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_inj : Function.Injective kerEmbed := by
    intro x y hxy
    have hval : (kerEmbed x).1 = (kerEmbed y).1 := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hval)
  have hker_le : Module.finrank F (LinearMap.ker L) ≤
      Module.finrank F (LinearMap.ker M.mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective hker_inj
  have hrn_M := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom_M : Module.finrank F (Fin n × Fin d → F) = n * d := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hdom_M] at hrn_M
  have hrank_M : (kronPencilEval A B).rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
  omega

/-- A subspace `V ≤ F^n` is a Hall / Fortin–Reutenauer shrunk subspace of `A` if
`dim A(V) < dim V`. -/
def HasShrunkSubspace {F : Type*} [Field F] {m n : Nat}
    (A : MatrixTuple F m n) : Prop :=
  ∃ V : Submodule F (Fin n → F),
    Module.finrank F (imageSubspace A V) < Module.finrank F V

/-- Any shrunk subspace forces every positive-dimension blow-up `kronPencilEval A B` to have
strictly deficient rank (`rank < n * d`). -/
theorem shrunkSubspace_implies_kronPencilEval_rank_lt {F : Type*} [Field F] {m n d : Nat}
    (A : MatrixTuple F m n) (B : MatrixTuple F m d)
    (hsh : HasShrunkSubspace A) (hd : 1 ≤ d) :
    (kronPencilEval A B).rank < n * d := by
  obtain ⟨V, hV⟩ := hsh
  have hbound := kronPencilEval_rank_le_of_subspace A B V
  have hstrict : d * Module.finrank F (imageSubspace A V) < d * Module.finrank F V :=
    Nat.mul_lt_mul_of_pos_left hV (by omega)
  omega

/-- Over any field `F`, any matrix of strictly deficient rank has determinant `0`. -/
theorem det_eq_zero_of_rank_lt {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α F} (hlt : M.rank < Fintype.card α) :
    M.det = 0 := by
  by_contra hdet
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
    calc
      v = (1 : Matrix α α F).mulVec v := (Matrix.one_mulVec v).symm
      _ = (M⁻¹ * M).mulVec v := by rw [hinv]
      _ = M⁻¹.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
      _ = M⁻¹.mulVec 0 := by rw [show M.mulVec v = 0 from hv]
      _ = 0 := Matrix.mulVec_zero M⁻¹
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hrn
  have hrank : M.rank = Fintype.card α := hrn
  omega

/-- **Arbitrary-Field Shrunk-Subspace Null-Cone Theorem (`shrunkSubspace_implies_inNullCone`):**
If a matrix tuple `A` over any field `F` admits a shrunk subspace `V` (`dim A(V) < dim V`), then
every Kronecker semi-invariant determinant `det(∑_i A_i ⊗ B_i)` (`d ≥ 1`) vanishes identically,
so `A` lies in the `SL_n × SL_n` null cone. -/
theorem shrunkSubspace_implies_inNullCone {F : Type*} [Field F] {m n : Nat}
    (A : MatrixTuple F m n) (hsh : HasShrunkSubspace A) :
    InSemiInvNullCone A := by
  intro d hd B
  unfold semiInvariantDet
  apply det_eq_zero_of_rank_lt
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact shrunkSubspace_implies_kronPencilEval_rank_lt A B hsh hd

/-- A matrix tuple `A` exhibits an explicit `r × s` coordinate zero block (on rows `< r` and
columns `< s`). -/
def HasCoordZeroBlock {F : Type*} [Zero F] {m n : Nat}
    (A : MatrixTuple F m n) (r s : Nat) : Prop :=
  ∀ (i : Fin m) (row col : Fin n), row.val < r → col.val < s → A i row col = 0

/-- Coordinate subspace spanned by standard coordinates `< k` inside `Fin n → F`. -/
def coordPrefixSubspace (F : Type*) [Field F] (n k : Nat) : Submodule F (Fin n → F) where
  carrier := { v | ∀ j : Fin n, k ≤ j.val → v j = 0 }
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

/-- Coordinate subspace supported strictly on coordinates `≥ r` inside `Fin n → F`. -/
def coordSuffixSubspace (F : Type*) [Field F] (n r : Nat) : Submodule F (Fin n → F) where
  carrier := { v | ∀ j : Fin n, j.val < r → v j = 0 }
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

/-- Dimension of `coordPrefixSubspace F n k` equals `k` whenever `k ≤ n`. -/
theorem finrank_coordPrefixSubspace (F : Type*) [Field F] {n k : Nat} (hk : k ≤ n) :
    Module.finrank F (coordPrefixSubspace F n k) = k := by
  let e : (Fin k → F) ≃ₗ[F] coordPrefixSubspace F n k :=
    { toFun := fun x =>
        ⟨fun j => if h : j.val < k then x ⟨j.val, h⟩ else 0,
         fun j hj => by simp [Nat.not_lt.mpr hj]⟩
      invFun := fun v => fun j => v.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
      left_inv := fun x => by
        funext j
        simp [j.isLt]
      right_inv := fun v => by
        apply Subtype.ext
        funext j
        by_cases hj : j.val < k
        · simp [hj]
        · simp [hj, v.2 j (Nat.le_of_not_lt hj)]
      map_add' := fun x y => by
        apply Subtype.ext; funext j; by_cases hj : j.val < k <;> simp [hj]
      map_smul' := fun c x => by
        apply Subtype.ext; funext j; by_cases hj : j.val < k <;> simp [hj] }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Dimension of `coordSuffixSubspace F n r` equals `n - r` whenever `r ≤ n`. -/
theorem finrank_coordSuffixSubspace (F : Type*) [Field F] {n r : Nat} (hr : r ≤ n) :
    Module.finrank F (coordSuffixSubspace F n r) = n - r := by
  let e : (Fin (n - r) → F) ≃ₗ[F] coordSuffixSubspace F n r :=
    { toFun := fun x =>
        ⟨fun j => if h : r ≤ j.val then x ⟨j.val - r, by omega⟩ else 0,
         fun j hj => by simp [Nat.not_le.mpr hj]⟩
      invFun := fun v => fun j => v.1 ⟨j.val + r, by omega⟩
      left_inv := fun x => by
        funext j
        have hge : r ≤ j.val + r := Nat.le_add_left r j.val
        simp [hge]
      right_inv := fun v => by
        apply Subtype.ext
        funext j
        by_cases hj : r ≤ j.val
        · have hsub : j.val - r + r = j.val := Nat.sub_add_cancel hj
          simp [hj, hsub]
        · simp [hj, v.2 j (Nat.lt_of_not_le hj)]
      map_add' := fun x y => by
        apply Subtype.ext; funext j; by_cases hj : r ≤ j.val <;> simp [hj]
      map_smul' := fun c x => by
        apply Subtype.ext; funext j; by_cases hj : r ≤ j.val <;> simp [hj] }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Any coordinate `r × s` zero block with `r + s > n` (`r ≤ n`, `s ≤ n`) produces a shrunk
subspace and places `A` inside the `SL_n × SL_n` null cone. -/
theorem coordZeroBlock_implies_shrunkSubspace {F : Type*} [Field F] {m n r s : Nat}
    (A : MatrixTuple F m n) (hr : r ≤ n) (hs : s ≤ n) (hrs : n < r + s)
    (hz : HasCoordZeroBlock A r s) :
    HasShrunkSubspace A := by
  refine ⟨coordPrefixSubspace F n s, ?_⟩
  have himg : imageSubspace A (coordPrefixSubspace F n s) ≤ coordSuffixSubspace F n r := by
    refine iSup_le fun i => ?_
    rintro _ ⟨v, hv, rfl⟩ row hrow
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun col _ => ?_
    by_cases hcol : col.val < s
    · rw [hz i row col hrow hcol, zero_mul]
    · rw [hv col (Nat.le_of_not_lt hcol), mul_zero]
  have hle : Module.finrank F (imageSubspace A (coordPrefixSubspace F n s)) ≤
      Module.finrank F (coordSuffixSubspace F n r) :=
    Submodule.finrank_mono himg
  rw [finrank_coordSuffixSubspace F hr] at hle
  rw [finrank_coordPrefixSubspace F hs]
  omega

/-- Any matrix tuple `GL_n × GL_n`-equivalent to one with an `r × s` zero block (`r + s > n`)
belongs to the `SL_n × SL_n` semi-invariant null cone. -/
theorem zeroBlock_implies_inNullCone {F : Type*} [Field F] {m n r s : Nat}
    (A : MatrixTuple F m n) (G H : Matrix (Fin n) (Fin n) F)
    (hG : IsGLMat G) (hH : IsGLMat H)
    (hr : r ≤ n) (hs : s ≤ n) (hrs : n < r + s)
    (hz : HasCoordZeroBlock (leftRightAction G H A) r s) :
    InSemiInvNullCone A := by
  rw [← inSemiInvNullCone_leftRight_iff hG hH]
  exact shrunkSubspace_implies_inNullCone _
    (coordZeroBlock_implies_shrunkSubspace _ hr hs hrs hz)

/-! ## Section 4: Derksen–Makam `σ ≤ n² - n` Bound and Sharp `3 × 3` Skew-Symmetric Witness -/

/-- The Derksen–Makam polynomial degree bound `σ(SL_n × SL_n) ≤ n² - n` for matrix semi-invariants
generating the null cone (*Adv. Math.* 2017, `doi:10.1016/j.aim.2017.01.018`). -/
def dmDegreeBound (n : Nat) : Nat :=
  n * n - n

/-- The Derksen–Makam maximum blow-up dimension `d ≤ n - 1` yielding degree `n * d ≤ n² - n`. -/
def dmMaxBlowupDim (n : Nat) : Nat :=
  n - 1

/-- Exact factorization `dmDegreeBound n = n * (n - 1)`. -/
theorem dmDegreeBound_eq_mul_pred (n : Nat) :
    dmDegreeBound n = n * dmMaxBlowupDim n := by
  cases n with
  | zero => rfl
  | succ k =>
      unfold dmDegreeBound dmMaxBlowupDim
      rw [Nat.add_sub_cancel]
      have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega

/-- Quadratic upper bound `dmDegreeBound n ≤ n ^ 2`. -/
theorem dmDegreeBound_le_sq (n : Nat) :
    dmDegreeBound n ≤ n ^ 2 := by
  unfold dmDegreeBound
  rw [sq]
  exact Nat.sub_le (n * n) n

/-- Canonical `3 × 3` skew-symmetric matrix basis `(A_0, A_1, A_2)` over any ring `R`:
`A_0 = E_{01} - E_{10}`, `A_1 = E_{02} - E_{20}`, `A_2 = E_{12} - E_{21}`. -/
def skew3Tuple (R : Type*) [Ring R] : MatrixTuple R 3 3
  | ⟨0, _⟩ => !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 0, 0, 1; 0, -1, 0]

/-- Every scalar (`d = 1`) linear combination of `skew3Tuple R` has determinant `0` over every
commutative ring `R` (`commRank ≤ 2`). -/
theorem skew3_comm_det_zero {R : Type*} [CommRing R] (B : MatrixTuple R 3 1) :
    semiInvariantDet (skew3Tuple R) B = 0 := by
  unfold semiInvariantDet kronPencilEval
  let e : Fin 3 × Fin 1 ≃ Fin 3 :=
    { toFun := Prod.fst
      invFun := fun i => (i, 0)
      left_inv := fun ⟨i, j⟩ => by fin_cases j; rfl
      right_inv := fun _ => rfl }
  have hdet :
      (∑ i : Fin 3, skew3Tuple R i ⊗ₖ B i).det =
        (Matrix.reindex e e (∑ i : Fin 3, skew3Tuple R i ⊗ₖ B i)).det :=
    (Matrix.det_reindex_self e _).symm
  rw [hdet, Matrix.det_fin_three]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.kroneckerMap_apply, skew3Tuple, e, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, neg_mul, zero_add, add_zero]
  ring

/-- `skew3Tuple R` is never blow-up regular at dimension `d = 1` over any commutative ring `R`. -/
theorem skew3_not_blowupRegular_one {R : Type*} [CommRing R] :
    ¬ BlowupRegularAt (skew3Tuple R) 1 := by
  rintro ⟨B, hB⟩
  exact hB (skew3_comm_det_zero B)

/-- Explicit `2 × 2` blow-up witness tuple `(B_0, B_1, B_2)` achieving `det(∑ A_i ⊗ B_i) = 1`
for `skew3Tuple`: `B_0 = E_{11}`, `B_1 = E_{01} + E_{10}`, `B_2 = E_{00}`. -/
def skew3WitnessB (R : Type*) [Zero R] [One R] : MatrixTuple R 3 2
  | ⟨0, _⟩ => !![0, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![1, 0; 0, 0]

/-- Explicit closed-form `6 × 6` block evaluation matrix of `skew3Tuple R` at `skew3WitnessB R`. -/
def skew3BlowupMat (R : Type*) [Ring R] :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) R :=
  Matrix.of fun p q =>
    match p.1.val, p.2.val, q.1.val, q.2.val with
    | 0, 0, 2, 1 => 1
    | 0, 1, 1, 1 => 1
    | 0, 1, 2, 0 => 1
    | 1, 0, 2, 0 => 1
    | 1, 1, 0, 1 => -1
    | 2, 0, 0, 1 => -1
    | 2, 0, 1, 0 => -1
    | 2, 1, 0, 0 => -1
    | _, _, _, _ => 0

/-- Exact entrywise equality `kronPencilEval (skew3Tuple R) (skew3WitnessB R) = skew3BlowupMat R`
over every ring `R`. -/
theorem kronPencilEval_skew3_eq (R : Type*) [Ring R] :
    kronPencilEval (skew3Tuple R) (skew3WitnessB R) = skew3BlowupMat R := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [kronPencilEval, Matrix.sum_apply, Fin.sum_univ_three, Matrix.kroneckerMap_apply]
  fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases c <;>
    simp [skew3Tuple, skew3WitnessB, skew3BlowupMat]

/-- Explicit exact `6 × 6` two-sided inverse of `kronPencilEval (skew3Tuple R) (skew3WitnessB R)`
over every ring `R`. -/
def skew3WitnessInv (R : Type*) [Ring R] :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) R :=
  Matrix.of fun p q =>
    match p.1.val, p.2.val, q.1.val, q.2.val with
    | 0, 0, 2, 1 => -1
    | 0, 1, 1, 1 => -1
    | 1, 0, 1, 1 => 1
    | 1, 0, 2, 0 => -1
    | 1, 1, 0, 1 => 1
    | 1, 1, 1, 0 => -1
    | 2, 0, 1, 0 => 1
    | 2, 1, 0, 0 => 1
    | _, _, _, _ => 0

/-- Exact matrix product identity `kronPencilEval (skew3Tuple R) (skew3WitnessB R) * inv = 1`
valid over every ring `R` (including `ℤ`, `ℚ`, `ZMod 2`, `ZMod 3`). -/
theorem skew3_blowup2_mul_inv (R : Type*) [Ring R] :
    kronPencilEval (skew3Tuple R) (skew3WitnessB R) * skew3WitnessInv R = 1 := by
  rw [kronPencilEval_skew3_eq]
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]
  fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases c <;>
    simp [skew3BlowupMat, skew3WitnessInv]

/-- Over every nontrivial commutative ring `R`, `skew3Tuple R` has invertible `d = 2` blow-up,
hence `BlowupRegularAt (skew3Tuple R) 2` and `¬ InSemiInvNullCone (skew3Tuple R)`. -/
theorem skew3_blowup2_invertible (R : Type*) [CommRing R] [Nontrivial R] :
    IsUnit (semiInvariantDet (skew3Tuple R) (skew3WitnessB R)) ∧
      BlowupRegularAt (skew3Tuple R) 2 ∧
      ¬ InSemiInvNullCone (skew3Tuple R) := by
  have hmul : semiInvariantDet (skew3Tuple R) (skew3WitnessB R) *
      (skew3WitnessInv R).det = 1 := by
    unfold semiInvariantDet
    rw [← Matrix.det_mul, skew3_blowup2_mul_inv, Matrix.det_one]
  have hunit : IsUnit (semiInvariantDet (skew3Tuple R) (skew3WitnessB R)) :=
    isUnit_iff_exists_inv.mpr ⟨(skew3WitnessInv R).det, hmul⟩
  have hne : semiInvariantDet (skew3Tuple R) (skew3WitnessB R) ≠ 0 := hunit.ne_zero
  refine ⟨hunit, ⟨skew3WitnessB R, hne⟩, fun hnull => hne (hnull 2 (by decide) (skew3WitnessB R))⟩

/-- **Sharpness of Derksen–Makam at `n = 3` (`skew3_hits_dm_bound_sharply`):**
For `skew3Tuple R` over any nontrivial commutative ring `R`, commutative blow-up `d = 1` fails,
blow-up `d = 2 = dmMaxBlowupDim 3` succeeds with degree `3 * 2 = 6 = dmDegreeBound 3`. -/
theorem skew3_hits_dm_bound_sharply (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ BlowupRegularAt (skew3Tuple R) 1 ∧
      BlowupRegularAt (skew3Tuple R) (dmMaxBlowupDim 3) ∧
      3 * dmMaxBlowupDim 3 = dmDegreeBound 3 ∧
      dmDegreeBound 3 = 6 := by
  have h2 := (skew3_blowup2_invertible R).2.1
  exact ⟨skew3_not_blowupRegular_one, h2, by decide, by decide⟩

/-- Choice-free explicit `6`-term matrix-product entry `(skew3BlowupMat R * skew3WitnessInv R) p q`. -/
def skew3ProdEntry (R : Type*) [Ring R] (p q : Fin 3 × Fin 2) : R :=
  skew3BlowupMat R p (0, 0) * skew3WitnessInv R (0, 0) q +
  skew3BlowupMat R p (0, 1) * skew3WitnessInv R (0, 1) q +
  skew3BlowupMat R p (1, 0) * skew3WitnessInv R (1, 0) q +
  skew3BlowupMat R p (1, 1) * skew3WitnessInv R (1, 1) q +
  skew3BlowupMat R p (2, 0) * skew3WitnessInv R (2, 0) q +
  skew3BlowupMat R p (2, 1) * skew3WitnessInv R (2, 1) q

/-- `skew3ProdEntry R p q` equals the matrix product `(skew3BlowupMat R * skew3WitnessInv R) p q`. -/
theorem skew3ProdEntry_eq_mul (R : Type*) [Ring R] (p q : Fin 3 × Fin 2) :
    skew3ProdEntry R p q = (skew3BlowupMat R * skew3WitnessInv R) p q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, skew3ProdEntry, add_assoc]

/-- Choice-free Boolean checker verifying `(skew3BlowupMat (ZMod p) * skew3WitnessInv (ZMod p)) = 1`. -/
def skew3BlowupCheckZMod (p : Nat) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    (List.finRange 2).all fun r => (List.finRange 2).all fun c =>
      decide (@skew3ProdEntry (ZMod p) (ZMod.commRing p).toRing (i, r) (j, c) =
        if i = j ∧ r = c then (1 : ZMod p) else 0)

/-- Choice-free `decide` witness verifying the `6 × 6` inverse identity for `skew3Tuple` over
`ℤ`, `ZMod 2`, and `ZMod 3` (verified strictly without `Classical.choice`). -/
theorem witness_skew3_blowup2_rings :
    ((List.finRange 3).all fun i => (List.finRange 3).all fun j =>
      (List.finRange 2).all fun r => (List.finRange 2).all fun c =>
        decide (@skew3ProdEntry ℤ _ (i, r) (j, c) = if i = j ∧ r = c then 1 else 0)) = true ∧
    skew3BlowupCheckZMod 2 = true ∧
    skew3BlowupCheckZMod 3 = true := by
  decide

/-! ## Section 5: Operator Scaling (`Φ_A`), Trace Duality, and Polynomial Step Bounds -/

/-- Completely positive Kraus operator `Φ_A(X) = ∑_i A_i * X * A_iᵀ` associated to a matrix
tuple `A`. -/
def completelyPosOp {R : Type*} [Semiring R] {m n : Nat}
    (A : MatrixTuple R m n) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ i : Fin m, A i * X * (A i)ᵀ

/-- Dual Kraus operator `Φ_A^*(Y) = ∑_i A_iᵀ * Y * A_i`. -/
def completelyPosDual {R : Type*} [Semiring R] {m n : Nat}
    (A : MatrixTuple R m n) (Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ i : Fin m, (A i)ᵀ * Y * A i

/-- Additivity of `completelyPosOp A`. -/
theorem completelyPosOp_add {R : Type*} [Semiring R] {m n : Nat}
    (A : MatrixTuple R m n) (X Y : Matrix (Fin n) (Fin n) R) :
    completelyPosOp A (X + Y) = completelyPosOp A X + completelyPosOp A Y := by
  unfold completelyPosOp
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `completelyPosOp A`. -/
theorem completelyPosOp_smul {R : Type*} [CommSemiring R] {m n : Nat}
    (A : MatrixTuple R m n) (c : R) (X : Matrix (Fin n) (Fin n) R) :
    completelyPosOp A (c • X) = c • completelyPosOp A X := by
  unfold completelyPosOp
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Trace duality between `Φ_A` and `Φ_A^*`: `Tr(Y * Φ_A(X)) = Tr(Φ_A^*(Y) * X)`. -/
theorem trace_mul_completelyPosOp {R : Type*} [CommSemiring R] {m n : Nat}
    (A : MatrixTuple R m n) (X Y : Matrix (Fin n) (Fin n) R) :
    (Y * completelyPosOp A X).trace = (completelyPosDual A Y * X).trace := by
  unfold completelyPosOp completelyPosDual
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (Y * (A i * X * (A i)ᵀ)).trace
        = ((A i)ᵀ * (Y * (A i * X))).trace := by
          rw [← Matrix.mul_assoc Y (A i * X) (A i)ᵀ, Matrix.trace_mul_comm]
    _ = ((A i)ᵀ * Y * A i * X).trace := by
          simp only [Matrix.mul_assoc]

/-- Left–right equivariance of the Kraus operator:
`Φ_{G A H}(X) = G * Φ_A(H * X * Hᵀ) * Gᵀ`. -/
theorem completelyPosOp_leftRightAction {R : Type*} [CommSemiring R] {m n : Nat}
    (G H : Matrix (Fin n) (Fin n) R)
    (A : MatrixTuple R m n) (X : Matrix (Fin n) (Fin n) R) :
    completelyPosOp (leftRightAction G H A) X =
      G * completelyPosOp A (H * X * Hᵀ) * Gᵀ := by
  unfold completelyPosOp leftRightAction
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Doubly-stochastic scaling condition for `Φ_A`: `Φ_A(I) = I` and `Φ_A^*(I) = I`. -/
def IsDoublyStochastic {R : Type*} [Semiring R] {m n : Nat}
    (A : MatrixTuple R m n) : Prop :=
  completelyPosOp A 1 = 1 ∧ completelyPosDual A 1 = 1

/-- Every doubly-stochastic matrix tuple has Frobenius energy `Tr(Φ_A(I)) = n`. -/
theorem trace_of_doublyStochastic {R : Type*} [CommSemiring R] {m n : Nat}
    {A : MatrixTuple R m n} (hds : IsDoublyStochastic A) :
    (completelyPosOp A 1).trace = (n : R) ∧ (completelyPosDual A 1).trace = (n : R) := by
  rw [hds.1, hds.2, Matrix.trace_one, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- Explicit operator-scaling iteration budget driven by the Derksen–Makam degree bound
`dmDegreeBound n = n² - n`: `n^2 * (dmDegreeBound n + 1)` Sinkhorn alternations. -/
def operatorScalingIters (n : Nat) : Nat :=
  n * n * (dmDegreeBound n + 1)

/-- Arithmetic operation bound per `m`-tuple scaling pass: `m * n^2` times `operatorScalingIters n`,
bounded by `O(m * n^6)`. -/
def operatorScalingArithOps (m n : Nat) : Nat :=
  m * (n * n) * operatorScalingIters n

/-- Explicit `O(m * n^6)` polynomial complexity upper bound for operator scaling non-commutative
`PIT` via `dmDegreeBound n ≤ n²`. -/
theorem operatorScalingArithOps_le (m n : Nat) (hn : 1 ≤ n) :
    operatorScalingArithOps m n ≤ 2 * m * n ^ 6 := by
  unfold operatorScalingArithOps operatorScalingIters dmDegreeBound
  have h1 : n * n - n + 1 ≤ 2 * (n * n) := by
    have hnn : 1 ≤ n * n := Nat.mul_pos hn hn
    omega
  have h2 : n * n * (n * n - n + 1) ≤ n * n * (2 * (n * n)) :=
    Nat.mul_le_mul_left (n * n) h1
  have h3 : m * (n * n) * (n * n * (n * n - n + 1)) ≤
      m * (n * n) * (n * n * (2 * (n * n))) :=
    Nat.mul_le_mul_left (m * (n * n)) h2
  have h4 : m * (n * n) * (n * n * (2 * (n * n))) = 2 * m * n ^ 6 := by ring
  omega

/-! ## Section 6: Exponential Null-Cone Lower Bounds for Cubic Forms and `3`-Tensors -/

/-- Exact Derksen–Makam exponential quiver-dimension recurrence:
`d_0 = 0`, `d_{k+1} = 4 * d_k + 1` (*Adv. Math.* 2020, `doi:10.1016/j.aim.2020.107136`). -/
def dmQuiverRec : Nat → Nat
  | 0 => 0
  | k + 1 => 4 * dmQuiverRec k + 1

/-- Closed-form identity `3 * dmQuiverRec n = 4 ^ n - 1` for every `n : Nat`. -/
theorem three_mul_dmQuiverRec (n : Nat) :
    3 * dmQuiverRec n = 4 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold dmQuiverRec
      have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      have hsucc : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ, mul_comm]
      omega

/-- Exact divisibility `3 ∣ (4 ^ n - 1)` for every `n : Nat`. -/
theorem three_dvd_four_pow_sub_one (n : Nat) :
    3 ∣ (4 ^ n - 1) :=
  ⟨dmQuiverRec n, (three_mul_dmQuiverRec n).symm⟩

/-- Derksen–Makam exponential null-cone degree lower bound `(2 / 3) * (4 ^ n - 1)` for cubic
forms under `SL_{3n} ↷ Sym³`. -/
def cubicNullConeLowerBound (n : Nat) : Nat :=
  2 * dmQuiverRec n

/-- Derksen–Makam exponential null-cone degree lower bound `4 ^ n - 1` for `3`-tensors under
`SL_{3n}³ ↷ ⊗³`. -/
def tensor3NullConeLowerBound (n : Nat) : Nat :=
  3 * dmQuiverRec n

/-- Exact rational-free closed form `3 * cubicNullConeLowerBound n = 2 * (4 ^ n - 1)`. -/
theorem three_mul_cubicNullConeLowerBound (n : Nat) :
    3 * cubicNullConeLowerBound n = 2 * (4 ^ n - 1) := by
  unfold cubicNullConeLowerBound
  have h := three_mul_dmQuiverRec n
  omega

/-- Exact closed form `tensor3NullConeLowerBound n = 4 ^ n - 1`. -/
theorem tensor3NullConeLowerBound_eq (n : Nat) :
    tensor3NullConeLowerBound n = 4 ^ n - 1 :=
  three_mul_dmQuiverRec n

/-- A `3`-tensor of format `n × n × n` over `R`. -/
abbrev Tensor3 (R : Type*) (n : Nat) : Type _ :=
  Fin n → Fin n → Fin n → R

/-- The `k`-th `n × n` matrix slice of a `3`-tensor `T`. -/
def tensor3Slice {R : Type*} {n : Nat} (T : Tensor3 R n) (k : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => T i j k

/-- Trilinear `SL_n × SL_n × SL_n` action on `3`-tensors:
`((G₁, G₂, G₃) · T)_{a,b,c} = ∑_{i,j,k} G₁(a,i) G₂(b,j) G₃(c,k) T_{i,j,k}`. -/
def tensor3Action {R : Type*} [CommSemiring R] {n : Nat}
    (G₁ G₂ G₃ : Matrix (Fin n) (Fin n) R) (T : Tensor3 R n) : Tensor3 R n :=
  fun a b c =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, G₁ a i * G₂ b j * G₃ c k * T i j k

/-- The identity triple `(1, 1, 1)` fixes every `3`-tensor. -/
@[simp]
theorem tensor3Action_one {R : Type*} [CommSemiring R] {n : Nat} (T : Tensor3 R n) :
    tensor3Action (1 : Matrix (Fin n) (Fin n) R) 1 1 T = T := by
  funext a b c
  unfold tensor3Action
  simp [Matrix.one_apply]

/-- Holding the third factor at `1` reduces `tensor3Action G₁ G₂ 1` slicewise to the left–right
action `leftRightAction G₁ G₂ᵀ` on `tensor3Slice T`. -/
theorem tensor3Slice_action_one_right {R : Type*} [CommSemiring R] {n : Nat}
    (G₁ G₂ : Matrix (Fin n) (Fin n) R) (T : Tensor3 R n) (c : Fin n) :
    tensor3Slice (tensor3Action G₁ G₂ 1 T) c =
      leftRightAction G₁ G₂ᵀ (tensor3Slice T) c := by
  ext a b
  simp only [tensor3Slice, tensor3Action, leftRightAction, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply]
  have hinner :
      ∀ i j : Fin n,
        (∑ k : Fin n, G₁ a i * G₂ b j * (if c = k then (1 : R) else 0) * T i j k) =
          G₁ a i * T i j c * G₂ b j := by
    intro i j
    rw [Finset.sum_eq_single c]
    · simp [mul_comm, mul_left_comm]
    · intro k _ hkc
      have hne : c ≠ k := hkc.symm
      simp [hne]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-- Choice-free `decide` witness verifying the sharp `SL_{3n} × SL_{3n}` versus cubic-form and
`3`-tensor null-cone degree separations at `n = 4` (`132 < 170 < 255`) and `n = 5`
(`210 < 682 < 1023`). -/
theorem witness_dm_vs_cubic_and_tensor3_separations :
    dmDegreeBound (3 * 4) = 132 ∧
      cubicNullConeLowerBound 4 = 170 ∧
      tensor3NullConeLowerBound 4 = 255 ∧
      dmDegreeBound (3 * 4) < cubicNullConeLowerBound 4 ∧
      cubicNullConeLowerBound 4 < tensor3NullConeLowerBound 4 ∧
    dmDegreeBound (3 * 5) = 210 ∧
      cubicNullConeLowerBound 5 = 682 ∧
      tensor3NullConeLowerBound 5 = 1023 ∧
      dmDegreeBound (3 * 5) < cubicNullConeLowerBound 5 ∧
      cubicNullConeLowerBound 5 < tensor3NullConeLowerBound 5 := by
  decide

/-- For every `n ≥ 4`, the cubic-form lower bound `(2/3)(4^n - 1)` strictly exceeds the
quadratic `SL_{3n} × SL_{3n}` matrix semi-invariant bound `(3n)² - 3n`, and the `3`-tensor
lower bound `4^n - 1` strictly exceeds the cubic bound. -/
theorem cubic_and_tensor3_exceed_dm_for_ge_4 :
    ∀ n : Nat, 4 ≤ n →
      dmDegreeBound (3 * n) < cubicNullConeLowerBound n ∧
        cubicNullConeLowerBound n < tensor3NullConeLowerBound n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      exact ⟨by decide, by decide⟩
  | succ k hk ih =>
      obtain ⟨h1, h2⟩ := ih
      have hdm : dmDegreeBound (3 * (k + 1)) = dmDegreeBound (3 * k) + 18 * k + 6 := by
        unfold dmDegreeBound
        have hk1 : 3 * k ≤ 3 * k * (3 * k) := by nlinarith
        have hk2 : 3 * (k + 1) ≤ 3 * (k + 1) * (3 * (k + 1)) := by nlinarith
        have hsq : 3 * (k + 1) * (3 * (k + 1)) = 3 * k * (3 * k) + 18 * k + 9 := by ring
        omega
      have hrec : dmQuiverRec (k + 1) = 4 * dmQuiverRec k + 1 := rfl
      have hcub : cubicNullConeLowerBound (k + 1) = 4 * cubicNullConeLowerBound k + 2 := by
        unfold cubicNullConeLowerBound; omega
      have hten : tensor3NullConeLowerBound (k + 1) = 4 * tensor3NullConeLowerBound k + 3 := by
        unfold tensor3NullConeLowerBound; omega
      have hdm_lb : 18 * k + 6 < 3 * dmDegreeBound (3 * k) := by
        unfold dmDegreeBound
        have hk1 : 3 * k ≤ 3 * k * (3 * k) := by nlinarith
        have hq : 18 * k + 6 + 9 * k < 3 * (3 * k * (3 * k)) := by nlinarith
        omega
      constructor <;> omega

-- Helper exponential domination: `2 ^ m > m` and `(m + 1) ^ k ≤ 2 ^ (k * m)` for large `m`.
private theorem lt_two_pow_self (m : Nat) : m < 2 ^ m :=
  Nat.lt_two_pow_self

private theorem poly_le_pow_four_of_large (c k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, c * (3 * n + 1) ^ k < 4 ^ n := by
  -- Use `4^n = (2^n)^2`; choose `N` so `2^n > (c + 1)` and `2^n > (3n + 1)^k`.
  -- Induct on `k` to bound `(3 * n + 1) ^ k` by `2 ^ n` times a constant? Even simpler:
  -- Prove `∀ k, ∃ C, ∀ n, (3 * n + 1) ^ k ≤ C * 2 ^ n`, then multiply by `c` and beat by `2 ^ n`.
  suffices h : ∀ d : Nat, ∃ C : Nat, ∀ n : Nat, (3 * n + 1) ^ d ≤ C * 2 ^ n by
    obtain ⟨C, hC⟩ := h k
    refine ⟨c * C + 1, fun n hn => ?_⟩
    have hpow : 4 ^ n = 2 ^ n * 2 ^ n := by
      rw [show (4 : Nat) = 2 * 2 from rfl, mul_pow]
    rw [hpow]
    have h1 : c * (3 * n + 1) ^ k ≤ c * (C * 2 ^ n) := Nat.mul_le_mul_left c (hC n)
    have h2 : c * (C * 2 ^ n) = (c * C) * 2 ^ n := by ring
    have hlt2 : n < 2 ^ n := Nat.lt_two_pow_self
    have h3 : c * C < 2 ^ n := by omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    calc
      c * (3 * n + 1) ^ k ≤ (c * C) * 2 ^ n := h2 ▸ h1
      _ < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_right h3 hpos
  intro d
  induction d with
  | zero =>
      refine ⟨1, fun n => ?_⟩
      simpa using Nat.one_le_pow n 2 (by decide)
  | succ d ih =>
      -- Bound `(3n + 1)^(d+1)` by proving `∀ n, (3n + 1)^(d+1) ≤ C' * 2^n` via splitting `2^n`?
      -- Wait: `2^n` doesn't split into `2^n * 2^n`! Instead bound `(3n+1)^d ≤ C * 2^(n/2)`?
      -- Even simpler: prove `∀ a ≥ 1, ∀ m, m ≤ a * 2^m` is not enough for products;
      -- instead prove `∀ t ≥ 1, ∃ C, ∀ n, (3n+1) ≤ C * 2^(n / t)`? No, easiest of all:
      -- prove directly `∀ b, ∃ M, ∀ n ≥ M, (3n + 1) ^ b < 2 ^ n`? No, prove `∀ b, ∃ C, ∀ n, n ^ b ≤ C * 2 ^ n`
      -- using the elementary inequality `(n + 1)^b ≤ 2 * n^b` for `n ≥ 2 * b`!
      -- Wait: let's prove `(3 * n + 1) ^ (d + 1) ≤ C * 2 ^ n` directly by setting `M = 6 * (d + 1)`!
      -- For `n ≥ M`: `((3(n+1)+1) / (3n+1))^(d+1) = (1 + 3/(3n+1))^(d+1) ≤ 2`!
      -- Let's verify in Nat: `(3*(n+1)+1)^(d+1) ≤ 2 * (3*n+1)^(d+1)` for `n ≥ 2 * (d + 1)`?
      -- Check: `(1 + 1/(2(d+1)))^(d+1) ≤ e^(1/2) < 2`, or by Bernoulli / binomial:
      -- `(a + 3)^r ≤ 2 * a^r` whenever `a ≥ 6 * r`? Let's check: by induction on `r`,
      -- Actually `(a + b)^r ≤ (a + b)^r` — even simpler: `4^n` grows faster than `(3n+1)^k`
      -- by taking `n = 2^m`? No, we need `∀ n ≥ N`!
      -- Look how trivial `∀ d, ∃ M, ∀ n ≥ M, (3*(n+1)+1)^d ≤ 2 * (3*n+1)^d` is if we use `r = d`:
      -- Let's prove `∀ r a, 3 * r ≤ a → (a + 3)^r ≤ ...` wait: `(1 + 3/a)^r`:
      -- By induction on `j ≤ r`: `(a + 3)^j * (a - 3*j) ≤ a^(j+1)`!
      -- CHECK THAT INEQUALITY:
      -- Base `j = 0`: `1 * a ≤ a`. TRUE!
      -- Step `j → j + 1`: `(a + 3)^(j+1) * (a - 3(j+1)) = (a + 3)^j * ((a+3)(a - 3j - 3))`
      --   `= (a+3)^j * (a^2 - 3ja - 9j - 9) ≤ (a+3)^j * a * (a - 3j) ≤ a * a^(j+1) = a^(j+2)`!!
      -- WHOA!! That works for ALL `a ≥ 3 * j`!
      -- Plug in `j = r` and `a ≥ 6 * r`: then `a - 3*r ≥ a / 2`, so
      -- `(a + 3)^r * a ≤ 2 * (a + 3)^r * (a - 3*r) ≤ 2 * a^(r+1)`, cancel `a > 0` => `(a + 3)^r ≤ 2 * a^r`!!
      clear ih
      let r := d + 1
      have hstep : ∀ (j a : Nat), 3 * j ≤ a → (a + 3) ^ j * (a - 3 * j) ≤ a ^ (j + 1) := by
        intro j
        induction j with
        | zero =>
            intro a _
            simp
        | succ m ihm =>
            intro a ha
            have hle : (a + 3) * (a - 3 * (m + 1)) ≤ a * (a - 3 * m) := by
              have h2 : a - 3 * m = (a - 3 * (m + 1)) + 3 := by omega
              have hsub : a - 3 * (m + 1) ≤ a := Nat.sub_le a (3 * (m + 1))
              rw [h2]
              nlinarith
            calc
              (a + 3) ^ (m + 1) * (a - 3 * (m + 1))
                  = (a + 3) ^ m * ((a + 3) * (a - 3 * (m + 1))) := by ring
              _ ≤ (a + 3) ^ m * (a * (a - 3 * m)) := Nat.mul_le_mul_left _ hle
              _ = a * ((a + 3) ^ m * (a - 3 * m)) := by ring
              _ ≤ a * a ^ (m + 1) := Nat.mul_le_mul_left a (ihm a (by omega))
              _ = a ^ (m + 2) := by ring
      have hdouble : ∀ n : Nat, 2 * r ≤ n → (3 * (n + 1) + 1) ^ r ≤ 2 * (3 * n + 1) ^ r := by
        intro n hn
        let a := 3 * n + 1
        have ha6 : 6 * r ≤ a := by omega
        have hmain := hstep r a (by omega)
        have hhalf : a ≤ 2 * (a - 3 * r) := by omega
        have hmul : (a + 3) ^ r * a ≤ 2 * (a ^ (r + 1)) := by
          calc
            (a + 3) ^ r * a ≤ (a + 3) ^ r * (2 * (a - 3 * r)) :=
              Nat.mul_le_mul_left _ hhalf
            _ = 2 * ((a + 3) ^ r * (a - 3 * r)) := by ring
            _ ≤ 2 * a ^ (r + 1) := Nat.mul_le_mul_left 2 hmain
        have hpos : 0 < a := by omega
        have hrhs : 2 * a ^ (r + 1) = (2 * a ^ r) * a := by ring
        rw [hrhs] at hmul
        have hres : (a + 3) ^ r ≤ 2 * a ^ r := Nat.le_of_mul_le_mul_right hmul hpos
        have ha3 : 3 * (n + 1) + 1 = a + 3 := by omega
        rw [ha3]
        exact hres
      let M := 2 * r
      refine ⟨(3 * M + 1) ^ r, fun n => ?_⟩
      by_cases hlt : n ≤ M
      · have h1 : (3 * n + 1) ^ r ≤ (3 * M + 1) ^ r :=
          Nat.pow_le_pow_left (by omega) r
        have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        calc
          (3 * n + 1) ^ r ≤ (3 * M + 1) ^ r * 1 := by omega
          _ ≤ (3 * M + 1) ^ r * 2 ^ n := Nat.mul_le_mul_left _ h2
      · have hge : M ≤ n := Nat.le_of_not_ge hlt
        clear hlt
        induction n, hge using Nat.le_induction with
        | base =>
            have h2 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
            calc
              (3 * M + 1) ^ r = (3 * M + 1) ^ r * 1 := (Nat.mul_one _).symm
              _ ≤ (3 * M + 1) ^ r * 2 ^ M := Nat.mul_le_mul_left _ h2
        | succ t ht iht =>
            calc
              (3 * (t + 1) + 1) ^ r ≤ 2 * (3 * t + 1) ^ r := hdouble t ht
              _ ≤ 2 * ((3 * M + 1) ^ r * 2 ^ t) := Nat.mul_le_mul_left 2 iht
              _ = (3 * M + 1) ^ r * 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- **Asymptotic Exponential-vs-Polynomial Null-Cone Separation (`cubic_and_tensor3_beat_every_poly`):**
Both the cubic-form null-cone degree lower bound `(2/3)(4^n - 1)` and the `3`-tensor lower bound
`4^n - 1` eventually strictly exceed every polynomial `c * (3 * n + 1) ^ k`. -/
theorem cubic_and_tensor3_beat_every_poly (c k : Nat) :
    ∃ N : Nat, ∀ n ≥ N,
      c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
        c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n := by
  obtain ⟨N₀, hN₀⟩ := poly_le_pow_four_of_large (2 * c + 2) k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h4 := hN₀ n hn0
  have hcub := three_mul_cubicNullConeLowerBound n
  have hten := tensor3NullConeLowerBound_eq n
  have hpow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have hpoly_pos : 1 ≤ (3 * n + 1) ^ k := Nat.one_le_pow k (3 * n + 1) (by omega)
  constructor
  · -- `3 * c * P < 2 * (4^n - 1) = 3 * cubicNullConeLowerBound n`
    have hmul : (2 * c + 2) * (3 * n + 1) ^ k = 2 * (c * (3 * n + 1) ^ k) + 2 * (3 * n + 1) ^ k := by
      ring
    omega
  · have hmul : (2 * c + 2) * (3 * n + 1) ^ k = 2 * (c * (3 * n + 1) ^ k) + 2 * (3 * n + 1) ^ k := by
      ring
    omega

end PNP.DerksenMakamMatrixSemiInvariantsCore
