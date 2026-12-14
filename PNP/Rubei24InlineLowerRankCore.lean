/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LandsbergExactMatMulRankCore
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Inline Lower-Rank Bounds (`Theorem 9`), Alternating Foundations, and Shearer Projection (`Lemma 15`)

This module builds the self-contained algebraic core for formalizing Elena Rubei's paper
*Affine subspaces of matrices with rank in a range* (*The Electronic Journal of Linear Algebra*,
Vol. 40, 2024, `doi:10.13001/ela.2024.8817`, `arXiv:2405.04694`), discharging external linear-algebra
prerequisites inline without axioms or black boxes:

1. **Affine Matrix Subspaces, Field-Cardinality Guards, and Normal Forms (`Section 1`):**
   - Defines `HasAtLeastCard K c` (uniformly covering finite and infinite fields),
     `AffMatSubspace K m n`, `RankGe`, `RankLe`, `HasMinRank`, `HasMaxRank`, and
     `InAffRankRange`.
   - Proves standard rank normal form (`exists_equiv_stdRankBlock`), the orthogonal-subspace
     dimension bound (`finrank_add_finrank_le_of_dotProduct_eq_zero`), the arbitrary-characteristic
     hyperbolic isotropic bound (`finrank_le_of_hyperbolic_isotropic`, valid in `char(K) = 2`),
     and dual hyperplane separation (`exists_dotProduct_eq_one_and_orth`).
2. **Exact Border-Adjugate Identity and Inline `Theorem 9` (`Section 2`):**
   - Proves `det_borderMat_eq` (`det [a, uᵀ ; v, C] = a * det(C) - u ⬝ᵥ (C.adjugate *ᵥ v)`)
     over every commutative ring `R`, specializing cleanly to both `a = 1` (`Theorem 9`) and
     `a = 0` (`Theorem 11`, `Theorem 12`, and `Remark 18`).
   - Proves `dim_le_of_one_add_det_ne_zero` (`dim U ≤ t(t - 1)/2` for `I_t + U ⊆ GL_t(K)` with
     `|K| ≥ t`) and inline `Theorem 9` (`theorem9_of_hasAtLeastCard_minRank` and
     `theorem9_of_rank_range`: `dim S ≤ mn - s(s + 1)/2` under the sharp `|K| ≥ r` guard).
3. **Alternating Matrices and Symplectic Blocks (`Section 3`):**
   - Defines `IsAlternating` (`A i i = 0` and `A i j = -A j i`, valid in every characteristic
     including `char(K) = 2` and equivalent to `Aᵀ = -A` when `char(K) ≠ 2`), proves
     `IsAlternating.dotProduct_mulVec_self`, congruence invariance, `finrank_altSubmodule`, and
     basic identities for `stdSymplectic` (`J_{2k}`) and `stdAltBlock` (`J_{2k} ⊕ 0`).
4. **Inline Three-Projection Shearer Inequality (`Lemma 15`, `Section 4`):**
   - Proves `shearer_three_projections` (`2 * dim V ≤ dim π₁₂(V) + dim π₂₃(V) + dim π₁₃(V)`)
     via pairwise disjoint coordinate kernels, product projection subadditivity
     (`finrank_le_sum_proj`), and Rubei's `Lemma 15` (`lemma15_rubei_shearer_product`).
-/

set_option autoImplicit false

namespace PNP.Rubei24InlineLowerRankCore

open scoped BigOperators Matrix
open PNP.LandsbergExactMatMulRankCore

/-! ## Section 1: Affine Matrix Subspaces, Field Cardinality, and Basic Rank Tools -/

/-- A type `K` has cardinality at least `c` when it contains a finite subset of size at least `c`.
This formulation works uniformly for both finite and infinite fields. -/
def HasAtLeastCard (K : Type*) (c : Nat) : Prop :=
  ∃ s : Finset K, c ≤ s.card

/-- Monotonicity of `HasAtLeastCard` in the lower bound. -/
theorem hasAtLeastCard_mono {K : Type*} {c₁ c₂ : Nat}
    (h : HasAtLeastCard K c₂) (hle : c₁ ≤ c₂) : HasAtLeastCard K c₁ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hle.trans hs⟩

/-- Every finite type of cardinality at least `c` satisfies `HasAtLeastCard K c`. -/
theorem hasAtLeastCard_of_fintype {K : Type*} [Fintype K] {c : Nat}
    (h : c ≤ Fintype.card K) : HasAtLeastCard K c :=
  ⟨Finset.univ, by simpa using h⟩

/-- Every infinite type satisfies `HasAtLeastCard K c` for every `c : Nat`. -/
theorem hasAtLeastCard_of_infinite {K : Type*} [Infinite K] (c : Nat) :
    HasAtLeastCard K c := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K c
  exact ⟨s, hs.ge⟩

/-- `ZMod p` has cardinality at least `c` whenever `c ≤ p` (for `p ≠ 0`). -/
theorem hasAtLeastCard_zmod {p c : Nat} [NeZero p] (h : c ≤ p) :
    HasAtLeastCard (ZMod p) c :=
  hasAtLeastCard_of_fintype (by simpa [ZMod.card] using h)

/-- Every field has cardinality at least `2`. -/
theorem hasAtLeastCard_two_of_field (K : Type*) [Field K] : HasAtLeastCard K 2 := by
  classical
  refine ⟨({0, 1} : Finset K), ?_⟩
  rw [Finset.card_pair zero_ne_one]

/-- If `|K| ≥ c` and `bad.card < c`, then there exists an element of `K` outside `bad`. -/
theorem exists_notMem_of_hasAtLeastCard {K : Type*} [DecidableEq K] {c : Nat}
    (hK : HasAtLeastCard K c) (bad : Finset K) (hbad : bad.card < c) :
    ∃ x : K, x ∉ bad := by
  obtain ⟨s, hs⟩ := hK
  have hlt : bad.card < s.card := lt_of_lt_of_le hbad hs
  obtain ⟨x, _, hxn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨x, hxn⟩

/-- Over a field `K` with `|K| ≥ c`, a polynomial of degree strictly less than `c` that vanishes
everywhere on `K` is the zero polynomial. -/
theorem poly_eq_zero_of_eval_eq_zero_of_hasAtLeastCard {K : Type*} [Field K] {c : Nat}
    (hK : HasAtLeastCard K c) {p : Polynomial K} (hdeg : p.natDegree < c)
    (heval : ∀ x : K, p.eval x = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := hK
  have hsub : s ⊆ p.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact heval x
  have h1 : s.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have h3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Over a field `K` with `|K| ≥ c`, a polynomial of degree strictly less than `c - 1` that
vanishes on all nonzero elements of `K` is the zero polynomial. -/
theorem poly_eq_zero_of_eval_ne_zero_eq_zero {K : Type*} [Field K] {c : Nat}
    (hK : HasAtLeastCard K c) {p : Polynomial K} (hdeg : p.natDegree + 1 < c)
    (heval : ∀ x : K, x ≠ 0 → p.eval x = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := hK
  let s' : Finset K := s.erase 0
  have hs' : c - 1 ≤ s'.card := by
    have h1 : s.card - 1 ≤ s'.card := Finset.pred_card_le_card_erase
    omega
  have hsub : s' ⊆ p.roots.toFinset := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact heval x hx0
  have h1 : s'.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have h3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Pushing a subspace forward along an injective linear map preserves `finrank`. -/
theorem finrank_map_of_injective {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (S : Submodule K V) :
    Module.finrank K (S.map f) = Module.finrank K S :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf S)).symm

/-- The `finrank` of the span of a finite indexed family `f : ι → V` is at most `Fintype.card ι`. -/
theorem finrank_span_range_le_card {K V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Fintype ι] (f : ι → V) :
    Module.finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card ι := by
  classical
  calc Module.finrank K (Submodule.span K (Set.range f))
      ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
    _ = (Finset.univ.image f).card := by rw [Set.toFinset_range]
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card ι := Finset.card_univ

/-- Splitting equivalence `Fin r ⊕ Fin (n - r) ≃ Fin n` whenever `r ≤ n`. -/
def splitFinEquiv (r n : Nat) (h : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n where
  toFun s := match s with
    | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    | Sum.inr i => ⟨r + i.val, by omega⟩
  invFun j :=
    if hj : j.val < r then Sum.inl ⟨j.val, hj⟩ else Sum.inr ⟨j.val - r, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr i =>
        have hnot : ¬ (r + i.val < r) := by omega
        simp [hnot]
  right_inv j := by
    by_cases hj : j.val < r
    · simp [hj]
    · ext; simp [hj]; omega

/-- An affine subspace `base + dir` of `m × n` matrices over a field `K`. -/
structure AffMatSubspace (K : Type*) [Field K] (m n : Nat) where
  -- A base point belonging to the affine subspace.
  base : Matrix (Fin m) (Fin n) K
  -- The underlying linear direction subspace.
  dir : Submodule K (Matrix (Fin m) (Fin n) K)

/-- Membership of a matrix `M` in the affine subspace `S = S.base + S.dir`. -/
def AffMatSubspace.mem {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (M : Matrix (Fin m) (Fin n) K) : Prop :=
  M - S.base ∈ S.dir

/-- The base point of an affine subspace belongs to it. -/
theorem AffMatSubspace.base_mem {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) : S.mem S.base := by
  simp [AffMatSubspace.mem]

/-- `S.base + X` belongs to `S` whenever `X ∈ S.dir`. -/
theorem AffMatSubspace.add_mem {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {X : Matrix (Fin m) (Fin n) K} (hX : X ∈ S.dir) :
    S.mem (S.base + X) := by
  simpa [AffMatSubspace.mem] using hX

/-- Affine combination closure: `a • A + (1 - a) • B ∈ S` whenever `A, B ∈ S`. -/
theorem AffMatSubspace.affineComb_mem {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {A B : Matrix (Fin m) (Fin n) K}
    (hA : S.mem A) (hB : S.mem B) (a : K) :
    S.mem (a • A + (1 - a) • B) := by
  have hEq : a • A + (1 - a) • B - S.base = a • (A - S.base) + (1 - a) • (B - S.base) := by
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  rw [AffMatSubspace.mem, hEq]
  exact S.dir.add_mem (S.dir.smul_mem a hA) (S.dir.smul_mem (1 - a) hB)

/-- Difference of two matrices in `S` lies in `S.dir`. -/
theorem AffMatSubspace.sub_mem_dir {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {A B : Matrix (Fin m) (Fin n) K}
    (hA : S.mem A) (hB : S.mem B) : A - B ∈ S.dir := by
  have hEq : A - B = (A - S.base) - (B - S.base) := by abel
  rw [hEq]
  exact S.dir.sub_mem hA hB

/-- Re-basing an affine subspace at any point `G ∈ S` preserves membership and dimension. -/
def AffMatSubspace.rebase {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (G : Matrix (Fin m) (Fin n) K) : AffMatSubspace K m n :=
  ⟨G, S.dir⟩

/-- Re-basing at `G ∈ S` preserves membership identically. -/
theorem AffMatSubspace.mem_rebase_iff {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {G : Matrix (Fin m) (Fin n) K} (hG : S.mem G)
    (M : Matrix (Fin m) (Fin n) K) : (S.rebase G).mem M ↔ S.mem M := by
  constructor
  · intro hM
    have hEq : M - S.base = (M - G) + (G - S.base) := by abel
    rw [AffMatSubspace.mem, hEq]
    exact S.dir.add_mem hM hG
  · intro hM
    exact S.sub_mem_dir hM hG

/-- Dimension of an affine subspace `S` (defined as the `K`-finrank of its direction). -/
noncomputable def AffMatSubspace.dim {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) : Nat :=
  Module.finrank K S.dir

/-- Every matrix in `S` has rank at least `s`. -/
def RankGe {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (s : Nat) : Prop :=
  ∀ M : Matrix (Fin m) (Fin n) K, S.mem M → s ≤ M.rank

/-- Every matrix in `S` has rank at most `r`. -/
def RankLe {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (r : Nat) : Prop :=
  ∀ M : Matrix (Fin m) (Fin n) K, S.mem M → M.rank ≤ r

/-- `s` is the exact minimum rank attained on `S`. -/
def HasMinRank {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (s : Nat) : Prop :=
  RankGe S s ∧ ∃ M : Matrix (Fin m) (Fin n) K, S.mem M ∧ M.rank = s

/-- `r` is the exact maximum rank attained on `S`. -/
def HasMaxRank {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (r : Nat) : Prop :=
  RankLe S r ∧ ∃ M : Matrix (Fin m) (Fin n) K, S.mem M ∧ M.rank = r

/-- Rubei's family `𝒜^K(m × n; s, r)`: `s = min {rk(A) | A ∈ S}` and `r = max {rk(A) | A ∈ S}`. -/
def InAffRankRange {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (s r : Nat) : Prop :=
  HasMinRank S s ∧ HasMaxRank S r

/-- Every affine matrix subspace attains a minimum rank `t`. -/
theorem exists_hasMinRank {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) : ∃ t : Nat, HasMinRank S t := by
  classical
  let P : Nat → Prop := fun t => ∃ M : Matrix (Fin m) (Fin n) K, S.mem M ∧ M.rank = t
  have hP : ∃ t, P t := ⟨S.base.rank, S.base, S.base_mem, rfl⟩
  refine ⟨Nat.find hP, ?_, Nat.find_spec hP⟩
  intro M hM
  exact Nat.find_min' hP ⟨M, hM, rfl⟩

/-- Every affine matrix subspace attains a maximum rank `r' ≤ min m n`. -/
theorem exists_hasMaxRank {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) : ∃ r' : Nat, HasMaxRank S r' := by
  classical
  let T : Finset Nat :=
    (Finset.range (n + 1)).filter fun k => ∃ M : Matrix (Fin m) (Fin n) K, S.mem M ∧ M.rank = k
  have hne : T.Nonempty := by
    refine ⟨S.base.rank, Finset.mem_filter.mpr ⟨?_, S.base, S.base_mem, rfl⟩⟩
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Matrix.rank_le_width S.base)
  refine ⟨T.max' hne, ?_, (Finset.mem_filter.mp (Finset.max'_mem T hne)).2⟩
  intro M hM
  apply Finset.le_max'
  refine Finset.mem_filter.mpr ⟨?_, M, hM, rfl⟩
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (Matrix.rank_le_width M)

/-- Multiplying on the left by an invertible matrix preserves rank. -/
theorem rank_mul_left_of_det_ne_zero {K : Type*} [Field K] {m n : Nat}
    {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0) (M : Matrix (Fin m) (Fin n) K) :
    (P * M).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_right P M
  · have hinv : P⁻¹ * (P * M) = M := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul]
    calc M.rank = (P⁻¹ * (P * M)).rank := by rw [hinv]
      _ ≤ (P * M).rank := Matrix.rank_mul_le_right P⁻¹ (P * M)

/-- Multiplying on the right by an invertible matrix preserves rank. -/
theorem rank_mul_right_of_det_ne_zero {K : Type*} [Field K] {m n : Nat}
    (M : Matrix (Fin m) (Fin n) K) {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) :
    (M * Q).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_left M Q
  · have hinv : (M * Q) * Q⁻¹ = M := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ), Matrix.mul_one]
    calc M.rank = ((M * Q) * Q⁻¹).rank := by rw [hinv]
      _ ≤ (M * Q).rank := Matrix.rank_mul_le_left (M * Q) Q⁻¹

/-- Left-right equivalence `M ↦ P * M * Q` as a linear equivalence when `P` and `Q` are
invertible. -/
noncomputable def mulLeftRightEquiv {K : Type*} [Field K] {m n : Nat}
    {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) :
    Matrix (Fin m) (Fin n) K ≃ₗ[K] Matrix (Fin m) (Fin n) K where
  toFun M := P * M * Q
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]
  invFun M := P⁻¹ * M * Q⁻¹
  left_inv M := by
    have hP' := isUnit_iff_ne_zero.mpr hP
    have hQ' := isUnit_iff_ne_zero.mpr hQ
    calc P⁻¹ * (P * M * Q) * Q⁻¹
        = (P⁻¹ * P) * M * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [Matrix.nonsing_inv_mul P hP', Matrix.mul_nonsing_inv Q hQ',
          Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    have hP' := isUnit_iff_ne_zero.mpr hP
    have hQ' := isUnit_iff_ne_zero.mpr hQ
    calc P * (P⁻¹ * M * Q⁻¹) * Q
        = (P * P⁻¹) * M * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_nonsing_inv P hP', Matrix.nonsing_inv_mul Q hQ',
          Matrix.one_mul, Matrix.mul_one]

/-- Transporting an affine subspace along an invertible equivalence `M ↦ P * M * Q`. -/
noncomputable def AffMatSubspace.mapLR {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) : AffMatSubspace K m n :=
  ⟨P * S.base * Q, S.dir.map (mulLeftRightEquiv hP hQ).toLinearMap⟩

/-- `mapLR` preserves dimension. -/
theorem AffMatSubspace.dim_mapLR {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) :
    (S.mapLR hP hQ).dim = S.dim :=
  LinearEquiv.finrank_map_eq (mulLeftRightEquiv hP hQ) S.dir

/-- Membership in `S.mapLR hP hQ` holds iff the preimage lies in `S`. -/
theorem AffMatSubspace.mem_mapLR_iff {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) (M : Matrix (Fin m) (Fin n) K) :
    (S.mapLR hP hQ).mem M ↔ S.mem (P⁻¹ * M * Q⁻¹) := by
  let e := mulLeftRightEquiv hP hQ
  change M - e S.base ∈ S.dir.map e.toLinearMap ↔ e.symm M - S.base ∈ S.dir
  constructor
  · rintro ⟨X, hX, hEq⟩
    have h1 : e.symm (e X) = e.symm (M - e S.base) := congrArg e.symm hEq
    rw [e.symm_apply_apply, map_sub, e.symm_apply_apply] at h1
    rwa [← h1]
  · intro h
    refine ⟨e.symm M - S.base, h, ?_⟩
    change e (e.symm M - S.base) = M - e S.base
    rw [map_sub, e.apply_symm_apply]

/-- `mapLR` preserves `RankGe`. -/
theorem AffMatSubspace.rankGe_mapLR {K : Type*} [Field K] {m n s : Nat}
    {S : AffMatSubspace K m n} {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) (h : RankGe S s) :
    RankGe (S.mapLR hP hQ) s := by
  intro M hM
  have hpre := (S.mem_mapLR_iff hP hQ M).mp hM
  have hEq : M = P * (P⁻¹ * M * Q⁻¹) * Q := ((mulLeftRightEquiv hP hQ).apply_symm_apply M).symm
  rw [hEq, rank_mul_right_of_det_ne_zero _ hQ, rank_mul_left_of_det_ne_zero hP]
  exact h _ hpre

/-- `mapLR` preserves `RankLe`. -/
theorem AffMatSubspace.rankLe_mapLR {K : Type*} [Field K] {m n r : Nat}
    {S : AffMatSubspace K m n} {P : Matrix (Fin m) (Fin m) K} (hP : P.det ≠ 0)
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Q.det ≠ 0) (h : RankLe S r) :
    RankLe (S.mapLR hP hQ) r := by
  intro M hM
  have hpre := (S.mem_mapLR_iff hP hQ M).mp hM
  have hEq : M = P * (P⁻¹ * M * Q⁻¹) * Q := ((mulLeftRightEquiv hP hQ).apply_symm_apply M).symm
  rw [hEq, rank_mul_right_of_det_ne_zero _ hQ, rank_mul_left_of_det_ne_zero hP]
  exact h _ hpre

/-- Transposing an affine subspace of `m × n` matrices into `n × m` matrices. -/
def AffMatSubspace.transpose {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) : AffMatSubspace K n m :=
  ⟨S.baseᵀ, S.dir.map (Matrix.transposeLinearEquiv (Fin m) (Fin n) K K).toLinearMap⟩

/-- Transposition preserves affine subspace dimension. -/
theorem AffMatSubspace.dim_transpose {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) : S.transpose.dim = S.dim :=
  LinearEquiv.finrank_map_eq (Matrix.transposeLinearEquiv (Fin m) (Fin n) K K) S.dir

/-- Membership in `S.transpose` holds iff the transpose lies in `S`. -/
theorem AffMatSubspace.mem_transpose_iff {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (M : Matrix (Fin n) (Fin m) K) :
    S.transpose.mem M ↔ S.mem Mᵀ := by
  constructor
  · rintro ⟨X, hX, hEq⟩
    have h1 : X = Mᵀ - S.base := by
      have h2 := congrArg Matrix.transpose hEq
      simpa [AffMatSubspace.transpose] using h2
    rw [AffMatSubspace.mem, ← h1]
    exact hX
  · intro hM
    exact ⟨Mᵀ - S.base, hM, by simp [AffMatSubspace.transpose]⟩

/-- Transposition preserves `RankGe`, `RankLe`, and `InAffRankRange`. -/
theorem AffMatSubspace.inAffRankRange_transpose {K : Type*} [Field K] {m n s r : Nat}
    {S : AffMatSubspace K m n} (h : InAffRankRange S s r) :
    InAffRankRange S.transpose s r := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro M hM
    rw [← Matrix.rank_transpose]
    exact h.1.1 Mᵀ ((S.mem_transpose_iff M).mp hM)
  · obtain ⟨M, hM, hrank⟩ := h.1.2
    exact ⟨Mᵀ, (S.mem_transpose_iff Mᵀ).mpr (by simpa using hM), by simpa using hrank⟩
  · intro M hM
    rw [← Matrix.rank_transpose]
    exact h.2.1 Mᵀ ((S.mem_transpose_iff M).mp hM)
  · obtain ⟨M, hM, hrank⟩ := h.2.2
    exact ⟨Mᵀ, (S.mem_transpose_iff Mᵀ).mpr (by simpa using hM), by simpa using hrank⟩

/-- Top-left block embedding of `t × t` matrices into `m × n` matrices (padded with zeros). -/
def topLeftEmbed (K : Type*) [Field K] {m n t : Nat} :
    Matrix (Fin t) (Fin t) K →ₗ[K] Matrix (Fin m) (Fin n) K where
  toFun A := Matrix.of fun i j =>
    if hi : i.val < t then if hj : j.val < t then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  map_add' A B := by
    ext i j; by_cases hi : i.val < t <;> by_cases hj : j.val < t <;> simp [hi, hj]
  map_smul' c A := by
    ext i j; by_cases hi : i.val < t <;> by_cases hj : j.val < t <;> simp [hi, hj]

/-- `topLeftEmbed` is injective whenever `t ≤ m` and `t ≤ n`. -/
theorem topLeftEmbed_injective {K : Type*} [Field K] {m n t : Nat}
    (hm : t ≤ m) (hn : t ≤ n) :
    Function.Injective (topLeftEmbed K (m := m) (n := n) (t := t)) := by
  intro A B hEq
  ext i j
  have hij := congrFun (congrFun hEq ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
    ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
  simpa [topLeftEmbed, i.isLt, j.isLt] using hij

/-- Zero-padding via `topLeftEmbed` does not increase matrix rank. -/
theorem rank_topLeftEmbed_le {K : Type*} [Field K] {m n t : Nat}
    (B : Matrix (Fin t) (Fin t) K) :
    (topLeftEmbed K (m := m) (n := n) B).rank ≤ B.rank := by
  let L : Matrix (Fin m) (Fin t) K := Matrix.of fun i k => if i.val = k.val then 1 else 0
  let R : Matrix (Fin t) (Fin n) K := Matrix.of fun k j => if k.val = j.val then 1 else 0
  have hfac : topLeftEmbed K (m := m) (n := n) B = L * B * R := by
    ext i j
    simp only [Matrix.mul_apply, L, R, topLeftEmbed, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply]
    by_cases hi : i.val < t
    · by_cases hj : j.val < t
      · rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin t)]
        · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin t)]
          · simp [hi, hj]
          · intro k _ hk
            have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, hj, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : k.val ≠ j.val := fun h => hj (h ▸ k.isLt)
        simp [hne]
    · simp only [hi, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_zero]
      · simp
      · intro l _
        have hne : i.val ≠ l.val := fun h => hi (h ▸ l.isLt)
        simp [hne]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Standard rank-`r` block matrix `blockDiag(I_r, 0)` of size `m × n`. -/
def stdRankBlock (R : Type*) [Zero R] [One R] (m n r : Nat) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < r then 1 else 0

/-- The rank of `stdRankBlock K m n r` is `r` whenever `r ≤ m` and `r ≤ n`. -/
theorem rank_stdRankBlock {K : Type*} [Field K] {m n r : Nat}
    (hm : r ≤ m) (hn : r ≤ n) : (stdRankBlock K m n r).rank = r := by
  apply le_antisymm
  · let f : Fin r → (Fin m → K) := fun k =>
      Pi.single (⟨k.val, lt_of_lt_of_le k.isLt hm⟩ : Fin m) (1 : K)
    let S : Submodule K (Fin m → K) := Submodule.span K (Set.range f)
    have hle : LinearMap.range (stdRankBlock K m n r).mulVecLin ≤ S := by
      rintro y ⟨x, rfl⟩
      have hsum : (stdRankBlock K m n r).mulVec x =
          ∑ k : Fin r, x ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ • f k := by
        ext i
        simp only [Matrix.mulVec, dotProduct, stdRankBlock, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
        by_cases hi : i.val < r
        · rw [Finset.sum_eq_single (⟨i.val, lt_of_lt_of_le hi hn⟩ : Fin n)]
          · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin r)]
            · simp [hi]
            · intro k _ hk
              have hne : (⟨k.val, lt_of_lt_of_le k.isLt hm⟩ : Fin m) ≠ i := by
                intro heq; apply hk; exact Fin.ext (by simpa using congrArg Fin.val heq)
              simp [Pi.single_eq_of_ne' hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j _ hj
            have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
          · intro k _
            have hne : (⟨k.val, lt_of_lt_of_le k.isLt hm⟩ : Fin m) ≠ i := by
              intro heq; exact hi (heq ▸ k.isLt)
            simp [Pi.single_eq_of_ne' hne]
          · intro j _
            simp [hi]
      rw [Matrix.mulVecLin_apply, hsum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    calc (stdRankBlock K m n r).rank
        ≤ Module.finrank K S := Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin r) := finrank_span_range_le_card f
      _ = r := Fintype.card_fin r
  · apply rank_ge_of_invertible_submatrix
      (fun k : Fin r => ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
      (fun k : Fin r => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩)
    have hsub : (stdRankBlock K m n r).submatrix
        (fun k : Fin r => ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
        (fun k : Fin r => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [stdRankBlock, i.isLt]
      · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
        simp [stdRankBlock, h, hv]
    rw [hsub, Matrix.det_one]
    exact one_ne_zero

/-- **Standard Rank Normal Form (`exists_equiv_stdRankBlock`):**
Every `m × n` matrix `M` over a field `K` is equivalent via invertible `P ∈ GL_m(K)` and
`Q ∈ GL_n(K)` to `stdRankBlock K m n M.rank`. -/
theorem exists_equiv_stdRankBlock {K : Type*} [Field K] {m n : Nat}
    (M : Matrix (Fin m) (Fin n) K) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P * M * Q = stdRankBlock K m n M.rank := by
  classical
  let r := M.rank
  have hrm : r ≤ m := Matrix.rank_le_height M
  have hrn : r ≤ n := Matrix.rank_le_width M
  let kerM : Submodule K (Fin n → K) := LinearMap.ker M.mulVecLin
  obtain ⟨comp, hcomp⟩ := Submodule.exists_isCompl kerM
  have hnr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hfn : Module.finrank K (Fin n → K) = n := by simp
  have hker_dim : Module.finrank K kerM = n - r := by
    have : r + Module.finrank K kerM = n := by simpa [r, Matrix.rank, kerM, hfn] using hnr
    omega
  have hcomp_dim : Module.finrank K comp = r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq kerM comp
    rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfn] at hsum
    omega
  let bC : Module.Basis (Fin r) K comp :=
    (Module.finBasis K comp).reindex (Fintype.equivFinOfCardEq (by simp [hcomp_dim]))
  let bK : Module.Basis (Fin (n - r)) K kerM :=
    (Module.finBasis K kerM).reindex (Fintype.equivFinOfCardEq (by simp [hker_dim]))
  let colQ : Fin n → (Fin n → K) := fun j =>
    if hj : j.val < r then (bC ⟨j.val, hj⟩ : Fin n → K)
    else (bK ⟨j.val - r, by omega⟩ : Fin n → K)
  have hcolQ_li : LinearIndependent K colQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cC : Fin r → K := fun i => c ⟨i.val, lt_of_lt_of_le i.isLt hrn⟩
    let cK : Fin (n - r) → K := fun i => c ⟨r + i.val, by omega⟩
    have hsplit : ∑ j : Fin n, c j • colQ j =
        (∑ i : Fin r, cC i • (bC i : Fin n → K)) +
        (∑ i : Fin (n - r), cK i • (bK i : Fin n → K)) := by
      rw [← Equiv.sum_comp (splitFinEquiv r n hrn), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [splitFinEquiv, colQ, cC, i.isLt]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (r + i.val < r) := by omega
        have hsub : r + i.val - r = i.val := by omega
        simp [splitFinEquiv, colQ, cK, hnot, hsub]
    rw [hsplit] at hc
    have hmemC : (∑ i : Fin r, cC i • (bC i : Fin n → K)) ∈ comp :=
      Submodule.sum_mem _ fun i _ => comp.smul_mem _ (bC i).2
    have hmemK : (∑ i : Fin (n - r), cK i • (bK i : Fin n → K)) ∈ kerM :=
      Submodule.sum_mem _ fun i _ => kerM.smul_mem _ (bK i).2
    have hneg : (∑ i : Fin r, cC i • (bC i : Fin n → K)) =
        -(∑ i : Fin (n - r), cK i • (bK i : Fin n → K)) := eq_neg_of_add_eq_zero_left hc
    have hC0 : (∑ i : Fin r, cC i • (bC i : Fin n → K)) = 0 := by
      have hinf : (∑ i : Fin r, cC i • (bC i : Fin n → K)) ∈ kerM ⊓ comp :=
        ⟨hneg ▸ kerM.neg_mem hmemK, hmemC⟩
      rwa [hcomp.inf_eq_bot, Submodule.mem_bot] at hinf
    have hK0 : (∑ i : Fin (n - r), cK i • (bK i : Fin n → K)) = 0 := by
      rw [hC0, zero_add] at hc; exact hc
    have hcC0 : ∀ i : Fin r, cC i = 0 := by
      have h1 : ∑ i : Fin r, cC i • bC i = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hC0
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent cC h1
    have hcK0 : ∀ i : Fin (n - r), cK i = 0 := by
      have h1 : ∑ i : Fin (n - r), cK i • bK i = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hK0
      exact Fintype.linearIndependent_iff.mp bK.linearIndependent cK h1
    intro j
    by_cases hj : j.val < r
    · exact hcC0 ⟨j.val, hj⟩
    · have hjv : r + (j.val - r) = j.val := by omega
      have hEq : (⟨r + (j.val - r), by omega⟩ : Fin n) = j := Fin.ext hjv
      have := hcK0 ⟨j.val - r, by omega⟩
      simpa [cK, hEq] using this
  let Q : Matrix (Fin n) (Fin n) K := (Matrix.of colQ)ᵀ
  have hQ_det : Q.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_ne_zero_of_linearIndependent_rows hcolQ_li
  let rangeM : Submodule K (Fin m → K) := LinearMap.range M.mulVecLin
  obtain ⟨compR, hcompR⟩ := Submodule.exists_isCompl rangeM
  have hfm : Module.finrank K (Fin m → K) = m := by simp
  have hcompR_dim : Module.finrank K compR = m - r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq rangeM compR
    rw [hcompR.sup_eq_top, hcompR.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfm] at hsum
    have hr_eq : Module.finrank K rangeM = r := rfl
    omega
  let bCR : Module.Basis (Fin (m - r)) K compR :=
    (Module.finBasis K compR).reindex (Fintype.equivFinOfCardEq (by simp [hcompR_dim]))
  let colP₀ : Fin m → (Fin m → K) := fun i =>
    if hi : i.val < r then M.mulVec (bC ⟨i.val, hi⟩ : Fin n → K)
    else (bCR ⟨i.val - r, by omega⟩ : Fin m → K)
  have hcolP₀_li : LinearIndependent K colP₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cR : Fin r → K := fun i => c ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩
    let cCR : Fin (m - r) → K := fun i => c ⟨r + i.val, by omega⟩
    have hsplit : ∑ i : Fin m, c i • colP₀ i =
        (∑ i : Fin r, cR i • M.mulVec (bC i : Fin n → K)) +
        (∑ i : Fin (m - r), cCR i • (bCR i : Fin m → K)) := by
      rw [← Equiv.sum_comp (splitFinEquiv r m hrm), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [splitFinEquiv, colP₀, cR, i.isLt]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (r + i.val < r) := by omega
        have hsub : r + i.val - r = i.val := by omega
        simp [splitFinEquiv, colP₀, cCR, hnot, hsub]
    rw [hsplit] at hc
    have hmemR : (∑ i : Fin r, cR i • M.mulVec (bC i : Fin n → K)) ∈ rangeM := by
      refine ⟨∑ i : Fin r, cR i • (bC i : Fin n → K), ?_⟩
      simp [map_sum, map_smul]
    have hmemCR : (∑ i : Fin (m - r), cCR i • (bCR i : Fin m → K)) ∈ compR :=
      Submodule.sum_mem _ fun i _ => compR.smul_mem _ (bCR i).2
    have hneg : (∑ i : Fin r, cR i • M.mulVec (bC i : Fin n → K)) =
        -(∑ i : Fin (m - r), cCR i • (bCR i : Fin m → K)) := eq_neg_of_add_eq_zero_left hc
    have hR0 : (∑ i : Fin r, cR i • M.mulVec (bC i : Fin n → K)) = 0 := by
      have hinf : (∑ i : Fin r, cR i • M.mulVec (bC i : Fin n → K)) ∈ rangeM ⊓ compR :=
        ⟨hmemR, hneg ▸ compR.neg_mem hmemCR⟩
      rwa [hcompR.inf_eq_bot, Submodule.mem_bot] at hinf
    have hCR0 : (∑ i : Fin (m - r), cCR i • (bCR i : Fin m → K)) = 0 := by
      rw [hR0, zero_add] at hc; exact hc
    have hcR0 : ∀ i : Fin r, cR i = 0 := by
      have hker_mem : (∑ i : Fin r, cR i • (bC i : Fin n → K)) ∈ kerM := by
        rw [LinearMap.mem_ker, map_sum]
        simpa [map_smul] using hR0
      have hcomp_mem : (∑ i : Fin r, cR i • (bC i : Fin n → K)) ∈ comp :=
        Submodule.sum_mem _ fun i _ => comp.smul_mem _ (bC i).2
      have hsum0 : (∑ i : Fin r, cR i • (bC i : Fin n → K)) = 0 := by
        have hinf : (∑ i : Fin r, cR i • (bC i : Fin n → K)) ∈ kerM ⊓ comp :=
          ⟨hker_mem, hcomp_mem⟩
        rwa [hcomp.inf_eq_bot, Submodule.mem_bot] at hinf
      have h1 : ∑ i : Fin r, cR i • bC i = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hsum0
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent cR h1
    have hcCR0 : ∀ i : Fin (m - r), cCR i = 0 := by
      have h1 : ∑ i : Fin (m - r), cCR i • bCR i = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hCR0
      exact Fintype.linearIndependent_iff.mp bCR.linearIndependent cCR h1
    intro i
    by_cases hi : i.val < r
    · exact hcR0 ⟨i.val, hi⟩
    · have hiv : r + (i.val - r) = i.val := by omega
      have hEq : (⟨r + (i.val - r), by omega⟩ : Fin m) = i := Fin.ext hiv
      have := hcCR0 ⟨i.val - r, by omega⟩
      simpa [cCR, hEq] using this
  let P₀ : Matrix (Fin m) (Fin m) K := (Matrix.of colP₀)ᵀ
  have hP₀_det : P₀.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_ne_zero_of_linearIndependent_rows hcolP₀_li
  have hP₀_unit : IsUnit P₀.det := isUnit_iff_ne_zero.mpr hP₀_det
  refine ⟨P₀⁻¹, Q, ?_, hQ_det, ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hP₀_det
  · have hMQ : M * Q = P₀ * stdRankBlock K m n r := by
      ext i j
      have hcolMQ : (M * Q) i j = (M.mulVec (colQ j)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      rw [hcolMQ]
      by_cases hj : j.val < r
      · have h1 : (P₀ * stdRankBlock K m n r) i j =
            P₀ i ⟨j.val, lt_of_lt_of_le hj hrm⟩ := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.val, lt_of_lt_of_le hj hrm⟩ : Fin m)]
          · simp [stdRankBlock, hj]
          · intro k _ hk
            have hne : k.val ≠ j.val := fun heq => hk (Fin.ext heq)
            simp [stdRankBlock, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        simp [P₀, colP₀, colQ, hj]
      · have h1 : (P₀ * stdRankBlock K m n r) i j = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hcond : ¬ (k.val = j.val ∧ k.val < r) := fun ⟨heq, hlt⟩ => hj (heq ▸ hlt)
          simp [stdRankBlock, hcond]
        rw [h1]
        have hker : colQ j ∈ kerM := by
          simp only [colQ, hj, ↓reduceDIte]
          exact (bK ⟨j.val - r, by omega⟩).2
        have hzero : M.mulVec (colQ j) = 0 := by
          simpa [kerM, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker
        rw [hzero]; rfl
    calc P₀⁻¹ * M * Q = P₀⁻¹ * (M * Q) := by rw [Matrix.mul_assoc]
      _ = P₀⁻¹ * (P₀ * stdRankBlock K m n r) := by rw [hMQ]
      _ = (P₀⁻¹ * P₀) * stdRankBlock K m n r := by rw [← Matrix.mul_assoc]
      _ = stdRankBlock K m n r := by rw [Matrix.nonsing_inv_mul P₀ hP₀_unit, Matrix.one_mul]

/-- **Orthogonal-Subspace Dimension Bound (`finrank_add_finrank_le_of_dotProduct_eq_zero`):**
If `A, B ≤ K^N` satisfy `x ⬝ᵥ y = 0` for all `x ∈ A` and `y ∈ B`, then
`finrank K A + finrank K B ≤ N`, over every field `K` (including `char(K) = 2`). -/
theorem finrank_add_finrank_le_of_dotProduct_eq_zero {K : Type*} [Field K] {N : Nat}
    (A B : Submodule K (Fin N → K))
    (horth : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0) :
    Module.finrank K A + Module.finrank K B ≤ N := by
  classical
  let d := Module.finrank K B
  let bB : Module.Basis (Fin d) K B :=
    (Module.finBasis K B).reindex (Fintype.equivFinOfCardEq (by simp [d]))
  let M : Matrix (Fin d) (Fin N) K := Matrix.of fun i => (bB i : Fin N → K)
  have hA_ker : A ≤ LinearMap.ker M.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    simp only [Matrix.mulVec, M, Matrix.of_apply, Pi.zero_apply]
    rw [dotProduct_comm]
    exact horth x hx (bB i).1 (bB i).2
  have hM_rank : M.rank = d := by
    rw [← Matrix.rank_transpose]
    have hcols : LinearIndependent K (fun i : Fin d => Mᵀ.col i) := by
      have hEq : (fun i : Fin d => Mᵀ.col i) = fun i : Fin d => (bB i : Fin N → K) := by
        funext i j; rfl
      rw [hEq]
      exact (bB.linearIndependent).map' B.subtype (Submodule.ker_subtype B)
    have hker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ hv
      have h0 : Mᵀ.mulVec (v₁ - v₂) = 0 := by
        simp only [Matrix.mulVecLin_apply] at hv
        rw [Matrix.mulVec_sub, hv, sub_self]
      have hlin : ∑ i : Fin d, (v₁ - v₂) i • Mᵀ.col i = 0 := by
        ext j
        have hj := congrFun h0 j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
        simpa [mul_comm] using hj
      have hv0 := Fintype.linearIndependent_iff.mp hcols (v₁ - v₂) hlin
      ext i
      exact sub_eq_zero.mp (hv0 i)
    have hnr := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnr
    simpa [Matrix.rank] using hnr
  have hnr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hfn : Module.finrank K (Fin N → K) = N := by simp
  have hAle : Module.finrank K A ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono hA_ker
  have hrank : Module.finrank K (LinearMap.range M.mulVecLin) = d := hM_rank
  omega

/-- **Arbitrary-Characteristic Hyperbolic Isotropic Dimension Bound:**
If `M : Matrix (Fin (2 * r)) (Fin (2 * r)) K` is invertible and every pair `x, y ∈ W` satisfies
`x ⬝ᵥ (M *ᵥ y) = 0`, then `finrank K W ≤ r` (valid in every characteristic, including `char 2`). -/
theorem finrank_le_of_hyperbolic_isotropic {K : Type*} [Field K] {r : Nat}
    {M : Matrix (Fin (2 * r)) (Fin (2 * r)) K} (hM : M.det ≠ 0)
    (W : Submodule K (Fin (2 * r) → K))
    (hiso : ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ (M.mulVec y) = 0) :
    Module.finrank K W ≤ r := by
  have hsum := finrank_add_finrank_le_of_dotProduct_eq_zero W (W.map M.mulVecLin) (by
    intro x hx z hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hiso x hx y hy)
  have hinj : Function.Injective M.mulVecLin := by
    intro v₁ v₂ hv
    have hunit := isUnit_iff_ne_zero.mpr hM
    have h1 := congrArg (fun w => M⁻¹.mulVec w) hv
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit] using h1
  have hmap : Module.finrank K (W.map M.mulVecLin) = Module.finrank K W :=
    finrank_map_of_injective M.mulVecLin hinj W
  omega

/-- Existence of a dual vector separating a point `v₀` from a subspace `U` (`v₀ ∉ U`). -/
theorem exists_dotProduct_eq_one_and_orth {K : Type*} [Field K] {N : Nat}
    (U : Submodule K (Fin N → K)) {v₀ : Fin N → K} (hv₀ : v₀ ∉ U) :
    ∃ w : Fin N → K, w ⬝ᵥ v₀ = 1 ∧ ∀ u ∈ U, w ⬝ᵥ u = 0 := by
  classical
  let U1 : Submodule K (Fin N → K) := U ⊔ Submodule.span K {v₀}
  obtain ⟨comp, hcomp⟩ := Submodule.exists_isCompl U1
  let V' : Submodule K (Fin N → K) := U ⊔ comp
  have hv₀_not : v₀ ∉ V' := by
    intro hmem
    obtain ⟨u, hu, c, hc, hsum⟩ := Submodule.mem_sup.mp hmem
    have hsub : c = v₀ - u := by abel_nf; rw [← hsum]; abel
    have hcU1 : c ∈ U1 := by
      rw [hsub]
      exact U1.sub_mem (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v₀)))
        (Submodule.mem_sup_left hu)
    have hc0 : c = 0 := by
      have hinf : c ∈ U1 ⊓ comp := ⟨hcU1, hc⟩
      rwa [hcomp.inf_eq_bot, Submodule.mem_bot] at hinf
    rw [hc0, add_zero] at hsum
    exact hv₀ (hsum ▸ hu)
  have hspan : V' ⊔ Submodule.span K {v₀} = ⊤ := by
    have h1 : U1 ⊔ comp = ⊤ := hcomp.sup_eq_top
    have h2 : V' ⊔ Submodule.span K {v₀} = U1 ⊔ comp := by
      simp only [V', U1]; ac_rfl
    rw [h2, h1]
  have hdisj : Disjoint V' (Submodule.span K {v₀}) := by
    rw [Submodule.disjoint_def]
    intro x hxV hxS
    rw [Submodule.mem_span_singleton] at hxS
    obtain ⟨a, rfl⟩ := hxS
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hv₀_not
      have h1 := V'.smul_mem a⁻¹ hxV
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
  let d := Module.finrank K V'
  have hd : d + 1 = N := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V' (Submodule.span K {v₀})
    have hinf : V' ⊓ Submodule.span K {v₀} = ⊥ := disjoint_iff.mp hdisj
    have hv0_ne : v₀ ≠ 0 := fun h => hv₀ (h ▸ U.zero_mem)
    have hsp1 : Module.finrank K (Submodule.span K {v₀}) = 1 :=
      finrank_span_singleton hv0_ne
    rw [hspan, hinf, finrank_top, finrank_bot, add_zero, hsp1] at hsum
    have hfn : Module.finrank K (Fin N → K) = N := by simp
    omega
  have hNpos : 0 < N := by omega
  let bV : Module.Basis (Fin d) K V' :=
    (Module.finBasis K V').reindex (Fintype.equivFinOfCardEq (by simp [d]))
  let cols : Fin N → (Fin N → K) := fun j =>
    if hj : j.val = 0 then v₀ else (bV ⟨j.val - 1, by omega⟩ : Fin N → K)
  have hcols_li : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c0 : K := c ⟨0, hNpos⟩
    let cV : Fin d → K := fun i => c ⟨i.val + 1, by omega⟩
    have hsplit : ∑ j : Fin N, c j • cols j =
        c0 • v₀ + ∑ i : Fin d, cV i • (bV i : Fin N → K) := by
      let e : Fin 1 ⊕ Fin d ≃ Fin N :=
        { toFun := fun s => match s with
            | Sum.inl _ => ⟨0, hNpos⟩
            | Sum.inr i => ⟨i.val + 1, by omega⟩
          invFun := fun j => if hj : j.val = 0 then Sum.inl 0 else Sum.inr ⟨j.val - 1, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl i => fin_cases i; simp
            | inr i => simp
          right_inv := fun j => by
            by_cases hj : j.val = 0
            · ext; simp [hj]
            · ext; simp [hj]; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp [e, cols, c0, cV]
    rw [hsplit] at hc
    have hmemV : (∑ i : Fin d, cV i • (bV i : Fin N → K)) ∈ V' :=
      Submodule.sum_mem _ fun i _ => V'.smul_mem _ (bV i).2
    have hmemS : c0 • v₀ ∈ Submodule.span K {v₀} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
    have hc0v : c0 • v₀ = 0 := by
      have hneg : c0 • v₀ = -(∑ i : Fin d, cV i • (bV i : Fin N → K)) :=
        eq_neg_of_add_eq_zero_left hc
      have hinf : c0 • v₀ ∈ V' ⊓ Submodule.span K {v₀} :=
        ⟨hneg ▸ V'.neg_mem hmemV, hmemS⟩
      rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hinf
      exact hinf
    have hc0_eq : c0 = 0 := by
      by_contra hne
      have : v₀ = 0 := by
        have h1 := congrArg (fun x => c0⁻¹ • x) hc0v
        simpa [smul_smul, inv_mul_cancel₀ hne] using h1
      exact hv₀ (this ▸ U.zero_mem)
    have hV0 : (∑ i : Fin d, cV i • (bV i : Fin N → K)) = 0 := by
      rw [hc0v, zero_add] at hc; exact hc
    have hcV0 : ∀ i : Fin d, cV i = 0 := by
      have h1 : ∑ i : Fin d, cV i • bV i = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hV0
      exact Fintype.linearIndependent_iff.mp bV.linearIndependent cV h1
    intro j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hNpos⟩ := Fin.ext hj
      simpa [hj0, c0] using hc0_eq
    · have hjv : (j.val - 1) + 1 = j.val := by omega
      have hj1 : (⟨(j.val - 1) + 1, by omega⟩ : Fin N) = j := Fin.ext hjv
      have := hcV0 ⟨j.val - 1, by omega⟩
      simpa [cV, hj1] using this
  let P : Matrix (Fin N) (Fin N) K := (Matrix.of cols)ᵀ
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_ne_zero_of_linearIndependent_rows hcols_li
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  let w : Fin N → K := fun k => P⁻¹ ⟨0, hNpos⟩ k
  refine ⟨w, ?_, ?_⟩
  · have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul P hP_unit) ⟨0, hNpos⟩) ⟨0, hNpos⟩
    simpa [w, Matrix.mul_apply, dotProduct, P, cols] using h1
  · intro u hu
    have huV : u ∈ V' := Submodule.mem_sup_left hu
    have hrep : ∑ i : Fin d, (bV.repr ⟨u, huV⟩ i) • bV i = ⟨u, huV⟩ := bV.sum_repr ⟨u, huV⟩
    have hu_eq : u = ∑ i : Fin d, (bV.repr ⟨u, huV⟩ i) • (bV i : Fin N → K) := by
      have := congrArg (Subtype.val : V' → Fin N → K) hrep
      simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
    rw [hu_eq, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hzero : w ⬝ᵥ (bV i : Fin N → K) = 0 := by
      let idx : Fin N := ⟨i.val + 1, by omega⟩
      have hne : (⟨0, hNpos⟩ : Fin N) ≠ idx := by
        intro h; exact absurd (congrArg Fin.val h) (by simp [idx])
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul P hP_unit) ⟨0, hNpos⟩) idx
      simpa [w, Matrix.mul_apply, dotProduct, P, cols, idx, Matrix.one_apply_ne hne] using h1
    rw [hzero, mul_zero]

/-! ## Section 2: Border-Adjugate Determinant Identity and Inline `Theorem 9` -/

/-- Border a square matrix `C : Matrix (Fin n) (Fin n) R` by top-left entry `a`, top row `u`,
and left column `v`. -/
def borderMat {R : Type*} {n : Nat} (a : R) (u v : Fin n → R)
    (C : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases a u j) (fun i' => Fin.cases (v i') (fun j' => C i' j') j) i

/-- Auxiliary determinant formula for updating a single column of `C` with `v`:
`(C.updateCol k v).det = (C.adjugate *ᵥ v) k`. -/
theorem det_updateCol_eq_adjugate_mulVec {R : Type*} [CommRing R] {n : Nat}
    (C : Matrix (Fin n) (Fin n) R) (k : Fin n) (v : Fin n → R) :
    (C.updateCol k v).det = (C.adjugate.mulVec v) k := by
  have h1 : (C.updateCol k v).det = (Cᵀ.updateRow k v).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    by_cases h : i = k <;> simp [Matrix.updateRow_apply, h]
  rw [h1]
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  have hsum : ∀ (S : Finset (Fin n)),
      (Cᵀ.updateRow k (∑ i ∈ S, v i • Pi.single i (1 : R))).det =
      ∑ i ∈ S, v i * (Cᵀ.updateRow k (Pi.single i (1 : R))).det := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero k (by simp)
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
          ih, Finset.sum_insert ha]
  rw [hsum Finset.univ]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.adjugate_apply Cᵀ i k, ← Matrix.adjugate_transpose]
  exact mul_comm _ _

/-- Permutation shifting `0` to `k : Fin (n + 1)` while keeping the remaining `n` indices
in increasing order. -/
private def insertZeroAt {n : Nat} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun j :=
    if h0 : j.val = 0 then k
    else if hlt : j.val ≤ k.val then ⟨j.val - 1, by omega⟩
    else j
  invFun j :=
    if heq : j = k then 0
    else if hlt : j.val < k.val then ⟨j.val + 1, by omega⟩
    else j
  left_inv j := by
    by_cases h0 : j.val = 0
    · simp [h0]; exact Fin.ext h0.symm
    · by_cases hlt : j.val ≤ k.val
      · have hne : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hlt' : j.val - 1 < k.val := by omega
        ext; simp [h0, hlt, hne, hlt']; omega
      · have hne : j ≠ k := fun h => hlt (h ▸ le_rfl)
        have hnotlt : ¬ (j.val < k.val) := by omega
        simp [h0, hlt, hne, hnotlt]
  right_inv j := by
    by_cases heq : j = k
    · subst heq; simp
    · by_cases hlt : j.val < k.val
      · have hle : j.val + 1 ≤ k.val := by omega
        ext; simp [heq, hlt, hle]
      · have hj0 : j ≠ 0 := by
          intro h0; subst h0
          have h0v : (0 : Fin (n + 1)).val = 0 := rfl
          exact heq (Fin.ext (by omega))
        have hnotle : ¬ (j.val ≤ k.val) := by
          intro hle; exact heq (Fin.ext (by omega))
        simp [heq, hlt, hj0, hnotle]

private theorem sign_insertZeroAt {n : Nat} (k : Fin (n + 1)) :
    (Equiv.Perm.sign (insertZeroAt k) : ℤ) = (-1 : ℤ) ^ k.val := by
  induction hk : k.val generalizing k with
  | zero =>
      have hk0 : k = 0 := Fin.ext hk
      subst hk0
      have hid : insertZeroAt (0 : Fin (n + 1)) = 1 := by
        apply Equiv.ext
        intro j
        by_cases h0 : j.val = 0
        · have hj0 : j = 0 := Fin.ext h0
          subst hj0
          simp [insertZeroAt]
        · have hj0 : j ≠ 0 := fun h => h0 (by rw [h]; rfl)
          have hnotle : ¬ (j.val ≤ 0) := by omega
          simp [insertZeroAt, hj0, hnotle]
      rw [hid, map_one]; simp
  | succ m ih =>
      let k' : Fin (n + 1) := ⟨m, by omega⟩
      have hcomp : insertZeroAt k = Equiv.swap k' k * insertZeroAt k' := by
        apply Equiv.ext
        intro j
        simp only [Equiv.Perm.mul_apply]
        by_cases h0 : j.val = 0
        · simp only [insertZeroAt, Equiv.coe_fn_mk, h0, ↓reduceDIte, Equiv.swap_apply_left]
        · by_cases hle' : j.val ≤ m
          · have hle : j.val ≤ k.val := by omega
            have hne1 : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ k' := by
              intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
            have hne2 : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ k := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hle_k' : j.val ≤ k'.val := hle'
            simp only [insertZeroAt, Equiv.coe_fn_mk, h0, ↓reduceDIte, hle, hle_k']
            exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
          · by_cases heq : j.val = m + 1
            · have hle : j.val ≤ k.val := by omega
              have hnotle' : ¬ (j.val ≤ k'.val) := by dsimp [k']; omega
              have hjk : j = k := Fin.ext (by omega)
              have hlhs : insertZeroAt k j = k' := by
                simp only [insertZeroAt, Equiv.coe_fn_mk, h0, ↓reduceDIte, hle]
                exact Fin.ext (by dsimp [k']; omega)
              have hrhs : insertZeroAt k' j = k := by
                have hk0 : k ≠ 0 := fun h => by
                  have hv : k.val = 0 := by simpa using congrArg Fin.val h
                  omega
                have hkm : ¬ (k.val ≤ m) := by omega
                simp [insertZeroAt, k', hjk, hk0, hkm]
              rw [hlhs, hrhs, Equiv.swap_apply_right]
            · have hnotle' : ¬ (j.val ≤ k'.val) := by dsimp [k']; omega
              have hnotle : ¬ (j.val ≤ k.val) := by omega
              have hne1 : j ≠ k' := fun h => hle' (by rw [h])
              have hne2 : j ≠ k := fun h => heq (by rw [h]; exact hk)
              simp only [insertZeroAt, Equiv.coe_fn_mk, h0, ↓reduceDIte, hnotle, hnotle']
              exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
      rw [hcomp, map_mul]
      have hne : k' ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
      rw [Equiv.Perm.sign_swap hne]
      have ih' := ih k' rfl
      simp only [Units.val_mul, Units.val_neg, Units.val_one]
      rw [ih', pow_succ]
      ring

/-- **Exact Border-Adjugate Determinant Identity (`det_borderMat_eq`):**
Over every commutative ring `R`,
`det [ a, uᵀ ; v, C ] = a * det(C) - u ⬝ᵥ (C.adjugate *ᵥ v)`. -/
theorem det_borderMat_eq {R : Type*} [CommRing R] {n : Nat}
    (a : R) (u v : Fin n → R) (C : Matrix (Fin n) (Fin n) R) :
    (borderMat a u v C).det = a * C.det - u ⬝ᵥ (C.adjugate.mulVec v) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : (-1 : R) ^ (0 : Fin (n + 1)).val * borderMat a u v C 0 0 *
      ((borderMat a u v C).submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det = a * C.det := by
    have hsub : (borderMat a u v C).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = C := by
      ext i j; simp [borderMat]
    rw [hsub]
    simp [borderMat]
  rw [h0, sub_eq_add_neg]
  congr 1
  cases n with
  | zero =>
      simp [dotProduct]
  | succ m =>
      simp only [dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hentry : borderMat a u v C 0 k.succ = u k := by simp [borderMat]
      have hsub_eq : (borderMat a u v C).submatrix Fin.succ k.succ.succAbove =
          (C.updateCol k v).submatrix id (insertZeroAt k) := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq]
        by_cases hj : j.val = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst hj0
          simp [borderMat, insertZeroAt, Fin.succAbove]
        · have hjne : j ≠ 0 := fun h => hj (by rw [h]; rfl)
          obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hjne
          by_cases hlt : j'.val < k.val
          · have hle : j'.succ.val ≤ k.val := by simp; omega
            have hne0 : j'.succ.val ≠ 0 := Nat.succ_ne_zero j'.val
            have hne : (⟨j'.succ.val - 1, by omega⟩ : Fin (m + 1)) ≠ k := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hlt_succ : j'.succ.castSucc < k.succ := by
              change j'.val + 1 < k.val + 1; omega
            have hcas : (j'.succ.castSucc : Fin (m + 2)) = (j'.castSucc : Fin (m + 1)).succ := by
              ext; simp
            have hsub1 : (⟨j'.succ.val - 1, by omega⟩ : Fin (m + 1)) = j'.castSucc := by
              ext; simp
            have hle_k : j'.val + 1 ≤ k.val := by omega
            have hins : insertZeroAt k j'.succ = j'.castSucc := by
              simp only [insertZeroAt, Equiv.coe_fn_mk, Fin.val_succ, Nat.succ_ne_zero,
                hle_k, ↓reduceDIte]
              ext; simp
            rw [hins]
            have hne' : j'.castSucc ≠ k := hsub1 ▸ hne
            rw [Matrix.updateCol_ne hne']
            dsimp only [borderMat, Matrix.of_apply, Fin.cases_succ]
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt_succ, hcas]
            rfl
          · have hnotle : ¬ (j'.val + 1 ≤ k.val) := by omega
            have hne : j'.succ ≠ k := fun h => hlt (by rw [← h]; simp)
            have hle_succ : k.succ ≤ j'.succ.castSucc := by
              change k.val + 1 ≤ j'.val + 1; omega
            have hins : insertZeroAt k j'.succ = j'.succ := by
              simp only [insertZeroAt, Equiv.coe_fn_mk, Fin.val_succ, Nat.succ_ne_zero,
                hnotle, ↓reduceDIte]
            rw [hins, Matrix.updateCol_ne hne]
            dsimp only [borderMat, Matrix.of_apply, Fin.cases_succ]
            rw [Fin.succAbove_of_le_castSucc _ _ hle_succ]
            rfl
      rw [hentry, hsub_eq]
      have hdet_perm : ((C.updateCol k v).submatrix id (insertZeroAt k)).det =
          (Equiv.Perm.sign (insertZeroAt k) : R) * (C.updateCol k v).det := by
        simpa [Units.smul_def] using Matrix.det_permute' (insertZeroAt k) (C.updateCol k v)
      rw [hdet_perm]
      have hsign : (Equiv.Perm.sign (insertZeroAt k) : R) = (-1 : R) ^ k.val := by
        have hz := sign_insertZeroAt k
        have hcast := congrArg (Int.cast (R := R)) hz
        simpa using hcast
      rw [hsign, det_updateCol_eq_adjugate_mulVec]
      have hpow : (-1 : R) ^ k.succ.val * (-1 : R) ^ k.val = -1 := by
        rw [Fin.val_succ, ← pow_add, show k.val + 1 + k.val = 2 * k.val + 1 by omega,
          pow_succ, pow_mul]
        norm_num
      calc (-1 : R) ^ k.succ.val * u k * ((-1 : R) ^ k.val * (C.adjugate.mulVec v) k)
          = ((-1 : R) ^ k.succ.val * (-1 : R) ^ k.val) * (u k * (C.adjugate.mulVec v) k) := by ring
        _ = -(u k * (C.adjugate.mulVec v) k) := by rw [hpow]; ring

/-- Degree bound for the determinant of a matrix with entries of polynomial degree `≤ 1`. -/
theorem natDegree_det_le_of_entry_le_one {R : Type*} [CommRing R] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial R))
    (hdeg : ∀ i j, (M i j).natDegree ≤ 1) :
    M.det.natDegree ≤ n := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun σ _ => ?_⟩
  simp only [Function.comp_apply, Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : Polynomial R).natDegree = 0 := by
    rw [show ((Equiv.Perm.sign σ : ℤ) : Polynomial R) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R)
      by simp]
    exact Polynomial.natDegree_C _
  rw [hsign, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin n, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hdeg _ _
    _ = n := by simp

/-- Degree bound for every entry of the adjugate of a matrix with entries of degree `≤ 1`:
each entry `(M.adjugate i j)` has degree at most `n - 1`. -/
theorem natDegree_adjugate_le_of_entry_le_one {R : Type*} [CommRing R] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial R))
    (hdeg : ∀ i j, (M i j).natDegree ≤ 1) (i j : Fin n) :
    (M.adjugate i j).natDegree ≤ n - 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  simp only [Function.comp_apply, Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : Polynomial R).natDegree = 0 := by
    rw [show ((Equiv.Perm.sign σ : ℤ) : Polynomial R) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : R)
      by simp]
    exact Polynomial.natDegree_C _
  rw [hsign, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  let k₀ : Fin n := σ⁻¹ j
  have hk₀_deg : (M.updateRow j (Pi.single i 1) (σ k₀) k₀).natDegree = 0 := by
    have hσ : σ k₀ = j := Equiv.apply_symm_apply σ j
    rw [hσ, Matrix.updateRow_self]
    by_cases h : k₀ = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin n => (M.updateRow j (Pi.single i 1) (σ k) k).natDegree) (Finset.mem_univ k₀)
  rw [← hsplit, hk₀_deg, zero_add]
  calc ∑ k ∈ Finset.univ.erase k₀, (M.updateRow j (Pi.single i 1) (σ k) k).natDegree
      ≤ ∑ _k ∈ Finset.univ.erase k₀, 1 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hne : σ k ≠ j := by
          intro heq
          have : k = k₀ := σ.injective (heq.trans (Equiv.apply_symm_apply σ j).symm)
          exact (Finset.mem_erase.mp hk).1 this
        rw [Matrix.updateRow_ne hne]
        exact hdeg (σ k) k
    _ = n - 1 := by simp [Finset.card_erase_of_mem]

/-- Linear polynomial matrix `M₀ + X • M₁` over `Polynomial R`. -/
noncomputable def linearPolyMat {R : Type*} [CommRing R] {m n : Nat}
    (M₀ M₁ : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) (Polynomial R) :=
  Matrix.of fun i j => Polynomial.C (M₀ i j) + Polynomial.C (M₁ i j) * Polynomial.X

/-- Every entry of `linearPolyMat M₀ M₁` has degree at most `1`. -/
theorem natDegree_linearPolyMat_le_one {R : Type*} [CommRing R] {m n : Nat}
    (M₀ M₁ : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (linearPolyMat M₀ M₁ i j).natDegree ≤ 1 := by
  simp only [linearPolyMat, Matrix.of_apply]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simp [Polynomial.natDegree_X_le]

/-- Evaluating a square `linearPolyMat M₀ M₁` at `s : R` yields `M₀ + s • M₁`. -/
theorem map_eval_linearPolyMat {R : Type*} [CommRing R] {n : Nat}
    (M₀ M₁ : Matrix (Fin n) (Fin n) R) (s : R) :
    (Polynomial.evalRingHom s).mapMatrix (linearPolyMat M₀ M₁) = M₀ + s • M₁ := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, linearPolyMat, Matrix.of_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Evaluating the determinant of `linearPolyMat M₀ M₁` at `s` yields `(M₀ + s • M₁).det`. -/
theorem eval_det_linearPolyMat {R : Type*} [CommRing R] {n : Nat}
    (M₀ M₁ : Matrix (Fin n) (Fin n) R) (s : R) :
    (linearPolyMat M₀ M₁).det.eval s = (M₀ + s • M₁).det := by
  change Polynomial.evalRingHom s (linearPolyMat M₀ M₁).det = _
  rw [RingHom.map_det, map_eval_linearPolyMat]

/-- **Invertible Core of Inline `Theorem 9` (`dim_le_of_one_add_det_ne_zero`):**
If `U ≤ K^{t × t}` satisfies `∀ X ∈ U, (1 + X).det ≠ 0` and `|K| ≥ t`, then
`finrank K U ≤ t * (t - 1) / 2`. -/
theorem dim_le_of_one_add_det_ne_zero {K : Type*} [Field K] :
    ∀ (t : Nat), HasAtLeastCard K t →
      ∀ (U : Submodule K (Matrix (Fin t) (Fin t) K)),
        (∀ X ∈ U, (1 + X).det ≠ 0) →
        Module.finrank K U ≤ t * (t - 1) / 2
  | 0, _, U, _ => by
      have h0 : Module.finrank K (Matrix (Fin 0) (Fin 0) K) = 0 := by
        simp [Module.finrank_matrix]
      have hle := Submodule.finrank_le U
      omega
  | 1, _, U, hU => by
      have hbot : U = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro X hX
        ext i j
        fin_cases i; fin_cases j
        by_contra hne
        have h00 : X 0 0 ≠ 0 := by simpa using hne
        have hmem : (-(X 0 0)⁻¹) • X ∈ U := U.smul_mem _ hX
        have hdet := hU _ hmem
        have hzero : (1 + (-(X 0 0)⁻¹) • X) = 0 := by
          ext a b; fin_cases a; fin_cases b
          change (1 : K) + (-(X 0 0)⁻¹) * X 0 0 = 0
          rw [neg_mul, inv_mul_cancel₀ h00, add_neg_cancel]
        rw [hzero, Matrix.det_zero] at hdet
        exact hdet rfl
      rw [hbot, finrank_bot]
  | n + 2, hK, U, hU => by
      classical
      let t := n + 2
      -- Step 1: Conjugate `U` by invertible `P` so that `(P⁻¹ * X * P) 0 0 = 0` for all `X ∈ U`.
      let e0 : Fin t → K := Pi.single 0 1
      let eval0 : Matrix (Fin t) (Fin t) K →ₗ[K] (Fin t → K) :=
        { toFun := fun X => X.mulVec e0
          map_add' := fun A B => Matrix.add_mulVec A B e0
          map_smul' := fun c A => Matrix.smul_mulVec c A e0 }
      have he0_not : e0 ∉ U.map eval0 := by
        rintro ⟨X, hX, hEq⟩
        have hneg : (-X) ∈ U := U.neg_mem hX
        have hdet := hU (-X) hneg
        have hmul0 : (1 + (-X)).mulVec e0 = 0 := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
          have : X.mulVec e0 = e0 := hEq
          rw [this, add_neg_cancel]
        have hne0 : e0 ≠ 0 := by
          intro h; have := congrFun h 0; simp [e0] at this
        exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨e0, hne0, hmul0⟩)
      obtain ⟨w, hwe0, hworth⟩ := exists_dotProduct_eq_one_and_orth (U.map eval0) he0_not
      let dotW : (Fin t → K) →ₗ[K] K :=
        { toFun := fun v => w ⬝ᵥ v
          map_add' := fun u v => dotProduct_add w u v
          map_smul' := fun c v => by simp [dotProduct_smul] }
      let kerW : Submodule K (Fin t → K) := LinearMap.ker dotW
      have hkerW_dim : Module.finrank K kerW = n + 1 := by
        have hsurj : LinearMap.range dotW = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro c
          exact ⟨c • e0, by simp [dotW, hwe0]⟩
        have hnr := LinearMap.finrank_range_add_finrank_ker dotW
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hnr
        change Module.finrank K (LinearMap.ker dotW) = n + 1
        omega
      let bK : Module.Basis (Fin (n + 1)) K kerW :=
        (Module.finBasis K kerW).reindex (Fintype.equivFinOfCardEq (by simp [hkerW_dim]))
      let cols : Fin t → (Fin t → K) := fun j =>
        Fin.cases e0 (fun j' => (bK j' : Fin t → K)) j
      have hcols_li : LinearIndependent K cols := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_succ] at hc
        have hmemK : (∑ i : Fin (n + 1), c i.succ • (bK i : Fin t → K)) ∈ kerW :=
          Submodule.sum_mem _ fun i _ => kerW.smul_mem _ (bK i).2
        have hc0 : c 0 = 0 := by
          have hdot := congrArg (fun v => w ⬝ᵥ v) hc
          simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul, cols,
            Fin.cases_zero, hwe0, mul_one] at hdot
          have h0 : w ⬝ᵥ (∑ i : Fin (n + 1), c i.succ • (bK i : Fin t → K)) = 0 :=
            LinearMap.mem_ker.mp hmemK
          have hcols_succ : (∑ i : Fin (n + 1), c i.succ • cols i.succ) =
              ∑ i : Fin (n + 1), c i.succ • (bK i : Fin t → K) :=
            Finset.sum_congr rfl fun _ _ => rfl
          rw [hcols_succ, h0, add_zero] at hdot
          exact hdot
        rw [hc0, zero_smul, zero_add] at hc
        have h1 : ∑ i : Fin (n + 1), c i.succ • bK i = 0 := by
          apply Subtype.ext
          simpa [Submodule.coe_sum, Submodule.coe_smul, cols] using hc
        have hcsucc := Fintype.linearIndependent_iff.mp bK.linearIndependent (fun i => c i.succ) h1
        intro j
        refine Fin.cases hc0 hcsucc j
      let P : Matrix (Fin t) (Fin t) K := (Matrix.of cols)ᵀ
      have hP_det : P.det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact det_ne_zero_of_linearIndependent_rows hcols_li
      have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
      have hPinv_det : P⁻¹.det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hP_det
      have hrow0 : ∀ k : Fin t, P⁻¹ 0 k = w k := by
        have hvec : Pᵀ.mulVec w = e0 := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [P, cols, Matrix.mulVec, dotProduct_comm, hwe0, e0]
          · intro j'
            have hjK : w ⬝ᵥ (bK j' : Fin t → K) = 0 := LinearMap.mem_ker.mp (bK j').2
            simp [P, cols, Matrix.mulVec, dotProduct_comm, hjK, e0]
        have hrow : Matrix.vecMul w P = e0 := by
          rwa [Matrix.mulVec_transpose] at hvec
        have h1 := congrArg (fun v => Matrix.vecMul v P⁻¹) hrow
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP_unit, Matrix.vecMul_one] at h1
        intro k
        have hk := congrFun h1 k
        simp only [Matrix.vecMul, dotProduct, e0, Pi.single_apply] at hk
        rw [Finset.sum_eq_single 0] at hk
        · simpa using hk.symm
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      let eConj := mulLeftRightEquiv hPinv_det hP_det
      let U' : Submodule K (Matrix (Fin t) (Fin t) K) := U.map eConj.toLinearMap
      have hdimU' : Module.finrank K U' = Module.finrank K U :=
        LinearEquiv.finrank_map_eq eConj U
      have hU'_det : ∀ X ∈ U', (1 + X).det ≠ 0 := by
        rintro _ ⟨X, hX, rfl⟩
        have hEq : 1 + P⁻¹ * X * P = P⁻¹ * (1 + X) * P := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul P hP_unit]
        change (1 + P⁻¹ * X * P).det ≠ 0
        rw [hEq, Matrix.det_mul, Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero hPinv_det (hU X hX)) hP_det
      have hU'_zero00 : ∀ X ∈ U', X 0 0 = 0 := by
        rintro _ ⟨X, hX, rfl⟩
        change (P⁻¹ * X * P) 0 0 = 0
        have hval : (P⁻¹ * X * P) 0 0 = w ⬝ᵥ (X.mulVec e0) := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hrow0 k]
          congr 1
        rw [hval]
        exact hworth (X.mulVec e0) ⟨X, hX, rfl⟩
      -- Step 2: Block decomposition on `U'`: `r(X)`, `c(X)`, `D(X)` via ambient submodules.
      let colAmb : Matrix (Fin t) (Fin t) K →ₗ[K] (Fin (n + 1) → K) :=
        { toFun := fun X i => X i.succ 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let blkAmb : Matrix (Fin t) (Fin t) K →ₗ[K] Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
        { toFun := fun X i j => X i.succ j.succ
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let rowAmb : Matrix (Fin t) (Fin t) K →ₗ[K] (Fin (n + 1) → K) :=
        { toFun := fun X j => X 0 j.succ
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let U1 : Submodule K (Matrix (Fin t) (Fin t) K) := U' ⊓ LinearMap.ker colAmb
      let W0 : Submodule K (Matrix (Fin t) (Fin t) K) := U1 ⊓ LinearMap.ker blkAmb
      have hnr1 : Module.finrank K (U'.map colAmb) + Module.finrank K U1 = Module.finrank K U' := by
        have h := LinearMap.finrank_range_add_finrank_ker (colAmb.comp U'.subtype)
        have hr : LinearMap.range (colAmb.comp U'.subtype) = U'.map colAmb := by
          ext x; simp [LinearMap.mem_range, Submodule.mem_map]
        have hk : Module.finrank K (LinearMap.ker (colAmb.comp U'.subtype)) = Module.finrank K U1 := by
          let ek : LinearMap.ker (colAmb.comp U'.subtype) ≃ₗ[K] U1 :=
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact LinearEquiv.finrank_eq ek
        rw [hr, hk] at h
        exact h
      have hnr2 : Module.finrank K (U1.map blkAmb) + Module.finrank K W0 = Module.finrank K U1 := by
        have h := LinearMap.finrank_range_add_finrank_ker (blkAmb.comp U1.subtype)
        have hr : LinearMap.range (blkAmb.comp U1.subtype) = U1.map blkAmb := by
          ext x; simp [LinearMap.mem_range, Submodule.mem_map]
        have hk : Module.finrank K (LinearMap.ker (blkAmb.comp U1.subtype)) = Module.finrank K W0 := by
          let ek : LinearMap.ker (blkAmb.comp U1.subtype) ≃ₗ[K] W0 :=
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact LinearEquiv.finrank_eq ek
        rw [hr, hk] at h
        exact h
      -- Step 3: Apply IH to `U1.map blkAmb`.
      have hIH_det : ∀ D ∈ U1.map blkAmb, (1 + D).det ≠ 0 := by
        rintro _ ⟨X, ⟨hX, hX1⟩, rfl⟩
        have hdetX := hU'_det X hX
        have h00 : X 0 0 = 0 := hU'_zero00 X hX
        have hcol0 : ∀ i : Fin (n + 1), X i.succ 0 = 0 := fun i => congrFun hX1 i
        have hbm : 1 + X = borderMat (1 : K) (fun j => X 0 j.succ) 0
            (1 + X.submatrix Fin.succ Fin.succ) := by
          ext i j
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · simp [borderMat, h00]
          · intro j'; simp [borderMat, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
          · intro i'; simp [borderMat, hcol0 i', Matrix.one_apply_ne (Fin.succ_ne_zero i')]
          · intro i' j'; simp [borderMat, Matrix.one_apply]
        have hdetEq : (1 + X).det = (1 + blkAmb X).det := by
          rw [hbm, det_borderMat_eq]
          simp only [one_mul, Matrix.mulVec_zero, dotProduct_zero, sub_zero]
          rfl
        rw [← hdetEq]
        exact hdetX
      have hK_pred : HasAtLeastCard K (n + 1) := hasAtLeastCard_mono hK (by omega)
      have hD_dim : Module.finrank K (U1.map blkAmb) ≤ (n + 1) * n / 2 := by
        simpa using dim_le_of_one_add_det_ne_zero (n + 1) hK_pred (U1.map blkAmb) hIH_det
      -- Step 4: `W0` injects into `K^{n+1}` via `rowAmb`, orthogonal to `U'.map colAmb`.
      have hrowW0_inj : Function.Injective (rowAmb.comp W0.subtype) := by
        intro ⟨X, ⟨hX, hX1⟩, hX0⟩ ⟨Y, ⟨hY, hY1⟩, hY0⟩ hEq
        apply Subtype.ext
        change X = Y
        ext i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · rw [hU'_zero00 X hX, hU'_zero00 Y hY]
          · intro j'; exact congrFun hEq j'
        · intro i'
          refine Fin.cases ?_ ?_ j
          · have h1 : X i'.succ 0 = 0 := congrFun hX1 i'
            have h2 : Y i'.succ 0 = 0 := congrFun hY1 i'
            rw [h1, h2]
          · intro j'
            have h1 : X i'.succ j'.succ = 0 := congrFun (congrFun hX0 i') j'
            have h2 : Y i'.succ j'.succ = 0 := congrFun (congrFun hY0 i') j'
            rw [h1, h2]
      have horth_rW0_cU : ∀ x ∈ W0.map rowAmb, ∀ y ∈ U'.map colAmb, x ⬝ᵥ y = 0 := by
        rintro _ ⟨X, ⟨⟨hX, hX1⟩, hX0⟩, rfl⟩ _ ⟨Y, hY, rfl⟩
        let D_Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Y.submatrix Fin.succ Fin.succ
        let Cpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial K) := linearPolyMat 1 D_Y
        let rX : Fin (n + 1) → K := fun j => X 0 j.succ
        let cY : Fin (n + 1) → K := fun i => Y i.succ 0
        let rY : Fin (n + 1) → K := fun j => Y 0 j.succ
        let p : Polynomial K :=
          ∑ j : Fin (n + 1), Polynomial.C (rX j) *
            (∑ i : Fin (n + 1), Cpoly.adjugate j i * Polynomial.C (cY i))
        have hp_deg : p.natDegree ≤ n := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le n, fun j _ => ?_⟩
          simp only [Function.comp_apply]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le n, fun i _ => ?_⟩
          simp only [Function.comp_apply]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, add_zero]
          simpa using natDegree_adjugate_le_of_entry_le_one Cpoly
            (natDegree_linearPolyMat_le_one 1 D_Y) j i
        have hp_eval : ∀ s : K, p.eval s = rX ⬝ᵥ ((1 + s • D_Y).adjugate.mulVec cY) := by
          intro s
          simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hadj : (Polynomial.evalRingHom s).mapMatrix Cpoly.adjugate =
              (1 + s • D_Y).adjugate := by
            rw [RingHom.map_adjugate, map_eval_linearPolyMat]
          exact congrFun (congrFun hadj j) i
        have hp_vanish : ∀ s : K, s ≠ 0 → p.eval s = 0 := by
          intro s hs0
          by_contra hpne
          let Cs : Matrix (Fin (n + 1)) (Fin (n + 1)) K := 1 + s • D_Y
          let α : K := Cs.det - s * s * (rY ⬝ᵥ (Cs.adjugate.mulVec cY))
          let t' : K := α * (s * p.eval s)⁻¹
          have hmem : s • Y + t' • X ∈ U' :=
            U'.add_mem (U'.smul_mem s hY) (U'.smul_mem t' hX)
          have hdet_ne : (1 + (s • Y + t' • X)).det ≠ 0 := hU'_det _ hmem
          have hbm : 1 + (s • Y + t' • X) =
              borderMat (1 : K) (s • rY + t' • rX) (s • cY) Cs := by
            ext i j
            refine Fin.cases ?_ ?_ i
            · refine Fin.cases ?_ ?_ j
              · simp [borderMat, hU'_zero00 X hX, hU'_zero00 Y hY]
              · intro j'; simp [borderMat, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm, rY, rX]
            · intro i'
              refine Fin.cases ?_ ?_ j
              · have hXi : X i'.succ 0 = 0 := congrFun hX1 i'
                simp [borderMat, Matrix.one_apply_ne (Fin.succ_ne_zero i'), cY, hXi]
              · intro j'
                have hXij : X i'.succ j'.succ = 0 := congrFun (congrFun hX0 i') j'
                simp [borderMat, Cs, D_Y, hXij, Matrix.one_apply]
          have hdet_eq : (1 + (s • Y + t' • X)).det = α - s * t' * p.eval s := by
            rw [hbm, det_borderMat_eq, hp_eval s]
            simp only [one_mul, add_dotProduct, smul_dotProduct, Matrix.mulVec_smul,
              dotProduct_smul, smul_eq_mul, α, Cs]
            ring
          rw [hdet_eq] at hdet_ne
          apply hdet_ne
          have hsp : s * p.eval s ≠ 0 := mul_ne_zero hs0 hpne
          dsimp only [t']
          calc α - s * (α * (s * p.eval s)⁻¹) * p.eval s
              = α - α * ((s * p.eval s) * (s * p.eval s)⁻¹) := by ring
            _ = α - α * 1 := by rw [mul_inv_cancel₀ hsp]
            _ = 0 := by ring
        have hp_zero : p = 0 :=
          poly_eq_zero_of_eval_ne_zero_eq_zero hK (by omega) hp_vanish
        have h0 := hp_eval 0
        rw [hp_zero, Polynomial.eval_zero, zero_smul, add_zero, Matrix.adjugate_one,
          Matrix.one_mulVec] at h0
        exact h0.symm
      have horth_dim := finrank_add_finrank_le_of_dotProduct_eq_zero
        (W0.map rowAmb) (U'.map colAmb) horth_rW0_cU
      have hW0_dim : Module.finrank K (W0.map rowAmb) = Module.finrank K W0 := by
        have h := LinearMap.finrank_range_add_finrank_ker (rowAmb.comp W0.subtype)
        have hr : LinearMap.range (rowAmb.comp W0.subtype) = W0.map rowAmb := by
          ext x; simp [LinearMap.mem_range, Submodule.mem_map]
        rw [hr, LinearMap.ker_eq_bot.mpr hrowW0_inj, finrank_bot, add_zero] at h
        exact h
      have hcalc : (n + 1) + (n + 1) * n / 2 = (n + 2) * (n + 1) / 2 := by
        have h1 : 2 * ((n + 1) * n / 2) = (n + 1) * n :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
        have h2 : 2 * ((n + 2) * (n + 1) / 2) = (n + 2) * (n + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd
        have h3 : 2 * (n + 1) + (n + 1) * n = (n + 2) * (n + 1) := by ring
        omega
      have hdim_U' : Module.finrank K U' =
          Module.finrank K (U'.map colAmb) +
          Module.finrank K (U1.map blkAmb) +
          Module.finrank K W0 := by omega
      have hgoal : (n + 2) * (n + 2 - 1) / 2 = (n + 2) * (n + 1) / 2 := rfl
      rw [hgoal]
      omega

/-- **Inline `0`-BB `Theorem 9` (Min-Rank Field Guard):**
If `S : AffMatSubspace K m n` attains minimum rank `t` and `|K| ≥ t`, then
`S.dim ≤ m * n - t * (t + 1) / 2`. -/
theorem theorem9_of_hasAtLeastCard_minRank {K : Type*} [Field K] {m n t : Nat}
    {S : AffMatSubspace K m n} (hmin : HasMinRank S t) (hK : HasAtLeastCard K t) :
    S.dim ≤ m * n - t * (t + 1) / 2 := by
  classical
  obtain ⟨hge, M₀, hM₀_mem, hM₀_rank⟩ := hmin
  have htm : t ≤ m := hM₀_rank ▸ Matrix.rank_le_height M₀
  have htn : t ≤ n := hM₀_rank ▸ Matrix.rank_le_width M₀
  obtain ⟨P, Q, hP, hQ, hPMQ⟩ := exists_equiv_stdRankBlock M₀
  rw [hM₀_rank] at hPMQ
  let S1 : AffMatSubspace K m n := (S.rebase M₀).mapLR hP hQ
  have hdim1 : S1.dim = S.dim := (S.rebase M₀).dim_mapLR hP hQ
  have hbase1 : S1.base = stdRankBlock K m n t := hPMQ
  have hge1 : RankGe S1 t := by
    apply AffMatSubspace.rankGe_mapLR hP hQ
    intro M hM
    exact hge M ((S.mem_rebase_iff hM₀_mem M).mp hM)
  let ι := topLeftEmbed K (m := m) (n := n) (t := t)
  have hι_inj : Function.Injective ι := topLeftEmbed_injective htm htn
  let W_tl : Submodule K (Matrix (Fin m) (Fin n) K) := LinearMap.range ι
  have hW_dim : Module.finrank K W_tl = t * t := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ι
    rw [LinearMap.ker_eq_bot.mpr hι_inj, finrank_bot, add_zero, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one] at h1
    exact h1
  let U : Submodule K (Matrix (Fin t) (Fin t) K) := S1.dir.comap ι
  have hU_det : ∀ A ∈ U, (1 + A).det ≠ 0 := by
    intro A hA
    have hmem : S1.mem (S1.base + ι A) := S1.add_mem hA
    have hrank_ge : t ≤ (S1.base + ι A).rank := hge1 _ hmem
    have hEq : S1.base + ι A = ι (1 + A) := by
      ext i j
      rw [hbase1]
      by_cases hi : i.val < t <;> by_cases hj : j.val < t
      · by_cases hij : i.val = j.val
        · have hfeq : (⟨i.val, hi⟩ : Fin t) = ⟨j.val, hj⟩ := Fin.ext hij
          simp only [Matrix.add_apply, stdRankBlock, Matrix.of_apply, ι, topLeftEmbed,
            LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte, hij, and_self, ↓reduceIte]
          rw [hfeq, Matrix.one_apply_eq]
        · have hfne : (⟨i.val, hi⟩ : Fin t) ≠ ⟨j.val, hj⟩ := fun h => hij (congrArg Fin.val h)
          simp [stdRankBlock, ι, topLeftEmbed, hi, hj, hij, Matrix.one_apply_ne hfne]
      · have hne : i.val ≠ j.val := fun h => hj (h ▸ hi)
        simp [stdRankBlock, ι, topLeftEmbed, hi, hj, hne]
      · simp [stdRankBlock, ι, topLeftEmbed, hi]
      · simp [stdRankBlock, ι, topLeftEmbed, hi]
    rw [hEq] at hrank_ge
    have hrank_le : (ι (1 + A)).rank ≤ (1 + A).rank := rank_topLeftEmbed_le (1 + A)
    have hfull : (1 + A).rank = t := le_antisymm (Matrix.rank_le_width _) (hrank_ge.trans hrank_le)
    have hker : LinearMap.ker (1 + A).mulVecLin = ⊥ := by
      have hnr := LinearMap.finrank_range_add_finrank_ker (1 + A).mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hnr
      have hker0 : Module.finrank K (LinearMap.ker (1 + A).mulVecLin) = 0 := by
        have hrange : Module.finrank K (LinearMap.range (1 + A).mulVecLin) = t := hfull
        omega
      exact Submodule.finrank_eq_zero.mp hker0
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_mem : v ∈ LinearMap.ker (1 + A).mulVecLin := hv0
    rw [hker, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  have hU_dim : Module.finrank K U ≤ t * (t - 1) / 2 :=
    dim_le_of_one_add_det_ne_zero t hK U hU_det
  have hinf_eq : S1.dir ⊓ W_tl = U.map ι := by
    ext X
    constructor
    · rintro ⟨hX1, ⟨A, rfl⟩⟩; exact ⟨A, hX1, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact ⟨hA, ⟨A, rfl⟩⟩
  have hinf_dim : Module.finrank K (↥(S1.dir ⊓ W_tl)) = Module.finrank K U := by
    rw [hinf_eq]
    exact finrank_map_of_injective ι hι_inj U
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S1.dir W_tl
  have hsup_le : Module.finrank K (↥(S1.dir ⊔ W_tl)) ≤ m * n := by
    have h1 := Submodule.finrank_le (S1.dir ⊔ W_tl)
    simpa [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] using h1
  have htri : t * (t - 1) / 2 + t * (t + 1) / 2 = t * t := by
    have h1 : 2 ∣ t * (t - 1) := (Nat.even_mul_pred_self t).two_dvd
    have h2 : 2 ∣ t * (t + 1) := by
      simpa [mul_comm] using (Nat.even_mul_pred_self (t + 1)).two_dvd
    have hmul : t * (t - 1) + t * (t + 1) = 2 * (t * t) := by
      cases t with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  have hdim_S1 : S1.dim ≤ m * n - t * (t + 1) / 2 := by
    change Module.finrank K S1.dir ≤ _
    omega
  omega

/-- **Inline `0`-BB `Theorem 9` for Rank-Range Spaces (`|K| ≥ r`):**
If `S : AffMatSubspace K m n` satisfies `RankGe S s`, `RankLe S r`, and `|K| ≥ r`, then
`S.dim ≤ m * n - s * (s + 1) / 2`. -/
theorem theorem9_of_rank_range {K : Type*} [Field K] {m n s r : Nat}
    {S : AffMatSubspace K m n} (hge : RankGe S s) (hle : RankLe S r)
    (hK : HasAtLeastCard K r) :
    S.dim ≤ m * n - s * (s + 1) / 2 := by
  obtain ⟨t, hmin⟩ := exists_hasMinRank S
  obtain ⟨M₀, hM₀, hM₀_rank⟩ := hmin.2
  have hst : s ≤ t := hM₀_rank ▸ hge M₀ hM₀
  have htr : t ≤ r := hM₀_rank ▸ hle M₀ hM₀
  have hKt : HasAtLeastCard K t := hasAtLeastCard_mono hK htr
  have hbound := theorem9_of_hasAtLeastCard_minRank hmin hKt
  have hmono : s * (s + 1) / 2 ≤ t * (t + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hst (Nat.add_le_add_right hst 1))
  omega

/-! ## Section 3: Alternating Matrices and Symplectic Blocks -/

/-- A square matrix `A` is **alternating** when its diagonal vanishes and `A i j = -A j i`.
In characteristic `≠ 2` this is equivalent to skew-symmetry `Aᵀ = -A`; in characteristic `2`
it is the exact right condition for symplectic congruence and Pfaffians. -/
def IsAlternating {R : Type*} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, A i i = 0) ∧ (∀ i j : Fin n, A i j = -A j i)

/-- In characteristic `≠ 2`, `IsAlternating A` is equivalent to `Aᵀ = -A`. -/
theorem isAlternating_iff_transpose_eq_neg {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {n : Nat} (A : Matrix (Fin n) (Fin n) K) :
    IsAlternating A ↔ Aᵀ = -A := by
  constructor
  · rintro ⟨_, hoff⟩
    ext i j
    simp [hoff j i]
  · intro h
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have hii : A i i = -A i i := by simpa using congrFun (congrFun h i) i
      have h2 : (2 : K) * A i i = 0 := by
        calc (2 : K) * A i i = A i i + A i i := two_mul _
          _ = A i i + (-A i i) := by conv_rhs => rw [← hii]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left hchar
    · have hij := congrFun (congrFun h j) i
      simpa using hij

/-- Skew-symmetry of the bilinear form `x ⬝ᵥ (A *ᵥ y)` for any alternating matrix `A`. -/
theorem IsAlternating.dotProduct_mulVec_comm {R : Type*} [CommRing R] {n : Nat}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (x y : Fin n → R) :
    x ⬝ᵥ (A.mulVec y) = -(y ⬝ᵥ (A.mulVec x)) := by
  have hT : Aᵀ = -A := by ext a b; exact hA.2 b a
  calc x ⬝ᵥ (A.mulVec y) = (Aᵀ.mulVec x) ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = ((-A).mulVec x) ⬝ᵥ y := by rw [hT]
    _ = -(y ⬝ᵥ (A.mulVec x)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- Every alternating matrix satisfies `v ⬝ᵥ (A *ᵥ v) = 0` over any commutative ring `R`
(including characteristic `2`). -/
theorem IsAlternating.dotProduct_mulVec_self {R : Type*} [CommRing R] {n : Nat}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (v : Fin n → R) :
    v ⬝ᵥ (A.mulVec v) = 0 := by
  classical
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  let S : Finset (Fin n × Fin n) := Finset.univ
  have hpart : S = (S.filter fun p => p.1 < p.2) ∪
      ((S.filter fun p => p.2 < p.1) ∪ (S.filter fun p => p.1 = p.2)) := by
    ext ⟨i, j⟩
    simp only [S, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint (S.filter fun p => p.1 < p.2)
      ((S.filter fun p => p.2 < p.1) ∪ (S.filter fun p => p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hlt := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_union.mp hp2 with h2 | h3
    · exact lt_asymm hlt (Finset.mem_filter.mp h2).2
    · exact ne_of_lt hlt (Finset.mem_filter.mp h3).2
  have hd2 : Disjoint (S.filter fun p => p.2 < p.1) (S.filter fun p => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact ne_of_gt (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  change ∑ p ∈ S, v p.1 * (A p.1 p.2 * v p.2) = 0
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), v p.1 * (A p.1 p.2 * v p.2) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have heq := (Finset.mem_filter.mp hp).2
    rw [heq, hA.1 p.2, zero_mul, mul_zero]
  have hswap : ∑ p ∈ S.filter (fun p => p.2 < p.1), v p.1 * (A p.1 p.2 * v p.2) =
      -(∑ p ∈ S.filter (fun p => p.1 < p.2), v p.1 * (A p.1 p.2 * v p.2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hA.2 p.1 p.2]; ring
  rw [hdiag, add_zero, hswap, add_neg_cancel]

/-- Congruence `Hᵀ * A * H` preserves `IsAlternating` over every commutative ring `R`. -/
theorem IsAlternating.congruence {R : Type*} [CommRing R] {n : Nat}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (H : Matrix (Fin n) (Fin n) R) :
    IsAlternating (Hᵀ * A * H) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have hEq : (Hᵀ * A * H) i i = (H.col i) ⬝ᵥ (A.mulVec (H.col i)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.col_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.mul_apply]
    rw [hEq]
    exact hA.dotProduct_mulVec_self (H.col i)
  · have hT : (Hᵀ * A * H)ᵀ = -(Hᵀ * A * H) := by
      have hAT : Aᵀ = -A := by ext a b; exact hA.2 b a
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAT,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    simpa using (congrFun (congrFun hT j) i)

/-- Submodule of `n × n` alternating matrices over a field `K`. -/
def altSubmodule (K : Type*) [Field K] (n : Nat) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { A | IsAlternating A }
  zero_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  add_mem' := fun hA hB => ⟨fun i => by simp [hA.1 i, hB.1 i], fun i j => by
    simp only [Matrix.add_apply, hA.2 i j, hB.2 i j]; ring⟩
  smul_mem' := fun c _ hA => ⟨fun i => by simp [hA.1 i], fun i j => by
    simp [hA.2 i j]⟩

/-- The alternating matrix subspace `altSubmodule K n` has dimension `n * (n - 1) / 2`. -/
theorem finrank_altSubmodule (K : Type*) [Field K] (n : Nat) :
    Module.finrank K (altSubmodule K n) = n * (n - 1) / 2 := by
  classical
  let Idx := { p : Fin n × Fin n // p.1 < p.2 }
  let e : altSubmodule K n ≃ₗ[K] (Idx → K) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨Matrix.of fun i j =>
          if h1 : i < j then f ⟨(i, j), h1⟩
          else if h2 : j < i then -f ⟨(j, i), h2⟩
          else 0,
         ⟨fun i => by simp, fun i j => by
            rcases lt_trichotomy i j with h | rfl | h
            · have hnot : ¬ (j < i) := lt_asymm h
              simp [h, hnot]
            · simp
            · have hnot : ¬ (i < j) := lt_asymm h
              simp [h, hnot]⟩⟩
      left_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext
        ext i j
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp [hA.1 i]
        · have hnot : ¬ (i < j) := lt_asymm h
          simp [h, hnot, hA.2 i j]
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, hij⟩
        simp [hij] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]
  have h1 : Fintype.card Idx = ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 < p.2).card := Fintype.card_subtype _
  rw [h1]
  have hlt_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1).card := by
    refine Finset.card_nbij Prod.swap ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n := by
    refine (Finset.card_nbij (t := (Finset.univ : Finset (Fin n))) Prod.fst ?_ ?_ ?_).trans
      (by simp)
    · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      exact Prod.ext h (h1.symm.trans (h.trans h2))
    · intro i _
      exact ⟨(i, i), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), rfl⟩
  have htot : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card +
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1).card +
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n * n := by
    let A := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    let B := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1
    let C := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun p h1 h2 => by
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | hb
      · exact ne_of_lt (Finset.mem_filter.mp ha).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hb).2 heq
    have hall : A ∪ B ∪ C = Finset.univ := by
      ext ⟨i, j⟩
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hc1 : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
      rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    rw [hall] at hc1
    simpa using hc1.symm
  have hmul : n * n - n = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.succ_mul]
  omega

/-- Standard `2k × 2k` symplectic matrix `J_{2k}` with `2 × 2` blocks `[[0, 1], [-1, 0]]`. -/
def stdSymplectic (R : Type*) [CommRing R] (k : Nat) : Matrix (Fin (2 * k)) (Fin (2 * k)) R :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
      else 0
    else 0

/-- Standard alternating block matrix `blockDiag(J_{2k}, 0)` of size `n × n`. -/
def stdAltBlock (R : Type*) [CommRing R] (n k : Nat) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i.val < 2 * k ∧ j.val < 2 * k ∧ i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
      else 0
    else 0

/-- `stdSymplectic R k` is alternating over every commutative ring `R`. -/
theorem isAlternating_stdSymplectic (R : Type*) [CommRing R] (k : Nat) :
    IsAlternating (stdSymplectic R k) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · by_cases h : i.val % 2 = 0 <;> simp [stdSymplectic, h]
  · by_cases hd : i.val / 2 = j.val / 2
    · have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
      have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j.val
      simp only [stdSymplectic, Matrix.of_apply, hd, ↓reduceIte]
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]
    · have hds : j.val / 2 ≠ i.val / 2 := fun h => hd h.symm
      simp [stdSymplectic, hd, hds]

/-- `stdAltBlock R n k` is alternating over every commutative ring `R`. -/
theorem isAlternating_stdAltBlock (R : Type*) [CommRing R] (n k : Nat) :
    IsAlternating (stdAltBlock R n k) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · by_cases h : i.val % 2 = 0 <;> simp [stdAltBlock, h]
  · by_cases h : i.val < 2 * k ∧ j.val < 2 * k ∧ i.val / 2 = j.val / 2
    · have hs : j.val < 2 * k ∧ i.val < 2 * k ∧ j.val / 2 = i.val / 2 :=
        ⟨h.2.1, h.1, h.2.2.symm⟩
      have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
      have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j.val
      simp only [stdAltBlock, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
        ite_eq_left_iff.mpr (fun hn => absurd hs hn)]
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]
    · have hs : ¬ (j.val < 2 * k ∧ i.val < 2 * k ∧ j.val / 2 = i.val / 2) :=
        fun ⟨h1, h2, h3⟩ => h ⟨h2, h1, h3.symm⟩
      simp [stdAltBlock, h, hs]

/-- `J_{2k} * (-J_{2k}) = 1` over every commutative ring `R`. -/
theorem stdSymplectic_mul_neg_self (R : Type*) [CommRing R] (k : Nat) :
    stdSymplectic R k * (-stdSymplectic R k) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
  let mate : Fin (2 * k) :=
    if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single mate]
  · by_cases hij : i = j
    · subst hij
      rcases hi with hi | hi
      · have hm : mate.val = i.val + 1 := by simp [mate, hi]
        have hdiv : i.val / 2 = mate.val / 2 := by omega
        have hm1 : mate.val % 2 = 1 := by omega
        simp only [stdSymplectic, Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply_eq,
          hdiv, ↓reduceIte, hi, hm1, and_self]
        norm_num
      · have hm : mate.val = i.val - 1 := by simp [mate, hi]
        have hdiv : i.val / 2 = mate.val / 2 := by omega
        have hm0 : mate.val % 2 = 0 := by omega
        simp only [stdSymplectic, Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply_eq,
          hdiv, ↓reduceIte, hi, hm0, and_self]
        norm_num
    · rw [Matrix.one_apply_ne hij]
      have hne_entry : stdSymplectic R k mate j = 0 := by
        rcases hi with hi | hi
        · have hm : mate.val = i.val + 1 := by simp [mate, hi]
          have hm1 : mate.val % 2 = 1 := by omega
          by_cases hdiv : mate.val / 2 = j.val / 2
          · have hjne : j.val % 2 ≠ 0 := by
              intro hj0; apply hij; exact Fin.ext (by omega)
            simp [stdSymplectic, hdiv, hm1, hjne]
          · simp [stdSymplectic, hdiv]
        · have hm : mate.val = i.val - 1 := by simp [mate, hi]
          have hm0 : mate.val % 2 = 0 := by omega
          by_cases hdiv : mate.val / 2 = j.val / 2
          · have hjne : j.val % 2 ≠ 1 := by
              intro hj1; apply hij; exact Fin.ext (by omega)
            simp [stdSymplectic, hdiv, hm0, hjne]
          · simp [stdSymplectic, hdiv]
      simp [hne_entry]
  · intro l _ hl
    have hzero : stdSymplectic R k i l = 0 := by
      rcases hi with hi | hi
      · by_cases hdiv : i.val / 2 = l.val / 2
        · have hlne : l.val % 2 ≠ 1 := by
            intro hl1; apply hl; ext; simp [mate, hi]; omega
          simp [stdSymplectic, hdiv, hi, hlne]
        · simp [stdSymplectic, hdiv]
      · by_cases hdiv : i.val / 2 = l.val / 2
        · have hlne : l.val % 2 ≠ 0 := by
            intro hl0; apply hl; ext; simp [mate, hi]; omega
          simp [stdSymplectic, hdiv, hi, hlne]
        · simp [stdSymplectic, hdiv]
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block splitting equivalence `Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1))`. -/
def fin2SumEvenEquiv (k : Nat) : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) where
  toFun s := match s with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨i.val + 2, by omega⟩
  invFun i := if hi : i.val < 2 then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - 2, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr i =>
        have hnot : ¬ (i.val + 2 < 2) := by omega
        simp [hnot]
  right_inv i := by
    by_cases hi : i.val < 2
    · simp [hi]
    · ext; simp [hi]; omega

/-- `det(J_{2k}) = 1` over every commutative ring `R`. -/
theorem det_stdSymplectic (R : Type*) [CommRing R] :
    ∀ k : Nat, (stdSymplectic R k).det = 1
  | 0 => by simp [Matrix.det_isEmpty]
  | k + 1 => by
      let e := fin2SumEvenEquiv k
      have hre : Matrix.submatrix (stdSymplectic R (k + 1)) e e =
          Matrix.fromBlocks (stdSymplectic R 1) 0 0 (stdSymplectic R k) := by
        ext i j
        cases i with
        | inl i =>
            cases j with
            | inl j => simp [e, fin2SumEvenEquiv, stdSymplectic]
            | inr j =>
                have hdiv : ¬ (i.val / 2 = (j.val + 2) / 2) := by omega
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e,
                  fin2SumEvenEquiv, Equiv.coe_fn_mk, stdSymplectic, Matrix.of_apply,
                  Matrix.zero_apply, hdiv, ↓reduceIte]
        | inr i =>
            cases j with
            | inl j =>
                have hdiv : ¬ ((i.val + 2) / 2 = j.val / 2) := by omega
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e,
                  fin2SumEvenEquiv, Equiv.coe_fn_mk, stdSymplectic, Matrix.of_apply,
                  Matrix.zero_apply, hdiv, ↓reduceIte]
            | inr j =>
                have h1 : (i.val + 2) / 2 = (j.val + 2) / 2 ↔ i.val / 2 = j.val / 2 := by omega
                have h2 : (i.val + 2) % 2 = i.val % 2 := by omega
                have h3 : (j.val + 2) % 2 = j.val % 2 := by omega
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e,
                  fin2SumEvenEquiv, Equiv.coe_fn_mk, stdSymplectic, Matrix.of_apply, h1, h2, h3]
      have hdet1 : (stdSymplectic R 1).det = 1 := by
        rw [Matrix.det_fin_two]
        simp [stdSymplectic]
      rw [← Matrix.det_submatrix_equiv_self e, hre, Matrix.det_fromBlocks_zero₁₂,
        hdet1, det_stdSymplectic R k, one_mul]

/-- `(J_{2k}).adjugate = -J_{2k}` over every commutative ring `R`. -/
theorem adjugate_stdSymplectic (R : Type*) [CommRing R] (k : Nat) :
    (stdSymplectic R k).adjugate = -stdSymplectic R k := by
  have hmul := Matrix.mul_adjugate (stdSymplectic R k)
  rw [det_stdSymplectic, one_smul] at hmul
  have h1 := congrArg (fun M => (-stdSymplectic R k) * M) hmul
  rw [← Matrix.mul_assoc, Matrix.mul_one] at h1
  have h2 : (-stdSymplectic R k) * stdSymplectic R k = 1 := by
    simpa [Matrix.mul_neg, Matrix.neg_mul] using stdSymplectic_mul_neg_self R k
  rw [h2, Matrix.one_mul] at h1
  exact h1

/-- Rank of `stdAltBlock K n k` is `2 * k` whenever `2 * k ≤ n`. -/
theorem rank_stdAltBlock {K : Type*} [Field K] {n k : Nat} (hk : 2 * k ≤ n) :
    (stdAltBlock K n k).rank = 2 * k := by
  apply le_antisymm
  · let f : Fin (2 * k) → (Fin n → K) := fun i =>
      Pi.single (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) (1 : K)
    let S : Submodule K (Fin n → K) := Submodule.span K (Set.range f)
    have hle : LinearMap.range (stdAltBlock K n k).mulVecLin ≤ S := by
      rintro y ⟨x, rfl⟩
      have hsum : (stdAltBlock K n k).mulVec x =
          ∑ i : Fin (2 * k), ((stdAltBlock K n k).mulVec x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) •
            f i := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
        by_cases hr : r.val < 2 * k
        · rw [Finset.sum_eq_single (⟨r.val, hr⟩ : Fin (2 * k))]
          · simp
          · intro i _ hi
            have hne : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ r := by
              intro h; apply hi; exact Fin.ext (by simpa using congrArg Fin.val h)
            simp [Pi.single_eq_of_ne' hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · simp [Matrix.mulVec, dotProduct, stdAltBlock, hr]
          · intro i _
            have hne : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ r := by
              intro h; exact hr (h ▸ i.isLt)
            simp [Pi.single_eq_of_ne' hne]
      rw [Matrix.mulVecLin_apply, hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc (stdAltBlock K n k).rank
        ≤ Module.finrank K S := Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin (2 * k)) := finrank_span_range_le_card f
      _ = 2 * k := Fintype.card_fin (2 * k)
  · apply rank_ge_of_invertible_submatrix
      (fun i : Fin (2 * k) => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
      (fun j : Fin (2 * k) => ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
    have hsub : (stdAltBlock K n k).submatrix
        (fun i : Fin (2 * k) => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
        (fun j : Fin (2 * k) => ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = stdSymplectic K k := by
      ext i j; simp [stdAltBlock, stdSymplectic, i.isLt, j.isLt]
    rw [hsub, det_stdSymplectic]
    exact one_ne_zero

/-! ## Section 4: Inline Three-Projection Shearer Inequality (`Lemma 15`) -/

/-- **Inline 3-Line Three-Projection Shearer Inequality (`shearer_three_projections`):**
For any vector subspace `V ≤ A × B × C` over a field `K`,
`2 * dim V ≤ dim π₁₂(V) + dim π₂₃(V) + dim π₁₃(V)`. -/
theorem shearer_three_projections {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (V : Submodule K (A × B × C)) :
    2 * Module.finrank K V ≤
      Module.finrank K (V.map (LinearMap.fst K A (B × C) |>.prod
        ((LinearMap.fst K B C).comp (LinearMap.snd K A (B × C))))) +
      Module.finrank K (V.map (LinearMap.snd K A (B × C))) +
      Module.finrank K (V.map (LinearMap.fst K A (B × C) |>.prod
        ((LinearMap.snd K B C).comp (LinearMap.snd K A (B × C))))) := by
  let π12 : A × B × C →ₗ[K] A × B :=
    (LinearMap.fst K A (B × C)).prod ((LinearMap.fst K B C).comp (LinearMap.snd K A (B × C)))
  let π23 : A × B × C →ₗ[K] B × C := LinearMap.snd K A (B × C)
  let π13 : A × B × C →ₗ[K] A × C :=
    (LinearMap.fst K A (B × C)).prod ((LinearMap.snd K B C).comp (LinearMap.snd K A (B × C)))
  let f12 : V →ₗ[K] A × B := π12.comp V.subtype
  let f23 : V →ₗ[K] B × C := π23.comp V.subtype
  let f13 : V →ₗ[K] A × C := π13.comp V.subtype
  let K3 : Submodule K V := LinearMap.ker f12
  let K1 : Submodule K V := LinearMap.ker f23
  let K2 : Submodule K V := LinearMap.ker f13
  have hdisj12 : K1 ⊓ K2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨⟨a, b, c⟩, _⟩ ⟨h1, h2⟩
    have hb : b = 0 := congrArg Prod.fst h1
    have hc : c = 0 := congrArg Prod.snd h1
    have ha : a = 0 := congrArg Prod.fst h2
    ext <;> simp [ha, hb, hc]
  have hdisj12_3 : (K1 ⊔ K2) ⊓ K3 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨⟨a, b, c⟩, _⟩ ⟨h12, h3⟩
    obtain ⟨⟨⟨a1, b1, c1⟩, _⟩, hK1, ⟨⟨a2, b2, c2⟩, _⟩, hK2, hsum⟩ := Submodule.mem_sup.mp h12
    have hc1 : c1 = 0 := congrArg Prod.snd hK1
    have hc2 : c2 = 0 := congrArg Prod.snd hK2
    have ha : a = 0 := congrArg Prod.fst h3
    have hb : b = 0 := congrArg Prod.snd h3
    have hc : c = c1 + c2 := (congrArg (fun x : V => x.1.2.2) hsum).symm
    ext <;> simp [ha, hb, hc, hc1, hc2]
  have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq K1 K2
  rw [hdisj12, finrank_bot, add_zero] at hsum1
  have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq (K1 ⊔ K2) K3
  rw [hdisj12_3, finrank_bot, add_zero, hsum1] at hsum2
  have hK_le : Module.finrank K K1 + Module.finrank K K2 + Module.finrank K K3 ≤
      Module.finrank K V := by
    rw [← hsum2]
    exact Submodule.finrank_le (K1 ⊔ K2 ⊔ K3)
  have hnr12 := LinearMap.finrank_range_add_finrank_ker f12
  have hnr23 := LinearMap.finrank_range_add_finrank_ker f23
  have hnr13 := LinearMap.finrank_range_add_finrank_ker f13
  have hr12 : LinearMap.range f12 = V.map π12 := by
    ext x; simp [f12, LinearMap.mem_range, Submodule.mem_map]
  have hr23 : LinearMap.range f23 = V.map π23 := by
    ext x; simp [f23, LinearMap.mem_range, Submodule.mem_map]
  have hr13 : LinearMap.range f13 = V.map π13 := by
    ext x; simp [f13, LinearMap.mem_range, Submodule.mem_map]
  rw [hr12] at hnr12
  rw [hr23] at hnr23
  rw [hr13] at hnr13
  change Module.finrank K (V.map π12) + Module.finrank K K3 = Module.finrank K V at hnr12
  change Module.finrank K (V.map π23) + Module.finrank K K1 = Module.finrank K V at hnr23
  change Module.finrank K (V.map π13) + Module.finrank K K2 = Module.finrank K V at hnr13
  dsimp only [π12, π23, π13] at hnr12 hnr23 hnr13
  omega

/-- Subadditivity of `finrank` over any finite product of coordinate spaces:
`finrank K V ≤ ∑ j, finrank K (V.map (proj j))`. -/
theorem finrank_le_sum_proj {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module K (E j)]
    [∀ j, FiniteDimensional K (E j)]
    (V : Submodule K (∀ j : ι, E j)) :
    Module.finrank K V ≤ ∑ j : ι, Module.finrank K (V.map (LinearMap.proj j)) := by
  have hsub : V ≤ Submodule.pi Set.univ (fun j => V.map (LinearMap.proj j)) := by
    intro v hv j _
    exact ⟨v, hv, rfl⟩
  calc Module.finrank K V
      ≤ Module.finrank K (Submodule.pi Set.univ (fun j => V.map (LinearMap.proj j))) :=
        Submodule.finrank_mono hsub
    _ = ∑ j : ι, Module.finrank K (V.map (LinearMap.proj j)) := by
        let e : Submodule.pi Set.univ (fun j => V.map (LinearMap.proj j)) ≃ₗ[K]
            (∀ j : ι, V.map (LinearMap.proj j)) :=
          { toFun := fun x j => ⟨x.1 j, x.2 j trivial⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => ⟨fun j => (f j).1, fun j _ => (f j).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]

/-- **Rubei's `Lemma 15` (`lemma15_rubei_shearer_product`):**
For `V ≤ (A × B × C) × (∀ j : Fin k, E j)` whose three pairwise projections onto `A × B`,
`B × C`, `A × C` each have dimension `≤ 2 * r` and whose `j`-th tail projection onto `E j` has
dimension `≤ q j`, we have `dim V ≤ 3 * r + ∑ j, q j`. -/
theorem lemma15_rubei_shearer_product {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    {k : Nat} {E : Fin k → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module K (E j)]
    [∀ j, FiniteDimensional K (E j)]
    (r : Nat) (q : Fin k → Nat)
    (V : Submodule K ((A × B × C) × (∀ j : Fin k, E j)))
    (h12 : Module.finrank K (V.map (((LinearMap.fst K A (B × C)).prod
        ((LinearMap.fst K B C).comp (LinearMap.snd K A (B × C)))).comp
        (LinearMap.fst K (A × B × C) _))) ≤ 2 * r)
    (h23 : Module.finrank K (V.map ((LinearMap.snd K A (B × C)).comp
        (LinearMap.fst K (A × B × C) _))) ≤ 2 * r)
    (h13 : Module.finrank K (V.map (((LinearMap.fst K A (B × C)).prod
        ((LinearMap.snd K B C).comp (LinearMap.snd K A (B × C)))).comp
        (LinearMap.fst K (A × B × C) _))) ≤ 2 * r)
    (hp : ∀ j : Fin k, Module.finrank K (V.map ((LinearMap.proj j).comp
        (LinearMap.snd K (A × B × C) _))) ≤ q j) :
    Module.finrank K V ≤ 3 * r + ∑ j : Fin k, q j := by
  let pHead : (A × B × C) × (∀ j : Fin k, E j) →ₗ[K] A × B × C :=
    LinearMap.fst K (A × B × C) _
  let pTail : (A × B × C) × (∀ j : Fin k, E j) →ₗ[K] (∀ j : Fin k, E j) :=
    LinearMap.snd K (A × B × C) _
  let VHead : Submodule K (A × B × C) := V.map pHead
  let VTail : Submodule K (∀ j : Fin k, E j) := V.map pTail
  have hhead_le : Module.finrank K VHead ≤ 3 * r := by
    have hsh := shearer_three_projections VHead
    dsimp only [VHead] at hsh ⊢
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp] at hsh
    dsimp only [pHead] at hsh ⊢
    omega
  have htail_le : Module.finrank K VTail ≤ ∑ j : Fin k, q j := by
    calc Module.finrank K VTail
        ≤ ∑ j : Fin k, Module.finrank K (VTail.map (LinearMap.proj j)) :=
          finrank_le_sum_proj VTail
      _ = ∑ j : Fin k, Module.finrank K (V.map ((LinearMap.proj j).comp pTail)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Submodule.map_comp]
      _ ≤ ∑ j : Fin k, q j := Finset.sum_le_sum fun j _ => hp j
  have hprod_le : Module.finrank K V ≤ Module.finrank K VHead + Module.finrank K VTail := by
    let K0 : Submodule K ((A × B × C) × (∀ j : Fin k, E j)) := V ⊓ LinearMap.ker pHead
    have hnr : Module.finrank K VHead + Module.finrank K K0 = Module.finrank K V := by
      have h := LinearMap.finrank_range_add_finrank_ker (pHead.comp V.subtype)
      have hr : LinearMap.range (pHead.comp V.subtype) = VHead := by
        ext x; simp [VHead, LinearMap.mem_range, Submodule.mem_map]
      have hk : Module.finrank K (LinearMap.ker (pHead.comp V.subtype)) = Module.finrank K K0 := by
        let ek : LinearMap.ker (pHead.comp V.subtype) ≃ₗ[K] K0 :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq ek
      rw [hr, hk] at h
      exact h
    have hK0_inj : Function.Injective (pTail.comp K0.subtype) := by
      intro ⟨⟨a1, t1⟩, _, h1⟩ ⟨⟨a2, t2⟩, _, h2⟩ hEq
      have ha1 : a1 = 0 := h1
      have ha2 : a2 = 0 := h2
      have ht : t1 = t2 := hEq
      apply Subtype.ext
      exact Prod.ext (ha1.trans ha2.symm) ht
    have hK0_le : Module.finrank K K0 ≤ Module.finrank K VTail := by
      have h := LinearMap.finrank_range_add_finrank_ker (pTail.comp K0.subtype)
      rw [LinearMap.ker_eq_bot.mpr hK0_inj, finrank_bot, add_zero] at h
      have hsub : LinearMap.range (pTail.comp K0.subtype) ≤ VTail := by
        rintro _ ⟨⟨x, hxV, _⟩, rfl⟩
        exact ⟨x, hxV, rfl⟩
      rw [← h]
      exact Submodule.finrank_mono hsub
    omega
  omega

end PNP.Rubei24InlineLowerRankCore
