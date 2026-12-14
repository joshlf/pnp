/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IQSArbitraryCharNonCommRankCore
import PNP.LandsbergExactMatMulRankCore
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Matrix Spaces, Rectangular Wong Sequences, Rank-Neutral Sets, and Lemma 7 (LQ17)

This module establishes the foundational linear-algebraic infrastructure for Yinan Li and
Youming Qiao, *"On rank-critical matrix spaces"*, *Differential Geometry and its Applications*
**55** (2017), `https://doi.org/10.1016/j.difgeo.2017.08.002`, `arXiv:1702.08665v2`:

1. **Matrix Spaces, Space Rank, Singularity, and Rank-Criticality (`Section 1`):**
   - Defines rectangular matrix spaces `RectMatSpace F m n`, space rank `spaceRank`, regular set
     `regSet`, singularity `IsSingular`, rank-criticality `IsRankCritical`, and the uniform
     field-cardinality predicate `HasCardGe F k` (handling both finite and infinite fields).
   - Proves standard rank ceilings (`rank_le_codim_add_image`, `rank_add_le`, `spaceRank_le_min`)
     and polynomial root-avoidance over `HasCardGe`.
2. **`GL(m, F) × GL(n, F)` Equivalence and Transpose Duality (`Section 2`):**
   - Defines the left action `matAct g h A = g * A * h⁻¹` on matrices and `spaceAct g h` on
     subspaces, equivalence `IsEquiv`, and transpose `spaceTranspose`, proving invariance of rank,
     regular sets, singularity, and rank-criticality.
   - Proves the double-annihilator identity `range (Aᵀ) = (ker A)ᗮ` with respect to `dotProduct`.
3. **Rectangular Wong Sequences, Shrunk Subspaces, `RNS`, and `RND` (`Section 3`):**
   - Formalizes shrunk subspaces (`IsShrunkSubspace`) and the universal rank bound (Section 2.1.1),
     plus inline proofs of rectangular Wong-sequence stabilization and shrunk-subspace optimality
     (Ivanyos–Karpinski–Qiao–Santha 2015, `https://doi.org/10.1016/j.jcss.2015.04.006`,
     Proposition 7 and Lemma 9).
   - Defines pair Wong sequences `wongDom` and `wongImg`, bridges `wongDom` to
     `PNP.IQSArbitraryCharNonCommRankCore.wongSeq`, proves exact stabilization at index `A.rank`
     (hence equivalence of `k ≤ rk(A)`, `k ≤ min m n`, `k ≤ m`, and `∀ k : ℕ`), and defines
     the rank-neutral set `RNS` and Draisma's rank-neutral directions `RND` together with
     `GL(m, F) × GL(n, F)` equivariance and transpose duality for `RND`.
4. **Inline Proof of Lemma 7 and Sharp `GF(2)` Counterexample (`Section 4`):**
   - Proves **Lemma 7** inline without Kronecker canonical form or external black boxes:
     sufficiency holds over every field `F`, and necessity holds via formal polynomial vectors
     `v(X) = ∑ (-1)^j X^j v_j` and top-coefficient cancellation under the sharp field-size bound
     `|F| ≥ rk(A) + 1` (immediately implying `|F| ≥ rk(A) + 2` and the paper's `|F| > min(m, n)`).
   - Derives the 2-dimensional shrunk-subspace rank formula (Atkinson–Stephens 1978) and constructs
     an explicit `3 × 3` counterexample over `ZMod 2` showing that Lemma 7, `𝒜 ⊆ RNS(𝒜)`, and
     `𝒜 ⊆ RND(𝒜)` all fail when `|F| = 2 ≤ rk(𝒜)`.
-/

set_option autoImplicit false

namespace PNP.LQ17MatrixSpaceWongCore

open scoped BigOperators Matrix
open PNP.IQSArbitraryCharNonCommRankCore PNP.LandsbergExactMatMulRankCore

/-! ## Section 1: Matrix Spaces, Space Rank, Rank-Criticality, and Field Cardinality -/

/-- A rectangular matrix space `𝒜 ≤ M(m × n, F)` is an `F`-linear subspace of `m × n` matrices. -/
abbrev RectMatSpace (F : Type*) [Semiring F] (m n : ℕ) : Type _ :=
  Submodule F (Matrix (Fin m) (Fin n) F)

/-- Cardinality lower bound `|F| ≥ k`, uniform across finite and infinite fields `F`:
there exists a finite subset `S ⊆ F` of cardinality `k`. -/
def HasCardGe (F : Type*) (k : ℕ) : Prop :=
  ∃ S : Finset F, S.card = k

/-- Monotonicity of `HasCardGe` in the lower bound `k`. -/
theorem HasCardGe.mono {F : Type*} {k₁ k₂ : ℕ} (h : HasCardGe F k₂) (hle : k₁ ≤ k₂) :
    HasCardGe F k₁ := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (hS ▸ hle)
  exact ⟨T, hT⟩

/-- Every infinite type satisfies `HasCardGe F k` for every `k : ℕ`. -/
theorem hasCardGe_of_infinite (F : Type*) [Infinite F] (k : ℕ) : HasCardGe F k := by
  let f : ℕ ↪ F := Infinite.natEmbedding F
  refine ⟨(Finset.range k).map f, ?_⟩
  simp

/-- For a finite type `F`, `HasCardGe F k` is equivalent to `k ≤ Fintype.card F`. -/
theorem hasCardGe_iff_fintype_card (F : Type*) [Fintype F] (k : ℕ) :
    HasCardGe F k ↔ k ≤ Fintype.card F := by
  constructor
  · rintro ⟨S, rfl⟩
    exact S.card_le_univ
  · intro hle
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (by simpa)
    exact ⟨S, hS⟩

/-- Every field satisfies `HasCardGe F 2` (since `0 ≠ 1`). -/
theorem hasCardGe_two (F : Type*) [Field F] : HasCardGe F 2 := by
  classical
  refine ⟨{0, 1}, ?_⟩
  rw [Finset.card_pair zero_ne_one]

/-- Polynomial root avoidance: if `p : Polynomial F` is nonzero and `HasCardGe F (p.natDegree + 1)`,
there exists `a : F` with `p.eval a ≠ 0`. -/
theorem exists_eval_ne_zero_of_hasCardGe {F : Type*} [Field F]
    {p : Polynomial F} (hp : p ≠ 0) (hcard : HasCardGe F (p.natDegree + 1)) :
    ∃ a : F, p.eval a ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := hcard
  by_contra hall
  push Not at hall
  have hsub : S ⊆ p.roots.toFinset := by
    intro a _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact hall a
  have hle : S.card ≤ p.natDegree := by
    calc S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
      _ ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Every matrix `A : Matrix (Fin m) (Fin n) F` has rank at most `m`. -/
theorem matrix_rank_le_rows {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank ≤ m := by
  have hle := Submodule.finrank_le (LinearMap.range A.mulVecLin)
  rwa [Module.finrank_pi, Fintype.card_fin] at hle

/-- Every matrix `A : Matrix (Fin m) (Fin n) F` has rank at most `n`. -/
theorem matrix_rank_le_cols {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank ≤ n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h
  have hr : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  omega

/-- Every matrix `A : Matrix (Fin m) (Fin n) F` has rank at most `min m n`. -/
theorem matrix_rank_le_min {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank ≤ min m n :=
  le_min (matrix_rank_le_rows A) (matrix_rank_le_cols A)

/-- Subadditivity of matrix rank: `(A + B).rank ≤ A.rank + B.rank`. -/
theorem matrix_rank_add_le {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 : (A + B).rank ≤
      Module.finrank F (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
        Submodule F (Fin m → F)) :=
    Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hrA : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  have hrB : B.rank = Module.finrank F (LinearMap.range B.mulVecLin) := rfl
  omega

/-- Scalar multiplication by a nonzero scalar preserves matrix rank. -/
theorem matrix_rank_smul_of_ne_zero {F : Type*} [Field F] {m n : ℕ}
    {c : F} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin n) F) :
    (c • A).rank = A.rank := by
  have hrange : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨c • x, ?_⟩
      simp
    · rintro ⟨x, rfl⟩
      refine ⟨c⁻¹ • x, ?_⟩
      simp [smul_smul, inv_mul_cancel₀ hc]
  exact congrArg (fun S : Submodule F (Fin m → F) => Module.finrank F S) hrange

/-- Scaling by any scalar does not increase matrix rank. -/
theorem matrix_rank_smul_le {F : Type*} [Field F] {m n : ℕ}
    (c : F) (A : Matrix (Fin m) (Fin n) F) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul]
    have h0 : LinearMap.range (0 : Matrix (Fin m) (Fin n) F).mulVecLin = ⊥ := by
      ext y; simp
    change Module.finrank F (LinearMap.range (0 : Matrix (Fin m) (Fin n) F).mulVecLin) ≤ A.rank
    rw [h0, finrank_bot]
    exact Nat.zero_le _
  · rw [matrix_rank_smul_of_ne_zero hc]

/-- Rank of a rank-one outer product `Matrix.vecMulVec u v` is at most `1`. -/
theorem matrix_rank_vecMulVec_le_one {F : Type*} [Field F] {m n : ℕ}
    (u : Fin m → F) (v : Fin n → F) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  have hsub : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span F {u} := by
    rintro y ⟨x, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVec x = (dotProduct v x) • u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVecLin_apply, hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine (Submodule.finrank_mono hsub).trans ?_
  by_cases hu : u = 0
  · subst hu
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hu]

/-- **Universal Compression Rank Bound (`rank_le_codim_add_image`):**
If `A(V) ≤ U` for subspaces `V ≤ F^n` and `U ≤ F^m`, then `A.rank + dim V ≤ n + dim U`. -/
theorem rank_le_codim_add_image {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (V : Submodule F (Fin n → F)) (U : Submodule F (Fin m → F))
    (hmap : Submodule.map A.mulVecLin V ≤ U) :
    A.rank + Module.finrank F V ≤ n + Module.finrank F U := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  have hVW : Module.finrank F V + Module.finrank F W = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  have hrange : LinearMap.range A.mulVecLin ≤ U ⊔ Submodule.map A.mulVecLin W := by
    rintro y ⟨x, rfl⟩
    have hx : x ∈ V ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (hmap ⟨v, hv, rfl⟩) ⟨w, hw, rfl⟩
  have h1 : A.rank ≤ Module.finrank F (U ⊔ Submodule.map A.mulVecLin W : Submodule F (Fin m → F)) :=
    Submodule.finrank_mono hrange
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.map A.mulVecLin W)
  have h3 : Module.finrank F (Submodule.map A.mulVecLin W) ≤ Module.finrank F W := by
    have hcomp := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin.comp W.subtype)
    have hr : LinearMap.range (A.mulVecLin.comp W.subtype) = Submodule.map A.mulVecLin W := by
      ext y; simp [Submodule.mem_map]
    rw [hr] at hcomp
    omega
  omega

/-- The rank of a matrix space `𝒜 ≤ M(m × n, F)`: `rk(𝒜) = max { rk(A) : A ∈ 𝒜 }`. -/
noncomputable def spaceRank {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : ℕ :=
  sSup { r : ℕ | ∃ A ∈ 𝒜, A.rank = r }

private theorem spaceRank_set_nonempty {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    { r : ℕ | ∃ A ∈ 𝒜, A.rank = r }.Nonempty :=
  ⟨0, 0, 𝒜.zero_mem, by simp [Matrix.rank]⟩

private theorem spaceRank_set_bddAbove {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    BddAbove { r : ℕ | ∃ A ∈ 𝒜, A.rank = r } :=
  ⟨min m n, by rintro r ⟨A, -, rfl⟩; exact matrix_rank_le_min A⟩

/-- Every matrix space attains its rank at some matrix `A ∈ 𝒜`. -/
theorem exists_mem_rank_eq_spaceRank {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    ∃ A ∈ 𝒜, A.rank = spaceRank 𝒜 :=
  Nat.sSup_mem (spaceRank_set_nonempty 𝒜) (spaceRank_set_bddAbove 𝒜)

/-- Every matrix `A ∈ 𝒜` satisfies `A.rank ≤ spaceRank 𝒜`. -/
theorem rank_le_spaceRank {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {A : Matrix (Fin m) (Fin n) F} (hA : A ∈ 𝒜) :
    A.rank ≤ spaceRank 𝒜 :=
  le_csSup (spaceRank_set_bddAbove 𝒜) ⟨A, hA, rfl⟩

/-- `spaceRank 𝒜 ≤ r` if and only if every matrix `A ∈ 𝒜` has rank at most `r`. -/
theorem spaceRank_le_iff {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {r : ℕ} :
    spaceRank 𝒜 ≤ r ↔ ∀ A ∈ 𝒜, A.rank ≤ r := by
  constructor
  · intro hle A hA
    exact (rank_le_spaceRank hA).trans hle
  · intro hall
    obtain ⟨A, hA, hr⟩ := exists_mem_rank_eq_spaceRank 𝒜
    rw [← hr]
    exact hall A hA

/-- `spaceRank 𝒜 ≤ min m n`. -/
theorem spaceRank_le_min {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    spaceRank 𝒜 ≤ min m n :=
  spaceRank_le_iff.mpr fun A _ => matrix_rank_le_min A

/-- Monotonicity of `spaceRank` with respect to subspace inclusion. -/
theorem spaceRank_mono {F : Type*} [Field F] {m n : ℕ}
    {𝒜 ℬ : RectMatSpace F m n} (h : 𝒜 ≤ ℬ) :
    spaceRank 𝒜 ≤ spaceRank ℬ :=
  spaceRank_le_iff.mpr fun _ hA => rank_le_spaceRank (h hA)

/-- The zero matrix space has rank `0`. -/
@[simp]
theorem spaceRank_bot {F : Type*} [Field F] (m n : ℕ) :
    spaceRank (⊥ : RectMatSpace F m n) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [spaceRank_le_iff]
  intro A hA
  rw [Submodule.mem_bot] at hA
  subst hA
  simp [Matrix.rank]

/-- The full matrix space `M(m × n, F)` has rank `min m n`. -/
@[simp]
theorem spaceRank_top {F : Type*} [Field F] (m n : ℕ) :
    spaceRank (⊤ : RectMatSpace F m n) = min m n := by
  apply le_antisymm (spaceRank_le_min _)
  let r := min m n
  let D : Matrix (Fin m) (Fin n) F := Matrix.of fun i j =>
    if i.val = j.val ∧ i.val < r then (1 : F) else 0
  have hle : r ≤ D.rank := by
    let rowIdx : Fin r → Fin m := fun k => ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left m n)⟩
    let colIdx : Fin r → Fin n := fun k => ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right m n)⟩
    apply rank_ge_of_invertible_submatrix rowIdx colIdx
    have hsub : D.submatrix rowIdx colIdx = (1 : Matrix (Fin r) (Fin r) F) := by
      ext i j
      simp only [D, rowIdx, colIdx, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp [i.isLt]
      · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  exact hle.trans (rank_le_spaceRank (𝒜 := (⊤ : RectMatSpace F m n)) trivial)

/-- The set of regular (maximal-rank) matrices in `𝒜`: `𝒜_reg = { A ∈ 𝒜 : rk(A) = rk(𝒜) }`. -/
def regSet {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    Set (Matrix (Fin m) (Fin n) F) :=
  { A | A ∈ 𝒜 ∧ A.rank = spaceRank 𝒜 }

/-- `regSet 𝒜` is always nonempty. -/
theorem regSet_nonempty {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    (regSet 𝒜).Nonempty :=
  exists_mem_rank_eq_spaceRank 𝒜

/-- A matrix space `𝒜 ≤ M(m × n, F)` is singular if `rk(𝒜) < min(m, n)`. -/
def IsSingular {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  spaceRank 𝒜 < min m n

/-- A matrix space `𝒜 ≤ M(m × n, F)` is rank-critical if every strictly larger matrix space `ℬ > 𝒜`
has strictly larger rank `rk(ℬ) > rk(𝒜)`. -/
def IsRankCritical {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : Prop :=
  ∀ ℬ : RectMatSpace F m n, 𝒜 < ℬ → spaceRank 𝒜 < spaceRank ℬ

/-- Pointwise characterization of rank-criticality: adding any matrix `B ∉ 𝒜` strictly increases
the rank of `𝒜 ⊔ span {B}`. -/
theorem isRankCritical_iff_forall_not_mem {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    IsRankCritical 𝒜 ↔
      ∀ B : Matrix (Fin m) (Fin n) F, B ∉ 𝒜 →
        spaceRank 𝒜 < spaceRank (𝒜 ⊔ Submodule.span F {B}) := by
  constructor
  · intro hrc B hB
    apply hrc
    refine lt_of_le_of_ne le_sup_left fun heq => hB ?_
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  · intro hall ℬ hlt
    have hnot : ¬ (ℬ ≤ 𝒜) := not_le_of_gt hlt
    obtain ⟨B, hBℬ, hB𝒜⟩ := SetLike.not_le_iff_exists.mp hnot
    have hsub : 𝒜 ⊔ Submodule.span F {B} ≤ ℬ :=
      sup_le hlt.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hBℬ))
    exact lt_of_lt_of_le (hall B hB𝒜) (spaceRank_mono hsub)

/-- The full matrix space `⊤` is vacuously rank-critical. -/
theorem isRankCritical_top {F : Type*} [Field F] (m n : ℕ) :
    IsRankCritical (⊤ : RectMatSpace F m n) :=
  fun _ hlt => absurd hlt (not_lt_of_ge le_top)

/-- The zero matrix space `⊥ ≤ M(m × n, F)` is always rank-critical. -/
theorem isRankCritical_bot {F : Type*} [Field F] (m n : ℕ) :
    IsRankCritical (⊥ : RectMatSpace F m n) := by
  rw [isRankCritical_iff_forall_not_mem]
  intro B hB
  rw [spaceRank_bot]
  have hBne : B ≠ 0 := fun h => hB (by simp [h])
  have hpos : 0 < B.rank := by
    by_contra h0
    have hrank0 : B.rank = 0 := by omega
    have hrange0 : LinearMap.range B.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank0
    apply hBne
    ext i j
    have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hrange0, Submodule.mem_bot] at hmem
    have hi := congrFun hmem i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
  exact lt_of_lt_of_le hpos (rank_le_spaceRank (Submodule.mem_sup_right (Submodule.subset_span rfl)))

/-- Every rank-critical matrix space is either the full space `⊤` or singular. -/
theorem isRankCritical_top_or_singular {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hrc : IsRankCritical 𝒜) :
    𝒜 = ⊤ ∨ IsSingular 𝒜 := by
  by_cases htop : 𝒜 = ⊤
  · exact Or.inl htop
  · right
    have hlt : 𝒜 < ⊤ := lt_top_iff_ne_top.mpr htop
    have hrank := hrc ⊤ hlt
    rwa [spaceRank_top] at hrank

/-! ## Section 2: `GL(m, F) × GL(n, F)` Equivalence and Transpose Duality -/

/-- Left action of `(g, h) ∈ GL(m, F) × GL(n, F)` on `A ∈ M(m × n, F)` by `g * A * h⁻¹`. -/
def matAct {F : Type*} [CommRing F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  g.val * A * h.inv

/-- `matAct 1 1` is the identity on `M(m × n, F)`. -/
@[simp]
theorem matAct_one {F : Type*} [CommRing F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matAct (1 : GL (Fin m) F) (1 : GL (Fin n) F) A = A := by
  simp [matAct]

/-- Multiplicativity of the left action `matAct`. -/
theorem matAct_mul {F : Type*} [CommRing F] {m n : ℕ}
    (g₁ g₂ : GL (Fin m) F) (h₁ h₂ : GL (Fin n) F) (A : Matrix (Fin m) (Fin n) F) :
    matAct (g₁ * g₂) (h₁ * h₂) A = matAct g₁ h₁ (matAct g₂ h₂ A) := by
  simp [matAct, Matrix.mul_assoc]

/-- The `F`-linear equivalence `A ↦ g * A * h⁻¹` on `M(m × n, F)`. -/
def matActEquiv {F : Type*} [CommRing F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) :
    Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun := matAct g h
  invFun := matAct g⁻¹ h⁻¹
  left_inv A := by rw [← matAct_mul, inv_mul_cancel, inv_mul_cancel, matAct_one]
  right_inv A := by rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]
  map_add' A B := by simp [matAct, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [matAct, Matrix.mul_smul, Matrix.smul_mul]

/-- The `F`-linear equivalence `v ↦ g *ᵥ v` on `F^m` induced by `g ∈ GL(m, F)`. -/
def vecActEquiv {F : Type*} [CommRing F] {m : ℕ} (g : GL (Fin m) F) :
    (Fin m → F) ≃ₗ[F] (Fin m → F) where
  toFun := g.val.mulVecLin
  invFun := g.inv.mulVecLin
  left_inv v := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
  right_inv v := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec]
  map_add' := map_add _
  map_smul' := map_smul _

/-- Image of a matrix space `𝒜` under `(g, h) ∈ GL(m, F) × GL(n, F)`. -/
def spaceAct {F : Type*} [CommRing F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) : RectMatSpace F m n :=
  𝒜.map (matActEquiv g h).toLinearMap

/-- Membership characterization for `spaceAct g h 𝒜`. -/
theorem mem_spaceAct_iff {F : Type*} [CommRing F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n)
    (B : Matrix (Fin m) (Fin n) F) :
    B ∈ spaceAct g h 𝒜 ↔ matAct g⁻¹ h⁻¹ B ∈ 𝒜 := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    change matAct g⁻¹ h⁻¹ (matAct g h A) ∈ 𝒜
    rw [← matAct_mul, inv_mul_cancel, inv_mul_cancel, matAct_one]
    exact hA
  · intro hB
    refine ⟨matAct g⁻¹ h⁻¹ B, hB, ?_⟩
    change matAct g h (matAct g⁻¹ h⁻¹ B) = B
    rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]

/-- `spaceAct 1 1 𝒜 = 𝒜`. -/
@[simp]
theorem spaceAct_one {F : Type*} [CommRing F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    spaceAct (1 : GL (Fin m) F) (1 : GL (Fin n) F) 𝒜 = 𝒜 := by
  ext B; simp [mem_spaceAct_iff]

/-- Multiplicativity of `spaceAct`. -/
theorem spaceAct_mul {F : Type*} [CommRing F] {m n : ℕ}
    (g₁ g₂ : GL (Fin m) F) (h₁ h₂ : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    spaceAct (g₁ * g₂) (h₁ * h₂) 𝒜 = spaceAct g₁ h₁ (spaceAct g₂ h₂ 𝒜) := by
  ext B
  simp only [mem_spaceAct_iff, mul_inv_rev, matAct_mul]

/-- Two matrix spaces `𝒜, ℬ ≤ M(m × n, F)` are equivalent if they lie in the same
`GL(m, F) × GL(n, F)` orbit. -/
def IsEquiv {F : Type*} [CommRing F] {m n : ℕ} (𝒜 ℬ : RectMatSpace F m n) : Prop :=
  ∃ (g : GL (Fin m) F) (h : GL (Fin n) F), spaceAct g h 𝒜 = ℬ

/-- Reflexivity of matrix-space equivalence. -/
theorem IsEquiv.refl {F : Type*} [CommRing F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    IsEquiv 𝒜 𝒜 :=
  ⟨1, 1, spaceAct_one 𝒜⟩

/-- Symmetry of matrix-space equivalence. -/
theorem IsEquiv.symm {F : Type*} [CommRing F] {m n : ℕ} {𝒜 ℬ : RectMatSpace F m n}
    (h : IsEquiv 𝒜 ℬ) : IsEquiv ℬ 𝒜 := by
  obtain ⟨g, k, rfl⟩ := h
  exact ⟨g⁻¹, k⁻¹, by rw [← spaceAct_mul, inv_mul_cancel, inv_mul_cancel, spaceAct_one]⟩

/-- Transitivity of matrix-space equivalence. -/
theorem IsEquiv.trans {F : Type*} [CommRing F] {m n : ℕ} {𝒜 ℬ 𝒞 : RectMatSpace F m n}
    (h₁ : IsEquiv 𝒜 ℬ) (h₂ : IsEquiv ℬ 𝒞) : IsEquiv 𝒜 𝒞 := by
  obtain ⟨g₁, k₁, rfl⟩ := h₁
  obtain ⟨g₂, k₂, rfl⟩ := h₂
  exact ⟨g₂ * g₁, k₂ * k₁, spaceAct_mul g₂ g₁ k₂ k₁ 𝒜⟩

/-- Kernel transformation under `matAct g h`: `ker(g A h⁻¹) = h(ker A)`. -/
theorem ker_matAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A : Matrix (Fin m) (Fin n) F) :
    LinearMap.ker (matAct g h A).mulVecLin =
      (LinearMap.ker A.mulVecLin).map h.val.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_map, Matrix.mulVecLin_apply, matAct]
  constructor
  · intro hx
    refine ⟨h.inv.mulVec x, ?_, ?_⟩
    · have hmul : (g.val * A * h.inv).mulVec x = g.val.mulVec (A.mulVec (h.inv.mulVec x)) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmul] at hx
      have hinv := congrArg g.inv.mulVec hx
      simpa [Matrix.mulVec_mulVec, g.inv_val, Matrix.mulVec_zero] using hinv
    · rw [Matrix.mulVec_mulVec, h.val_inv, Matrix.one_mulVec]
  · rintro ⟨v, hv, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h.inv_val, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- Image transformation under `matAct g h`: `im(g A h⁻¹) = g(im A)`. -/
theorem range_matAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A : Matrix (Fin m) (Fin n) F) :
    LinearMap.range (matAct g h A).mulVecLin =
      (LinearMap.range A.mulVecLin).map g.val.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply, matAct]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨A.mulVec (h.inv.mulVec x), ⟨h.inv.mulVec x, rfl⟩, ?_⟩
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨h.val.mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h.inv_val, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]

/-- `matAct g h` preserves matrix rank. -/
@[simp]
theorem rank_matAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A : Matrix (Fin m) (Fin n) F) :
    (matAct g h A).rank = A.rank := by
  unfold Matrix.rank
  rw [range_matAct]
  exact LinearEquiv.finrank_map_eq (vecActEquiv g) _

/-- `spaceAct g h` preserves `spaceRank`. -/
@[simp]
theorem spaceRank_spaceAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    spaceRank (spaceAct g h 𝒜) = spaceRank 𝒜 := by
  apply le_antisymm
  · rw [spaceRank_le_iff]
    rintro _ ⟨A, hA, rfl⟩
    change (matAct g h A).rank ≤ spaceRank 𝒜
    rw [rank_matAct]
    exact rank_le_spaceRank hA
  · rw [spaceRank_le_iff]
    intro A hA
    have hmem : matAct g h A ∈ spaceAct g h 𝒜 := ⟨A, hA, rfl⟩
    have hr := rank_le_spaceRank hmem
    rwa [rank_matAct] at hr

/-- `regSet (spaceAct g h 𝒜) = matAct g h '' regSet 𝒜`. -/
theorem regSet_spaceAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    regSet (spaceAct g h 𝒜) = matAct g h '' regSet 𝒜 := by
  ext B
  constructor
  · rintro ⟨hB, hr⟩
    rw [mem_spaceAct_iff] at hB
    rw [spaceRank_spaceAct] at hr
    refine ⟨matAct g⁻¹ h⁻¹ B, ⟨hB, ?_⟩, ?_⟩
    · rw [rank_matAct]; exact hr
    · rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]
  · rintro ⟨A, ⟨hA, hr⟩, rfl⟩
    refine ⟨⟨A, hA, rfl⟩, ?_⟩
    rw [rank_matAct, spaceRank_spaceAct, hr]

/-- `spaceAct g h` preserves singularity. -/
theorem isSingular_spaceAct_iff {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    IsSingular (spaceAct g h 𝒜) ↔ IsSingular 𝒜 := by
  simp [IsSingular]

/-- `spaceAct g h` preserves rank-criticality. -/
theorem isRankCritical_spaceAct_iff {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    IsRankCritical (spaceAct g h 𝒜) ↔ IsRankCritical 𝒜 := by
  constructor
  · intro hrc ℬ hlt
    have hlt' : spaceAct g h 𝒜 < spaceAct g h ℬ := by
      refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq => hlt.ne ?_
      calc 𝒜 = spaceAct g⁻¹ h⁻¹ (spaceAct g h 𝒜) := by
              rw [← spaceAct_mul, inv_mul_cancel, inv_mul_cancel, spaceAct_one]
        _ = spaceAct g⁻¹ h⁻¹ (spaceAct g h ℬ) := by rw [heq]
        _ = ℬ := by rw [← spaceAct_mul, inv_mul_cancel, inv_mul_cancel, spaceAct_one]
    have h := hrc (spaceAct g h ℬ) hlt'
    simpa [spaceRank_spaceAct] using h
  · intro hrc ℬ hlt
    have hlt' : 𝒜 < spaceAct g⁻¹ h⁻¹ ℬ := by
      refine lt_of_le_of_ne ?_ fun heq => hlt.ne ?_
      · have hm := Submodule.map_mono (f := (matActEquiv g⁻¹ h⁻¹).toLinearMap) hlt.le
        change spaceAct g⁻¹ h⁻¹ (spaceAct g h 𝒜) ≤ spaceAct g⁻¹ h⁻¹ ℬ at hm
        rwa [← spaceAct_mul, inv_mul_cancel, inv_mul_cancel, spaceAct_one] at hm
      · calc spaceAct g h 𝒜 = spaceAct g h (spaceAct g⁻¹ h⁻¹ ℬ) := by rw [heq]
          _ = ℬ := by rw [← spaceAct_mul, mul_inv_cancel, mul_inv_cancel, spaceAct_one]
    have h := hrc (spaceAct g⁻¹ h⁻¹ ℬ) hlt'
    simpa [spaceRank_spaceAct] using h

/-- Linear equivalence `A ↦ Aᵀ` between `M(m × n, F)` and `M(n × m, F)`. -/
def transposeEquiv (F : Type*) [CommRing F] (m n : ℕ) :
    Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin m) F where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transpose of a matrix space `𝒜 ≤ M(m × n, F)` as a subspace of `M(n × m, F)`. -/
def spaceTranspose {F : Type*} [CommRing F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    RectMatSpace F n m :=
  𝒜.map (transposeEquiv F m n).toLinearMap

/-- Membership in `spaceTranspose 𝒜`. -/
@[simp]
theorem mem_spaceTranspose_iff {F : Type*} [CommRing F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (B : Matrix (Fin n) (Fin m) F) :
    B ∈ spaceTranspose 𝒜 ↔ Bᵀ ∈ 𝒜 := by
  constructor
  · rintro ⟨A, hA, rfl⟩; exact hA
  · intro hB; exact ⟨Bᵀ, hB, rfl⟩

/-- Double transpose is the identity on matrix spaces. -/
@[simp]
theorem spaceTranspose_transpose {F : Type*} [CommRing F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    spaceTranspose (spaceTranspose 𝒜) = 𝒜 := by
  ext A; simp

/-- Transpose preserves `spaceRank`. -/
@[simp]
theorem spaceRank_spaceTranspose {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    spaceRank (spaceTranspose 𝒜) = spaceRank 𝒜 := by
  apply le_antisymm
  · rw [spaceRank_le_iff]
    intro B hB
    rw [← Matrix.rank_transpose]
    exact rank_le_spaceRank ((mem_spaceTranspose_iff 𝒜 B).mp hB)
  · rw [spaceRank_le_iff]
    intro A hA
    have hmem : Aᵀ ∈ spaceTranspose 𝒜 := (mem_spaceTranspose_iff 𝒜 Aᵀ).mpr hA
    simpa [Matrix.rank_transpose] using rank_le_spaceRank hmem

/-- `regSet (spaceTranspose 𝒜) = Matrix.transpose '' regSet 𝒜`. -/
theorem regSet_spaceTranspose {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    regSet (spaceTranspose 𝒜) = Matrix.transpose '' regSet 𝒜 := by
  ext B
  constructor
  · rintro ⟨hB, hr⟩
    refine ⟨Bᵀ, ⟨(mem_spaceTranspose_iff 𝒜 B).mp hB, ?_⟩, rfl⟩
    rw [Matrix.rank_transpose, hr, spaceRank_spaceTranspose]
  · rintro ⟨A, ⟨hA, hr⟩, rfl⟩
    refine ⟨(mem_spaceTranspose_iff 𝒜 Aᵀ).mpr hA, ?_⟩
    rw [Matrix.rank_transpose, hr, spaceRank_spaceTranspose]

/-- Transpose preserves singularity. -/
theorem isSingular_spaceTranspose_iff {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    IsSingular (spaceTranspose 𝒜) ↔ IsSingular 𝒜 := by
  simp [IsSingular, min_comm]

/-- Transpose preserves rank-criticality. -/
theorem isRankCritical_spaceTranspose_iff {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) :
    IsRankCritical (spaceTranspose 𝒜) ↔ IsRankCritical 𝒜 := by
  constructor
  · intro hrc ℬ hlt
    have hlt' : spaceTranspose 𝒜 < spaceTranspose ℬ := by
      refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq => hlt.ne ?_
      have := congrArg spaceTranspose heq
      simpa using this
    have h := hrc (spaceTranspose ℬ) hlt'
    simpa using h
  · intro hrc ℬ hlt
    have hlt' : 𝒜 < spaceTranspose ℬ := by
      refine lt_of_le_of_ne ?_ fun heq => hlt.ne ?_
      · have hm := Submodule.map_mono (f := (transposeEquiv F n m).toLinearMap) hlt.le
        change spaceTranspose (spaceTranspose 𝒜) ≤ spaceTranspose ℬ at hm
        rwa [spaceTranspose_transpose] at hm
      · have := congrArg spaceTranspose heq
        simpa using this
    have h := hrc (spaceTranspose ℬ) hlt'
    simpa using h

/-- Transpose of an invertible matrix in `GL(m, F)`. -/
def glTranspose {F : Type*} [CommRing F] {m : ℕ} (g : GL (Fin m) F) : GL (Fin m) F where
  val := g.valᵀ
  inv := g.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]

/-- Transpose intertwines `matAct g h` with `matAct (glTranspose h⁻¹) (glTranspose g⁻¹)`. -/
theorem matAct_transpose {F : Type*} [CommRing F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A : Matrix (Fin m) (Fin n) F) :
    (matAct g h A)ᵀ = matAct (glTranspose h⁻¹) (glTranspose g⁻¹) Aᵀ := by
  simp [matAct, glTranspose, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Transpose preserves matrix-space equivalence. -/
theorem isEquiv_spaceTranspose_iff {F : Type*} [CommRing F] {m n : ℕ}
    {𝒜 ℬ : RectMatSpace F m n} :
    IsEquiv (spaceTranspose 𝒜) (spaceTranspose ℬ) ↔ IsEquiv 𝒜 ℬ := by
  constructor
  · rintro ⟨g, h, hEq⟩
    refine ⟨glTranspose h⁻¹, glTranspose g⁻¹, ?_⟩
    ext B
    have hmem := SetLike.ext_iff.mp hEq Bᵀ
    rw [mem_spaceAct_iff, mem_spaceTranspose_iff, mem_spaceTranspose_iff] at hmem
    rw [mem_spaceAct_iff]
    have hact : (matAct g⁻¹ h⁻¹ Bᵀ)ᵀ = matAct (glTranspose h⁻¹)⁻¹ (glTranspose g⁻¹)⁻¹ B := by
      rw [matAct_transpose]
      simp [glTranspose, matAct]
    rw [← hact]
    exact hmem
  · rintro ⟨g, h, hEq⟩
    refine ⟨glTranspose h⁻¹, glTranspose g⁻¹, ?_⟩
    ext B
    have hmem := SetLike.ext_iff.mp hEq Bᵀ
    rw [mem_spaceAct_iff] at hmem
    rw [mem_spaceAct_iff, mem_spaceTranspose_iff, mem_spaceTranspose_iff]
    have hact : (matAct (glTranspose h⁻¹)⁻¹ (glTranspose g⁻¹)⁻¹ B)ᵀ = matAct g⁻¹ h⁻¹ Bᵀ := by
      rw [matAct_transpose]
      simp [glTranspose, matAct]
    rw [hact]
    exact hmem

/-- Orthogonal complement of a subspace `V ≤ F^n` under the standard `dotProduct` pairing. -/
def dotOrth {F : Type*} [Field F] {n : ℕ} (V : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := { w | ∀ v ∈ V, dotProduct w v = 0 }
  add_mem' hw₁ hw₂ v hv := by rw [add_dotProduct, hw₁ v hv, hw₂ v hv, add_zero]
  zero_mem' v _ := by rw [zero_dotProduct]
  smul_mem' c w hw v hv := by rw [smul_dotProduct, hw v hv, smul_zero]

/-- Membership characterization for `dotOrth V`. -/
@[simp]
theorem mem_dotOrth_iff {F : Type*} [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (w : Fin n → F) :
    w ∈ dotOrth V ↔ ∀ v ∈ V, dotProduct w v = 0 :=
  Iff.rfl

/-- Dimension identity `finrank V + finrank (dotOrth V) = n`. -/
theorem finrank_add_finrank_dotOrth {F : Type*} [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) :
    Module.finrank F V + Module.finrank F (dotOrth V) = n := by
  let ev : (Fin n → F) →ₗ[F] (V →ₗ[F] F) :=
    { toFun := fun w =>
        { toFun := fun v => dotProduct w v.1
          map_add' := fun u v => dotProduct_add w u.1 v.1
          map_smul' := fun c v => by simp [dotProduct_smul] }
      map_add' := fun w₁ w₂ => by ext v; exact add_dotProduct w₁ w₂ v.1
      map_smul' := fun c w => by ext v; simp [smul_dotProduct] }
  have hker : LinearMap.ker ev = dotOrth V := by
    ext w
    simp only [LinearMap.mem_ker, mem_dotOrth_iff, ev]
    constructor
    · intro h v hv
      exact congrArg (fun f => f ⟨v, hv⟩) h
    · intro h
      ext ⟨v, hv⟩
      exact h v hv
  have hsurj : Function.Surjective ev := by
    intro φ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let projV : (Fin n → F) →ₗ[F] V :=
      Submodule.projectionOnto V W hW
    let ψ : (Fin n → F) →ₗ[F] F := φ.comp projV
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext ⟨v, hv⟩
    have hv_eq : v = ∑ i : Fin n, v i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : dotProduct (fun i => ψ (Pi.single i 1)) v = ψ v := by
      conv_rhs => rw [hv_eq]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : projV v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hW ⟨v, hv⟩
    simpa [ev, ψ, h2] using h1
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    Module.finrank_pi, Fintype.card_fin] at hrn
  have hdual : Module.finrank F (V →ₗ[F] F) = Module.finrank F V := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  omega

/-- `dotOrth V = ⊥ ↔ V = ⊤`. -/
theorem dotOrth_eq_bot_iff {F : Type*} [Field F] {n : ℕ} (V : Submodule F (Fin n → F)) :
    dotOrth V = ⊥ ↔ V = ⊤ := by
  have hdim := finrank_add_finrank_dotOrth V
  constructor
  · intro h
    rw [h, finrank_bot, add_zero] at hdim
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hdim
  · intro h
    subst h
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim
    exact Submodule.finrank_eq_zero.mp (by omega)

/-- Double-annihilator identity: `dotOrth (dotOrth V) = V`. -/
theorem dotOrth_dotOrth {F : Type*} [Field F] {n : ℕ} (V : Submodule F (Fin n → F)) :
    dotOrth (dotOrth V) = V := by
  have hle : V ≤ dotOrth (dotOrth V) := by
    intro v hv w hw
    rw [dotProduct_comm]
    exact hw v hv
  have h1 := finrank_add_finrank_dotOrth V
  have h2 := finrank_add_finrank_dotOrth (dotOrth V)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Adjoint identity for `dotProduct` and matrix transpose: `(Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v)`. -/
theorem dotProduct_transpose_mulVec {F : Type*} [CommRing F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (u : Fin m → F) (v : Fin n → F) :
    dotProduct (Aᵀ.mulVec u) v = dotProduct u (A.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Fundamental transpose duality: `range (Aᵀ) = dotOrth (ker A)`. -/
theorem range_transpose_eq_dotOrth_ker {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    LinearMap.range Aᵀ.mulVecLin = dotOrth (LinearMap.ker A.mulVecLin) := by
  have hle : LinearMap.range Aᵀ.mulVecLin ≤ dotOrth (LinearMap.ker A.mulVecLin) := by
    rintro _ ⟨u, rfl⟩ v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    simp only [Matrix.mulVecLin_apply]
    rw [dotProduct_transpose_mulVec, hv, dotProduct_zero]
  have hr1 : Module.finrank F (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
    change Aᵀ.rank = A.rank
    exact Matrix.rank_transpose A
  have hr2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hr2
  have hr3 := finrank_add_finrank_dotOrth (LinearMap.ker A.mulVecLin)
  have hrank : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Dual identity: `ker (Aᵀ) = dotOrth (range A)`. -/
theorem ker_transpose_eq_dotOrth_range {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    LinearMap.ker Aᵀ.mulVecLin = dotOrth (LinearMap.range A.mulVecLin) := by
  have h := congrArg dotOrth (range_transpose_eq_dotOrth_ker Aᵀ)
  simpa [Matrix.transpose_transpose, dotOrth_dotOrth] using h.symm

/-! ## Section 3: Rectangular Wong Sequences, Shrunk Subspaces, `RNS`, and `RND` -/

/-- Image of a subspace `V ≤ F^n` under a rectangular matrix space `𝒜 ≤ M(m × n, F)`:
`𝒜(V) = ⨆ A ∈ 𝒜, A(V) ≤ F^m`. -/
def spaceImage {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (V : Submodule F (Fin n → F)) : Submodule F (Fin m → F) :=
  ⨆ A : 𝒜, Submodule.map A.1.mulVecLin V

/-- Every `A ∈ 𝒜` maps `V` into `spaceImage 𝒜 V`. -/
theorem map_le_spaceImage {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {A : Matrix (Fin m) (Fin n) F} (hA : A ∈ 𝒜)
    (V : Submodule F (Fin n → F)) :
    Submodule.map A.mulVecLin V ≤ spaceImage 𝒜 V :=
  le_iSup (fun B : 𝒜 => Submodule.map B.1.mulVecLin V) ⟨A, hA⟩

/-- Monotonicity of `spaceImage 𝒜` in `V`. -/
theorem spaceImage_mono {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) {V₁ V₂ : Submodule F (Fin n → F)} (h : V₁ ≤ V₂) :
    spaceImage 𝒜 V₁ ≤ spaceImage 𝒜 V₂ :=
  iSup_mono fun _ => Submodule.map_mono h

/-- `spaceImage 𝒜 ⊥ = ⊥`. -/
@[simp]
theorem spaceImage_bot {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    spaceImage 𝒜 ⊥ = ⊥ := by
  simp [spaceImage]

/-- A subspace `V ≤ F^n` is `s`-shrunk for `𝒜 ≤ M(m × n, F)` if `dim 𝒜(V) + s ≤ dim V`. -/
def IsShrunkSubspace {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (V : Submodule F (Fin n → F)) (s : ℕ) : Prop :=
  Module.finrank F (spaceImage 𝒜 V) + s ≤ Module.finrank F V

/-- **Universal Shrunk-Subspace Rank Ceiling (Section 2.1.1):**
For every matrix space `𝒜 ≤ M(m × n, F)` and every subspace `V ≤ F^n`,
`rk(𝒜) + dim(V) ≤ n + dim(𝒜(V))`. -/
theorem spaceRank_add_finrank_le {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (V : Submodule F (Fin n → F)) :
    spaceRank 𝒜 + Module.finrank F V ≤ n + Module.finrank F (spaceImage 𝒜 V) := by
  obtain ⟨A, hA, hr⟩ := exists_mem_rank_eq_spaceRank 𝒜
  rw [← hr]
  exact rank_le_codim_add_image A V (spaceImage 𝒜 V) (map_le_spaceImage hA V)

/-- Codomain-side Wong sequence `(W_k)` of `(A, 𝒜)` (Section 2.1.1):
`W_0 = ⊥`, `W_{k+1} = 𝒜(A⁻¹(W_k))`. -/
def spaceWongImg {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (A : Matrix (Fin m) (Fin n) F) : ℕ → Submodule F (Fin m → F)
  | 0 => ⊥
  | k + 1 => spaceImage 𝒜 (Submodule.comap A.mulVecLin (spaceWongImg 𝒜 A k))

/-- Monotonicity of `spaceWongImg 𝒜 A`. -/
theorem spaceWongImg_le_succ {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (A : Matrix (Fin m) (Fin n) F) :
    ∀ k : ℕ, spaceWongImg 𝒜 A k ≤ spaceWongImg 𝒜 A (k + 1)
  | 0 => bot_le
  | k + 1 => spaceImage_mono 𝒜 (Submodule.comap_mono (spaceWongImg_le_succ 𝒜 A k))

/-- Once `spaceWongImg 𝒜 A k = spaceWongImg 𝒜 A (k + 1)`, the sequence stays constant. -/
theorem spaceWongImg_constant_of_eq_succ {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (A : Matrix (Fin m) (Fin n) F) {k : ℕ}
    (heq : spaceWongImg 𝒜 A k = spaceWongImg 𝒜 A (k + 1)) :
    ∀ j : ℕ, k ≤ j → spaceWongImg 𝒜 A j = spaceWongImg 𝒜 A k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ t _ iht =>
      show spaceImage 𝒜 (Submodule.comap A.mulVecLin (spaceWongImg 𝒜 A t)) = spaceWongImg 𝒜 A k
      rw [iht]
      exact heq.symm

/-- **Rectangular Wong Sequence Stabilization (Section 2.1.1 / IKQS 2015, Prop. 7):**
There exists `ℓ ≤ m` such that `W_0 < W_1 < ⋯ < W_ℓ = W_{ℓ+1} = ⋯`. -/
theorem spaceWongImg_stabilizes {F : Type*} [Field F] {m n : ℕ}
    (𝒜 : RectMatSpace F m n) (A : Matrix (Fin m) (Fin n) F) :
    ∃ ℓ ≤ m,
      (∀ i < ℓ, spaceWongImg 𝒜 A i < spaceWongImg 𝒜 A (i + 1)) ∧
      (∀ j ≥ ℓ, spaceWongImg 𝒜 A j = spaceWongImg 𝒜 A ℓ) := by
  have hex : ∃ k ≤ m, spaceWongImg 𝒜 A k = spaceWongImg 𝒜 A (k + 1) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ m, spaceWongImg 𝒜 A k < spaceWongImg 𝒜 A (k + 1) :=
      fun k hk => lt_of_le_of_ne (spaceWongImg_le_succ 𝒜 A k) (hno k hk)
    have hdim : ∀ k ≤ m + 1, k ≤ Module.finrank F (spaceWongImg 𝒜 A k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ t iht =>
          intro ht
          have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict t (by omega))
          have hprev := iht (by omega)
          omega
    have htop := Submodule.finrank_le (spaceWongImg 𝒜 A (m + 1))
    rw [Module.finrank_pi, Fintype.card_fin] at htop
    have hbot := hdim (m + 1) le_rfl
    omega
  classical
  let ℓ := Nat.find hex
  have hℓ : ℓ ≤ m ∧ spaceWongImg 𝒜 A ℓ = spaceWongImg 𝒜 A (ℓ + 1) := Nat.find_spec hex
  refine ⟨ℓ, hℓ.1, fun i hi => ?_, fun j hj => spaceWongImg_constant_of_eq_succ 𝒜 A hℓ.2 j hj⟩
  refine lt_of_le_of_ne (spaceWongImg_le_succ 𝒜 A i) fun heq => ?_
  exact Nat.find_min hex hi ⟨by omega, heq⟩

/-- **Rectangular Shrunk-Subspace Characterization (Section 2.1.1 / IKQS 2015, Lem. 9):**
For `A ∈ 𝒜`, `𝒜` possesses a `dim(ker A)`-shrunk subspace if and only if the limit Wong subspace
`spaceWongImg 𝒜 A m` is contained in `im(A)`. -/
theorem exists_ker_shrunk_iff_spaceWongImg_le_range {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {A : Matrix (Fin m) (Fin n) F} (hA : A ∈ 𝒜) :
    (∃ V : Submodule F (Fin n → F), IsShrunkSubspace 𝒜 V (Module.finrank F (LinearMap.ker A.mulVecLin))) ↔
      spaceWongImg 𝒜 A m ≤ LinearMap.range A.mulVecLin := by
  obtain ⟨ℓ, hℓm, -, hconst⟩ := spaceWongImg_stabilizes 𝒜 A
  have hstab : spaceWongImg 𝒜 A m = spaceWongImg 𝒜 A (m + 1) := by
    rw [hconst m hℓm, hconst (m + 1) (by omega)]
  constructor
  · rintro ⟨V, hV⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hrank_le := rank_le_codim_add_image A V (spaceImage 𝒜 V) (map_le_spaceImage hA V)
    have hA_eq : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
    have hdim_eq : Module.finrank F (spaceImage 𝒜 V) + Module.finrank F (LinearMap.ker A.mulVecLin) =
        Module.finrank F V := by
      unfold IsShrunkSubspace at hV; omega
    -- Show `A(V) = spaceImage 𝒜 V` and `ker A ≤ V` via rank-nullity on `A|_V`.
    let L : V →ₗ[F] spaceImage 𝒜 V :=
      { toFun := fun x => ⟨A.mulVec x.1, map_le_spaceImage hA V ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => by ext r; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext r; simp [Matrix.mulVec_smul] }
    have hkerL_le : Module.finrank F (LinearMap.ker L) ≤
        Module.finrank F (LinearMap.ker A.mulVecLin) := by
      let f : LinearMap.ker L →ₗ[F] LinearMap.ker A.mulVecLin :=
        { toFun := fun x => ⟨x.1.1, by
            have hx := x.2
            rw [LinearMap.mem_ker] at hx ⊢
            exact congrArg Subtype.val hx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective f := fun x y hxy =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker A.mulVecLin → _) hxy))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hrnL := LinearMap.finrank_range_add_finrank_ker L
    have hrL_le : Module.finrank F (LinearMap.range L) ≤ Module.finrank F (spaceImage 𝒜 V) :=
      Submodule.finrank_le _
    have hrL_eq : Module.finrank F (LinearMap.range L) = Module.finrank F (spaceImage 𝒜 V) := by
      omega
    have hkerL_eq : Module.finrank F (LinearMap.ker L) =
        Module.finrank F (LinearMap.ker A.mulVecLin) := by omega
    have hsurjL : LinearMap.range L = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrL_eq])
    have hAV_eq : Submodule.map A.mulVecLin V = spaceImage 𝒜 V := by
      apply le_antisymm (map_le_spaceImage hA V)
      intro y hy
      have hmem : (⟨y, hy⟩ : spaceImage 𝒜 V) ∈ LinearMap.range L := by rw [hsurjL]; trivial
      obtain ⟨⟨x, hx⟩, hxy⟩ := hmem
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
    have hker_sub : LinearMap.ker A.mulVecLin ≤ V := by
      have hsub : (LinearMap.ker A.mulVecLin ⊓ V) ≤ LinearMap.ker A.mulVecLin := inf_le_left
      let e : LinearMap.ker L ≃ₗ[F] (LinearMap.ker A.mulVecLin ⊓ V : Submodule F (Fin n → F)) :=
        { toFun := fun x => ⟨x.1.1, ⟨congrArg Subtype.val x.2, x.1.2⟩⟩
          invFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have heq := Submodule.eq_of_le_of_finrank_eq hsub (by rw [← e.finrank_eq, hkerL_eq])
      intro x hx
      rw [← heq] at hx
      exact hx.2
    -- By induction on `k`, `spaceWongImg 𝒜 A k ≤ spaceImage 𝒜 V ≤ range A`.
    have hind : ∀ k : ℕ, spaceWongImg 𝒜 A k ≤ spaceImage 𝒜 V := by
      intro k
      induction k with
      | zero => exact bot_le
      | succ t iht =>
          show spaceImage 𝒜 (Submodule.comap A.mulVecLin (spaceWongImg 𝒜 A t)) ≤ spaceImage 𝒜 V
          refine spaceImage_mono 𝒜 fun x hx => ?_
          have hAx : A.mulVecLin x ∈ Submodule.map A.mulVecLin V := by
            rw [hAV_eq]; exact iht hx
          obtain ⟨v, hv, hvx⟩ := hAx
          have hdiff : x - v ∈ LinearMap.ker A.mulVecLin := by
            rw [LinearMap.mem_ker, map_sub, hvx, sub_self]
          have hxv : x = (x - v) + v := by abel
          rw [hxv]
          exact V.add_mem (hker_sub hdiff) hv
    exact (hind m).trans (by rw [← hAV_eq]; rintro y ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
  · intro hcont
    let W := spaceWongImg 𝒜 A m
    let V := Submodule.comap A.mulVecLin W
    refine ⟨V, ?_⟩
    have hAV : spaceImage 𝒜 V = W := hstab.symm
    let L : V →ₗ[F] W :=
      { toFun := fun x => ⟨A.mulVec x.1, x.2⟩
        map_add' := fun x y => by ext r; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext r; simp [Matrix.mulVec_smul] }
    have hsurj : Function.Surjective L := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hcont hy
      exact ⟨⟨x, by show A.mulVecLin x ∈ W; rw [hx]; exact hy⟩, Subtype.ext hx⟩
    have hker_sub : LinearMap.ker A.mulVecLin ≤ V := by
      intro x hx
      show A.mulVecLin x ∈ W
      rw [LinearMap.mem_ker.mp hx]
      exact W.zero_mem
    let kerEquiv : LinearMap.ker L ≃ₗ[F] LinearMap.ker A.mulVecLin :=
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun v => ⟨⟨v.1, hker_sub v.2⟩, Subtype.ext v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrnL := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, kerEquiv.finrank_eq] at hrnL
    unfold IsShrunkSubspace
    rw [hAV]
    omega

/-- Domain-side second Wong sequence `V_k ≤ F^n` for a rectangular matrix pair `(A, B)`:
`V_0 = ⊥`, `V_{k+1} = A⁻¹(B(V_k))`, so `V_1 = ker A` and `V_{k+1} = (A⁻¹ B)^k (ker A)`. -/
def wongDom {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) : ℕ → Submodule F (Fin n → F)
  | 0 => ⊥
  | k + 1 => Submodule.comap A.mulVecLin (Submodule.map B.mulVecLin (wongDom A B k))

/-- Codomain-side Wong subspace `W_k = B(V_{k+1}) = B (A⁻¹ B)^k (ker A) ≤ F^m`. -/
def wongImg {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) (k : ℕ) : Submodule F (Fin m → F) :=
  Submodule.map B.mulVecLin (wongDom A B (k + 1))

/-- Base value `wongDom A B 0 = ⊥`. -/
@[simp]
theorem wongDom_zero {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) : wongDom A B 0 = ⊥ := rfl

/-- First domain Wong subspace `wongDom A B 1 = ker A`. -/
@[simp]
theorem wongDom_one {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) : wongDom A B 1 = LinearMap.ker A.mulVecLin := by
  simp [wongDom, Submodule.comap_bot]

/-- Base codomain Wong subspace `wongImg A B 0 = B(ker A)`. -/
@[simp]
theorem wongImg_zero {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    wongImg A B 0 = Submodule.map B.mulVecLin (LinearMap.ker A.mulVecLin) := by
  simp [wongImg]

/-- Recursion for `wongImg`: `wongImg A B (k + 1) = B(A⁻¹(wongImg A B k))`. -/
theorem wongImg_succ {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) (k : ℕ) :
    wongImg A B (k + 1) = Submodule.map B.mulVecLin (Submodule.comap A.mulVecLin (wongImg A B k)) :=
  rfl

/-- Bridge to `PNP.IQSArbitraryCharNonCommRankCore.wongSeq`: for square `n × n` matrices,
`wongDom A B k` agrees identically with `wongSeq (fun _ : Fin 1 => B) A k`. -/
theorem wongDom_eq_iqs_wongSeq {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    ∀ k : ℕ, wongDom A B k = wongSeq (fun _ : Fin 1 => B) A k
  | 0 => rfl
  | k + 1 => by
      simp only [wongDom, wongSeq, DerksenMakamMatrixSemiInvariantsCore.imageSubspace,
        ciSup_unique, wongDom_eq_iqs_wongSeq A B k]

/-- Single-step monotonicity `wongDom A B k ≤ wongDom A B (k + 1)`. -/
theorem wongDom_le_succ {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    ∀ k : ℕ, wongDom A B k ≤ wongDom A B (k + 1)
  | 0 => bot_le
  | k + 1 => Submodule.comap_mono (Submodule.map_mono (wongDom_le_succ A B k))

/-- Single-step monotonicity `wongImg A B k ≤ wongImg A B (k + 1)`. -/
theorem wongImg_le_succ {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) (k : ℕ) :
    wongImg A B k ≤ wongImg A B (k + 1) :=
  Submodule.map_mono (wongDom_le_succ A B (k + 1))

/-- Shifted codomain Wong chain `U_0 = ⊥`, `U_{k+1} = wongImg A B k`. -/
def wongImgChain {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) : ℕ → Submodule F (Fin m → F)
  | 0 => ⊥
  | k + 1 => wongImg A B k

/-- Monotonicity of `wongImgChain`. -/
theorem wongImgChain_le_succ {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    ∀ k : ℕ, wongImgChain A B k ≤ wongImgChain A B (k + 1)
  | 0 => bot_le
  | k + 1 => wongImg_le_succ A B k

/-- Constant persistence of `wongImgChain` once `U_k = U_{k+1}`. -/
theorem wongImgChain_constant_of_eq_succ {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) {k : ℕ}
    (heq : wongImgChain A B k = wongImgChain A B (k + 1)) :
    ∀ j : ℕ, k ≤ j → wongImgChain A B j = wongImgChain A B k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ t _ iht =>
      have hrec : ∀ s, wongImgChain A B (s + 1) =
          Submodule.map B.mulVecLin (Submodule.comap A.mulVecLin (wongImgChain A B s)) := by
        intro s
        cases s with
        | zero => simp [wongImgChain, wongImg_zero, Submodule.comap_bot]
        | succ s' => rfl
      rw [hrec t, iht, ← hrec k]
      exact heq.symm

/-- **Exact `rk(A)` Stabilization of Pair Wong Sequences:**
If `wongImg A B k ≤ im(A)` holds for all `k ≤ A.rank`, then `wongImgChain A B` stabilizes by
index `A.rank` and `wongImg A B k ≤ im(A)` holds for ALL `k : ℕ`. -/
theorem wongImg_all_of_le_rank {F : Type*} [Field F] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) F}
    (h : ∀ k ≤ A.rank, wongImg A B k ≤ LinearMap.range A.mulVecLin) :
    wongImgChain A B A.rank = wongImgChain A B (A.rank + 1) ∧
      ∀ k : ℕ, wongImg A B k ≤ LinearMap.range A.mulVecLin := by
  have hstab : wongImgChain A B A.rank = wongImgChain A B (A.rank + 1) := by
    by_contra hne
    have hstrict : ∀ j ≤ A.rank, wongImgChain A B j < wongImgChain A B (j + 1) := by
      intro j hj
      apply lt_of_le_of_ne (wongImgChain_le_succ A B j)
      intro heq
      have h1 := wongImgChain_constant_of_eq_succ A B heq A.rank hj
      have h2 := wongImgChain_constant_of_eq_succ A B heq (A.rank + 1) (by omega)
      exact hne (h1.trans h2.symm)
    have hdim : ∀ j ≤ A.rank + 1, j ≤ Module.finrank F (wongImgChain A B j) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ t iht =>
          intro ht
          have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict t (by omega))
          have hprev := iht (by omega)
          omega
    have hsub : wongImgChain A B (A.rank + 1) ≤ LinearMap.range A.mulVecLin := h A.rank le_rfl
    have htop : Module.finrank F (wongImgChain A B (A.rank + 1)) ≤ A.rank :=
      Submodule.finrank_mono hsub
    have hbot := hdim (A.rank + 1) le_rfl
    omega
  refine ⟨hstab, fun k => ?_⟩
  by_cases hk : k ≤ A.rank
  · exact h k hk
  · have hconst := wongImgChain_constant_of_eq_succ A B hstab (k + 1) (by omega)
    change wongImgChain A B (k + 1) ≤ LinearMap.range A.mulVecLin
    rw [hconst]
    cases hr : A.rank with
    | zero => exact bot_le
    | succ r' => exact h r' (by omega)

/-- Equivalence of `k ≤ A.rank`, `k ≤ min m n`, `k ≤ m`, and `∀ k : ℕ` for the Wong condition
`B (A⁻¹ B)^k ker(A) ≤ im(A)`. -/
theorem wongImg_le_range_tfae {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    ((∀ k ≤ A.rank, wongImg A B k ≤ LinearMap.range A.mulVecLin) ↔
      (∀ k ≤ min m n, wongImg A B k ≤ LinearMap.range A.mulVecLin)) ∧
    ((∀ k ≤ min m n, wongImg A B k ≤ LinearMap.range A.mulVecLin) ↔
      (∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin)) ∧
    ((∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin) ↔
      (∀ k : ℕ, wongImg A B k ≤ LinearMap.range A.mulVecLin)) := by
  have h1 : A.rank ≤ min m n := matrix_rank_le_min A
  have h2 : min m n ≤ m := min_le_left m n
  refine ⟨⟨fun h k _ => (wongImg_all_of_le_rank h).2 k, fun h k hk => h k (hk.trans h1)⟩,
    ⟨fun h k _ => (wongImg_all_of_le_rank (fun j hj => h j (hj.trans h1))).2 k,
      fun h k hk => h k (hk.trans h2)⟩,
    ⟨fun h k => (wongImg_all_of_le_rank (fun j hj => h j ((hj.trans h1).trans h2))).2 k,
      fun h k _ => h k⟩⟩

/-- Equivariance of `wongDom` under `matAct g h`. -/
theorem wongDom_matAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A B : Matrix (Fin m) (Fin n) F) :
    ∀ k : ℕ, wongDom (matAct g h A) (matAct g h B) k = (wongDom A B k).map h.val.mulVecLin
  | 0 => by simp
  | k + 1 => by
      simp only [wongDom, wongDom_matAct g h A B k]
      ext x
      simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.mulVecLin_apply, matAct]
      constructor
      · rintro ⟨v, ⟨u, hu, rfl⟩, hEq⟩
        have h1 : (g.val * B * h.inv).mulVec (h.val.mulVec u) = g.val.mulVec (B.mulVec u) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h.inv_val, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
        have h2 : (g.val * A * h.inv).mulVec x = g.val.mulVec (A.mulVec (h.inv.mulVec x)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, h2] at hEq
        have h3 := congrArg g.inv.mulVec hEq
        have h3' : B.mulVec u = A.mulVec (h.inv.mulVec x) := by
          simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, g.inv_val] using h3
        refine ⟨h.inv.mulVec x, ⟨u, hu, h3'⟩, ?_⟩
        rw [Matrix.mulVec_mulVec, h.val_inv, Matrix.one_mulVec]
      · rintro ⟨y, ⟨u, hu, hAu⟩, rfl⟩
        refine ⟨h.val.mulVec u, ⟨u, hu, rfl⟩, ?_⟩
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h.inv_val, Matrix.mul_one,
          Matrix.mulVec_mulVec, Matrix.mul_assoc, h.inv_val, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAu]

/-- Equivariance of `wongImg` under `matAct g h`. -/
theorem wongImg_matAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (A B : Matrix (Fin m) (Fin n) F) (k : ℕ) :
    wongImg (matAct g h A) (matAct g h B) k = (wongImg A B k).map g.val.mulVecLin := by
  unfold wongImg
  rw [wongDom_matAct]
  ext y
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply, matAct]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨B.mulVec v, ⟨v, hv, rfl⟩, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      h.inv_val, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨h.val.mulVec v, ⟨v, hv, rfl⟩, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      h.inv_val, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- The **rank-neutral set** `RNS(𝒜)` of `𝒜 ≤ M(m × n, F)` (Equation (1)):
`{ B ∈ M(m × n, F) : ∀ A ∈ 𝒜_reg, ∀ k ≤ m, B (A⁻¹ B)^k ker(A) ⊆ im(A) }`. -/
def RNS {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    Set (Matrix (Fin m) (Fin n) F) :=
  { B | ∀ A ∈ regSet 𝒜, ∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin }

/-- `B ∈ RNS 𝒜` is equivalent to the `∀ k : ℕ` formulation (Section 2.4, Eq. (6)). -/
theorem mem_RNS_iff_all {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {B : Matrix (Fin m) (Fin n) F} :
    B ∈ RNS 𝒜 ↔ ∀ A ∈ regSet 𝒜, ∀ k : ℕ, wongImg A B k ≤ LinearMap.range A.mulVecLin := by
  constructor
  · intro h A hA k
    exact ((wongImg_le_range_tfae A B).2.2.mp (h A hA)) k
  · intro h A hA k _
    exact h A hA k

/-- `B ∈ RNS 𝒜` is equivalent to the `∀ k ≤ spaceRank 𝒜` formulation. -/
theorem mem_RNS_iff_le_spaceRank {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {B : Matrix (Fin m) (Fin n) F} :
    B ∈ RNS 𝒜 ↔ ∀ A ∈ regSet 𝒜, ∀ k ≤ spaceRank 𝒜, wongImg A B k ≤ LinearMap.range A.mulVecLin := by
  rw [mem_RNS_iff_all]
  constructor
  · intro h A hA k _; exact h A hA k
  · intro h A hA k
    have h' : ∀ j ≤ A.rank, wongImg A B j ≤ LinearMap.range A.mulVecLin := by
      intro j hj; rw [hA.2] at hj; exact h A hA j hj
    exact (wongImg_all_of_le_rank h').2 k

/-- **Draisma's rank-neutral directions `RND(𝒜)`** as a linear subspace of `M(m × n, F)`:
`RND(𝒜) = { B ∈ M(m × n, F) : ∀ A ∈ 𝒜_reg, B(ker A) ⊆ im(A) }`. -/
def RND {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) : RectMatSpace F m n where
  carrier := { B | ∀ A ∈ regSet 𝒜, Submodule.map B.mulVecLin (LinearMap.ker A.mulVecLin) ≤
    LinearMap.range A.mulVecLin }
  add_mem' {B₁ B₂} h₁ h₂ A hA := by
    rintro y ⟨v, hv, rfl⟩
    have hadd : (B₁ + B₂).mulVecLin v = B₁.mulVecLin v + B₂.mulVecLin v := by simp
    rw [hadd]
    exact (LinearMap.range A.mulVecLin).add_mem (h₁ A hA ⟨v, hv, rfl⟩) (h₂ A hA ⟨v, hv, rfl⟩)
  zero_mem' A _ := by
    rintro y ⟨v, -, rfl⟩
    simp
  smul_mem' c {B} hB A hA := by
    rintro y ⟨v, hv, rfl⟩
    have hsm : (c • B).mulVecLin v = c • B.mulVecLin v := by simp
    rw [hsm]
    exact (LinearMap.range A.mulVecLin).smul_mem c (hB A hA ⟨v, hv, rfl⟩)

/-- Membership characterization for `RND 𝒜`. -/
theorem mem_RND_iff {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} {B : Matrix (Fin m) (Fin n) F} :
    B ∈ RND 𝒜 ↔ ∀ A ∈ regSet 𝒜, ∀ v ∈ LinearMap.ker A.mulVecLin,
      B.mulVec v ∈ LinearMap.range A.mulVecLin := by
  constructor
  · intro hB A hA v hv
    exact hB A hA ⟨v, hv, rfl⟩
  · intro hB A hA
    rintro y ⟨v, hv, rfl⟩
    exact hB A hA v hv

/-- `RNS(𝒜) ⊆ RND(𝒜)` unconditionally (from index `k = 0`). -/
theorem rns_subset_rnd {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    RNS 𝒜 ⊆ (RND 𝒜 : Set (Matrix (Fin m) (Fin n) F)) := by
  intro B hB A hA
  simpa [wongImg_zero] using hB A hA 0 (Nat.zero_le m)

/-- `GL(m, F) × GL(n, F)`-equivariance of `RNS`: `RNS(g 𝒜 h⁻¹) = g RNS(𝒜) h⁻¹`. -/
theorem rns_spaceAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    RNS (spaceAct g h 𝒜) = matAct g h '' RNS 𝒜 := by
  ext C
  constructor
  · intro hC
    refine ⟨matAct g⁻¹ h⁻¹ C, ?_, by rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]⟩
    rw [mem_RNS_iff_all] at hC ⊢
    intro A hA k
    have hA' : matAct g h A ∈ regSet (spaceAct g h 𝒜) := by
      rw [regSet_spaceAct]; exact ⟨A, hA, rfl⟩
    have hsub := hC (matAct g h A) hA' k
    have hCeq : C = matAct g h (matAct g⁻¹ h⁻¹ C) := by
      rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]
    rw [hCeq, wongImg_matAct, range_matAct] at hsub
    intro y hy
    have hgy : g.val.mulVec y ∈ (LinearMap.range A.mulVecLin).map g.val.mulVecLin :=
      hsub ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hgz⟩ := hgy
    have heq : z = y := (vecActEquiv g).injective hgz
    exact heq ▸ hz
  · rintro ⟨B, hB, rfl⟩
    rw [mem_RNS_iff_all] at hB ⊢
    intro A' hA' k
    rw [regSet_spaceAct] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    rw [wongImg_matAct, range_matAct]
    exact Submodule.map_mono (hB A hA k)

/-- `GL(m, F) × GL(n, F)`-equivariance of `RND`: `RND(g 𝒜 h⁻¹) = g RND(𝒜) h⁻¹`. -/
theorem rnd_spaceAct {F : Type*} [Field F] {m n : ℕ}
    (g : GL (Fin m) F) (h : GL (Fin n) F) (𝒜 : RectMatSpace F m n) :
    RND (spaceAct g h 𝒜) = spaceAct g h (RND 𝒜) := by
  ext C
  rw [mem_spaceAct_iff, mem_RND_iff, mem_RND_iff]
  constructor
  · intro hC A hA v hv
    have hA' : matAct g h A ∈ regSet (spaceAct g h 𝒜) := by
      rw [regSet_spaceAct]; exact ⟨A, hA, rfl⟩
    have hv' : h.val.mulVec v ∈ LinearMap.ker (matAct g h A).mulVecLin := by
      rw [ker_matAct]; exact ⟨v, hv, rfl⟩
    have hmem := hC (matAct g h A) hA' (h.val.mulVec v) hv'
    rw [range_matAct] at hmem
    obtain ⟨z, hz, hgz⟩ := hmem
    have hact : (matAct g⁻¹ h⁻¹ C).mulVec v = z := by
      apply (vecActEquiv g).injective
      change g.val.mulVec ((g.inv * C * h.val).mulVec v) = g.val.mulVec z
      have hgz' : g.val.mulVec z = C.mulVec (h.val.mulVec v) := hgz
      rw [hgz', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, g.val_inv, Matrix.one_mul]
    exact hact ▸ hz
  · intro hC A' hA' w hw
    rw [regSet_spaceAct] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    rw [ker_matAct] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hmem := hC A hA v hv
    rw [range_matAct]
    refine ⟨(matAct g⁻¹ h⁻¹ C).mulVec v, hmem, ?_⟩
    change g.val.mulVec ((g.inv * C * h.val).mulVec v) = C.mulVec (h.val.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, g.val_inv, Matrix.one_mul]

/-- Transpose duality for `RND`: `RND (spaceTranspose 𝒜) = spaceTranspose (RND 𝒜)`. -/
theorem rnd_spaceTranspose {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) :
    RND (spaceTranspose 𝒜) = spaceTranspose (RND 𝒜) := by
  ext B
  rw [mem_spaceTranspose_iff, mem_RND_iff, mem_RND_iff]
  constructor
  · intro hB A hA v hv
    have hAT : Aᵀ ∈ regSet (spaceTranspose 𝒜) := by
      rw [regSet_spaceTranspose]; exact ⟨A, hA, rfl⟩
    rw [← dotOrth_dotOrth (LinearMap.range A.mulVecLin), mem_dotOrth_iff]
    intro u hu
    rw [← ker_transpose_eq_dotOrth_range] at hu
    have hBu := hB Aᵀ hAT u hu
    rw [range_transpose_eq_dotOrth_ker, mem_dotOrth_iff] at hBu
    have hdot := hBu v hv
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec]
    simpa [Matrix.transpose_transpose] using hdot
  · intro hB A' hA' u hu
    rw [regSet_spaceTranspose] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    rw [range_transpose_eq_dotOrth_ker, mem_dotOrth_iff]
    intro v hv
    have hBv := hB A hA v hv
    rw [ker_transpose_eq_dotOrth_range, mem_dotOrth_iff] at hu
    have hdot : dotProduct u (Bᵀ.mulVec v) = 0 := hu (Bᵀ.mulVec v) hBv
    have hadj := dotProduct_transpose_mulVec Bᵀ u v
    simpa [Matrix.transpose_transpose] using hadj.trans hdot

/-! ## Section 4: Inline Proof of Lemma 7 and Sharp `GF(2)` Counterexample -/

/-- Evaluation commutes with determinant of a polynomial matrix. -/
theorem eval_det_poly {F : Type*} [CommRing F] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial F)) (a : F) :
    M.det.eval a = (M.map (Polynomial.evalRingHom a)).det := by
  change (Polynomial.evalRingHom a) M.det = ((Polynomial.evalRingHom a).mapMatrix M).det
  exact RingHom.map_det (Polynomial.evalRingHom a) M

/-- Degree bound for a linear pencil determinant `det(C + X • D)`: `natDegree ≤ r`. -/
theorem det_linear_pencil_natDegree_le {F : Type*} [Field F] {r : ℕ}
    (C D : Matrix (Fin r) (Fin r) F) :
    (C.map Polynomial.C + (Polynomial.X : Polynomial F) • D.map Polynomial.C).det.natDegree ≤ r := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have h1 : (((Equiv.Perm.sign σ : ℤ) : Polynomial F) *
      ∏ i : Fin r, (C.map Polynomial.C +
        (Polynomial.X : Polynomial F) • D.map Polynomial.C) (σ i) i).natDegree ≤
      (∏ i : Fin r, (C.map Polynomial.C +
        (Polynomial.X : Polynomial F) • D.map Polynomial.C) (σ i) i).natDegree :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  refine h1.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hterm : ∀ i : Fin r,
      ((C.map Polynomial.C +
        (Polynomial.X : Polynomial F) • D.map Polynomial.C) (σ i) i).natDegree ≤ 1 := by
    intro i
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  calc ∑ i : Fin r, ((C.map Polynomial.C +
          (Polynomial.X : Polynomial F) • D.map Polynomial.C) (σ i) i).natDegree
      ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => hterm i
    _ = r := by simp

/-- Top (`X^r`) coefficient of `det(C + X • D)` equals `D.det`. -/
theorem det_linear_pencil_coeff_top {F : Type*} [Field F] {r : ℕ}
    (C D : Matrix (Fin r) (Fin r) F) :
    (C.map Polynomial.C + (Polynomial.X : Polynomial F) • D.map Polynomial.C).det.coeff r =
      D.det := by
  rw [Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.coeff_intCast_mul]
  congr 1
  have hprod : ∀ (S : Finset (Fin r)) (f : Fin r → Polynomial F),
      (∀ i ∈ S, (f i).natDegree ≤ 1) →
      (∏ i ∈ S, f i).coeff S.card = ∏ i ∈ S, (f i).coeff 1 := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => intro f _; simp
    | @insert a S' ha ih =>
        intro f hf
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have ha1 : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a S')
        have hS' : (∏ i ∈ S', f i).natDegree ≤ S'.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          calc ∑ i ∈ S', (f i).natDegree ≤ ∑ _i ∈ S', 1 :=
                Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
            _ = S'.card := by simp
        rw [Polynomial.coeff_mul]
        have hsing : ∀ x ∈ Finset.antidiagonal (S'.card + 1),
            x ≠ (1, S'.card) → (f a).coeff x.1 * (∏ i ∈ S', f i).coeff x.2 = 0 := by
          intro ⟨u, v⟩ huv hne
          rw [Finset.mem_antidiagonal] at huv
          by_cases hu : u > 1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha1 hu), zero_mul]
          · have hv : v > S'.card := by
              by_contra hle
              apply hne
              ext <;> dsimp <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hS' hv), mul_zero]
        rw [Finset.sum_eq_single (1, S'.card) hsing (fun h => by
          exfalso; apply h; rw [Finset.mem_antidiagonal]; omega)]
        rw [ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have h := hprod Finset.univ
    (fun i => (C.map Polynomial.C +
      (Polynomial.X : Polynomial F) • D.map Polynomial.C) (σ i) i)
    (fun i _ => by
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Polynomial.coeff_C]

/-- Helper for Lemma 7: an `(r + 1) × (r + 1)` matrix whose first `r` columns are affine-linear
in `X` and whose last column is constant has determinant of `natDegree ≤ r`, and its `X^r`
coefficient equals the determinant of the matrix formed by the `X`-coefficients of the first `r`
columns together with the constant last column. -/
theorem det_lastColConst_pencil_deg_and_coeff {F : Type*} [Field F] {r : ℕ}
    (C D : Matrix (Fin (r + 1)) (Fin r) F) (y : Fin (r + 1) → F) :
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial F) :=
      Matrix.of fun i j =>
        if h : j.val < r then
          Polynomial.C (C i ⟨j.val, h⟩) + Polynomial.X * Polynomial.C (D i ⟨j.val, h⟩)
        else
          Polynomial.C (y i)
    let Mtop : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
      Matrix.of fun i j =>
        if h : j.val < r then D i ⟨j.val, h⟩ else y i
    M.det.natDegree ≤ r ∧ M.det.coeff r = Mtop.det := by
  intro M Mtop
  have hdeg_entry : ∀ (i j : Fin (r + 1)),
      (M i j).natDegree ≤ if j.val < r then 1 else 0 := by
    intro i j
    by_cases h : j.val < r
    · simp only [M, Matrix.of_apply, h, ↓reduceDIte, ↓reduceIte]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    · simp [M, h]
  have hsum_deg : (∑ j : Fin (r + 1), if j.val < r then (1 : ℕ) else 0) = r := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hdeg : M.det.natDegree ≤ r := by
    rw [Matrix.det_apply']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have h1 : (((Equiv.Perm.sign σ : ℤ) : Polynomial F) * ∏ j : Fin (r + 1), M (σ j) j).natDegree ≤
        (∏ j : Fin (r + 1), M (σ j) j).natDegree :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    refine h1.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ j : Fin (r + 1), (M (σ j) j).natDegree
        ≤ ∑ j : Fin (r + 1), if j.val < r then (1 : ℕ) else 0 :=
          Finset.sum_le_sum fun j _ => hdeg_entry (σ j) j
      _ = r := hsum_deg
  refine ⟨hdeg, ?_⟩
  rw [Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.coeff_intCast_mul]
  congr 1
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hlast_M : M (σ (Fin.last r)) (Fin.last r) = Polynomial.C (y (σ (Fin.last r))) := by
    simp [M]
  have hlast_top : Mtop (σ (Fin.last r)) (Fin.last r) = y (σ (Fin.last r)) := by
    simp [Mtop]
  rw [hlast_M, hlast_top, Polynomial.coeff_mul_C]
  congr 1
  have hprod : ∀ (S : Finset (Fin r)) (f : Fin r → Polynomial F),
      (∀ i ∈ S, (f i).natDegree ≤ 1) →
      (∏ i ∈ S, f i).coeff S.card = ∏ i ∈ S, (f i).coeff 1 := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => intro f _; simp
    | @insert a S' ha ih =>
        intro f hf
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have ha1 : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a S')
        have hS' : (∏ i ∈ S', f i).natDegree ≤ S'.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          calc ∑ i ∈ S', (f i).natDegree ≤ ∑ _i ∈ S', 1 :=
                Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
            _ = S'.card := by simp
        rw [Polynomial.coeff_mul]
        have hsing : ∀ x ∈ Finset.antidiagonal (S'.card + 1),
            x ≠ (1, S'.card) → (f a).coeff x.1 * (∏ i ∈ S', f i).coeff x.2 = 0 := by
          intro ⟨u, v⟩ huv hne
          rw [Finset.mem_antidiagonal] at huv
          by_cases hu : u > 1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha1 hu), zero_mul]
          · have hv : v > S'.card := by
              by_contra hle; apply hne; ext <;> dsimp <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hS' hv), mul_zero]
        rw [Finset.sum_eq_single (1, S'.card) hsing (fun h => by
          exfalso; apply h; rw [Finset.mem_antidiagonal]; omega)]
        rw [ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have h := hprod Finset.univ (fun j : Fin r => M (σ j.castSucc) j.castSucc) (fun j _ => by
    have := hdeg_entry (σ j.castSucc) j.castSucc
    simpa [j.isLt] using this)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [M, Mtop, j.isLt, Polynomial.coeff_C]

/-- Unrolling `v ∈ wongDom A B (k + 1)` into a Wong chain `v_0, ..., v_k` with
`A v_0 = 0`, `A v_{j+1} = B v_j`, and `v_k = v`. -/
theorem wongDom_chain_exists {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    ∀ (k : ℕ) (v : Fin n → F), v ∈ wongDom A B (k + 1) →
      ∃ u : Fin (k + 1) → (Fin n → F),
        A.mulVec (u 0) = 0 ∧
        (∀ j : Fin k, A.mulVec (u j.succ) = B.mulVec (u j.castSucc)) ∧
        u (Fin.last k) = v
  | 0, v, hv => by
      rw [wongDom_one, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      exact ⟨fun _ => v, hv, fun j => Fin.elim0 j, rfl⟩
  | k + 1, v, hv => by
      obtain ⟨w, hw, hAv⟩ := hv
      obtain ⟨u, hu0, hstep, hlast⟩ := wongDom_chain_exists A B k w hw
      refine ⟨Fin.snoc (α := fun _ => Fin n → F) u v, ?_, ?_, by simp⟩
      · have h0 : Fin.snoc (α := fun _ => Fin n → F) u v 0 = u 0 := by
          change Fin.snoc (α := fun _ => Fin n → F) u v (Fin.castSucc (0 : Fin (k + 1))) = u 0
          simp
        rw [h0]
        exact hu0
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [hsucc, Fin.snoc_last, Fin.snoc_castSucc, hlast]
          exact hAv.symm
        · have h1 : i.castSucc.succ = i.succ.castSucc := rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep i

/-- Telescoping pencil identity for a Wong chain `u`: for every scalar `λ : F`,
`(A + λ • B) *ᵥ (∑ j=0^k (-λ)^j • u_j) = (-1)^k * λ^(k+1) • B *ᵥ u_k`. -/
theorem wong_chain_pencil_eval {F : Type*} [Field F] {m n k : ℕ}
    (A B : Matrix (Fin m) (Fin n) F)
    (u : Fin (k + 1) → (Fin n → F))
    (hu0 : A.mulVec (u 0) = 0)
    (hstep : ∀ j : Fin k, A.mulVec (u j.succ) = B.mulVec (u j.castSucc))
    (c : F) :
    (A + c • B).mulVec (∑ j : Fin (k + 1), ((-c) ^ j.val) • u j) =
      ((-1 : F) ^ k * c ^ (k + 1)) • B.mulVec (u (Fin.last k)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  have hmul_sum : ∀ (M : Matrix (Fin m) (Fin n) F),
      M.mulVec (∑ j : Fin (k + 1), ((-c) ^ j.val) • u j) =
        ∑ j : Fin (k + 1), ((-c) ^ j.val) • M.mulVec (u j) := by
    intro M
    change M.mulVecLin (∑ j : Fin (k + 1), ((-c) ^ j.val) • u j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul M.mulVecLin _ _
  rw [hmul_sum A, hmul_sum B, Finset.smul_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, one_smul, hu0, zero_add, Fin.val_succ, Fin.val_castSucc,
    Fin.val_last]
  rw [← add_assoc]
  have hcancel :
      (∑ j : Fin k, (-c) ^ (j.val + 1) • A.mulVec (u j.succ)) +
      (∑ j : Fin k, c • (-c) ^ j.val • B.mulVec (u j.castSucc)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hstep j, smul_smul, ← add_smul]
    have hzero : (-c) ^ (j.val + 1) + c * (-c) ^ j.val = 0 := by ring
    rw [hzero, zero_smul]
  rw [hcancel, zero_add, smul_smul]
  congr 1
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-- **Lemma 7, Sufficiency (`<=`) — Unconditional Over Every Field `F`:**
If `B (A⁻¹ B)^k ker(A) ≤ im(A)` for all `k ≤ A.rank`, then every matrix in `span {A, B}` has rank
at most `A.rank`. -/
theorem lem7_suff {F : Type*} [Field F] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) F}
    (hwong : ∀ k ≤ A.rank, wongImg A B k ≤ LinearMap.range A.mulVecLin) :
    ∀ (α β : F), (α • A + β • B).rank ≤ A.rank := by
  have ⟨hstab, _⟩ := wongImg_all_of_le_rank hwong
  let U : Submodule F (Fin m → F) := wongImgChain A B A.rank
  let V : Submodule F (Fin n → F) := Submodule.comap A.mulVecLin U
  have hU_le : U ≤ LinearMap.range A.mulVecLin := by
    change wongImgChain A B A.rank ≤ LinearMap.range A.mulVecLin
    cases hr : A.rank with
    | zero => exact bot_le
    | succ r' => exact hwong r' (by omega)
  have hBV_le : Submodule.map B.mulVecLin V ≤ U := by
    have hrec : wongImgChain A B (A.rank + 1) =
        Submodule.map B.mulVecLin (Submodule.comap A.mulVecLin U) := by
      change wongImgChain A B (A.rank + 1) =
        Submodule.map B.mulVecLin (Submodule.comap A.mulVecLin (wongImgChain A B A.rank))
      cases hr : A.rank with
      | zero => simp [wongImgChain, wongImg_zero]
      | succ r' => rfl
    rw [← hrec, ← hstab]
  have hAV_le : Submodule.map A.mulVecLin V ≤ U := by
    rintro y ⟨x, hx, rfl⟩; exact hx
  -- Compute `finrank V + A.rank = finrank U + n` via rank-nullity on `A|_V : V →ₗ[F] U`.
  let L : V →ₗ[F] U :=
    { toFun := fun x => ⟨A.mulVec x.1, x.2⟩
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective L := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hU_le hy
    exact ⟨⟨x, by show A.mulVecLin x ∈ U; rw [hx]; exact hy⟩, Subtype.ext hx⟩
  have hker_sub : LinearMap.ker A.mulVecLin ≤ V := by
    intro x hx
    show A.mulVecLin x ∈ U
    rw [LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  let kerEquiv : LinearMap.ker L ≃ₗ[F] LinearMap.ker A.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun v => ⟨⟨v.1, hker_sub v.2⟩, Subtype.ext v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrnL := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, kerEquiv.finrank_eq] at hrnL
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrnA
  have hrA : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  intro α β
  have hmap : Submodule.map (α • A + β • B).mulVecLin V ≤ U := by
    rintro y ⟨v, hv, rfl⟩
    have hEq : (α • A + β • B).mulVecLin v = α • A.mulVecLin v + β • B.mulVecLin v := by simp
    rw [hEq]
    exact U.add_mem (U.smul_mem α (hAV_le ⟨v, hv, rfl⟩)) (U.smul_mem β (hBV_le ⟨v, hv, rfl⟩))
  have hbound := rank_le_codim_add_image (α • A + β • B) V U hmap
  omega

/-- Column-combination helper: multiplying `M` by `∑ t, w t • e_{colIdx t}` gives the linear
combination of columns `fun i => ∑ t, M i (colIdx t) * w t`. -/
theorem mulVec_sum_single {F : Type*} [CommRing F] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (colIdx : Fin r → Fin n) (w : Fin r → F) :
    M.mulVec (∑ t : Fin r, w t • Pi.single (colIdx t) (1 : F)) =
      fun i => ∑ t : Fin r, M i (colIdx t) * w t := by
  change M.mulVecLin (∑ t : Fin r, w t • Pi.single (colIdx t) (1 : F)) = _
  rw [map_sum]
  ext i
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single, smul_eq_mul, Matrix.col_apply, op_smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- **Lemma 7, Sharp Necessity (`=>`) under `|F| ≥ A.rank + 1`:**
If `A` has maximal rank in `span {A, B}` and `HasCardGe F (A.rank + 1)`, then
`wongImg A B k ≤ im(A)` for all `k : ℕ`. Proved inline via formal Wong-chain evaluation,
column-scaling degree drop to `≤ r`, and top-coefficient annihilation (`B.rank ≤ r`) dropping the
degree further to `≤ r - 1`. -/
theorem lem7_nec_sharp {F : Type*} [Field F] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) F}
    (hmax : ∀ (α β : F), (α • A + β • B).rank ≤ A.rank)
    (hcard : HasCardGe F (A.rank + 1)) :
    ∀ k : ℕ, wongImg A B k ≤ LinearMap.range A.mulVecLin := by
  classical
  -- First handle `A.rank = 0` directly (works over every field).
  by_cases hr0 : A.rank = 0
  · have hA0 : A = 0 := by
      have hrange0 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      ext i j
      have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hrange0, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hmem i
    have hB0 : B = 0 := by
      have hBr : B.rank = 0 := by
        have h := hmax 0 1
        simp only [zero_smul, one_smul, zero_add] at h
        omega
      have hrange0 : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hBr
      ext i j
      have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hrange0, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hmem i
    intro k
    subst hA0 hB0
    rintro y ⟨v, -, rfl⟩
    simp
  -- Now `r := A.rank ≥ 1`.
  set r := A.rank with hr_def
  by_contra hnot
  push Not at hnot
  obtain ⟨k, hnotk⟩ := hnot
  obtain ⟨y, ⟨v, hv_dom, rfl⟩, hy_not⟩ := SetLike.not_le_iff_exists.mp hnotk
  obtain ⟨u, hu0, hstep, hlast⟩ := wongDom_chain_exists A B k v hv_dom
  set y₀ : Fin m → F := B.mulVec v
  have hy₀_not : y₀ ∉ LinearMap.range A.mulVecLin := hy_not
  -- Extract `r` linearly independent columns of `A` via `exists_invertible_submatrix_of_rank_ge`.
  obtain ⟨rowA, colIdx, hdetA⟩ := exists_invertible_submatrix_of_rank_ge (M := A) (r := r) le_rfl
  -- Form `m × (r + 1)` matrix `Maug` with first `r` columns `A.col (colIdx t)` and last col `y₀`.
  let Maug : Matrix (Fin m) (Fin (r + 1)) F := Matrix.of fun i j =>
    if hj : j.val < r then A i (colIdx ⟨j.val, hj⟩) else y₀ i
  -- The `r + 1` columns of `Maug` are linearly independent, so `Maug.rank = r + 1`.
  have hMaug_rank : r + 1 ≤ Maug.rank := by
    have hker : LinearMap.ker Maug.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x₁ x₂ hx
      have h0 : Maug.mulVec (x₁ - x₂) = 0 := by
        simp only [Matrix.mulVecLin_apply] at hx
        rw [Matrix.mulVec_sub, hx, sub_self]
      set d := x₁ - x₂
      have hdecomp : Maug.mulVec d =
          A.mulVec (∑ t : Fin r, d t.castSucc • Pi.single (colIdx t) 1) +
            d (Fin.last r) • y₀ := by
        rw [mulVec_sum_single]
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Maug, Matrix.of_apply,
          Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        ring
      rw [hdecomp] at h0
      have hdlast : d (Fin.last r) = 0 := by
        by_contra hne
        apply hy₀_not
        refine ⟨-(d (Fin.last r))⁻¹ • ∑ t : Fin r, d t.castSucc • Pi.single (colIdx t) 1, ?_⟩
        have h1 : d (Fin.last r) • y₀ =
            - A.mulVec (∑ t : Fin r, d t.castSucc • Pi.single (colIdx t) 1) :=
          eq_neg_of_add_eq_zero_right h0
        have h2 := congrArg (fun w => (d (Fin.last r))⁻¹ • w) h1
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg] at h2
        rw [map_smul, Matrix.mulVecLin_apply, neg_smul, h2]
      rw [hdlast, zero_smul, add_zero] at h0
      have hdinit : ∀ t : Fin r, d t.castSucc = 0 := by
        let w : Fin r → F := fun t => d t.castSucc
        have hsub0 : (A.submatrix rowA colIdx).mulVec w = 0 := by
          rw [mulVec_sum_single] at h0
          ext s
          exact congrFun h0 (rowA s)
        have hunit : IsUnit (A.submatrix rowA colIdx).det := isUnit_iff_ne_zero.mpr hdetA
        have hw0 := congrArg (fun z => (A.submatrix rowA colIdx)⁻¹.mulVec z) hsub0
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hw0
        intro t
        exact congrFun hw0 t
      ext j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · exact sub_eq_zero.mp hdlast
      · exact sub_eq_zero.mp (hdinit t)
    have hrn := LinearMap.finrank_range_add_finrank_ker Maug.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
    change r + 1 ≤ Module.finrank F (LinearMap.range Maug.mulVecLin)
    omega
  -- Extract `(r + 1) × (r + 1)` invertible submatrix of `Maug` (choosing `r + 1` rows `rowIdx`).
  obtain ⟨rowIdx, colMaug, hdetMaug⟩ := exists_invertible_submatrix_of_rank_ge hMaug_rank
  have hcol_inj : Function.Injective colMaug := by
    intro a b hab
    by_contra hne
    apply hdetMaug
    exact Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hab])
  let eCol : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective colMaug
    (Finite.injective_iff_bijective.mp hcol_inj)
  have hdetN0 : (Maug.submatrix rowIdx id).det ≠ 0 := by
    intro h0
    apply hdetMaug
    have hre : (Maug.submatrix rowIdx colMaug)ᵀ =
        (Maug.submatrix rowIdx id)ᵀ.submatrix eCol id := by
      ext i j; rfl
    rw [← Matrix.det_transpose, hre, Matrix.det_permute, Matrix.det_transpose, h0, mul_zero]
  -- Define the `(r + 1) × (r + 1)` polynomial matrix `N(X)` with first `r` columns `A + X B`
  -- and last column constant `y₀`.
  let C : Matrix (Fin (r + 1)) (Fin r) F := Matrix.of fun i j => A (rowIdx i) (colIdx j)
  let D : Matrix (Fin (r + 1)) (Fin r) F := Matrix.of fun i j => B (rowIdx i) (colIdx j)
  let yR : Fin (r + 1) → F := fun i => y₀ (rowIdx i)
  let Npoly : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial F) :=
    Matrix.of fun i j =>
      if h : j.val < r then
        Polynomial.C (C i ⟨j.val, h⟩) + Polynomial.X * Polynomial.C (D i ⟨j.val, h⟩)
      else
        Polynomial.C (yR i)
  let Mtop : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.of fun i j =>
      if h : j.val < r then D i ⟨j.val, h⟩ else yR i
  have ⟨hp_deg_le, hp_top⟩ := det_lastColConst_pencil_deg_and_coeff C D yR
  set p : Polynomial F := Npoly.det
  -- Show `p.eval 0 = (Maug.submatrix rowIdx id).det ≠ 0`, so `p ≠ 0`.
  have hp_eval0 : p.eval 0 = (Maug.submatrix rowIdx id).det := by
    rw [eval_det_poly]
    congr 1
    ext i j
    by_cases hj : j.val < r
    · simp [Npoly, C, D, Maug, hj]
    · simp [Npoly, yR, Maug, hj]
  have hp_ne : p ≠ 0 := fun h0 => hdetN0 (by rw [← hp_eval0, h0, Polynomial.eval_zero])
  -- Show `Mtop.det = 0` because every column of `Mtop` lies in `range (B.submatrix rowIdx id)`
  -- whose rank is `≤ B.rank ≤ r < r + 1`.
  have hMtop_det : Mtop.det = 0 := by
    by_contra hne
    have hrank_top : r + 1 ≤ Mtop.rank := by
      have h := rank_ge_of_invertible_submatrix (M := Mtop) id id (by simpa using hne)
      exact h
    have hsub_range : LinearMap.range Mtop.mulVecLin ≤
        LinearMap.range (B.submatrix rowIdx id).mulVecLin := by
      rintro z ⟨x, rfl⟩
      refine ⟨(∑ t : Fin r, x t.castSucc • Pi.single (colIdx t) 1) + x (Fin.last r) • v, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_sum_single]
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Mtop, Matrix.of_apply, D, yR,
        y₀, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
        Matrix.submatrix_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      ring
    have hB_le : B.rank ≤ r := by
      have h := hmax 0 1
      simpa using h
    have hsub_rank : Mtop.rank ≤ B.rank :=
      (Submodule.finrank_mono hsub_range).trans (Matrix.rank_submatrix_le B rowIdx id)
    omega
  -- Therefore `p.coeff r = 0`, so `p.natDegree ≤ r - 1` (since `r ≥ 1`),
  -- hence `(X * p).natDegree ≤ r`.
  have hp_deg_lt : p.natDegree < r := by
    have hle : p.natDegree ≤ r := hp_deg_le
    refine lt_of_le_of_ne hle fun heq => ?_
    have hlead : p.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, heq, hp_top, hMtop_det]
    exact hp_ne (Polynomial.leadingCoeff_eq_zero.mp hlead)
  have hXp_ne : Polynomial.X * p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hp_ne
  have hXp_deg : (Polynomial.X * p).natDegree + 1 ≤ r + 1 := by
    have h := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := p)
    simp only [Polynomial.natDegree_X] at h
    omega
  -- By `HasCardGe F (r + 1)`, pick `c : F` with `c ≠ 0` and `p.eval c ≠ 0`.
  obtain ⟨c, hc_eval⟩ := exists_eval_ne_zero_of_hasCardGe hXp_ne (hcard.mono hXp_deg)
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hc_eval
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul hc_eval
  have hpc_ne : p.eval c ≠ 0 := right_ne_zero_of_mul hc_eval
  -- Evaluate at `M_c := A + c • B` and build the `m × (r + 1)` matrix `Kc` of columns in `range M_c`.
  let Mc : Matrix (Fin m) (Fin n) F := A + c • B
  let wVec : Fin n → F := ∑ j : Fin (k + 1), ((-c) ^ j.val) • u j
  have hMc_w : Mc.mulVec wVec = ((-1 : F) ^ k * c ^ (k + 1)) • y₀ := by
    have h := wong_chain_pencil_eval A B u hu0 hstep c
    simpa [Mc, wVec, y₀, hlast] using h
  let Kc : Matrix (Fin m) (Fin (r + 1)) F := Matrix.of fun i j =>
    if hj : j.val < r then Mc i (colIdx ⟨j.val, hj⟩) else Mc.mulVec wVec i
  have hKc_range : LinearMap.range Kc.mulVecLin ≤ LinearMap.range Mc.mulVecLin := by
    rintro z ⟨x, rfl⟩
    refine ⟨(∑ t : Fin r, x t.castSucc • Pi.single (colIdx t) 1) + x (Fin.last r) • wVec, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_sum_single]
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Kc, Matrix.of_apply,
      Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  -- Compute `det(Kc.submatrix rowIdx id) = ((-1)^k * c^(k+1)) * p.eval c ≠ 0`.
  let Nc : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Npoly.map (Polynomial.evalRingHom c)
  have hKc_sub : Kc.submatrix rowIdx id =
      Nc.updateCol (Fin.last r) (((-1 : F) ^ k * c ^ (k + 1)) • fun i => Nc i (Fin.last r)) := by
    ext i j
    by_cases hj : j = Fin.last r
    · subst hj
      simp [Kc, Nc, Npoly, yR, hMc_w, Matrix.updateCol_self]
    · have hlt : j.val < r := by
        have := j.isLt
        have hne : j.val ≠ r := fun hv => hj (Fin.ext hv)
        omega
      simp [Kc, Nc, Npoly, C, D, Mc, hlt, Matrix.updateCol_ne hj]
      ring
  have hdet_Kc : (Kc.submatrix rowIdx id).det ≠ 0 := by
    rw [hKc_sub, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    have hNc_det : Nc.det = p.eval c := (eval_det_poly Npoly c).symm
    rw [hNc_det]
    have hsc : ((-1 : F) ^ k * c ^ (k + 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero (k + 1) hc_ne)
    exact mul_ne_zero hsc hpc_ne
  have hKc_rank : r + 1 ≤ Kc.rank := rank_ge_of_invertible_submatrix rowIdx id hdet_Kc
  have hMc_rank : r + 1 ≤ Mc.rank := hKc_rank.trans (Submodule.finrank_mono hKc_range)
  have hMc_le : Mc.rank ≤ r := by
    have h := hmax 1 c
    simpa [Mc] using h
  omega

/-- **Lemma 7 (`|F| ≥ A.rank + 2` form):** Convenience specialization matching the direct
column-scaling degree bound `≤ A.rank` (implied by `lem7_nec_sharp`). -/
theorem lem7_wong_pencil_iff_rank_add_two {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) (hcard : HasCardGe F (A.rank + 2)) :
    (∀ (α β : F), (α • A + β • B).rank ≤ A.rank) ↔
      ∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin := by
  constructor
  · intro hmax k _
    exact lem7_nec_sharp hmax (hcard.mono (by omega)) k
  · intro hwong
    exact lem7_suff fun k hk => ((wongImg_le_range_tfae A B).2.2.mp hwong) k

/-- **Lemma 7 (Li–Qiao 2017 / IKQS 2015 Lemma 12, Paper Statement under `|F| > min(m, n)`):**
Given `A, B ∈ M(m × n, F)` with `HasCardGe F (min m n + 1)`, `A` has maximal rank in
`span {A, B}` if and only if `B (A⁻¹ B)^k ker(A) ⊆ im(A)` for all `k ∈ {0, ..., m}`. -/
theorem lem7_wong_pencil_iff {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) (hcard : HasCardGe F (min m n + 1)) :
    (∀ (α β : F), (α • A + β • B).rank ≤ A.rank) ↔
      ∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin := by
  have hle : A.rank + 1 ≤ min m n + 1 := Nat.add_le_add_right (matrix_rank_le_min A) 1
  constructor
  · intro hmax k _
    exact lem7_nec_sharp hmax (hcard.mono hle) k
  · intro hwong
    exact lem7_suff fun k hk => ((wongImg_le_range_tfae A B).2.2.mp hwong) k

/-- **Atkinson–Stephens (1978) 2-Dimensional Shrunk-Subspace Rank Formula (Section 2.1.2):**
For any matrix space `𝒜 = span {A, B} ≤ M(m × n, F)` over a field with `|F| > min(m, n)`,
there exists a subspace `V ≤ F^n` achieving `spaceRank 𝒜 + dim V = n + dim 𝒜(V)`. -/
theorem atkinson_stephens_two_dim_shrunk {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) (hcard : HasCardGe F (min m n + 1)) :
    let 𝒜 : RectMatSpace F m n := Submodule.span F {A, B}
    ∃ V : Submodule F (Fin n → F),
      spaceRank 𝒜 + Module.finrank F V = n + Module.finrank F (spaceImage 𝒜 V) := by
  intro 𝒜
  obtain ⟨M₀, hM₀, hM₀_rank⟩ := exists_mem_rank_eq_spaceRank 𝒜
  have hspan_mem : ∀ X ∈ 𝒜, ∃ α β : F, X = α • A + β • B := by
    intro X hX
    rw [Submodule.mem_span_pair] at hX
    obtain ⟨α, β, rfl⟩ := hX
    exact ⟨α, β, rfl⟩
  -- For any `M₁ ∈ 𝒜`, `M₀` has maximal rank in `span {M₀, M₁}`.
  -- Express `𝒜` as `span {M₀, M₁}` where `M₁ = A` or `M₁ = B` (or `M₁ = 0`).
  have hM₀_wong : ∀ X ∈ 𝒜, ∀ k : ℕ, wongImg M₀ X k ≤ LinearMap.range M₀.mulVecLin := by
    intro X hX k
    refine lem7_nec_sharp (fun α β => ?_)
      (hcard.mono (Nat.add_le_add_right (matrix_rank_le_min M₀) 1)) k
    rw [hM₀_rank]
    exact rank_le_spaceRank (𝒜.add_mem (𝒜.smul_mem α hM₀) (𝒜.smul_mem β hX))
  -- Pick `M₁` such that `𝒜 = span {M₀, M₁}`: either `A ∉ span {M₀}` or `B ∉ span {M₀}` or `𝒜 = span {M₀}`.
  have hex_gen : ∃ M₁ ∈ 𝒜, 𝒜 = Submodule.span F {M₀, M₁} := by
    by_cases hA_sp : A ∈ Submodule.span F ({M₀} : Set _)
    · refine ⟨B, Submodule.subset_span (by simp), le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro X hX
        rcases hX with rfl | rfl
        · exact Submodule.span_mono (by simp) hA_sp
        · exact Submodule.subset_span (by simp)
      · rw [Submodule.span_le]
        intro X hX
        rcases hX with rfl | rfl
        · exact hM₀
        · exact Submodule.subset_span (by simp)
    · -- Since `M₀ = α A + β B` and `A ∉ span {M₀}`, if `β = 0` then `M₀ = α A` with `α = 0`,
      -- wait: `M₀ = 0` implies `𝒜 = ⊥`, handled if `B ∈ span {M₀}`? Let's split on `β = 0`.
      obtain ⟨α, β, hM₀_eq⟩ := hspan_mem M₀ hM₀
      by_cases hβ : β = 0
      · subst hβ
        simp only [zero_smul, add_zero] at hM₀_eq
        by_cases hα : α = 0
        · subst hα
          simp only [zero_smul] at hM₀_eq
          -- `M₀ = 0`, so `spaceRank 𝒜 = 0`, so `A = 0`, contradicting `A ∉ span {M₀}`.
          exfalso
          apply hA_sp
          have hAr : A.rank = 0 := by
            have := rank_le_spaceRank (Submodule.subset_span (by simp : A ∈ ({A, B} : Set _)))
            rw [← hM₀_rank, hM₀_eq, show (0 : Matrix (Fin m) (Fin n) F).rank = 0 by simp [Matrix.rank]] at this
            omega
          have hA0 : A = 0 := by
            have hrange0 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hAr
            ext i j
            have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
            rw [hrange0, Submodule.mem_bot] at hmem
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hmem i
          rw [hA0]; exact Submodule.zero_mem _
        · exfalso
          apply hA_sp
          rw [Submodule.mem_span_singleton]
          refine ⟨α⁻¹, ?_⟩
          rw [hM₀_eq, smul_smul, inv_mul_cancel₀ hα, one_smul]
      · refine ⟨A, Submodule.subset_span (by simp), le_antisymm ?_ ?_⟩
        · rw [Submodule.span_le]
          intro X hX
          rcases hX with rfl | rfl
          · exact Submodule.subset_span (by simp)
          · change X ∈ Submodule.span F {M₀, A}
            rw [Submodule.mem_span_pair]
            refine ⟨β⁻¹, -(β⁻¹ * α), ?_⟩
            rw [hM₀_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
            ext i j; simp
        · rw [Submodule.span_le]
          intro X hX
          rcases hX with rfl | rfl
          · exact hM₀
          · exact Submodule.subset_span (by simp)
  obtain ⟨M₁, hM₁, h𝒜_eq⟩ := hex_gen
  have hstab := (wongImg_all_of_le_rank fun k _ => hM₀_wong M₁ hM₁ k).1
  let U : Submodule F (Fin m → F) := wongImgChain M₀ M₁ M₀.rank
  let V : Submodule F (Fin n → F) := Submodule.comap M₀.mulVecLin U
  have hU_le : U ≤ LinearMap.range M₀.mulVecLin := by
    change wongImgChain M₀ M₁ M₀.rank ≤ LinearMap.range M₀.mulVecLin
    cases hr : M₀.rank with
    | zero => exact bot_le
    | succ r' => exact hM₀_wong M₁ hM₁ r'
  have hM₁V : Submodule.map M₁.mulVecLin V ≤ U := by
    have hrec : wongImgChain M₀ M₁ (M₀.rank + 1) =
        Submodule.map M₁.mulVecLin (Submodule.comap M₀.mulVecLin U) := by
      change wongImgChain M₀ M₁ (M₀.rank + 1) =
        Submodule.map M₁.mulVecLin (Submodule.comap M₀.mulVecLin (wongImgChain M₀ M₁ M₀.rank))
      cases hr : M₀.rank with
      | zero => simp [wongImgChain, wongImg_zero]
      | succ r' => rfl
    rw [← hrec, ← hstab]
  have h𝒜V : spaceImage 𝒜 V ≤ U := by
    refine iSup_le fun ⟨X, hX⟩ => ?_
    rw [h𝒜_eq, Submodule.mem_span_pair] at hX
    obtain ⟨α, β, rfl⟩ := hX
    rintro y ⟨v, hv, rfl⟩
    have hEq : (α • M₀ + β • M₁).mulVecLin v = α • M₀.mulVecLin v + β • M₁.mulVecLin v := by simp
    rw [hEq]
    exact U.add_mem (U.smul_mem α hv) (U.smul_mem β (hM₁V ⟨v, hv, rfl⟩))
  -- Rank-nullity on `M₀|_V : V →ₗ[F] U` gives `finrank V + M₀.rank = finrank U + n`.
  let L : V →ₗ[F] U :=
    { toFun := fun x => ⟨M₀.mulVec x.1, x.2⟩
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective L := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hU_le hy
    exact ⟨⟨x, by show M₀.mulVecLin x ∈ U; rw [hx]; exact hy⟩, Subtype.ext hx⟩
  have hker_sub : LinearMap.ker M₀.mulVecLin ≤ V := by
    intro x hx; show M₀.mulVecLin x ∈ U; rw [LinearMap.mem_ker.mp hx]; exact U.zero_mem
  let kerEquiv : LinearMap.ker L ≃ₗ[F] LinearMap.ker M₀.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun v => ⟨⟨v.1, hker_sub v.2⟩, Subtype.ext v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrnL := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, kerEquiv.finrank_eq] at hrnL
  have hrn0 := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn0
  have hrM₀ : M₀.rank = Module.finrank F (LinearMap.range M₀.mulVecLin) := rfl
  have hle1 := spaceRank_add_finrank_le 𝒜 V
  have hle2 : Module.finrank F (spaceImage 𝒜 V) ≤ Module.finrank F U :=
    Submodule.finrank_mono h𝒜V
  refine ⟨V, ?_⟩
  omega

/-- First generator `diag(1, 1, 0)` of the sharp `GF(2)` Lemma 7 / `RNS` / `RND` counterexample. -/
def gf2DiagA : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.diagonal ![1, 1, 0]

/-- Second generator `diag(1, 0, 1)` of the sharp `GF(2)` Lemma 7 / `RNS` / `RND` counterexample. -/
def gf2DiagB : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.diagonal ![1, 0, 1]

/-- The `2`-dimensional matrix space `span_{GF(2)} {diag(1,1,0), diag(1,0,1)} ≤ M(3 × 3, GF(2))`. -/
def gf2DiagSpace : RectMatSpace (ZMod 2) 3 3 :=
  Submodule.span (ZMod 2) {gf2DiagA, gf2DiagB}

/-- **Sharp `GF(2)` Counterexample to Lemma 7, `𝒜 ⊆ RNS(𝒜)`, and `𝒜 ⊆ RND(𝒜)`:**
Over `ZMod 2` (`|F| = 2 ≤ rk(𝒜) = 2`), `gf2DiagA` has maximal rank `2` in `gf2DiagSpace`,
yet `gf2DiagB *ᵥ e_2 = e_2 ∉ im(gf2DiagA)`, so `gf2DiagB ∉ RND(gf2DiagSpace)` and
`gf2DiagB ∉ RNS(gf2DiagSpace)`. -/
theorem gf2DiagSpace_counterexample :
    gf2DiagA.rank = 2 ∧
    spaceRank gf2DiagSpace = 2 ∧
    gf2DiagA ∈ regSet gf2DiagSpace ∧
    gf2DiagB ∈ gf2DiagSpace ∧
    gf2DiagB ∉ RND gf2DiagSpace ∧
    gf2DiagB ∉ RNS gf2DiagSpace := by
  have hArank_ge : 2 ≤ gf2DiagA.rank := by
    let r2 : Fin 2 → Fin 3 := fun i => ⟨i.val, by omega⟩
    apply rank_ge_of_invertible_submatrix r2 r2
    have hsub : gf2DiagA.submatrix r2 r2 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  have hArank_le : gf2DiagA.rank ≤ 2 := by
    have hker : (Pi.single (2 : Fin 3) (1 : ZMod 2)) ∈ LinearMap.ker gf2DiagA.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext i; fin_cases i <;> decide
    have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker gf2DiagA.mulVecLin) := by
      have h1 : Submodule.span (ZMod 2) {Pi.single (2 : Fin 3) (1 : ZMod 2)} ≤
          LinearMap.ker gf2DiagA.mulVecLin :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker)
      have hne : (Pi.single (2 : Fin 3) (1 : ZMod 2) : Fin 3 → ZMod 2) ≠ 0 := by decide
      have h2 := Submodule.finrank_mono h1
      rw [finrank_span_singleton hne] at h2
      exact h2
    have hrn := LinearMap.finrank_range_add_finrank_ker gf2DiagA.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Module.finrank (ZMod 2) (LinearMap.range gf2DiagA.mulVecLin) ≤ 2
    omega
  have hArank : gf2DiagA.rank = 2 := le_antisymm hArank_le hArank_ge
  have hsp_le : spaceRank gf2DiagSpace ≤ 2 := by
    rw [spaceRank_le_iff]
    intro M hM
    rw [gf2DiagSpace, Submodule.mem_span_pair] at hM
    obtain ⟨α, β, rfl⟩ := hM
    have hker_ex : ∃ v : Fin 3 → ZMod 2, v ≠ 0 ∧ (α • gf2DiagA + β • gf2DiagB).mulVec v = 0 := by
      fin_cases α <;> fin_cases β
      · exact ⟨Pi.single 0 1, by decide, by ext i; fin_cases i <;> decide⟩
      · exact ⟨Pi.single 1 1, by decide, by ext i; fin_cases i <;> decide⟩
      · exact ⟨Pi.single 2 1, by decide, by ext i; fin_cases i <;> decide⟩
      · exact ⟨Pi.single 0 1, by decide, by ext i; fin_cases i <;> decide⟩
    obtain ⟨v, hvne, hv0⟩ := hker_ex
    have h1 : Submodule.span (ZMod 2) {v} ≤ LinearMap.ker (α • gf2DiagA + β • gf2DiagB).mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0)
    have h2 := Submodule.finrank_mono h1
    rw [finrank_span_singleton hvne] at h2
    have hrn := LinearMap.finrank_range_add_finrank_ker (α • gf2DiagA + β • gf2DiagB).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Module.finrank (ZMod 2) (LinearMap.range (α • gf2DiagA + β • gf2DiagB).mulVecLin) ≤ 2
    omega
  have hAmem : gf2DiagA ∈ gf2DiagSpace := Submodule.subset_span (by simp)
  have hBmem : gf2DiagB ∈ gf2DiagSpace := Submodule.subset_span (by simp)
  have hsp : spaceRank gf2DiagSpace = 2 := by
    have hge := rank_le_spaceRank hAmem
    omega
  have hAreg : gf2DiagA ∈ regSet gf2DiagSpace := ⟨hAmem, by rw [hArank, hsp]⟩
  have hBnotRND : gf2DiagB ∉ RND gf2DiagSpace := by
    intro hB
    rw [mem_RND_iff] at hB
    have he2_ker : Pi.single (2 : Fin 3) (1 : ZMod 2) ∈ LinearMap.ker gf2DiagA.mulVecLin := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> decide
    obtain ⟨x, hx⟩ := hB gf2DiagA hAreg (Pi.single 2 1) he2_ker
    have h2 := congrFun hx 2
    have hL : (gf2DiagA.mulVecLin x) 2 = 0 := by
      simp [Matrix.mulVec, dotProduct, gf2DiagA, Fin.sum_univ_three]
    have hR : (gf2DiagB.mulVec (Pi.single 2 1)) 2 = 1 := by decide
    rw [hL, hR] at h2
    exact zero_ne_one h2
  refine ⟨hArank, hsp, hAreg, hBmem, hBnotRND, fun h => hBnotRND (rns_subset_rnd _ h)⟩

end PNP.LQ17MatrixSpaceWongCore
