/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovett's `GM-MDS` Zero-Pattern Theorem (`Lovett18GMMDSZeroPatternCore`)

This module formalizes zero patterns for generator matrices of linear codes, the Hall-type
admissibility condition, and a complete constructive proof of Lovett's `GM-MDS` theorem
(*FOCS '18*, `doi:10.1109/focs.2018.00027`; *SICOMP '21*, `doi:10.1137/20m1323345`; also
crediting Yildiz–Hassibi, *ITW '18*, `doi:10.1109/itw.2018.8613535` on Vandermonde `GM-MDS`
conditions over small fields).

## Attribution & Relation to Existing Formalizations

We explicitly credit `https://github.com/facebookresearch/atlas-lean`
(`CSLibExt/Coding/GMMDSZeroPatterns.lean`), which provides definitions-only declarations (`0`
proofs) for `GM-MDS` zero patterns. The definitions, lemmas, and full proofs here are
self-contained and proved without gaps, placeholders, or extra axioms.

## Main Results

1. **Zero Patterns, MDS Necessity, & Padding (`Section 1` – `Section 2`):**
   - Defines `ZeroPattern k n`, `commonZeros`, `IsHallAdmissible`, `RealizesZeroPattern`,
     `RealizesZeroPatternExact`, `IsMDSMatrix`, and rectangular Vandermonde matrices
     `vandermondeRect`.
   - Proves necessity (`mds_realizes_implies_hall`): any `k × n` MDS matrix over a field realizing
     a zero pattern `Z` forces `IsHallAdmissible Z`.
   - Proves the greedy padding theorem (`hall_pad_to_pred`): every Hall-admissible `k × n`
     zero pattern (`1 ≤ k ≤ n`) extends row-wise to a Hall-admissible zero pattern in which every
     row has exact cardinality `k - 1`.

2. **Lovett's Inductive Algebraic Determinant Proof & Field-Size Realization (`Section 3` – `Section 4`):**
   - Formalizes Lovett's inductive polynomial-vector condition `SatisfiesVStar k V` and proves
     `lovett_vstar_det_ne_zero` over `MvPolynomial (Fin n) F` for *every* field `F` (arbitrary
     characteristic) by well-founded induction on `(k, m, activeCount V)`.
   - Proves individual-degree multivariate non-vanishing (`mvPoly_ne_zero_exists_eval_ne_zero`)
     via `MvPolynomial.finSuccEquiv` and `MvPolynomial.degreeOf`.
   - Derives `lovett_gm_mds_theorem`: for every finite field `F` with `n + k - 1 ≤ |F|` and every
     Hall-admissible `Z` (`1 ≤ k ≤ n`), there exists an invertible `T` and injective evaluation
     points `α` such that `G = T * vandermondeRect k α` is MDS and realizes `Z` (plus
     `lovett_gm_mds_theorem_infinite` for infinite fields).

3. **Concrete `decide` Witnesses over `𝔽₁₁` (`Section 5`):**
   - Exhibits `zGood_3_6 = [{0, 1}, {2, 3}, {4, 5}]` over `ZMod 11`, proving admissibility, exact
     realization by an explicit `3 × 6` Vandermonde-transformed matrix `G_good_11`, and the MDS
     property via `decide`.
   - Exhibits `zBad_3_6 = [{0, 1}, {0, 1}, {4, 5}]`, proving Hall violation at `{0, 1}` and
     proving unconditionally that *every* `3 × 6` matrix realizing `zBad_3_6` over any field has a
     singular `(0, 1, 2)` minor (`zBad_3_6_forces_minor_012_zero`).
-/

namespace PNP.Lovett18GMMDS

open scoped Matrix

/-! ## Section 1: Zero Patterns, Hall Admissibility, & MDS Necessity -/

/-- A `k × n` zero pattern assigns to each row `i : Fin k` a set of coordinates `Z i ⊆ Fin n`
required to vanish in row `i` of a generator matrix. -/
abbrev ZeroPattern (k n : ℕ) : Type := Fin k → Finset (Fin n)

/-- Columns common to all rows in `I` under zero pattern `Z`. When `I = ∅`, every column is
vacuously included. -/
def commonZeros {k n : ℕ} (Z : ZeroPattern k n) (I : Finset (Fin k)) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∀ i ∈ I, j ∈ Z i

/-- Characterization of membership in `commonZeros Z I`. -/
@[simp]
theorem mem_commonZeros {k n : ℕ} {Z : ZeroPattern k n} {I : Finset (Fin k)} {j : Fin n} :
    j ∈ commonZeros Z I ↔ ∀ i ∈ I, j ∈ Z i := by
  simp [commonZeros]

/-- Common zero columns of a singleton row subset `{i}` equal `Z i`. -/
@[simp]
theorem commonZeros_singleton {k n : ℕ} (Z : ZeroPattern k n) (i : Fin k) :
    commonZeros Z {i} = Z i := by
  ext j
  simp [commonZeros]

/-- Common zero columns of `I ∪ J` equal `commonZeros Z I ∩ commonZeros Z J`. -/
theorem commonZeros_union {k n : ℕ} (Z : ZeroPattern k n) (I J : Finset (Fin k)) :
    commonZeros Z (I ∪ J) = commonZeros Z I ∩ commonZeros Z J := by
  ext j
  simp only [mem_commonZeros, Finset.mem_inter, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun ⟨hI, hJ⟩ i hi => hi.elim (hI i) (hJ i)⟩

/-- Union of `commonZeros Z I` and `commonZeros Z J` lies inside `commonZeros Z (I ∩ J)`. -/
theorem commonZeros_inter_superset {k n : ℕ} (Z : ZeroPattern k n) (I J : Finset (Fin k)) :
    commonZeros Z I ∪ commonZeros Z J ⊆ commonZeros Z (I ∩ J) := by
  intro j hj
  rw [Finset.mem_union, mem_commonZeros, mem_commonZeros] at hj
  rw [mem_commonZeros]
  intro i hi
  rw [Finset.mem_inter] at hi
  rcases hj with hI | hJ
  · exact hI i hi.1
  · exact hJ i hi.2

/-- Antitonicity of `commonZeros Z` under row-subset inclusion `I ⊆ J`. -/
theorem commonZeros_mono {k n : ℕ} (Z : ZeroPattern k n) {I J : Finset (Fin k)} (hIJ : I ⊆ J) :
    commonZeros Z J ⊆ commonZeros Z I := by
  intro j hj
  rw [mem_commonZeros] at hj ⊢
  exact fun i hi => hj i (hIJ hi)

/-- Supermodularity of `I ↦ |commonZeros Z I|`. -/
theorem card_commonZeros_supermodular {k n : ℕ} (Z : ZeroPattern k n) (I J : Finset (Fin k)) :
    (commonZeros Z I).card + (commonZeros Z J).card ≤
      (commonZeros Z (I ∪ J)).card + (commonZeros Z (I ∩ J)).card := by
  rw [commonZeros_union]
  have h1 := Finset.card_union_add_card_inter (commonZeros Z I) (commonZeros Z J)
  have h2 : (commonZeros Z I ∪ commonZeros Z J).card ≤ (commonZeros Z (I ∩ J)).card :=
    Finset.card_le_card (commonZeros_inter_superset Z I J)
  omega

/-- Hall-type admissibility condition for `GM-MDS`: for every nonempty row subset `I`,
`|I| + |⋂_{i ∈ I} Z i| ≤ k`. -/
def IsHallAdmissible {k n : ℕ} (Z : ZeroPattern k n) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → I.card + (commonZeros Z I).card ≤ k

instance decidableIsHallAdmissible {k n : ℕ} (Z : ZeroPattern k n) :
    Decidable (IsHallAdmissible Z) :=
  inferInstanceAs
    (Decidable (∀ I : Finset (Fin k), I.Nonempty → I.card + (commonZeros Z I).card ≤ k))

/-- A `k × n` matrix `G` realizes zero pattern `Z` if `G i j = 0` whenever `j ∈ Z i`. -/
def RealizesZeroPattern {F : Type*} [Zero F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (Z : ZeroPattern k n) : Prop :=
  ∀ i j, j ∈ Z i → G i j = 0

/-- Exact realization: `G i j = 0 ↔ j ∈ Z i`. -/
def RealizesZeroPatternExact {F : Type*} [Zero F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (Z : ZeroPattern k n) : Prop :=
  ∀ i j, G i j = 0 ↔ j ∈ Z i

/-- Exact zero-pattern realization implies weak zero-pattern realization. -/
theorem RealizesZeroPatternExact.to_realizes {F : Type*} [Zero F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {Z : ZeroPattern k n}
    (h : RealizesZeroPatternExact G Z) : RealizesZeroPattern G Z :=
  fun i j hj => (h i j).2 hj

/-- Subpattern monotonicity of `RealizesZeroPattern`. -/
theorem RealizesZeroPattern.mono {F : Type*} [Zero F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {Z Z' : ZeroPattern k n}
    (hG : RealizesZeroPattern G Z') (hsub : ∀ i, Z i ⊆ Z' i) : RealizesZeroPattern G Z :=
  fun i j hj => hG i j (hsub i hj)

/-- A `k × n` generator matrix `G` over a field `F` is MDS if `k ≤ n` and every `k × k` column
submatrix is nonsingular. -/
def IsMDSMatrix {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Prop :=
  k ≤ n ∧ ∀ c : Fin k ↪ Fin n, (G.submatrix id c).det ≠ 0

/-- Rectangular `k × n` Vandermonde matrix with `(i, j)` entry `(α j)^i`. -/
def vandermondeRect {F : Type*} [Semiring F] (k : ℕ) {n : ℕ} (α : Fin n → F) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => α j ^ (i : ℕ)

/-- Entry formula `vandermondeRect k α i j = α j ^ i.1`. -/
@[simp]
theorem vandermondeRect_apply {F : Type*} [Semiring F] (k : ℕ) {n : ℕ} (α : Fin n → F)
    (i : Fin k) (j : Fin n) : vandermondeRect k α i j = α j ^ (i : ℕ) := rfl

/-- Any rectangular Vandermonde matrix with distinct evaluation points is MDS. -/
theorem isMDSMatrix_vandermondeRect_of_injective {F : Type*} [Field F] {k n : ℕ}
    (hkn : k ≤ n) {α : Fin n → F} (hinj : Function.Injective α) :
    IsMDSMatrix (vandermondeRect k α) := by
  refine ⟨hkn, fun c => ?_⟩
  have hsub : (vandermondeRect k α).submatrix id c = (Matrix.vandermonde (α ∘ c))ᵀ := by
    ext i j
    simp [vandermondeRect, Matrix.vandermonde]
  rw [hsub, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  exact hinj.comp c.injective

/-- Left multiplication by an invertible `k × k` matrix preserves the MDS property. -/
theorem isMDSMatrix_mul_of_det_ne_zero {F : Type*} [Field F] {k n : ℕ}
    {T : Matrix (Fin k) (Fin k) F} {G : Matrix (Fin k) (Fin n) F}
    (hT : T.det ≠ 0) (hG : IsMDSMatrix G) : IsMDSMatrix (T * G) := by
  refine ⟨hG.1, fun c => ?_⟩
  have hmul : (T * G).submatrix id c = T * G.submatrix id c := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, Matrix.det_mul]
  exact mul_ne_zero hT (hG.2 c)

private theorem embedding_of_card_eq {n m : ℕ} {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ c : Fin m ↪ Fin n, ∀ j : Fin n, j ∈ S ↔ ∃ t : Fin m, c t = j := by
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hS])).symm
  refine ⟨⟨fun t => (e t).1, fun t₁ t₂ h => e.injective (Subtype.ext h)⟩, fun j => ?_⟩
  constructor
  · intro hj
    refine ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)⟩
  · rintro ⟨t, rfl⟩
    exact (e t).2

private theorem exists_superset_card_eq {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n))
    (hSk : S.card ≤ k) : ∃ T : Finset (Fin n), S ⊆ T ∧ T.card = k := by
  classical
  have hdiff : k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S ∪ U, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S U := Finset.disjoint_sdiff.mono_right hUsub
  rw [Finset.card_union_of_disjoint hdisj, hUcard]
  omega

/-- Necessity of Hall admissibility for realizing any MDS matrix over a field. -/
theorem mds_realizes_implies_hall {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {Z : ZeroPattern k n}
    (hMDS : IsMDSMatrix G) (hReal : RealizesZeroPattern G Z) : IsHallAdmissible Z := by
  classical
  intro I hI
  set J := commonZeros Z I
  by_contra hlt
  have hgt : k < I.card + J.card := Nat.lt_of_not_ge hlt
  by_cases hJk : k ≤ J.card
  · obtain ⟨S, hSJ, hSk⟩ := Finset.exists_subset_card_eq hJk
    obtain ⟨c, hc⟩ := embedding_of_card_eq hSk
    obtain ⟨i₀, hi₀⟩ := hI
    have hrow : ∀ t : Fin k, (G.submatrix id c) i₀ t = 0 := by
      intro t
      have htS : c t ∈ S := (hc (c t)).2 ⟨t, rfl⟩
      have htJ : c t ∈ J := hSJ htS
      exact hReal i₀ (c t) ((mem_commonZeros.mp htJ) i₀ hi₀)
    have hdet0 : (G.submatrix id c).det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hrow
    exact (hMDS.2 c) hdet0
  · have hJlt : J.card < k := Nat.lt_of_not_ge hJk
    obtain ⟨T, hJT, hTk⟩ := exists_superset_card_eq hMDS.1 J hJlt.le
    obtain ⟨c, hc⟩ := embedding_of_card_eq hTk
    let M : Matrix (Fin k) (Fin k) F := G.submatrix id c
    have hMdet : M.det ≠ 0 := hMDS.2 c
    let outside : Finset (Fin k) := Finset.univ.filter fun t => c t ∉ J
    let inside : Finset (Fin k) := Finset.univ.filter fun t => c t ∈ J
    have hpart : inside.card + outside.card = k := by
      simpa [inside, outside, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun t : Fin k => c t ∈ J)
    have hinside : inside.card = J.card := by
      have him : inside.image c = J := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, inside]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hj
          obtain ⟨t, rfl⟩ := (hc j).1 (hJT hj)
          exact ⟨t, hj, rfl⟩
      rw [← him, Finset.card_image_of_injective inside c.injective]
    have hout_lt : outside.card < I.card := by omega
    let restr : I → (outside → F) := fun ⟨i, _⟩ ⟨t, _⟩ => M i t
    have hdep : ¬ LinearIndependent F restr := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hsum, ⟨i₀, hne⟩⟩ := hdep
    let v : Fin k → F := fun i => if hi : i ∈ I then g ⟨i, hi⟩ else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have hi0 := congrFun h0 i₀.1
      simp only [v, i₀.2, ↓reduceDIte, Pi.zero_apply] at hi0
      exact hne hi0
    have hvmul : v ᵥ* M = 0 := by
      ext t
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hsplit : ∑ i : Fin k, v i * M i t = ∑ i ∈ I, v i * M i t := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ I)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), v i * M i t = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hni : i ∉ I := (Finset.mem_filter.mp hi).2
            simp [v, hni]
        rw [hz, add_zero]
        congr 1
        ext i
        simp
      rw [hsplit]
      by_cases ht : c t ∈ J
      · refine Finset.sum_eq_zero fun i hi => ?_
        have hMit : M i t = 0 := hReal i (c t) ((mem_commonZeros.mp ht) i hi)
        rw [hMit, mul_zero]
      · have htot : t ∈ outside := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
        have hcol := congrFun hsum ⟨t, htot⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, restr] at hcol
        rw [← Finset.sum_coe_sort I (fun i => v i * M i t)]
        have hsub_sum : ∑ i : I, v i.1 * M i.1 t = ∑ i : I, g i * M i.1 t :=
          Finset.sum_congr rfl fun i _ => by simp [v, i.2]
        rw [hsub_sum, hcol]
    exact hv_ne (Matrix.eq_zero_of_vecMul_eq_zero hMdet hvmul)

/-! ## Section 2: Hall-Admissible Padding Lemma (`hall_pad_to_pred`) -/

private theorem card_row_le_pred_of_hall {k n : ℕ} (hk : 1 ≤ k) {Z : ZeroPattern k n}
    (hZ : IsHallAdmissible Z) (i : Fin k) : (Z i).card ≤ k - 1 := by
  have h := hZ {i} (Finset.singleton_nonempty i)
  rw [Finset.card_singleton, commonZeros_singleton] at h
  omega

private theorem hall_update_iff {k n : ℕ} {Z : ZeroPattern k n} (hZ : IsHallAdmissible Z)
    (i₀ : Fin k) (j : Fin n) :
    IsHallAdmissible (Function.update Z i₀ (insert j (Z i₀))) ↔
      ∀ I : Finset (Fin k), i₀ ∈ I → (∀ i ∈ I.erase i₀, j ∈ Z i) → j ∉ Z i₀ →
        I.card + (commonZeros Z I).card < k := by
  classical
  let Z' := Function.update Z i₀ (insert j (Z i₀))
  have hsub : ∀ I : Finset (Fin k),
      commonZeros Z' I =
        if i₀ ∈ I ∧ ∀ i ∈ I.erase i₀, j ∈ Z i then insert j (commonZeros Z I)
        else commonZeros Z I := by
    intro I
    ext x
    split_ifs with hcond
    · simp only [mem_commonZeros, Finset.mem_insert, Z']
      constructor
      · intro hx
        by_cases hxj : x = j
        · exact Or.inl hxj
        · right
          intro i hi
          have hxi := hx i hi
          by_cases hii₀ : i = i₀
          · subst hii₀
            simp only [Function.update_self, Finset.mem_insert] at hxi
            exact hxi.resolve_left hxj
          · simpa [Function.update_of_ne hii₀] using hxi
      · rintro (rfl | hx) i hi
        · by_cases hii₀ : i = i₀
          · subst hii₀; simp
          · rw [Function.update_of_ne hii₀]
            exact hcond.2 i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
        · by_cases hii₀ : i = i₀
          · subst hii₀; simp [hx i hi]
          · simpa [Function.update_of_ne hii₀] using hx i hi
    · simp only [mem_commonZeros, Z']
      constructor
      · intro hx i hi
        have hxi := hx i hi
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp only [Function.update_self, Finset.mem_insert] at hxi
          rcases hxi with rfl | hxZ
          · exfalso
            apply hcond
            refine ⟨hi, fun i' hi' => ?_⟩
            have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
            have hi'I : i' ∈ I := (Finset.mem_erase.mp hi').2
            simpa [Function.update_of_ne hne] using hx i' hi'I
          · exact hxZ
        · simpa [Function.update_of_ne hii₀] using hxi
      · intro hx i hi
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [hx i hi]
        · simpa [Function.update_of_ne hii₀] using hx i hi
  constructor
  · intro hZ' I hi₀ hrest hnot
    have hne : I.Nonempty := ⟨i₀, hi₀⟩
    have hle := hZ' I hne
    rw [hsub I] at hle
    split_ifs at hle with hcond
    · have hjnot : j ∉ commonZeros Z I := fun hj => hnot ((mem_commonZeros.mp hj) i₀ hi₀)
      rw [Finset.card_insert_of_notMem hjnot] at hle
      omega
    · exact absurd ⟨hi₀, hrest⟩ hcond
  · intro h I hI
    rw [hsub I]
    split_ifs with hcond
    · by_cases hj : j ∈ Z i₀
      · have hjcom : j ∈ commonZeros Z I := by
          rw [mem_commonZeros]
          intro i hi
          by_cases hii₀ : i = i₀
          · subst hii₀; exact hj
          · exact hcond.2 i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
        rw [Finset.insert_eq_of_mem hjcom]
        exact hZ I hI
      · have hjnot : j ∉ commonZeros Z I := fun hjc => hj ((mem_commonZeros.mp hjc) i₀ hcond.1)
        rw [Finset.card_insert_of_notMem hjnot]
        exact Nat.succ_le_of_lt (h I hcond.1 hcond.2 hj)
    · exact hZ I hI

private theorem hall_pad_step {k n : ℕ} (hkn : k ≤ n) {Z : ZeroPattern k n}
    (hZ : IsHallAdmissible Z) {i₀ : Fin k} (hsmall : (Z i₀).card < k - 1) :
    ∃ j : Fin n, j ∉ Z i₀ ∧ IsHallAdmissible (Function.update Z i₀ (insert j (Z i₀))) := by
  classical
  let Bad : Finset (Fin n) := Finset.univ.filter fun j =>
    j ∉ Z i₀ ∧ ¬ IsHallAdmissible (Function.update Z i₀ (insert j (Z i₀)))
  have hBad_card : Bad.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    by_contra hne
    rw [Finset.mem_filter] at hj₁ hj₂
    obtain ⟨_, hnot₁, hbad₁⟩ := hj₁
    obtain ⟨_, hnot₂, hbad₂⟩ := hj₂
    rw [hall_update_iff hZ i₀ j₁] at hbad₁
    rw [hall_update_iff hZ i₀ j₂] at hbad₂
    push Not at hbad₁ hbad₂
    obtain ⟨I₁, hi₁, hrest₁, _, htight₁'⟩ := hbad₁
    obtain ⟨I₂, hi₂, hrest₂, _, htight₂'⟩ := hbad₂
    have htight₁ : I₁.card + (commonZeros Z I₁).card = k :=
      le_antisymm (hZ I₁ ⟨i₀, hi₁⟩) htight₁'
    have htight₂ : I₂.card + (commonZeros Z I₂).card = k :=
      le_antisymm (hZ I₂ ⟨i₀, hi₂⟩) htight₂'
    let I₁' := I₁.erase i₀
    let I₂' := I₂.erase i₀
    by_cases hK : (I₁' ∩ I₂').Nonempty
    · have hUnon : (I₁ ∪ I₂).Nonempty := ⟨i₀, Finset.mem_union_left _ hi₁⟩
      have hInon : (I₁ ∩ I₂).Nonempty := ⟨i₀, Finset.mem_inter.mpr ⟨hi₁, hi₂⟩⟩
      have hUle := hZ (I₁ ∪ I₂) hUnon
      have hIle := hZ (I₁ ∩ I₂) hInon
      have hcardI := Finset.card_union_add_card_inter I₁ I₂
      have hsup := card_commonZeros_supermodular Z I₁ I₂
      have hItight : (I₁ ∩ I₂).card + (commonZeros Z (I₁ ∩ I₂)).card = k := by omega
      let K := (I₁ ∩ I₂).erase i₀
      have hKeq : K = I₁' ∩ I₂' := by
        ext i; simp [K, I₁', I₂', Finset.mem_erase, Finset.mem_inter]; tauto
      have hKnon : K.Nonempty := hKeq ▸ hK
      have hj₁K : j₁ ∈ commonZeros Z K := by
        rw [mem_commonZeros]
        intro i hi
        have hi' : i ∈ I₁' := (Finset.mem_inter.mp (hKeq ▸ hi)).1
        exact hrest₁ i hi'
      have hj₂K : j₂ ∈ commonZeros Z K := by
        rw [mem_commonZeros]
        intro i hi
        have hi' : i ∈ I₂' := (Finset.mem_inter.mp (hKeq ▸ hi)).2
        exact hrest₂ i hi'
      have hj₁not : j₁ ∉ commonZeros Z (I₁ ∩ I₂) :=
        fun h => hnot₁ ((mem_commonZeros.mp h) i₀ (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩))
      have hj₂not : j₂ ∉ commonZeros Z (I₁ ∩ I₂) :=
        fun h => hnot₂ ((mem_commonZeros.mp h) i₀ (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩))
      have hKsub : insert j₁ (insert j₂ (commonZeros Z (I₁ ∩ I₂))) ⊆ commonZeros Z K := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj₁K
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hj₂K
          · exact commonZeros_mono Z (Finset.erase_subset i₀ (I₁ ∩ I₂)) hx''
      have hKcard_le := Finset.card_le_card hKsub
      rw [Finset.card_insert_of_notMem (by simp [hne, hj₁not]),
        Finset.card_insert_of_notMem hj₂not] at hKcard_le
      have hKerase : K.card + 1 = (I₁ ∩ I₂).card :=
        Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩)
      have hKhall := hZ K hKnon
      omega
    · have hdisj : Disjoint I₁' I₂' := Finset.not_nonempty_iff_eq_empty.mp hK |> fun h =>
        Finset.disjoint_iff_inter_eq_empty.mpr h
      have hI₁_eq : I₁ = insert i₀ I₁' := (Finset.insert_erase hi₁).symm
      have hI₂_eq : I₂ = insert i₀ I₂' := (Finset.insert_erase hi₂).symm
      have hU_eq : I₁ ∪ I₂ = insert i₀ (I₁' ∪ I₂') := by
        rw [hI₁_eq, hI₂_eq, Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      have hI₁_card : I₁.card = I₁'.card + 1 := (Finset.card_erase_add_one hi₁).symm
      have hI₂_card : I₂.card = I₂'.card + 1 := (Finset.card_erase_add_one hi₂).symm
      have hi₀_not : i₀ ∉ I₁' ∪ I₂' := by simp [I₁', I₂']
      have hU_card : (I₁ ∪ I₂).card = I₁'.card + I₂'.card + 1 := by
        rw [hU_eq, Finset.card_insert_of_notMem hi₀_not, Finset.card_union_of_disjoint hdisj]
      have hCsub : commonZeros Z I₁ ∪ commonZeros Z I₂ ⊆ Z i₀ := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact (mem_commonZeros.mp hx₁) i₀ hi₁
        · exact (mem_commonZeros.mp hx₂) i₀ hi₂
      have hCunion_le : (commonZeros Z I₁ ∪ commonZeros Z I₂).card ≤ (Z i₀).card :=
        Finset.card_le_card hCsub
      have hU_inter := Finset.card_union_add_card_inter (commonZeros Z I₁) (commonZeros Z I₂)
      rw [← commonZeros_union] at hU_inter
      have hUnon : (I₁ ∪ I₂).Nonempty := ⟨i₀, Finset.mem_union_left _ hi₁⟩
      have hUhall := hZ (I₁ ∪ I₂) hUnon
      omega
  have havail : 1 ≤ ((Finset.univ \ Z i₀) \ Bad).card := by
    have h1 : (Finset.univ \ Z i₀).card = n - (Z i₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ \ Z i₀).card ≤ ((Finset.univ \ Z i₀) \ Bad).card + Bad.card :=
      Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp havail
  rw [Finset.mem_sdiff, Finset.mem_sdiff] at hj
  refine ⟨j, hj.1.2, ?_⟩
  by_contra hbad
  exact hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1.2, hbad⟩)

private theorem hall_pad_aux {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ d : ℕ, ∀ Z : ZeroPattern k n, IsHallAdmissible Z →
      (∑ i : Fin k, (k - 1 - (Z i).card)) = d →
      ∃ Z' : ZeroPattern k n, (∀ i, Z i ⊆ Z' i) ∧ (∀ i, (Z' i).card = k - 1) ∧
        IsHallAdmissible Z' := by
  intro d
  induction d with
  | zero =>
      intro Z hZ hd
      refine ⟨Z, fun _ => Finset.Subset.rfl, fun i => ?_, hZ⟩
      have hle := card_row_le_pred_of_hall hk hZ i
      have hi0 : k - 1 - (Z i).card = 0 := Finset.sum_eq_zero_iff.mp hd i (Finset.mem_univ i)
      omega
  | succ d ih =>
      intro Z hZ hd
      have hex : ∃ i₀ : Fin k, (Z i₀).card < k - 1 := by
        by_contra hall
        push Not at hall
        have hsum0 : (∑ i : Fin k, (k - 1 - (Z i).card)) = 0 :=
          Finset.sum_eq_zero fun i _ => by have := hall i; omega
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨j, hjnot, hZ'⟩ := hall_pad_step hkn hZ hi₀
      let Z₁ := Function.update Z i₀ (insert j (Z i₀))
      have hd₁ : (∑ i : Fin k, (k - 1 - (Z₁ i).card)) = d := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => k - 1 - (Z i).card)
          (Finset.mem_univ i₀)
        have hsplit₁ := Finset.add_sum_erase Finset.univ (fun i => k - 1 - (Z₁ i).card)
          (Finset.mem_univ i₀)
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (k - 1 - (Z₁ i).card) =
            ∑ i ∈ Finset.univ.erase i₀, (k - 1 - (Z i).card) :=
          Finset.sum_congr rfl fun i hi => by
            simp [Z₁, Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hi₀_card : (Z₁ i₀).card = (Z i₀).card + 1 := by
          simp [Z₁, Finset.card_insert_of_notMem hjnot]
        omega
      obtain ⟨Z', hsub', hcard', hhall'⟩ := ih Z₁ hZ' hd₁
      refine ⟨Z', fun i => ?_, hcard', hhall'⟩
      refine Finset.Subset.trans ?_ (hsub' i)
      by_cases hii₀ : i = i₀
      · subst hii₀; simp [Z₁, Finset.subset_insert]
      · simp [Z₁, Function.update_of_ne hii₀]

/-- **Hall-Admissible Padding Theorem:** Every Hall-admissible `k × n` zero pattern (`1 ≤ k ≤ n`)
extends row-wise to a Hall-admissible pattern in which every row has exact cardinality `k - 1`. -/
theorem hall_pad_to_pred {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {Z : ZeroPattern k n}
    (hZ : IsHallAdmissible Z) :
    ∃ Z' : ZeroPattern k n, (∀ i, Z i ⊆ Z' i) ∧ (∀ i, (Z' i).card = k - 1) ∧
      IsHallAdmissible Z' :=
  hall_pad_aux hk hkn (∑ i : Fin k, (k - 1 - (Z i).card)) Z hZ rfl

/-! ## Section 3: Lovett's Polynomial Matrix Theorem (`SatisfiesVStar`) -/

/-- Total weight `∑ j, v j` of a nonnegative exponent vector `v : Fin n → ℕ`. -/
def rowWeight {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ j : Fin n, v j

/-- Count of interior coordinates `j < n - 1` where at least one row vector is nonzero. -/
def activeCount {m n : ℕ} (V : Fin m → (Fin n → ℕ)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.1 + 1 < n ∧ ∃ i : Fin m, V i j ≠ 0).card

/-- Lovett's inductive `V*(k)` condition on `m` exponent vectors `V : Fin m → Fin n → ℕ`:
1. Every vector has total weight at most `k - 1`.
2. Every coordinate strictly before the last (`j < n - 1`) has exponent at most `1`.
3. For every nonempty subset `I`, `∑_{i ∈ I} (k - |V i|) + ∑_j min_{i ∈ I} (V i j) ≤ k`.
4. Total row multiplicity sums to `k`. -/
structure SatisfiesVStar {m n : ℕ} (k : ℕ) (V : Fin m → (Fin n → ℕ)) : Prop where
  rowWeight_le : ∀ i : Fin m, rowWeight (V i) ≤ k - 1
  interior_le_one : ∀ i : Fin m, ∀ j : Fin n, j.1 + 1 < n → V i j ≤ 1
  hall_cond : ∀ I : Finset (Fin m), (hI : I.Nonempty) →
    (∑ i ∈ I, (k - rowWeight (V i))) + (∑ j : Fin n, I.inf' hI (fun i => V i j)) ≤ k
  total_gap : (∑ i : Fin m, (k - rowWeight (V i))) = k

/-- Univariate polynomial in `(MvPolynomial (Fin n) F)[X]` attached to exponent vector `v` and
power `X^e`: `X^e * ∏_j (X - X_j)^{v j}`. -/
noncomputable def rowPoly (F : Type*) [CommRing F] {n : ℕ} (v : Fin n → ℕ) (e : ℕ) :
    Polynomial (MvPolynomial (Fin n) F) :=
  Polynomial.X ^ e *
    ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j)

/-- Specialized univariate polynomial obtained by setting the last variable `X_{n-1} ↦ 0`:
`X^{e + v_{n-1}} * ∏_{j < n - 1} (X - X_j)^{v_j}`. -/
noncomputable def rowPolySpec (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (e : ℕ) : Polynomial (MvPolynomial (Fin n) F) :=
  Polynomial.X ^ (e + v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) *
    ∏ j ∈ Finset.univ.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
      (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j)

/-- Ordered list of `k` polynomials `(i, e)` associated with `V : Fin m → (Fin n → ℕ)`. -/
noncomputable def vstarPolyList (F : Type*) [CommRing F] (k : ℕ) {m n : ℕ}
    (V : Fin m → (Fin n → ℕ)) : List (Polynomial (MvPolynomial (Fin n) F)) :=
  (List.finRange m).flatMap fun i =>
    (List.range (k - rowWeight (V i))).map fun e => rowPoly F (V i) e

/-- Ordered list of `k` specialized polynomials (`X_{n-1} = 0`) associated with `V`. -/
noncomputable def vstarSpecPolyList (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (k : ℕ)
    {m : ℕ} (V : Fin m → (Fin n → ℕ)) : List (Polynomial (MvPolynomial (Fin n) F)) :=
  (List.finRange m).flatMap fun i =>
    (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e

/-- Length of `vstarPolyList F k V` equals `k` under the partition gap sum condition. -/
theorem vstarPolyList_length (F : Type*) [CommRing F] {k m n : ℕ}
    {V : Fin m → (Fin n → ℕ)} (hgap : (∑ i : Fin m, (k - rowWeight (V i))) = k) :
    (vstarPolyList F k V).length = k := by
  simp only [vstarPolyList, List.length_flatMap, List.length_map, List.length_range]
  rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  exact hgap

/-- Length of `vstarSpecPolyList F hn k V` equals `k` under the partition gap sum condition. -/
theorem vstarSpecPolyList_length (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) {k m : ℕ}
    {V : Fin m → (Fin n → ℕ)} (hgap : (∑ i : Fin m, (k - rowWeight (V i))) = k) :
    (vstarSpecPolyList F hn k V).length = k := by
  simp only [vstarSpecPolyList, List.length_flatMap, List.length_map, List.length_range]
  rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  exact hgap

/-- Coefficient matrix `k × k` of a length-`k` list of polynomials over `R`. -/
def polyListMatrix {R : Type*} [CommRing R] (k : ℕ) (l : List (Polynomial R))
    (hl : l.length = k) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c => (l[r.1]'(hl ▸ r.isLt)).coeff c.1

private theorem natDegree_rowPolySpec_le (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (e : ℕ) : (rowPolySpec F hn v e).natDegree ≤ e + rowWeight v := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have h1 : (rowPolySpec F hn v e).natDegree ≤
      (Polynomial.X ^ (e + v last) : Polynomial (MvPolynomial (Fin n) F)).natDegree +
        Polynomial.natDegree (∏ j ∈ Finset.univ.erase last,
          (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j) :
          Polynomial (MvPolynomial (Fin n) F)) :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.X ^ (e + v last) : Polynomial (MvPolynomial (Fin n) F)).natDegree ≤
      e + v last :=
    calc (Polynomial.X ^ (e + v last) : Polynomial (MvPolynomial (Fin n) F)).natDegree
        ≤ (e + v last) * (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (e + v last) * 1 := Nat.mul_le_mul_left _ Polynomial.natDegree_X_le
      _ = e + v last := mul_one _
  have h3 : (∏ j ∈ Finset.univ.erase last,
      (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j) :
      Polynomial (MvPolynomial (Fin n) F)).natDegree ≤ ∑ j ∈ Finset.univ.erase last, v j := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    have hlin : (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
        Polynomial (MvPolynomial (Fin n) F)).natDegree ≤ 1 := by
      calc (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
          Polynomial (MvPolynomial (Fin n) F)).natDegree
          ≤ max (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)).natDegree
              (Polynomial.C (MvPolynomial.X j)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max 1 0 := max_le (Polynomial.natDegree_X_le) (by simp [Polynomial.natDegree_C])
        _ = 1 := rfl
    calc ((Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j) :
        Polynomial (MvPolynomial (Fin n) F)).natDegree
        ≤ v j * (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
            Polynomial (MvPolynomial (Fin n) F)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ v j * 1 := Nat.mul_le_mul_left _ hlin
      _ = v j := mul_one _
  have hsum : e + v last + ∑ j ∈ Finset.univ.erase last, v j = e + rowWeight v := by
    rw [rowWeight, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ last)]
    omega
  omega

private theorem natDegree_rowPoly_le (F : Type*) [CommRing F] {n : ℕ} (v : Fin n → ℕ) (e : ℕ) :
    (rowPoly F v e).natDegree ≤ e + rowWeight v := by
  have h1 : (rowPoly F v e).natDegree ≤
      (Polynomial.X ^ e : Polynomial (MvPolynomial (Fin n) F)).natDegree +
        Polynomial.natDegree (∏ j : Fin n,
          (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j) :
          Polynomial (MvPolynomial (Fin n) F)) :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.X ^ e : Polynomial (MvPolynomial (Fin n) F)).natDegree ≤ e :=
    calc (Polynomial.X ^ e : Polynomial (MvPolynomial (Fin n) F)).natDegree
        ≤ e * (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ e * 1 := Nat.mul_le_mul_left _ Polynomial.natDegree_X_le
      _ = e := mul_one _
  have h3 : (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j) :
      Polynomial (MvPolynomial (Fin n) F)).natDegree ≤ rowWeight v := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    have hlin : (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
        Polynomial (MvPolynomial (Fin n) F)).natDegree ≤ 1 := by
      calc (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
          Polynomial (MvPolynomial (Fin n) F)).natDegree
          ≤ max (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)).natDegree
              (Polynomial.C (MvPolynomial.X j)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max 1 0 := max_le (Polynomial.natDegree_X_le) (by simp [Polynomial.natDegree_C])
        _ = 1 := rfl
    calc ((Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j) :
        Polynomial (MvPolynomial (Fin n) F)).natDegree
        ≤ v j * (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
            Polynomial (MvPolynomial (Fin n) F)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ v j * 1 := Nat.mul_le_mul_left _ hlin
      _ = v j := mul_one _
  omega

private theorem list_getElem_eq_of_eq_idx {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length) :
    l₁[i₁]'h₁ = l₂[i₂]'h₂ := by
  subst hl hi; rfl

private theorem list_flatMap_map_singleton {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem poly_eq_sum_fin {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (p : Polynomial R) (hp : p.natDegree ≤ k - 1) :
    p = ∑ d : Fin k, Polynomial.C (p.coeff d.1) * Polynomial.X ^ d.1 := by
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < k
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hne
      have hval : b.1 ≠ m := fun h => hne (Fin.ext h)
      split_ifs with hb
      · exact absurd hb hval.symm
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hgt : p.natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    exact (Finset.sum_eq_zero fun b _ => by split_ifs with h <;> first | omega | rfl).symm

private theorem list_range_succ_cons (d : ℕ) :
    List.range (d + 1) = 0 :: (List.range d).map Nat.succ := by
  induction d with
  | zero => rfl
  | succ d ih =>
      conv_lhs => rw [List.range_succ, ih]
      simp [List.range_succ]

private theorem exists_equiv_of_list_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.1] = l₂[(σ i).1]
  | _, _, .nil => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | _, _, .cons _ h => by
      obtain ⟨σ, hσ⟩ := exists_equiv_of_list_perm h
      let f : Fin (_ + 1) → Fin (_ + 1) := Fin.cases 0 (fun j => (σ j).succ)
      let g : Fin (_ + 1) → Fin (_ + 1) := Fin.cases 0 (fun j => (σ.symm j).succ)
      have hfg : Function.LeftInverse g f := by
        intro i; refine Fin.cases rfl (fun j => by simp [f, g]) i
      have hgf : Function.RightInverse g f := by
        intro i; refine Fin.cases rfl (fun j => by simp [f, g]) i
      refine ⟨⟨f, g, hfg, hgf⟩, fun i => ?_⟩
      refine Fin.cases rfl (fun j => by simpa [f] using hσ j) i
  | _, _, .swap x y l => by
      let σ : Equiv.Perm (Fin (y :: x :: l).length) := Equiv.swap 0 1
      refine ⟨σ, fun i => ?_⟩
      rcases i with ⟨_ | _ | m, hm⟩
      · have hi0 : (⟨0, hm⟩ : Fin (y :: x :: l).length) = 0 := rfl
        have h0 : (σ ⟨0, hm⟩).1 = 1 := by
          rw [hi0]; exact congrArg Fin.val (Equiv.swap_apply_left (0 : Fin (y :: x :: l).length) 1)
        have hx : ∀ (k : ℕ) (hk1 : k = 1) (hklt : k < (x :: y :: l).length),
            (x :: y :: l)[k]'hklt = y := fun k hk1 _ => by subst hk1; rfl
        exact (hx _ h0 _).symm
      · have hi1 : (⟨1, hm⟩ : Fin (y :: x :: l).length) = 1 := rfl
        have h1 : (σ ⟨1, hm⟩).1 = 0 := by
          rw [hi1]; exact congrArg Fin.val (Equiv.swap_apply_right (0 : Fin (y :: x :: l).length) 1)
        have hx : ∀ (k : ℕ) (hk0 : k = 0) (hklt : k < (x :: y :: l).length),
            (x :: y :: l)[k]'hklt = x := fun k hk0 _ => by subst hk0; rfl
        exact (hx _ h1 _).symm
      · have hm0 : (⟨m + 2, hm⟩ : Fin (y :: x :: l).length) ≠ 0 := by simp [Fin.ext_iff]
        have hm1 : (⟨m + 2, hm⟩ : Fin (y :: x :: l).length) ≠ 1 := by simp [Fin.ext_iff]
        have hmfix : (σ ⟨m + 2, hm⟩).1 = m + 2 :=
          congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hm0 hm1)
        have hx : ∀ (k : ℕ) (hkm : k = m + 2) (hklt : k < (x :: y :: l).length),
            (x :: y :: l)[k]'hklt = l[m]'(by simp at hm; omega) := fun k hkm _ => by
          subst hkm; rfl
        exact (hx _ hmfix _).symm
  | _, _, .trans h₁ h₂ => by
      obtain ⟨σ₁, hσ₁⟩ := exists_equiv_of_list_perm h₁
      obtain ⟨σ₂, hσ₂⟩ := exists_equiv_of_list_perm h₂
      exact ⟨σ₁.trans σ₂, fun i => (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

/-- Row permutations preserve nonvanishing of `polyListMatrix` determinant. -/
theorem polyListMatrix_det_ne_zero_of_perm {R : Type*} [CommRing R] {k : ℕ}
    {l₁ l₂ : List (Polynomial R)} (hl₁ : l₁.length = k) (hl₂ : l₂.length = k)
    (hperm : l₁.Perm l₂) (hne : (polyListMatrix k l₁ hl₁).det ≠ 0) :
    (polyListMatrix k l₂ hl₂).det ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_list_perm hperm
  let τ : Equiv.Perm (Fin k) := (finCongr hl₁).symm.trans (σ.trans (finCongr hl₂))
  have hsub : polyListMatrix k l₁ hl₁ = (polyListMatrix k l₂ hl₂).submatrix τ id := by
    ext r c
    simp only [polyListMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq, τ,
      Equiv.trans_apply, finCongr_symm_apply, finCongr_apply, Fin.val_cast]
    exact congrArg (fun p => p.coeff c.1) (hσ (Fin.cast hl₁.symm r))
  rw [hsub, Matrix.det_permute τ] at hne
  intro hdet0
  rw [hdet0, mul_zero] at hne
  exact hne rfl

private theorem list_finRange_perm_split {m : ℕ} (I : Finset (Fin m)) :
    (List.finRange m).Perm
      ((List.ofFn (I.orderEmbOfFin rfl)) ++
        (List.ofFn ((Finset.univ \ I).orderEmbOfFin rfl))) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange m) ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr (I.orderEmbOfFin rfl).injective,
      List.nodup_ofFn.mpr ((Finset.univ \ I).orderEmbOfFin rfl).injective, ?_⟩
    intro x hx₁ y hy₂
    rw [List.ofFn_eq_map, List.mem_map] at hx₁ hy₂
    rcases hx₁ with ⟨a, _, rfl⟩
    rcases hy₂ with ⟨b, _, rfl⟩
    intro heq
    have haI : I.orderEmbOfFin rfl a ∈ I := Finset.orderEmbOfFin_mem I rfl a
    have hbIc : (Finset.univ \ I).orderEmbOfFin rfl b ∈ Finset.univ \ I :=
      Finset.orderEmbOfFin_mem (Finset.univ \ I) rfl b
    rw [← heq] at hbIc
    exact (Finset.mem_sdiff.mp hbIc).2 haI
  · ext x
    simp only [List.toFinset_finRange, Finset.mem_univ, List.mem_toFinset, List.mem_append,
      List.ofFn_eq_map, List.mem_map, true_iff]
    by_cases hx : x ∈ I
    · left
      let e := (I.orderIsoOfFin rfl).symm
      exact ⟨e ⟨x, hx⟩, List.mem_finRange _,
        congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
    · right
      have hx' : x ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      let e := ((Finset.univ \ I).orderIsoOfFin rfl).symm
      exact ⟨e ⟨x, hx'⟩, List.mem_finRange _,
        congrArg Subtype.val (((Finset.univ \ I).orderIsoOfFin rfl).apply_symm_apply ⟨x, hx'⟩)⟩

private theorem list_finRange_perm_erase_succ {m : ℕ} (i₀ : Fin (m + 1)) :
    (List.finRange (m + 1)).Perm
      (i₀ :: List.ofFn (fun t : Fin m => i₀.succAbove t)) := by
  refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange _) ?_ ?_
  · rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, List.nodup_ofFn.mpr Fin.succAbove_right_injective⟩
    rw [List.ofFn_eq_map, List.mem_map] at hmem
    rcases hmem with ⟨t, _, ht⟩
    exact Fin.succAbove_ne i₀ t ht
  · ext x
    simp only [List.toFinset_finRange, Finset.mem_univ, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset, List.ofFn_eq_map, List.mem_map, true_iff]
    by_cases hx : x = i₀
    · exact Or.inl hx
    · right
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hx
      exact ⟨t, List.mem_finRange _, ht⟩

private theorem rowPolySpec_split_add (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (u v : Fin n → ℕ) (huv : ∀ j, u j ≤ v j) (e : ℕ) :
    rowPolySpec F hn v e = rowPolySpec F hn (fun j => v j - u j) e * rowPolySpec F hn u 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  simp only [rowPolySpec, zero_add]
  calc Polynomial.X ^ (e + v last) *
        ∏ j ∈ Finset.univ.erase last, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j)
      = (Polynomial.X ^ (e + (v last - u last)) * Polynomial.X ^ (u last)) *
          ((∏ j ∈ Finset.univ.erase last,
              (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j - u j)) *
            (∏ j ∈ Finset.univ.erase last,
              (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (u j))) := by
        rw [← pow_add, Nat.add_assoc, Nat.sub_add_cancel (huv last), ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add, Nat.sub_add_cancel (huv j)]
    _ = (Polynomial.X ^ (e + (v last - u last)) *
          ∏ j ∈ Finset.univ.erase last,
            (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (v j - u j)) *
          (Polynomial.X ^ (u last) *
            ∏ j ∈ Finset.univ.erase last,
              (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (u j)) := by
        ring

private theorem rowPolySpec_decLast (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (hv : 1 ≤ v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (e : ℕ) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rowPolySpec F hn v e = Polynomial.X * rowPolySpec F hn (Function.update v last (v last - 1)) e := by
  intro last
  change 1 ≤ v last at hv
  have hlast : Function.update v last (v last - 1) last = v last - 1 :=
    Function.update_self last (v last - 1) v
  simp only [rowPolySpec]
  rw [hlast]
  have hexp : e + v last = 1 + (e + (v last - 1)) := by omega
  rw [hexp, pow_add, pow_one, mul_assoc]
  refine congrArg (Polynomial.X * ·) (congrArg _ ?_)
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem rowPolySpec_succ (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (hv : v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) (e : ℕ) :
    rowPolySpec F hn v (e + 1) = Polynomial.X * rowPolySpec F hn v e := by
  rw [rowPolySpec, rowPolySpec, hv, add_zero, add_zero, Nat.add_comm e 1, pow_add, pow_one,
    mul_assoc]

private theorem map_rowPoly_spec_last (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (e : ℕ) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let φ₀ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = last then 0 else MvPolynomial.X j)
    Polynomial.map φ₀ (rowPoly F v e) = rowPolySpec F hn v e := by
  intro last φ₀
  simp only [rowPoly, rowPolySpec, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hφ_last : φ₀ (MvPolynomial.X last) = 0 := by simp [φ₀]
  rw [hφ_last, Polynomial.C_0, sub_zero, ← mul_assoc, ← pow_add]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjne : j ≠ last := (Finset.mem_erase.mp hj).1
  simp [φ₀, hjne]

private theorem map_rowPolySpec_merge (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (j₀ : Fin n) (hj₀ : j₀.1 + 1 < n) (v : Fin n → ℕ) (e : ℕ) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = j₀ then 0 else MvPolynomial.X j)
    let v' : Fin n → ℕ := fun j =>
      if j = j₀ then 0 else if j = last then v j₀ + v last else v j
    Polynomial.map φ (rowPolySpec F hn v e) = rowPolySpec F hn v' e := by
  intro last φ v'
  have hne : j₀ ≠ last := by
    intro h
    have hv := congrArg Fin.val h
    simp only [last] at hv
    omega
  have hj₀_mem : j₀ ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩
  simp only [rowPolySpec, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C]
  rw [← Finset.mul_prod_erase (Finset.univ.erase last) _ hj₀_mem]
  rw [← Finset.mul_prod_erase (Finset.univ.erase last) _ hj₀_mem]
  have hφ_j₀ : φ (MvPolynomial.X j₀) = 0 := by simp [φ]
  have hv'_j₀ : v' j₀ = 0 := by simp [v']
  have hv'_last : v' last = v j₀ + v last := by simp [v', hne.symm]
  rw [hφ_j₀, Polynomial.C_0, sub_zero, hv'_j₀, hv'_last, pow_zero, one_mul, ← mul_assoc,
    ← pow_add, show e + v last + v j₀ = e + (v j₀ + v last) by omega]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
  have hjlast : j ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  simp [φ, v', hjne, hjlast]

private theorem det_cons_X_mul {R : Type*} [CommRing R] {k' : ℕ}
    (p₀ : Polynomial R) (l' : List (Polynomial R)) (hl' : l'.length = k')
    (hl : (p₀ :: l'.map (Polynomial.X * ·)).length = k' + 1) :
    (polyListMatrix (k' + 1) (p₀ :: l'.map (Polynomial.X * ·)) hl).det =
      p₀.coeff 0 * (polyListMatrix k' l' hl').det := by
  let A := polyListMatrix (k' + 1) (p₀ :: l'.map (Polynomial.X * ·)) hl
  rw [Matrix.det_succ_column_zero A, Fin.sum_univ_succ]
  have hzero : ∀ i : Fin k',
      (-1 : R) ^ (i.succ : ℕ) * A i.succ 0 * (A.submatrix i.succ.succAbove Fin.succ).det = 0 := by
    intro i
    have hAi0 : A i.succ 0 = 0 := by
      change ((p₀ :: l'.map (Polynomial.X * ·))[i.1 + 1]'(hl ▸ i.succ.isLt)).coeff 0 = 0
      simp only [List.getElem_cons_succ, List.getElem_map]
      exact Polynomial.coeff_X_mul_zero _
    rw [hAi0, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun i _ => hzero i), add_zero]
  have hA00 : A 0 0 = p₀.coeff 0 := rfl
  have hsub : A.submatrix (0 : Fin (k' + 1)).succAbove Fin.succ = polyListMatrix k' l' hl' := by
    ext r c
    simp only [A, polyListMatrix, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply,
      Fin.val_succ, List.getElem_cons_succ, List.getElem_map, Polynomial.coeff_X_mul]
  rw [Fin.val_zero, pow_zero, one_mul, hA00, hsub]

private theorem det_cons_X_mul_of_succ {R : Type*} [CommRing R] {k k' : ℕ} (hk : k = k' + 1)
    (p₀ : Polynomial R) (l' : List (Polynomial R)) (hl' : l'.length = k')
    (hl : (p₀ :: l'.map (Polynomial.X * ·)).length = k) :
    (polyListMatrix k (p₀ :: l'.map (Polynomial.X * ·)) hl).det =
      p₀.coeff 0 * (polyListMatrix k' l' hl').det := by
  subst hk
  exact det_cons_X_mul p₀ l' hl' hl

private theorem satisfVStar_stepA_decomp {m n k : ℕ} (hk : 1 ≤ k) {V : Fin m → (Fin n → ℕ)}
    (hV : SatisfiesVStar k V) (I : Finset (Fin m)) (hI : I.Nonempty)
    (hItight : (∑ i ∈ I, (k - rowWeight (V i))) +
      (∑ j : Fin n, I.inf' hI (fun i => V i j)) = k) :
    let u : Fin n → ℕ := fun j => I.inf' hI (fun i => V i j)
    let k₁ := k - rowWeight u
    let Ic := Finset.univ \ I
    let V₁ : Fin I.card → (Fin n → ℕ) := fun r j => V (I.orderEmbOfFin rfl r) j - u j
    let V₂ : Fin (Ic.card + 1) → (Fin n → ℕ) :=
      Fin.cases (motive := fun _ => Fin n → ℕ) u (fun t => V (Ic.orderEmbOfFin rfl t))
    1 ≤ k₁ ∧ SatisfiesVStar k₁ V₁ ∧ SatisfiesVStar k V₂ := by
  intro u k₁ Ic V₁ V₂
  have ⟨i₀, hi₀⟩ := hI
  have hu_le : ∀ i ∈ I, ∀ j : Fin n, u j ≤ V i j := fun i hi j =>
    Finset.inf'_le (fun i => V i j) hi
  have hu_wt_le : rowWeight u ≤ rowWeight (V i₀) :=
    Finset.sum_le_sum fun j _ => hu_le i₀ hi₀ j
  have hk₁ : 1 ≤ k₁ := by
    dsimp only [k₁]
    have := hV.rowWeight_le i₀
    omega
  let f := I.orderEmbOfFin rfl
  let g := Ic.orderEmbOfFin rfl
  have himI : (Finset.univ : Finset (Fin I.card)).image f = I := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem I rfl r
    · intro hi
      let e := (I.orderIsoOfFin rfl).symm
      exact ⟨e ⟨i, hi⟩, congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩
  have himIc : (Finset.univ : Finset (Fin Ic.card)).image g = Ic := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem Ic rfl t
    · intro hi
      let e := (Ic.orderIsoOfFin rfl).symm
      exact ⟨e ⟨i, hi⟩, congrArg Subtype.val ((Ic.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩
  refine ⟨hk₁, ?_, ?_⟩
  · refine
      { rowWeight_le := ?_
        interior_le_one := ?_
        hall_cond := ?_
        total_gap := ?_ }
    · intro r
      have hi : f r ∈ I := Finset.orderEmbOfFin_mem I rfl r
      have hsub : rowWeight (V₁ r) + rowWeight u = rowWeight (V (f r)) := by
        simp only [rowWeight, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hu_le (f r) hi j)
      have := hV.rowWeight_le (f r)
      omega
    · intro r j hj
      exact (Nat.sub_le _ _).trans (hV.interior_le_one _ j hj)
    · intro K hK
      let K' := K.image f
      have hK'non : K'.Nonempty := hK.image f
      have hK'sub : K' ⊆ I := Finset.image_subset_iff.mpr fun r _ => Finset.orderEmbOfFin_mem I rfl r
      have hsum_eq : ∑ r ∈ K, (k₁ - rowWeight (V₁ r)) = ∑ i ∈ K', (k - rowWeight (V i)) := by
        rw [Finset.sum_image (fun a _ b _ h => f.injective h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hi : f r ∈ I := Finset.orderEmbOfFin_mem I rfl r
        have hsub : rowWeight (V₁ r) + rowWeight u = rowWeight (V (f r)) := by
          simp only [rowWeight, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hu_le (f r) hi j)
        have := hV.rowWeight_le (f r)
        omega
      have hinf_eq : ∀ j : Fin n, K.inf' hK (fun r => V₁ r j) + u j =
          K'.inf' hK'non (fun i => V i j) := by
        intro j
        apply le_antisymm
        · refine Finset.le_inf' hK'non _ fun i hi' => ?_
          rcases Finset.mem_image.mp hi' with ⟨r, hr, rfl⟩
          have h1 : K.inf' hK (fun r => V₁ r j) ≤ V₁ r j := Finset.inf'_le _ hr
          have h2 : u j ≤ V (f r) j := hu_le (f r) (Finset.orderEmbOfFin_mem I rfl r) j
          have h3 : V₁ r j = V (f r) j - u j := rfl
          omega
        · suffices hle : K'.inf' hK'non (fun i => V i j) - u j ≤ K.inf' hK (fun r => V₁ r j) by
            have hu_inf : u j ≤ K'.inf' hK'non (fun i => V i j) :=
              Finset.le_inf' hK'non _ fun i hi' => hu_le i (hK'sub hi') j
            omega
          refine Finset.le_inf' hK _ fun r hr => ?_
          have h1 : K'.inf' hK'non (fun i => V i j) ≤ V (f r) j :=
            Finset.inf'_le _ (Finset.mem_image_of_mem f hr)
          have h2 : V₁ r j = V (f r) j - u j := rfl
          omega
      have hinf_sum : (∑ j : Fin n, K.inf' hK (fun r => V₁ r j)) + rowWeight u =
          ∑ j : Fin n, K'.inf' hK'non (fun i => V i j) := by
        rw [rowWeight, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hinf_eq j
      have hhall := hV.hall_cond K' hK'non
      omega
    · have hsum : ∑ r : Fin I.card, (k₁ - rowWeight (V₁ r)) =
          ∑ i ∈ I, (k - rowWeight (V i)) := by
        calc ∑ r : Fin I.card, (k₁ - rowWeight (V₁ r))
            = ∑ r : Fin I.card, (k - rowWeight (V (f r))) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                have hi : f r ∈ I := Finset.orderEmbOfFin_mem I rfl r
                have hsub : rowWeight (V₁ r) + rowWeight u = rowWeight (V (f r)) := by
                  simp only [rowWeight, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hu_le (f r) hi j)
                have := hV.rowWeight_le (f r)
                omega
          _ = ∑ i ∈ (Finset.univ : Finset (Fin I.card)).image f, (k - rowWeight (V i)) :=
                (Finset.sum_image (f := fun i => k - rowWeight (V i))
                  (fun a _ b _ h => f.injective h)).symm
          _ = ∑ i ∈ I, (k - rowWeight (V i)) := by rw [himI]
      rw [hsum]
      have hu_le_k : rowWeight u ≤ k - 1 := hu_wt_le.trans (hV.rowWeight_le i₀)
      change ∑ i ∈ I, (k - rowWeight (V i)) + rowWeight u = k at hItight
      omega
  · refine
      { rowWeight_le := ?_
        interior_le_one := ?_
        hall_cond := ?_
        total_gap := ?_ }
    · intro r
      refine Fin.cases (motive := fun r => rowWeight (V₂ r) ≤ k - 1)
        (hu_wt_le.trans (hV.rowWeight_le i₀)) (fun t => hV.rowWeight_le (g t)) r
    · intro r j hj
      refine Fin.cases (motive := fun r => V₂ r j ≤ 1) ?_
        (fun t => hV.interior_le_one (g t) j hj) r
      exact (hu_le i₀ hi₀ j).trans (hV.interior_le_one i₀ j hj)
    · intro K hK
      by_cases h0 : (0 : Fin (Ic.card + 1)) ∈ K
      · let Ksucc : Finset (Fin Ic.card) :=
          Finset.univ.filter fun t : Fin Ic.card => Fin.succ t ∈ K
        let K' : Finset (Fin m) := Ksucc.image g
        have hdisj : Disjoint I K' := by
          rw [Finset.disjoint_left]
          intro i hi hK'i
          rcases Finset.mem_image.mp hK'i with ⟨t, _, rfl⟩
          exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic rfl t)).2 hi
        let J := I ∪ K'
        have hJ : J.Nonempty := ⟨i₀, Finset.mem_union_left _ hi₀⟩
        have hK_split : ∑ r ∈ K, (k - rowWeight (V₂ r)) =
            (k - rowWeight u) + ∑ t ∈ Ksucc, (k - rowWeight (V (g t))) := by
          rw [← Finset.add_sum_erase K _ h0]
          have h0eq : V₂ 0 = u := rfl
          rw [h0eq]
          congr 1
          refine (Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_).symm
          · intro t ht
            exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero t, (Finset.mem_filter.mp ht).2⟩
          · intro t₁ _ t₂ _ h; exact Fin.succ_inj.mp h
          · intro r hr
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨t, rfl⟩
            · exact absurd rfl (Finset.mem_erase.mp hr).1
            · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_erase.mp hr).2⟩, rfl⟩
          · intro t _; simp [V₂, g]
        have hsumJ : ∑ i ∈ J, (k - rowWeight (V i)) = ∑ r ∈ K, (k - rowWeight (V₂ r)) := by
          rw [hK_split, Finset.sum_union hdisj,
            Finset.sum_image (f := fun i => k - rowWeight (V i)) (fun a _ b _ h => g.injective h)]
          have hu_le_k : rowWeight u ≤ k - 1 := hu_wt_le.trans (hV.rowWeight_le i₀)
          change ∑ i ∈ I, (k - rowWeight (V i)) + rowWeight u = k at hItight
          have hIu : k - rowWeight u = ∑ i ∈ I, (k - rowWeight (V i)) := by omega
          rw [hIu]
        have hinfJ : ∀ j : Fin n, K.inf' hK (fun r => V₂ r j) = J.inf' hJ (fun i => V i j) := by
          intro j
          apply le_antisymm
          · refine Finset.le_inf' hJ _ fun i hiJ => ?_
            rcases Finset.mem_union.mp hiJ with hiI | hiK'
            · exact (Finset.inf'_le (fun r => V₂ r j) h0).trans (hu_le i hiI j)
            · rcases Finset.mem_image.mp hiK' with ⟨t, ht, rfl⟩
              exact Finset.inf'_le (fun r => V₂ r j) (Finset.mem_filter.mp ht).2
          · refine Finset.le_inf' hK _ fun r hrK => ?_
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨t, rfl⟩
            · refine Finset.le_inf' hI _ fun i hiI => ?_
              exact Finset.inf'_le (fun i => V i j) (Finset.mem_union_left _ hiI)
            · have htK' : g t ∈ K' :=
                Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hrK⟩)
              exact Finset.inf'_le (fun i => V i j) (Finset.mem_union_right _ htK')
        rw [← hsumJ]
        simp_rw [hinfJ]
        exact hV.hall_cond J hJ
      · let Ksucc : Finset (Fin Ic.card) :=
          Finset.univ.filter fun t : Fin Ic.card => Fin.succ t ∈ K
        let K' : Finset (Fin m) := Ksucc.image g
        have hKsucc_non : Ksucc.Nonempty := by
          obtain ⟨r, hrK⟩ := hK
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨t, rfl⟩
          · exact absurd hrK h0
          · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hrK⟩⟩
        have hK'non : K'.Nonempty := hKsucc_non.image g
        have hsumK : ∑ r ∈ K, (k - rowWeight (V₂ r)) = ∑ i ∈ K', (k - rowWeight (V i)) := by
          rw [Finset.sum_image (f := fun i => k - rowWeight (V i)) (fun a _ b _ h => g.injective h)]
          refine (Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_).symm
          · intro t ht; exact (Finset.mem_filter.mp ht).2
          · intro t₁ _ t₂ _ h; exact Fin.succ_inj.mp h
          · intro r hr
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨t, rfl⟩
            · exact absurd hr h0
            · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hr⟩, rfl⟩
          · intro t _; simp [V₂, g]
        have hinfK : ∀ j : Fin n, K.inf' hK (fun r => V₂ r j) = K'.inf' hK'non (fun i => V i j) := by
          intro j
          apply le_antisymm
          · refine Finset.le_inf' hK'non _ fun i hi => ?_
            rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
            exact Finset.inf'_le (fun r => V₂ r j) (Finset.mem_filter.mp ht).2
          · refine Finset.le_inf' hK _ fun r hr => ?_
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨t, rfl⟩
            · exact absurd hr h0
            · exact Finset.inf'_le (fun i => V i j)
                (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hr⟩))
        rw [hsumK]
        simp_rw [hinfK]
        exact hV.hall_cond K' hK'non
    · rw [Fin.sum_univ_succ (f := fun r => k - rowWeight (V₂ r))]
      simp only [V₂, Fin.cases_zero, Fin.cases_succ]
      have hsumIc : ∑ t : Fin Ic.card, (k - rowWeight (V (g t))) =
          ∑ i ∈ Ic, (k - rowWeight (V i)) := by
        calc ∑ t : Fin Ic.card, (k - rowWeight (V (g t)))
            = ∑ i ∈ (Finset.univ : Finset (Fin Ic.card)).image g, (k - rowWeight (V i)) :=
              (Finset.sum_image (f := fun i => k - rowWeight (V i))
                (fun a _ b _ h => g.injective h)).symm
          _ = ∑ i ∈ Ic, (k - rowWeight (V i)) := by rw [himIc]
      rw [hsumIc]
      have hsplit : ∑ i ∈ I, (k - rowWeight (V i)) + ∑ i ∈ Ic, (k - rowWeight (V i)) = k := by
        have hunion : I ∪ Ic = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
        have hdisj : Disjoint I Ic := Finset.disjoint_sdiff
        rw [← Finset.sum_union hdisj, hunion, hV.total_gap]
      have hu_le_k : rowWeight u ≤ k - 1 := hu_wt_le.trans (hV.rowWeight_le i₀)
      change ∑ i ∈ I, (k - rowWeight (V i)) + rowWeight u = k at hItight
      omega

private theorem satisfVStar_merge {m n k : ℕ} (hn : 0 < n) {V : Fin m → (Fin n → ℕ)}
    (hV : SatisfiesVStar k V) (j₀ : Fin n) (hj₀ : j₀.1 + 1 < n) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let V' : Fin m → (Fin n → ℕ) := fun i j =>
      if j = j₀ then 0 else if j = last then V i j₀ + V i last else V i j
    (∀ i, rowWeight (V' i) = rowWeight (V i)) ∧
    (∀ i, rowWeight (V' i) ≤ k - 1) ∧
    (∀ i, ∀ j : Fin n, j.1 + 1 < n → V' i j ≤ 1) ∧
    (∑ i : Fin m, (k - rowWeight (V' i))) = k := by
  intro last V'
  have hne : j₀ ≠ last := by
    intro h
    have hv := congrArg Fin.val h
    simp only [last] at hv
    omega
  have hwt : ∀ i, rowWeight (V' i) = rowWeight (V i) := by
    intro i
    simp only [rowWeight]
    rw [← Finset.add_sum_erase Finset.univ (V' i) (Finset.mem_univ j₀)]
    rw [← Finset.add_sum_erase (Finset.univ.erase j₀) (V' i)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ last⟩)]
    rw [← Finset.add_sum_erase Finset.univ (V i) (Finset.mem_univ j₀)]
    rw [← Finset.add_sum_erase (Finset.univ.erase j₀) (V i)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ last⟩)]
    have h1 : V' i j₀ = 0 := by simp [V']
    have h2 : V' i last = V i j₀ + V i last := by simp [V', hne.symm]
    have h3 : ∑ j ∈ (Finset.univ.erase j₀).erase last, V' i j =
        ∑ j ∈ (Finset.univ.erase j₀).erase last, V i j :=
      Finset.sum_congr rfl fun j hj => by
        have hjl : j ≠ last := (Finset.mem_erase.mp hj).1
        have hjj : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [V', hjj, hjl]
    rw [h1, h2, h3]
    omega
  refine ⟨hwt, fun i => by rw [hwt]; exact hV.rowWeight_le i, fun i j hj => ?_, ?_⟩
  · have hjlast : j ≠ last := by
      intro h; have := congrArg Fin.val h; simp only [last] at this; omega
    by_cases hjj₀ : j = j₀
    · simp [V', hjj₀]
    · simp [V', hjj₀, hjlast, hV.interior_le_one i j hj]
  · simp_rw [hwt]
    exact hV.total_gap

private theorem activeCount_merge_lt {m n : ℕ} (hn : 0 < n) {V : Fin m → (Fin n → ℕ)}
    (j₀ : Fin n) (hj₀ : j₀.1 + 1 < n) (hex : ∃ i : Fin m, V i j₀ ≠ 0) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let V' : Fin m → (Fin n → ℕ) := fun i j =>
      if j = j₀ then 0 else if j = last then V i j₀ + V i last else V i j
    activeCount V' < activeCount V := by
  intro last V'
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    rcases hj with ⟨_, hjl, i, hnz⟩
    have hjlast : j ≠ last := by
      intro h; have := congrArg Fin.val h; simp only [last] at this; omega
    have hjj₀ : j ≠ j₀ := by
      intro h; subst h; simp [V'] at hnz
    refine ⟨Finset.mem_univ j, hjl, i, ?_⟩
    simpa [V', hjj₀, hjlast] using hnz
  · intro heq
    have hj₀_in : j₀ ∈ Finset.univ.filter (fun j : Fin n => j.1 + 1 < n ∧ ∃ i, V i j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀, hex⟩
    rw [← heq, Finset.mem_filter] at hj₀_in
    rcases hj₀_in with ⟨_, _, i, hnz⟩
    simp [V'] at hnz

private theorem satisfVStar_drop_row {m n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    {V : Fin (m + 1) → (Fin n → ℕ)} (hV : SatisfiesVStar k V)
    (i₀ : Fin (m + 1)) (hwt0 : rowWeight (V i₀) = k - 1)
    (_hi₀_last : V i₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    (hother : ∀ i : Fin (m + 1), i ≠ i₀ → 1 ≤ V i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let V' : Fin m → (Fin n → ℕ) :=
      fun t => Function.update (V (i₀.succAbove t)) last (V (i₀.succAbove t) last - 1)
    SatisfiesVStar (k - 1) V' := by
  intro last V'
  have hwt' : ∀ t : Fin m, rowWeight (V' t) + 1 = rowWeight (V (i₀.succAbove t)) := by
    intro t
    have hpos : 1 ≤ V (i₀.succAbove t) last := hother (i₀.succAbove t) (Fin.succAbove_ne i₀ t)
    simp only [rowWeight]
    rw [← Finset.add_sum_erase Finset.univ (V' t) (Finset.mem_univ last)]
    rw [← Finset.add_sum_erase Finset.univ (V (i₀.succAbove t)) (Finset.mem_univ last)]
    have h1 : V' t last = V (i₀.succAbove t) last - 1 := by simp [V']
    have h2 : ∑ j ∈ Finset.univ.erase last, V' t j =
        ∑ j ∈ Finset.univ.erase last, V (i₀.succAbove t) j :=
      Finset.sum_congr rfl fun j hj => by
        simp [V', Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [h1, h2]
    omega
  refine
    { rowWeight_le := ?_
      interior_le_one := ?_
      hall_cond := ?_
      total_gap := ?_ }
  · intro t
    have := hV.rowWeight_le (i₀.succAbove t)
    have := hwt' t
    omega
  · intro t j hj
    have hjlast : j ≠ last := by
      intro h; have := congrArg Fin.val h; simp only [last] at this; omega
    simpa [V', Function.update_of_ne hjlast] using hV.interior_le_one (i₀.succAbove t) j hj
  · intro K hK
    let K' := K.image i₀.succAbove
    have hK' : K'.Nonempty := hK.image i₀.succAbove
    have hsumK : ∑ t ∈ K, (k - 1 - rowWeight (V' t)) = ∑ i ∈ K', (k - rowWeight (V i)) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.succAbove_right_injective h)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 := hwt' t
      have h2 := hV.rowWeight_le (i₀.succAbove t)
      have hpos : 1 ≤ V (i₀.succAbove t) last := hother (i₀.succAbove t) (Fin.succAbove_ne i₀ t)
      have hle_wt : V (i₀.succAbove t) last ≤ rowWeight (V (i₀.succAbove t)) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
      omega
    have hinf_last : K.inf' hK (fun t => V' t last) + 1 = K'.inf' hK' (fun i => V i last) := by
      apply le_antisymm
      · refine Finset.le_inf' hK' _ fun i hi => ?_
        rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
        have hpos : 1 ≤ V (i₀.succAbove t) last := hother (i₀.succAbove t) (Fin.succAbove_ne i₀ t)
        have hle : K.inf' hK (fun s => V' s last) ≤ V' t last := Finset.inf'_le _ ht
        have hveq : V' t last = V (i₀.succAbove t) last - 1 := by simp [V']
        omega
      · suffices hle : K'.inf' hK' (fun i => V i last) - 1 ≤ K.inf' hK (fun t => V' t last) by
          have hpos : 1 ≤ K'.inf' hK' (fun i => V i last) := Finset.le_inf' hK' _ fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
            exact hother _ (Fin.succAbove_ne i₀ t)
          omega
        refine Finset.le_inf' hK _ fun t ht => ?_
        have hle : K'.inf' hK' (fun i => V i last) ≤ V (i₀.succAbove t) last :=
          Finset.inf'_le _ (Finset.mem_image_of_mem i₀.succAbove ht)
        have hveq : V' t last = V (i₀.succAbove t) last - 1 := by simp [V']
        omega
    have hinf_other : ∀ j ∈ Finset.univ.erase last,
        K.inf' hK (fun t => V' t j) = K'.inf' hK' (fun i => V i j) := by
      intro j hj
      have hjne := (Finset.mem_erase.mp hj).1
      apply le_antisymm
      · refine Finset.le_inf' hK' _ fun i hi => ?_
        rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
        have hle : K.inf' hK (fun s => V' s j) ≤ V' t j := Finset.inf'_le _ ht
        have hveq : V' t j = V (i₀.succAbove t) j := by
          dsimp only [V']; rw [Function.update_of_ne hjne]
        omega
      · refine Finset.le_inf' hK _ fun t ht => ?_
        have hle : K'.inf' hK' (fun i => V i j) ≤ V (i₀.succAbove t) j :=
          Finset.inf'_le _ (Finset.mem_image_of_mem i₀.succAbove ht)
        have hveq : V' t j = V (i₀.succAbove t) j := by
          dsimp only [V']; rw [Function.update_of_ne hjne]
        omega
    have hinf_sum : (∑ j : Fin n, K.inf' hK (fun t => V' t j)) + 1 =
        ∑ j : Fin n, K'.inf' hK' (fun i => V i j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => K.inf' hK (fun t => V' t j))
          (Finset.mem_univ last)]
      rw [← Finset.add_sum_erase Finset.univ (fun j => K'.inf' hK' (fun i => V i j))
          (Finset.mem_univ last)]
      rw [Finset.sum_congr rfl hinf_other]
      omega
    have hhall := hV.hall_cond K' hK'
    omega
  · have hsplit := Finset.add_sum_erase Finset.univ (fun i => k - rowWeight (V i))
      (Finset.mem_univ i₀)
    have herase : Finset.univ.erase i₀ = (Finset.univ : Finset (Fin m)).image i₀.succAbove := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_image, true_and]
      exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨t, ht⟩ => by subst ht; exact Fin.succAbove_ne i₀ t⟩
    rw [herase, Finset.sum_image (fun a _ b _ h => Fin.succAbove_right_injective h)] at hsplit
    have hsum_eq : ∑ t : Fin m, (k - 1 - rowWeight (V' t)) =
        ∑ t : Fin m, (k - rowWeight (V (i₀.succAbove t))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 := hwt' t
      have h2 := hV.rowWeight_le (i₀.succAbove t)
      have hpos : 1 ≤ V (i₀.succAbove t) last := hother (i₀.succAbove t) (Fin.succAbove_ne i₀ t)
      have hle_wt : V (i₀.succAbove t) last ≤ rowWeight (V (i₀.succAbove t)) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
      omega
    rw [hsum_eq]
    have htot := hV.total_gap
    omega

private theorem satisfVStar_keep_row {m n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    {V : Fin m → (Fin n → ℕ)} (hV : SatisfiesVStar k V)
    (i₀ : Fin m) (hwt_lt : rowWeight (V i₀) < k - 1)
    (hi₀_last : V i₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    (hother : ∀ i : Fin m, i ≠ i₀ → 1 ≤ V i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let V' : Fin m → (Fin n → ℕ) := fun i =>
      if i = i₀ then V i₀ else Function.update (V i) last (V i last - 1)
    SatisfiesVStar (k - 1) V' := by
  intro last V'
  have hwt_other : ∀ i ≠ i₀, rowWeight (V' i) + 1 = rowWeight (V i) := by
    intro i hi
    have hpos : 1 ≤ V i last := hother i hi
    simp only [rowWeight]
    rw [← Finset.add_sum_erase Finset.univ (V' i) (Finset.mem_univ last)]
    rw [← Finset.add_sum_erase Finset.univ (V i) (Finset.mem_univ last)]
    have h1 : V' i last = V i last - 1 := by simp [V', hi]
    have h2 : ∑ j ∈ Finset.univ.erase last, V' i j = ∑ j ∈ Finset.univ.erase last, V i j :=
      Finset.sum_congr rfl fun j hj => by
        simp [V', hi, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [h1, h2]
    omega
  refine
    { rowWeight_le := ?_
      interior_le_one := ?_
      hall_cond := ?_
      total_gap := ?_ }
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [V']; omega
    · have h1 := hwt_other i hi
      have h2 := hV.rowWeight_le i
      omega
  · intro i j hj
    have hjlast : j ≠ last := by
      intro h; have := congrArg Fin.val h; simp only [last] at this; omega
    by_cases hi : i = i₀
    · subst hi; simp [V', hV.interior_le_one _ j hj]
    · simp [V', hi, Function.update_of_ne hjlast, hV.interior_le_one i j hj]
  · intro K hK
    by_cases hi₀ : i₀ ∈ K
    · have hsumK : (∑ i ∈ K, (k - 1 - rowWeight (V' i))) + 1 = ∑ i ∈ K, (k - rowWeight (V i)) := by
        rw [← Finset.add_sum_erase K _ hi₀, ← Finset.add_sum_erase K (fun i => k - rowWeight (V i)) hi₀]
        have h0 : V' i₀ = V i₀ := by simp [V']
        have hrest : ∑ i ∈ K.erase i₀, (k - 1 - rowWeight (V' i)) =
            ∑ i ∈ K.erase i₀, (k - rowWeight (V i)) :=
          Finset.sum_congr rfl fun i hi => by
            have hne := (Finset.mem_erase.mp hi).1
            have := hwt_other i hne
            have := hV.rowWeight_le i
            have hpos : 1 ≤ V i last := hother i hne
            have hle_wt : V i last ≤ rowWeight (V i) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
            omega
        rw [h0, hrest]
        omega
      have hinf_last : K.inf' hK (fun i => V' i last) = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc K.inf' hK (fun i => V' i last) ≤ V' i₀ last := Finset.inf'_le _ hi₀
          _ = 0 := by simp [V']; exact hi₀_last
      have hinf_last_V : K.inf' hK (fun i => V i last) = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc K.inf' hK (fun i => V i last) ≤ V i₀ last := Finset.inf'_le _ hi₀
          _ = 0 := hi₀_last
      have hinf_other : ∀ j ∈ Finset.univ.erase last,
          K.inf' hK (fun i => V' i j) = K.inf' hK (fun i => V i j) := by
        intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        apply le_antisymm
        · refine Finset.le_inf' hK _ fun i hi => ?_
          have hle := Finset.inf'_le (fun s => V' s j) hi
          have hveq : V' i j = V i j := by
            by_cases hii₀ : i = i₀ <;> simp [V', hii₀, Function.update_of_ne hjne]
          omega
        · refine Finset.le_inf' hK _ fun i hi => ?_
          have hle := Finset.inf'_le (fun s => V s j) hi
          have hveq : V' i j = V i j := by
            by_cases hii₀ : i = i₀ <;> simp [V', hii₀, Function.update_of_ne hjne]
          omega
      have hinf_sum : ∑ j : Fin n, K.inf' hK (fun i => V' i j) =
          ∑ j : Fin n, K.inf' hK (fun i => V i j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => K.inf' hK (fun i => V' i j))
            (Finset.mem_univ last)]
        rw [← Finset.add_sum_erase Finset.univ (fun j => K.inf' hK (fun i => V i j))
            (Finset.mem_univ last)]
        rw [hinf_last, hinf_last_V, Finset.sum_congr rfl hinf_other]
      have hhall := hV.hall_cond K hK
      omega
    · have hsumK : ∑ i ∈ K, (k - 1 - rowWeight (V' i)) = ∑ i ∈ K, (k - rowWeight (V i)) :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          have := hwt_other i hne
          have := hV.rowWeight_le i
          have hpos : 1 ≤ V i last := hother i hne
          have hle_wt : V i last ≤ rowWeight (V i) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
          omega
      have hinf_last : K.inf' hK (fun i => V' i last) + 1 = K.inf' hK (fun i => V i last) := by
        apply le_antisymm
        · refine Finset.le_inf' hK _ fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          have hpos : 1 ≤ V i last := hother i hne
          have hle := Finset.inf'_le (fun s => V' s last) hi
          have hveq : V' i last = V i last - 1 := by simp [V', hne]
          omega
        · suffices hle : K.inf' hK (fun i => V i last) - 1 ≤ K.inf' hK (fun i => V' i last) by
            have hpos : 1 ≤ K.inf' hK (fun i => V i last) :=
              Finset.le_inf' hK _ fun i hi => hother i (fun h => hi₀ (h ▸ hi))
            omega
          refine Finset.le_inf' hK _ fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          have hle := Finset.inf'_le (fun s => V s last) hi
          have hveq : V' i last = V i last - 1 := by simp [V', hne]
          omega
      have hinf_other : ∀ j ∈ Finset.univ.erase last,
          K.inf' hK (fun i => V' i j) = K.inf' hK (fun i => V i j) := by
        intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        apply le_antisymm
        · refine Finset.le_inf' hK _ fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          have hle := Finset.inf'_le (fun s => V' s j) hi
          have hveq : V' i j = V i j := by
            dsimp only [V']
            split_ifs with h
            · exact absurd h hne
            · rw [Function.update_of_ne hjne]
          omega
        · refine Finset.le_inf' hK _ fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          have hle := Finset.inf'_le (fun s => V s j) hi
          have hveq : V' i j = V i j := by
            dsimp only [V']
            split_ifs with h
            · exact absurd h hne
            · rw [Function.update_of_ne hjne]
          omega
      have hinf_sum : (∑ j : Fin n, K.inf' hK (fun i => V' i j)) + 1 =
          ∑ j : Fin n, K.inf' hK (fun i => V i j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => K.inf' hK (fun i => V' i j))
            (Finset.mem_univ last)]
        rw [← Finset.add_sum_erase Finset.univ (fun j => K.inf' hK (fun i => V i j))
            (Finset.mem_univ last)]
        rw [Finset.sum_congr rfl hinf_other]
        omega
      have hhall := hV.hall_cond K hK
      omega
  · rw [← Finset.add_sum_erase Finset.univ (fun i => k - 1 - rowWeight (V' i)) (Finset.mem_univ i₀)]
    have htot := hV.total_gap
    rw [← Finset.add_sum_erase Finset.univ (fun i => k - rowWeight (V i)) (Finset.mem_univ i₀)] at htot
    have h0 : V' i₀ = V i₀ := by simp [V']
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (k - 1 - rowWeight (V' i)) =
        ∑ i ∈ Finset.univ.erase i₀, (k - rowWeight (V i)) :=
      Finset.sum_congr rfl fun i hi => by
        have hne := (Finset.mem_erase.mp hi).1
        have := hwt_other i hne
        have := hV.rowWeight_le i
        have hpos : 1 ≤ V i last := hother i hne
        have hle_wt : V i last ≤ rowWeight (V i) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
        omega
    rw [h0, hrest]
    omega

private theorem unique_zero_last_of_irreducible {m n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hm : 2 ≤ m)
    {V : Fin m → (Fin n → ℕ)} (hV : SatisfiesVStar k V)
    (hnoA : ¬ ∃ I : Finset (Fin m), ∃ hI : I.Nonempty, 2 ≤ I.card ∧ I.card < m ∧
      (∑ i ∈ I, (k - rowWeight (V i))) + (∑ j : Fin n, I.inf' hI (fun i => V i j)) = k)
    (hnoB : ¬ ∃ j₀ : Fin n, (j₀.1 + 1 < n) ∧ (∃ i : Fin m, V i j₀ ≠ 0) ∧
      SatisfiesVStar k (fun i j =>
        if j = j₀ then 0
        else if j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
          V i j₀ + V i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        else V i j)) :
    ∃ i₀ : Fin m, V i₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 ∧
      ∀ i : Fin m, i ≠ i₀ → 1 ≤ V i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  classical
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hmpos : 0 < m := by omega
  have huniv_non : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩
  have hsum_inf0 : (∑ j : Fin n, Finset.univ.inf' huniv_non (fun i => V i j)) = 0 := by
    have hh := hV.hall_cond Finset.univ huniv_non
    rw [hV.total_gap] at hh
    omega
  have hmin_last0 : Finset.univ.inf' huniv_non (fun i => V i last) = 0 :=
    Finset.sum_eq_zero_iff.mp hsum_inf0 last (Finset.mem_univ last)
  let I₀ : Finset (Fin m) := Finset.univ.filter fun i => V i last = 0
  have hI₀_non : I₀.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' huniv_non (fun i => V i last)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    exact hi.symm.trans hmin_last0
  have hI₀_eq : ∀ j₀ : Fin n, j₀.1 + 1 < n → (∃ i : Fin m, V i j₀ ≠ 0) →
      ∀ i ∈ I₀, V i j₀ = 1 := by
    intro j₀ hj₀ hex
    let V' : Fin m → (Fin n → ℕ) := fun i j =>
      if j = j₀ then 0 else if j = last then V i j₀ + V i last else V i j
    have hmerge := satisfVStar_merge hn hV j₀ hj₀
    have hnot_hall : ¬ ∀ I : Finset (Fin m), (hI : I.Nonempty) →
        (∑ i ∈ I, (k - rowWeight (V' i))) + (∑ j : Fin n, I.inf' hI (fun i => V' i j)) ≤ k := by
      intro hhall
      exact hnoB ⟨j₀, hj₀, hex, ⟨hmerge.2.1, hmerge.2.2.1, hhall, hmerge.2.2.2⟩⟩
    push Not at hnot_hall
    obtain ⟨I, hI, hgt⟩ := hnot_hall
    have hne : j₀ ≠ last := by
      intro h; have := congrArg Fin.val h; simp only [last] at this; omega
    have hsumI : ∑ i ∈ I, (k - rowWeight (V' i)) = ∑ i ∈ I, (k - rowWeight (V i)) :=
      Finset.sum_congr rfl fun i _ => by rw [hmerge.1 i]
    have hinf_j₀ : I.inf' hI (fun i => V' i j₀) = 0 := by
      apply Nat.eq_zero_of_le_zero
      have ⟨i₁, hi₁⟩ := hI
      calc I.inf' hI (fun i => V' i j₀) ≤ V' i₁ j₀ := Finset.inf'_le _ hi₁
        _ = 0 := by simp [V']
    have hinf_last_le : I.inf' hI (fun i => V' i last) ≤
        I.inf' hI (fun i => V i last) + 1 := by
      obtain ⟨i₁, hi₁, hmin⟩ := Finset.exists_mem_eq_inf' hI (fun i => V i last)
      calc I.inf' hI (fun i => V' i last) ≤ V' i₁ last := Finset.inf'_le _ hi₁
        _ = V i₁ j₀ + V i₁ last := by simp [V', hne.symm]
        _ ≤ 1 + V i₁ last := Nat.add_le_add_right (hV.interior_le_one i₁ j₀ hj₀) _
        _ = I.inf' hI (fun i => V i last) + 1 := by rw [← hmin]; omega
    have hinf_other : ∀ j ∈ (Finset.univ.erase last).erase j₀,
        I.inf' hI (fun i => V' i j) = I.inf' hI (fun i => V i j) := by
      intro j hj
      have hjj₀ := (Finset.mem_erase.mp hj).1
      have hjlast := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      apply le_antisymm
      · refine Finset.le_inf' hI _ fun i hi => ?_
        have hle := Finset.inf'_le (fun s => V' s j) hi
        have hveq : V' i j = V i j := by dsimp only [V']; simp [hjj₀, hjlast]
        omega
      · refine Finset.le_inf' hI _ fun i hi => ?_
        have hle := Finset.inf'_le (fun s => V s j) hi
        have hveq : V' i j = V i j := by dsimp only [V']; simp [hjj₀, hjlast]
        omega
    have hj₀_mem : j₀ ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩
    have hinf_V' : ∑ j : Fin n, I.inf' hI (fun i => V' i j) =
        I.inf' hI (fun i => V' i last) + I.inf' hI (fun i => V' i j₀) +
          ∑ j ∈ (Finset.univ.erase last).erase j₀, I.inf' hI (fun i => V' i j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => I.inf' hI (fun i => V' i j))
          (Finset.mem_univ last)]
      rw [← Finset.add_sum_erase (Finset.univ.erase last)
          (fun j => I.inf' hI (fun i => V' i j)) hj₀_mem]
      omega
    have hinf_V : ∑ j : Fin n, I.inf' hI (fun i => V i j) =
        I.inf' hI (fun i => V i last) + I.inf' hI (fun i => V i j₀) +
          ∑ j ∈ (Finset.univ.erase last).erase j₀, I.inf' hI (fun i => V i j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => I.inf' hI (fun i => V i j))
          (Finset.mem_univ last)]
      rw [← Finset.add_sum_erase (Finset.univ.erase last)
          (fun j => I.inf' hI (fun i => V i j)) hj₀_mem]
      omega
    have hother_sum : ∑ j ∈ (Finset.univ.erase last).erase j₀, I.inf' hI (fun i => V' i j) =
        ∑ j ∈ (Finset.univ.erase last).erase j₀, I.inf' hI (fun i => V i j) :=
      Finset.sum_congr rfl hinf_other
    have htight : (∑ i ∈ I, (k - rowWeight (V i))) + (∑ j : Fin n, I.inf' hI (fun i => V i j)) = k := by
      have hhall := hV.hall_cond I hI
      rw [hsumI, hinf_V', hinf_j₀, hother_sum] at hgt
      rw [hinf_V] at hhall ⊢
      omega
    have hcard_ge2 : 2 ≤ I.card := by
      by_contra hlt2
      have hcard1 : I.card = 1 := by
        have := Finset.Nonempty.card_pos hI
        omega
      obtain ⟨i₁, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hs : ({i₁} : Finset (Fin m)).Nonempty := Finset.singleton_nonempty i₁
      have hsing : (∑ i ∈ ({i₁} : Finset (Fin m)), (k - rowWeight (V' i))) +
          ∑ j : Fin n, ({i₁} : Finset (Fin m)).inf' hs (fun i => V' i j) = k := by
        simp only [Finset.sum_singleton, Finset.inf'_singleton]
        rw [show ∑ j : Fin n, V' i₁ j = rowWeight (V' i₁) from rfl]
        have hmr := hmerge.2.1 i₁
        change rowWeight (V' i₁) ≤ k - 1 at hmr
        omega
      omega
    have hI_univ : I = Finset.univ := by
      by_contra hne_u
      have hlt_m : I.card < m := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
        simpa [Fintype.card_fin] using this
      exact hnoA ⟨I, hI, hcard_ge2, hlt_m, htight⟩
    have hlast_ge1 : 1 ≤ I.inf' hI (fun i => V' i last) := by
      have hhall := hV.hall_cond I hI
      rw [hsumI, hinf_V', hinf_j₀, hother_sum] at hgt
      rw [hinf_V] at hhall
      omega
    intro i hiI₀
    have hiI : i ∈ I := hI_univ ▸ Finset.mem_univ i
    have hle1 := hV.interior_le_one i j₀ hj₀
    have hle_last : 1 ≤ V' i last := hlast_ge1.trans (Finset.inf'_le _ hiI)
    have hi_last0 : V i last = 0 := (Finset.mem_filter.mp hiI₀).2
    have hveq : V' i last = V i j₀ + V i last := by simp [V', hne.symm]
    rw [hveq, hi_last0, add_zero] at hle_last
    omega
  have hI₀_same : ∀ i₁ ∈ I₀, ∀ i₂ ∈ I₀, V i₁ = V i₂ := by
    intro i₁ hi₁ i₂ hi₂
    funext j
    have hjn : j.1 < n := j.isLt
    by_cases hj : j.1 + 1 < n
    · by_cases hex : ∃ i : Fin m, V i j ≠ 0
      · rw [hI₀_eq j hj hex i₁ hi₁, hI₀_eq j hj hex i₂ hi₂]
      · push Not at hex
        rw [hex i₁, hex i₂]
    · have hjlast : j = last := Fin.ext (by simp only [last]; omega)
      rw [hjlast, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
  have hI₀_card : I₀.card ≤ 1 := by
    by_contra hgt1
    have ⟨i₁, hi₁⟩ := hI₀_non
    have hle := hV.hall_cond I₀ hI₀_non
    have hinf_eq : ∀ j : Fin n, I₀.inf' hI₀_non (fun i => V i j) = V i₁ j := fun j => by
      apply le_antisymm
      · exact Finset.inf'_le _ hi₁
      · refine Finset.le_inf' hI₀_non _ fun i hi => by rw [hI₀_same i hi i₁ hi₁]
    have hsum_eq : ∑ i ∈ I₀, (k - rowWeight (V i)) = I₀.card * (k - rowWeight (V i₁)) := by
      calc ∑ i ∈ I₀, (k - rowWeight (V i))
          = ∑ _ ∈ I₀, (k - rowWeight (V i₁)) :=
            Finset.sum_congr rfl fun i hi => by rw [hI₀_same i hi i₁ hi₁]
        _ = I₀.card * (k - rowWeight (V i₁)) := by simp
    simp_rw [hinf_eq] at hle
    rw [hsum_eq, show (∑ j : Fin n, V i₁ j) = rowWeight (V i₁) from rfl] at hle
    have hgap1 : 1 ≤ k - rowWeight (V i₁) := by
      have := hV.rowWeight_le i₁
      omega
    have hmul : 2 * (k - rowWeight (V i₁)) ≤ I₀.card * (k - rowWeight (V i₁)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have ⟨i₀, hi₀⟩ := hI₀_non
  refine ⟨i₀, (Finset.mem_filter.mp hi₀).2, fun i hne => ?_⟩
  by_contra hlt1
  have hz : V i last = 0 := by dsimp only [last]; omega
  have hiI₀ : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
  exact hne ((Finset.card_le_one.mp hI₀_card) i hiI₀ i₀ hi₀)

private theorem lovett_vstar_spec_det_aux (F : Type*) [Field F] :
    ∀ (k m : ℕ) (ac : ℕ) {n : ℕ} (hn : 0 < n), 1 ≤ k → ∀ (V : Fin m → (Fin n → ℕ)),
      activeCount V = ac → (hV : SatisfiesVStar k V) →
      (polyListMatrix k (vstarSpecPolyList F hn k V)
        (vstarSpecPolyList_length F hn hV.total_gap)).det ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro ac
      induction ac using Nat.strong_induction_on with
      | h ac ihac =>
        intro n hn hk V hac hV
        by_cases hm0 : m = 0
        · subst hm0
          have h0 := hV.total_gap
          simp at h0
          omega
        have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        by_cases hm1 : m = 1
        · subst hm1
          have hgap := hV.total_gap
          rw [Fin.sum_univ_one] at hgap
          have hle := hV.rowWeight_le 0
          have hwt0 : rowWeight (V 0) = 0 := by omega
          have hVz : ∀ j : Fin n, V 0 j = 0 := fun j =>
            Finset.sum_eq_zero_iff.mp hwt0 j (Finset.mem_univ j)
          have hfin1 : List.finRange 1 = [0] := by decide
          have hlist : vstarSpecPolyList F hn k V =
              (List.range k).map
                (fun e => (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)) ^ e) := by
            simp only [vstarSpecPolyList, hfin1, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            rw [hwt0, Nat.sub_zero]
            refine List.map_congr_left fun e _ => ?_
            simp [rowPolySpec, hVz]
          have hmat : polyListMatrix k (vstarSpecPolyList F hn k V)
              (vstarSpecPolyList_length F hn hV.total_gap) = 1 := by
            ext r c
            simp only [polyListMatrix, Matrix.of_apply, Matrix.one_apply]
            have hr : (vstarSpecPolyList F hn k V)[r.1]'(by
                rw [vstarSpecPolyList_length F hn hV.total_gap]; exact r.isLt) =
                (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)) ^ r.1 := by
              simp [hlist]
            rw [hr, Polynomial.coeff_X_pow]
            by_cases hrc : r = c
            · subst hrc; simp
            · have hne : c.1 ≠ r.1 := fun h => hrc (Fin.ext h.symm)
              simp [hrc, hne]
          rw [hmat, Matrix.det_one]
          exact one_ne_zero
        have hm2 : 2 ≤ m := by omega
        by_cases hk1 : k = 1
        · subst hk1
          have hgap := hV.total_gap
          have hones : ∀ i : Fin m, 1 - rowWeight (V i) = 1 := fun i => by
            have := hV.rowWeight_le i
            omega
          simp_rw [hones] at hgap
          simp at hgap
          omega
        have hk2 : 2 ≤ k := by omega
        by_cases hA : ∃ I : Finset (Fin m), ∃ hI : I.Nonempty, 2 ≤ I.card ∧ I.card < m ∧
            (∑ i ∈ I, (k - rowWeight (V i))) + (∑ j : Fin n, I.inf' hI (fun i => V i j)) = k
        · obtain ⟨I, hI, hI2, hIm, hItight⟩ := hA
          let u : Fin n → ℕ := fun j => I.inf' hI (fun i => V i j)
          let uWt := rowWeight u
          let k₁ := k - uWt
          let Ic := Finset.univ \ I
          have hIc_non : Ic.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he
            have : I = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ I)
              (Finset.sdiff_eq_empty_iff_subset.mp he)
            have hcard : I.card = m := by rw [this, Finset.card_univ, Fintype.card_fin]
            omega
          have huWt_pos : 1 ≤ uWt := by
            by_contra hu0
            have hu0' : uWt = 0 := by omega
            have hItight' : ∑ i ∈ I, (k - rowWeight (V i)) + uWt = k := hItight
            have hsumI : ∑ i ∈ I, (k - rowWeight (V i)) = k := by omega
            have htot := hV.total_gap
            rw [← Finset.sum_sdiff (Finset.subset_univ I)] at htot
            have hIc0 : ∑ i ∈ Ic, (k - rowWeight (V i)) = 0 := by
              change ∑ i ∈ Finset.univ \ I, (k - rowWeight (V i)) = 0
              omega
            obtain ⟨i', hi'⟩ := hIc_non
            have := Finset.sum_eq_zero_iff.mp hIc0 i' hi'
            have := hV.rowWeight_le i'
            omega
          have hk₁_lt : k₁ < k := by omega
          have ⟨hk₁_pos, hV₁, hV₂⟩ := satisfVStar_stepA_decomp hk hV I hI hItight
          let V₁ : Fin I.card → (Fin n → ℕ) := fun r j => V (I.orderEmbOfFin rfl r) j - u j
          let V₂ : Fin (Ic.card + 1) → (Fin n → ℕ) :=
            Fin.cases (motive := fun _ => Fin n → ℕ) u (fun t => V (Ic.orderEmbOfFin rfl t))
          have hm₂_lt : Ic.card + 1 < m := by
            have hcard : Ic.card = m - I.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
                Fintype.card_fin]
            omega
          have hdet₁ := ihk k₁ hk₁_lt I.card (activeCount V₁) hn hk₁_pos V₁ rfl hV₁
          have hdet₂ := ihm (Ic.card + 1) hm₂_lt (activeCount V₂) hn hk V₂ rfl hV₂
          let U := rowPolySpec F hn u 0
          let fI := I.orderEmbOfFin rfl
          let gIc := Ic.orderEmbOfFin rfl
          let l₁ := vstarSpecPolyList F hn k₁ V₁
          let lI := (List.ofFn fI).flatMap fun i =>
            (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e
          let lIc := (List.ofFn gIc).flatMap fun i =>
            (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e
          have hl₁_len : l₁.length = k₁ := vstarSpecPolyList_length F hn hV₁.total_gap
          have hlI_eq : lI = l₁.map (· * U) := by
            simp only [lI, l₁, vstarSpecPolyList, List.ofFn_eq_map, List.flatMap_map,
              List.map_flatMap]
            congr 1
            funext r
            have hi : fI r ∈ I := Finset.orderEmbOfFin_mem I rfl r
            have hu_le : ∀ j, u j ≤ V (fI r) j := fun j => Finset.inf'_le (fun i => V i j) hi
            have hwt_eq : k₁ - rowWeight (V₁ r) = k - rowWeight (V (fI r)) := by
              have hsub : rowWeight (V₁ r) + uWt = rowWeight (V (fI r)) := by
                simp only [rowWeight, uWt, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hu_le j)
              have := hV.rowWeight_le (fI r)
              omega
            rw [hwt_eq, List.map_map]
            refine List.map_congr_left fun e _ => ?_
            exact rowPolySpec_split_add F hn u (V (fI r)) hu_le e
          have hlI_len : lI.length = k₁ := by rw [hlI_eq, List.length_map, hl₁_len]
          have himIc : (Finset.univ : Finset (Fin Ic.card)).image gIc = Ic := by
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem Ic rfl t
            · intro hi
              let e := (Ic.orderIsoOfFin rfl).symm
              exact ⟨e ⟨i, hi⟩, congrArg Subtype.val ((Ic.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩
          have hlIc_len : lIc.length = uWt := by
            simp only [lIc, List.length_flatMap, List.length_map, List.length_range]
            rw [List.ofFn_eq_map, List.map_map, ← List.ofFn_eq_map, Fin.sum_ofFn]
            have hsum_t : ∑ t : Fin Ic.card, (k - rowWeight (V (gIc t))) =
                ∑ i ∈ Ic, (k - rowWeight (V i)) := by
              calc ∑ t : Fin Ic.card, (k - rowWeight (V (gIc t)))
                  = ∑ i ∈ (Finset.univ : Finset (Fin Ic.card)).image gIc,
                      (k - rowWeight (V i)) :=
                    (Finset.sum_image (f := fun i => k - rowWeight (V i))
                      (fun a _ b _ h => gIc.injective h)).symm
                _ = ∑ i ∈ Ic, (k - rowWeight (V i)) := by rw [himIc]
            change (∑ t : Fin Ic.card, (k - rowWeight (V (gIc t)))) = uWt
            rw [hsum_t]
            have htot := hV.total_gap
            rw [← Finset.sum_sdiff (Finset.subset_univ I)] at htot
            have hItight' : ∑ i ∈ I, (k - rowWeight (V i)) + uWt = k := hItight
            change ∑ i ∈ Ic, (k - rowWeight (V i)) + ∑ i ∈ I, (k - rowWeight (V i)) = k at htot
            omega
          have hperm : (vstarSpecPolyList F hn k V).Perm (lI ++ lIc) := by
            simpa [vstarSpecPolyList, lI, lIc, List.flatMap_append] using
              (list_finRange_perm_split I).flatMap fun _ _ => List.Perm.refl _
          have hl₂_eq : vstarSpecPolyList F hn k V₂ =
              ((List.range k₁).map fun e => Polynomial.X ^ e * U) ++ lIc := by
            simp only [vstarSpecPolyList, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
            have hhead : ((List.range (k - rowWeight (V₂ 0))).map fun e =>
                rowPolySpec F hn (V₂ 0) e) =
                (List.range k₁).map fun e => Polynomial.X ^ e * U := by
              have hwt0 : rowWeight (V₂ 0) = uWt := rfl
              rw [hwt0]
              refine List.map_congr_left fun e _ => ?_
              have hle : ∀ j, u j ≤ u j := fun _ => le_rfl
              have hsp := rowPolySpec_split_add F hn u u hle e
              have hz : (fun j => u j - u j) = 0 := by ext j; simp
              change rowPolySpec F hn u e = Polynomial.X ^ e * U
              rw [hsp, hz]
              congr 1
              simp [rowPolySpec]
            have htail : (List.finRange Ic.card).flatMap (fun x =>
                (List.range (k - rowWeight (V₂ (Fin.succ x)))).map
                  fun e => rowPolySpec F hn (V₂ (Fin.succ x)) e) = lIc := by
              dsimp only [lIc]
              rw [List.ofFn_eq_map, List.flatMap_map]
              simp only [V₂, Fin.cases_succ, gIc]
            rw [hhead, htail]
          have hperm_len : (lI ++ lIc).length = k := by
            rw [List.length_append, hlI_len, hlIc_len]
            obtain ⟨i₀, hi₀⟩ := hI
            have h1 : uWt ≤ rowWeight (V i₀) :=
              Finset.sum_le_sum fun j _ => Finset.inf'_le (fun i => V i j) hi₀
            have h2 := hV.rowWeight_le i₀
            omega
          have hk₁u : k₁ + uWt = k := by
            rw [← hlI_len, ← hlIc_len, ← List.length_append]
            exact hperm_len
          let e : Fin k₁ ⊕ Fin uWt ≃ Fin k := finSumFinEquiv.trans (finCongr hk₁u)
          let C₁ := polyListMatrix k₁ l₁ hl₁_len
          let B : Matrix (Fin k₁ ⊕ Fin uWt) (Fin k₁ ⊕ Fin uWt) (MvPolynomial (Fin n) F) :=
            Matrix.fromBlocks C₁ 0 0 1
          let B' := Matrix.reindex e e B
          have hB'_det : B'.det = C₁.det := by
            rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
          have hfac : polyListMatrix k (lI ++ lIc) hperm_len =
              B' * polyListMatrix k (vstarSpecPolyList F hn k V₂)
                (vstarSpecPolyList_length F hn hV₂.total_gap) := by
            ext r c
            rw [Matrix.mul_apply]
            have hl₁_deg : ∀ r₁ : Fin k₁,
                (l₁[r₁.1]'(by rw [hl₁_len]; exact r₁.isLt)).natDegree ≤ k₁ - 1 := by
              intro r₁
              have hmem : l₁[r₁.1]'(by rw [hl₁_len]; exact r₁.isLt) ∈ l₁ := List.getElem_mem _
              simp only [l₁, vstarSpecPolyList, List.mem_flatMap, List.mem_finRange, true_and,
                List.mem_map, List.mem_range] at hmem
              rcases hmem with ⟨i, e', he', heq⟩
              have hl₁_eq_row : l₁[r₁.1]'(by rw [hl₁_len]; exact r₁.isLt) = rowPolySpec F hn (V₁ i) e' :=
                heq.symm
              rw [hl₁_eq_row]
              exact (natDegree_rowPolySpec_le F hn _ _).trans (by omega)
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
            rcases hre : e.symm r with r₁ | r₂
            · have hr_val : r = e (Sum.inl r₁) := (Equiv.symm_apply_eq e).mp hre
              have hr_coe : r.1 = r₁.1 := by simp [hr_val, e, finSumFinEquiv]
              have hB₁ : ∀ s₁ : Fin k₁, B' r (e (Sum.inl s₁)) = C₁ r₁ s₁ := fun s₁ => by
                simp [B', hr_val, B]
              have hB₂ : ∀ s₂ : Fin uWt, B' r (e (Sum.inr s₂)) = 0 := fun s₂ => by
                simp [B', hr_val, B]
              simp_rw [hB₁, hB₂, zero_mul, Finset.sum_const_zero, add_zero]
              have hr₁_lt : r₁.1 < l₁.length := by rw [hl₁_len]; exact r₁.isLt
              have hLHS : (polyListMatrix k (lI ++ lIc) hperm_len) r c =
                  (l₁[r₁.1]'hr₁_lt * U).coeff c.1 := by
                simp only [polyListMatrix, Matrix.of_apply]
                have hr_lt : r.1 < (lI ++ lIc).length := by rw [hperm_len]; exact r.isLt
                have hget : (lI ++ lIc)[r.1]'hr_lt = l₁[r₁.1]'hr₁_lt * U := by
                  rw [List.getElem_append_left (by omega : r.1 < lI.length)]
                  have hmap_lt : r₁.1 < (l₁.map (· * U)).length := by
                    rw [List.length_map]; exact hr₁_lt
                  have h1 := list_getElem_eq_of_eq_idx hlI_eq hr_coe
                    (by omega : r.1 < lI.length) hmap_lt
                  simpa [List.getElem_map] using h1
                rw [hget]
              have hRHS : (∑ s₁ : Fin k₁, C₁ r₁ s₁ *
                  (polyListMatrix k (vstarSpecPolyList F hn k V₂)
                    (vstarSpecPolyList_length F hn hV₂.total_gap)) (e (Sum.inl s₁)) c) =
                  (l₁[r₁.1]'hr₁_lt * U).coeff c.1 := by
                have hget₂ : ∀ s₁ : Fin k₁, (polyListMatrix k (vstarSpecPolyList F hn k V₂)
                    (vstarSpecPolyList_length F hn hV₂.total_gap)) (e (Sum.inl s₁)) c =
                    (Polynomial.X ^ s₁.1 * U).coeff c.1 := fun s₁ => by
                  simp only [polyListMatrix, Matrix.of_apply]
                  have he1 : (e (Sum.inl s₁)).1 = s₁.1 := by simp [e, finSumFinEquiv]
                  have hlt_k₁ : (e (Sum.inl s₁)).1 <
                      ((List.range k₁).map fun e => Polynomial.X ^ e * U).length := by
                    rw [List.length_map, List.length_range, he1]; exact s₁.isLt
                  have hlt_v₂ : (e (Sum.inl s₁)).1 < (vstarSpecPolyList F hn k V₂).length := by
                    rw [vstarSpecPolyList_length F hn hV₂.total_gap]; exact (e _).isLt
                  have hlt_app : (e (Sum.inl s₁)).1 <
                      (((List.range k₁).map fun e => Polynomial.X ^ e * U) ++ lIc).length := by
                    rw [← hl₂_eq]; exact hlt_v₂
                  have hget_eq : (vstarSpecPolyList F hn k V₂)[(e (Sum.inl s₁)).1]'hlt_v₂ =
                      Polynomial.X ^ s₁.1 * U := by
                    have h1 := list_getElem_eq_of_eq_idx hl₂_eq rfl hlt_v₂ hlt_app
                    rw [h1, List.getElem_append_left hlt_k₁]
                    simp only [List.getElem_map, List.getElem_range, he1]
                  rw [hget_eq]
                simp_rw [hget₂]
                have hsum_poly := congrArg (· * U) (poly_eq_sum_fin hk₁_pos _ (hl₁_deg r₁))
                rw [Finset.sum_mul] at hsum_poly
                have hcoeff := congrArg (fun p => p.coeff c.1) hsum_poly
                rw [Polynomial.finsetSum_coeff] at hcoeff
                rw [hcoeff]
                refine Finset.sum_congr rfl fun s₁ _ => ?_
                rw [mul_assoc, Polynomial.coeff_C_mul]
                rfl
              rw [hLHS, hRHS]
            · have hr_val : r = e (Sum.inr r₂) := (Equiv.symm_apply_eq e).mp hre
              have hr_coe : r.1 = k₁ + r₂.1 := by simp [hr_val, e, finSumFinEquiv]
              have hB₁ : ∀ s₁ : Fin k₁, B' r (e (Sum.inl s₁)) = 0 := fun s₁ => by
                simp [B', hr_val, B]
              have hB₂ : ∀ s₂ : Fin uWt, B' r (e (Sum.inr s₂)) =
                  if r₂ = s₂ then 1 else 0 := fun s₂ => by
                simp [B', hr_val, B, Matrix.one_apply]
              simp_rw [hB₁, hB₂, zero_mul, Finset.sum_const_zero, zero_add]
              rw [Finset.sum_eq_single r₂ (fun s₂ _ hne => by simp [hne.symm])
                (fun hnot => absurd (Finset.mem_univ r₂) hnot)]
              simp only [↓reduceIte, one_mul, polyListMatrix, Matrix.of_apply]
              have hr_lt : r.1 < (lI ++ lIc).length := by rw [hperm_len]; exact r.isLt
              have hgetL : (lI ++ lIc)[r.1]'hr_lt = lIc[r₂.1]'(by omega) := by
                rw [List.getElem_append_right (by omega : lI.length ≤ r.1)]
                exact list_getElem_eq_of_eq_idx rfl (by omega)
                  (by rw [List.length_append] at hr_lt; omega) (by omega)
              have hlt_v₂ : (e (Sum.inr r₂)).1 < (vstarSpecPolyList F hn k V₂).length := by
                rw [vstarSpecPolyList_length F hn hV₂.total_gap]; exact (e _).isLt
              have hgetR : (vstarSpecPolyList F hn k V₂)[(e (Sum.inr r₂)).1]'hlt_v₂ =
                  lIc[r₂.1]'(by omega) := by
                have he2 : (e (Sum.inr r₂)).1 = k₁ + r₂.1 := by simp [e, finSumFinEquiv]
                have hge : ((List.range k₁).map fun e => Polynomial.X ^ e * U).length ≤
                    (e (Sum.inr r₂)).1 := by
                  rw [List.length_map, List.length_range, he2]; omega
                have hlt_app : (e (Sum.inr r₂)).1 <
                    (((List.range k₁).map fun e => Polynomial.X ^ e * U) ++ lIc).length := by
                  rw [← hl₂_eq]; exact hlt_v₂
                have h1 := list_getElem_eq_of_eq_idx hl₂_eq rfl hlt_v₂ hlt_app
                rw [h1, List.getElem_append_right hge]
                exact list_getElem_eq_of_eq_idx rfl
                  (by rw [List.length_map, List.length_range, he2]; omega) _ (by omega)
              rw [hgetL, hgetR]
          have hdet_perm : (polyListMatrix k (lI ++ lIc) hperm_len).det ≠ 0 := by
            rw [hfac, Matrix.det_mul, hB'_det]
            exact mul_ne_zero hdet₁ hdet₂
          exact polyListMatrix_det_ne_zero_of_perm hperm_len
            (vstarSpecPolyList_length F hn hV.total_gap) hperm.symm hdet_perm
        · by_cases hB : ∃ j₀ : Fin n, (j₀.1 + 1 < n) ∧ (∃ i : Fin m, V i j₀ ≠ 0) ∧
              SatisfiesVStar k (fun i j =>
                if j = j₀ then 0
                else if j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
                  V i j₀ + V i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
                else V i j)
          · obtain ⟨j₀, hj₀, hex, hV'⟩ := hB
            let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            let V' : Fin m → (Fin n → ℕ) := fun i j =>
              if j = j₀ then 0 else if j = last then V i j₀ + V i last else V i j
            have hlt_ac : activeCount V' < ac := hac ▸ activeCount_merge_lt hn j₀ hj₀ hex
            have hdet' := ihac (activeCount V') hlt_ac hn hk V' rfl hV'
            let φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
              MvPolynomial.eval₂Hom MvPolynomial.C
                (fun j => if j = j₀ then 0 else MvPolynomial.X j)
            have hmap_list : (vstarSpecPolyList F hn k V).map (Polynomial.map φ) =
                vstarSpecPolyList F hn k V' := by
              simp only [vstarSpecPolyList, List.map_flatMap]
              congr 1
              funext i
              have hwt : rowWeight (V' i) = rowWeight (V i) := (satisfVStar_merge hn hV j₀ hj₀).1 i
              rw [hwt, List.map_map]
              refine List.map_congr_left fun e _ => ?_
              exact map_rowPolySpec_merge F hn j₀ hj₀ (V i) e
            have hmap_mat : φ.mapMatrix (polyListMatrix k (vstarSpecPolyList F hn k V)
                (vstarSpecPolyList_length F hn hV.total_gap)) =
                polyListMatrix k (vstarSpecPolyList F hn k V')
                  (vstarSpecPolyList_length F hn hV'.total_gap) := by
              ext r c
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polyListMatrix,
                Matrix.of_apply, ← Polynomial.coeff_map]
              have hget : (vstarSpecPolyList F hn k V')[r.1]'(by
                  rw [vstarSpecPolyList_length F hn hV'.total_gap]; exact r.isLt) =
                  Polynomial.map φ ((vstarSpecPolyList F hn k V)[r.1]'(by
                    rw [vstarSpecPolyList_length F hn hV.total_gap]; exact r.isLt)) := by
                simp_rw [← hmap_list, List.getElem_map]
              rw [hget]
            intro hdet0
            have h0' := congrArg φ hdet0
            have hdet_map : φ (polyListMatrix k (vstarSpecPolyList F hn k V)
                (vstarSpecPolyList_length F hn hV.total_gap)).det =
                (φ.mapMatrix (polyListMatrix k (vstarSpecPolyList F hn k V)
                  (vstarSpecPolyList_length F hn hV.total_gap))).det :=
              RingHom.map_det φ _
            rw [hdet_map, hmap_mat, map_zero] at h0'
            exact hdet' h0'
          · obtain ⟨i₀, hi₀_last, hother⟩ := unique_zero_last_of_irreducible hn hk2 hm2 hV hA hB
            let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            have hgap_i₀ : 1 ≤ k - rowWeight (V i₀) := by
              have := hV.rowWeight_le i₀
              omega
            let d₀ := k - rowWeight (V i₀) - 1
            have hd₀ : k - rowWeight (V i₀) = d₀ + 1 := by omega
            let p₀ := rowPolySpec F hn (V i₀) 0
            have hp₀_c0 : p₀.coeff 0 ≠ 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simp only [p₀, rowPolySpec, zero_add, hi₀_last, pow_zero, one_mul,
                Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, zero_sub]
              rw [Finset.prod_ne_zero_iff]
              intro j _
              exact pow_ne_zero _ (neg_ne_zero.mpr (MvPolynomial.X_ne_zero j))
            have hsplit_i₀ : ((List.range (k - rowWeight (V i₀))).map fun e =>
                rowPolySpec F hn (V i₀) e) =
                p₀ :: ((List.range d₀).map fun e =>
                  Polynomial.X * rowPolySpec F hn (V i₀) e) := by
              rw [hd₀, list_range_succ_cons, List.map_cons, List.map_map]
              exact congrArg (p₀ :: ·) (List.map_congr_left fun e _ =>
                rowPolySpec_succ F hn (V i₀) hi₀_last e)
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            by_cases hd₀0 : d₀ = 0
            · have hwt_eq : rowWeight (V i₀) = k - 1 := by omega
              let V' : Fin m' → (Fin n → ℕ) :=
                fun t => Function.update (V (i₀.succAbove t)) last (V (i₀.succAbove t) last - 1)
              have hV' := satisfVStar_drop_row hn hk2 hV i₀ hwt_eq hi₀_last hother
              have hdet' := ihk (k - 1) (by omega) m' (activeCount V') hn (by omega) V' rfl hV'
              let l' := vstarSpecPolyList F hn (k - 1) V'
              have hl'_len : l'.length = k - 1 := vstarSpecPolyList_length F hn hV'.total_gap
              have htail_eq : ((List.ofFn fun t : Fin m' => i₀.succAbove t).flatMap fun i =>
                  (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e) =
                  l'.map (Polynomial.X * ·) := by
                dsimp only [l', vstarSpecPolyList]
                rw [List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
                exact congrArg (fun fn => (List.finRange m').flatMap fn) (funext fun t => by
                  have hpos : 1 ≤ V (i₀.succAbove t) last :=
                    hother (i₀.succAbove t) (Fin.succAbove_ne i₀ t)
                  have hwt_t : rowWeight (V' t) + 1 = rowWeight (V (i₀.succAbove t)) := by
                    simp only [rowWeight]
                    rw [← Finset.add_sum_erase Finset.univ (V' t) (Finset.mem_univ last)]
                    rw [← Finset.add_sum_erase Finset.univ (V (i₀.succAbove t)) (Finset.mem_univ last)]
                    have h1 : V' t last = V (i₀.succAbove t) last - 1 := by simp [V']
                    have h2 : ∑ j ∈ Finset.univ.erase last, V' t j =
                        ∑ j ∈ Finset.univ.erase last, V (i₀.succAbove t) j :=
                      Finset.sum_congr rfl fun j hj => by
                        simp [V', Function.update_of_ne (Finset.mem_erase.mp hj).1]
                    rw [h1, h2]
                    omega
                  have hle_t := hV.rowWeight_le (i₀.succAbove t)
                  have hle_wt : V (i₀.succAbove t) last ≤ rowWeight (V (i₀.succAbove t)) :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
                  rw [show k - rowWeight (V (i₀.succAbove t)) = k - 1 - rowWeight (V' t) by omega,
                    List.map_map]
                  exact List.map_congr_left fun e _ =>
                    rowPolySpec_decLast F hn (V (i₀.succAbove t)) hpos e)
              have hperm : (vstarSpecPolyList F hn k V).Perm (p₀ :: l'.map (Polynomial.X * ·)) := by
                have hp1 : (vstarSpecPolyList F hn k V).Perm
                    ((i₀ :: List.ofFn (fun t : Fin m' => i₀.succAbove t)).flatMap fun i =>
                      (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e) :=
                  (list_finRange_perm_erase_succ i₀).flatMap fun _ _ => List.Perm.refl _
                refine hp1.trans ?_
                rw [List.flatMap_cons, hsplit_i₀, hd₀0, List.range_zero, List.map_nil,
                  List.singleton_append, htail_eq]
              have hcons_len : (p₀ :: l'.map (Polynomial.X * ·)).length = k := by
                rw [List.length_cons, List.length_map, hl'_len]; omega
              have hcons_det : (polyListMatrix k (p₀ :: l'.map (Polynomial.X * ·)) hcons_len).det ≠ 0 := by
                rw [det_cons_X_mul_of_succ (by omega : k = (k - 1) + 1) p₀ l' hl'_len hcons_len]
                exact mul_ne_zero hp₀_c0 hdet'
              exact polyListMatrix_det_ne_zero_of_perm hcons_len
                (vstarSpecPolyList_length F hn hV.total_gap) hperm.symm hcons_det
            · have hwt_lt : rowWeight (V i₀) < k - 1 := by omega
              let V' : Fin (m' + 1) → (Fin n → ℕ) := fun i =>
                if i = i₀ then V i₀ else Function.update (V i) last (V i last - 1)
              have hV' := satisfVStar_keep_row hn hk2 hV i₀ hwt_lt hi₀_last hother
              have hdet' := ihk (k - 1) (by omega) (m' + 1) (activeCount V') hn (by omega) V' rfl hV'
              let l' := vstarSpecPolyList F hn (k - 1) V'
              have hl'_len : l'.length = k - 1 := vstarSpecPolyList_length F hn hV'.total_gap
              let r₀ := ((List.range d₀).map fun e => Polynomial.X * rowPolySpec F hn (V i₀) e)
              let rest := (List.ofFn fun t : Fin m' => i₀.succAbove t).flatMap fun i =>
                (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e
              have hperm_l' : l'.Perm ((List.range d₀).map (fun e => rowPolySpec F hn (V i₀) e) ++
                  ((List.ofFn fun t : Fin m' => i₀.succAbove t).flatMap fun i =>
                    (List.range (k - 1 - rowWeight (V' i))).map fun e => rowPolySpec F hn (V' i) e)) := by
                have hp : l'.Perm ((i₀ :: List.ofFn fun t : Fin m' => i₀.succAbove t).flatMap
                    fun i => (List.range (k - 1 - rowWeight (V' i))).map fun e =>
                      rowPolySpec F hn (V' i) e) :=
                  (list_finRange_perm_erase_succ i₀).flatMap fun _ _ => List.Perm.refl _
                refine hp.trans ?_
                rw [List.flatMap_cons, show V' i₀ = V i₀ from by simp [V'],
                  show k - 1 - rowWeight (V i₀) = d₀ from by dsimp only [d₀]; omega]
              have hperm_map : (l'.map (Polynomial.X * ·)).Perm (r₀ ++ rest) := by
                have hm := hperm_l'.map (Polynomial.X * ·)
                refine hm.trans ?_
                rw [List.map_append, List.map_map]
                have hrest_eq : (List.map (Polynomial.X * ·)
                    ((List.ofFn fun t : Fin m' => i₀.succAbove t).flatMap fun i =>
                      (List.range (k - 1 - rowWeight (V' i))).map fun e =>
                        rowPolySpec F hn (V' i) e)) = rest := by
                  dsimp only [rest]
                  rw [List.ofFn_eq_map, List.map_flatMap, List.flatMap_map, List.flatMap_map]
                  have hfn : (fun t : Fin m' => List.map (Polynomial.X * ·)
                        ((List.range (k - 1 - rowWeight (V' (i₀.succAbove t)))).map fun e =>
                          rowPolySpec F hn (V' (i₀.succAbove t)) e)) =
                      (fun t : Fin m' => (List.range (k - rowWeight (V (i₀.succAbove t)))).map
                        fun e => rowPolySpec F hn (V (i₀.succAbove t)) e) := funext fun t => by
                    have hne : i₀.succAbove t ≠ i₀ := Fin.succAbove_ne i₀ t
                    have hpos : 1 ≤ V (i₀.succAbove t) last := hother _ hne
                    have hwt_t : rowWeight (V' (i₀.succAbove t)) + 1 =
                        rowWeight (V (i₀.succAbove t)) := by
                      simp only [rowWeight]
                      rw [← Finset.add_sum_erase Finset.univ (V' (i₀.succAbove t))
                          (Finset.mem_univ last)]
                      rw [← Finset.add_sum_erase Finset.univ (V (i₀.succAbove t))
                          (Finset.mem_univ last)]
                      have h1 : V' (i₀.succAbove t) last = V (i₀.succAbove t) last - 1 := by
                        simp [V', hne]
                      have h2 : ∑ j ∈ Finset.univ.erase last, V' (i₀.succAbove t) j =
                          ∑ j ∈ Finset.univ.erase last, V (i₀.succAbove t) j :=
                        Finset.sum_congr rfl fun j hj => by
                          simp [V', hne, Function.update_of_ne (Finset.mem_erase.mp hj).1]
                      rw [h1, h2]
                      omega
                    have hle_t := hV.rowWeight_le (i₀.succAbove t)
                    have hle_wt : V (i₀.succAbove t) last ≤ rowWeight (V (i₀.succAbove t)) :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
                    rw [show k - 1 - rowWeight (V' (i₀.succAbove t)) =
                        k - rowWeight (V (i₀.succAbove t)) by omega, List.map_map]
                    refine List.map_congr_left fun e _ => ?_
                    have hV'eq : V' (i₀.succAbove t) =
                        Function.update (V (i₀.succAbove t)) last (V (i₀.succAbove t) last - 1) := by
                      simp [V', hne]
                    rw [hV'eq]
                    exact (rowPolySpec_decLast F hn (V (i₀.succAbove t)) hpos e).symm
                  exact congrArg (fun fn => (List.finRange m').flatMap fn) hfn
                rw [hrest_eq]
                rfl
              have hperm_V : (vstarSpecPolyList F hn k V).Perm (p₀ :: r₀ ++ rest) := by
                have hp1 : (vstarSpecPolyList F hn k V).Perm
                    ((i₀ :: List.ofFn (fun t : Fin m' => i₀.succAbove t)).flatMap fun i =>
                      (List.range (k - rowWeight (V i))).map fun e => rowPolySpec F hn (V i) e) :=
                  (list_finRange_perm_erase_succ i₀).flatMap fun _ _ => List.Perm.refl _
                refine hp1.trans ?_
                rw [List.flatMap_cons, hsplit_i₀, List.cons_append]
              have hperm : (vstarSpecPolyList F hn k V).Perm (p₀ :: l'.map (Polynomial.X * ·)) :=
                hperm_V.trans (List.Perm.cons p₀ hperm_map.symm)
              have hcons_len : (p₀ :: l'.map (Polynomial.X * ·)).length = k := by
                rw [List.length_cons, List.length_map, hl'_len]; omega
              have hcons_det : (polyListMatrix k (p₀ :: l'.map (Polynomial.X * ·)) hcons_len).det ≠ 0 := by
                rw [det_cons_X_mul_of_succ (by omega : k = (k - 1) + 1) p₀ l' hl'_len hcons_len]
                exact mul_ne_zero hp₀_c0 hdet'
              exact polyListMatrix_det_ne_zero_of_perm hcons_len
                (vstarSpecPolyList_length F hn hV.total_gap) hperm.symm hcons_det

/-- **Lovett's Generalized Matrix Theorem:** Over any field `F` of arbitrary characteristic, if
`V : Fin m → Fin n → ℕ` satisfies `SatisfiesVStar k V` (`0 < n`, `1 ≤ k`), then the determinant of
`polyListMatrix k (vstarPolyList F k V)` is a nonzero polynomial in `MvPolynomial (Fin n) F`. -/
theorem lovett_vstar_det_ne_zero (F : Type*) [Field F] {k m n : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) (V : Fin m → (Fin n → ℕ)) (hV : SatisfiesVStar k V) :
    (polyListMatrix k (vstarPolyList F k V)
      (vstarPolyList_length F hV.total_gap)).det ≠ 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let φ₀ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = last then 0 else MvPolynomial.X j)
  have hmap_list : (vstarPolyList F k V).map (Polynomial.map φ₀) =
      vstarSpecPolyList F hn k V := by
    simp only [vstarPolyList, vstarSpecPolyList, List.map_flatMap]
    congr 1
    funext i
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    exact map_rowPoly_spec_last F hn (V i) e
  have hmap_mat : φ₀.mapMatrix (polyListMatrix k (vstarPolyList F k V)
      (vstarPolyList_length F hV.total_gap)) =
      polyListMatrix k (vstarSpecPolyList F hn k V)
        (vstarSpecPolyList_length F hn hV.total_gap) := by
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polyListMatrix, Matrix.of_apply,
      ← Polynomial.coeff_map]
    have hget : (vstarSpecPolyList F hn k V)[r.1]'(by
        rw [vstarSpecPolyList_length F hn hV.total_gap]; exact r.isLt) =
        Polynomial.map φ₀ ((vstarPolyList F k V)[r.1]'(by
          rw [vstarPolyList_length F hV.total_gap]; exact r.isLt)) := by
      simp_rw [← hmap_list, List.getElem_map]
    rw [hget]
  have hspec := lovett_vstar_spec_det_aux F k m (activeCount V) hn hk V rfl hV
  intro hdet0
  have h0' := congrArg φ₀ hdet0
  have hdet_map : φ₀ (polyListMatrix k (vstarPolyList F k V)
      (vstarPolyList_length F hV.total_gap)).det =
      (φ₀.mapMatrix (polyListMatrix k (vstarPolyList F k V)
        (vstarPolyList_length F hV.total_gap))).det :=
    RingHom.map_det φ₀ _
  rw [hdet_map, hmap_mat, map_zero] at h0'
  exact hspec h0'

/-! ## Section 4: Multivariate Non-Vanishing & Lovett's `GM-MDS` Realization Theorem -/

private theorem eval_finSuccEquiv_eq {R : Type*} [CommRing R] {n : ℕ}
    (a₀ : R) (α' : Fin n → R) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval (Fin.cons a₀ α') P =
      ((MvPolynomial.finSuccEquiv R n P).map (MvPolynomial.eval α')).eval a₀ := by
  let f : MvPolynomial (Fin (n + 1)) R →+* R :=
    MvPolynomial.eval (Fin.cons a₀ α')
  let g : MvPolynomial (Fin (n + 1)) R →+* R :=
    ((Polynomial.evalRingHom a₀).comp (Polynomial.mapRingHom (MvPolynomial.eval α'))).comp
      (MvPolynomial.finSuccEquiv R n).toRingHom
  have hfg : f = g := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [f, g, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, MvPolynomial.eval_C, AlgEquiv.coe_ringEquiv,
        RingHom.coe_coe, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
    · refine Fin.cases (by simp [f, g, MvPolynomial.finSuccEquiv_X_zero])
        (fun j => by simp [f, g, MvPolynomial.finSuccEquiv_X_succ]) i
  exact DFunLike.congr_fun hfg P

/-- **Individual-Degree Multivariate Non-Vanishing:** Over any integral domain `R`, if
`P : MvPolynomial (Fin n) R` is nonzero and `P.degreeOf j < S.card` for every coordinate `j`,
then there exists `α : Fin n → S` with `MvPolynomial.eval α P ≠ 0`. -/
theorem mvPoly_ne_zero_exists_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) R) (S : Finset R),
      P ≠ 0 → (∀ j : Fin n, P.degreeOf j < S.card) →
      ∃ α : Fin n → R, (∀ j : Fin n, α j ∈ S) ∧ MvPolynomial.eval α P ≠ 0
  | 0, P, _, hP, _ => by
      refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
      intro h0
      apply hP
      have hev : ∀ Q : MvPolynomial (Fin 0) R,
          (MvPolynomial.isEmptyAlgEquiv R (Fin 0)) Q = MvPolynomial.eval Fin.elim0 Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C r => simp
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | mul_X _ i _ => exact Fin.elim0 i
      have hsym := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm_apply_apply P
      rw [hev P, h0, map_zero] at hsym
      exact hsym.symm
  | n + 1, P, S, hP, hdeg => by
      let q := MvPolynomial.finSuccEquiv R n P
      have hq : q ≠ 0 := fun h0 =>
        hP ((MvPolynomial.finSuccEquiv R n).injective (by simpa [q] using h0))
      have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      have hlc_deg : ∀ j : Fin n, q.leadingCoeff.degreeOf j < S.card := fun j =>
        (MvPolynomial.degreeOf_coeff_finSuccEquiv P j q.natDegree).trans_lt (hdeg j.succ)
      obtain ⟨α', hα'S, hα'ne⟩ := mvPoly_ne_zero_exists_eval_ne_zero q.leadingCoeff S hlc hlc_deg
      let u : Polynomial R := q.map (MvPolynomial.eval α')
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hc := congrArg (fun p : Polynomial R => p.coeff q.natDegree) hu0
        simp only [u, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hα'ne hc
      have hu_deg : u.natDegree < S.card := by
        calc u.natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
          _ = P.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P
          _ < S.card := hdeg 0
      have hex_a₀ : ∃ a₀ ∈ S, u.eval a₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : S ⊆ u.roots.toFinset := fun a ha =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr (hall a ha))
        have hle := calc S.card
            ≤ u.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ u.roots.card := Multiset.toFinset_card_le u.roots
          _ ≤ u.natDegree := Polynomial.card_roots' u
        omega
      obtain ⟨a₀, ha₀S, ha₀ne⟩ := hex_a₀
      refine ⟨Fin.cons a₀ α', Fin.cases ha₀S hα'S, ?_⟩
      rw [eval_finSuccEquiv_eq]
      exact ha₀ne

private theorem degreeOf_coeff_prod_X_sub_le (F : Type*) [Field F] {n : ℕ} :
    ∀ (S : Finset (Fin n)) (j : Fin n) (d : ℕ),
      ((∏ t ∈ S, (Polynomial.X - Polynomial.C (MvPolynomial.X t) :
        Polynomial (MvPolynomial (Fin n) F))).coeff d).degreeOf j ≤
        if j ∈ S then 1 else 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro j d
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      by_cases hd0 : d = 0
      · subst hd0; simp [Polynomial.coeff_one]
      · simp [Polynomial.coeff_one, hd0]
  | insert a S ha ih =>
      intro j d
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.degreeOf_sub_le j _ _).trans ?_
      have h1 : ((Polynomial.X * ∏ t ∈ S, (Polynomial.X - Polynomial.C (MvPolynomial.X t) :
          Polynomial (MvPolynomial (Fin n) F))).coeff d).degreeOf j ≤
          if j ∈ S then 1 else 0 := by
        cases d with
        | zero => simp
        | succ d' =>
            rw [Polynomial.coeff_X_mul]
            exact ih j d'
      have h2 : ((MvPolynomial.X a : MvPolynomial (Fin n) F) *
          (∏ t ∈ S, (Polynomial.X - Polynomial.C (MvPolynomial.X t) :
            Polynomial (MvPolynomial (Fin n) F))).coeff d).degreeOf j ≤
          (if j = a then 1 else 0) + (if j ∈ S then 1 else 0) := by
        refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
        have hXa : (MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j ≤
            if j = a then 1 else 0 := by
          by_cases hja : j = a
          · subst hja; simp [MvPolynomial.degreeOf_X_self]
          · simp [MvPolynomial.degreeOf_X_of_ne hja]
        exact Nat.add_le_add hXa (ih j d)
      have hsplit : (if j = a then 1 else 0) + (if j ∈ S then 1 else 0) ≤
          if j ∈ insert a S then 1 else 0 := by
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja]
      exact max_le (h1.trans (by by_cases hja : j = a <;> simp [hja, ha])) (h2.trans hsplit)

private theorem lovett_gm_mds_on_finset (F : Type*) [Field F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (S : Finset F) (hS : n + k - 1 ≤ S.card)
    {Z : ZeroPattern k n} (hZ : IsHallAdmissible Z) :
    ∃ (α : Fin n → F) (T : Matrix (Fin k) (Fin k) F),
      (∀ j : Fin n, α j ∈ S) ∧
      Function.Injective α ∧
      T.det ≠ 0 ∧
      IsMDSMatrix (T * vandermondeRect k α) ∧
      RealizesZeroPattern (T * vandermondeRect k α) Z := by
  classical
  have hn : 0 < n := by omega
  obtain ⟨Z', hsub, hcard, hZ'⟩ := hall_pad_to_pred hk hkn hZ
  let V : Fin k → (Fin n → ℕ) := fun i j => if j ∈ Z' i then 1 else 0
  have hwt : ∀ i : Fin k, rowWeight (V i) = k - 1 := fun i => by
    simp [rowWeight, V, hcard i]
  have hV : SatisfiesVStar k V :=
    { rowWeight_le := fun i => by rw [hwt i]
      interior_le_one := fun i j _ => by dsimp [V]; split_ifs <;> omega
      hall_cond := fun I hI => by
        have hsum : ∑ i ∈ I, (k - rowWeight (V i)) = I.card := by
          calc ∑ i ∈ I, (k - rowWeight (V i))
              = ∑ _ ∈ I, 1 := Finset.sum_congr rfl fun i _ => by rw [hwt i]; omega
            _ = I.card := by simp
        have hinf : ∑ j : Fin n, I.inf' hI (fun i => V i j) = (commonZeros Z' I).card := by
          have hite : ∀ j : Fin n, I.inf' hI (fun i => V i j) =
              if j ∈ commonZeros Z' I then 1 else 0 := fun j => by
            by_cases hj : j ∈ commonZeros Z' I
            · simp only [hj, ↓reduceIte]
              apply le_antisymm
              · have ⟨i₀, hi₀⟩ := hI
                have := (mem_commonZeros.mp hj) i₀ hi₀
                calc I.inf' hI (fun i => V i j) ≤ V i₀ j := Finset.inf'_le _ hi₀
                  _ = 1 := by simp [V, this]
              · refine Finset.le_inf' hI _ fun i hi => by
                  simp [V, (mem_commonZeros.mp hj) i hi]
            · simp only [hj, ↓reduceIte]
              rw [mem_commonZeros] at hj
              push Not at hj
              obtain ⟨i₀, hi₀, hnot⟩ := hj
              apply Nat.eq_zero_of_le_zero
              calc I.inf' hI (fun i => V i j) ≤ V i₀ j := Finset.inf'_le _ hi₀
                _ = 0 := by simp [V, hnot]
          simp_rw [hite, Finset.sum_boole, Nat.cast_id]
          congr 1
          ext j; simp
        rw [hsum, hinf]
        exact hZ' I hI
      total_gap := by
        calc ∑ i : Fin k, (k - rowWeight (V i))
            = ∑ _ : Fin k, 1 := Finset.sum_congr rfl fun i _ => by rw [hwt i]; omega
          _ = k := by simp }
  let l := vstarPolyList F k V
  have hl : l.length = k := vstarPolyList_length F hV.total_gap
  let Tpoly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F) := polyListMatrix k l hl
  have hTdet_ne : Tpoly.det ≠ 0 := lovett_vstar_det_ne_zero F hn hk V hV
  let Vpoly : MvPolynomial (Fin n) F :=
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      (MvPolynomial.X b - MvPolynomial.X a)
  have hVpoly_ne : Vpoly ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hab : a < b := (Finset.mem_filter.mp hb).2
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F =>
      p.coeff (Finsupp.single b 1)) h0
    have hne : b ≠ a := hab.ne'
    have hns : Finsupp.single a 1 ≠ Finsupp.single b 1 :=
      fun h => hne ((Finsupp.single_left_inj (by omega)).mp h).symm
    have hca : (MvPolynomial.X a : MvPolynomial (Fin n) F).coeff (Finsupp.single b 1) = 0 := by
      rw [MvPolynomial.coeff_X]
      split_ifs with h
      · exact absurd h hns
      · rfl
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_same, hca, sub_zero,
      AddMonoidAlgebra.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  let Q : MvPolynomial (Fin n) F := Tpoly.det * Vpoly
  have hQ_ne : Q ≠ 0 := mul_ne_zero hTdet_ne hVpoly_ne
  have hlist_eq : l = (List.finRange k).map fun i => rowPoly F (V i) 0 := by
    simp only [l, vstarPolyList]
    have hflat : (fun i : Fin k =>
        (List.range (k - rowWeight (V i))).map fun e => rowPoly F (V i) e) =
        fun i => [rowPoly F (V i) 0] := funext fun i => by
      rw [hwt i, show k - (k - 1) = 1 by omega]
      rfl
    rw [hflat, list_flatMap_map_singleton]
  have hrow_eq : ∀ i c : Fin k, Tpoly i c = (rowPoly F (V i) 0).coeff c.1 := by
    intro i c
    simp only [Tpoly, polyListMatrix, Matrix.of_apply]
    have hlt1 : i.1 < l.length := by rw [hl]; exact i.isLt
    have h1 := list_getElem_eq_of_eq_idx hlist_eq rfl hlt1 (by simp)
    have h2 : l[i.1]'hlt1 = rowPoly F (V i) 0 := by
      simpa [List.getElem_map, List.getElem_finRange] using h1
    exact congrArg (fun p => p.coeff c.1) h2
  have hrow_prod : ∀ i : Fin k, rowPoly F (V i) 0 =
      ∏ t ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X t)) := by
    intro i
    simp only [rowPoly, pow_zero, one_mul, V]
    have hdisj : Disjoint (Z' i) (Finset.univ \ Z' i) := Finset.disjoint_sdiff
    have hunion : Z' i ∪ (Finset.univ \ Z' i) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsplit : ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j) :
        Polynomial (MvPolynomial (Fin n) F)) ^ (if j ∈ Z' i then 1 else 0) =
        (∏ j ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^
          (if j ∈ Z' i then 1 else 0)) *
        (∏ j ∈ Finset.univ \ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^
          (if j ∈ Z' i then 1 else 0)) := by
      rw [← Finset.prod_union hdisj, hunion]
    have h1 : ∏ j ∈ Finset.univ \ Z' i,
        (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin n) F)) ^
          (if j ∈ Z' i then 1 else 0) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
    have h2 : ∏ j ∈ Z' i,
        (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin n) F)) ^
          (if j ∈ Z' i then 1 else 0) =
        ∏ j ∈ Z' i, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) :=
      Finset.prod_congr rfl fun j hj => by simp [hj]
    rw [hsplit, h1, mul_one, h2]
  have hT_deg : ∀ j : Fin n, Tpoly.det.degreeOf j ≤ k - 1 := by
    intro j
    rw [Matrix.det_apply]
    refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
    refine Finset.sup_le fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
    have hsum_le : ∑ i : Fin k, (Tpoly (σ i) i).degreeOf j ≤
        ∑ i : Fin k, (if j ∈ Z' (σ i) then 1 else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hrow_eq (σ i) i, hrow_prod (σ i)]
      exact degreeOf_coeff_prod_X_sub_le F (Z' (σ i)) j i.1
    refine hsum_le.trans ?_
    rw [Equiv.sum_comp σ (fun i => if j ∈ Z' i then 1 else 0)]
    let Ij : Finset (Fin k) := Finset.univ.filter fun i => j ∈ Z' i
    have hIj_eq : ∑ i : Fin k, (if j ∈ Z' i then 1 else 0) = Ij.card := by
      simp only [Ij, Finset.sum_boole, Nat.cast_id]
    rw [hIj_eq]
    by_cases hIj : Ij.Nonempty
    · have hjcom : j ∈ commonZeros Z' Ij := mem_commonZeros.mpr fun i hi => (Finset.mem_filter.mp hi).2
      have hc1 : 1 ≤ (commonZeros Z' Ij).card := Finset.card_pos.mpr ⟨j, hjcom⟩
      have hhall := hZ' Ij hIj
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIj, Finset.card_empty]
      exact Nat.zero_le _
  have hV_deg : ∀ j : Fin n, Vpoly.degreeOf j ≤ n - 1 := by
    intro j
    refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
    have hinner : ∑ a : Fin n, (∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin n) F)).degreeOf j ≤
        ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
          (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j :=
      Finset.sum_le_sum fun a _ => MvPolynomial.degreeOf_prod_le j _ _
    refine hinner.trans ?_
    have hterm : ∀ a b : Fin n, a < b →
        (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j ≤
          (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
      intro a b _
      refine (MvPolynomial.degreeOf_sub_le j _ _).trans ?_
      have hb : (MvPolynomial.X b : MvPolynomial (Fin n) F).degreeOf j ≤
          if b = j then 1 else 0 := by
        by_cases hjb : j = b
        · subst hjb; simp [MvPolynomial.degreeOf_X_self]
        · simp [MvPolynomial.degreeOf_X_of_ne hjb, Ne.symm hjb]
      have ha : (MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j ≤
          if a = j then 1 else 0 := by
        by_cases hja : j = a
        · subst hja; simp [MvPolynomial.degreeOf_X_self]
        · simp [MvPolynomial.degreeOf_X_of_ne hja, Ne.symm hja]
      omega
    have hbound : ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j ≤
        (Finset.univ.filter (fun b : Fin n => j < b)).card +
        (Finset.univ.filter (fun a : Fin n => a < j)).card := by
      calc ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
            (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin n) F).degreeOf j
          ≤ ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
              ((if a = j then 1 else 0) + (if b = j then 1 else 0)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
            exact hterm a b (Finset.mem_filter.mp hb).2
        _ = (∑ a : Fin n, ∑ _ ∈ Finset.univ.filter (fun b : Fin n => a < b),
              (if a = j then 1 else 0)) +
            (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
              (if b = j then 1 else 0)) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (Finset.univ.filter (fun b : Fin n => j < b)).card +
            (Finset.univ.filter (fun a : Fin n => a < j)).card := by
            congr 1
            · rw [Finset.sum_eq_single j]
              · simp
              · intro a _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ j) hnot
            · have hinner2 : ∀ a : Fin n,
                  (∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
                    (if b = j then 1 else 0)) = if a < j then 1 else 0 := fun a => by
                by_cases haj : a < j
                · simp only [haj, ↓reduceIte]
                  rw [Finset.sum_eq_single j]
                  · simp
                  · intro b _ hne; simp [hne]
                  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩) hnot
                · simp only [haj, ↓reduceIte]
                  exact Finset.sum_eq_zero fun b hb => by
                    have hab := (Finset.mem_filter.mp hb).2
                    split_ifs with h
                    · exact absurd (h ▸ hab) haj
                    · rfl
              simp_rw [hinner2, Finset.sum_boole, Nat.cast_id]
    refine hbound.trans ?_
    have hunion : (Finset.univ.filter (fun b : Fin n => j < b)) ∪
        (Finset.univ.filter (fun a : Fin n => a < j)) = Finset.univ.erase j := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
    have hdisj : Disjoint (Finset.univ.filter (fun b : Fin n => j < b))
        (Finset.univ.filter (fun a : Fin n => a < j)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      exact lt_asymm hx₁.2 hx₂.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  have hQ_deg : ∀ j : Fin n, Q.degreeOf j < S.card := fun j => by
    calc Q.degreeOf j ≤ Tpoly.det.degreeOf j + Vpoly.degreeOf j := MvPolynomial.degreeOf_mul_le _ _ _
      _ ≤ (k - 1) + (n - 1) := Nat.add_le_add (hT_deg j) (hV_deg j)
      _ < S.card := by omega
  obtain ⟨α, hαS, hQ_eval⟩ := mvPoly_ne_zero_exists_eval_ne_zero Q S hQ_ne hQ_deg
  have hTeval_ne : MvPolynomial.eval α Tpoly.det ≠ 0 := by
    intro h0
    apply hQ_eval
    simp [Q, h0]
  have hVeval_ne : MvPolynomial.eval α Vpoly ≠ 0 := by
    intro h0
    apply hQ_eval
    simp [Q, h0]
  have hα_inj : Function.Injective α := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hVeval_ne
      simp only [Vpoly, map_prod, map_sub, MvPolynomial.eval_X]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩) ?_
      rw [hab, sub_self]
    · apply hVeval_ne
      simp only [Vpoly, map_prod, map_sub, MvPolynomial.eval_X]
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩) ?_
      rw [hab, sub_self]
  let T : Matrix (Fin k) (Fin k) F := (MvPolynomial.eval α).mapMatrix Tpoly
  have hTdet : T.det ≠ 0 := by
    have hm : ((MvPolynomial.eval α).mapMatrix Tpoly).det = MvPolynomial.eval α Tpoly.det :=
      (RingHom.map_det (MvPolynomial.eval α) Tpoly).symm
    change ((MvPolynomial.eval α).mapMatrix Tpoly).det ≠ 0
    rw [hm]
    exact hTeval_ne
  have hMDS : IsMDSMatrix (T * vandermondeRect k α) :=
    isMDSMatrix_mul_of_det_ne_zero hTdet (isMDSMatrix_vandermondeRect_of_injective hkn hα_inj)
  have hReal : RealizesZeroPattern (T * vandermondeRect k α) Z := by
    intro i j hj
    have hj' : j ∈ Z' i := hsub i hj
    let p_i : Polynomial (MvPolynomial (Fin n) F) := rowPoly F (V i) 0
    have hdeg_p : (p_i.map (MvPolynomial.eval α)).natDegree ≤ k - 1 := by
      refine Polynomial.natDegree_map_le.trans ?_
      refine (natDegree_rowPoly_le F (V i) 0).trans ?_
      rw [hwt i, zero_add]
    have hsum_eval : (T * vandermondeRect k α) i j =
        (p_i.map (MvPolynomial.eval α)).eval (α j) := by
      have hpoly_eq := poly_eq_sum_fin hk (p_i.map (MvPolynomial.eval α)) hdeg_p
      have hev := congrArg (Polynomial.eval (α j)) hpoly_eq
      rw [Polynomial.eval_finsetSum] at hev
      rw [hev, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [T, RingHom.mapMatrix_apply, Matrix.map_apply, vandermondeRect_apply,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.coeff_map]
      rw [hrow_eq i d]
    rw [hsum_eval]
    simp only [p_i, rowPoly, pow_zero, one_mul, V, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      MvPolynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj']
  exact ⟨α, T, hαS, hα_inj, hTdet, hMDS, hReal⟩

/-- **Lovett's `GM-MDS` Realization Theorem (Finite Fields `q ≥ n + k - 1`):**
Every Hall-admissible `k × n` zero pattern (`1 ≤ k ≤ n`) over a finite field `F` of size
`|F| ≥ n + k - 1` is realized by an MDS matrix `G = T * vandermondeRect k α` with invertible `T`
and distinct evaluation points `α`. -/
theorem lovett_gm_mds_theorem (F : Type*) [Field F] [Fintype F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hq : n + k - 1 ≤ Fintype.card F)
    {Z : ZeroPattern k n} (hZ : IsHallAdmissible Z) :
    ∃ (α : Fin n → F) (T : Matrix (Fin k) (Fin k) F),
      Function.Injective α ∧
      T.det ≠ 0 ∧
      IsMDSMatrix (T * vandermondeRect k α) ∧
      RealizesZeroPattern (T * vandermondeRect k α) Z := by
  obtain ⟨α, T, _, hα, hT, hMDS, hReal⟩ :=
    lovett_gm_mds_on_finset F hk hkn Finset.univ (by simpa [Finset.card_univ] using hq) hZ
  exact ⟨α, T, hα, hT, hMDS, hReal⟩

/-- **Lovett's `GM-MDS` Realization Theorem (Infinite Fields):**
Every Hall-admissible `k × n` zero pattern (`1 ≤ k ≤ n`) over an infinite field `F` is
realized by a Vandermonde-transformed MDS matrix `G = T * vandermondeRect k α`. -/
theorem lovett_gm_mds_theorem_infinite (F : Type*) [Field F] [Infinite F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {Z : ZeroPattern k n} (hZ : IsHallAdmissible Z) :
    ∃ (α : Fin n → F) (T : Matrix (Fin k) (Fin k) F),
      Function.Injective α ∧
      T.det ≠ 0 ∧
      IsMDSMatrix (T * vandermondeRect k α) ∧
      RealizesZeroPattern (T * vandermondeRect k α) Z := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F (n + k - 1)
  obtain ⟨α, T, _, hα, hT, hMDS, hReal⟩ :=
    lovett_gm_mds_on_finset F hk hkn S (by rw [hS]) hZ
  exact ⟨α, T, hα, hT, hMDS, hReal⟩

/-! ## Section 5: Concrete `decide` Witnesses over `𝔽₁₁` (`ZMod 11`) -/

section Witnesses

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Admissible `3 × 6` zero pattern `[{0, 1}, {2, 3}, {4, 5}]`. -/
def zGood_3_6 : ZeroPattern 3 6 := ![{0, 1}, {2, 3}, {4, 5}]

/-- Concrete `decide` certificate that `zGood_3_6` satisfies Hall admissibility. -/
theorem zGood_3_6_hall : IsHallAdmissible zGood_3_6 := by decide

/-- Explicit evaluation points `[0, 1, 2, 3, 4, 5]` in `ZMod 11`. -/
def alpha_good_11 : Fin 6 → ZMod 11 := ![0, 1, 2, 3, 4, 5]

/-- Explicit invertible `3 × 3` transformation matrix whose rows are the coefficients of
`X(X - 1)`, `(X - 2)(X - 3)`, and `(X - 4)(X - 5)` over `ZMod 11`. -/
def T_good_11 : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  ![![0, 10, 1], ![6, 6, 1], ![9, 2, 1]]

/-- Concrete `3 × 6` Vandermonde-transformed generator matrix over `ZMod 11`. -/
def G_good_11 : Matrix (Fin 3) (Fin 6) (ZMod 11) :=
  T_good_11 * vandermondeRect 3 alpha_good_11

/-- Invertibility of `T_good_11` (`det = 10 ≠ 0 mod 11`), verified by `decide`. -/
theorem T_good_11_det_ne_zero : T_good_11.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  decide

/-- `G_good_11` is MDS (all 20 `3 × 3` minors are nonzero over `ZMod 11`). -/
theorem G_good_11_isMDS : IsMDSMatrix G_good_11 :=
  isMDSMatrix_mul_of_det_ne_zero T_good_11_det_ne_zero
    (isMDSMatrix_vandermondeRect_of_injective (by decide) (by decide : Function.Injective alpha_good_11))

/-- Explicit `decide` check of the `(0, 2, 4)` minor of `G_good_11` (`det ≠ 0 mod 11`). -/
theorem G_good_11_minor_024_ne_zero :
    (G_good_11.submatrix id (⟨![0, 2, 4], by decide⟩ : Fin 3 ↪ Fin 6)).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  decide

/-- `G_good_11` realizes `zGood_3_6` with exact zero support, verified by `decide`. -/
theorem G_good_11_realizes_exact : RealizesZeroPatternExact G_good_11 zGood_3_6 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Hall-violating `3 × 6` zero pattern `[{0, 1}, {0, 1}, {4, 5}]`. -/
def zBad_3_6 : ZeroPattern 3 6 := ![{0, 1}, {0, 1}, {4, 5}]

/-- `zBad_3_6` fails Hall admissibility, verified by `decide`. -/
theorem zBad_3_6_not_hall : ¬ IsHallAdmissible zBad_3_6 := by decide

/-- Explicit Hall violation on `I = {0, 1}` (`2 + 2 > 3`), verified by `decide`. -/
theorem zBad_3_6_hall_witness_01 :
    ¬ (({0, 1} : Finset (Fin 3)).card + (commonZeros zBad_3_6 {0, 1}).card ≤ 3) := by decide

/-- Column triple `(0, 1, 2)` in `Fin 6`. -/
def c012_3_6 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide⟩

/-- Every `3 × 6` matrix over any field `F` realizing `zBad_3_6` forces the `(0, 1, 2)` minor
to vanish identically. -/
theorem zBad_3_6_forces_minor_012_zero {F : Type*} [Field F]
    (G : Matrix (Fin 3) (Fin 6) F) (hReal : RealizesZeroPattern G zBad_3_6) :
    (G.submatrix id c012_3_6).det = 0 := by
  have h00 : G 0 0 = 0 := hReal 0 0 (by decide)
  have h01 : G 0 1 = 0 := hReal 0 1 (by decide)
  have h10 : G 1 0 = 0 := hReal 1 0 (by decide)
  have h11 : G 1 1 = 0 := hReal 1 1 (by decide)
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, c012_3_6, h00, h01, h10, h11]

/-- Consequence: no `3 × 6` matrix realizing `zBad_3_6` over any field is MDS. -/
theorem zBad_3_6_unrealizable_mds {F : Type*} [Field F]
    (G : Matrix (Fin 3) (Fin 6) F) (hReal : RealizesZeroPattern G zBad_3_6) :
    ¬ IsMDSMatrix G :=
  fun hMDS => (hMDS.2 c012_3_6) (zBad_3_6_forces_minor_012_zero G hReal)

end Witnesses

end PNP.Lovett18GMMDS
