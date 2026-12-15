/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.CharP.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import PNP.Meshulam17PfaffianNullstellensatzCore

/-!
# Generalized Rank, Graphical Matrix Spaces, and Leading-Edge Order Reversal

This module builds the core definitions and structural bridges for Guterman, Meshulam, and
Spiridonov (*Israel J. Math.* 2023):
1. Generalized matrix functions `schurFunc` over commutative rings, generalized rank `genRank`,
   and subspace maximal generalized rank `maxGenRank`, with `genRank_zero` unconditionally `0` and
   `genRank_sgn_eq_rank` matching standard matrix rank via a minor characterization.
2. Field characteristic helpers (`(2 : F) ≠ 0 ↔ ringChar F ≠ 2`) and the `GF(2)` collapse
   `schurFunc ω B = B.det` whenever `|F| < 3` and `ω` is nonvanishing.
3. Bipartite graphical matrix spaces `bipartiteMatSpace` (`M_B(F)`), alternating graphical matrix
   spaces `altGraphMatSpace` (`A_G(F)`), and their matching/cover numbers.
4. Leading lexicographic support positions `leadingLexSet` on `S \ {0}`, proving
   `(leadingLexSet S).card = Module.finrank F S`, and the `Fin.rev` order-reversal bridge
   `revMat A = A.submatrix Fin.rev Fin.rev` connecting `leadingLexPos` to `colexMaxPos`.
-/

namespace PNP.GMS22GenRankMatrixSpaceCore

open PNP.Meshulam17PfaffianNullstellensatzCore
open scoped Matrix

section FieldCharacteristic

/-- Equivalence between `2 ≠ 0` and `ringChar F ≠ 2` over any field. -/
theorem two_ne_zero_iff_ringChar_ne_two (F : Type*) [Field F] : (2 : F) ≠ 0 ↔ ringChar F ≠ 2 := by
  refine ⟨fun h2 hch => ?_, fun hch => Ring.two_ne_zero hch⟩
  apply h2
  have h0 : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (by rw [hch])
  exact_mod_cast h0

/-- Over any field with fewer than `3` elements, every element is `0` or `1`. -/
theorem field_eq_zero_or_one_of_not_atLeast3 {F : Type*} [Field F]
    (hF : ¬ HasAtLeastCard F 3) (a : F) : a = 0 ∨ a = 1 := by
  classical
  by_contra h
  push Not at h
  apply hF
  refine ⟨{0, 1, a}, ?_⟩
  have hnot : (0 : F) ∉ ({1, a} : Finset F) := by simp [h.1.symm]
  have hpair : ({1, a} : Finset F).card = 2 := Finset.card_pair (fun heq => h.2 heq.symm)
  rw [Finset.card_insert_of_notMem hnot, hpair]

/-- Over any field with fewer than `3` elements, `-1 = 1` (so characteristic is `2`). -/
theorem neg_one_eq_one_of_not_atLeast3 {F : Type*} [Field F]
    (hF : ¬ HasAtLeastCard F 3) : (-1 : F) = 1 := by
  rcases field_eq_zero_or_one_of_not_atLeast3 hF (1 + 1 : F) with h | h
  · exact neg_eq_iff_add_eq_zero.mpr h
  · exfalso
    apply one_ne_zero (α := F)
    have hsub := congrArg (fun x : F => x - 1) h
    rwa [add_sub_cancel_right, sub_self] at hsub

end FieldCharacteristic

section SchurAndGenRank

/-- A sequence of permutation weight functions `ω r : Perm (Fin r) → R` for all sizes `r : ℕ`. -/
abbrev WeightSeq (R : Type*) := ∀ r : ℕ, Equiv.Perm (Fin r) → R

/-- A weight sequence is nonvanishing when `ω r σ ≠ 0` for every size `r` and permutation `σ`. -/
def NonvanishingWeight {R : Type*} [Zero R] (ω : WeightSeq R) : Prop :=
  ∀ (r : ℕ) (σ : Equiv.Perm (Fin r)), ω r σ ≠ 0

/-- The generalized matrix function `d_ω(B) = ∑ σ, ω σ * ∏ i, B i (σ i)`. -/
def schurFunc {r : ℕ} {R : Type*} [CommRing R]
    (ω : Equiv.Perm (Fin r) → R) (B : Matrix (Fin r) (Fin r) R) : R :=
  ∑ σ : Equiv.Perm (Fin r), ω σ * ∏ i : Fin r, B i (σ i)

/-- The sign weight sequence defining the determinant. -/
def sgnWeight (R : Type*) [CommRing R] : WeightSeq R :=
  fun _ σ => ((Equiv.Perm.sign σ : ℤ) : R)

/-- The constant-`1` weight sequence defining the permanent. -/
def trivWeight (R : Type*) [One R] : WeightSeq R :=
  fun _ _ => 1

/-- The sign weight sequence is nonvanishing over every field. -/
theorem sgnWeight_nonvanishing (F : Type*) [Field F] : NonvanishingWeight (sgnWeight F) := by
  intro r σ
  unfold sgnWeight
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h]

/-- The constant-`1` weight sequence is nonvanishing over every field. -/
theorem trivWeight_nonvanishing (F : Type*) [Field F] : NonvanishingWeight (trivWeight F) :=
  fun _ _ => one_ne_zero

/-- `schurFunc` with `sgnWeight` equals `Matrix.det`. -/
theorem schurFunc_sgn_eq_det {r : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin r) (Fin r) R) : schurFunc (sgnWeight R r) B = B.det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- `schurFunc` with `trivWeight` equals the permanent `∑ σ, ∏ i, B i (σ i)`. -/
theorem schurFunc_triv_eq_perm {r : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin r) (Fin r) R) :
    schurFunc (trivWeight R r) B = ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, B i (σ i) := by
  simp [schurFunc, trivWeight]

/-- `schurFunc` with `trivWeight` is invariant under matrix transpose. -/
theorem schurFunc_triv_transpose {r : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin r) (Fin r) R) :
    schurFunc (trivWeight R r) Bᵀ = schurFunc (trivWeight R r) B := by
  simp only [schurFunc, trivWeight, one_mul]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r))) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∏ i : Fin r, B (σ⁻¹ i) i) = ∏ i : Fin r, B i (σ i)
  exact Fintype.prod_equiv σ⁻¹ (fun i => B (σ⁻¹ i) i) (fun i => B i (σ i)) fun i => by simp

/-- Over a field with `|F| < 3` (hence `GF(2)`), every nonvanishing `schurFunc` equals `det`. -/
theorem schurFunc_eq_det_of_not_atLeast3 {r : ℕ} {F : Type*} [Field F]
    (hF : ¬ HasAtLeastCard F 3) {ω : Equiv.Perm (Fin r) → F} (hω : ∀ σ, ω σ ≠ 0)
    (B : Matrix (Fin r) (Fin r) F) : schurFunc ω B = B.det := by
  have h1 : ∀ c : F, c ≠ 0 → c = 1 := fun c hc =>
    (field_eq_zero_or_one_of_not_atLeast3 hF c).resolve_left hc
  have hm1 : (-1 : F) = 1 := neg_one_eq_one_of_not_atLeast3 hF
  rw [← schurFunc_sgn_eq_det]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hω1 : ω σ = 1 := h1 _ (hω σ)
  have hsgn1 : sgnWeight F r σ = 1 := by
    unfold sgnWeight
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hm1]
  rw [hω1, hsgn1]

/-- Over `GF(2)`, permanent and determinant agree for all square matrices. -/
theorem charTwo_per_eq_det {r : ℕ} (B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    schurFunc (trivWeight (ZMod 2) r) B = B.det := by
  have hnot3 : ¬ HasAtLeastCard (ZMod 2) 3 := by
    rintro ⟨S, hS⟩
    have hle := Finset.card_le_univ S
    rw [ZMod.card 2] at hle
    omega
  exact schurFunc_eq_det_of_not_atLeast3 hnot3 (trivWeight_nonvanishing (ZMod 2) r) B

/-- Ring homomorphisms commute with `schurFunc`. -/
theorem schurFunc_map {r : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ω : Equiv.Perm (Fin r) → R) (B : Matrix (Fin r) (Fin r) R) :
    schurFunc (fun σ => f (ω σ)) (B.map f) = f (schurFunc ω B) := by
  simp only [schurFunc, Matrix.map_apply, map_sum, map_mul, map_prod]

/-- Order-preserving submatrix extracted from finsets `I` and `J` of cardinality `r`. -/
noncomputable def submatrixOrdered {m n r : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hI : I.card = r) (hJ : J.card = r) : Matrix (Fin r) (Fin r) R :=
  A.submatrix (fun a => (I.orderIsoOfFin hI a).1) (fun b => (J.orderIsoOfFin hJ b).1)

/-- Order-preserving submatrix extracted from explicit order embeddings `eI` and `eJ`. -/
def submatrixEmb {m n r : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (eI : Fin r ↪o Fin m) (eJ : Fin r ↪o Fin n) : Matrix (Fin r) (Fin r) R :=
  A.submatrix eI eJ

/-- Predicate asserting that `A` admits a generalized rank witness of order `r` (`0` trivially). -/
noncomputable def hasGenRankWitness {m n : ℕ} {R : Type*} [CommRing R]
    (ω : WeightSeq R) (A : Matrix (Fin m) (Fin n) R) (r : ℕ) : Prop :=
  r = 0 ∨ (1 ≤ r ∧ ∃ (I : Finset (Fin m)) (J : Finset (Fin n))
    (hI : I.card = r) (hJ : J.card = r), schurFunc (ω r) (submatrixOrdered A I J hI hJ) ≠ 0)

/-- Generalized rank `rk_ω(A)` of an `m × n` matrix `A`, equal to `0` on the zero matrix. -/
noncomputable def genRank {m n : ℕ} {R : Type*} [CommRing R]
    (ω : WeightSeq R) (A : Matrix (Fin m) (Fin n) R) : ℕ := by
  classical
  exact ((Finset.range (min m n + 1)).filter (hasGenRankWitness ω A)).sup id

/-- The zero matrix has generalized rank `0` for every weight sequence `ω`. -/
@[simp]
theorem genRank_zero {m n : ℕ} {R : Type*} [CommRing R] (ω : WeightSeq R) :
    genRank ω (0 : Matrix (Fin m) (Fin n) R) = 0 := by
  classical
  unfold genRank
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun r hr => ?_
  rcases (Finset.mem_filter.mp hr).2 with rfl | ⟨hr1, I, J, hI, hJ, hne⟩
  · exact le_rfl
  · exfalso
    apply hne
    have hr0 : (⟨0, hr1⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
    simp only [schurFunc, submatrixOrdered, Matrix.submatrix_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun σ _ =>
      mul_eq_zero_of_right _ (Finset.prod_eq_zero hr0 rfl)

/-- Every witness of order `r ≤ min m n` lower-bounds `genRank ω A`. -/
theorem le_genRank_of_witness {m n r : ℕ} {R : Type*} [CommRing R] (ω : WeightSeq R)
    {A : Matrix (Fin m) (Fin n) R} (hr : r ≤ min m n) (hw : hasGenRankWitness ω A r) :
    r ≤ genRank ω A := by
  classical
  unfold genRank
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hw⟩)

/-- Convenience witness lemma for `1 ≤ r` and an explicit nonzero `r × r` generalized minor. -/
theorem le_genRank_of_submatrixOrdered {m n r : ℕ} {R : Type*} [CommRing R] (ω : WeightSeq R)
    {A : Matrix (Fin m) (Fin n) R} (hr : 1 ≤ r) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hI : I.card = r) (hJ : J.card = r)
    (hne : schurFunc (ω r) (submatrixOrdered A I J hI hJ) ≠ 0) :
    r ≤ genRank ω A := by
  have hrm : r ≤ min m n := by
    have hm := hI ▸ Finset.card_le_univ I
    have hn := hJ ▸ Finset.card_le_univ J
    simp only [Fintype.card_fin] at hm hn
    exact le_min hm hn
  exact le_genRank_of_witness ω hrm (Or.inr ⟨hr, I, J, hI, hJ, hne⟩)

/-- `genRank ω A` never exceeds `min m n`. -/
theorem genRank_le_min {m n : ℕ} {R : Type*} [CommRing R] (ω : WeightSeq R)
    (A : Matrix (Fin m) (Fin n) R) : genRank ω A ≤ min m n := by
  classical
  unfold genRank
  refine Finset.sup_le fun r hr => ?_
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)

/-- Characterization of `genRank ω A ≤ k` via vanishing of all `r × r` generalized minors
with `k < r`. -/
theorem genRank_le_iff {m n k : ℕ} {R : Type*} [CommRing R] (ω : WeightSeq R)
    (A : Matrix (Fin m) (Fin n) R) :
    genRank ω A ≤ k ↔
      ∀ r, k < r → ∀ (I : Finset (Fin m)) (J : Finset (Fin n))
        (hI : I.card = r) (hJ : J.card = r),
        schurFunc (ω r) (submatrixOrdered A I J hI hJ) = 0 := by
  constructor
  · intro hle r hr I J hI hJ
    by_contra hne
    have h1 : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le k) hr
    have hrle := le_genRank_of_submatrixOrdered ω h1 I J hI hJ hne
    omega
  · intro hvan
    classical
    unfold genRank
    refine Finset.sup_le fun r hr => ?_
    rcases (Finset.mem_filter.mp hr).2 with rfl | ⟨_, I, J, hI, hJ, hne⟩
    · exact Nat.zero_le k
    · by_contra hk
      exact hne (hvan r (Nat.lt_of_not_ge hk) I J hI hJ)

/-- Transpose invariance of `genRank (trivWeight R)`. -/
theorem genRank_triv_transpose {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    genRank (trivWeight R) Aᵀ = genRank (trivWeight R) A := by
  have heq : ∀ r, hasGenRankWitness (trivWeight R) Aᵀ r ↔ hasGenRankWitness (trivWeight R) A r := by
    intro r
    constructor <;> rintro (rfl | ⟨hr1, I, J, hI, hJ, hne⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hr1, J, I, hJ, hI, ?_⟩
      have htr : submatrixOrdered A J I hJ hI = (submatrixOrdered Aᵀ I J hI hJ)ᵀ := by
        ext a b; rfl
      rw [htr, schurFunc_triv_transpose]
      exact hne
    · exact Or.inl rfl
    · refine Or.inr ⟨hr1, J, I, hJ, hI, ?_⟩
      have htr : submatrixOrdered Aᵀ J I hJ hI = (submatrixOrdered A I J hI hJ)ᵀ := by
        ext a b; rfl
      rw [htr, schurFunc_triv_transpose]
      exact hne
  classical
  unfold genRank
  rw [min_comm n m]
  congr 1
  ext r
  simp only [Finset.mem_filter, heq]

/-- Minor characterization of ordinary matrix rank using order-preserving `submatrixOrdered`. -/
theorem exists_submatrixOrdered_det_ne_zero_of_le_rank {m n k : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (hk : k ≤ A.rank) :
    ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k),
      (submatrixOrdered A I J hI hJ).det ≠ 0 := by
  obtain ⟨κ₁, a₁, ha₁_inj, ha₁_sp, ha₁_li⟩ := exists_linearIndependent' F A.row
  have : Finite κ₁ := Finite.of_injective a₁ ha₁_inj
  let : Fintype κ₁ := Fintype.ofFinite κ₁
  have hcard₁ : k ≤ Fintype.card κ₁ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ha₁_li, Set.finrank, ha₁_sp,
      ← Matrix.rank_eq_finrank_span_row]
    exact hk
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset κ₁))
    (by simpa using hcard₁)
  let e₁ : Fin k ≃ s₁ := (s₁.equivFinOfCardEq hs₁).symm
  let rMap : Fin k → Fin m := fun i => a₁ (e₁ i).1
  have hrMap_inj : Function.Injective rMap := fun _ _ h =>
    e₁.injective (Subtype.ext (ha₁_inj h))
  have hr_li : LinearIndependent F (A.submatrix rMap id).row := by
    have hcomp : (A.submatrix rMap id).row = (A.row ∘ a₁) ∘ (fun i => (e₁ i).1) := by
      ext i j; rfl
    rw [hcomp]
    exact ha₁_li.comp (fun i => (e₁ i).1) fun _ _ h => e₁.injective (Subtype.ext h)
  have hA₁_rk : (A.submatrix rMap id)ᵀ.rank = k := by
    rw [Matrix.rank_transpose, hr_li.rank_matrix, Fintype.card_fin]
  obtain ⟨κ₂, a₂, ha₂_inj, ha₂_sp, ha₂_li⟩ :=
    exists_linearIndependent' F (A.submatrix rMap id)ᵀ.row
  have : Finite κ₂ := Finite.of_injective a₂ ha₂_inj
  let : Fintype κ₂ := Fintype.ofFinite κ₂
  have hcard₂ : k ≤ Fintype.card κ₂ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ha₂_li, Set.finrank, ha₂_sp,
      ← Matrix.rank_eq_finrank_span_row]
    exact hA₁_rk.ge
  obtain ⟨s₂, -, hs₂⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset κ₂))
    (by simpa using hcard₂)
  let e₂ : Fin k ≃ s₂ := (s₂.equivFinOfCardEq hs₂).symm
  let cMap : Fin k → Fin n := fun j => a₂ (e₂ j).1
  have hcMap_inj : Function.Injective cMap := fun _ _ h =>
    e₂.injective (Subtype.ext (ha₂_inj h))
  have hc_li : LinearIndependent F (A.submatrix rMap cMap)ᵀ.row := by
    have hcomp : (A.submatrix rMap cMap)ᵀ.row =
        ((A.submatrix rMap id)ᵀ.row ∘ a₂) ∘ (fun j => (e₂ j).1) := by
      ext j i; rfl
    rw [hcomp]
    exact ha₂_li.comp (fun j => (e₂ j).1) fun _ _ h => e₂.injective (Subtype.ext h)
  have hBdet : (A.submatrix rMap cMap).det ≠ 0 := by
    have hunitT : IsUnit (A.submatrix rMap cMap)ᵀ := Matrix.linearIndependent_rows_iff_isUnit.mp hc_li
    have hunit : IsUnit (A.submatrix rMap cMap) := (Matrix.isUnit_transpose _).mp hunitT
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  let I : Finset (Fin m) := Finset.univ.image rMap
  let J : Finset (Fin n) := Finset.univ.image cMap
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hrMap_inj, Finset.card_univ, Fintype.card_fin]
  have hJ : J.card = k := by
    rw [Finset.card_image_of_injective _ hcMap_inj, Finset.card_univ, Fintype.card_fin]
  have hσ_mem : ∀ a : Fin k, ∃ i : Fin k, rMap i = (I.orderIsoOfFin hI a).1 := fun a => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (I.orderIsoOfFin hI a).2
    exact ⟨i, hi⟩
  have hτ_mem : ∀ b : Fin k, ∃ j : Fin k, cMap j = (J.orderIsoOfFin hJ b).1 := fun b => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (J.orderIsoOfFin hJ b).2
    exact ⟨j, hj⟩
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun a => Classical.choose (hσ_mem a))
    ((Finite.injective_iff_bijective).mp fun a₁ a₂ h => by
      apply (I.orderIsoOfFin hI).injective (Subtype.ext ?_)
      rw [← Classical.choose_spec (hσ_mem a₁), h, Classical.choose_spec (hσ_mem a₂)])
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun b => Classical.choose (hτ_mem b))
    ((Finite.injective_iff_bijective).mp fun b₁ b₂ h => by
      apply (J.orderIsoOfFin hJ).injective (Subtype.ext ?_)
      rw [← Classical.choose_spec (hτ_mem b₁), h, Classical.choose_spec (hτ_mem b₂)])
  have hsub_eq : submatrixOrdered A I J hI hJ = (A.submatrix rMap cMap).submatrix σ τ := by
    ext a b
    simp only [submatrixOrdered, Matrix.submatrix_apply, σ, τ, Equiv.ofBijective_apply]
    rw [Classical.choose_spec (hσ_mem a), Classical.choose_spec (hτ_mem b)]
  refine ⟨I, J, hI, hJ, ?_⟩
  have hsub1 : (A.submatrix rMap cMap).submatrix σ τ =
      ((A.submatrix rMap cMap).submatrix σ id).submatrix id τ := by
    ext a b; rfl
  rw [hsub_eq, hsub1, Matrix.det_permute', Matrix.det_permute]
  refine mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]) ?_
  refine mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) hBdet

/-- `genRank` with `sgnWeight` coincides with ordinary matrix rank over every field. -/
theorem genRank_sgn_eq_rank {m n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin n) F) : genRank (sgnWeight F) A = A.rank := by
  apply le_antisymm
  · rw [genRank_le_iff]
    intro r hr I J hI hJ
    rw [schurFunc_sgn_eq_det]
    by_contra hdet
    have hrk : r ≤ A.rank := by
      have hsub := Matrix.rank_of_det_ne_zero hdet
      rw [Fintype.card_fin] at hsub
      exact hsub ▸ Matrix.rank_submatrix_le A _ _
    omega
  · by_cases hr0 : A.rank = 0
    · simp [hr0]
    · obtain ⟨I, J, hI, hJ, hdet⟩ := exists_submatrixOrdered_det_ne_zero_of_le_rank (le_refl A.rank)
      refine le_genRank_of_submatrixOrdered (sgnWeight F) (Nat.pos_of_ne_zero hr0) I J hI hJ ?_
      rwa [schurFunc_sgn_eq_det]

/-- Maximal generalized rank `ρ_ω(S) = max_{A ∈ S} rk_ω(A)` of a matrix subspace `S`. -/
noncomputable def maxGenRank {m n : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) : ℕ := by
  classical
  exact (Finset.range (min m n + 1)).sup fun r => if (∃ A ∈ S, hasGenRankWitness ω A r) then r else 0

/-- Every matrix in `S` has generalized rank at most `maxGenRank ω S`. -/
theorem genRank_le_maxGenRank {m n : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    {S : Submodule F (Matrix (Fin m) (Fin n) F)} {A : Matrix (Fin m) (Fin n) F} (hA : A ∈ S) :
    genRank ω A ≤ maxGenRank ω S := by
  classical
  unfold genRank maxGenRank
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨hr_rng, hw⟩ := Finset.mem_filter.mp hr
  have hle := Finset.le_sup (f := fun r => if (∃ A ∈ S, hasGenRankWitness ω A r) then r else 0) hr_rng
  simpa [show ∃ A ∈ S, hasGenRankWitness ω A r from ⟨A, hA, hw⟩] using hle

/-- Characterization of `maxGenRank ω S ≤ k`. -/
theorem maxGenRank_le_iff {m n k : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) :
    maxGenRank ω S ≤ k ↔ ∀ A ∈ S, genRank ω A ≤ k := by
  constructor
  · intro hle A hA
    exact le_trans (genRank_le_maxGenRank ω hA) hle
  · intro hle
    classical
    unfold maxGenRank
    refine Finset.sup_le fun r hr => ?_
    split_ifs with hex
    · obtain ⟨A, hA, hw⟩ := hex
      exact le_trans (le_genRank_of_witness ω (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) hw) (hle A hA)
    · exact Nat.zero_le k

private theorem exists_mem_sup_eq_nat {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, s.sup f = f a := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s has ih =>
      rw [Finset.sup_insert]
      by_cases hne : s.Nonempty
      · obtain ⟨b, hb, hsup⟩ := ih hne
        rw [hsup]
        rcases le_total (f a) (f b) with hle | hle
        · exact ⟨b, Finset.mem_insert_of_mem hb, max_eq_right hle⟩
        · exact ⟨a, Finset.mem_insert_self a s, max_eq_left hle⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩

/-- Witness attaining `genRank ω A = maxGenRank ω S` inside `S`. -/
theorem exists_genRank_eq_maxGenRank {m n : ℕ} {F : Type*} [Field F] (ω : WeightSeq F)
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) :
    ∃ A ∈ S, genRank ω A = maxGenRank ω S := by
  classical
  let g : ℕ → ℕ := fun r => if (∃ A ∈ S, hasGenRankWitness ω A r) then r else 0
  have hne : (Finset.range (min m n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨r, hr_rng, hr_eq⟩ := exists_mem_sup_eq_nat (Finset.range (min m n + 1)) hne g
  change maxGenRank ω S = g r at hr_eq
  by_cases hg : ∃ A ∈ S, hasGenRankWitness ω A r
  · obtain ⟨A, hA, hw⟩ := hg
    refine ⟨A, hA, le_antisymm (genRank_le_maxGenRank ω hA) ?_⟩
    rw [hr_eq]; dsimp [g]; simp only [show ∃ A ∈ S, hasGenRankWitness ω A r from ⟨A, hA, hw⟩, ↓reduceIte]
    exact le_genRank_of_witness ω (Nat.le_of_lt_succ (Finset.mem_range.mp hr_rng)) hw
  · refine ⟨0, S.zero_mem, le_antisymm (genRank_le_maxGenRank ω S.zero_mem) ?_⟩
    rw [hr_eq]; dsimp [g]; simp only [hg, ↓reduceIte, Nat.zero_le]

/-- `maxGenRank (trivWeight F)` is invariant under matrix transpose. -/
theorem maxGenRank_triv_transpose {m n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) :
    maxGenRank (trivWeight F) (S.map (Matrix.transposeLinearEquiv (Fin m) (Fin n) F F).toLinearMap) =
      maxGenRank (trivWeight F) S := by
  let S' := S.map (Matrix.transposeLinearEquiv (Fin m) (Fin n) F F).toLinearMap
  apply le_antisymm
  · rw [maxGenRank_le_iff]
    rintro B ⟨A, hA, rfl⟩
    change genRank (trivWeight F) Aᵀ ≤ maxGenRank (trivWeight F) S
    rw [genRank_triv_transpose]
    exact genRank_le_maxGenRank (trivWeight F) hA
  · rw [maxGenRank_le_iff]
    intro A hA
    rw [← genRank_triv_transpose A]
    exact genRank_le_maxGenRank (trivWeight F) ⟨A, hA, rfl⟩

end SchurAndGenRank

section GraphicalSpaces

/-- Bipartite graphical matrix space `M_B(F)` of matrices supported on `B ⊆ [m] × [n]`. -/
def bipartiteMatSpace {m n : ℕ} (F : Type*) [Field F] (B : Fin m → Fin n → Prop) :
    Submodule F (Matrix (Fin m) (Fin n) F) where
  carrier := {A | ∀ i j, A i j ≠ 0 → B i j}
  zero_mem' := fun _ _ h => absurd rfl h
  add_mem' := fun {a b} hA hB i j hij => by
    by_contra hnot
    have ha0 : a i j = 0 := not_not.mp fun h0 => hnot (hA i j h0)
    have hb0 : b i j = 0 := not_not.mp fun h0 => hnot (hB i j h0)
    exact hij (by simp [ha0, hb0])
  smul_mem' := fun c _ hA i j hij => by
    apply hA i j
    intro h0
    apply hij
    simp [h0]

/-- A set `M ⊆ Fin m × Fin n` is a bipartite matching in `B` when distinct edges share neither
row nor column. -/
def IsBipartiteMatching {m n : ℕ} (B : Fin m → Fin n → Prop) (M : Finset (Fin m × Fin n)) : Prop :=
  (∀ e ∈ M, B e.1 e.2) ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- Maximum matching cardinality `ν(B)` of a bipartite relation `B ⊆ [m] × [n]`. -/
noncomputable def bipartiteMatchingNum {m n : ℕ} (B : Fin m → Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (IsBipartiteMatching B)).sup Finset.card

/-- A pair `(I, J)` is a bipartite vertex cover of `B` when every edge of `B` meets `I` or `J`. -/
def IsBipartiteVertexCover {m n : ℕ} (B : Fin m → Fin n → Prop)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  ∀ i j, B i j → i ∈ I ∨ j ∈ J

/-- Alternating graphical matrix space `A_G(F)` of alternating matrices supported on simple edges `E`. -/
def altGraphMatSpace {n : ℕ} (F : Type*) [Field F] (E : Finset (Sym2 (Fin n))) :
    Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | IsAlternating A ∧ ∀ i j, A i j ≠ 0 → s(i, j) ∈ E}
  zero_mem' := ⟨⟨fun _ => rfl, fun _ _ => neg_zero.symm⟩, fun _ _ h => absurd rfl h⟩
  add_mem' := fun {a b} hA hB => ⟨⟨fun i => by simp [hA.1.1 i, hB.1.1 i],
    fun i j => by simp only [Matrix.add_apply]; rw [hA.1.2, hB.1.2]; ring⟩,
    fun i j hij => by
      by_contra hnot
      have ha0 : a i j = 0 := not_not.mp fun h0 => hnot (hA.2 i j h0)
      have hb0 : b i j = 0 := not_not.mp fun h0 => hnot (hB.2 i j h0)
      exact hij (by simp [ha0, hb0])⟩
  smul_mem' := fun c _ hA => ⟨⟨fun i => by simp [hA.1.1 i],
    fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; rw [hA.1.2, mul_neg]⟩,
    fun i j hij => hA.2 i j fun h0 => hij (by simp [h0])⟩

/-- Simple-edge matching number `ν(G)` of an undirected edge set `E ⊆ Sym2 (Fin n)`. -/
noncomputable def graphMatchingNum {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  matchingCount (E.filter fun e => ¬ e.IsDiag)

/-- `bipartiteMatSpace F B` has `leadingLexSet` equal to the finset of edges of `B`. -/
theorem leadingLexSet_bipartiteMatSpace {m n : ℕ} (F : Type*) [Field F]
    (B : Fin m → Fin n → Prop) [DecidableRel B] :
    ∃ (L : Finset (Fin m × Fin n)), L.card = Module.finrank F (bipartiteMatSpace F B) ∧
      ∀ p, p ∈ L ↔ B p.1 p.2 := by
  classical
  let L : Finset (Fin m × Fin n) := Finset.univ.filter fun p => B p.1 p.2
  refine ⟨L, ?_, fun p => by simp [L]⟩
  let E : L → bipartiteMatSpace F B := fun p =>
    ⟨Matrix.of fun i j => if i = p.1.1 ∧ j = p.1.2 then 1 else 0, by
      intro i j hij
      dsimp at hij
      split_ifs at hij with h
      · exact h.1 ▸ h.2 ▸ (Finset.mem_filter.mp p.2).2
      · exact absurd rfl hij⟩
  have hE_li : LinearIndependent F E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h0 := congrFun (congrFun (congrArg Subtype.val hc) p.1.1) p.1.2
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply] at h0
    rw [Finset.sum_eq_single p
      (fun q _ hne => by
        have hne' : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun h =>
          hne (Subtype.ext (Prod.ext h.1.symm h.2.symm))
        simp [hne'])
      (fun hp => absurd (Finset.mem_univ _) hp)] at h0
    simpa using h0
  have hE_sp : Submodule.span F (Set.range E) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨A, hA⟩
    have hEq : (⟨A, hA⟩ : bipartiteMatSpace F B) = ∑ p : L, A p.1.1 p.1.2 • E p := by
      apply Subtype.ext; ext i j
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
      by_cases hij : B i j
      · have hp : (⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ : L) ∈ Finset.univ :=
          Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
          (fun q _ hne => by
            have hne' : ¬ (i = q.1.1 ∧ j = q.1.2) := fun h =>
              hne (Subtype.ext (Prod.ext h.1.symm h.2.symm))
            simp [hne'])
          (fun h => absurd hp h)]
        simp
      · have hA0 : A i j = 0 := not_not.mp fun hnz => hij (hA i j hnz)
        rw [hA0]
        symm
        exact Finset.sum_eq_zero fun q _ => by
          have hq : B q.1.1 q.1.2 := (Finset.mem_filter.mp q.2).2
          have hne : ¬ (i = q.1.1 ∧ j = q.1.2) := fun h => hij (h.1 ▸ h.2 ▸ hq)
          simp [hne]
    rw [hEq]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [← Fintype.card_coe L, linearIndependent_iff_card_eq_finrank_span.mp hE_li,
    Set.finrank, hE_sp, finrank_top]

end GraphicalSpaces

section LeadingLexAndOrderReversal

/-- Row-major lexicographic order on matrix index pairs `Fin m × Fin n`. -/
def lexLe {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Linear index `i * n + j` representing row-major lexicographic order. -/
def lexIdx {m n : ℕ} (p : Fin m × Fin n) : ℕ :=
  p.1.1 * n + p.2.1

/-- Equivalence between `lexLe` and `≤` on `lexIdx`. -/
theorem lexLe_iff_lexIdx {m n : ℕ} (p q : Fin m × Fin n) : lexLe p q ↔ lexIdx p ≤ lexIdx q := by
  unfold lexLe lexIdx
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  dsimp
  have hj₁ := j₁.2; have hj₂ := j₂.2
  constructor
  · rintro (hlt | ⟨heq, hle⟩)
    · have hi : i₁.1 + 1 ≤ i₂.1 := hlt
      exact le_of_lt (calc i₁.1 * n + j₁.1 < i₁.1 * n + n := Nat.add_lt_add_left hj₁ _
        _ = (i₁.1 + 1) * n := by ring
        _ ≤ i₂.1 * n := Nat.mul_le_mul_right n hi
        _ ≤ i₂.1 * n + j₂.1 := Nat.le_add_right _ _)
    · rw [Fin.ext_iff.mp heq]; exact Nat.add_le_add_left hle _
  · intro hle
    rcases lt_trichotomy i₁ i₂ with hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨hi, Fin.le_def.mpr (by rw [Fin.ext_iff.mp hi] at hle; omega)⟩
    · have hi' : i₂.1 + 1 ≤ i₁.1 := hi
      have hbad : i₂.1 * n + j₂.1 < i₁.1 * n + j₁.1 := calc
        i₂.1 * n + j₂.1 < i₂.1 * n + n := Nat.add_lt_add_left hj₂ _
        _ = (i₂.1 + 1) * n := by ring
        _ ≤ i₁.1 * n := Nat.mul_le_mul_right n hi'
        _ ≤ i₁.1 * n + j₁.1 := Nat.le_add_right _ _
      omega

/-- Injectivity of `lexIdx`. -/
theorem lexIdx_inj {m n : ℕ} {p q : Fin m × Fin n} (h : lexIdx p = lexIdx q) : p = q := by
  have h1 : lexLe p q := (lexLe_iff_lexIdx p q).mpr h.le
  have h2 : lexLe q p := (lexLe_iff_lexIdx q p).mpr h.symm.le
  rcases h1 with hpq | ⟨heq, hle1⟩ <;> rcases h2 with hqp | ⟨_, hle2⟩
  · exact absurd (lt_trans hpq hqp) (lt_irrefl _)
  · exact absurd (le_of_eq ‹q.1 = p.1›) (not_le_of_gt hpq)
  · exact absurd (le_of_eq heq) (not_le_of_gt hqp)
  · exact Prod.ext heq (le_antisymm hle1 hle2)

private theorem exists_nonzero_entry_rect {m n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m) (Fin n) R} (hA : A ≠ 0) :
    ∃ p : Fin m × Fin n, A p.1 p.2 ≠ 0 := by
  by_contra h
  push Not at h
  apply hA; ext i j
  exact h (i, j)

/-- The lexicographically smallest position `(i, j)` where a nonzero matrix `A` is nonzero. -/
noncomputable def leadingLexPos {m n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin m) (Fin n) R) (hA : A ≠ 0) : Fin m × Fin n := by
  classical
  have hne : ((Finset.univ : Finset (Fin m × Fin n)).filter
      (fun p : Fin m × Fin n => A p.1 p.2 ≠ 0)).Nonempty :=
    let ⟨p, hp⟩ := exists_nonzero_entry_rect hA
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  exact Classical.choose <|
    Finset.exists_min_image
      ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p : Fin m × Fin n => A p.1 p.2 ≠ 0))
      lexIdx hne

/-- `A` is nonzero at `leadingLexPos A hA`. -/
theorem leadingLexPos_ne_zero {m n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin m) (Fin n) R) (hA : A ≠ 0) :
    A (leadingLexPos A hA).1 (leadingLexPos A hA).2 ≠ 0 := by
  classical
  have hne : ((Finset.univ : Finset (Fin m × Fin n)).filter
      (fun p : Fin m × Fin n => A p.1 p.2 ≠ 0)).Nonempty :=
    let ⟨p, hp⟩ := exists_nonzero_entry_rect hA
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hspec := Classical.choose_spec <|
    Finset.exists_min_image
      ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p : Fin m × Fin n => A p.1 p.2 ≠ 0))
      lexIdx hne
  exact (Finset.mem_filter.mp hspec.1).2

/-- Every nonzero entry `(i, j)` of `A` satisfies `lexLe (leadingLexPos A hA) (i, j)`. -/
theorem leadingLexPos_le {m n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin m) (Fin n) R) (hA : A ≠ 0) {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    lexLe (leadingLexPos A hA) (i, j) := by
  classical
  have hne : ((Finset.univ : Finset (Fin m × Fin n)).filter
      (fun p : Fin m × Fin n => A p.1 p.2 ≠ 0)).Nonempty :=
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hspec := Classical.choose_spec <|
    Finset.exists_min_image
      ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p : Fin m × Fin n => A p.1 p.2 ≠ 0))
      lexIdx hne
  exact (lexLe_iff_lexIdx _ _).mpr
    (hspec.2 (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))

/-- `A` vanishes strictly before `leadingLexPos A hA` in lexicographic order. -/
theorem eq_zero_of_lt_leadingLexPos {m n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m) (Fin n) R} (hA : A ≠ 0) {i : Fin m} {j : Fin n}
    (hlt : lexIdx (i, j) < lexIdx (leadingLexPos A hA)) : A i j = 0 := by
  by_contra hnz
  have hle := (lexLe_iff_lexIdx _ _).mp (leadingLexPos_le A hA hnz)
  omega

/-- The set `B(S)` of lexicographically leading positions of nonzero matrices `A ∈ S \ {0}`. -/
noncomputable def leadingLexSet {m n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) : Finset (Fin m × Fin n) := by
  classical
  exact Finset.univ.filter fun p =>
    ∃ (A : Matrix (Fin m) (Fin n) F) (_ : A ∈ S) (h0 : A ≠ 0), leadingLexPos A h0 = p

/-- Membership characterization for `leadingLexSet S`. -/
theorem mem_leadingLexSet {m n : ℕ} {F : Type*} [Field F]
    {S : Submodule F (Matrix (Fin m) (Fin n) F)} {p : Fin m × Fin n} :
    p ∈ leadingLexSet S ↔
      ∃ (A : Matrix (Fin m) (Fin n) F) (_ : A ∈ S) (h0 : A ≠ 0), leadingLexPos A h0 = p := by
  classical
  unfold leadingLexSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- For every matrix subspace `S`, `|(leadingLexSet S)| = dim S`. -/
theorem leadingLexSet_card_eq_finrank {m n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin m) (Fin n) F)) :
    (leadingLexSet S).card = Module.finrank F S := by
  classical
  apply le_antisymm
  · let W : leadingLexSet S → S := fun p =>
      ⟨Classical.choose (mem_leadingLexSet.mp p.2),
        Classical.choose (Classical.choose_spec (mem_leadingLexSet.mp p.2))⟩
    have hW0 : ∀ p : leadingLexSet S, (W p).1 ≠ 0 := fun p =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (mem_leadingLexSet.mp p.2)))
    have hWpos : ∀ p : leadingLexSet S, leadingLexPos (W p).1 (hW0 p) = p.1 := fun p =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (mem_leadingLexSet.mp p.2)))
    have hli : LinearIndependent F W := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p₀
      by_contra hc0
      let supp : Finset (leadingLexSet S) := Finset.univ.filter fun p => c p ≠ 0
      have hsupp_ne : supp.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
      obtain ⟨p_min, hp_mem, hp_le⟩ := Finset.exists_min_image supp (fun p => lexIdx p.1) hsupp_ne
      have hp_nz : c p_min ≠ 0 := (Finset.mem_filter.mp hp_mem).2
      have hval := congrFun (congrFun (congrArg Subtype.val hc) p_min.1.1) p_min.1.2
      simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hval
      rw [Finset.sum_eq_single p_min
        (fun q _ hne => by
          by_cases hcq : c q = 0
          · simp [hcq]
          · have hq_mem : q ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩
            have hle_idx := hp_le q hq_mem
            have hne_idx : lexIdx p_min.1 ≠ lexIdx q.1 := fun heq =>
              hne (Subtype.ext (lexIdx_inj heq).symm)
            have hlt : lexIdx p_min.1 < lexIdx q.1 := lt_of_le_of_ne hle_idx hne_idx
            rw [← hWpos q] at hlt
            rw [eq_zero_of_lt_leadingLexPos (hW0 q) hlt, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at hval
      have hWp : (W p_min).1 p_min.1.1 p_min.1.2 ≠ 0 := by
        have := leadingLexPos_ne_zero (W p_min).1 (hW0 p_min)
        rwa [hWpos p_min] at this
      exact hWp ((mul_eq_zero.mp hval).resolve_left hp_nz)
    calc (leadingLexSet S).card
        = Fintype.card (leadingLexSet S) := (Fintype.card_coe _).symm
      _ = Module.finrank F (Submodule.span F (Set.range W)) := by
          rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank]
      _ ≤ Module.finrank F S := (Submodule.span F (Set.range W)).finrank_le
  · let evalLex : S →ₗ[F] (leadingLexSet S → F) :=
      { toFun := fun A p => A.1 p.1.1 p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective evalLex := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨A, hAS⟩ hker
      apply Subtype.ext
      by_contra hA0
      let p := leadingLexPos A hA0
      have hp_mem : p ∈ leadingLexSet S := mem_leadingLexSet.mpr ⟨A, hAS, hA0, rfl⟩
      have h0 : (evalLex ⟨A, hAS⟩) ⟨p, hp_mem⟩ = 0 := by
        have := congrFun (LinearMap.mem_ker.mp hker) ⟨p, hp_mem⟩
        exact this
      exact leadingLexPos_ne_zero A hA0 h0
    calc Module.finrank F S
        = Module.finrank F (LinearMap.range evalLex) := (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank F (leadingLexSet S → F) := (LinearMap.range evalLex).finrank_le
      _ = (leadingLexSet S).card := by rw [Module.finrank_pi, Fintype.card_coe]

/-- Order-reversal conjugation `revMat A = A.submatrix Fin.rev Fin.rev`. -/
def revMat {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.rev Fin.rev

/-- `revMat` preserves alternating matrices. -/
theorem revMat_isAlternating {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) : IsAlternating (revMat A) :=
  ⟨fun i => hA.1 (Fin.rev i), fun i j => hA.2 (Fin.rev i) (Fin.rev j)⟩

/-- `revMat` preserves weak symmetry. -/
theorem revMat_isWeaklySymmetric {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsWeaklySymmetric A) : IsWeaklySymmetric (revMat A) :=
  fun i j => hA (Fin.rev i) (Fin.rev j)

/-- `revMat` is involutive: `revMat (revMat A) = A`. -/
@[simp]
theorem revMat_revMat {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    revMat (revMat A) = A := by
  ext i j; simp [revMat, Fin.rev_rev]

/-- Linear equivalence sending `A` to `revMat A`. -/
def revMatLinearEquiv (n : ℕ) (F : Type*) [Field F] :
    Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun := revMat
  invFun := revMat
  left_inv := revMat_revMat
  right_inv := revMat_revMat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `revMat` preserves matrix rank. -/
theorem revMat_rank_eq {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    (revMat A).rank = A.rank := by
  let revEq : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact Matrix.rank_submatrix A revEq revEq

/-- For weakly symmetric `A ≠ 0`, `colexMaxPos (revMat A)` reverses `(leadingLexPos A).swap`. -/
theorem colexMaxPos_revMat {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hws : IsWeaklySymmetric A) (hA : A ≠ 0) (hrev : revMat A ≠ 0) :
    colexMaxPos (revMat A) hrev =
      (Fin.rev (leadingLexPos A hA).2, Fin.rev (leadingLexPos A hA).1) := by
  let p := leadingLexPos A hA
  let target : Fin n × Fin n := (Fin.rev p.2, Fin.rev p.1)
  have hp_nz : A p.1 p.2 ≠ 0 := leadingLexPos_ne_zero A hA
  have htarget_nz : revMat A target.1 target.2 ≠ 0 := by
    dsimp [revMat, target]; simp only [Fin.rev_rev]
    exact fun h => hp_nz ((hws p.1 p.2).mpr h)
  have hle1 := colexLe_colexMaxPos (revMat A) hrev htarget_nz
  have hle2 : colexLe (colexMaxPos (revMat A) hrev) target := by
    let q := colexMaxPos (revMat A) hrev
    have hq_nz : revMat A q.1 q.2 ≠ 0 := colexMaxPos_ne_zero (revMat A) hrev
    dsimp [revMat] at hq_nz
    have hq'_nz : A (Fin.rev q.2) (Fin.rev q.1) ≠ 0 :=
      fun h => hq_nz ((hws (Fin.rev q.2) (Fin.rev q.1)).mp h)
    rcases leadingLexPos_le A hA hq'_nz with hlt | ⟨heq, hle⟩
    · left; change q.2 < Fin.rev p.1; exact Fin.rev_lt_rev.mp (by simpa [Fin.rev_rev] using hlt)
    · right
      have hq2 : q.2 = Fin.rev p.1 := Fin.rev_inj.mp (by simpa [Fin.rev_rev] using heq.symm)
      have hq1 : q.1 ≤ Fin.rev p.2 := Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hle)
      exact ⟨hq2, hq1⟩
  exact colexLe_antisymm hle2 hle1

/-- Simple undirected graph `G(S)` of lexicographically leading edges of `S \ {0}` for
alternating matrices. -/
noncomputable def leadingLexGraph {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F)) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ (A : Matrix (Fin n) (Fin n) F) (_ : A ∈ S) (h0 : A ≠ 0),
      s((leadingLexPos A h0).1, (leadingLexPos A h0).2) = e

/-- Under `revMat`, `leadingLexGraph S` maps to `matchingEdges (S.map revMatLinearEquiv)`. -/
theorem matchingCount_revMat_ge_leadingLexGraph {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (hws : ∀ A ∈ S, IsWeaklySymmetric A) :
    matchingCount (leadingLexGraph S) ≤
      matchingCount (matchingEdges (S.map (revMatLinearEquiv n F).toLinearMap)) := by
  classical
  let S' := S.map (revMatLinearEquiv n F).toLinearMap
  have hne : (Finset.univ.filter (IsLoopMatching (leadingLexGraph S))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hsup⟩ :=
    Finset.exists_max_image (Finset.univ.filter (IsLoopMatching (leadingLexGraph S))) Finset.card hne
  have hM : IsLoopMatching (leadingLexGraph S) M := (Finset.mem_filter.mp hM_mem).2
  have hsup_eq : matchingCount (leadingLexGraph S) = M.card := by
    unfold matchingCount
    exact le_antisymm (Finset.sup_le fun N hN => hsup N hN) (Finset.le_sup (f := Finset.card) hM_mem)
  rw [hsup_eq]
  let f : Sym2 (Fin n) → Sym2 (Fin n) := Sym2.map Fin.rev
  have hf_inj : Function.Injective f := Sym2.map.injective Fin.rev_injective
  let M' : Finset (Sym2 (Fin n)) := M.image f
  have hM'_in : M' ⊆ matchingEdges S' := by
    intro e' he'
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨A, hAS, hA0, rfl⟩ := (Finset.mem_filter.mp (hM.1 heM)).2
    have hrev0 : revMat A ≠ 0 := fun h => hA0 <| by
      have h' := congrArg revMat h
      rw [revMat_revMat] at h'
      exact h'.trans (by ext i j; rfl)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, revMat A, ⟨A, hAS, rfl⟩, hrev0, ?_⟩
    unfold colexEdge
    rw [colexMaxPos_revMat (hws A hAS) hA0 hrev0]
    exact Sym2.eq_swap
  have hM'_match : IsLoopMatching (matchingEdges S') M' := by
    refine ⟨hM'_in, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp he₂
    have ha_ne : a₁ ≠ a₂ := fun h => hne (congrArg f h)
    obtain ⟨x₁, hx₁, hxv₁⟩ := Sym2.mem_map.mp hv₁
    obtain ⟨x₂, hx₂, hxv₂⟩ := Sym2.mem_map.mp hv₂
    have hx1 : Fin.rev v ∈ a₁ := (by rw [← hxv₁, Fin.rev_rev] : x₁ = Fin.rev v) ▸ hx₁
    have hx2 : Fin.rev v ∈ a₂ := (by rw [← hxv₂, Fin.rev_rev] : x₂ = Fin.rev v) ▸ hx₂
    exact hM.2 a₁ ha₁ a₂ ha₂ ha_ne (Fin.rev v) hx1 hx2
  have hcard : M'.card = M.card := Finset.card_image_of_injective M hf_inj
  rw [← hcard]
  unfold matchingCount
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_match⟩)

end LeadingLexAndOrderReversal

section GraphicalBasisAndCounting

/-- Canonical minimum endpoint of an unordered pair `e : Sym2 (Fin n)`. -/
def sym2Min {n : ℕ} (e : Sym2 (Fin n)) : Fin n :=
  Sym2.lift ⟨min, fun a b => min_comm a b⟩ e

/-- Canonical maximum endpoint of an unordered pair `e : Sym2 (Fin n)`. -/
def sym2Max {n : ℕ} (e : Sym2 (Fin n)) : Fin n :=
  Sym2.lift ⟨max, fun a b => max_comm a b⟩ e

/-- Evaluation of `sym2Min` on `s(a, b)`. -/
@[simp]
theorem sym2Min_mk {n : ℕ} (a b : Fin n) : sym2Min s(a, b) = min a b := rfl

/-- Evaluation of `sym2Max` on `s(a, b)`. -/
@[simp]
theorem sym2Max_mk {n : ℕ} (a b : Fin n) : sym2Max s(a, b) = max a b := rfl

/-- `sym2Min e ≤ sym2Max e` holds for every unordered pair `e : Sym2 (Fin n)`. -/
theorem sym2Min_le_sym2Max {n : ℕ} (e : Sym2 (Fin n)) : sym2Min e ≤ sym2Max e := by
  induction e using Sym2.ind with
  | _ a b => exact min_le_max

/-- Rebuilding `e : Sym2 (Fin n)` from its canonical endpoints `(sym2Min e, sym2Max e)`. -/
theorem mk_sym2Min_sym2Max {n : ℕ} (e : Sym2 (Fin n)) :
    s(sym2Min e, sym2Max e) = e := by
  induction e using Sym2.ind with
  | _ a b =>
      simp only [sym2Min_mk, sym2Max_mk]
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap

/-- Non-loop edges `e` are characterized by strict endpoint inequality `sym2Min e < sym2Max e`. -/
theorem sym2Min_lt_sym2Max_iff {n : ℕ} (e : Sym2 (Fin n)) :
    sym2Min e < sym2Max e ↔ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
      simp only [sym2Min_mk, sym2Max_mk, Sym2.mk_isDiag_iff]
      constructor
      · intro hlt heq; subst heq; exact lt_irrefl _ hlt
      · intro hne
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
        · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h

/-- When `a < b`, `sym2Min s(a, b) = a`. -/
theorem sym2Min_mk_of_lt {n : ℕ} {a b : Fin n} (h : a < b) : sym2Min s(a, b) = a := by
  simp [sym2Min_mk, min_eq_left (le_of_lt h)]

/-- When `a < b`, `sym2Max s(a, b) = b`. -/
theorem sym2Max_mk_of_lt {n : ℕ} {a b : Fin n} (h : a < b) : sym2Max s(a, b) = b := by
  simp [sym2Max_mk, max_eq_right (le_of_lt h)]

/-- Recovering `s(x, y) = e` from two distinct endpoints `x ∈ e`, `y ∈ e`. -/
theorem mk_eq_of_mem_of_ne {n : ℕ} {e : Sym2 (Fin n)} {x y : Fin n}
    (hx : x ∈ e) (hy : y ∈ e) (hne : x ≠ y) : s(x, y) = e := by
  induction e using Sym2.ind with
  | _ a b =>
      simp only [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne

/-- `2 ∣ k * (k + 1)` for every natural number `k`. -/
theorem two_dvd_mul_succ (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨t * (t + t + 1), ?_⟩; ring
  · refine ⟨(2 * t + 1) * (t + 1), ?_⟩; ring

/-- When `m ≤ n`, the initial prefix `{v : Fin n | v.1 < m}` has cardinality `m`. -/
theorem card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun v : Fin n => v.1 < m).card = m := by
  let f : Fin m → Fin n := fun i => ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  have himg : (Finset.univ.filter fun v : Fin n => v.1 < m) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Twice the number of simple edges inside a vertex subset `S` equals `S.card * (S.card - 1)`. -/
theorem two_mul_clique_edges_card {n : ℕ} (S : Finset (Fin n)) :
    2 * (Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S).card =
      S.card * (S.card - 1) := by
  classical
  let E_S := Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S
  let P : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ E_S := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    have hS := Finset.mem_product.mp hp'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => hp'.2 ((Sym2.mk_isDiag_iff).mp h), fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact hS.1; exact hS.2]
  have hP1 : P.card = S.card * (S.card - 1) := by
    have hP_eq : P = S.biUnion fun u => (S.erase u).image fun v => (u, v) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_erase, P]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hne⟩; exact ⟨p.1, hp1, p.2, ⟨hne.symm, hp2⟩, rfl⟩
      · rintro ⟨u, hu, v, ⟨hne, hv⟩, rfl⟩; exact ⟨⟨hu, hv⟩, hne.symm⟩
    rw [hP_eq, Finset.card_biUnion]
    · calc ∑ u ∈ S, ((S.erase u).image fun v => (u, v)).card
          = ∑ _ ∈ S, (S.card - 1) := Finset.sum_congr rfl fun u hu => by
              rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
                Finset.card_erase_of_mem hu]
        _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, hp1⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, hp2⟩ := Finset.mem_image.mp hp₂
      exact hne ((congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm)
  have hP2 : P.card = 2 * E_S.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc ∑ e ∈ E_S, (P.filter fun p => s(p.1, p.2) = e).card
        = ∑ _ ∈ E_S, 2 := Finset.sum_congr rfl fun e he => by
            have hnd := (Finset.mem_filter.mp he).2.1
            have heS := (Finset.mem_filter.mp he).2.2
            let u := sym2Min e
            let v := sym2Max e
            have huv : u < v := (sym2Min_lt_sym2Max_iff e).mpr hnd
            have huv_ne : u ≠ v := ne_of_lt huv
            have he_eq : s(u, v) = e := mk_sym2Min_sym2Max e
            have huS : u ∈ S := heS u (by rw [← he_eq]; simp [Sym2.mem_iff])
            have hvS : v ∈ S := heS v (by rw [← he_eq]; simp [Sym2.mem_iff])
            have hpair_eq : (P.filter fun p => s(p.1, p.2) = e) = {(u, v), (v, u)} := by
              ext p
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, P]
              constructor
              · rintro ⟨⟨_, hp_ne⟩, hps⟩
                have hp_mem : p.1 ∈ e ∧ p.2 ∈ e := by rw [← hps]; simp [Sym2.mem_iff]
                rw [← he_eq] at hp_mem; simp only [Sym2.mem_iff] at hp_mem
                rcases hp_mem.1 with h1 | h1 <;> rcases hp_mem.2 with h2 | h2
                · exact absurd (h1.trans h2.symm) hp_ne
                · left; exact Prod.ext h1 h2
                · right; exact Prod.ext h1 h2
                · exact absurd (h1.trans h2.symm) hp_ne
              · rintro (rfl | rfl)
                · exact ⟨⟨⟨huS, hvS⟩, huv_ne⟩, he_eq⟩
                · exact ⟨⟨⟨hvS, huS⟩, huv_ne.symm⟩, by rw [Sym2.eq_swap, he_eq]⟩
            rw [hpair_eq, Finset.card_pair (fun h => huv_ne (congrArg Prod.fst h))]
      _ = 2 * E_S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hP2, hP1]

/-- Canonical elementary alternating basis matrix `E_{u, v} - E_{v, u}` for a non-loop edge
`e = s(u, v)` with `u < v`. -/
def altEdgeBasis {n : ℕ} (F : Type*) [Ring F] (e : Sym2 (Fin n)) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if e.IsDiag then 0
    else if i = sym2Min e ∧ j = sym2Max e then 1
    else if i = sym2Max e ∧ j = sym2Min e then -1
    else 0

/-- Every `altEdgeBasis F e` is an alternating matrix. -/
theorem altEdgeBasis_isAlternating {n : ℕ} (F : Type*) [Ring F] (e : Sym2 (Fin n)) :
    IsAlternating (altEdgeBasis F e) := by
  constructor
  · intro i
    simp only [altEdgeBasis, Matrix.of_apply]
    split_ifs with hd h1 h2
    · rfl
    · exfalso
      have hlt := (sym2Min_lt_sym2Max_iff e).mpr hd
      rw [← h1.1, ← h1.2] at hlt
      exact lt_irrefl i hlt
    · exfalso
      have hlt := (sym2Min_lt_sym2Max_iff e).mpr hd
      rw [← h2.2, ← h2.1] at hlt
      exact lt_irrefl i hlt
    · rfl
  · intro i j
    simp only [altEdgeBasis, Matrix.of_apply]
    by_cases hd : e.IsDiag
    · simp [hd]
    · have hne : sym2Min e ≠ sym2Max e := ne_of_lt ((sym2Min_lt_sym2Max_iff e).mpr hd)
      simp only [hd, ↓reduceIte]
      by_cases h1 : i = sym2Min e ∧ j = sym2Max e
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hne, hne.symm]
      · by_cases h2 : i = sym2Max e ∧ j = sym2Min e
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hne, hne.symm]
        · have h1' : ¬ (j = sym2Min e ∧ i = sym2Max e) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
          have h2' : ¬ (j = sym2Max e ∧ i = sym2Min e) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
          simp [h1, h2, h1', h2']

/-- For `e ∈ E`, `altEdgeBasis F e ∈ altGraphMatSpace F E`. -/
theorem altEdgeBasis_mem {n : ℕ} (F : Type*) [Field F] {E : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ E) :
    altEdgeBasis F e ∈ altGraphMatSpace F E := by
  refine ⟨altEdgeBasis_isAlternating F e, fun i j hij => ?_⟩
  simp only [altEdgeBasis, Matrix.of_apply] at hij
  split_ifs at hij with hd h1 h2
  · exact absurd rfl hij
  · rcases h1 with ⟨rfl, rfl⟩
    rwa [mk_sym2Min_sym2Max]
  · rcases h2 with ⟨rfl, rfl⟩
    rw [Sym2.eq_swap, mk_sym2Min_sym2Max]
    exact he
  · exact absurd rfl hij

/-- Upper-triangle evaluation of `altEdgeBasis F e₂` at `(sym2Min e₁, sym2Max e₁)`. -/
theorem altEdgeBasis_apply_sym2 {n : ℕ} (F : Type*) [Field F]
    (e₁ e₂ : Sym2 (Fin n)) (he₁ : ¬ e₁.IsDiag) :
    altEdgeBasis F e₂ (sym2Min e₁) (sym2Max e₁) = if e₂ = e₁ then 1 else 0 := by
  have hlt₁ := (sym2Min_lt_sym2Max_iff e₁).mpr he₁
  by_cases heq : e₂ = e₁
  · subst heq
    simp [altEdgeBasis, he₁]
  · simp only [altEdgeBasis, Matrix.of_apply, heq, ↓reduceIte]
    split_ifs with hd h1 h2
    · rfl
    · exfalso; apply heq
      rw [← mk_sym2Min_sym2Max e₁, ← mk_sym2Min_sym2Max e₂, h1.1, h1.2]
    · exfalso
      have hlt₂ := (sym2Min_lt_sym2Max_iff e₂).mpr hd
      have : sym2Min e₁ < sym2Min e₁ :=
        calc sym2Min e₁ < sym2Max e₁ := hlt₁
          _ = sym2Min e₂ := h2.2
          _ < sym2Max e₂ := hlt₂
          _ = sym2Min e₁ := h2.1.symm
      exact lt_irrefl _ this
    · rfl

private theorem altGraphMatSpace_repr {n : ℕ} {F : Type*} [Field F]
    (E : Finset (Sym2 (Fin n))) (A : Matrix (Fin n) (Fin n) F)
    (hA : A ∈ altGraphMatSpace F E) :
    A = ∑ e ∈ E.filter (fun e => ¬ e.IsDiag), A (sym2Min e) (sym2Max e) • altEdgeBasis F e := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnd : ¬ s(i, j).IsDiag := by simp [Sym2.mk_isDiag_iff, ne_of_lt hij]
    by_cases he : s(i, j) ∈ E
    · have hmem : s(i, j) ∈ E.filter (fun e => ¬ e.IsDiag) := Finset.mem_filter.mpr ⟨he, hnd⟩
      rw [Finset.sum_eq_single s(i, j)]
      · have hval : altEdgeBasis F s(i, j) i j = 1 := by
          simpa [sym2Min_mk_of_lt hij, sym2Max_mk_of_lt hij] using
            altEdgeBasis_apply_sym2 F s(i, j) s(i, j) hnd
        rw [hval, sym2Min_mk_of_lt hij, sym2Max_mk_of_lt hij, mul_one]
      · intro e he' hne
        have he_nd := (Finset.mem_filter.mp he').2
        have hlt_e := (sym2Min_lt_sym2Max_iff e).mpr he_nd
        simp only [altEdgeBasis, Matrix.of_apply, he_nd, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso; apply hne
          rw [← mk_sym2Min_sym2Max e, ← h1.1, ← h1.2]
        · exfalso; exact lt_asymm hij (h2.2 ▸ h2.1 ▸ hlt_e)
        · ring
      · intro habs; exact absurd hmem habs
    · have h0 : A i j = 0 := by
        by_contra hnz; exact he (hA.2 i j hnz)
      rw [h0]
      refine (Finset.sum_eq_zero fun e he' => ?_).symm
      have he_nd := (Finset.mem_filter.mp he').2
      have hlt_e := (sym2Min_lt_sym2Max_iff e).mpr he_nd
      simp only [altEdgeBasis, Matrix.of_apply, he_nd, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; apply he
        rw [h1.1, h1.2, mk_sym2Min_sym2Max]
        exact (Finset.mem_filter.mp he').1
      · exfalso; exact lt_asymm hij (h2.2 ▸ h2.1 ▸ hlt_e)
      · ring
  · rw [hA.1.1 i]
    refine (Finset.sum_eq_zero fun e _ => ?_).symm
    have hdiag := (altEdgeBasis_isAlternating F e).1 i
    rw [hdiag, mul_zero]
  · have hnd : ¬ s(j, i).IsDiag := by simp [Sym2.mk_isDiag_iff, ne_of_lt hji]
    by_cases he : s(j, i) ∈ E
    · have hmem : s(j, i) ∈ E.filter (fun e => ¬ e.IsDiag) := Finset.mem_filter.mpr ⟨he, hnd⟩
      rw [Finset.sum_eq_single s(j, i)]
      · have h_ji : altEdgeBasis F s(j, i) i j = -1 := by
          simp only [altEdgeBasis, Matrix.of_apply, hnd, ↓reduceIte,
            sym2Min_mk_of_lt hji, sym2Max_mk_of_lt hji]
          have hne : i ≠ j := ne_of_gt hji
          simp [hne]
        rw [h_ji, sym2Min_mk_of_lt hji, sym2Max_mk_of_lt hji, hA.1.2 i j]
        ring
      · intro e he' hne
        have he_nd := (Finset.mem_filter.mp he').2
        have hlt_e := (sym2Min_lt_sym2Max_iff e).mpr he_nd
        simp only [altEdgeBasis, Matrix.of_apply, he_nd, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso; exact lt_asymm hji (h1.1 ▸ h1.2 ▸ hlt_e)
        · exfalso; apply hne
          rw [← mk_sym2Min_sym2Max e, ← h2.2, ← h2.1]
        · ring
      · intro habs; exact absurd hmem habs
    · have h0 : A i j = 0 := by
        by_contra hnz
        apply he
        rw [Sym2.eq_swap]
        exact hA.2 i j hnz
      rw [h0]
      refine (Finset.sum_eq_zero fun e he' => ?_).symm
      have he_nd := (Finset.mem_filter.mp he').2
      have hlt_e := (sym2Min_lt_sym2Max_iff e).mpr he_nd
      simp only [altEdgeBasis, Matrix.of_apply, he_nd, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; exact lt_asymm hji (h1.1 ▸ h1.2 ▸ hlt_e)
      · exfalso; apply he
        rw [h2.1, h2.2, mk_sym2Min_sym2Max]
        exact (Finset.mem_filter.mp he').1
      · ring

/-- The vector-space dimension of `altGraphMatSpace F E` equals the number of non-loop edges in
`E` over every field `F`. -/
theorem finrank_altGraphMatSpace {n : ℕ} (F : Type*) [Field F] (E : Finset (Sym2 (Fin n))) :
    Module.finrank F (altGraphMatSpace F E) = (E.filter fun e => ¬ e.IsDiag).card := by
  classical
  let E₀ := E.filter fun e => ¬ e.IsDiag
  let φ : (altGraphMatSpace F E) →ₗ[F] (E₀ → F) :=
    { toFun := fun A e => A.1 (sym2Min e.1) (sym2Max e.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : (E₀ → F) → altGraphMatSpace F E := fun c =>
    ⟨∑ e : E₀, c e • altEdgeBasis F e.1,
      Submodule.sum_mem _ fun e _ =>
        Submodule.smul_mem _ _ (altEdgeBasis_mem F (Finset.mem_filter.mp e.2).1)⟩
  have hleft : Function.LeftInverse ψ φ := fun A => by
    apply Subtype.ext
    change (∑ e : E₀, A.1 (sym2Min e.1) (sym2Max e.1) • altEdgeBasis F e.1) = A.1
    rw [Finset.sum_coe_sort E₀ (fun e => A.1 (sym2Min e) (sym2Max e) • altEdgeBasis F e)]
    exact (altGraphMatSpace_repr E A.1 A.2).symm
  have hright : Function.RightInverse ψ φ := fun c => by
    ext e
    change (∑ e' : E₀, c e' • altEdgeBasis F e'.1) (sym2Min e.1) (sym2Max e.1) = c e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single e
      (fun e' _ hne => by
        rw [altEdgeBasis_apply_sym2 F e.1 e'.1 (Finset.mem_filter.mp e.2).2]
        have hne' : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
        simp [hne'])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [altEdgeBasis_apply_sym2 F e.1 e.1 (Finset.mem_filter.mp e.2).2]
  let eqv : (altGraphMatSpace F E) ≃ₗ[F] (E₀ → F) :=
    { φ with
      invFun := ψ
      left_inv := hleft
      right_inv := hright }
  rw [eqv.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- For a simple edge set `E`, `Module.finrank F (altGraphMatSpace F E) = E.card`. -/
theorem finrank_altGraphMatSpace_simple {n : ℕ} (F : Type*) [Field F] {E : Finset (Sym2 (Fin n))}
    (hsimple : ∀ e ∈ E, ¬ e.IsDiag) :
    Module.finrank F (altGraphMatSpace F E) = E.card := by
  rw [finrank_altGraphMatSpace, Finset.filter_true_of_mem hsimple]

end GraphicalBasisAndCounting

end PNP.GMS22GenRankMatrixSpaceCore
