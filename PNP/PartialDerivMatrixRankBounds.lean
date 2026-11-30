/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultilinearFormulaAndLogProdCore

/-!
# Partial-Derivative / Partition Matrix Rank Bounds and Kronecker Multiplicativity

This module develops the characteristic-free linear-algebraic rank engine for Raz's
(*STOC 2004* / *J. ACM* 56(2), 2009) multilinear formula lower bounds over an arbitrary field `F`:

1. **Generalized Multilinear Partition Matrix (`subsetMono`, `partMatrix`):**
   - For any disjoint subsets `Y, Z : Finset (Fin n)` of variables and any polynomial
     `P : MvPolynomial (Fin n) F`, defines the `2^{|Y|} × 2^{|Z|}` matrix `partMatrix Y Z P`
     whose `(S, T)` entry (`S ⊆ Y`, `T ⊆ Z`) is the coefficient of the multilinear monomial
     `∏_{y ∈ S} X_y · ∏_{z ∈ T} X_z` in `P`.
   - Proves characteristic-free agreement with iterated formal partial derivatives evaluated at `0`
     (`partMatrix_eq_iterPDeriv_eval_zero`), subadditivity (`partMatrix_rank_add_le`,
     `partMatrix_rank_list_sum_le`), scalar invariance (`partMatrix_rank_smul_le`), and the
     dimension upper bound `rank (partMatrix Y Z P) ≤ 2 ^ min |Y| |Z|`.
2. **Factor-Rank Equivalence & Kronecker Submultiplicativity (`kroneckerMat_rank_le`):**
   - Proves the converse of `Matrix.rank_le_of_hasFactorRank`: every matrix `A` over a field `F`
     admits an exact `HasFactorRank A A.rank` outer-product decomposition.
   - Deduces exact Kronecker product rank submultiplicativity
     `(kroneckerMat A B).rank ≤ A.rank * B.rank` over every field `F`.
3. **Support Restriction, Disjoint-Block Multiplicativity & Log-Product Rank Deficiency:**
   - Proves `partMatrix_rank_le_inter` (restricting `Y, Z` to a support block `V`) and
     `partMatrix_mul_rank_le` (exact Kronecker product factorization on disjoint variable blocks
     `V₁, V₂`).
   - Derives the two core deficiency bounds for `BlockProd F (2 * m)`:
     - Missing-variable deficiency (`logProduct_rank_deficiency_missing`):
       `|P.covered| + Δ ≤ 2 * m → rank ≤ 2 ^ (m - Δ / 2)`;
     - Unbalanced-block deficiency (`logProduct_rank_deficiency_unbalanced`):
       if at least `r` blocks have `||Y ∩ V_j| - |Z ∩ V_j|| ≥ 2 * b`, then
       `rank ≤ 2 ^ (m - r * b)`.
4. **Universal Paired-Product Full-Rank Theorem (`pairedProd_partMatrix_rank_eq`):**
   - Proves over every field `F` and nonzero scalar `c ≠ 0` (covering both `+1` for the Permanent
     and `-1` for the Determinant) that `∏_{k < m} (X_{y_k} X_{z_k} + c)` has exact full rank
     `2 ^ m` under any partition `(Y, Z)` separating the paired variables, and connects
     `partMatrix` directly to `PNP.AlgebraicNaturalProofsCore.partitionMatrix`.
-/

namespace PNP.PartialDerivMatrixRankBounds

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore

/-! ## Section 1: Multilinear Monomial Encoding & Generalized Partition Matrix -/

/-- Multilinear exponent vector `Fin n →₀ Nat` assigning exponent `1` to each `i ∈ A` and `0`
elsewhere. -/
noncomputable def subsetMono {n : Nat} (A : Finset (Fin n)) : Fin n →₀ Nat :=
  ∑ i ∈ A, Finsupp.single i 1

/-- Coordinate lookup for `subsetMono A`. -/
@[simp] theorem subsetMono_apply {n : Nat} (A : Finset (Fin n)) (i : Fin n) :
    subsetMono A i = if i ∈ A then 1 else 0 := by
  classical
  unfold subsetMono
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hi : i ∈ A
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd hi hnot
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

/-- `subsetMono ∅ = 0`. -/
@[simp] theorem subsetMono_empty {n : Nat} : subsetMono (∅ : Finset (Fin n)) = 0 := by
  simp [subsetMono]

/-- `subsetMono` sends disjoint unions to sums of exponent tuples. -/
theorem subsetMono_union {n : Nat} {A B : Finset (Fin n)} (h : Disjoint A B) :
    subsetMono (A ∪ B) = subsetMono A + subsetMono B := by
  unfold subsetMono
  exact Finset.sum_union h

/-- `subsetMono` is injective on `Finset (Fin n)`. -/
theorem subsetMono_injective (n : Nat) : Function.Injective (subsetMono (n := n)) := by
  intro A B h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [subsetMono_apply] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

/-- `subsetMono A` agrees with `expToFinsupp` of the indicator tuple of `A`. -/
theorem subsetMono_eq_expToFinsupp {n : Nat} (A : Finset (Fin n)) :
    subsetMono A = expToFinsupp (fun i => if i ∈ A then 1 else 0) := by
  ext i
  simp [subsetMono_apply, expToFinsupp_apply]

/-- The **Generalized Multilinear Partition / Partial-Derivative Matrix** `partMatrix Y Z P`
of size `2 ^ Y.card × 2 ^ Z.card` for `P : MvPolynomial (Fin n) F` over subsets
`Y, Z : Finset (Fin n)`. -/
noncomputable def partMatrix {n : Nat} {F : Type} [CommSemiring F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    Matrix ↥(Y.powerset) ↥(Z.powerset) F :=
  Matrix.of fun S T => P.coeff (subsetMono (S.1 ∪ T.1))

/-- `partMatrix` of the zero polynomial is the zero matrix. -/
@[simp] theorem partMatrix_zero {n : Nat} {F : Type} [CommSemiring F]
    (Y Z : Finset (Fin n)) :
    partMatrix Y Z (0 : MvPolynomial (Fin n) F) = 0 := by
  ext S T; simp [partMatrix]

/-- `partMatrix` is additive in `P`. -/
theorem partMatrix_add {n : Nat} {F : Type} [CommSemiring F]
    (Y Z : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F) :
    partMatrix Y Z (P + Q) = partMatrix Y Z P + partMatrix Y Z Q := by
  ext S T; simp [partMatrix]

/-- `partMatrix` commutes with scalar multiplication. -/
theorem partMatrix_smul {n : Nat} {F : Type} [CommSemiring F]
    (Y Z : Finset (Fin n)) (c : F) (P : MvPolynomial (Fin n) F) :
    partMatrix Y Z (c • P) = c • partMatrix Y Z P := by
  ext S T; simp [partMatrix]

/-- `partMatrix` distributes over `List.sum`. -/
theorem partMatrix_list_sum {n : Nat} {F : Type} [CommSemiring F]
    (Y Z : Finset (Fin n)) (Ps : List (MvPolynomial (Fin n) F)) :
    partMatrix Y Z Ps.sum = (Ps.map (partMatrix Y Z)).sum := by
  induction Ps with
  | nil => simp [partMatrix_zero]
  | cons P tl ih => simp [partMatrix_add, ih]

/-- Characteristic-free partial-derivative characterization: every entry `(S, T)` of
`partMatrix Y Z P` equals the iterated formal partial derivative of `P` with respect to
`S ∪ T` evaluated at `0`. -/
theorem partMatrix_eq_iterPDeriv_eval_zero {n : Nat} {F : Type} [CommSemiring F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F)
    (S : ↥(Y.powerset)) (T : ↥(Z.powerset)) :
    partMatrix Y Z P S T =
      MvPolynomial.eval 0 (iterPDeriv (fun i => if i ∈ S.1 ∪ T.1 then 1 else 0) P) := by
  rw [eval_zero_iterPDeriv, ← subsetMono_eq_expToFinsupp]
  have hprod : (∏ i : Fin n, (((if i ∈ S.1 ∪ T.1 then 1 else 0 : Nat).factorial : Nat) : F)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  rw [hprod, mul_one]
  rfl

/-- Subadditivity of `partMatrix` rank over any field `F`. -/
theorem partMatrix_rank_add_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F) :
    (partMatrix Y Z (P + Q)).rank ≤ (partMatrix Y Z P).rank + (partMatrix Y Z Q).rank := by
  rw [partMatrix_add]
  exact matrix_rank_add_le _ _

/-- Scalar invariance of `partMatrix` rank over any field `F`. -/
theorem partMatrix_rank_smul_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (c : F) (P : MvPolynomial (Fin n) F) :
    (partMatrix Y Z (c • P)).rank ≤ (partMatrix Y Z P).rank := by
  rw [partMatrix_smul]
  exact matrix_rank_smul_le c _

/-- List-sum subadditivity of `partMatrix` rank over any field `F`. -/
theorem partMatrix_rank_list_sum_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (Ps : List (MvPolynomial (Fin n) F)) :
    (partMatrix Y Z Ps.sum).rank ≤ (Ps.map fun P => (partMatrix Y Z P).rank).sum := by
  induction Ps with
  | nil => simp [partMatrix_zero]
  | cons P tl ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (partMatrix_rank_add_le Y Z P tl.sum).trans (Nat.add_le_add_left ih _)

/-- Rank of any matrix `A : Matrix α β F` over a field is bounded by the row count `Fintype.card α`. -/
theorem matrix_rank_le_card_height {α β F : Type} [Fintype α] [Fintype β] [Field F]
    (A : Matrix α β F) : A.rank ≤ Fintype.card α := by
  rw [Matrix.rank]
  calc Module.finrank F (LinearMap.range A.mulVecLin)
      ≤ Module.finrank F (α → F) := Submodule.finrank_le _
    _ = Fintype.card α := Module.finrank_pi F

/-- Right-factor rank monotonicity: `(A * B).rank ≤ B.rank` over any field `F`. -/
theorem matrix_rank_mul_le_right {α β γ F : Type} [Fintype β] [Fintype γ] [Field F]
    (A : Matrix α β F) (B : Matrix β γ F) : (A * B).rank ≤ B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le A.mulVecLin (LinearMap.range B.mulVecLin)

/-- Equivalence invariance of matrix rank under row and column bijections. -/
theorem matrix_rank_submatrix_equiv {α α' β β' F : Type} [Fintype β] [Fintype β'] [Field F]
    (A : Matrix α β F) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A e₁ e₂) ?_
  have hback : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by
    ext i j; simp
  conv_lhs => rw [← hback]
  exact Matrix.rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Dimension upper bound: `(partMatrix Y Z P).rank ≤ 2 ^ min Y.card Z.card`. -/
theorem partMatrix_rank_le_two_pow_min {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    (partMatrix Y Z P).rank ≤ 2 ^ min Y.card Z.card := by
  have hY : (partMatrix Y Z P).rank ≤ 2 ^ Y.card := by
    refine (matrix_rank_le_card_height (partMatrix Y Z P)).trans ?_
    rw [Fintype.card_coe, Finset.card_powerset]
  have hZ : (partMatrix Y Z P).rank ≤ 2 ^ Z.card := by
    refine (Matrix.rank_le_card_width (partMatrix Y Z P)).trans ?_
    rw [Fintype.card_coe, Finset.card_powerset]
  by_cases h : Y.card ≤ Z.card
  · rwa [min_eq_left h]
  · rwa [min_eq_right (Nat.le_of_not_ge h)]

/-! ## Section 2: Factor-Rank Converse & Kronecker Product Rank Submultiplicativity -/

/-- Converse of `Matrix.rank_le_of_hasFactorRank`: over any field `F`, every finite matrix `A`
admits a rank-`A.rank` outer-product decomposition `HasFactorRank A A.rank`. -/
theorem matrix_hasFactorRank_rank {α β F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field F] (A : Matrix α β F) :
    HasFactorRank A A.rank := by
  let R : Submodule F (α → F) := LinearMap.range A.mulVecLin
  have hfin : Module.finrank F R = A.rank := rfl
  let b : Module.Basis (Fin A.rank) F R := Module.finBasisOfFinrankEq F R hfin
  let colMem : ∀ j : β, A.mulVec (Pi.single j 1) ∈ R := fun j => ⟨Pi.single j 1, rfl⟩
  refine ⟨fun t i => (b t : α → F) i,
          fun t j => b.repr ⟨A.mulVec (Pi.single j 1), colMem j⟩ t, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hrepr := congrArg (fun v : R => (v : α → F) i)
    (b.sum_repr ⟨A.mulVec (Pi.single j 1), colMem j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hrepr
  have hcol : A.mulVec (Pi.single j 1) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hcol, ← hrepr]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- Explicit Kronecker (tensor) product of matrices `A` and `B`. -/
def kroneckerMat {α₁ α₂ β₁ β₂ F : Type} [Mul F]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) : Matrix (α₁ × α₂) (β₁ × β₂) F :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Factor rank is submultiplicative under Kronecker products over any commutative semiring. -/
theorem hasFactorRank_kroneckerMat {α₁ α₂ β₁ β₂ F : Type} [CommSemiring F]
    {A : Matrix α₁ β₁ F} {B : Matrix α₂ β₂ F} {r₁ r₂ : Nat}
    (hA : HasFactorRank A r₁) (hB : HasFactorRank B r₂) :
    HasFactorRank (kroneckerMat A B) (r₁ * r₂) := by
  obtain ⟨u₁, v₁, rfl⟩ := hA
  obtain ⟨u₂, v₂, rfl⟩ := hB
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  refine ⟨fun t p => u₁ (e.symm t).1 p.1 * u₂ (e.symm t).2 p.2,
          fun t q => v₁ (e.symm t).1 q.1 * v₂ (e.symm t).2 q.2, ?_⟩
  ext p q
  simp only [kroneckerMat, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- **Kronecker Product Rank Submultiplicativity:** over every field `F`,
`(kroneckerMat A B).rank ≤ A.rank * B.rank`. -/
theorem kroneckerMat_rank_le {α₁ α₂ β₁ β₂ F : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) :
    (kroneckerMat A B).rank ≤ A.rank * B.rank :=
  Matrix.rank_le_of_hasFactorRank
    (hasFactorRank_kroneckerMat (matrix_hasFactorRank_rank A) (matrix_hasFactorRank_rank B))

/-! ## Section 3: Support Restriction, Disjoint-Block Multiplicativity & Deficiency Bounds -/

/-- Support restriction lemma: if `P` depends only on variables in `V`, then restricting
`(Y, Z)` to `(Y ∩ V, Z ∩ V)` preserves the partition matrix rank (in particular,
`(partMatrix Y Z P).rank ≤ (partMatrix (Y ∩ V) (Z ∩ V) P).rank`). -/
theorem partMatrix_rank_le_inter {n : Nat} {F : Type} [Field F]
    (Y Z V : Finset (Fin n)) (P : MvPolynomial (Fin n) F) (hP : DependsOnlyOn P V) :
    (partMatrix Y Z P).rank ≤ (partMatrix (Y ∩ V) (Z ∩ V) P).rank := by
  classical
  let EL : Matrix ↥(Y.powerset) ↥((Y ∩ V).powerset) F :=
    Matrix.of fun S S' => if S.1 = S'.1 then 1 else 0
  let ER : Matrix ↥((Z ∩ V).powerset) ↥(Z.powerset) F :=
    Matrix.of fun T' T => if T'.1 = T.1 then 1 else 0
  have hfac : partMatrix Y Z P = EL * partMatrix (Y ∩ V) (Z ∩ V) P * ER := by
    ext S T
    simp only [partMatrix, Matrix.of_apply, Matrix.mul_apply, EL, ER]
    by_cases hSV : S.1 ⊆ V
    · by_cases hTV : T.1 ⊆ V
      · have hSmem : S.1 ∈ (Y ∩ V).powerset :=
          Finset.mem_powerset.mpr (Finset.subset_inter (Finset.mem_powerset.mp S.2) hSV)
        have hTmem : T.1 ∈ (Z ∩ V).powerset :=
          Finset.mem_powerset.mpr (Finset.subset_inter (Finset.mem_powerset.mp T.2) hTV)
        let S' : ↥((Y ∩ V).powerset) := ⟨S.1, hSmem⟩
        let T' : ↥((Z ∩ V).powerset) := ⟨T.1, hTmem⟩
        rw [Finset.sum_eq_single T']
        · rw [Finset.sum_eq_single S']
          · simp [S', T']
          · intro x _ hne
            have hne1 : S.1 ≠ x.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne1]
          · intro hnot; exact absurd (Finset.mem_univ S') hnot
        · intro y _ hne
          have hne1 : y.1 ≠ T.1 := fun h => hne (Subtype.ext h)
          simp [hne1]
        · intro hnot; exact absurd (Finset.mem_univ T') hnot
      · obtain ⟨i, hiT, hiV⟩ := Finset.not_subset.mp hTV
        have hzeroL : P.coeff (subsetMono (S.1 ∪ T.1)) = 0 := by
          refine coeff_eq_zero_of_dependsOnlyOn hP ?_ hiV
          simp [Finset.mem_union_right _ hiT]
        rw [hzeroL]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : y.1 ≠ T.1 := fun h => by
          have hyV : y.1 ⊆ V := (Finset.mem_powerset.mp y.2).trans Finset.inter_subset_right
          exact hTV (h ▸ hyV)
        simp [hne]
    · obtain ⟨i, hiS, hiV⟩ := Finset.not_subset.mp hSV
      have hzeroL : P.coeff (subsetMono (S.1 ∪ T.1)) = 0 := by
        refine coeff_eq_zero_of_dependsOnlyOn hP ?_ hiV
        simp [Finset.mem_union_left _ hiS]
      rw [hzeroL]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      have hinner : (∑ x : ↥((Y ∩ V).powerset),
          (if S.1 = x.1 then (1 : F) else 0) * P.coeff (subsetMono (x.1 ∪ y.1))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : S.1 ≠ x.1 := fun h => by
          have hxV : x.1 ⊆ V := (Finset.mem_powerset.mp x.2).trans Finset.inter_subset_right
          exact hSV (h ▸ hxV)
        simp [hne]
      rw [hinner, zero_mul]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (matrix_rank_mul_le_right _ _)

/-- Exact coefficient factorization for products of polynomials on disjoint variable blocks
`V₁, V₂`. -/
theorem coeff_mul_subsetMono_of_disjoint {n : Nat} {F : Type} [CommSemiring F]
    {P Q : MvPolynomial (Fin n) F} {V₁ V₂ A₁ A₂ : Finset (Fin n)}
    (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂) (hdisj : Disjoint V₁ V₂)
    (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) :
    (P * Q).coeff (subsetMono (A₁ ∪ A₂)) =
      P.coeff (subsetMono A₁) * Q.coeff (subsetMono A₂) := by
  classical
  have hdisjA : Disjoint A₁ A₂ := hdisj.mono hA₁ hA₂
  rw [subsetMono_union hdisjA, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (subsetMono A₁, subsetMono A₂)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = subsetMono A₁ + subsetMono A₂ := Finset.mem_antidiagonal.mp hab
    by_cases hpa : P.coeff a = 0
    · simp [hpa]
    · by_cases hqb : Q.coeff b = 0
      · simp [hqb]
      · exfalso
        have ha_mem : a ∈ P.support := MvPolynomial.mem_support_iff.mpr hpa
        have hb_mem : b ∈ Q.support := MvPolynomial.mem_support_iff.mpr hqb
        have ha_eq : a = subsetMono A₁ := by
          ext i
          have hci := DFunLike.congr_fun hsum i
          simp only [Finsupp.add_apply] at hci
          by_cases hi1 : i ∈ V₁
          · have hi2 : i ∉ V₂ := Finset.disjoint_left.mp hdisj hi1
            have hbi : b i = 0 := by
              by_contra hnz; exact hi2 (hQ b hb_mem i hnz)
            have hA2i : i ∉ A₂ := fun h => hi2 (hA₂ h)
            have hm2 : subsetMono A₂ i = 0 := by simp [hA2i]
            omega
          · have hai : a i = 0 := by
              by_contra hnz; exact hi1 (hP a ha_mem i hnz)
            have hA1i : i ∉ A₁ := fun h => hi1 (hA₁ h)
            simp [hai, hA1i]
        have hb_eq : b = subsetMono A₂ := by
          ext i
          have hci := DFunLike.congr_fun hsum i
          simp only [Finsupp.add_apply] at hci
          have hai := DFunLike.congr_fun ha_eq i
          omega
        exact hne (Prod.ext ha_eq hb_eq)
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]

private def powersetUnionEquiv {n : Nat} (A V₁ V₂ : Finset (Fin n)) (hdisj : Disjoint V₁ V₂) :
    ↥((A ∩ V₁).powerset) × ↥((A ∩ V₂).powerset) ≃ ↥((A ∩ (V₁ ∪ V₂)).powerset) where
  toFun p :=
    ⟨p.1.1 ∪ p.2.1, Finset.mem_powerset.mpr (by
      have h1 := Finset.mem_powerset.mp p.1.2
      have h2 := Finset.mem_powerset.mp p.2.2
      refine Finset.union_subset ?_ ?_
      · exact Finset.subset_inter (h1.trans Finset.inter_subset_left)
          ((h1.trans Finset.inter_subset_right).trans Finset.subset_union_left)
      · exact Finset.subset_inter (h2.trans Finset.inter_subset_left)
          ((h2.trans Finset.inter_subset_right).trans Finset.subset_union_right))⟩
  invFun S :=
    (⟨S.1 ∩ V₁, Finset.mem_powerset.mpr (Finset.subset_inter
        (Finset.inter_subset_left.trans ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left))
        Finset.inter_subset_right)⟩,
     ⟨S.1 ∩ V₂, Finset.mem_powerset.mpr (Finset.subset_inter
        (Finset.inter_subset_left.trans ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left))
        Finset.inter_subset_right)⟩)
  left_inv p := by
    have h1V : p.1.1 ⊆ V₁ := (Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_right
    have h2V : p.2.1 ⊆ V₂ := (Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_right
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hi1⟩
        · exact h1
        · exact absurd hi1 (Finset.disjoint_right.mp hdisj (h2V h2))
      · intro h1; exact ⟨Or.inl h1, h1V h1⟩
    · ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hi2⟩
        · exact absurd hi2 (Finset.disjoint_left.mp hdisj (h1V h1))
        · exact h2
      · intro h2; exact ⟨Or.inr h2, h2V h2⟩
  right_inv S := by
    have hSV : S.1 ⊆ V₁ ∪ V₂ := (Finset.mem_powerset.mp S.2).trans Finset.inter_subset_right
    apply Subtype.ext
    ext i
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      rcases Finset.mem_union.mp (hSV hS) with h1 | h2
      · exact Or.inl ⟨hS, h1⟩
      · exact Or.inr ⟨hS, h2⟩

/-- **Exact Kronecker Product Multiplicativity on Disjoint Variable Blocks:**
If `P` depends only on `V₁` and `Q` depends only on `V₂` with `Disjoint V₁ V₂`, then
`partMatrix (Y ∩ (V₁ ∪ V₂)) (Z ∩ (V₁ ∪ V₂)) (P * Q)` is permutation-equivalent to
`kroneckerMat (partMatrix (Y ∩ V₁) (Z ∩ V₁) P) (partMatrix (Y ∩ V₂) (Z ∩ V₂) Q)`, hence
`(partMatrix Y Z (P * Q)).rank ≤ (partMatrix (Y ∩ V₁) (Z ∩ V₁) P).rank * (partMatrix (Y ∩ V₂) (Z ∩ V₂) Q).rank`. -/
theorem partMatrix_mul_rank_le {n : Nat} {F : Type} [Field F]
    (Y Z V₁ V₂ : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F)
    (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂) (hdisj : Disjoint V₁ V₂) :
    (partMatrix Y Z (P * Q)).rank ≤
      (partMatrix (Y ∩ V₁) (Z ∩ V₁) P).rank * (partMatrix (Y ∩ V₂) (Z ∩ V₂) Q).rank := by
  have hres : (partMatrix Y Z (P * Q)).rank ≤
      (partMatrix (Y ∩ (V₁ ∪ V₂)) (Z ∩ (V₁ ∪ V₂)) (P * Q)).rank :=
    partMatrix_rank_le_inter Y Z (V₁ ∪ V₂) (P * Q) (dependsOnlyOn_mul hP hQ)
  let eY := powersetUnionEquiv Y V₁ V₂ hdisj
  let eZ := powersetUnionEquiv Z V₁ V₂ hdisj
  have hkron : (partMatrix (Y ∩ (V₁ ∪ V₂)) (Z ∩ (V₁ ∪ V₂)) (P * Q)).submatrix eY eZ =
      kroneckerMat (partMatrix (Y ∩ V₁) (Z ∩ V₁) P) (partMatrix (Y ∩ V₂) (Z ∩ V₂) Q) := by
    ext ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
    simp only [Matrix.submatrix_apply, partMatrix, kroneckerMat, Matrix.of_apply, eY, eZ,
      powersetUnionEquiv, Equiv.coe_fn_mk]
    have hcomm : (S₁.1 ∪ S₂.1) ∪ (T₁.1 ∪ T₂.1) = (S₁.1 ∪ T₁.1) ∪ (S₂.1 ∪ T₂.1) := by
      ext i; simp only [Finset.mem_union]; tauto
    rw [hcomm]
    have hA₁ : S₁.1 ∪ T₁.1 ⊆ V₁ := Finset.union_subset
      ((Finset.mem_powerset.mp S₁.2).trans Finset.inter_subset_right)
      ((Finset.mem_powerset.mp T₁.2).trans Finset.inter_subset_right)
    have hA₂ : S₂.1 ∪ T₂.1 ⊆ V₂ := Finset.union_subset
      ((Finset.mem_powerset.mp S₂.2).trans Finset.inter_subset_right)
      ((Finset.mem_powerset.mp T₂.2).trans Finset.inter_subset_right)
    exact coeff_mul_subsetMono_of_disjoint hP hQ hdisj hA₁ hA₂
  have heq : (partMatrix (Y ∩ (V₁ ∪ V₂)) (Z ∩ (V₁ ∪ V₂)) (P * Q)).rank =
      (kroneckerMat (partMatrix (Y ∩ V₁) (Z ∩ V₁) P) (partMatrix (Y ∩ V₂) (Z ∩ V₂) Q)).rank := by
    rw [← hkron, matrix_rank_submatrix_equiv]
  exact hres.trans (heq.le.trans (kroneckerMat_rank_le _ _))

private theorem blockProd_eval_dependsOnlyOn {n : Nat} {R : Type} [CommSemiring R]
    (P : BlockProd R n) : DependsOnlyOn P.eval P.covered := by
  rcases P with ⟨bs, hpd, hsup⟩
  dsimp only [BlockProd.eval, BlockProd.covered]
  clear hpd
  induction bs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.foldr_nil]
      simpa using dependsOnlyOn_C (1 : R) (∅ : Finset (Fin n))
  | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons, List.foldr_cons]
      exact dependsOnlyOn_mul (hsup p List.mem_cons_self)
        (ih fun q hq => hsup q (List.mem_cons_of_mem p hq))

/-- **Block-Product Rank Upper Bound:** for any disjoint-block product `P : BlockProd F n`
and any `(Y, Z)`, `(partMatrix Y Z P.eval).rank` is at most
`2 ^ ∑_{(V, g) ∈ P.blocks} min |Y ∩ V| |Z ∩ V|`. -/
theorem blockProd_rank_le_two_pow_sum_min {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : BlockProd F n) :
    (partMatrix Y Z P.eval).rank ≤
      2 ^ (P.blocks.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum := by
  rcases P with ⟨bs, hpd, hsup⟩
  dsimp only [BlockProd.eval]
  induction bs generalizing Y Z with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, Nat.pow_zero]
      have h1 : DependsOnlyOn (1 : MvPolynomial (Fin n) F) ∅ := by
        simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n))
      have hle := partMatrix_rank_le_inter Y Z ∅ (1 : MvPolynomial (Fin n) F) h1
      have hmin := partMatrix_rank_le_two_pow_min (Y ∩ ∅) (Z ∩ ∅) (1 : MvPolynomial (Fin n) F)
      simp at hmin
      exact hle.trans hmin
  | cons p tl ih =>
      obtain ⟨hp_disj, htl_pd⟩ := List.pairwise_cons.mp hpd
      have htl_sup : ∀ q ∈ tl, DependsOnlyOn q.2 q.1 :=
        fun q hq => hsup q (List.mem_cons_of_mem p hq)
      let Ptl : BlockProd F n := ⟨tl, htl_pd, htl_sup⟩
      have hdisj_cov : Disjoint p.1 Ptl.covered := by
        rw [Finset.disjoint_left]
        intro i hip hicov
        obtain ⟨q, hq, hiq⟩ := (Ptl.mem_covered_iff i).mp hicov
        exact Finset.disjoint_left.mp (hp_disj q hq) hip hiq
      have hmul := partMatrix_mul_rank_le Y Z p.1 Ptl.covered p.2 Ptl.eval
        (hsup p List.mem_cons_self) (blockProd_eval_dependsOnlyOn Ptl) hdisj_cov
      have hhead : (partMatrix (Y ∩ p.1) (Z ∩ p.1) p.2).rank ≤
          2 ^ min (Y ∩ p.1).card (Z ∩ p.1).card :=
        partMatrix_rank_le_two_pow_min (Y ∩ p.1) (Z ∩ p.1) p.2
      have htail : (partMatrix (Y ∩ Ptl.covered) (Z ∩ Ptl.covered) Ptl.eval).rank ≤
          2 ^ (tl.map fun q => min (Y ∩ q.1).card (Z ∩ q.1).card).sum := by
        have hcov_eq : ∀ q ∈ tl,
            (Y ∩ Ptl.covered) ∩ q.1 = Y ∩ q.1 ∧ (Z ∩ Ptl.covered) ∩ q.1 = Z ∩ q.1 := by
          intro q hq
          have hqsub : q.1 ⊆ Ptl.covered := fun i hi => (Ptl.mem_covered_iff i).mpr ⟨q, hq, hi⟩
          constructor <;> ext i <;> simp only [Finset.mem_inter] <;>
            exact ⟨fun ⟨⟨hA, _⟩, hq'⟩ => ⟨hA, hq'⟩, fun ⟨hA, hq'⟩ => ⟨⟨hA, hqsub hq'⟩, hq'⟩⟩
        have htl_rank : (partMatrix (Y ∩ Ptl.covered) (Z ∩ Ptl.covered) Ptl.eval).rank ≤
            2 ^ (tl.map fun q =>
              min ((Y ∩ Ptl.covered) ∩ q.1).card ((Z ∩ Ptl.covered) ∩ q.1).card).sum :=
          ih (Y ∩ Ptl.covered) (Z ∩ Ptl.covered) htl_pd htl_sup
        have hmap_eq : (tl.map fun q =>
            min ((Y ∩ Ptl.covered) ∩ q.1).card ((Z ∩ Ptl.covered) ∩ q.1).card) =
            tl.map fun q => min (Y ∩ q.1).card (Z ∩ q.1).card := by
          refine List.map_congr_left fun q hq => ?_
          rw [(hcov_eq q hq).1, (hcov_eq q hq).2]
        rwa [hmap_eq] at htl_rank
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
      exact hmul.trans (Nat.mul_le_mul hhead htail)

/-- Unbalance `||Y ∩ V| - |Z ∩ V||` of a variable block `V` under partition `(Y, Z)`. -/
def blockUnbalance {n : Nat} (Y Z V : Finset (Fin n)) : Nat :=
  ((Y ∩ V).card - (Z ∩ V).card) + ((Z ∩ V).card - (Y ∩ V).card)

/-- Exact partition-balance identity: when `Y` and `Z` partition `Fin n`,
`2 * min |Y ∩ V| |Z ∩ V| + blockUnbalance Y Z V = |V|`. -/
theorem two_mul_min_add_blockUnbalance {n : Nat} {Y Z : Finset (Fin n)}
    (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ) (V : Finset (Fin n)) :
    2 * min (Y ∩ V).card (Z ∩ V).card + blockUnbalance Y Z V = V.card := by
  have hsum : (Y ∩ V).card + (Z ∩ V).card = V.card := by
    have hd : Disjoint (Y ∩ V) (Z ∩ V) := hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hd, ← Finset.union_inter_distrib_right, hcov, Finset.univ_inter]
  unfold blockUnbalance
  omega

/-- Sum of block cardinalities equals `P.covered.card` for any `BlockProd R n`. -/
theorem sum_block_cards_eq_covered_card {n : Nat} {R : Type} [CommSemiring R]
    (P : BlockProd R n) :
    (P.blocks.map fun p => p.1.card).sum = P.covered.card := by
  rcases P with ⟨bs, hpd, hsup⟩
  dsimp only [BlockProd.covered]
  clear hsup
  induction bs with
  | nil => simp
  | cons p tl ih =>
      obtain ⟨hp_disj, htl_pd⟩ := List.pairwise_cons.mp hpd
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have hdisj_fold : Disjoint p.1 (tl.foldr (fun q acc => q.1 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro i hip hfold
        have hmem : ∀ (l : List (Finset (Fin n) × MvPolynomial (Fin n) R)),
            i ∈ l.foldr (fun q acc => q.1 ∪ acc) ∅ → ∃ q ∈ l, i ∈ q.1 := by
          intro l
          induction l with
          | nil => simp
          | cons q qs ihq =>
              simp only [List.foldr_cons, Finset.mem_union]
              rintro (h1 | h2)
              · exact ⟨q, List.mem_cons_self, h1⟩
              · obtain ⟨r, hr, hir⟩ := ihq h2
                exact ⟨r, List.mem_cons_of_mem q hr, hir⟩
        obtain ⟨q, hq, hiq⟩ := hmem tl hfold
        exact Finset.disjoint_left.mp (hp_disj q hq) hip hiq
      rw [Finset.card_union_of_disjoint hdisj_fold, ih htl_pd]

/-- Exact sum-of-deficiencies identity for `BlockProd`:
`2 * ∑ min |Y ∩ V_j| |Z ∩ V_j| + ∑ blockUnbalance Y Z V_j = |P.covered|`. -/
theorem blockProd_min_add_unbalance_eq {n : Nat} {R : Type} [CommSemiring R]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (P : BlockProd R n) :
    2 * (P.blocks.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum +
      (P.blocks.map fun p => blockUnbalance Y Z p.1).sum = P.covered.card := by
  rw [← sum_block_cards_eq_covered_card P]
  have haux : ∀ l : List (Finset (Fin n) × MvPolynomial (Fin n) R),
      2 * (l.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum +
        (l.map fun p => blockUnbalance Y Z p.1).sum = (l.map fun p => p.1.card).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := two_mul_min_add_blockUnbalance hdisj hcov p.1
        omega
  exact haux P.blocks

/-- **Missing-Variable Rank Deficiency (`logProduct_rank_deficiency_missing`):**
For any partition `(Y, Z)` of `Fin (2 * m)` and any `P : BlockProd F (2 * m)` missing at least `Δ`
variables (`P.covered.card + Δ ≤ 2 * m`), `(partMatrix Y Z P.eval).rank ≤ 2 ^ (m - Δ / 2)`. -/
theorem logProduct_rank_deficiency_missing {m Δ : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (P : BlockProd F (2 * m)) (hmiss : P.covered.card + Δ ≤ 2 * m) :
    (partMatrix Y Z P.eval).rank ≤ 2 ^ (m - Δ / 2) := by
  have hbal := blockProd_min_add_unbalance_eq hdisj hcov P
  have hexp : (P.blocks.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum ≤ m - Δ / 2 := by
    omega
  exact (blockProd_rank_le_two_pow_sum_min Y Z P).trans
    (Nat.pow_le_pow_right (by omega) hexp)

private theorem list_sum_ge_mul_count {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    c * (l.filter fun x => decide (c ≤ f x)).length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : c ≤ f a
      · simp only [h, decide_true, ↓reduceIte, List.length_cons, Nat.mul_succ]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

/-- **Log-Product Rank Deficiency (`logProduct_rank_deficiency_unbalanced`):**
For any partition `(Y, Z)` of `Fin (2 * m)` and any `P : BlockProd F (2 * m)` having at least `r`
blocks with unbalance `blockUnbalance Y Z V ≥ 2 * b`,
`(partMatrix Y Z P.eval).rank ≤ 2 ^ (m - r * b)`. -/
theorem logProduct_rank_deficiency_unbalanced {m r b : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (P : BlockProd F (2 * m))
    (hunbal : r ≤ (P.blocks.filter fun p => decide (2 * b ≤ blockUnbalance Y Z p.1)).length) :
    (partMatrix Y Z P.eval).rank ≤ 2 ^ (m - r * b) := by
  have hbal := blockProd_min_add_unbalance_eq hdisj hcov P
  have hcov_le : P.covered.card ≤ 2 * m := (Finset.card_le_univ _).trans (by simp)
  have hsum_ge : 2 * b * r ≤ (P.blocks.map fun p => blockUnbalance Y Z p.1).sum := by
    calc 2 * b * r
        ≤ 2 * b * (P.blocks.filter fun p => decide (2 * b ≤ blockUnbalance Y Z p.1)).length :=
          Nat.mul_le_mul_left _ hunbal
      _ ≤ (P.blocks.map fun p => blockUnbalance Y Z p.1).sum :=
          list_sum_ge_mul_count P.blocks (fun p => blockUnbalance Y Z p.1) (2 * b)
  have hcomm : 2 * b * r = 2 * (r * b) := by ring
  have hexp : (P.blocks.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum ≤ m - r * b := by
    omega
  exact (blockProd_rank_le_two_pow_sum_min Y Z P).trans
    (Nat.pow_le_pow_right (by omega) hexp)

/-! ## Section 4: Universal Paired-Product Full-Rank Theorem & Bridge to `partitionMatrix` -/

/-- Paired-product polynomial `∏ k : Fin m, (X (y k) * X (z k) + C c)` over any `CommSemiring F`. -/
noncomputable def pairedProdPoly {m n : Nat} {F : Type} [CommSemiring F]
    (y z : Fin m → Fin n) (c : F) : MvPolynomial (Fin n) F :=
  ∏ k : Fin m, (MvPolynomial.X (y k) * MvPolynomial.X (z k) + MvPolynomial.C c)

private theorem prod_paired_subset_eq_monomial {m n : Nat} {F : Type} [CommSemiring F]
    {y z : Fin m → Fin n} (hy : Function.Injective y) (hz : Function.Injective z)
    (hdisjYZ : ∀ i j : Fin m, y i ≠ z j) (I : Finset (Fin m)) :
    (∏ k ∈ I, (MvPolynomial.X (y k) * MvPolynomial.X (z k) : MvPolynomial (Fin n) F)) =
      MvPolynomial.monomial (subsetMono (I.image y ∪ I.image z)) 1 := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.prod_insert ha, ih]
      have hX : (MvPolynomial.X (y a) * MvPolynomial.X (z a) : MvPolynomial (Fin n) F) =
          MvPolynomial.monomial (Finsupp.single (y a) 1 + Finsupp.single (z a) 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 1
      have hy_notin : y a ∉ I.image y := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro k hk hEq; exact ha (hy hEq ▸ hk)
      have hz_notin : z a ∉ I.image z := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro k hk hEq; exact ha (hz hEq ▸ hk)
      have hdisj_img : Disjoint ((insert a I).image y) ((insert a I).image z) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hx2
        exact hdisjYZ i j hEq.symm
      have hdisj_imgI : Disjoint (I.image y) (I.image z) :=
        hdisj_img.mono (Finset.image_subset_image (Finset.subset_insert a I))
          (Finset.image_subset_image (Finset.subset_insert a I))
      rw [subsetMono_union hdisj_img, subsetMono_union hdisj_imgI,
        Finset.image_insert, Finset.image_insert]
      unfold subsetMono
      rw [Finset.sum_insert hy_notin, Finset.sum_insert hz_notin]
      abel_nf

private def pairPowersetEquiv {m n : Nat} {Y Z : Finset (Fin n)}
    {y z : Fin m → Fin n} (hy : Function.Injective y) (hz : Function.Injective z)
    (hY : Finset.univ.image y = Y) (hZ : Finset.univ.image z = Z) :
    ↥(Y.powerset) ≃ ↥(Z.powerset) where
  toFun S :=
    ⟨(Finset.univ.filter fun k => y k ∈ S.1).image z, Finset.mem_powerset.mpr (by
      rw [← hZ]; exact Finset.image_subset_image (Finset.subset_univ _))⟩
  invFun T :=
    ⟨(Finset.univ.filter fun k => z k ∈ T.1).image y, Finset.mem_powerset.mpr (by
      rw [← hY]; exact Finset.image_subset_image (Finset.subset_univ _))⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, ⟨k', hk', hzEq⟩, rfl⟩
      exact hz hzEq ▸ hk'
    · intro hxS
      have hxY : x ∈ Y := Finset.mem_powerset.mp S.2 hxS
      rw [← hY] at hxY
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxY
      exact ⟨k, ⟨k, hxS, rfl⟩, rfl⟩
  right_inv T := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, ⟨k', hk', hyEq⟩, rfl⟩
      exact hy hyEq ▸ hk'
    · intro hxT
      have hxZ : x ∈ Z := Finset.mem_powerset.mp T.2 hxT
      rw [← hZ] at hxZ
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxZ
      exact ⟨k, ⟨k, hxT, rfl⟩, rfl⟩

/-- **Universal Paired-Product Full-Rank Theorem (`pairedProd_partMatrix_rank_eq`):**
Over every field `F` (characteristic-free) and every nonzero scalar `c ≠ 0`, the paired-product
polynomial `∏ k < m, (X (y k) * X (z k) + C c)` has exact full partition-matrix rank `2 ^ m`
whenever `y` and `z` bijectively enumerate the disjoint halves `Y` and `Z`. -/
theorem pairedProd_partMatrix_rank_eq {m n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    {y z : Fin m → Fin n} (hy : Function.Injective y) (hz : Function.Injective z)
    (hY : Finset.univ.image y = Y) (hZ : Finset.univ.image z = Z)
    {c : F} (hc : c ≠ 0) :
    (partMatrix Y Z (pairedProdPoly y z c)).rank = 2 ^ m := by
  classical
  have hdisjYZ : ∀ i j : Fin m, y i ≠ z j := fun i j hEq => by
    have hiY : y i ∈ Y := hY ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    have hjZ : z j ∈ Z := hZ ▸ Finset.mem_image_of_mem z (Finset.mem_univ j)
    exact Finset.disjoint_left.mp hdisj hiY (hEq ▸ hjZ)
  let e : ↥(Y.powerset) ≃ ↥(Z.powerset) := pairPowersetEquiv hy hz hY hZ
  let d : ↥(Y.powerset) → F := fun S => c ^ (m - (Finset.univ.filter fun k => y k ∈ S.1).card)
  have hdiag : (partMatrix Y Z (pairedProdPoly y z c)).submatrix (Equiv.refl _) e =
      Matrix.diagonal d := by
    ext S₁ S₂
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, partMatrix, Matrix.of_apply,
      Matrix.diagonal_apply]
    unfold pairedProdPoly
    rw [Finset.prod_add, MvPolynomial.coeff_sum]
    let I₁ : Finset (Fin m) := Finset.univ.filter fun k => y k ∈ S₁.1
    have hI₁_y : I₁.image y = S₁.1 := by
      ext x
      simp only [I₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx
        have hxY : x ∈ Y := Finset.mem_powerset.mp S₁.2 hx
        rw [← hY] at hxY
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxY
        exact ⟨k, hx, rfl⟩
    have hterm : ∀ I : Finset (Fin m),
        ((∏ k ∈ I, (MvPolynomial.X (y k) * MvPolynomial.X (z k) : MvPolynomial (Fin n) F)) *
          (∏ _k ∈ Finset.univ \ I, (MvPolynomial.C c : MvPolynomial (Fin n) F))).coeff
            (subsetMono (S₁.1 ∪ (e S₂).1)) =
        if I.image y ∪ I.image z = S₁.1 ∪ (e S₂).1 then c ^ (m - I.card) else 0 := by
      intro I
      rw [prod_paired_subset_eq_monomial hy hz hdisjYZ I, Finset.prod_const, ← map_pow]
      have hcard : (Finset.univ \ I).card = m - I.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [hcard, mul_comm, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      simp only [(subsetMono_injective n).eq_iff]
    rw [Finset.sum_eq_single I₁]
    · rw [hterm I₁]
      by_cases hEq : S₁ = S₂
      · subst hEq
        have heS : (e S₁).1 = I₁.image z := rfl
        rw [hI₁_y, heS]
        simp [d, I₁]
      · simp only [hEq, ↓reduceIte]
        have hne_u : I₁.image y ∪ I₁.image z ≠ S₁.1 ∪ (e S₂).1 := by
          intro hU
          apply hEq
          have hZeq : I₁.image z = (e S₂).1 := by
            ext x
            have h1Z : I₁.image z ⊆ Z := hZ ▸ Finset.image_subset_image (Finset.subset_univ _)
            have h2Z : (e S₂).1 ⊆ Z := Finset.mem_powerset.mp (e S₂).2
            have h1Y : I₁.image y ⊆ Y := hY ▸ Finset.image_subset_image (Finset.subset_univ _)
            have h2Y : S₁.1 ⊆ Y := Finset.mem_powerset.mp S₁.2
            constructor
            · intro hx
              have hxU : x ∈ S₁.1 ∪ (e S₂).1 := hU ▸ Finset.mem_union_right _ hx
              rcases Finset.mem_union.mp hxU with hxS | hxE
              · exact absurd (h1Z hx) (Finset.disjoint_left.mp hdisj (h2Y hxS))
              · exact hxE
            · intro hx
              have hxU : x ∈ I₁.image y ∪ I₁.image z := hU.symm ▸ Finset.mem_union_right _ hx
              rcases Finset.mem_union.mp hxU with hxY | hxZ
              · exact absurd (h2Z hx) (Finset.disjoint_left.mp hdisj (h1Y hxY))
              · exact hxZ
          exact e.injective (Subtype.ext hZeq)
        simp [hne_u]
    · intro I _ hne
      rw [hterm I]
      have hne_u : I.image y ∪ I.image z ≠ S₁.1 ∪ (e S₂).1 := by
        intro hU
        apply hne
        have hYeq : I.image y = S₁.1 := by
          ext x
          have h1Y : I.image y ⊆ Y := hY ▸ Finset.image_subset_image (Finset.subset_univ _)
          have h2Y : S₁.1 ⊆ Y := Finset.mem_powerset.mp S₁.2
          have h1Z : I.image z ⊆ Z := hZ ▸ Finset.image_subset_image (Finset.subset_univ _)
          have h2Z : (e S₂).1 ⊆ Z := Finset.mem_powerset.mp (e S₂).2
          constructor
          · intro hx
            have hxU : x ∈ S₁.1 ∪ (e S₂).1 := hU ▸ Finset.mem_union_left _ hx
            rcases Finset.mem_union.mp hxU with hxS | hxE
            · exact hxS
            · exact absurd (h2Z hxE) (Finset.disjoint_left.mp hdisj (h1Y hx))
          · intro hx
            have hxU : x ∈ I.image y ∪ I.image z := hU.symm ▸ Finset.mem_union_left _ hx
            rcases Finset.mem_union.mp hxU with hxY | hxZ
            · exact hxY
            · exact absurd (h1Z hxZ) (Finset.disjoint_left.mp hdisj (h2Y hx))
        ext k
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hYeq, Finset.mem_image]
        exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨k', hk', heq⟩ => hy heq ▸ hk'⟩
      simp [hne_u]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ I₁)) hnot
  have hdet_ne : ((partMatrix Y Z (pairedProdPoly y z c)).submatrix (Equiv.refl _) e).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ hc
  have hrank_sub : ((partMatrix Y Z (pairedProdPoly y z c)).submatrix (Equiv.refl _) e).rank =
      Fintype.card ↥(Y.powerset) :=
    Matrix.rank_of_det_ne_zero hdet_ne
  rw [matrix_rank_submatrix_equiv _ (Equiv.refl _) e] at hrank_sub
  rw [hrank_sub, Fintype.card_coe, Finset.card_powerset, ← hY,
    Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]

/-- Equivalence between `Fin (2 ^ k)` and `↥((Finset.univ.image f).powerset)` for any injection
`f : Fin k → Fin n`, built via `maskExp k`. -/
noncomputable def maskPowersetEquiv {k n : Nat} (f : Fin k → Fin n) (hf : Function.Injective f) :
    Fin (2 ^ k) ≃ ↥((Finset.univ.image f).powerset) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card ↥((Finset.univ.image f).powerset) := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powerset,
      Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin (2 ^ k) → ↥((Finset.univ.image f).powerset) := fun u =>
    ⟨(Finset.univ.filter fun i => maskExp k u i = 1).image f,
      Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _))⟩
  have hginj : Function.Injective g := fun u v huv => by
    have hset := congrArg Subtype.val huv
    refine maskExp_injective k (funext fun i => ?_)
    have hmem : f i ∈ (g u).1 ↔ f i ∈ (g v).1 := by rw [hset]
    simp only [g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hiff : maskExp k u i = 1 ↔ maskExp k v i = 1 := by
      constructor
      · intro hu
        obtain ⟨j, hj, hfj⟩ := hmem.mp ⟨i, hu, rfl⟩
        exact hf hfj ▸ hj
      · intro hv
        obtain ⟨j, hj, hfj⟩ := hmem.mpr ⟨i, hv, rfl⟩
        exact hf hfj ▸ hj
    have hu := Nat.le_one_iff_eq_zero_or_eq_one.mp (maskExp_le_one k u i)
    have hv := Nat.le_one_iff_eq_zero_or_eq_one.mp (maskExp_le_one k v i)
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;> simp_all
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩)

/-- Bridge to `PNP.AlgebraicNaturalProofsCore.partitionMatrix`: on the canonical split
`Y = image splitLeftIdx`, `Z = image splitRightIdx` of `Fin (2 * k)`, `partMatrix Y Z P` has the
exact same rank as `partitionMatrix k P`. -/
theorem partMatrix_rank_eq_partitionMatrix_rank (k : Nat) {F : Type} [Field F]
    (P : MvPolynomial (Fin (2 * k)) F) :
    (partMatrix (Finset.univ.image (splitLeftIdx (k := k)))
      (Finset.univ.image (splitRightIdx (k := k))) P).rank =
      (partitionMatrix k P).rank := by
  let eL := maskPowersetEquiv (splitLeftIdx (k := k)) (splitLeftIdx_injective k)
  let eR := maskPowersetEquiv (splitRightIdx (k := k)) (splitRightIdx_injective k)
  have hsub : (partMatrix (Finset.univ.image (splitLeftIdx (k := k)))
      (Finset.univ.image (splitRightIdx (k := k))) P).submatrix eL eR = partitionMatrix k P := by
    ext u v
    simp only [Matrix.submatrix_apply, partMatrix, partitionMatrix, Matrix.of_apply]
    congr 1
    rw [subsetMono_eq_expToFinsupp]
    congr 1
    funext idx
    simp only [eL, eR, maskPowersetEquiv, Equiv.ofBijective_apply, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : idx.val < k
    · let i : Fin k := ⟨idx.val, hlt⟩
      have hidx : idx = splitLeftIdx i := Fin.ext rfl
      rw [hidx, splitExp_left]
      have hnoR : ¬ ∃ j : Fin k, maskExp k v j = 1 ∧ splitRightIdx j = splitLeftIdx i := by
        rintro ⟨j, _, hEq⟩
        exact splitLeftIdx_ne_splitRightIdx i j hEq.symm
      have hLiff : (∃ j : Fin k, maskExp k u j = 1 ∧ splitLeftIdx j = splitLeftIdx i) ↔
          maskExp k u i = 1 := by
        constructor
        · rintro ⟨j, hj, hEq⟩; exact splitLeftIdx_injective k hEq ▸ hj
        · intro hu; exact ⟨i, hu, rfl⟩
      simp only [hnoR, or_false, hLiff]
      have hu := Nat.le_one_iff_eq_zero_or_eq_one.mp (maskExp_le_one k u i)
      rcases hu with h | h <;> simp [h]
    · let j : Fin k := ⟨idx.val - k, by omega⟩
      have hidx : idx = splitRightIdx j := Fin.ext (by dsimp [j, splitRightIdx]; omega)
      rw [hidx, splitExp_right]
      have hnoL : ¬ ∃ i : Fin k, maskExp k u i = 1 ∧ splitLeftIdx i = splitRightIdx j := by
        rintro ⟨i, _, hEq⟩
        exact splitLeftIdx_ne_splitRightIdx i j hEq
      have hRiff : (∃ i : Fin k, maskExp k v i = 1 ∧ splitRightIdx i = splitRightIdx j) ↔
          maskExp k v j = 1 := by
        constructor
        · rintro ⟨i, hi, hEq⟩; exact splitRightIdx_injective k hEq ▸ hi
        · intro hv; exact ⟨j, hv, rfl⟩
      simp only [hnoL, false_or, hRiff]
      have hv := Nat.le_one_iff_eq_zero_or_eq_one.mp (maskExp_le_one k v j)
      rcases hv with h | h <;> simp [h]
  rw [← hsub, matrix_rank_submatrix_equiv]

/-- Full-rank corollary for `diagProdPoly k F` under `partMatrix`. -/
theorem partMatrix_diagProdPoly_rank_eq (k : Nat) (F : Type) [Field F] :
    (partMatrix (Finset.univ.image (splitLeftIdx (k := k)))
      (Finset.univ.image (splitRightIdx (k := k))) (diagProdPoly k F)).rank = 2 ^ k := by
  rw [partMatrix_rank_eq_partitionMatrix_rank, diagProdPoly_rank_eq]

end PNP.PartialDerivMatrixRankBounds
