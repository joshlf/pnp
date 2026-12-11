/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore

/-!
# Polynomial Coefficient Matrix and MaxRank Core (`KMS13` Section 3)

This module formalizes Section 3 of Mrinal Kumar, Gaurav Maheshwari, and Jayalal Sarma M.N.
(*Arithmetic Circuit Lower Bounds via MaxRank*, `arXiv:1302.3308v1`; *COCOON '13*,
`doi:10.1007/978-3-642-39206-1_56`; *ACM Trans. Comput. Theory* 8(3):11,
`doi:10.1145/2898437`), with zero black boxes over every commutative field `[Field F]`:

1. **Variable Split & Polynomial Coefficient Matrix (`Definition 3.1`):**
   - Represents `F[Y, Z]` as `MvPolynomial (Fin (mY + mZ)) F` via `yVar` and `zVar`, defines
     `polyCoeffEntry f P Q` and `polyCoeffMatrix F f`, and proves exact reconstruction
     `sum_polyCoeffEntry_mul_pqPoly` together with the `iff` uniqueness characterization
     `polyCoeffEntry_eq_iff_decomp`.
   - Proves agreement of `polyCoeffMatrix` (under any evaluation `substMatrix S f`) with the
     multilinear partial-derivatives matrix `partMatrix` when `f` is multilinear.
2. **Substitution Matrix & `maxRank` Over Arbitrary Fields:**
   - Defines `substMatrix S f` (`M_f|_S`) and `maxRank f` as the supremum of `(substMatrix S f).rank`
     over all substitutions `S : Fin (mY + mZ) → F` (attained even over infinite fields because
     ranks are bounded by `2 ^ min mY mZ`).
3. **MaxRank Algebra (`Propositions 3.2–3.5`, `Corollaries 3.6–3.8`):**
   - Variable-support upper bound `maxRank_le_of_dependsOnlyOn` (`Proposition 3.2`).
   - Subadditivity under `+`, `List.sum`, `Finset.sum`, and scalar invariance (`Proposition 3.3`).
   - Exact Kronecker product rank equality `kroneckerMat_rank_eq` and disjoint-variable
     multiplicativity `maxRank_mul_disjoint` (`Proposition 3.4`).
   - Unilateral `Y`-only / `Z`-only multiplication stability (`Proposition 3.5`), including the
     corrected subset formula `polyCoeffEntry_yPoly_mul` using `P \ S'` (`S' ⊆ S`) rather than
     the printed `P \ S` typo, alongside the explicit counterexample `prop35_printed_typo_witness`.
   - Linear-form doubling (`Corollary 3.6`), separable bilinear expansion (`Corollary 3.7`),
     monomial-sparsity scaling (`Corollary 3.8`), and `IsFullRank` / `IsFullMaxRank`.
-/

set_option autoImplicit false

namespace PNP.KMS13MaxRankMatrixCore

open scoped BigOperators
open Matrix
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.AlgebraicNaturalProofsCore

private theorem mv_coeff_zero {F : Type} [CommSemiring F] {N : Nat} (μ : Fin N →₀ Nat) :
    (0 : MvPolynomial (Fin N) F).coeff μ = 0 := rfl

private theorem mv_coeff_add {F : Type} [CommSemiring F] {N : Nat}
    (p q : MvPolynomial (Fin N) F) (μ : Fin N →₀ Nat) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := rfl

/-! ## Section 1: `Y` / `Z` Variable Split and Monomial Embeddings -/

section VarSplit

/-- Embed `Y`-variable index `i : Fin mY` into `Fin (mY + mZ)`. -/
def yVar {mY mZ : Nat} (i : Fin mY) : Fin (mY + mZ) :=
  Fin.castAdd mZ i

/-- Embed `Z`-variable index `j : Fin mZ` into `Fin (mY + mZ)`. -/
def zVar {mY mZ : Nat} (j : Fin mZ) : Fin (mY + mZ) :=
  Fin.natAdd mY j

/-- `yVar` is injective. -/
theorem yVar_injective (mY mZ : Nat) : Function.Injective (yVar (mY := mY) (mZ := mZ)) :=
  Fin.castAdd_injective mY mZ

/-- `zVar` is injective. -/
theorem zVar_injective (mY mZ : Nat) : Function.Injective (zVar (mY := mY) (mZ := mZ)) :=
  Fin.natAdd_injective mZ mY

/-- `yVar i` and `zVar j` are always distinct. -/
theorem yVar_ne_zVar {mY mZ : Nat} (i : Fin mY) (j : Fin mZ) : yVar i ≠ zVar j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [yVar, zVar, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Every index `v : Fin (mY + mZ)` is either `yVar i` or `zVar j`. -/
theorem eq_yVar_or_zVar {mY mZ : Nat} (v : Fin (mY + mZ)) :
    (∃ i : Fin mY, v = yVar i) ∨ (∃ j : Fin mZ, v = zVar j) := by
  by_cases hv : v.val < mY
  · exact Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨v.val - mY, by omega⟩, Fin.ext ?_⟩
    simp only [zVar, Fin.val_natAdd]
    omega

/-- Finset of all `Y`-variables in `Fin (mY + mZ)`. -/
def ySet (mY mZ : Nat) : Finset (Fin (mY + mZ)) :=
  Finset.univ.image yVar

/-- Finset of all `Z`-variables in `Fin (mY + mZ)`. -/
def zSet (mY mZ : Nat) : Finset (Fin (mY + mZ)) :=
  Finset.univ.image zVar

/-- Membership in `ySet mY mZ`. -/
@[simp] theorem mem_ySet {mY mZ : Nat} {v : Fin (mY + mZ)} :
    v ∈ ySet mY mZ ↔ ∃ i : Fin mY, yVar i = v := by
  simp [ySet]

/-- Membership in `zSet mY mZ`. -/
@[simp] theorem mem_zSet {mY mZ : Nat} {v : Fin (mY + mZ)} :
    v ∈ zSet mY mZ ↔ ∃ j : Fin mZ, zVar j = v := by
  simp [zSet]

/-- `ySet` and `zSet` are disjoint. -/
theorem disjoint_ySet_zSet (mY mZ : Nat) : Disjoint (ySet mY mZ) (zSet mY mZ) := by
  rw [Finset.disjoint_left]
  intro v hvY hvZ
  obtain ⟨i, rfl⟩ := mem_ySet.mp hvY
  obtain ⟨j, hj⟩ := mem_zSet.mp hvZ
  exact yVar_ne_zVar i j hj.symm

/-- `ySet` and `zSet` cover `Finset.univ`. -/
theorem ySet_union_zSet (mY mZ : Nat) : ySet mY mZ ∪ zSet mY mZ = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_ySet, mem_zSet, Finset.mem_univ, iff_true]
  rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

/-- Exponent vector of the multilinear `Y`-monomial `∏ i ∈ P, Y_i`. -/
noncomputable def yExp {mY mZ : Nat} (P : Finset (Fin mY)) : Fin (mY + mZ) →₀ Nat :=
  ∑ i ∈ P, Finsupp.single (yVar i) 1

/-- Exponent vector of the multilinear `Z`-monomial `∏ j ∈ Q, Z_j`. -/
noncomputable def zExp {mY mZ : Nat} (Q : Finset (Fin mZ)) : Fin (mY + mZ) →₀ Nat :=
  ∑ j ∈ Q, Finsupp.single (zVar j) 1

/-- Combined exponent vector `yExp P + zExp Q` of `p * q`. -/
noncomputable def pqExp {mY mZ : Nat} (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    Fin (mY + mZ) →₀ Nat :=
  yExp P + zExp Q

/-- Coordinate lookup for `yExp P` at `yVar i`. -/
@[simp] theorem yExp_yVar {mY mZ : Nat} (P : Finset (Fin mY)) (i : Fin mY) :
    yExp (mZ := mZ) P (yVar i) = if i ∈ P then 1 else 0 := by
  classical
  unfold yExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, (yVar_injective mY mZ).eq_iff]
  by_cases hi : i ∈ P
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki; simp [hki]
    · intro h; exact absurd hi h
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : k ≠ i := fun h => hi (h ▸ hk)
    simp [hne]

/-- `yExp P` vanishes on every `Z`-variable. -/
@[simp] theorem yExp_zVar {mY mZ : Nat} (P : Finset (Fin mY)) (j : Fin mZ) :
    yExp (mZ := mZ) P (zVar j) = 0 := by
  unfold yExp
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact Finsupp.single_eq_of_ne (yVar_ne_zVar i j).symm

/-- Coordinate lookup for `zExp Q` at `zVar j`. -/
@[simp] theorem zExp_zVar {mY mZ : Nat} (Q : Finset (Fin mZ)) (j : Fin mZ) :
    zExp (mY := mY) Q (zVar j) = if j ∈ Q then 1 else 0 := by
  classical
  unfold zExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, (zVar_injective mY mZ).eq_iff]
  by_cases hj : j ∈ Q
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd hj h
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : k ≠ j := fun h => hj (h ▸ hk)
    simp [hne]

/-- `zExp Q` vanishes on every `Y`-variable. -/
@[simp] theorem zExp_yVar {mY mZ : Nat} (Q : Finset (Fin mZ)) (i : Fin mY) :
    zExp (mY := mY) Q (yVar i) = 0 := by
  unfold zExp
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact Finsupp.single_eq_of_ne (yVar_ne_zVar i j)

/-- Coordinate lookup for `pqExp P Q` at `yVar i`. -/
@[simp] theorem pqExp_yVar {mY mZ : Nat} (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) (i : Fin mY) :
    pqExp P Q (yVar i) = if i ∈ P then 1 else 0 := by
  simp [pqExp]

/-- Coordinate lookup for `pqExp P Q` at `zVar j`. -/
@[simp] theorem pqExp_zVar {mY mZ : Nat} (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) (j : Fin mZ) :
    pqExp P Q (zVar j) = if j ∈ Q then 1 else 0 := by
  simp [pqExp]

/-- `pqExp P Q` equals `subsetMono (P.image yVar ∪ Q.image zVar)`. -/
theorem pqExp_eq_subsetMono {mY mZ : Nat} (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    pqExp P Q = subsetMono (P.image yVar ∪ Q.image zVar) := by
  ext v
  rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hnotZ : yVar i ∉ Q.image (zVar (mY := mY)) := by
      simp only [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      exact yVar_ne_zVar i j hj.symm
    simp only [pqExp_yVar, subsetMono_apply, Finset.mem_union,
      (yVar_injective mY mZ).mem_finset_image, hnotZ, or_false]
  · have hnotY : zVar j ∉ P.image (yVar (mZ := mZ)) := by
      simp only [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact yVar_ne_zVar i j hi
    simp only [pqExp_zVar, subsetMono_apply, Finset.mem_union,
      (zVar_injective mY mZ).mem_finset_image, hnotY, false_or]

/-- `yExp` at `∅` is `0`. -/
@[simp] theorem yExp_empty {mY mZ : Nat} : yExp (mZ := mZ) (∅ : Finset (Fin mY)) = 0 := by
  simp [yExp]

/-- `zExp` at `∅` is `0`. -/
@[simp] theorem zExp_empty {mY mZ : Nat} : zExp (mY := mY) (∅ : Finset (Fin mZ)) = 0 := by
  simp [zExp]

/-- `pqExp` at `(∅, ∅)` is `0`. -/
@[simp] theorem pqExp_empty {mY mZ : Nat} :
    pqExp (∅ : Finset (Fin mY)) (∅ : Finset (Fin mZ)) = 0 := by
  simp [pqExp]

/-- `yExp` distributes over disjoint unions. -/
theorem yExp_union {mY mZ : Nat} {P₁ P₂ : Finset (Fin mY)} (h : Disjoint P₁ P₂) :
    yExp (mZ := mZ) (P₁ ∪ P₂) = yExp P₁ + yExp P₂ := by
  unfold yExp
  exact Finset.sum_union h

/-- `zExp` distributes over disjoint unions. -/
theorem zExp_union {mY mZ : Nat} {Q₁ Q₂ : Finset (Fin mZ)} (h : Disjoint Q₁ Q₂) :
    zExp (mY := mY) (Q₁ ∪ Q₂) = zExp Q₁ + zExp Q₂ := by
  unfold zExp
  exact Finset.sum_union h

/-- `pqExp` distributes over disjoint unions in both components. -/
theorem pqExp_union {mY mZ : Nat} {P₁ P₂ : Finset (Fin mY)} {Q₁ Q₂ : Finset (Fin mZ)}
    (hP : Disjoint P₁ P₂) (hQ : Disjoint Q₁ Q₂) :
    pqExp (P₁ ∪ P₂) (Q₁ ∪ Q₂) = pqExp P₁ Q₁ + pqExp P₂ Q₂ := by
  simp only [pqExp, yExp_union hP, zExp_union hQ]
  abel

/-- Monic multilinear `Y`-monomial `y^P = ∏ i ∈ P, X (yVar i)`. -/
noncomputable def yPoly (F : Type) [CommSemiring F] {mY mZ : Nat} (P : Finset (Fin mY)) :
    MvPolynomial (Fin (mY + mZ)) F :=
  MvPolynomial.monomial (yExp P) 1

/-- Monic multilinear `Z`-monomial `z^Q = ∏ j ∈ Q, X (zVar j)`. -/
noncomputable def zPoly (F : Type) [CommSemiring F] {mY mZ : Nat} (Q : Finset (Fin mZ)) :
    MvPolynomial (Fin (mY + mZ)) F :=
  MvPolynomial.monomial (zExp Q) 1

/-- Monic multilinear product `p * q = y^P * z^Q`. -/
noncomputable def pqPoly (F : Type) [CommSemiring F] {mY mZ : Nat}
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    MvPolynomial (Fin (mY + mZ)) F :=
  MvPolynomial.monomial (pqExp P Q) 1

/-- `yPoly F ∅ = 1`. -/
@[simp] theorem yPoly_empty (F : Type) [CommSemiring F] {mY mZ : Nat} :
    yPoly F (∅ : Finset (Fin mY)) (mZ := mZ) = 1 := by
  simp [yPoly]

/-- `zPoly F ∅ = 1`. -/
@[simp] theorem zPoly_empty (F : Type) [CommSemiring F] {mY mZ : Nat} :
    zPoly F (∅ : Finset (Fin mZ)) (mY := mY) = 1 := by
  simp [zPoly]

/-- `pqPoly F ∅ ∅ = 1`. -/
@[simp] theorem pqPoly_empty (F : Type) [CommSemiring F] {mY mZ : Nat} :
    pqPoly F (∅ : Finset (Fin mY)) (∅ : Finset (Fin mZ)) = 1 := by
  simp [pqPoly]

/-- `pqPoly F P Q = yPoly F P * zPoly F Q`. -/
theorem pqPoly_eq_mul (F : Type) [CommSemiring F] {mY mZ : Nat}
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    pqPoly F P Q = yPoly F P * zPoly F Q := by
  simp [pqPoly, yPoly, zPoly, pqExp, MvPolynomial.monomial_mul_monomial]

/-- `yPoly F P` equals `∏ i ∈ P, MvPolynomial.X (yVar i)`. -/
theorem yPoly_eq_prod (F : Type) [CommSemiring F] {mY mZ : Nat} (P : Finset (Fin mY)) :
    yPoly F (mZ := mZ) P = ∏ i ∈ P, MvPolynomial.X (yVar i) := by
  classical
  rw [yPoly, yExp, MvPolynomial.monomial_sum_one]
  rfl

/-- `zPoly F Q` equals `∏ j ∈ Q, MvPolynomial.X (zVar j)`. -/
theorem zPoly_eq_prod (F : Type) [CommSemiring F] {mY mZ : Nat} (Q : Finset (Fin mZ)) :
    zPoly F (mY := mY) Q = ∏ j ∈ Q, MvPolynomial.X (zVar j) := by
  classical
  rw [zPoly, zExp, MvPolynomial.monomial_sum_one]
  rfl

/-- `yPoly` depends only on variables in `ySet mY mZ`. -/
theorem yPoly_dependsOnlyOn (F : Type) [CommSemiring F] {mY mZ : Nat} (P : Finset (Fin mY)) :
    DependsOnlyOn (yPoly F (mZ := mZ) P) (ySet mY mZ) := by
  rw [yPoly_eq_prod]
  induction P using Finset.induction_on with
  | empty => simpa using dependsOnlyOn_C (1 : F) (ySet mY mZ)
  | insert i P hi ih =>
      rw [Finset.prod_insert hi]
      have hmul := dependsOnlyOn_mul (dependsOnlyOn_X (mem_ySet.mpr ⟨i, rfl⟩)) ih
      simpa using hmul

/-- `zPoly` depends only on variables in `zSet mY mZ`. -/
theorem zPoly_dependsOnlyOn (F : Type) [CommSemiring F] {mY mZ : Nat} (Q : Finset (Fin mZ)) :
    DependsOnlyOn (zPoly F (mY := mY) Q) (zSet mY mZ) := by
  rw [zPoly_eq_prod]
  induction Q using Finset.induction_on with
  | empty => simpa using dependsOnlyOn_C (1 : F) (zSet mY mZ)
  | insert j Q hj ih =>
      rw [Finset.prod_insert hj]
      have hmul := dependsOnlyOn_mul (dependsOnlyOn_X (mem_zSet.mpr ⟨j, rfl⟩)) ih
      simpa using hmul

/-- `yPoly F S` multiplies `yPoly F P` to `yPoly F (S ∪ P)` when `Disjoint S P`. -/
theorem yPoly_mul_of_disjoint (F : Type) [CommSemiring F] {mY mZ : Nat}
    {S P : Finset (Fin mY)} (h : Disjoint S P) :
    yPoly F (mZ := mZ) S * yPoly F P = yPoly F (S ∪ P) := by
  simp [yPoly, MvPolynomial.monomial_mul_monomial, yExp_union h]

end VarSplit

/-! ## Section 2: Polynomial Coefficient Matrix `M_f(P, Q)` (`Definition 3.1`) -/

section PolyCoeffMatrix

/-- Predicate picking out the unique multilinear variable-support pair `(P, Q)` of exponent `μ`. -/
def HasVarSupport {mY mZ : Nat} (μ : Fin (mY + mZ) →₀ Nat)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) : Prop :=
  (∀ i : Fin mY, 0 < μ (yVar i) ↔ i ∈ P) ∧ (∀ j : Fin mZ, 0 < μ (zVar j) ↔ j ∈ Q)

/-- Decidable instance for `HasVarSupport`. -/
instance {mY mZ : Nat} (μ : Fin (mY + mZ) →₀ Nat)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) : Decidable (HasVarSupport μ P Q) :=
  inferInstanceAs (Decidable ((∀ i : Fin mY, 0 < μ (yVar i) ↔ i ∈ P) ∧
    (∀ j : Fin mZ, 0 < μ (zVar j) ↔ j ∈ Q)))

/-- Unique `Y`-variable support of exponent tuple `μ`. -/
def suppY {mY mZ : Nat} (μ : Fin (mY + mZ) →₀ Nat) : Finset (Fin mY) :=
  Finset.univ.filter fun i => 0 < μ (yVar i)

/-- Unique `Z`-variable support of exponent tuple `μ`. -/
def suppZ {mY mZ : Nat} (μ : Fin (mY + mZ) →₀ Nat) : Finset (Fin mZ) :=
  Finset.univ.filter fun j => 0 < μ (zVar j)

/-- `HasVarSupport μ P Q` holds iff `P = suppY μ` and `Q = suppZ μ`. -/
theorem hasVarSupport_iff {mY mZ : Nat} (μ : Fin (mY + mZ) →₀ Nat)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    HasVarSupport μ P Q ↔ P = suppY μ ∧ Q = suppZ μ := by
  simp only [HasVarSupport, suppY, suppZ, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => (h1 i).symm, fun j => (h2 j).symm⟩,
    fun ⟨h1, h2⟩ => ⟨fun i => (h1 i).symm, fun j => (h2 j).symm⟩⟩

/-- If `HasVarSupport μ P Q` holds, then `pqExp P Q ≤ μ`. -/
theorem pqExp_le_of_hasVarSupport {mY mZ : Nat} {μ : Fin (mY + mZ) →₀ Nat}
    {P : Finset (Fin mY)} {Q : Finset (Fin mZ)} (h : HasVarSupport μ P Q) :
    pqExp P Q ≤ μ := by
  intro v
  rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [pqExp_yVar]
    split_ifs with hi
    · exact (h.1 i).mpr hi
    · exact Nat.zero_le _
  · rw [pqExp_zVar]
    split_ifs with hj
    · exact (h.2 j).mpr hj
    · exact Nat.zero_le _

/-- `HasVarSupport (ν + pqExp P Q) P Q` holds iff `ν` uses only variables from `P` and `Q`. -/
theorem hasVarSupport_add_pqExp_iff {mY mZ : Nat} (ν : Fin (mY + mZ) →₀ Nat)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    HasVarSupport (ν + pqExp P Q) P Q ↔
      (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧ (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0) := by
  constructor
  · intro ⟨hY, hZ⟩
    refine ⟨fun i hiP => ?_, fun j hjQ => ?_⟩
    · have h0 := mt (hY i).mp hiP
      simp only [Finsupp.add_apply, pqExp_yVar, hiP, ↓reduceIte, Nat.add_zero] at h0
      omega
    · have h0 := mt (hZ j).mp hjQ
      simp only [Finsupp.add_apply, pqExp_zVar, hjQ, ↓reduceIte, Nat.add_zero] at h0
      omega
  · intro ⟨hY, hZ⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [Finsupp.add_apply, pqExp_yVar]
      by_cases hi : i ∈ P
      · simp [hi]
      · simp [hi, hY i hi]
    · simp only [Finsupp.add_apply, pqExp_zVar]
      by_cases hj : j ∈ Q
      · simp [hj]
      · simp [hj, hZ j hj]

/-- Entry `(P, Q)` of the polynomial coefficient matrix `M_f` (`Definition 3.1`). -/
noncomputable def polyCoeffEntry {F : Type} [CommSemiring F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    MvPolynomial (Fin (mY + mZ)) F :=
  ∑ μ ∈ f.support,
    if HasVarSupport μ P Q then MvPolynomial.monomial (μ - pqExp P Q) (f.coeff μ) else 0

/-- Exact coefficient characterization of `polyCoeffEntry f P Q`. -/
theorem coeff_polyCoeffEntry {F : Type} [CommSemiring F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ))
    (ν : Fin (mY + mZ) →₀ Nat) :
    (polyCoeffEntry f P Q).coeff ν =
      if (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧ (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0)
      then f.coeff (ν + pqExp P Q)
      else 0 := by
  classical
  unfold polyCoeffEntry
  rw [MvPolynomial.coeff_sum]
  by_cases hvars :
      (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧ (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0)
  · rw [ite_eq_left hvars]
    by_cases hmem : ν + pqExp P Q ∈ f.support
    · rw [Finset.sum_eq_single (ν + pqExp P Q)]
      · have hsup : HasVarSupport (ν + pqExp P Q) P Q :=
          (hasVarSupport_add_pqExp_iff ν P Q).mpr hvars
        rw [ite_eq_left hsup, MvPolynomial.coeff_monomial,
          ite_eq_left (add_tsub_cancel_right ν (pqExp P Q))]
      · intro μ _ hne
        by_cases hsup : HasVarSupport μ P Q
        · rw [ite_eq_left hsup, MvPolynomial.coeff_monomial, ite_eq_right]
          intro hsub
          apply hne
          rw [← hsub, tsub_add_cancel_of_le (pqExp_le_of_hasVarSupport hsup)]
        · simp [hsup]
      · intro hnot; exact absurd hmem hnot
    · have hzero : f.coeff (ν + pqExp P Q) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hzero]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      by_cases hsup : HasVarSupport μ P Q
      · rw [ite_eq_left hsup, MvPolynomial.coeff_monomial, ite_eq_right]
        intro hsub
        apply hmem
        have heq : μ = ν + pqExp P Q := by
          rw [← hsub, tsub_add_cancel_of_le (pqExp_le_of_hasVarSupport hsup)]
        exact heq ▸ hμ
      · simp [hsup]
  · rw [ite_eq_right hvars]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hsup : HasVarSupport μ P Q
    · rw [ite_eq_left hsup, MvPolynomial.coeff_monomial, ite_eq_right]
      intro hsub
      apply hvars
      have heq : μ = ν + pqExp P Q := by
        rw [← hsub, tsub_add_cancel_of_le (pqExp_le_of_hasVarSupport hsup)]
      exact (hasVarSupport_add_pqExp_iff ν P Q).mp (heq ▸ hsup)
    · simp [hsup]

/-- Every entry `polyCoeffEntry f P Q` depends only on variables in `P.image yVar ∪ Q.image zVar`. -/
theorem polyCoeffEntry_dependsOnlyOn {F : Type} [CommSemiring F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    DependsOnlyOn (polyCoeffEntry f P Q) (P.image yVar ∪ Q.image zVar) := by
  intro ν hν v hv
  have hne : (polyCoeffEntry f P Q).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
  rw [coeff_polyCoeffEntry] at hne
  have hvars :
      (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧ (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0) := by
    by_contra hc
    rw [ite_eq_right hc] at hne
    exact hne rfl
  rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hi : i ∈ P := by
      by_contra hni
      exact hv (hvars.1 i hni)
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  · have hj : j ∈ Q := by
      by_contra hnj
      exact hv (hvars.2 j hnj)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)

/-- `polyCoeffEntry` of `0` is `0`. -/
@[simp] theorem polyCoeffEntry_zero {F : Type} [CommSemiring F] {mY mZ : Nat}
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (0 : MvPolynomial (Fin (mY + mZ)) F) P Q = 0 := by
  ext ν
  simp [coeff_polyCoeffEntry]

/-- `polyCoeffEntry` is additive in `f`. -/
theorem polyCoeffEntry_add {F : Type} [CommSemiring F] {mY mZ : Nat}
    (f g : MvPolynomial (Fin (mY + mZ)) F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (f + g) P Q = polyCoeffEntry f P Q + polyCoeffEntry g P Q := by
  ext ν
  have hadd : (polyCoeffEntry f P Q + polyCoeffEntry g P Q).coeff ν =
      (polyCoeffEntry f P Q).coeff ν + (polyCoeffEntry g P Q).coeff ν := rfl
  rw [coeff_polyCoeffEntry, hadd, coeff_polyCoeffEntry, coeff_polyCoeffEntry]
  split_ifs
  · rfl
  · simp

/-- `polyCoeffEntry` commutes with scalar multiplication. -/
theorem polyCoeffEntry_smul {F : Type} [CommSemiring F] {mY mZ : Nat}
    (c : F) (f : MvPolynomial (Fin (mY + mZ)) F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (c • f) P Q = c • polyCoeffEntry f P Q := by
  ext ν
  have hsmul : (c • polyCoeffEntry f P Q).coeff ν = c * (polyCoeffEntry f P Q).coeff ν := rfl
  rw [coeff_polyCoeffEntry, hsmul, coeff_polyCoeffEntry]
  split_ifs
  · exact MvPolynomial.coeff_smul ..
  · simp

/-- `polyCoeffEntry` of a constant `MvPolynomial.C c` is `MvPolynomial.C c` at `(∅, ∅)` and `0`
elsewhere. -/
theorem polyCoeffEntry_C {F : Type} [CommSemiring F] {mY mZ : Nat}
    (c : F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (MvPolynomial.C c : MvPolynomial (Fin (mY + mZ)) F) P Q =
      if P = ∅ ∧ Q = ∅ then MvPolynomial.C c else 0 := by
  ext ν
  rw [coeff_polyCoeffEntry]
  by_cases hPQ : P = ∅ ∧ Q = ∅
  · rcases hPQ with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Finset.notMem_empty, not_false_eq_true, forall_true_left,
      pqExp_empty, add_zero, MvPolynomial.coeff_C]
    by_cases hν : ν = 0
    · subst hν; simp
    · have hne : ∃ v, ν v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hν (Finsupp.ext hall)
      obtain ⟨v, hv⟩ := hne
      have hbad : ¬ ((∀ i : Fin mY, ν (yVar i) = 0) ∧ (∀ j : Fin mZ, ν (zVar j) = 0)) := by
        rintro ⟨h1, h2⟩
        rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact hv (h1 i)
        · exact hv (h2 j)
      rw [ite_eq_right hbad, ite_eq_right (Ne.symm hν)]
  · rw [ite_eq_right hPQ, mv_coeff_zero]
    split_ifs with hvars
    · have hne : ν + pqExp P Q ≠ 0 := by
        intro h0
        have hpq : pqExp P Q = 0 := by
          ext v
          have hv := DFunLike.congr_fun h0 v
          have h0v : (0 : Fin (mY + mZ) →₀ Nat) v = 0 := rfl
          simp only [Finsupp.add_apply, h0v] at hv
          omega
        apply hPQ
        constructor <;> ext x
        · have hv := DFunLike.congr_fun hpq (yVar x)
          simp only [pqExp_yVar, Finsupp.zero_apply] at hv
          (split_ifs at hv; simp_all)
        · have hv := DFunLike.congr_fun hpq (zVar x)
          simp only [pqExp_zVar, Finsupp.zero_apply] at hv
          (split_ifs at hv; simp_all)
      rw [MvPolynomial.coeff_C, ite_eq_right hne.symm]
    · rfl

/-- Fundamental reconstruction identity (`Definition 3.1`):
`f = ∑ P, ∑ Q, polyCoeffEntry f P Q * pqPoly F P Q`. -/
theorem sum_polyCoeffEntry_mul_pqPoly {F : Type} [CommSemiring F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    (∑ P : Finset (Fin mY), ∑ Q : Finset (Fin mZ), polyCoeffEntry f P Q * pqPoly F P Q) = f := by
  classical
  have hterm : ∀ P Q, polyCoeffEntry f P Q * pqPoly F P Q =
      ∑ μ ∈ f.support, if HasVarSupport μ P Q then MvPolynomial.monomial μ (f.coeff μ) else 0 := by
    intro P Q
    unfold polyCoeffEntry pqPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hsup : HasVarSupport μ P Q
    · rw [ite_eq_left hsup, ite_eq_left hsup, MvPolynomial.monomial_mul_monomial, mul_one,
        tsub_add_cancel_of_le (pqExp_le_of_hasVarSupport hsup)]
    · rw [ite_eq_right hsup, ite_eq_right hsup, zero_mul]
  simp_rw [hterm]
  conv_lhs =>
    arg 2; ext P
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hinner : ∀ μ ∈ f.support,
      (∑ P : Finset (Fin mY), ∑ Q : Finset (Fin mZ),
        if HasVarSupport μ P Q then MvPolynomial.monomial μ (f.coeff μ) else 0) =
      MvPolynomial.monomial μ (f.coeff μ) := by
    intro μ _
    rw [Finset.sum_eq_single (suppY μ)]
    · rw [Finset.sum_eq_single (suppZ μ)]
      · rw [ite_eq_left ((hasVarSupport_iff μ _ _).mpr ⟨rfl, rfl⟩)]
      · intro Q _ hQ
        rw [ite_eq_right (fun h => hQ ((hasVarSupport_iff μ _ _).mp h).2)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro P _ hP
      refine Finset.sum_eq_zero fun Q _ => ?_
      rw [ite_eq_right (fun h => hP ((hasVarSupport_iff μ _ _).mp h).1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc (∑ μ ∈ f.support, ∑ P : Finset (Fin mY), ∑ Q : Finset (Fin mZ),
          if HasVarSupport μ P Q then MvPolynomial.monomial μ (f.coeff μ) else 0)
      = ∑ μ ∈ f.support, MvPolynomial.monomial μ (f.coeff μ) :=
          Finset.sum_congr rfl hinner
    _ = f := MvPolynomial.support_sum_monomial_coeff f

/-- **Uniqueness characterization (`Definition 3.1`):**
`G = polyCoeffEntry f P Q` if and only if `G` uses only variables from `P ∪ Q` and `f - p q G` has
no monomial `μ` with variable support `(P, Q)`. -/
theorem polyCoeffEntry_eq_iff_decomp {F : Type} [CommRing F] {mY mZ : Nat}
    (f G : MvPolynomial (Fin (mY + mZ)) F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    G = polyCoeffEntry f P Q ↔
      DependsOnlyOn G (P.image yVar ∪ Q.image zVar) ∧
      ∃ R : MvPolynomial (Fin (mY + mZ)) F,
        f = pqPoly F P Q * G + R ∧
        ∀ μ ∈ R.support, ¬ HasVarSupport μ P Q := by
  constructor
  · rintro rfl
    refine ⟨polyCoeffEntry_dependsOnlyOn f P Q, f - pqPoly F P Q * polyCoeffEntry f P Q,
      by ring, fun μ hμ hsup => ?_⟩
    have hcoeff : (f - pqPoly F P Q * polyCoeffEntry f P Q).coeff μ ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hμ
    change f.coeff μ - (pqPoly F P Q * polyCoeffEntry f P Q).coeff μ ≠ 0 at hcoeff
    rw [mul_comm] at hcoeff
    have hle : pqExp P Q ≤ μ := pqExp_le_of_hasVarSupport hsup
    let ν := μ - pqExp P Q
    have hν : ν + pqExp P Q = μ := tsub_add_cancel_of_le hle
    have hvars := (hasVarSupport_add_pqExp_iff ν P Q).mp (hν.symm ▸ hsup)
    have hm : (polyCoeffEntry f P Q * pqPoly F P Q).coeff μ = f.coeff μ := by
      rw [pqPoly, MvPolynomial.coeff_mul_monomial']
      simp only [hle, ↓reduceIte, mul_one]
      change (polyCoeffEntry f P Q).coeff ν = f.coeff μ
      rw [coeff_polyCoeffEntry, ite_eq_left hvars, hν]
    exact hcoeff (sub_eq_zero.mpr hm.symm)
  · rintro ⟨hG_dep, R, rfl, hR⟩
    ext ν
    rw [coeff_polyCoeffEntry]
    by_cases hvars :
        (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧ (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0)
    · rw [ite_eq_left hvars]
      have hrhs : (pqPoly F P Q * G + R).coeff (ν + pqExp P Q) =
          (G * pqPoly F P Q).coeff (ν + pqExp P Q) + R.coeff (ν + pqExp P Q) := by
        rw [mul_comm]; rfl
      rw [hrhs, pqPoly, MvPolynomial.coeff_mul_monomial']
      have hle : pqExp P Q ≤ ν + pqExp P Q := le_add_self
      simp only [hle, ↓reduceIte, add_tsub_cancel_right, mul_one]
      have hR0 : R.coeff (ν + pqExp P Q) = 0 := by
        by_contra hnz
        exact hR _ (MvPolynomial.mem_support_iff.mpr hnz)
          ((hasVarSupport_add_pqExp_iff ν P Q).mpr hvars)
      rw [hR0, add_zero]
    · rw [ite_eq_right hvars]
      by_contra hnz
      apply hvars
      have hmem : ν ∈ G.support := MvPolynomial.mem_support_iff.mpr hnz
      constructor
      · intro i hiP
        by_contra hvi
        rcases Finset.mem_union.mp (hG_dep ν hmem (yVar i) hvi) with h1 | h2
        · exact hiP (((yVar_injective mY mZ).mem_finset_image).mp h1)
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
          exact yVar_ne_zVar i j hj.symm
      · intro j hjQ
        by_contra hvj
        rcases Finset.mem_union.mp (hG_dep ν hmem (zVar j) hvj) with h1 | h2
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
          exact yVar_ne_zVar i j hi
        · exact hjQ (((zVar_injective mY mZ).mem_finset_image).mp h2)

/-- The `2^{mY} × 2^{mZ}` polynomial coefficient matrix `M_f` over `F[Y, Z]`. -/
noncomputable def polyCoeffMatrix (F : Type) [CommSemiring F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    Matrix (Finset (Fin mY)) (Finset (Fin mZ)) (MvPolynomial (Fin (mY + mZ)) F) :=
  Matrix.of fun P Q => polyCoeffEntry f P Q

/-- Matrix `M_f|_S` obtained by evaluating every entry of `M_f` at `S : Fin (mY + mZ) → F`. -/
noncomputable def substMatrix {F : Type} [CommSemiring F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    Matrix (Finset (Fin mY)) (Finset (Fin mZ)) F :=
  Matrix.of fun P Q => MvPolynomial.eval S (polyCoeffEntry f P Q)

/-- `substMatrix S 0 = 0`. -/
@[simp] theorem substMatrix_zero {F : Type} [CommSemiring F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) :
    substMatrix S (0 : MvPolynomial (Fin (mY + mZ)) F) = 0 := by
  ext P Q
  simp [substMatrix]

/-- `substMatrix S` is additive. -/
theorem substMatrix_add {F : Type} [CommSemiring F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) (f g : MvPolynomial (Fin (mY + mZ)) F) :
    substMatrix S (f + g) = substMatrix S f + substMatrix S g := by
  ext P Q
  simp [substMatrix, polyCoeffEntry_add]

/-- `substMatrix S` commutes with scalar multiplication. -/
theorem substMatrix_smul {F : Type} [CommSemiring F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) (c : F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    substMatrix S (c • f) = c • substMatrix S f := by
  ext P Q
  simp [substMatrix, polyCoeffEntry_smul]

/-- For a multilinear polynomial `f` (all exponents `≤ 1`), every `polyCoeffEntry f P Q` is the
constant polynomial `MvPolynomial.C (f.coeff (pqExp P Q))`. -/
theorem polyCoeffEntry_of_multilinear {F : Type} [CommSemiring F] {mY mZ : Nat}
    {f : MvPolynomial (Fin (mY + mZ)) F}
    (hml : ∀ μ ∈ f.support, ∀ v : Fin (mY + mZ), μ v ≤ 1)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry f P Q = MvPolynomial.C (f.coeff (pqExp P Q)) := by
  ext ν
  rw [coeff_polyCoeffEntry, MvPolynomial.coeff_C]
  by_cases hν : ν = 0
  · subst hν
    simp
  · rw [ite_eq_right (Ne.symm hν)]
    split_ifs with hvars
    · by_contra hnz
      have hmem : ν + pqExp P Q ∈ f.support := MvPolynomial.mem_support_iff.mpr hnz
      have hne : ∃ v, ν v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hν (Finsupp.ext hall)
      obtain ⟨v, hv⟩ := hne
      have hle1 := hml _ hmem v
      rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hi : i ∈ P := by
          by_contra hni
          exact hv (hvars.1 i hni)
        have hv2 : (ν + pqExp P Q) (yVar i) = ν (yVar i) + 1 := by simp [hi]
        omega
      · have hj : j ∈ Q := by
          by_contra hnj
          exact hv (hvars.2 j hnj)
        have hv2 : (ν + pqExp P Q) (zVar j) = ν (zVar j) + 1 := by simp [hj]
        omega
    · rfl

/-- When `f` is multilinear, `substMatrix S f P Q = f.coeff (pqExp P Q)` independently of `S`. -/
theorem substMatrix_of_multilinear {F : Type} [CommSemiring F] {mY mZ : Nat}
    {f : MvPolynomial (Fin (mY + mZ)) F}
    (hml : ∀ μ ∈ f.support, ∀ v : Fin (mY + mZ), μ v ≤ 1)
    (S : Fin (mY + mZ) → F) (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    substMatrix S f P Q = f.coeff (pqExp P Q) := by
  simp [substMatrix, polyCoeffEntry_of_multilinear hml]

/-- For multilinear `f`, `substMatrix S f` is permutation-equivalent to `partMatrix (ySet mY mZ)
(zSet mY mZ) f`, so their ranks agree identically across all substitutions `S`. -/
theorem substMatrix_rank_eq_partMatrix_rank_of_multilinear {F : Type} [Field F] {mY mZ : Nat}
    {f : MvPolynomial (Fin (mY + mZ)) F}
    (hml : ∀ μ ∈ f.support, ∀ v : Fin (mY + mZ), μ v ≤ 1)
    (S : Fin (mY + mZ) → F) :
    (substMatrix S f).rank = (partMatrix (ySet mY mZ) (zSet mY mZ) f).rank := by
  let eY : Finset (Fin mY) ≃ ↥((ySet mY mZ).powerset) :=
    { toFun := fun P => ⟨P.image yVar, Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _))⟩
      invFun := fun T => Finset.univ.filter fun i => yVar i ∈ T.1
      left_inv := fun P => by
        ext i
        simp [(yVar_injective mY mZ).eq_iff]
      right_inv := fun T => by
        apply Subtype.ext
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          have hvY : v ∈ ySet mY mZ := Finset.mem_powerset.mp T.2 hv
          obtain ⟨i, rfl⟩ := mem_ySet.mp hvY
          exact ⟨i, hv, rfl⟩ }
  let eZ : Finset (Fin mZ) ≃ ↥((zSet mY mZ).powerset) :=
    { toFun := fun Q => ⟨Q.image zVar, Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ _))⟩
      invFun := fun T => Finset.univ.filter fun j => zVar j ∈ T.1
      left_inv := fun Q => by
        ext j
        simp [(zVar_injective mY mZ).eq_iff]
      right_inv := fun T => by
        apply Subtype.ext
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hv
          have hvZ : v ∈ zSet mY mZ := Finset.mem_powerset.mp T.2 hv
          obtain ⟨j, rfl⟩ := mem_zSet.mp hvZ
          exact ⟨j, hv, rfl⟩ }
  have hsub : (partMatrix (ySet mY mZ) (zSet mY mZ) f).submatrix eY eZ = substMatrix S f := by
    ext P Q
    simp only [Matrix.submatrix_apply, partMatrix, Matrix.of_apply, substMatrix_of_multilinear hml]
    change f.coeff (subsetMono (P.image yVar ∪ Q.image zVar)) = f.coeff (pqExp P Q)
    rw [pqExp_eq_subsetMono]
  rw [← hsub, matrix_rank_submatrix_equiv]

end PolyCoeffMatrix

/-! ## Section 3: `maxRank` and Attained Supremum Over Arbitrary Fields -/

section MaxRankDef

/-- Rank of any matrix supported inside `R ×ˢ C` is bounded by `min R.card C.card`. -/
theorem matrix_rank_le_support_min {α β F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field F]
    (A : Matrix α β F) (R : Finset α) (C : Finset β)
    (hsupp : ∀ i j, A i j ≠ 0 → i ∈ R ∧ j ∈ C) :
    A.rank ≤ min R.card C.card := by
  classical
  let Asub : Matrix R C F := A.submatrix Subtype.val Subtype.val
  let E : Matrix α R F := Matrix.of fun i r => if i = r.1 then 1 else 0
  let G : Matrix C β F := Matrix.of fun c j => if c.1 = j then 1 else 0
  have hfac : A = E * Asub * G := by
    ext i j
    simp only [Matrix.mul_apply, E, Asub, G, Matrix.of_apply, Matrix.submatrix_apply]
    by_cases hi : i ∈ R
    · have hrow : ∀ c : C,
          (∑ r : R, (if i = r.1 then (1 : F) else 0) * A r.1 c.1) = A i c.1 := by
        intro c
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro r _ hr
          have hir : i ≠ r.1 := fun h => hr (Subtype.ext h.symm)
          simp [hir]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrow]
      by_cases hj : j ∈ C
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro c _ hc
          have hcj : c.1 ≠ j := fun h => hc (Subtype.ext h)
          simp [hcj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hA : A i j = 0 := by
          by_contra hnz
          exact hj (hsupp i j hnz).2
        rw [hA]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        have hcj : c.1 ≠ j := fun h => hj (h ▸ c.2)
        simp [hcj]
    · have hrow : ∀ c : C,
          (∑ r : R, (if i = r.1 then (1 : F) else 0) * A r.1 c.1) = 0 := by
        intro c
        refine Finset.sum_eq_zero fun r _ => ?_
        have hir : i ≠ r.1 := fun h => hi (h ▸ r.2)
        simp [hir]
      simp_rw [hrow, zero_mul, Finset.sum_const_zero]
      by_contra hnz
      exact hi (hsupp i j hnz).1
  have hrank : A.rank ≤ Asub.rank := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (matrix_rank_mul_le_right _ _)
  have hR : A.rank ≤ R.card := by
    refine hrank.trans ((matrix_rank_le_card_height Asub).trans ?_)
    rw [Fintype.card_coe]
  have hC : A.rank ≤ C.card := by
    refine hrank.trans ((Matrix.rank_le_card_width Asub).trans ?_)
    rw [Fintype.card_coe]
  exact le_min hR hC

/-- Every substitution matrix `substMatrix S f` has rank at most `2 ^ min mY mZ`. -/
theorem substMatrix_rank_le_two_pow_min {F : Type} [Field F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    (substMatrix S f).rank ≤ 2 ^ min mY mZ := by
  have h1 : (substMatrix S f).rank ≤ 2 ^ mY := by
    refine (matrix_rank_le_card_height (substMatrix S f)).trans ?_
    simp
  have h2 : (substMatrix S f).rank ≤ 2 ^ mZ := by
    refine (Matrix.rank_le_card_width (substMatrix S f)).trans ?_
    simp
  by_cases h : mY ≤ mZ
  · rwa [min_eq_left h]
  · rwa [min_eq_right (Nat.le_of_not_ge h)]

/-- Maximum rank of `M_f|_S` over all substitutions `S : Fin (mY + mZ) → F`. -/
noncomputable def maxRank {F : Type} [Field F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) : Nat :=
  sSup { r : Nat | ∃ S : Fin (mY + mZ) → F, (substMatrix S f).rank = r }

private theorem maxRank_set_nonempty {F : Type} [Field F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    { r : Nat | ∃ S : Fin (mY + mZ) → F, (substMatrix S f).rank = r }.Nonempty :=
  ⟨(substMatrix 0 f).rank, 0, rfl⟩

private theorem maxRank_set_bddAbove {F : Type} [Field F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    BddAbove { r : Nat | ∃ S : Fin (mY + mZ) → F, (substMatrix S f).rank = r } :=
  ⟨2 ^ min mY mZ, by rintro r ⟨S, rfl⟩; exact substMatrix_rank_le_two_pow_min S f⟩

/-- There exists a substitution `S` achieving `(substMatrix S f).rank = maxRank f`. -/
theorem exists_subst_rank_eq_maxRank {F : Type} [Field F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    ∃ S : Fin (mY + mZ) → F, (substMatrix S f).rank = maxRank f :=
  Nat.sSup_mem (maxRank_set_nonempty f) (maxRank_set_bddAbove f)

/-- Every substitution `S` satisfies `(substMatrix S f).rank ≤ maxRank f`. -/
theorem rank_substMatrix_le_maxRank {F : Type} [Field F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    (substMatrix S f).rank ≤ maxRank f :=
  le_csSup (maxRank_set_bddAbove f) ⟨S, rfl⟩

/-- `maxRank f ≤ k` iff `(substMatrix S f).rank ≤ k` for every `S`. -/
theorem maxRank_le_iff {F : Type} [Field F] {mY mZ : Nat}
    (f : MvPolynomial (Fin (mY + mZ)) F) (k : Nat) :
    maxRank f ≤ k ↔ ∀ S : Fin (mY + mZ) → F, (substMatrix S f).rank ≤ k := by
  constructor
  · intro h S
    exact (rank_substMatrix_le_maxRank S f).trans h
  · intro h
    obtain ⟨S, hS⟩ := exists_subst_rank_eq_maxRank f
    rw [← hS]
    exact h S

/-- Any single substitution witness `k ≤ (substMatrix S f).rank` gives `k ≤ maxRank f`. -/
theorem le_maxRank_of_subst {F : Type} [Field F] {mY mZ : Nat}
    (S : Fin (mY + mZ) → F) (f : MvPolynomial (Fin (mY + mZ)) F) {k : Nat}
    (hk : k ≤ (substMatrix S f).rank) :
    k ≤ maxRank f :=
  hk.trans (rank_substMatrix_le_maxRank S f)

/-- `maxRank 0 = 0`. -/
@[simp] theorem maxRank_zero (F : Type) [Field F] {mY mZ : Nat} :
    maxRank (0 : MvPolynomial (Fin (mY + mZ)) F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxRank_le_iff]
  intro S
  simp

/-- `maxRank (MvPolynomial.C c) ≤ 1`. -/
theorem maxRank_C_le (F : Type) [Field F] {mY mZ : Nat} (c : F) :
    maxRank (MvPolynomial.C c : MvPolynomial (Fin (mY + mZ)) F) ≤ 1 := by
  rw [maxRank_le_iff]
  intro S
  refine (matrix_rank_le_support_min (substMatrix S (MvPolynomial.C c)) {∅} {∅} ?_).trans (by simp)
  intro P Q hne
  simp only [substMatrix, Matrix.of_apply, polyCoeffEntry_C] at hne
  split_ifs at hne with hPQ
  · exact ⟨Finset.mem_singleton.mpr hPQ.1, Finset.mem_singleton.mpr hPQ.2⟩
  · simp at hne

/-- `maxRank 1 = 1`. -/
@[simp] theorem maxRank_one (F : Type) [Field F] {mY mZ : Nat} :
    maxRank (1 : MvPolynomial (Fin (mY + mZ)) F) = 1 := by
  apply le_antisymm
  · simpa using maxRank_C_le F (1 : F) (mY := mY) (mZ := mZ)
  · refine le_maxRank_of_subst 0 (1 : MvPolynomial (Fin (mY + mZ)) F) ?_
    let E : Matrix Unit (Finset (Fin mY)) F := Matrix.of fun _ P => if P = ∅ then 1 else 0
    let G : Matrix (Finset (Fin mZ)) Unit F := Matrix.of fun Q _ => if Q = ∅ then 1 else 0
    have hEG : E * substMatrix (0 : Fin (mY + mZ) → F) 1 * G = 1 := by
      ext ⟨⟩ ⟨⟩
      simp only [E, G, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
      rw [Finset.sum_eq_single (∅ : Finset (Fin mZ))]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (∅ : Finset (Fin mY))]
        · have h1p : (1 : MvPolynomial (Fin (mY + mZ)) F) = MvPolynomial.C 1 := rfl
          rw [substMatrix, Matrix.of_apply, h1p, polyCoeffEntry_C]
          simp
        · intro P _ hP; simp [hP]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro Q _ hQ; simp [hQ]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : (1 : Matrix Unit Unit F).rank = 1 := by simp [Matrix.rank_one]
    rw [← h1, ← hEG]
    exact (Matrix.rank_mul_le_left _ _).trans (matrix_rank_mul_le_right _ _)

end MaxRankDef

/-! ## Section 4: `Propositions 3.2–3.4` (`Support`, `Subadditivity`, and `Kronecker Multiplicativity`) -/

section Props32to34

/-- If `f` depends only on `Y'.image yVar ∪ Z'.image zVar`, then `polyCoeffEntry f P Q = 0`
whenever `¬ (P ⊆ Y' ∧ Q ⊆ Z')`. -/
theorem polyCoeffEntry_eq_zero_of_not_subset {F : Type} [CommSemiring F] {mY mZ : Nat}
    {f : MvPolynomial (Fin (mY + mZ)) F} {Y' : Finset (Fin mY)} {Z' : Finset (Fin mZ)}
    (hdep : DependsOnlyOn f (Y'.image yVar ∪ Z'.image zVar))
    {P : Finset (Fin mY)} {Q : Finset (Fin mZ)} (hnot : ¬ (P ⊆ Y' ∧ Q ⊆ Z')) :
    polyCoeffEntry f P Q = 0 := by
  ext ν
  rw [coeff_polyCoeffEntry, mv_coeff_zero]
  split_ifs with hvars
  · by_cases hP : P ⊆ Y'
    · have hQ : ¬ Q ⊆ Z' := fun hq => hnot ⟨hP, hq⟩
      obtain ⟨j, hjQ, hjZ⟩ := Finset.not_subset.mp hQ
      refine coeff_eq_zero_of_dependsOnlyOn hdep (i := zVar j) (by simp [hjQ]) ?_
      simp only [Finset.mem_union, Finset.mem_image]
      rintro (⟨i, _, hi⟩ | ⟨k, hk, hkj⟩)
      · exact yVar_ne_zVar i j hi
      · exact hjZ ((zVar_injective mY mZ hkj) ▸ hk)
    · obtain ⟨i, hiP, hiY⟩ := Finset.not_subset.mp hP
      refine coeff_eq_zero_of_dependsOnlyOn hdep (i := yVar i) (by simp [hiP]) ?_
      simp only [Finset.mem_union, Finset.mem_image]
      rintro (⟨k, hk, hki⟩ | ⟨j, _, hj⟩)
      · exact hiY ((yVar_injective mY mZ hki) ▸ hk)
      · exact yVar_ne_zVar i j hj.symm
  · rfl

/-- **Proposition 3.2 (`KMS13`):** If `f` depends only on variables in `Y'.image yVar ∪ Z'.image zVar`,
then `maxRank f ≤ 2 ^ min Y'.card Z'.card`. -/
theorem maxRank_le_of_dependsOnlyOn {F : Type} [Field F] {mY mZ : Nat}
    {f : MvPolynomial (Fin (mY + mZ)) F} (Y' : Finset (Fin mY)) (Z' : Finset (Fin mZ))
    (hdep : DependsOnlyOn f (Y'.image yVar ∪ Z'.image zVar)) :
    maxRank f ≤ 2 ^ min Y'.card Z'.card := by
  rw [maxRank_le_iff]
  intro S
  refine (matrix_rank_le_support_min (substMatrix S f) Y'.powerset Z'.powerset ?_).trans ?_
  · intro P Q hne
    by_contra hbad
    have hnot : ¬ (P ⊆ Y' ∧ Q ⊆ Z') := fun ⟨hp, hq⟩ =>
      hbad ⟨Finset.mem_powerset.mpr hp, Finset.mem_powerset.mpr hq⟩
    simp [substMatrix, polyCoeffEntry_eq_zero_of_not_subset hdep hnot] at hne
  · rw [Finset.card_powerset, Finset.card_powerset]
    by_cases h : Y'.card ≤ Z'.card
    · simp [min_eq_left h]
    · simp [min_eq_right (Nat.le_of_not_ge h)]

/-- Variable-count form of Proposition 3.2: if `f` depends only on `V : Finset (Fin (mY + mZ))`,
then `maxRank f ≤ 2 ^ min (V.filter (· ∈ ySet mY mZ)).card (V.filter (· ∈ zSet mY mZ)).card`. -/
theorem maxRank_le_of_dependsOnlyOn_vars {F : Type} [Field F] {mY mZ : Nat}
    {f : MvPolynomial (Fin (mY + mZ)) F} (V : Finset (Fin (mY + mZ)))
    (hdep : DependsOnlyOn f V) :
    maxRank f ≤
      2 ^ min (V.filter (· ∈ ySet mY mZ)).card (V.filter (· ∈ zSet mY mZ)).card := by
  let Y' : Finset (Fin mY) := Finset.univ.filter fun i => yVar i ∈ V
  let Z' : Finset (Fin mZ) := Finset.univ.filter fun j => zVar j ∈ V
  have hY' : Y'.image yVar = V.filter (· ∈ ySet mY mZ) := by
    ext v
    simp only [Y', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_ySet]
    constructor
    · rintro ⟨i, hiV, rfl⟩; exact ⟨hiV, i, rfl⟩
    · rintro ⟨hvV, i, rfl⟩; exact ⟨i, hvV, rfl⟩
  have hZ' : Z'.image zVar = V.filter (· ∈ zSet mY mZ) := by
    ext v
    simp only [Z', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_zSet]
    constructor
    · rintro ⟨j, hjV, rfl⟩; exact ⟨hjV, j, rfl⟩
    · rintro ⟨hvV, j, rfl⟩; exact ⟨j, hvV, rfl⟩
  have hsub : V ⊆ Y'.image yVar ∪ Z'.image zVar := by
    intro v hv
    rw [hY', hZ']
    rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, mem_ySet.mpr ⟨i, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, mem_zSet.mpr ⟨j, rfl⟩⟩)
  have hcY : Y'.card = (V.filter (· ∈ ySet mY mZ)).card := by
    rw [← hY', Finset.card_image_of_injective _ (yVar_injective mY mZ)]
  have hcZ : Z'.card = (V.filter (· ∈ zSet mY mZ)).card := by
    rw [← hZ', Finset.card_image_of_injective _ (zVar_injective mY mZ)]
  rw [← hcY, ← hcZ]
  exact maxRank_le_of_dependsOnlyOn Y' Z' (dependsOnlyOn_mono hsub hdep)

/-- **Proposition 3.3 (`KMS13`):** Subadditivity of `maxRank` under addition. -/
theorem maxRank_add_le {F : Type} [Field F] {mY mZ : Nat}
    (f g : MvPolynomial (Fin (mY + mZ)) F) :
    maxRank (f + g) ≤ maxRank f + maxRank g := by
  rw [maxRank_le_iff]
  intro S
  rw [substMatrix_add]
  exact (matrix_rank_add_le (substMatrix S f) (substMatrix S g)).trans
    (Nat.add_le_add (rank_substMatrix_le_maxRank S f) (rank_substMatrix_le_maxRank S g))

/-- Subadditivity of `maxRank` over lists. -/
theorem maxRank_list_sum_le {F : Type} [Field F] {mY mZ : Nat}
    (fs : List (MvPolynomial (Fin (mY + mZ)) F)) :
    maxRank fs.sum ≤ (fs.map maxRank).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (maxRank_add_le f fs.sum).trans (Nat.add_le_add_left ih _)

/-- Subadditivity of `maxRank` over `Finset.sum`. -/
theorem maxRank_finset_sum_le {F : Type} [Field F] {mY mZ : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (mY + mZ)) F) :
    maxRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, maxRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (maxRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Scalar invariance of `maxRank`. -/
theorem maxRank_smul_le {F : Type} [Field F] {mY mZ : Nat}
    (c : F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    maxRank (c • f) ≤ maxRank f := by
  rw [maxRank_le_iff]
  intro S
  rw [substMatrix_smul]
  exact (matrix_rank_smul_le c (substMatrix S f)).trans (rank_substMatrix_le_maxRank S f)

/-- `C c * f` preserves `maxRank` upper bounds. -/
theorem maxRank_C_mul_le {F : Type} [Field F] {mY mZ : Nat}
    (c : F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    maxRank (MvPolynomial.C c * f) ≤ maxRank f := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact maxRank_smul_le c f

/-- Explicit Kronecker multiplication law `(M₁ ⊗ N₁) * (M₂ ⊗ N₂) = (M₁ * M₂) ⊗ (N₁ * N₂)`. -/
theorem kroneckerMat_mul_kroneckerMat {α₁ α₂ β₁ β₂ γ₁ γ₂ F : Type}
    [Fintype β₁] [Fintype β₂] [CommSemiring F]
    (M₁ : Matrix α₁ β₁ F) (M₂ : Matrix β₁ γ₁ F)
    (N₁ : Matrix α₂ β₂ F) (N₂ : Matrix β₂ γ₂ F) :
    kroneckerMat M₁ N₁ * kroneckerMat M₂ N₂ = kroneckerMat (M₁ * M₂) (N₁ * N₂) := by
  ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.mul_apply, kroneckerMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  ring

/-- Kronecker product of identity matrices is the identity matrix. -/
theorem kroneckerMat_one_one {α₁ α₂ F : Type} [DecidableEq α₁] [DecidableEq α₂] [CommSemiring F] :
    kroneckerMat (1 : Matrix α₁ α₁ F) (1 : Matrix α₂ α₂ F) =
      (1 : Matrix (α₁ × α₂) (α₁ × α₂) F) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [kroneckerMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

/-- Over any field `F`, a matrix `A` of rank `r` admits `U, V` with `U * A * V = 1 : Matrix (Fin r) (Fin r) F`. -/
private theorem exists_left_right_inv_of_rank {α β F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field F] (A : Matrix α β F) :
    ∃ (U : Matrix (Fin A.rank) α F) (V : Matrix β (Fin A.rank) F),
      U * A * V = (1 : Matrix (Fin A.rank) (Fin A.rank) F) := by
  classical
  let R : Submodule F (α → F) := LinearMap.range A.mulVecLin
  have hfin : Module.finrank F R = A.rank := rfl
  let b : Module.Basis (Fin A.rank) F R := Module.finBasisOfFinrankEq F R hfin
  have hpre : ∀ k : Fin A.rank, ∃ v : β → F, A.mulVec v = (b k : α → F) := fun k =>
    (b k).2
  choose v hv using hpre
  let V : Matrix β (Fin A.rank) F := Matrix.of fun j k => v k j
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl R
  let proj : (α → F) →ₗ[F] R := Submodule.projectionOnto R K hK
  let φ : (α → F) →ₗ[F] (Fin A.rank → F) :=
    { toFun := fun x i => b.repr (proj x) i
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let U : Matrix (Fin A.rank) α F := LinearMap.toMatrix' φ
  refine ⟨U, V, ?_⟩
  ext i k
  have hcol : (U * A * V) i k = φ (A.mulVec (v k)) i := by
    rw [Matrix.mul_assoc]
    have hAV : (A * V).col k = A.mulVec (v k) := by
      ext a
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V]
    have hmul : (U * (A * V)) i k = (U.mulVec ((A * V).col k)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hAV, LinearMap.toMatrix'_mulVec]
  rw [hcol, hv k]
  have hproj : proj (b k : α → F) = b k := Submodule.projectionOnto_apply_left hK (b k)
  change (b.repr (proj (b k : α → F))) i = (1 : Matrix (Fin A.rank) (Fin A.rank) F) i k
  rw [hproj, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
  by_cases hik : i = k <;> simp [hik, eq_comm]

/-- **Exact Kronecker Product Rank Equality:** over every field `F`,
`(kroneckerMat A B).rank = A.rank * B.rank`. -/
theorem kroneckerMat_rank_eq {α₁ α₂ β₁ β₂ F : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) :
    (kroneckerMat A B).rank = A.rank * B.rank := by
  refine le_antisymm (kroneckerMat_rank_le A B) ?_
  obtain ⟨U₁, V₁, h1⟩ := exists_left_right_inv_of_rank A
  obtain ⟨U₂, V₂, h2⟩ := exists_left_right_inv_of_rank B
  have hmul : kroneckerMat U₁ U₂ * kroneckerMat A B * kroneckerMat V₁ V₂ =
      (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) F) := by
    rw [kroneckerMat_mul_kroneckerMat, kroneckerMat_mul_kroneckerMat, h1, h2, kroneckerMat_one_one]
  have hr1 : (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) F).rank =
      A.rank * B.rank := by
    rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc A.rank * B.rank
      = (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) F).rank := hr1.symm
    _ = (kroneckerMat U₁ U₂ * kroneckerMat A B * kroneckerMat V₁ V₂).rank := by rw [hmul]
    _ ≤ (kroneckerMat U₁ U₂ * kroneckerMat A B).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (kroneckerMat A B).rank := matrix_rank_mul_le_right _ _

/-- Coefficient of product `A * B` on disjoint variable blocks `V₁, V₂` for exponent tuples
supported in `V₁ ∪ V₂`. -/
private theorem coeff_mul_of_disjoint_dependsOnlyOn {n : Nat} {F : Type} [CommSemiring F]
    {A B : MvPolynomial (Fin n) F} {V₁ V₂ : Finset (Fin n)}
    (hA : DependsOnlyOn A V₁) (hB : DependsOnlyOn B V₂) (hdisj : Disjoint V₁ V₂)
    {ν : Fin n →₀ Nat} (hν : ∀ v, ν v ≠ 0 → v ∈ V₁ ∨ v ∈ V₂) :
    (A * B).coeff ν =
      A.coeff (ν.filter (· ∈ V₁)) * B.coeff (ν.filter (· ∈ V₂)) := by
  classical
  let a₀ := ν.filter (· ∈ V₁)
  let b₀ := ν.filter (· ∈ V₂)
  have hsum : a₀ + b₀ = ν := by
    ext v
    simp only [Finsupp.add_apply, a₀, b₀, Finsupp.filter_apply]
    by_cases hv1 : v ∈ V₁
    · have hv2 : v ∉ V₂ := Finset.disjoint_left.mp hdisj hv1
      simp [hv1, hv2]
    · by_cases hv2 : v ∈ V₂
      · simp [hv1, hv2]
      · have h0 : ν v = 0 := by
          by_contra hnz
          rcases hν v hnz with h | h <;> contradiction
        simp [hv1, hv2, h0]
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (a₀, b₀)]
  · rintro ⟨a, b⟩ hab hne
    have hab_eq : a + b = ν := Finset.mem_antidiagonal.mp hab
    by_cases ha : A.coeff a = 0
    · simp [ha]
    · by_cases hb : B.coeff b = 0
      · simp [hb]
      · exfalso
        have ha_mem : a ∈ A.support := MvPolynomial.mem_support_iff.mpr ha
        have hb_mem : b ∈ B.support := MvPolynomial.mem_support_iff.mpr hb
        have ha_eq : a = a₀ := by
          ext v
          have hcv := DFunLike.congr_fun hab_eq v
          simp only [Finsupp.add_apply] at hcv
          by_cases hv1 : v ∈ V₁
          · have hv2 : v ∉ V₂ := Finset.disjoint_left.mp hdisj hv1
            have hbv : b v = 0 := by
              by_contra hnz
              exact hv2 (hB b hb_mem v hnz)
            simp [a₀, hv1, hbv] at hcv ⊢
            exact hcv
          · have hav : a v = 0 := by
              by_contra hnz
              exact hv1 (hA a ha_mem v hnz)
            simp [a₀, hv1, hav]
        have hb_eq : b = b₀ := by
          ext v
          have hcv := DFunLike.congr_fun hab_eq v
          have hca := DFunLike.congr_fun ha_eq v
          have hcs := DFunLike.congr_fun hsum v
          simp only [Finsupp.add_apply] at hcv hcs
          omega
        exact hne (Prod.ext ha_eq hb_eq)
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot

/-- Variable-disjoint partition equivalence `Y₁.powerset × Y₂.powerset ≃ (Y₁ ∪ Y₂).powerset`. -/
private def disjointPowersetEquiv {α : Type*} [DecidableEq α] (A B : Finset α)
    (hdisj : Disjoint A B) :
    ↥(A.powerset) × ↥(B.powerset) ≃ ↥((A ∪ B).powerset) where
  toFun p := ⟨p.1.1 ∪ p.2.1, Finset.mem_powerset.mpr
    (Finset.union_subset ((Finset.mem_powerset.mp p.1.2).trans Finset.subset_union_left)
      ((Finset.mem_powerset.mp p.2.2).trans Finset.subset_union_right))⟩
  invFun S :=
    (⟨S.1 ∩ A, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
     ⟨S.1 ∩ B, Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
  left_inv p := by
    have h1 : p.1.1 ⊆ A := Finset.mem_powerset.mp p.1.2
    have h2 : p.2.1 ⊆ B := Finset.mem_powerset.mp p.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxA⟩
        · exact hx1
        · exact absurd hxA (Finset.disjoint_right.mp hdisj (h2 hx2))
      · intro hx; exact ⟨Or.inl hx, h1 hx⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxB⟩
        · exact absurd hxB (Finset.disjoint_left.mp hdisj (h1 hx1))
        · exact hx2
      · intro hx; exact ⟨Or.inr hx, h2 hx⟩
  right_inv S := by
    have hS : S.1 ⊆ A ∪ B := Finset.mem_powerset.mp S.2
    apply Subtype.ext
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.mp (hS hx) with hxA | hxB
      · exact Or.inl ⟨hx, hxA⟩
      · exact Or.inr ⟨hx, hxB⟩

/-- **Restricted `polyCoeffEntry` Factorization for Disjoint Blocks:**
if `f` depends only on `Y₁, Z₁` and `g` depends only on `Y₂, Z₂` with `Y₁ ∩ Y₂ = ∅` and
`Z₁ ∩ Z₂ = ∅`, then `polyCoeffEntry (f * g) (P₁ ∪ P₂) (Q₁ ∪ Q₂) = polyCoeffEntry f P₁ Q₁ *
polyCoeffEntry g P₂ Q₂`. -/
theorem polyCoeffEntry_mul_disjoint {F : Type} [CommSemiring F] {mY mZ : Nat}
    {f g : MvPolynomial (Fin (mY + mZ)) F}
    {Y₁ Y₂ : Finset (Fin mY)} {Z₁ Z₂ : Finset (Fin mZ)}
    (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (hf : DependsOnlyOn f (Y₁.image yVar ∪ Z₁.image zVar))
    (hg : DependsOnlyOn g (Y₂.image yVar ∪ Z₂.image zVar))
    {P₁ P₂ : Finset (Fin mY)} {Q₁ Q₂ : Finset (Fin mZ)}
    (hP₁ : P₁ ⊆ Y₁) (hP₂ : P₂ ⊆ Y₂) (hQ₁ : Q₁ ⊆ Z₁) (hQ₂ : Q₂ ⊆ Z₂) :
    polyCoeffEntry (f * g) (P₁ ∪ P₂) (Q₁ ∪ Q₂) =
      polyCoeffEntry f P₁ Q₁ * polyCoeffEntry g P₂ Q₂ := by
  classical
  let V₁ : Finset (Fin (mY + mZ)) := Y₁.image yVar ∪ Z₁.image zVar
  let V₂ : Finset (Fin (mY + mZ)) := Y₂.image yVar ∪ Z₂.image zVar
  have hdisjV : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_union.mp hv1 with h1 | h1 <;> rcases Finset.mem_union.mp hv2 with h2 | h2
    · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, hi₂, hi⟩ := Finset.mem_image.mp h2
      obtain rfl := yVar_injective mY mZ hi
      exact Finset.disjoint_left.mp hY hi₁ hi₂
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, hj⟩ := Finset.mem_image.mp h2
      exact yVar_ne_zVar i₁ j₂ hj.symm
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, hi⟩ := Finset.mem_image.mp h2
      exact yVar_ne_zVar i₂ j₁ hi
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, hj₂, hj⟩ := Finset.mem_image.mp h2
      obtain rfl := zVar_injective mY mZ hj
      exact Finset.disjoint_left.mp hZ hj₁ hj₂
  have hPdisj : Disjoint P₁ P₂ := hY.mono hP₁ hP₂
  have hQdisj : Disjoint Q₁ Q₂ := hZ.mono hQ₁ hQ₂
  have hdep_fg : DependsOnlyOn (polyCoeffEntry f P₁ Q₁ * polyCoeffEntry g P₂ Q₂)
      ((P₁ ∪ P₂).image yVar ∪ (Q₁ ∪ Q₂).image zVar) := by
    have h1 := polyCoeffEntry_dependsOnlyOn f P₁ Q₁
    have h2 := polyCoeffEntry_dependsOnlyOn g P₂ Q₂
    refine dependsOnlyOn_mono ?_ (dependsOnlyOn_mul h1 h2)
    intro v hv
    simp only [Finset.mem_union, Finset.mem_image] at hv ⊢
    rcases hv with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨i, Or.inl hi, rfl⟩
    · exact Or.inr ⟨j, Or.inl hj, rfl⟩
    · exact Or.inl ⟨i, Or.inr hi, rfl⟩
    · exact Or.inr ⟨j, Or.inr hj, rfl⟩
  have hdep1 : DependsOnlyOn (polyCoeffEntry f P₁ Q₁) V₁ :=
    dependsOnlyOn_mono (Finset.union_subset_union (Finset.image_subset_image hP₁)
      (Finset.image_subset_image hQ₁)) (polyCoeffEntry_dependsOnlyOn f P₁ Q₁)
  have hdep2 : DependsOnlyOn (polyCoeffEntry g P₂ Q₂) V₂ :=
    dependsOnlyOn_mono (Finset.union_subset_union (Finset.image_subset_image hP₂)
      (Finset.image_subset_image hQ₂)) (polyCoeffEntry_dependsOnlyOn g P₂ Q₂)
  ext ν
  by_cases hvars :
      (∀ i : Fin mY, i ∉ P₁ ∪ P₂ → ν (yVar i) = 0) ∧
      (∀ j : Fin mZ, j ∉ Q₁ ∪ Q₂ → ν (zVar j) = 0)
  · have hνV : ∀ v, ν v ≠ 0 → v ∈ V₁ ∨ v ∈ V₂ := by
      intro v hv
      rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hi : i ∈ P₁ ∪ P₂ := by
          by_contra hni
          exact hv (hvars.1 i hni)
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hP₁ hi1)))
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hP₂ hi2)))
      · have hj : j ∈ Q₁ ∪ Q₂ := by
          by_contra hnj
          exact hv (hvars.2 j hnj)
        rcases Finset.mem_union.mp hj with hj1 | hj2
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ₁ hj1)))
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ₂ hj2)))
    have hpq_mem₁ : ∀ v, pqExp P₁ Q₁ v ≠ 0 → v ∈ V₁ := by
      intro v hv
      rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [pqExp_yVar] at hv
        split_ifs at hv with hi
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hP₁ hi))
        · contradiction
      · simp only [pqExp_zVar] at hv
        split_ifs at hv with hj
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ₁ hj))
        · contradiction
    have hpq_mem₂ : ∀ v, pqExp P₂ Q₂ v ≠ 0 → v ∈ V₂ := by
      intro v hv
      rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [pqExp_yVar] at hv
        split_ifs at hv with hi
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hP₂ hi))
        · contradiction
      · simp only [pqExp_zVar] at hv
        split_ifs at hv with hj
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ₂ hj))
        · contradiction
    have hν_pq : ∀ v, (ν + pqExp (P₁ ∪ P₂) (Q₁ ∪ Q₂)) v ≠ 0 → v ∈ V₁ ∨ v ∈ V₂ := by
      intro v hv
      rw [Finsupp.add_apply, pqExp_union hPdisj hQdisj, Finsupp.add_apply] at hv
      by_cases h1 : ν v ≠ 0
      · exact hνV v h1
      · by_cases h2 : pqExp P₁ Q₁ v ≠ 0
        · exact Or.inl (hpq_mem₁ v h2)
        · have h3 : pqExp P₂ Q₂ v ≠ 0 := by omega
          exact Or.inr (hpq_mem₂ v h3)
    have hfilt₁ : (ν + pqExp (P₁ ∪ P₂) (Q₁ ∪ Q₂)).filter (· ∈ V₁) =
        ν.filter (· ∈ V₁) + pqExp P₁ Q₁ := by
      ext v
      simp only [Finsupp.filter_apply, Finsupp.add_apply, pqExp_union hPdisj hQdisj]
      by_cases hv1 : v ∈ V₁
      · have hv2 : v ∉ V₂ := Finset.disjoint_left.mp hdisjV hv1
        have hp2 : pqExp P₂ Q₂ v = 0 := by
          by_contra hnz
          exact hv2 (hpq_mem₂ v hnz)
        simp [hv1, hp2]
      · have hp1 : pqExp P₁ Q₁ v = 0 := by
          by_contra hnz
          exact hv1 (hpq_mem₁ v hnz)
        simp [hv1, hp1]
    have hfilt₂ : (ν + pqExp (P₁ ∪ P₂) (Q₁ ∪ Q₂)).filter (· ∈ V₂) =
        ν.filter (· ∈ V₂) + pqExp P₂ Q₂ := by
      ext v
      simp only [Finsupp.filter_apply, Finsupp.add_apply, pqExp_union hPdisj hQdisj]
      by_cases hv2 : v ∈ V₂
      · have hv1 : v ∉ V₁ := Finset.disjoint_right.mp hdisjV hv2
        have hp1 : pqExp P₁ Q₁ v = 0 := by
          by_contra hnz
          exact hv1 (hpq_mem₁ v hnz)
        simp [hv2, hp1]
      · have hp2 : pqExp P₂ Q₂ v = 0 := by
          by_contra hnz
          exact hv2 (hpq_mem₂ v hnz)
        simp [hv2, hp2]
    have hvars₁ :
        (∀ i : Fin mY, i ∉ P₁ → (ν.filter (· ∈ V₁)) (yVar i) = 0) ∧
        (∀ j : Fin mZ, j ∉ Q₁ → (ν.filter (· ∈ V₁)) (zVar j) = 0) := by
      constructor
      · intro i hi1
        rw [Finsupp.filter_apply]
        split_ifs with hv1
        · by_cases hi2 : i ∈ P₂
          · exfalso
            have hy1 : yVar i ∈ V₁ := hv1
            have hy2 : yVar i ∈ V₂ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hP₂ hi2))
            exact Finset.disjoint_left.mp hdisjV hy1 hy2
          · exact hvars.1 i (Finset.notMem_union.mpr ⟨hi1, hi2⟩)
        · rfl
      · intro j hj1
        rw [Finsupp.filter_apply]
        split_ifs with hv1
        · by_cases hj2 : j ∈ Q₂
          · exfalso
            have hz1 : zVar j ∈ V₁ := hv1
            have hz2 : zVar j ∈ V₂ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ₂ hj2))
            exact Finset.disjoint_left.mp hdisjV hz1 hz2
          · exact hvars.2 j (Finset.notMem_union.mpr ⟨hj1, hj2⟩)
        · rfl
    have hvars₂ :
        (∀ i : Fin mY, i ∉ P₂ → (ν.filter (· ∈ V₂)) (yVar i) = 0) ∧
        (∀ j : Fin mZ, j ∉ Q₂ → (ν.filter (· ∈ V₂)) (zVar j) = 0) := by
      constructor
      · intro i hi2
        rw [Finsupp.filter_apply]
        split_ifs with hv2
        · by_cases hi1 : i ∈ P₁
          · exfalso
            have hy1 : yVar i ∈ V₁ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hP₁ hi1))
            exact Finset.disjoint_left.mp hdisjV hy1 hv2
          · exact hvars.1 i (Finset.notMem_union.mpr ⟨hi1, hi2⟩)
        · rfl
      · intro j hj2
        rw [Finsupp.filter_apply]
        split_ifs with hv2
        · by_cases hj1 : j ∈ Q₁
          · exfalso
            have hz1 : zVar j ∈ V₁ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ₁ hj1))
            exact Finset.disjoint_left.mp hdisjV hz1 hv2
          · exact hvars.2 j (Finset.notMem_union.mpr ⟨hj1, hj2⟩)
        · rfl
    rw [coeff_polyCoeffEntry, ite_eq_left hvars]
    rw [coeff_mul_of_disjoint_dependsOnlyOn hf hg hdisjV hν_pq, hfilt₁, hfilt₂]
    rw [coeff_mul_of_disjoint_dependsOnlyOn hdep1 hdep2 hdisjV hνV]
    rw [coeff_polyCoeffEntry, ite_eq_left hvars₁, coeff_polyCoeffEntry, ite_eq_left hvars₂]
  · rw [coeff_polyCoeffEntry, ite_eq_right hvars]
    symm
    by_contra hnz
    apply hvars
    have hmem : ν ∈ (polyCoeffEntry f P₁ Q₁ * polyCoeffEntry g P₂ Q₂).support :=
      MvPolynomial.mem_support_iff.mpr hnz
    constructor
    · intro i hi
      by_contra hvi
      rcases Finset.mem_union.mp (hdep_fg ν hmem (yVar i) hvi) with h1 | h2
      · exact hi (((yVar_injective mY mZ).mem_finset_image).mp h1)
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        exact yVar_ne_zVar i j hj.symm
    · intro j hj
      by_contra hvj
      rcases Finset.mem_union.mp (hdep_fg ν hmem (zVar j) hvj) with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        exact yVar_ne_zVar i j hi
      · exact hj (((zVar_injective mY mZ).mem_finset_image).mp h2)

/-- Restricting a matrix supported inside `R ×ˢ C` to `↥R × ↥C` preserves rank exactly. -/
private theorem rank_submatrix_of_support {α β F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field F]
    (A : Matrix α β F) (R : Finset α) (C : Finset β)
    (hsupp : ∀ i j, A i j ≠ 0 → i ∈ R ∧ j ∈ C) :
    (A.submatrix (Subtype.val : ↥R → α) (Subtype.val : ↥C → β)).rank = A.rank := by
  classical
  refine le_antisymm (Matrix.rank_submatrix_le A Subtype.val Subtype.val) ?_
  let EL : Matrix α ↥R F := Matrix.of fun i i' => if i = i'.1 then 1 else 0
  let ER : Matrix ↥C β F := Matrix.of fun j' j => if j'.1 = j then 1 else 0
  have hfac : A = EL * A.submatrix Subtype.val Subtype.val * ER := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, EL, ER, Matrix.of_apply]
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ C
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro x _ hne
            have hx : i ≠ x.1 := fun h => hne (Subtype.ext h.symm)
            simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hne
          have hy : y.1 ≠ j := fun h => hne (Subtype.ext h)
          simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : A i j = 0 := by by_contra hnz; exact hj (hsupp i j hnz).2
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        have hy : y.1 ≠ j := fun h => hj (h ▸ y.2)
        simp [hy]
    · have h0 : A i j = 0 := by by_contra hnz; exact hi (hsupp i j hnz).1
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      have hin : (∑ x : ↥R, (if i = x.1 then (1 : F) else 0) * A x.1 y.1) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hx : i ≠ x.1 := fun h => hi (h ▸ x.2)
        simp [hx]
      rw [hin, zero_mul]
  conv_lhs => rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (matrix_rank_mul_le_right _ _)

/-- Exact rank factorization of `substMatrix S (f * g)` on disjoint variable blocks. -/
theorem substMatrix_mul_disjoint_rank {F : Type} [Field F] {mY mZ : Nat}
    {f g : MvPolynomial (Fin (mY + mZ)) F}
    {Y₁ Y₂ : Finset (Fin mY)} {Z₁ Z₂ : Finset (Fin mZ)}
    (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (hf : DependsOnlyOn f (Y₁.image yVar ∪ Z₁.image zVar))
    (hg : DependsOnlyOn g (Y₂.image yVar ∪ Z₂.image zVar))
    (S : Fin (mY + mZ) → F) :
    (substMatrix S (f * g)).rank = (substMatrix S f).rank * (substMatrix S g).rank := by
  classical
  have hfg_dep : DependsOnlyOn (f * g) ((Y₁ ∪ Y₂).image yVar ∪ (Z₁ ∪ Z₂).image zVar) := by
    refine dependsOnlyOn_mono ?_ (dependsOnlyOn_mul hf hg)
    intro v hv
    simp only [Finset.mem_union, Finset.mem_image] at hv ⊢
    rcases hv with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨i, Or.inl hi, rfl⟩
    · exact Or.inr ⟨j, Or.inl hj, rfl⟩
    · exact Or.inl ⟨i, Or.inr hi, rfl⟩
    · exact Or.inr ⟨j, Or.inr hj, rfl⟩
  have hsupp_fg : ∀ P Q, substMatrix S (f * g) P Q ≠ 0 →
      P ∈ (Y₁ ∪ Y₂).powerset ∧ Q ∈ (Z₁ ∪ Z₂).powerset := by
    intro P Q hne
    by_contra hbad
    have hnot : ¬ (P ⊆ Y₁ ∪ Y₂ ∧ Q ⊆ Z₁ ∪ Z₂) := fun ⟨hp, hq⟩ =>
      hbad ⟨Finset.mem_powerset.mpr hp, Finset.mem_powerset.mpr hq⟩
    simp [substMatrix, polyCoeffEntry_eq_zero_of_not_subset hfg_dep hnot] at hne
  have hsupp_f : ∀ P Q, substMatrix S f P Q ≠ 0 → P ∈ Y₁.powerset ∧ Q ∈ Z₁.powerset := by
    intro P Q hne
    by_contra hbad
    have hnot : ¬ (P ⊆ Y₁ ∧ Q ⊆ Z₁) := fun ⟨hp, hq⟩ =>
      hbad ⟨Finset.mem_powerset.mpr hp, Finset.mem_powerset.mpr hq⟩
    simp [substMatrix, polyCoeffEntry_eq_zero_of_not_subset hf hnot] at hne
  have hsupp_g : ∀ P Q, substMatrix S g P Q ≠ 0 → P ∈ Y₂.powerset ∧ Q ∈ Z₂.powerset := by
    intro P Q hne
    by_contra hbad
    have hnot : ¬ (P ⊆ Y₂ ∧ Q ⊆ Z₂) := fun ⟨hp, hq⟩ =>
      hbad ⟨Finset.mem_powerset.mpr hp, Finset.mem_powerset.mpr hq⟩
    simp [substMatrix, polyCoeffEntry_eq_zero_of_not_subset hg hnot] at hne
  let sub_fg := (substMatrix S (f * g)).submatrix
    (Subtype.val : ↥((Y₁ ∪ Y₂).powerset) → _) (Subtype.val : ↥((Z₁ ∪ Z₂).powerset) → _)
  let sub_f := (substMatrix S f).submatrix
    (Subtype.val : ↥(Y₁.powerset) → _) (Subtype.val : ↥(Z₁.powerset) → _)
  let sub_g := (substMatrix S g).submatrix
    (Subtype.val : ↥(Y₂.powerset) → _) (Subtype.val : ↥(Z₂.powerset) → _)
  let eY := disjointPowersetEquiv Y₁ Y₂ hY
  let eZ := disjointPowersetEquiv Z₁ Z₂ hZ
  have hkron : sub_fg.submatrix eY eZ = kroneckerMat sub_f sub_g := by
    ext ⟨P₁, P₂⟩ ⟨Q₁, Q₂⟩
    simp only [sub_fg, sub_f, sub_g, Matrix.submatrix_apply, kroneckerMat, Matrix.of_apply,
      substMatrix, eY, eZ, disjointPowersetEquiv, Equiv.coe_fn_mk]
    have hP₁ : P₁.1 ⊆ Y₁ := Finset.mem_powerset.mp P₁.2
    have hP₂ : P₂.1 ⊆ Y₂ := Finset.mem_powerset.mp P₂.2
    have hQ₁ : Q₁.1 ⊆ Z₁ := Finset.mem_powerset.mp Q₁.2
    have hQ₂ : Q₂.1 ⊆ Z₂ := Finset.mem_powerset.mp Q₂.2
    rw [polyCoeffEntry_mul_disjoint hY hZ hf hg hP₁ hP₂ hQ₁ hQ₂, map_mul]
  rw [← rank_submatrix_of_support (substMatrix S (f * g)) _ _ hsupp_fg,
    ← rank_submatrix_of_support (substMatrix S f) _ _ hsupp_f,
    ← rank_submatrix_of_support (substMatrix S g) _ _ hsupp_g,
    ← matrix_rank_submatrix_equiv sub_fg eY eZ, hkron, kroneckerMat_rank_eq]

private theorem eval_eq_of_dependsOnlyOn {F : Type} [CommSemiring F] {N : Nat}
    {p : MvPolynomial (Fin N) F} {V : Finset (Fin N)} (hp : DependsOnlyOn p V)
    {S₁ S₂ : Fin N → F} (hS : ∀ v ∈ V, S₁ v = S₂ v) :
    MvPolynomial.eval S₁ p = MvPolynomial.eval S₂ p := by
  classical
  rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [hS v (hp μ hμ v (Finsupp.mem_support_iff.mp hv))]

/-- **Proposition 3.4 (`KMS13`):** Exact multiplicativity of `maxRank` over disjoint variable sets
`Y₁ ∩ Y₂ = ∅` and `Z₁ ∩ Z₂ = ∅`. -/
theorem maxRank_mul_disjoint {F : Type} [Field F] {mY mZ : Nat}
    {f g : MvPolynomial (Fin (mY + mZ)) F}
    {Y₁ Y₂ : Finset (Fin mY)} {Z₁ Z₂ : Finset (Fin mZ)}
    (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (hf : DependsOnlyOn f (Y₁.image yVar ∪ Z₁.image zVar))
    (hg : DependsOnlyOn g (Y₂.image yVar ∪ Z₂.image zVar)) :
    maxRank (f * g) = maxRank f * maxRank g := by
  refine le_antisymm ?_ ?_
  · rw [maxRank_le_iff]
    intro S
    rw [substMatrix_mul_disjoint_rank hY hZ hf hg S]
    exact Nat.mul_le_mul (rank_substMatrix_le_maxRank S f) (rank_substMatrix_le_maxRank S g)
  · obtain ⟨S₁, hS₁⟩ := exists_subst_rank_eq_maxRank f
    obtain ⟨S₂, hS₂⟩ := exists_subst_rank_eq_maxRank g
    let V₁ : Finset (Fin (mY + mZ)) := Y₁.image yVar ∪ Z₁.image zVar
    let V₂ : Finset (Fin (mY + mZ)) := Y₂.image yVar ∪ Z₂.image zVar
    have hdisjV : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_union.mp hv1 with h1 | h1 <;> rcases Finset.mem_union.mp hv2 with h2 | h2
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, hi⟩ := Finset.mem_image.mp h2
        obtain rfl := yVar_injective mY mZ hi
        exact Finset.disjoint_left.mp hY hi₁ hi₂
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, hj⟩ := Finset.mem_image.mp h2
        exact yVar_ne_zVar i₁ j₂ hj.symm
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, _, hi⟩ := Finset.mem_image.mp h2
        exact yVar_ne_zVar i₂ j₁ hi
      · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, hj₂, hj⟩ := Finset.mem_image.mp h2
        obtain rfl := zVar_injective mY mZ hj
        exact Finset.disjoint_left.mp hZ hj₁ hj₂
    let S : Fin (mY + mZ) → F := fun v => if v ∈ V₁ then S₁ v else S₂ v
    have hmat1 : substMatrix S f = substMatrix S₁ f := by
      ext P Q
      simp only [substMatrix, Matrix.of_apply]
      by_cases hPQ : P ⊆ Y₁ ∧ Q ⊆ Z₁
      · refine eval_eq_of_dependsOnlyOn (polyCoeffEntry_dependsOnlyOn f P Q) fun v hv => ?_
        have hvV1 : v ∈ V₁ := Finset.union_subset_union (Finset.image_subset_image hPQ.1)
          (Finset.image_subset_image hPQ.2) hv
        simp [S, hvV1]
      · simp [polyCoeffEntry_eq_zero_of_not_subset hf hPQ]
    have hmat2 : substMatrix S g = substMatrix S₂ g := by
      ext P Q
      simp only [substMatrix, Matrix.of_apply]
      by_cases hPQ : P ⊆ Y₂ ∧ Q ⊆ Z₂
      · refine eval_eq_of_dependsOnlyOn (polyCoeffEntry_dependsOnlyOn g P Q) fun v hv => ?_
        have hvV2 : v ∈ V₂ := Finset.union_subset_union (Finset.image_subset_image hPQ.1)
          (Finset.image_subset_image hPQ.2) hv
        have hv1 : v ∉ V₁ := Finset.disjoint_right.mp hdisjV hvV2
        simp [S, hv1]
      · simp [polyCoeffEntry_eq_zero_of_not_subset hg hPQ]
    refine le_maxRank_of_subst S (f * g) ?_
    rw [substMatrix_mul_disjoint_rank hY hZ hf hg S, hmat1, hmat2, hS₁, hS₂]

end Props32to34

/-! ## Section 5: `Proposition 3.5` (With `p/y^{S'}` Fix) and `Corollaries 3.6–3.8` -/

section Prop35AndCors

/-- Exact single-variable `Y`-multiplication entry identity:
`M_{y_i f}(P, Q) = if i ∈ P then y_i M_f(P, Q) + M_f(P \ {i}, Q) else 0`. -/
theorem polyCoeffEntry_X_yVar_mul {F : Type} [CommSemiring F] {mY mZ : Nat}
    (i : Fin mY) (f : MvPolynomial (Fin (mY + mZ)) F)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (MvPolynomial.X (yVar i) * f) P Q =
      if i ∈ P then
        MvPolynomial.X (yVar i) * polyCoeffEntry f P Q + polyCoeffEntry f (P.erase i) Q
      else 0 := by
  classical
  let eY : Fin (mY + mZ) →₀ Nat := Finsupp.single (yVar (mZ := mZ) i) 1
  ext ν
  by_cases hiP : i ∈ P
  · rw [ite_eq_left hiP, coeff_polyCoeffEntry, mv_coeff_add]
    by_cases hvars :
        (∀ i' : Fin mY, i' ∉ P → ν (yVar i') = 0) ∧ (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0)
    · rw [ite_eq_left hvars, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      have hy_le : eY ≤ ν + pqExp P Q := by
        intro v
        by_cases hv : v = yVar i
        · subst hv; simp [eY, hiP]
        · dsimp only [eY]; rw [Finsupp.single_eq_of_ne hv]; exact Nat.zero_le _
      rw [MvPolynomial.coeff_monomial_mul']
      simp only [eY] at hy_le
      simp only [hy_le, ↓reduceIte, one_mul]
      by_cases hνi : ν (yVar i) = 0
      · have hnot1 : ¬ eY ≤ ν := by
          intro hle
          have h := hle (yVar i)
          simp only [eY, Finsupp.single_eq_same] at h
          omega
        simp only [eY] at hnot1
        rw [ite_eq_right hnot1, zero_add]
        have hvars_er :
            (∀ i' : Fin mY, i' ∉ P.erase i → ν (yVar i') = 0) ∧
            (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0) := by
          refine ⟨fun i' hi' => ?_, hvars.2⟩
          by_cases heq : i' = i
          · subst heq; exact hνi
          · exact hvars.1 i' (fun hp => hi' (Finset.mem_erase.mpr ⟨heq, hp⟩))
        rw [coeff_polyCoeffEntry, ite_eq_left hvars_er]
        have hexp : ν + pqExp P Q - Finsupp.single (yVar i) 1 = ν + pqExp (P.erase i) Q := by
          ext v
          rcases eq_yVar_or_zVar v with ⟨i', rfl⟩ | ⟨j, rfl⟩
          · by_cases heq : i' = i
            · subst heq
              simp [hiP]
            · simp [Finsupp.single_eq_of_ne fun h => heq (yVar_injective mY mZ h),
                Finset.mem_erase, heq]
          · simp [Finsupp.single_eq_of_ne (yVar_ne_zVar i j).symm]
        rw [hexp]
      · have h1le : eY ≤ ν := by
          intro v
          by_cases hv : v = yVar i
          · subst hv; simp only [eY, Finsupp.single_eq_same]; omega
          · dsimp only [eY]; rw [Finsupp.single_eq_of_ne hv]; exact Nat.zero_le _
        simp only [eY] at h1le
        rw [ite_eq_left h1le]
        have hnot_er : ¬ ((∀ i' : Fin mY, i' ∉ P.erase i → ν (yVar i') = 0) ∧
            (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0)) := by
          rintro ⟨h1, _⟩
          exact hνi (h1 i (Finset.notMem_erase i P))
        rw [coeff_polyCoeffEntry (f := f) (P := P.erase i), ite_eq_right hnot_er, add_zero]
        have hvars_sub :
            (∀ i' : Fin mY, i' ∉ P → (ν - eY) (yVar i') = 0) ∧
            (∀ j : Fin mZ, j ∉ Q → (ν - eY) (zVar j) = 0) := by
          refine ⟨fun i' hi' => ?_, fun j hj => ?_⟩
          · have hv0 := hvars.1 i' hi'
            simp [eY, hv0]
          · have hv0 := hvars.2 j hj
            simp [eY, hv0]
        rw [coeff_polyCoeffEntry (f := f) (P := P), ite_eq_left hvars_sub]
        have hexp : ν + pqExp P Q - eY = (ν - eY) + pqExp P Q := by
          ext v
          by_cases hv : v = yVar i
          · subst hv
            simp only [eY, Finsupp.tsub_apply, Finsupp.add_apply, pqExp_yVar, hiP,
              ↓reduceIte, Finsupp.single_eq_same]
            omega
          · simp [eY, Finsupp.single_eq_of_ne hv]
        simpa [eY] using congrArg f.coeff hexp
    · rw [ite_eq_right hvars]
      have hbad1 : ¬ ((∀ i' : Fin mY, i' ∉ P → (ν - eY) (yVar i') = 0) ∧
          (∀ j : Fin mZ, j ∉ Q → (ν - eY) (zVar j) = 0)) ∨
          ¬ eY ≤ ν := by
        by_cases hle : eY ≤ ν
        · refine Or.inl ?_
          rintro ⟨h1, h2⟩
          apply hvars
          refine ⟨fun i' hi' => ?_, fun j hj => ?_⟩
          · have h1i := h1 i' hi'
            have hne : i' ≠ i := fun h => hi' (h ▸ hiP)
            have hneq : yVar (mZ := mZ) i' ≠ yVar i := fun h => hne (yVar_injective mY mZ h)
            have h0 : eY (yVar i') = 0 := Finsupp.single_eq_of_ne hneq
            simp only [Finsupp.tsub_apply, h0, Nat.sub_zero] at h1i
            exact h1i
          · have h2j := h2 j hj
            have h0 : eY (zVar j) = 0 := Finsupp.single_eq_of_ne (yVar_ne_zVar i j).symm
            simp only [Finsupp.tsub_apply, h0, Nat.sub_zero] at h2j
            exact h2j
        · exact Or.inr hle
      have hbad2 : ¬ ((∀ i' : Fin mY, i' ∉ P.erase i → ν (yVar i') = 0) ∧
          (∀ j : Fin mZ, j ∉ Q → ν (zVar j) = 0)) := by
        rintro ⟨h1, h2⟩
        apply hvars
        exact ⟨fun i' hi' => h1 i' (fun hm => hi' (Finset.erase_subset i P hm)), h2⟩
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      have ht1 : (if eY ≤ ν then
          1 * (polyCoeffEntry f P Q).coeff (ν - eY) else 0) = 0 := by
        rcases hbad1 with hnot | hnot
        · split_ifs
          · rw [one_mul, coeff_polyCoeffEntry, ite_eq_right hnot]
          · rfl
        · rw [ite_eq_right hnot]
      have ht2 : (polyCoeffEntry f (P.erase i) Q).coeff ν = 0 := by
        rw [coeff_polyCoeffEntry, ite_eq_right hbad2]
      simp only [eY] at ht1
      rw [ht1, ht2, add_zero]
  · rw [ite_eq_right hiP, coeff_polyCoeffEntry, mv_coeff_zero]
    split_ifs with hvars
    · rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', ite_eq_right]
      intro hle
      have hi0 := hle (yVar i)
      simp only [Finsupp.single_eq_same, Finsupp.add_apply, pqExp_yVar, hiP, ↓reduceIte,
        Nat.add_zero] at hi0
      have hv0 := hvars.1 i hiP
      omega
    · rfl

/-- Exact single-variable `Z`-multiplication entry identity:
`M_{z_j f}(P, Q) = if j ∈ Q then z_j M_f(P, Q) + M_f(P, Q \ {j}) else 0`. -/
theorem polyCoeffEntry_X_zVar_mul {F : Type} [CommSemiring F] {mY mZ : Nat}
    (j : Fin mZ) (f : MvPolynomial (Fin (mY + mZ)) F)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (MvPolynomial.X (zVar j) * f) P Q =
      if j ∈ Q then
        MvPolynomial.X (zVar j) * polyCoeffEntry f P Q + polyCoeffEntry f P (Q.erase j)
      else 0 := by
  classical
  let eZ : Fin (mY + mZ) →₀ Nat := Finsupp.single (zVar (mY := mY) j) 1
  ext ν
  by_cases hjQ : j ∈ Q
  · rw [ite_eq_left hjQ, coeff_polyCoeffEntry, mv_coeff_add]
    by_cases hvars :
        (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧ (∀ j' : Fin mZ, j' ∉ Q → ν (zVar j') = 0)
    · rw [ite_eq_left hvars, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      have hz_le : eZ ≤ ν + pqExp P Q := by
        intro v
        by_cases hv : v = zVar j
        · subst hv; simp [eZ, hjQ]
        · dsimp only [eZ]; rw [Finsupp.single_eq_of_ne hv]; exact Nat.zero_le _
      rw [MvPolynomial.coeff_monomial_mul']
      simp only [eZ] at hz_le
      simp only [hz_le, ↓reduceIte, one_mul]
      by_cases hνj : ν (zVar j) = 0
      · have hnot1 : ¬ eZ ≤ ν := by
          intro hle
          have h := hle (zVar j)
          simp only [eZ, Finsupp.single_eq_same] at h
          omega
        simp only [eZ] at hnot1
        rw [ite_eq_right hnot1, zero_add]
        have hvars_er :
            (∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧
            (∀ j' : Fin mZ, j' ∉ Q.erase j → ν (zVar j') = 0) := by
          refine ⟨hvars.1, fun j' hj' => ?_⟩
          by_cases heq : j' = j
          · subst heq; exact hνj
          · exact hvars.2 j' (fun hq => hj' (Finset.mem_erase.mpr ⟨heq, hq⟩))
        rw [coeff_polyCoeffEntry, ite_eq_left hvars_er]
        have hexp : ν + pqExp P Q - Finsupp.single (zVar j) 1 = ν + pqExp P (Q.erase j) := by
          ext v
          rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j', rfl⟩
          · simp [Finsupp.single_eq_of_ne (yVar_ne_zVar i j)]
          · by_cases heq : j' = j
            · subst heq; simp [hjQ]
            · simp [Finsupp.single_eq_of_ne fun h => heq (zVar_injective mY mZ h),
                Finset.mem_erase, heq]
        rw [hexp]
      · have h1le : eZ ≤ ν := by
          intro v
          by_cases hv : v = zVar j
          · subst hv; simp only [eZ, Finsupp.single_eq_same]; omega
          · dsimp only [eZ]; rw [Finsupp.single_eq_of_ne hv]; exact Nat.zero_le _
        simp only [eZ] at h1le
        rw [ite_eq_left h1le]
        have hnot_er : ¬ ((∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧
            (∀ j' : Fin mZ, j' ∉ Q.erase j → ν (zVar j') = 0)) := by
          rintro ⟨_, h2⟩
          exact hνj (h2 j (Finset.notMem_erase j Q))
        rw [coeff_polyCoeffEntry (f := f) (Q := Q.erase j), ite_eq_right hnot_er, add_zero]
        have hvars_sub :
            (∀ i : Fin mY, i ∉ P → (ν - eZ) (yVar i) = 0) ∧
            (∀ j' : Fin mZ, j' ∉ Q → (ν - eZ) (zVar j') = 0) := by
          refine ⟨fun i hi => ?_, fun j' hj' => ?_⟩
          · have hv0 := hvars.1 i hi; simp [eZ, hv0]
          · have hv0 := hvars.2 j' hj'; simp [eZ, hv0]
        rw [coeff_polyCoeffEntry (f := f) (Q := Q), ite_eq_left hvars_sub]
        have hexp : ν + pqExp P Q - eZ = (ν - eZ) + pqExp P Q := by
          ext v
          by_cases hv : v = zVar j
          · subst hv
            simp only [eZ, Finsupp.tsub_apply, Finsupp.add_apply, pqExp_zVar, hjQ,
              ↓reduceIte, Finsupp.single_eq_same]
            omega
          · simp [eZ, Finsupp.single_eq_of_ne hv]
        simpa [eZ] using congrArg f.coeff hexp
    · rw [ite_eq_right hvars]
      have hbad1 : ¬ ((∀ i : Fin mY, i ∉ P → (ν - eZ) (yVar i) = 0) ∧
          (∀ j' : Fin mZ, j' ∉ Q → (ν - eZ) (zVar j') = 0)) ∨
          ¬ eZ ≤ ν := by
        by_cases hle : eZ ≤ ν
        · refine Or.inl ?_
          rintro ⟨h1, h2⟩
          apply hvars
          refine ⟨fun i hi => ?_, fun j' hj' => ?_⟩
          · have h1i := h1 i hi
            have h0 : eZ (yVar i) = 0 := Finsupp.single_eq_of_ne (yVar_ne_zVar i j)
            simp only [Finsupp.tsub_apply, h0, Nat.sub_zero] at h1i
            exact h1i
          · have h2j := h2 j' hj'
            have hne : j' ≠ j := fun h => hj' (h ▸ hjQ)
            have hneq : zVar (mY := mY) j' ≠ zVar j := fun h => hne (zVar_injective mY mZ h)
            have h0 : eZ (zVar j') = 0 := Finsupp.single_eq_of_ne hneq
            simp only [Finsupp.tsub_apply, h0, Nat.sub_zero] at h2j
            exact h2j
        · exact Or.inr hle
      have hbad2 : ¬ ((∀ i : Fin mY, i ∉ P → ν (yVar i) = 0) ∧
          (∀ j' : Fin mZ, j' ∉ Q.erase j → ν (zVar j') = 0)) := by
        rintro ⟨h1, h2⟩
        apply hvars
        exact ⟨h1, fun j' hj' => h2 j' (fun hm => hj' (Finset.erase_subset j Q hm))⟩
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      have ht1 : (if eZ ≤ ν then
          1 * (polyCoeffEntry f P Q).coeff (ν - eZ) else 0) = 0 := by
        rcases hbad1 with hnot | hnot
        · split_ifs
          · rw [one_mul, coeff_polyCoeffEntry, ite_eq_right hnot]
          · rfl
        · rw [ite_eq_right hnot]
      have ht2 : (polyCoeffEntry f P (Q.erase j)).coeff ν = 0 := by
        rw [coeff_polyCoeffEntry, ite_eq_right hbad2]
      simp only [eZ] at ht1
      rw [ht1, ht2, add_zero]
  · rw [ite_eq_right hjQ, coeff_polyCoeffEntry, mv_coeff_zero]
    split_ifs with hvars
    · rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', ite_eq_right]
      intro hle
      have hj0 := hle (zVar j)
      simp only [Finsupp.single_eq_same, Finsupp.add_apply, pqExp_zVar, hjQ, ↓reduceIte,
        Nat.add_zero] at hj0
      have hv0 := hvars.2 j hjQ
      omega
    · rfl

/-- **Corrected `Proposition 3.5` Subset Formula (`p / y^{S'}`):**
For `S ⊆ P`, `polyCoeffEntry (y^S * f) P Q = ∑ S' ∈ S.powerset, y^{S \ S'} * M_f(P \ S', Q)`,
and for `¬ (S ⊆ P)`, `polyCoeffEntry (y^S * f) P Q = 0`. -/
theorem polyCoeffEntry_yPoly_mul {F : Type} [CommSemiring F] {mY mZ : Nat}
    (S : Finset (Fin mY)) (f : MvPolynomial (Fin (mY + mZ)) F)
    (P : Finset (Fin mY)) (Q : Finset (Fin mZ)) :
    polyCoeffEntry (yPoly F S * f) P Q =
      if S ⊆ P then ∑ S' ∈ S.powerset, yPoly F (S \ S') * polyCoeffEntry f (P \ S') Q
      else 0 := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
      simp [yPoly_empty]
  | insert i S hi ih =>
      have hmul : yPoly F (mZ := mZ) (insert i S) * f =
          MvPolynomial.X (yVar i) * (yPoly F S * f) := by
        have hdisj : Disjoint ({i} : Finset (Fin mY)) S := Finset.disjoint_singleton_left.mpr hi
        rw [← Finset.singleton_union, ← yPoly_mul_of_disjoint F hdisj, mul_assoc]
        congr 1
        rw [yPoly_eq_prod, Finset.prod_singleton]
      rw [hmul, polyCoeffEntry_X_yVar_mul]
      by_cases hiS : insert i S ⊆ P
      · rw [ite_eq_left hiS]
        have hiP : i ∈ P := hiS (Finset.mem_insert_self i S)
        have hSP : S ⊆ P := (Finset.subset_insert i S).trans hiS
        have hSEr : S ⊆ P.erase i := fun k hk =>
          Finset.mem_erase.mpr ⟨fun heq => hi (heq ▸ hk), hSP hk⟩
        rw [ite_eq_left hiP, ih P, ih (P.erase i), ite_eq_left hSP, ite_eq_left hSEr]
        rw [Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun S' hS' => ?_
            have hiS' : i ∉ S' := fun h => hi (Finset.mem_powerset.mp hS' h)
            have hdiff : insert i S \ S' = insert i (S \ S') := by
              ext k
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              by_cases hki : k = i <;> simp [hki, hiS']
            have hdisj : Disjoint ({i} : Finset (Fin mY)) (S \ S') :=
              Finset.disjoint_singleton_left.mpr (fun h => hi (Finset.mem_sdiff.mp h).1)
            rw [hdiff, ← Finset.singleton_union, ← yPoly_mul_of_disjoint F hdisj]
            conv_rhs => arg 1; arg 1; rw [yPoly_eq_prod, Finset.prod_singleton]
            rw [mul_assoc]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun S' hS' => ?_
              have hiS' : i ∉ S' := fun h => hi (Finset.mem_powerset.mp hS' h)
              have hdiff : insert i S \ insert i S' = S \ S' := by
                ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hk, hnot⟩
                  · exact absurd (Or.inl rfl) hnot
                  · exact ⟨hk, fun h => hnot (Or.inr h)⟩
                · rintro ⟨hk, hnot⟩
                  exact ⟨Or.inr hk, fun h => h.elim (fun h1 => hi (h1 ▸ hk)) hnot⟩
              have hPdiff : P.erase i \ S' = P \ insert i S' := by
                ext k; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
              rw [hdiff, hPdiff]
            · intro a ha b hb hab
              have ha' : i ∉ a := fun h => hi (Finset.mem_powerset.mp ha h)
              have hb' : i ∉ b := fun h => hi (Finset.mem_powerset.mp hb h)
              ext k
              have hk := Finset.ext_iff.mp hab k
              simp only [Finset.mem_insert] at hk
              constructor
              · intro hka
                rcases hk.mp (Or.inr hka) with rfl | hkb
                · exact absurd hka ha'
                · exact hkb
              · intro hkb
                rcases hk.mpr (Or.inr hkb) with rfl | hka
                · exact absurd hkb hb'
                · exact hka
        · rw [Finset.disjoint_left]
          intro S' hS' himg
          have hiS' : i ∉ S' := fun h => hi (Finset.mem_powerset.mp hS' h)
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp himg
          exact hiS' (Finset.mem_insert_self i T)
      · rw [ite_eq_right hiS]
        by_cases hiP : i ∈ P
        · rw [ite_eq_left hiP]
          have hSP : ¬ (S ⊆ P) := fun h => hiS (Finset.insert_subset_iff.mpr ⟨hiP, h⟩)
          have hSEr : ¬ (S ⊆ P.erase i) := fun h => hSP (h.trans (Finset.erase_subset i P))
          rw [ih P, ih (P.erase i), ite_eq_right hSP, ite_eq_right hSEr, mul_zero, add_zero]
        · rw [ite_eq_right hiP]

/-- **Explicit Counterexample to Printed `Prop 3.5` `p / y^S` Typo:**
With `mY = 1, mZ = 1`, `S = {0}`, `P = {0}`, `Q = {0}`, and `f = y_0 * z_0`, the true
entry `M_{y^S f}(P, Q)` equals `y_0 ≠ 0`, whereas replacing `P \ S'` by `P \ S` yields `0`. -/
theorem prop35_printed_typo_witness :
    let F := ℚ
    let S : Finset (Fin 1) := {0}
    let P : Finset (Fin 1) := {0}
    let Q : Finset (Fin 1) := {0}
    let f : MvPolynomial (Fin (1 + 1)) F := MvPolynomial.X (yVar 0) * MvPolynomial.X (zVar 0)
    polyCoeffEntry (yPoly F S * f) P Q = MvPolynomial.X (yVar 0) ∧
    (∑ S' ∈ S.powerset, yPoly F (S \ S') * polyCoeffEntry f (P \ S) Q) = 0 := by
  intro F S P Q f
  have hfm : f = MvPolynomial.monomial (pqExp P Q) 1 := by
    simp [f, pqExp, yExp, zExp, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, P, Q]
  have hf_ml : ∀ μ ∈ f.support, ∀ v : Fin (1 + 1), μ v ≤ 1 := by
    intro μ hμ v
    have hcoeff : f.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    rw [hfm, MvPolynomial.coeff_monomial] at hcoeff
    have hmu : pqExp P Q = μ := by
      by_contra hc
      exact hcoeff (ite_eq_right hc)
    subst hmu
    rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp only [pqExp_yVar, P]; split_ifs <;> omega
    · simp only [pqExp_zVar, Q]; split_ifs <;> omega
  have hf00 : polyCoeffEntry f P Q = 1 := by
    rw [polyCoeffEntry_of_multilinear hf_ml, hfm, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      map_one]
  have hf_emp : polyCoeffEntry f (∅ : Finset (Fin 1)) Q = 0 := by
    rw [polyCoeffEntry_of_multilinear hf_ml, hfm, MvPolynomial.coeff_monomial, ite_eq_right]
    · simp
    · intro h
      have hv1 : (pqExp P Q) (yVar 0) = 1 := by rw [pqExp_yVar]; simp [P]
      have hv0 : (pqExp (∅ : Finset (Fin 1)) Q) (yVar 0) = 0 := by rw [pqExp_yVar]; simp
      have hv := DFunLike.congr_fun h (yVar 0)
      omega
  constructor
  · rw [polyCoeffEntry_yPoly_mul, ite_eq_left (Finset.Subset.refl _)]
    have hpow : S.powerset = {∅, S} := by decide
    rw [hpow, Finset.sum_pair (by decide)]
    have hps : P \ S = ∅ := by decide
    simp only [Finset.sdiff_empty, sdiff_self, hps, hf00, hf_emp, mul_one, mul_zero, add_zero,
      yPoly_eq_prod]
    simp [S]
  · have hps : P \ S = ∅ := by decide
    rw [hps, hf_emp]
    simp

/-- Row-step matrix `rowStepY mZ i S` satisfying `substMatrix S (X (yVar i) * f) = rowStepY mZ i S
* substMatrix S f`. -/
noncomputable def rowStepY {F : Type} [CommSemiring F] {mY : Nat} (mZ : Nat)
    (i : Fin mY) (S : Fin (mY + mZ) → F) : Matrix (Finset (Fin mY)) (Finset (Fin mY)) F :=
  Matrix.of fun P P' =>
    if i ∈ P then (if P' = P then S (yVar i) else if P' = P.erase i then 1 else 0) else 0

/-- Exact matrix factorization `substMatrix S (X (yVar i) * f) = rowStepY mZ i S * substMatrix S f`. -/
theorem substMatrix_X_yVar_mul {F : Type} [CommSemiring F] {mY mZ : Nat}
    (i : Fin mY) (S : Fin (mY + mZ) → F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    substMatrix S (MvPolynomial.X (yVar i) * f) = rowStepY mZ i S * substMatrix S f := by
  classical
  ext P Q
  simp only [substMatrix, Matrix.of_apply, Matrix.mul_apply, rowStepY]
  rw [polyCoeffEntry_X_yVar_mul]
  by_cases hiP : i ∈ P
  · rw [ite_eq_left hiP, map_add, map_mul, MvPolynomial.eval_X]
    have hne : P ≠ P.erase i := fun h => by
      have : i ∈ P.erase i := h ▸ hiP
      exact Finset.notMem_erase i P this
    have hsum : (∑ P' : Finset (Fin mY),
        (if P' = P then S (yVar i) else if P' = P.erase i then 1 else 0) *
          MvPolynomial.eval S (polyCoeffEntry f P' Q)) =
        S (yVar i) * MvPolynomial.eval S (polyCoeffEntry f P Q) +
          MvPolynomial.eval S (polyCoeffEntry f (P.erase i) Q) := by
      have hsplit : ∀ P' : Finset (Fin mY),
          (if P' = P then S (yVar i) else if P' = P.erase i then 1 else 0) *
            MvPolynomial.eval S (polyCoeffEntry f P' Q) =
          (if P' = P then S (yVar i) * MvPolynomial.eval S (polyCoeffEntry f P Q) else 0) +
          (if P' = P.erase i then MvPolynomial.eval S (polyCoeffEntry f (P.erase i) Q) else 0) := by
        intro P'
        by_cases h1 : P' = P
        · subst h1; simp [hne]
        · by_cases h2 : P' = P.erase i
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [← hsum]
    refine Finset.sum_congr rfl fun P' _ => ?_
    rw [ite_eq_left hiP]
  · rw [ite_eq_right hiP, map_zero]
    symm
    refine Finset.sum_eq_zero fun P' _ => ?_
    rw [ite_eq_right hiP, zero_mul]

/-- Column-step matrix `colStepZ mY j S` satisfying `substMatrix S (f * X (zVar j)) = substMatrix S f *
colStepZ mY j S`. -/
noncomputable def colStepZ {F : Type} [CommSemiring F] (mY : Nat) {mZ : Nat}
    (j : Fin mZ) (S : Fin (mY + mZ) → F) : Matrix (Finset (Fin mZ)) (Finset (Fin mZ)) F :=
  Matrix.of fun Q' Q =>
    if j ∈ Q then (if Q' = Q then S (zVar j) else if Q' = Q.erase j then 1 else 0) else 0

/-- Exact matrix factorization `substMatrix S (f * X (zVar j)) = substMatrix S f * colStepZ mY j S`. -/
theorem substMatrix_mul_X_zVar {F : Type} [CommSemiring F] {mY mZ : Nat}
    (j : Fin mZ) (S : Fin (mY + mZ) → F) (f : MvPolynomial (Fin (mY + mZ)) F) :
    substMatrix S (f * MvPolynomial.X (zVar j)) = substMatrix S f * colStepZ mY j S := by
  classical
  ext P Q
  simp only [substMatrix, Matrix.of_apply, Matrix.mul_apply, colStepZ]
  rw [mul_comm, polyCoeffEntry_X_zVar_mul]
  by_cases hjQ : j ∈ Q
  · rw [ite_eq_left hjQ, map_add, map_mul, MvPolynomial.eval_X]
    have hne : Q ≠ Q.erase j := fun h => by
      have : j ∈ Q.erase j := h ▸ hjQ
      exact Finset.notMem_erase j Q this
    have hsum : (∑ Q' : Finset (Fin mZ),
        MvPolynomial.eval S (polyCoeffEntry f P Q') *
          (if Q' = Q then S (zVar j) else if Q' = Q.erase j then 1 else 0)) =
        S (zVar j) * MvPolynomial.eval S (polyCoeffEntry f P Q) +
          MvPolynomial.eval S (polyCoeffEntry f P (Q.erase j)) := by
      have hsplit : ∀ Q' : Finset (Fin mZ),
          MvPolynomial.eval S (polyCoeffEntry f P Q') *
            (if Q' = Q then S (zVar j) else if Q' = Q.erase j then 1 else 0) =
          (if Q' = Q then S (zVar j) * MvPolynomial.eval S (polyCoeffEntry f P Q) else 0) +
          (if Q' = Q.erase j then MvPolynomial.eval S (polyCoeffEntry f P (Q.erase j)) else 0) := by
        intro Q'
        by_cases h1 : Q' = Q
        · subst h1; simp [hne, mul_comm]
        · by_cases h2 : Q' = Q.erase j
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [← hsum]
    refine Finset.sum_congr rfl fun Q' _ => ?_
    rw [ite_eq_left hjQ]
  · rw [ite_eq_right hjQ, map_zero]
    symm
    refine Finset.sum_eq_zero fun Q' _ => ?_
    rw [ite_eq_right hjQ, mul_zero]

/-- Any polynomial `g` depending only on `ySet mY mZ` factors through `MvPolynomial.rename yVar`. -/
theorem exists_rename_yVar_of_dependsOnlyOn {F : Type} [CommSemiring F] {mY mZ : Nat}
    {g : MvPolynomial (Fin (mY + mZ)) F} (hg : DependsOnlyOn g (ySet mY mZ)) :
    ∃ gY : MvPolynomial (Fin mY) F, g = MvPolynomial.rename yVar gY := by
  classical
  let gY : MvPolynomial (Fin mY) F :=
    ∑ μ ∈ g.support, MvPolynomial.monomial (∑ i : Fin mY, Finsupp.single i (μ (yVar i))) (g.coeff μ)
  refine ⟨gY, ?_⟩
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff g]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun e => MvPolynomial.monomial e (g.coeff μ)) ?_
  ext v
  rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_apply_of_injective (yVar_injective mY mZ), Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  · have h0 : μ (zVar j) = 0 := by
      by_contra hnz
      obtain ⟨i, hi⟩ := mem_ySet.mp (hg μ hμ (zVar j) hnz)
      exact yVar_ne_zVar i j hi
    rw [h0]
    by_contra hnz
    have hmem := Finsupp.mem_support_iff.mpr (Ne.symm hnz)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    exact yVar_ne_zVar i j hi

/-- Any polynomial `g` depending only on `zSet mY mZ` factors through `MvPolynomial.rename zVar`. -/
theorem exists_rename_zVar_of_dependsOnlyOn {F : Type} [CommSemiring F] {mY mZ : Nat}
    {g : MvPolynomial (Fin (mY + mZ)) F} (hg : DependsOnlyOn g (zSet mY mZ)) :
    ∃ gZ : MvPolynomial (Fin mZ) F, g = MvPolynomial.rename zVar gZ := by
  classical
  let gZ : MvPolynomial (Fin mZ) F :=
    ∑ μ ∈ g.support, MvPolynomial.monomial (∑ j : Fin mZ, Finsupp.single j (μ (zVar j))) (g.coeff μ)
  refine ⟨gZ, ?_⟩
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff g]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun e => MvPolynomial.monomial e (g.coeff μ)) ?_
  ext v
  rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have h0 : μ (yVar i) = 0 := by
      by_contra hnz
      obtain ⟨j, hj⟩ := mem_zSet.mp (hg μ hμ (yVar i) hnz)
      exact yVar_ne_zVar i j hj.symm
    rw [h0]
    by_contra hnz
    have hmem := Finsupp.mem_support_iff.mpr (Ne.symm hnz)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    exact yVar_ne_zVar i j hj.symm
  · rw [Finsupp.mapDomain_apply_of_injective (zVar_injective mY mZ), Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]

private theorem exists_left_mul_rename_yVar {F : Type} [CommSemiring F] {mY mZ : Nat}
    (gY : MvPolynomial (Fin mY) F) (S : Fin (mY + mZ) → F)
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    ∃ L : Matrix (Finset (Fin mY)) (Finset (Fin mY)) F,
      substMatrix S (MvPolynomial.rename yVar gY * f) = L * substMatrix S f := by
  induction gY using MvPolynomial.induction_on generalizing f with
  | C c =>
      refine ⟨c • (1 : Matrix (Finset (Fin mY)) (Finset (Fin mY)) F), ?_⟩
      rw [MvPolynomial.rename_C, ← MvPolynomial.smul_eq_C_mul, substMatrix_smul,
        Matrix.smul_mul, Matrix.one_mul]
  | add a b iha ihb =>
      obtain ⟨La, ha⟩ := iha f
      obtain ⟨Lb, hb⟩ := ihb f
      refine ⟨La + Lb, ?_⟩
      rw [map_add, add_mul, substMatrix_add, ha, hb, Matrix.add_mul]
  | mul_X a i iha =>
      obtain ⟨La, ha⟩ := iha (MvPolynomial.X (yVar i) * f)
      refine ⟨La * rowStepY mZ i S, ?_⟩
      rw [map_mul, MvPolynomial.rename_X, mul_assoc, ha, substMatrix_X_yVar_mul, Matrix.mul_assoc]

private theorem exists_right_mul_rename_zVar {F : Type} [CommSemiring F] {mY mZ : Nat}
    (gZ : MvPolynomial (Fin mZ) F) (S : Fin (mY + mZ) → F)
    (f : MvPolynomial (Fin (mY + mZ)) F) :
    ∃ R : Matrix (Finset (Fin mZ)) (Finset (Fin mZ)) F,
      substMatrix S (f * MvPolynomial.rename zVar gZ) = substMatrix S f * R := by
  induction gZ using MvPolynomial.induction_on generalizing f with
  | C c =>
      refine ⟨c • (1 : Matrix (Finset (Fin mZ)) (Finset (Fin mZ)) F), ?_⟩
      rw [MvPolynomial.rename_C, mul_comm, ← MvPolynomial.smul_eq_C_mul, substMatrix_smul,
        Matrix.mul_smul, Matrix.mul_one]
  | add a b iha ihb =>
      obtain ⟨Ra, ha⟩ := iha f
      obtain ⟨Rb, hb⟩ := ihb f
      refine ⟨Ra + Rb, ?_⟩
      rw [map_add, mul_add, substMatrix_add, ha, hb, Matrix.mul_add]
  | mul_X a j iha =>
      obtain ⟨Ra, ha⟩ := iha (f * MvPolynomial.X (zVar j))
      refine ⟨colStepZ mY j S * Ra, ?_⟩
      have hmul : f * (MvPolynomial.rename zVar a * MvPolynomial.X (zVar j)) =
          (f * MvPolynomial.X (zVar j)) * MvPolynomial.rename zVar a := by ring
      rw [map_mul, MvPolynomial.rename_X, hmul, ha, substMatrix_mul_X_zVar, Matrix.mul_assoc]

/-- **Proposition 3.5 (`KMS13`, `Y`-only stability):** For any `g` depending only on `Y`-variables,
`maxRank (f * g) ≤ maxRank f`. -/
theorem maxRank_mul_yOnly_le {F : Type} [Field F] {mY mZ : Nat}
    (f g : MvPolynomial (Fin (mY + mZ)) F) (hg : DependsOnlyOn g (ySet mY mZ)) :
    maxRank (f * g) ≤ maxRank f := by
  obtain ⟨gY, rfl⟩ := exists_rename_yVar_of_dependsOnlyOn hg
  rw [maxRank_le_iff]
  intro S
  obtain ⟨L, hL⟩ := exists_left_mul_rename_yVar gY S f
  rw [mul_comm, hL]
  exact (matrix_rank_mul_le_right L (substMatrix S f)).trans (rank_substMatrix_le_maxRank S f)

/-- **Proposition 3.5 (`KMS13`, `Z`-only stability):** For any `g` depending only on `Z`-variables,
`maxRank (f * g) ≤ maxRank f`. -/
theorem maxRank_mul_zOnly_le {F : Type} [Field F] {mY mZ : Nat}
    (f g : MvPolynomial (Fin (mY + mZ)) F) (hg : DependsOnlyOn g (zSet mY mZ)) :
    maxRank (f * g) ≤ maxRank f := by
  obtain ⟨gZ, rfl⟩ := exists_rename_zVar_of_dependsOnlyOn hg
  rw [maxRank_le_iff]
  intro S
  obtain ⟨R, hR⟩ := exists_right_mul_rename_zVar gZ S f
  rw [hR]
  exact (Matrix.rank_mul_le_left (substMatrix S f) R).trans (rank_substMatrix_le_maxRank S f)

/-- Every polynomial of total degree `≤ 1` splits as `g_Y + g_Z` with `g_Y ∈ F[Y]` and `g_Z ∈ F[Z]`. -/
theorem split_linear_form_yz {F : Type} [CommSemiring F] {mY mZ : Nat}
    (g : MvPolynomial (Fin (mY + mZ)) F) (hg : g.totalDegree ≤ 1) :
    ∃ gY gZ : MvPolynomial (Fin (mY + mZ)) F,
      g = gY + gZ ∧ DependsOnlyOn gY (ySet mY mZ) ∧ DependsOnlyOn gZ (zSet mY mZ) := by
  classical
  let gY : MvPolynomial (Fin (mY + mZ)) F :=
    MvPolynomial.C (g.coeff 0) +
      ∑ i : Fin mY, MvPolynomial.C (g.coeff (Finsupp.single (yVar i) 1)) * MvPolynomial.X (yVar i)
  let gZ : MvPolynomial (Fin (mY + mZ)) F :=
    ∑ j : Fin mZ, MvPolynomial.C (g.coeff (Finsupp.single (zVar j) 1)) * MvPolynomial.X (zVar j)
  refine ⟨gY, gZ, ?_, ?_, ?_⟩
  · have hgY_eq : ∀ μ : Fin (mY + mZ) →₀ Nat,
        gY.coeff μ =
          (if (0 : Fin (mY + mZ) →₀ Nat) = μ then g.coeff 0 else 0) +
            ∑ i : Fin mY, if Finsupp.single (yVar i) 1 = μ then g.coeff μ else 0 := by
      intro μ
      dsimp only [gY]
      rw [mv_coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with heq
      · subst heq; simp
      · simp
    have hgZ_eq : ∀ μ : Fin (mY + mZ) →₀ Nat,
        gZ.coeff μ = ∑ j : Fin mZ, if Finsupp.single (zVar j) 1 = μ then g.coeff μ else 0 := by
      intro μ
      dsimp only [gZ]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with heq
      · subst heq; simp
      · simp
    have hcoeff_single_y : ∀ i : Fin mY, (gY + gZ).coeff (Finsupp.single (yVar i) 1) =
        g.coeff (Finsupp.single (yVar i) 1) := by
      intro i
      rw [mv_coeff_add, hgY_eq, hgZ_eq]
      have hc0 : (0 : Fin (mY + mZ) →₀ Nat) ≠ Finsupp.single (yVar i) 1 :=
        (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : Nat) ≠ 0)).symm
      rw [ite_eq_right hc0, zero_add, Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_zero, add_zero]
        intro j _
        rw [ite_eq_right]
        intro h
        exact yVar_ne_zVar i j (Finsupp.single_left_injective Nat.one_ne_zero h).symm
      · intro i' _ hi'
        rw [ite_eq_right]
        intro h
        exact hi' (yVar_injective mY mZ (Finsupp.single_left_injective Nat.one_ne_zero h))
      · intro h; exact absurd (Finset.mem_univ i) h
    have hcoeff_single_z : ∀ j : Fin mZ, (gY + gZ).coeff (Finsupp.single (zVar j) 1) =
        g.coeff (Finsupp.single (zVar j) 1) := by
      intro j
      rw [mv_coeff_add, hgY_eq, hgZ_eq]
      have hc0 : (0 : Fin (mY + mZ) →₀ Nat) ≠ Finsupp.single (zVar j) 1 :=
        (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : Nat) ≠ 0)).symm
      rw [ite_eq_right hc0, zero_add]
      rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        rw [ite_eq_right]
        intro h
        exact hj' (zVar_injective mY mZ (Finsupp.single_left_injective Nat.one_ne_zero h))
      · intro h; exact absurd (Finset.mem_univ j) h
      · intro i _
        rw [ite_eq_right]
        intro h
        exact yVar_ne_zVar i j (Finsupp.single_left_injective Nat.one_ne_zero h)
    ext μ
    rw [mv_coeff_add]
    by_cases h0 : μ = 0
    · subst h0
      rw [← mv_coeff_add, mv_coeff_add, hgY_eq, hgZ_eq]
      simp
    · by_cases hμ : μ ∈ g.support
      · have hdeg : μ.support.sum μ ≤ 1 := (MvPolynomial.le_totalDegree hμ).trans hg
        have hpos : 0 < μ.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr h0)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hsum1 : μ.support.sum μ = 1 := by
          have hv1 : 1 ≤ μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hge : 1 ≤ μ.support.sum μ :=
            hv1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv)
          exact le_antisymm hdeg hge
        have hv1 : μ v = 1 := by
          have hle : μ v ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv).trans_eq hsum1
          have hp : 1 ≤ μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          exact le_antisymm hle hp
        have huniq : μ = Finsupp.single v 1 := by
          ext w
          by_cases hw : w = v
          · subst hw; simp [hv1]
          · have hw0 : μ w = 0 := by
              by_contra hwnz
              have hmem : w ∈ μ.support := Finsupp.mem_support_iff.mpr hwnz
              have hpair : μ v + μ w ≤ 1 := (Finset.add_le_sum (f := fun x => μ x)
                (fun _ _ => Nat.zero_le _) hv hmem (Ne.symm hw)).trans_eq hsum1
              have hw_pos : 1 ≤ μ w := Nat.pos_of_ne_zero hwnz
              omega
            simp [hw0, Ne.symm hw]
        subst huniq
        rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · simpa [mv_coeff_add] using (hcoeff_single_y i).symm
        · simpa [mv_coeff_add] using (hcoeff_single_z j).symm
      · have hg0 : g.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
        rw [hg0, hgY_eq, hgZ_eq, ite_eq_right (Ne.symm h0), zero_add]
        have hzY : (∑ i : Fin mY, if Finsupp.single (yVar i) 1 = μ then g.coeff μ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs <;> simp [hg0]
        have hzZ : (∑ j : Fin mZ, if Finsupp.single (zVar j) 1 = μ then g.coeff μ else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs <;> simp [hg0]
        rw [hzY, hzZ, add_zero]
  · refine dependsOnlyOn_add (dependsOnlyOn_C _ _) ?_
    intro ν hν v hv
    have hnz : (∑ i : Fin mY, MvPolynomial.C (g.coeff (Finsupp.single (yVar i) 1)) *
        MvPolynomial.X (yVar i)).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
    rw [MvPolynomial.coeff_sum] at hnz
    obtain ⟨i, _, hnz_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hdep := dependsOnlyOn_mul (dependsOnlyOn_C (g.coeff (Finsupp.single (yVar i) 1)) (ySet mY mZ))
      (dependsOnlyOn_X (mem_ySet.mpr ⟨i, rfl⟩))
    have hsup : ν ∈ (MvPolynomial.C (g.coeff (Finsupp.single (yVar i) 1)) *
        MvPolynomial.X (yVar i) : MvPolynomial (Fin (mY + mZ)) F).support :=
      MvPolynomial.mem_support_iff.mpr hnz_i
    simpa using hdep ν hsup v hv
  · intro ν hν v hv
    have hnz : gZ.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
    dsimp only [gZ] at hnz
    rw [MvPolynomial.coeff_sum] at hnz
    obtain ⟨j, _, hnz_j⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hdep := dependsOnlyOn_mul (dependsOnlyOn_C (g.coeff (Finsupp.single (zVar j) 1)) (zSet mY mZ))
      (dependsOnlyOn_X (mem_zSet.mpr ⟨j, rfl⟩))
    have hsup : ν ∈ (MvPolynomial.C (g.coeff (Finsupp.single (zVar j) 1)) *
        MvPolynomial.X (zVar j) : MvPolynomial (Fin (mY + mZ)) F).support :=
      MvPolynomial.mem_support_iff.mpr hnz_j
    simpa using hdep ν hsup v hv

/-- **Corollary 3.6 (`KMS13`):** Multiplying by any linear form (affine or homogeneous,
`g.totalDegree ≤ 1`) at most doubles `maxRank`: `maxRank (f * g) ≤ 2 * maxRank f`. -/
theorem maxRank_mul_linear_le {F : Type} [Field F] {mY mZ : Nat}
    (f g : MvPolynomial (Fin (mY + mZ)) F) (hg : g.totalDegree ≤ 1) :
    maxRank (f * g) ≤ 2 * maxRank f := by
  obtain ⟨gY, gZ, rfl, hY, hZ⟩ := split_linear_form_yz g hg
  rw [mul_add]
  have h1 := maxRank_mul_yOnly_le f gY hY
  have h2 := maxRank_mul_zOnly_le f gZ hZ
  exact (maxRank_add_le _ _).trans (by omega)

/-- **Corollary 3.7 (`KMS13`):** If `g = ∑ i ∈ I, g_i * h_i` where each `g_i` uses only `Y` and
each `h_i` uses only `Z`, then `maxRank (f * g) ≤ I.card * maxRank f`. -/
theorem maxRank_mul_sum_yz_le {F : Type} [Field F] {mY mZ : Nat} {ι : Type*}
    (f : MvPolynomial (Fin (mY + mZ)) F) (I : Finset ι)
    (g h : ι → MvPolynomial (Fin (mY + mZ)) F)
    (hg : ∀ i ∈ I, DependsOnlyOn (g i) (ySet mY mZ))
    (hh : ∀ i ∈ I, DependsOnlyOn (h i) (zSet mY mZ)) :
    maxRank (f * ∑ i ∈ I, g i * h i) ≤ I.card * maxRank f := by
  rw [Finset.mul_sum]
  refine (maxRank_finset_sum_le I _).trans ?_
  calc (∑ i ∈ I, maxRank (f * (g i * h i)))
      ≤ ∑ _i ∈ I, maxRank f := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← mul_assoc]
          exact (maxRank_mul_zOnly_le (f * g i) (h i) (hh i hi)).trans
            (maxRank_mul_yOnly_le f (g i) (hg i hi))
    _ = I.card * maxRank f := by rw [Finset.sum_const, smul_eq_mul]

/-- **Corollary 3.8 (`KMS13`):** If `g` has `r = g.support.card` monomials, then
`maxRank (f * g) ≤ g.support.card * maxRank f`. -/
theorem maxRank_mul_sparse_le {F : Type} [Field F] {mY mZ : Nat}
    (f g : MvPolynomial (Fin (mY + mZ)) F) :
    maxRank (f * g) ≤ g.support.card * maxRank f := by
  classical
  have hg_sum : g = ∑ μ ∈ g.support,
      (MvPolynomial.C (g.coeff μ) * MvPolynomial.monomial (μ.filter (· ∈ ySet mY mZ)) 1) *
      MvPolynomial.monomial (μ.filter (· ∈ zSet mY mZ)) 1 := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff g]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (g.coeff μ)) ?_
    ext v
    simp only [Finsupp.add_apply, Finsupp.filter_apply]
    rcases eq_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hvY : yVar i ∈ ySet mY mZ := mem_ySet.mpr ⟨i, rfl⟩
      have hvZ : yVar i ∉ zSet mY mZ := Finset.disjoint_left.mp (disjoint_ySet_zSet mY mZ) hvY
      simp [hvY, hvZ]
    · have hvZ : zVar j ∈ zSet mY mZ := mem_zSet.mpr ⟨j, rfl⟩
      have hvY : zVar j ∉ ySet mY mZ := Finset.disjoint_right.mp (disjoint_ySet_zSet mY mZ) hvZ
      simp [hvY, hvZ]
  conv_lhs => rw [hg_sum]
  refine maxRank_mul_sum_yz_le f g.support
    (fun μ => MvPolynomial.C (g.coeff μ) * MvPolynomial.monomial (μ.filter (· ∈ ySet mY mZ)) 1)
    (fun μ => MvPolynomial.monomial (μ.filter (· ∈ zSet mY mZ)) 1) ?_ ?_
  · intro μ _
    refine dependsOnlyOn_mono (Finset.union_subset Finset.Subset.rfl Finset.Subset.rfl)
      (dependsOnlyOn_mul (dependsOnlyOn_C (g.coeff μ) (ySet mY mZ)) ?_)
    intro ν hν v hv
    have hmem := MvPolynomial.support_monomial_subset hν
    rw [Finset.mem_singleton] at hmem
    subst hmem
    rw [Finsupp.filter_apply] at hv
    by_cases hvY : v ∈ ySet mY mZ
    · exact hvY
    · simp [hvY] at hv
  · intro μ _ ν hν v hv
    have hmem := MvPolynomial.support_monomial_subset hν
    rw [Finset.mem_singleton] at hmem
    subst hmem
    rw [Finsupp.filter_apply] at hv
    by_cases hvZ : v ∈ zSet mY mZ
    · exact hvZ
    · simp [hvZ] at hv

end Prop35AndCors

/-! ## Section 6: Full Rank and Full MaxRank Polynomials (`Section 3`) -/

section FullMaxRank

/-- Multilinearity predicate: every monomial in `f.support` has exponent `≤ 1` in each variable. -/
def IsMultilinear {F : Type} [CommSemiring F] {N : Nat} (f : MvPolynomial (Fin N) F) : Prop :=
  ∀ μ ∈ f.support, ∀ v : Fin N, μ v ≤ 1

/-- `MvPolynomial.rename A` preserves multilinearity for any bijection `A : Fin N ≃ Fin M`. -/
theorem isMultilinear_rename_equiv {F : Type} [CommSemiring F] {N M : Nat}
    (A : Fin N ≃ Fin M) {f : MvPolynomial (Fin N) F} (hf : IsMultilinear f) :
    IsMultilinear (MvPolynomial.rename A f) := by
  classical
  intro ν hν w
  have hnz : (MvPolynomial.rename A f).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
  have heq : MvPolynomial.rename A f =
      ∑ μ ∈ f.support, MvPolynomial.monomial (μ.mapDomain A) (f.coeff μ) := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.rename_monomial]
  rw [heq, MvPolynomial.coeff_sum] at hnz
  obtain ⟨μ, hμ, hnz_μ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [MvPolynomial.coeff_monomial] at hnz_μ
  have hν_eq : μ.mapDomain A = ν := by
    by_contra hne
    exact hnz_μ (ite_eq_right hne)
  subst hν_eq
  rw [show w = A (A.symm w) from (A.apply_symm_apply w).symm,
    Finsupp.mapDomain_apply_of_injective A.injective]
  exact hf μ hμ (A.symm w)

/-- Balanced bipartition `Fin (2 * n) ≃ Fin (n + n)` assigning `n` variables to `Y` and `n` to `Z`. -/
abbrev Bipartition (n : Nat) : Type :=
  Fin (2 * n) ≃ Fin (n + n)

/-- A multilinear polynomial `f : MvPolynomial (Fin (2 * n)) F` is **full rank** (`Section 3`) if
for every balanced bipartition `A : Bipartition n`, `(substMatrix 0 (MvPolynomial.rename A f)).rank
= 2 ^ n`. -/
def IsFullRank (F : Type) [Field F] {n : Nat} (f : MvPolynomial (Fin (2 * n)) F) : Prop :=
  IsMultilinear f ∧ ∀ A : Bipartition n, (substMatrix 0 (MvPolynomial.rename A f)).rank = 2 ^ n

/-- A polynomial `f : MvPolynomial (Fin (2 * n)) F` is **full max-rank** (`Section 3`) if for
every balanced bipartition `A : Bipartition n`, `maxRank (MvPolynomial.rename A f) = 2 ^ n`. -/
def IsFullMaxRank (F : Type) [Field F] {n : Nat} (f : MvPolynomial (Fin (2 * n)) F) : Prop :=
  ∀ A : Bipartition n, maxRank (MvPolynomial.rename A f) = 2 ^ n

/-- Every full-rank multilinear polynomial is also full max-rank (`Section 3`). -/
theorem isFullMaxRank_of_isFullRank {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin (2 * n)) F} (hfull : IsFullRank F f) :
    IsFullMaxRank F f := by
  intro A
  refine le_antisymm ?_ (le_maxRank_of_subst 0 _ (hfull.2 A).ge)
  rw [maxRank_le_iff]
  intro S
  simpa using substMatrix_rank_le_two_pow_min S (MvPolynomial.rename A f)

/-- Every `partMatrix`-full-rank multilinear polynomial satisfies `IsFullRank` and `IsFullMaxRank`. -/
theorem isFullRank_of_partMatrix_full {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin (2 * n)) F} (hml : IsMultilinear f)
    (hpart : ∀ Y Z : Finset (Fin (2 * n)),
      Disjoint Y Z → Y ∪ Z = Finset.univ → Y.card = n → Z.card = n →
      (partMatrix Y Z f).rank = 2 ^ n) :
    IsFullRank F f ∧ IsFullMaxRank F f := by
  have hfr : IsFullRank F f := by
    refine ⟨hml, fun A => ?_⟩
    let Y : Finset (Fin (2 * n)) := Finset.univ.image fun i : Fin n => A.symm (yVar i)
    let Z : Finset (Fin (2 * n)) := Finset.univ.image fun j : Fin n => A.symm (zVar j)
    have hdisj : Disjoint Y Z := by
      rw [Finset.disjoint_left]
      intro v hvY hvZ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvY
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvZ
      exact yVar_ne_zVar i j (A.symm.injective hj).symm
    have hcov : Y ∪ Z = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Y, Z, Finset.mem_image, true_and]
      rcases eq_yVar_or_zVar (A v) with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, by rw [← hi, A.symm_apply_apply]⟩
      · exact Or.inr ⟨j, by rw [← hj, A.symm_apply_apply]⟩
    have hYc : Y.card = n := by
      rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin n))
          (fun i j h => yVar_injective n n (A.symm.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hZc : Z.card = n := by
      rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin n))
          (fun i j h => zVar_injective n n (A.symm.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hrank_eq : (partMatrix (ySet n n) (zSet n n) (MvPolynomial.rename A f)).rank =
        (partMatrix Y Z f).rank := by
      let eY : ↥((ySet n n).powerset) ≃ ↥(Y.powerset) :=
        { toFun := fun S => ⟨S.1.image A.symm, Finset.mem_powerset.mpr (by
            intro v hv
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            have huY : u ∈ ySet n n := Finset.mem_powerset.mp S.2 hu
            obtain ⟨i, rfl⟩ := mem_ySet.mp huY
            exact Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
          invFun := fun S => ⟨S.1.image A, Finset.mem_powerset.mpr (by
            intro u hu
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
            have hvY : v ∈ Y := Finset.mem_powerset.mp S.2 hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvY
            rw [A.apply_symm_apply]
            exact mem_ySet.mpr ⟨i, rfl⟩)⟩
          left_inv := fun S => Subtype.ext (by ext u; simp)
          right_inv := fun S => Subtype.ext (by ext v; simp) }
      let eZ : ↥((zSet n n).powerset) ≃ ↥(Z.powerset) :=
        { toFun := fun S => ⟨S.1.image A.symm, Finset.mem_powerset.mpr (by
            intro v hv
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            have huZ : u ∈ zSet n n := Finset.mem_powerset.mp S.2 hu
            obtain ⟨j, rfl⟩ := mem_zSet.mp huZ
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
          invFun := fun S => ⟨S.1.image A, Finset.mem_powerset.mpr (by
            intro u hu
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
            have hvZ : v ∈ Z := Finset.mem_powerset.mp S.2 hv
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvZ
            rw [A.apply_symm_apply]
            exact mem_zSet.mpr ⟨j, rfl⟩)⟩
          left_inv := fun S => Subtype.ext (by ext u; simp)
          right_inv := fun S => Subtype.ext (by ext v; simp) }
      have hsub : (partMatrix Y Z f).submatrix eY eZ =
          partMatrix (ySet n n) (zSet n n) (MvPolynomial.rename A f) := by
        ext S T
        simp only [Matrix.submatrix_apply, partMatrix, Matrix.of_apply, eY, eZ, Equiv.coe_fn_mk]
        have hdom : subsetMono (S.1.image A.symm ∪ T.1.image A.symm) =
            (subsetMono (S.1 ∪ T.1)).mapDomain A.symm := by
          ext v
          conv_rhs => rw [← A.symm_apply_apply v]
          rw [Finsupp.mapDomain_apply_of_injective A.symm.injective]
          have hmem_img : ∀ U : Finset (Fin (n + n)), v ∈ U.image A.symm ↔ A v ∈ U := by
            intro U
            simp only [Finset.mem_image]
            exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, A.apply_symm_apply]; exact hu,
                   fun hAv => ⟨A v, hAv, A.symm_apply_apply v⟩⟩
          simp only [subsetMono_apply, Finset.mem_union, hmem_img]
        rw [hdom]
        have hmapA : Finsupp.mapDomain A ((subsetMono (S.1 ∪ T.1)).mapDomain A.symm) =
            subsetMono (S.1 ∪ T.1) := by
          rw [← Finsupp.mapDomain_comp]
          have hid : (A ∘ A.symm : Fin (n + n) → Fin (n + n)) = id := by
            funext x; exact A.apply_symm_apply x
          rw [hid, Finsupp.mapDomain_id]
        conv_rhs => rw [← hmapA, MvPolynomial.coeff_rename_mapDomain A A.injective]
      rw [← hsub, matrix_rank_submatrix_equiv]
    rw [substMatrix_rank_eq_partMatrix_rank_of_multilinear (isMultilinear_rename_equiv A hml),
      hrank_eq, hpart Y Z hdisj hcov hYc hZc]
  exact ⟨hfr, isFullMaxRank_of_isFullRank hfr⟩

end FullMaxRank

end PNP.KMS13MaxRankMatrixCore
