/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialDerivMatrixRankBounds
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Constant-Depth Syntactically Multilinear Circuits & Partial-Derivative Matrix Foundations

This module builds the circuit-model and linear-algebraic foundations for Ran Raz and Amir
Yehudayoff's exponential lower bounds and strict product-depth hierarchy for constant-depth
syntactically multilinear arithmetic circuits (*Comput. Complex.* **18**(2):171–207, 2009,
`doi:10.1007/s00037-009-0270-8`; conf. *CCC* 2008, `doi:10.1109/ccc.2008.8`).

## Contents

1. **Exact Kronecker Rank Multiplicativity & Linear-Form Rank Bound (`Section 1`):**
   - Extends `PNP.PartialDerivMatrixRankBounds` from submultiplicativity to **exact** Kronecker
     product rank multiplicativity `(kroneckerMat A B).rank = A.rank * B.rank` over every field `F`,
     support-restriction rank equality `(partMatrix Y Z P).rank = (partMatrix (Y ∩ V) (Z ∩ V) P).rank`,
     and exact disjoint-block multiplicativity
     `(partMatrix Y Z (P * Q)).rank = (partMatrix Y Z P).rank * (partMatrix Y Z Q).rank`.
   - Proves the linear-form rank bound `(partMatrix Y Z L).rank ≤ 2` for every degree-`≤ 1`
     polynomial `L` and disjoint `(Y, Z)`, and `(partMatrix Y Z P).rank ≤ 2 ^ k` for any product
     of `k` variable-disjoint linear forms.
2. **Product-Depth-Indexed Syntactically Multilinear Alternating Trees (`Section 2`):**
   - Formalizes unbounded-fan-in alternating syntactically multilinear `Σ`/`Π` trees
     (`RawProdML R n d`, `SumMLTree R n d`) indexed by product depth `d + 1` over any commutative
     semiring `R`, together with disjoint-variable merging (`RawProdML.merge`), base-level
     linear-form rank bounds, coefficient ring maps, and variable projections.
3. **Unbounded-Fan-In Constant-Depth Syntactically Multilinear DAG Circuits (`Section 3`):**
   - Formalizes alternating unbounded-fan-in syntactically multilinear DAG circuits
     `MultilinAC0Circuit R n` tracking gate count, wire size `size`, circuit depth `depth`,
     product depth `prodDepth`, syntactic variable sets `vars`, and formal polynomial evaluation
     `eval`.
   - Proves variable projection (`MultilinAC0Circuit.project`) preserving size, depth, product
     depth, and syntactic multilinearity, and proves exact fan-in-preserving unwinding
     (`MultilinAC0Circuit.toSumMLTree`) from any alternating circuit of product depth `≤ d + 1`
     to a `SumMLTree R n d` whose internal `Σ` fan-in is bounded by `C.size`.
4. **Explicit Full-Rank Polynomials (`Section 4`):**
   - Proves exact full rank `2 ^ m` for `sumPairProdPoly y z = ∏ k, (X (y k) + X (z k))` over
     every field `F` together with its linear-size depth-2 `ΠΣ` circuit, and packages the
     all-partition full-rank witnesses for `razWitnessPoly`, `permPoly`, and `detPoly`.
-/

namespace PNP.ConstDepthMultilinearCircuitCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.RazPermanentDeterminantMultilinearLB
open PNP.MultilinearCircuitVsFormulaAtlas

/-! ## Section 1: Exact Kronecker Multiplicativity & Linear-Form Rank Bound -/

/-- Exact Kronecker product rank multiplicativity over every field `F`:
`(kroneckerMat A B).rank = A.rank * B.rank`. -/
theorem kroneckerMat_rank_eq {α₁ α₂ β₁ β₂ F : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) :
    (kroneckerMat A B).rank = A.rank * B.rank := by
  refine le_antisymm (kroneckerMat_rank_le A B) ?_
  let RA : Submodule F (α₁ → F) := LinearMap.range A.mulVecLin
  let RB : Submodule F (α₂ → F) := LinearMap.range B.mulVecLin
  let RK : Submodule F (α₁ × α₂ → F) := LinearMap.range (kroneckerMat A B).mulVecLin
  let bA : Module.Basis (Fin A.rank) F RA := Module.finBasisOfFinrankEq F RA rfl
  let bB : Module.Basis (Fin B.rank) F RB := Module.finBasisOfFinrankEq F RB rfl
  have hx : ∀ i : Fin A.rank, ∃ x : β₁ → F, A.mulVec x = (bA i : α₁ → F) :=
    fun i => (bA i).2
  have hy : ∀ j : Fin B.rank, ∃ y : β₂ → F, B.mulVec y = (bB j : α₂ → F) :=
    fun j => (bB j).2
  choose xVec hxVec using hx
  choose yVec hyVec using hy
  let wVal : Fin A.rank × Fin B.rank → (α₁ × α₂ → F) :=
    fun ij p => (bA ij.1 : α₁ → F) p.1 * (bB ij.2 : α₂ → F) p.2
  have hwMem : ∀ ij : Fin A.rank × Fin B.rank, wVal ij ∈ RK := by
    intro ij
    refine ⟨fun q => xVec ij.1 q.1 * yVec ij.2 q.2, ?_⟩
    funext ⟨p₁, p₂⟩
    change ∑ q : β₁ × β₂, (A p₁ q.1 * B p₂ q.2) * (xVec ij.1 q.1 * yVec ij.2 q.2) =
      (bA ij.1 : α₁ → F) p₁ * (bB ij.2 : α₂ → F) p₂
    rw [← hxVec ij.1, ← hyVec ij.2]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  let w : Fin A.rank × Fin B.rank → RK := fun ij => ⟨wVal ij, hwMem ij⟩
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∀ p₁ p₂, ∑ ij : Fin A.rank × Fin B.rank,
        c ij * ((bA ij.1 : α₁ → F) p₁ * (bB ij.2 : α₂ → F) p₂) = 0 := by
      intro p₁ p₂
      have h0 := congrArg (fun v : RK => (v : α₁ × α₂ → F) (p₁, p₂)) hc
      simpa [w, wVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hinner : ∀ (i : Fin A.rank) (p₂ : α₂),
        ∑ j : Fin B.rank, c (i, j) * (bB j : α₂ → F) p₂ = 0 := by
      intro i p₂
      let d : Fin A.rank → F := fun i' => ∑ j : Fin B.rank, c (i', j) * (bB j : α₂ → F) p₂
      have hd0 : ∑ i' : Fin A.rank, d i' • bA i' = 0 := by
        apply Subtype.ext
        funext p₁
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, d]
        have hsum := hval p₁ p₂
        rw [Fintype.sum_prod_type] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      exact Fintype.linearIndependent_iff.mp bA.linearIndependent d hd0 i
    intro ⟨i, j⟩
    have hc0 : ∑ j' : Fin B.rank, c (i, j') • bB j' = 0 := by
      apply Subtype.ext
      funext p₂
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hinner i p₂
    exact Fintype.linearIndependent_iff.mp bB.linearIndependent (fun j' => c (i, j')) hc0 j
  have hcard : Fintype.card (Fin A.rank × Fin B.rank) ≤ Module.finrank F RK :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

/-- Exact support-restriction rank invariance: if `P` depends only on variables in `V`, then
`(partMatrix Y Z P).rank = (partMatrix (Y ∩ V) (Z ∩ V) P).rank`. -/
theorem partMatrix_rank_eq_inter {n : Nat} {F : Type} [Field F]
    (Y Z V : Finset (Fin n)) (P : MvPolynomial (Fin n) F) (hP : DependsOnlyOn P V) :
    (partMatrix Y Z P).rank = (partMatrix (Y ∩ V) (Z ∩ V) P).rank := by
  refine le_antisymm (partMatrix_rank_le_inter Y Z V P hP) ?_
  let iY : ↥((Y ∩ V).powerset) → ↥(Y.powerset) :=
    fun S => ⟨S.1, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left)⟩
  let iZ : ↥((Z ∩ V).powerset) → ↥(Z.powerset) :=
    fun T => ⟨T.1, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp T.2).trans Finset.inter_subset_left)⟩
  have hsub : (partMatrix Y Z P).submatrix iY iZ = partMatrix (Y ∩ V) (Z ∩ V) P := by
    ext S T; rfl
  rw [← hsub]
  exact Matrix.rank_submatrix_le (partMatrix Y Z P) iY iZ

/-- Exact partial-derivative matrix rank multiplicativity on disjoint variable blocks over any
field `F`: if `P` depends only on `V₁`, `Q` depends only on `V₂`, and `Disjoint V₁ V₂`, then
`(partMatrix Y Z (P * Q)).rank = (partMatrix Y Z P).rank * (partMatrix Y Z Q).rank`. -/
theorem partMatrix_mul_rank_eq {n : Nat} {F : Type} [Field F]
    (Y Z V₁ V₂ : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F)
    (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂) (hdisj : Disjoint V₁ V₂) :
    (partMatrix Y Z (P * Q)).rank =
      (partMatrix Y Z P).rank * (partMatrix Y Z Q).rank := by
  rw [partMatrix_rank_eq_inter Y Z (V₁ ∪ V₂) (P * Q) (dependsOnlyOn_mul hP hQ),
    partMatrix_rank_eq_inter Y Z V₁ P hP,
    partMatrix_rank_eq_inter Y Z V₂ Q hQ]
  let eY : ↥((Y ∩ V₁).powerset) × ↥((Y ∩ V₂).powerset) ≃ ↥((Y ∩ (V₁ ∪ V₂)).powerset) :=
    { toFun := fun p =>
        ⟨p.1.1 ∪ p.2.1, Finset.mem_powerset.mpr (Finset.union_subset
          (Finset.subset_inter ((Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_left)
            (((Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_right).trans
              Finset.subset_union_left))
          (Finset.subset_inter ((Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_left)
            (((Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_right).trans
              Finset.subset_union_right)))⟩
      invFun := fun S =>
        (⟨S.1 ∩ V₁, Finset.mem_powerset.mpr (Finset.subset_inter
            (Finset.inter_subset_left.trans
              ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left))
            Finset.inter_subset_right)⟩,
         ⟨S.1 ∩ V₂, Finset.mem_powerset.mpr (Finset.subset_inter
            (Finset.inter_subset_left.trans
              ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left))
            Finset.inter_subset_right)⟩)
      left_inv := fun p => by
        have h1V : p.1.1 ⊆ V₁ := (Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_right
        have h2V : p.2.1 ⊆ V₂ := (Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_right
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext i; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hi1⟩ => h.resolve_right (fun h2 => Finset.disjoint_right.mp hdisj (h2V h2) hi1),
            fun h1 => ⟨Or.inl h1, h1V h1⟩⟩
        · ext i; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hi2⟩ => h.resolve_left (fun h1 => Finset.disjoint_left.mp hdisj (h1V h1) hi2),
            fun h2 => ⟨Or.inr h2, h2V h2⟩⟩
      right_inv := fun S => by
        have hSV : S.1 ⊆ V₁ ∪ V₂ := (Finset.mem_powerset.mp S.2).trans Finset.inter_subset_right
        apply Subtype.ext; ext i; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun h => by rcases h with ⟨hS, _⟩ | ⟨hS, _⟩ <;> exact hS,
          fun hS => (Finset.mem_union.mp (hSV hS)).imp (fun h1 => ⟨hS, h1⟩) (fun h2 => ⟨hS, h2⟩)⟩ }
  let eZ : ↥((Z ∩ V₁).powerset) × ↥((Z ∩ V₂).powerset) ≃ ↥((Z ∩ (V₁ ∪ V₂)).powerset) :=
    { toFun := fun p =>
        ⟨p.1.1 ∪ p.2.1, Finset.mem_powerset.mpr (Finset.union_subset
          (Finset.subset_inter ((Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_left)
            (((Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_right).trans
              Finset.subset_union_left))
          (Finset.subset_inter ((Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_left)
            (((Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_right).trans
              Finset.subset_union_right)))⟩
      invFun := fun S =>
        (⟨S.1 ∩ V₁, Finset.mem_powerset.mpr (Finset.subset_inter
            (Finset.inter_subset_left.trans
              ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left))
            Finset.inter_subset_right)⟩,
         ⟨S.1 ∩ V₂, Finset.mem_powerset.mpr (Finset.subset_inter
            (Finset.inter_subset_left.trans
              ((Finset.mem_powerset.mp S.2).trans Finset.inter_subset_left))
            Finset.inter_subset_right)⟩)
      left_inv := fun p => by
        have h1V : p.1.1 ⊆ V₁ := (Finset.mem_powerset.mp p.1.2).trans Finset.inter_subset_right
        have h2V : p.2.1 ⊆ V₂ := (Finset.mem_powerset.mp p.2.2).trans Finset.inter_subset_right
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext i; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hi1⟩ => h.resolve_right (fun h2 => Finset.disjoint_right.mp hdisj (h2V h2) hi1),
            fun h1 => ⟨Or.inl h1, h1V h1⟩⟩
        · ext i; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hi2⟩ => h.resolve_left (fun h1 => Finset.disjoint_left.mp hdisj (h1V h1) hi2),
            fun h2 => ⟨Or.inr h2, h2V h2⟩⟩
      right_inv := fun S => by
        have hSV : S.1 ⊆ V₁ ∪ V₂ := (Finset.mem_powerset.mp S.2).trans Finset.inter_subset_right
        apply Subtype.ext; ext i; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun h => by rcases h with ⟨hS, _⟩ | ⟨hS, _⟩ <;> exact hS,
          fun hS => (Finset.mem_union.mp (hSV hS)).imp (fun h1 => ⟨hS, h1⟩) (fun h2 => ⟨hS, h2⟩)⟩ }
  have hkron : (partMatrix (Y ∩ (V₁ ∪ V₂)) (Z ∩ (V₁ ∪ V₂)) (P * Q)).submatrix eY eZ =
      kroneckerMat (partMatrix (Y ∩ V₁) (Z ∩ V₁) P) (partMatrix (Y ∩ V₂) (Z ∩ V₂) Q) := by
    ext ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
    simp only [Matrix.submatrix_apply, partMatrix, kroneckerMat, Matrix.of_apply, eY, eZ,
      Equiv.coe_fn_mk]
    have hcomm : (S₁.1 ∪ S₂.1) ∪ (T₁.1 ∪ T₂.1) = (S₁.1 ∪ T₁.1) ∪ (S₂.1 ∪ T₂.1) := by
      ext i; simp only [Finset.mem_union]; tauto
    rw [hcomm]
    exact coeff_mul_subsetMono_of_disjoint hP hQ hdisj
      (Finset.union_subset ((Finset.mem_powerset.mp S₁.2).trans Finset.inter_subset_right)
        ((Finset.mem_powerset.mp T₁.2).trans Finset.inter_subset_right))
      (Finset.union_subset ((Finset.mem_powerset.mp S₂.2).trans Finset.inter_subset_right)
        ((Finset.mem_powerset.mp T₂.2).trans Finset.inter_subset_right))
  rw [← matrix_rank_submatrix_equiv _ eY eZ, hkron, kroneckerMat_rank_eq]

/-- A polynomial `P` is linear (degree `≤ 1`) if every monomial in its support has total degree
at most `1`. -/
def IsLinearPoly {n : Nat} {R : Type} [CommSemiring R] (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ ν ∈ P.support, ν.sum (fun _ k => k) ≤ 1

/-- Every constant polynomial is linear. -/
theorem isLinearPoly_C {n : Nat} {R : Type} [CommSemiring R] (c : R) :
    IsLinearPoly (MvPolynomial.C c : MvPolynomial (Fin n) R) := by
  intro ν hν
  have h0 : ν = 0 := by
    by_contra hne
    have hc := MvPolynomial.mem_support_iff.mp hν
    rw [MvPolynomial.coeff_C] at hc
    exact hc (by simp [Ne.symm hne])
  subst h0
  simp

/-- Every single-variable scalar multiple `C c * X i` is linear. -/
theorem isLinearPoly_C_mul_X {n : Nat} {R : Type} [CommSemiring R] (c : R) (i : Fin n) :
    IsLinearPoly (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin n) R) := by
  intro ν hν
  have hc := MvPolynomial.mem_support_iff.mp hν
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hc
  have hEq : Finsupp.single i 1 = ν := by
    by_contra hne
    exact hc (by simp [hne])
  subst hEq
  simp

/-- Linearity is closed under addition. -/
theorem isLinearPoly_add {n : Nat} {R : Type} [CommSemiring R]
    {P Q : MvPolynomial (Fin n) R} (hP : IsLinearPoly P) (hQ : IsLinearPoly Q) :
    IsLinearPoly (P + Q) := by
  classical
  intro ν hν
  rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
  · exact hP ν h1
  · exact hQ ν h2

/-- Linearity is preserved under coefficient ring homomorphisms `MvPolynomial.map ψ`. -/
theorem isLinearPoly_map {n : Nat} {R S : Type} [CommSemiring R] [CommSemiring S]
    (ψ : R →+* S) {P : MvPolynomial (Fin n) R} (hP : IsLinearPoly P) :
    IsLinearPoly (MvPolynomial.map ψ P) := by
  intro ν hν
  have hc := MvPolynomial.mem_support_iff.mp hν
  rw [MvPolynomial.coeff_map] at hc
  have hp : P.coeff ν ≠ 0 := fun h0 => hc (by simp [h0])
  exact hP ν (MvPolynomial.mem_support_iff.mpr hp)

private theorem subsetMono_sum_eq_card {n : Nat} (A : Finset (Fin n)) :
    (subsetMono A).sum (fun _ k => k) = A.card := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [subsetMono_apply]
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ A) = A := by
    ext i; simp
  rw [hfilt, Nat.cast_id]

/-- **Linear-Form Rank Upper Bound (`partMatrix_rank_linear_le_two`):**
For every disjoint `(Y, Z)` and every linear polynomial `L : MvPolynomial (Fin n) F` over a field
`F`, `(partMatrix Y Z L).rank ≤ 2`. -/
theorem partMatrix_rank_linear_le_two {n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    {L : MvPolynomial (Fin n) F} (hL : IsLinearPoly L) :
    (partMatrix Y Z L).rank ≤ 2 := by
  classical
  have hfac : HasFactorRank (partMatrix Y Z L) 2 := by
    let u : Fin 2 → ↥(Y.powerset) → F := fun t S =>
      if t = 0 then (if S.1 = ∅ then 1 else 0)
      else (if S.1 = ∅ then 0 else L.coeff (subsetMono S.1))
    let v : Fin 2 → ↥(Z.powerset) → F := fun t T =>
      if t = 0 then L.coeff (subsetMono T.1)
      else (if T.1 = ∅ then 1 else 0)
    refine ⟨u, v, ?_⟩
    ext S T
    simp only [partMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, u, v, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    by_cases hS : S.1 = ∅
    · simp [hS]
    · by_cases hT : T.1 = ∅
      · simp [hS, hT]
      · simp only [hS, hT, ↓reduceIte, zero_mul, mul_zero, add_zero]
        by_contra hne
        have hmem : subsetMono (S.1 ∪ T.1) ∈ L.support := MvPolynomial.mem_support_iff.mpr hne
        have hdeg := hL _ hmem
        rw [subsetMono_sum_eq_card] at hdeg
        have hdST : Disjoint S.1 T.1 :=
          hdisj.mono (Finset.mem_powerset.mp S.2) (Finset.mem_powerset.mp T.2)
        rw [Finset.card_union_of_disjoint hdST] at hdeg
        have hSc : 1 ≤ S.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hTc : 1 ≤ T.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
        omega
  exact Matrix.rank_le_of_hasFactorRank hfac

/-- A polynomial depending on the empty variable set is a constant `MvPolynomial.C (P.coeff 0)`. -/
theorem eq_C_of_dependsOnlyOn_empty {n : Nat} {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin n) R} (hP : DependsOnlyOn P ∅) :
    P = MvPolynomial.C (P.coeff 0) := by
  ext ν
  by_cases h0 : ν = 0
  · subst h0; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm h0)]
    have hex : ∃ i : Fin n, ν i ≠ 0 := by
      by_contra hall
      exact h0 (Finsupp.ext fun i => Classical.byContradiction fun hne => hall ⟨i, hne⟩)
    obtain ⟨i, hi⟩ := hex
    exact coeff_eq_zero_of_dependsOnlyOn hP hi (by simp)

/-! ## Section 2: Product-Depth-Indexed Alternating Syntactically Multilinear Trees -/

/-- Specification of a linear form `(constTerm, linTerms, vars)` over a commutative semiring `R`. -/
abbrev RawLinForm (R : Type) (n : Nat) : Type :=
  R × List (R × Fin n) × Finset (Fin n)

/-- Evaluate a `RawLinForm R n` as a multivariate polynomial `MvPolynomial (Fin n) R`. -/
noncomputable def RawLinForm.eval {R : Type} [CommSemiring R] {n : Nat}
    (L : RawLinForm R n) : MvPolynomial (Fin n) R :=
  MvPolynomial.C L.1 +
    (L.2.1.map fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2).sum

/-- Syntactic variable set of a `RawLinForm`. -/
def RawLinForm.vars {R : Type} {n : Nat} (L : RawLinForm R n) : Finset (Fin n) :=
  L.2.2

/-- Validity predicate for a `RawLinForm`: every variable in `linTerms` belongs to `vars`. -/
def RawLinForm.IsValid {R : Type} {n : Nat} (L : RawLinForm R n) : Prop :=
  ∀ p ∈ L.2.1, p.2 ∈ L.2.2

/-- Every valid `RawLinForm` depends only on its syntactic variable set. -/
theorem RawLinForm.eval_dependsOnlyOn {R : Type} [CommSemiring R] {n : Nat}
    {L : RawLinForm R n} (hL : L.IsValid) : DependsOnlyOn L.eval L.vars := by
  unfold RawLinForm.eval RawLinForm.vars
  refine dependsOnlyOn_add (dependsOnlyOn_C L.1 L.2.2) ?_
  have haux : ∀ (ts : List (R × Fin n)), (∀ p ∈ ts, p.2 ∈ L.2.2) →
      DependsOnlyOn (ts.map fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2).sum L.2.2 := by
    intro ts hts
    induction ts with
    | nil => simpa using dependsOnlyOn_zero (R := R) L.2.2
    | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        refine dependsOnlyOn_add ?_ (ih fun q hq => hts q (List.mem_cons_of_mem p hq))
        have hmul := dependsOnlyOn_mul (dependsOnlyOn_C p.1 (∅ : Finset (Fin n)))
          (dependsOnlyOn_X (R := R) (hts p List.mem_cons_self))
        simpa using hmul
  exact haux L.2.1 hL

/-- Every `RawLinForm` evaluates to a linear polynomial (`IsLinearPoly`). -/
theorem RawLinForm.eval_isLinearPoly {R : Type} [CommSemiring R] {n : Nat}
    (L : RawLinForm R n) : IsLinearPoly L.eval := by
  unfold RawLinForm.eval
  refine isLinearPoly_add (isLinearPoly_C L.1) ?_
  induction L.2.1 with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      simpa using isLinearPoly_C (n := n) (0 : R)
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact isLinearPoly_add (isLinearPoly_C_mul_X p.1 p.2) ih

/-- Map the scalar coefficients of a `RawLinForm` along a ring homomorphism `ψ : R →+* S`. -/
def RawLinForm.mapCoeff {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (L : RawLinForm R n) : RawLinForm S n :=
  (ψ L.1, L.2.1.map fun p => (ψ p.1, p.2), L.2.2)

/-- `RawLinForm.mapCoeff` commutes with `MvPolynomial.map ψ`. -/
theorem RawLinForm.eval_mapCoeff {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (L : RawLinForm R n) :
    (L.mapCoeff ψ).eval = MvPolynomial.map ψ L.eval := by
  unfold RawLinForm.eval RawLinForm.mapCoeff
  simp only [map_add, MvPolynomial.map_C]
  congr 1
  induction L.2.1 with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_X, ih]

/-- Unbounded-fan-in alternating syntactically multilinear `Π`-rooted tree of product depth `d + 1`
over a commutative semiring `R`. At `d = 0`, factors are linear forms (`ΠΣ`); at `d + 1`, factors
are sums of `RawProdML R n d` trees. -/
def RawProdML (R : Type) (n : Nat) : Nat → Type
  | 0 => R × List (RawLinForm R n)
  | d + 1 => R × List (List (RawProdML R n d) × Finset (Fin n))

/-- Syntactic variable set of a `RawProdML R n d` tree. -/
def RawProdML.vars {R : Type} {n : Nat} : ∀ {d : Nat}, RawProdML R n d → Finset (Fin n)
  | 0, (_, fs) => fs.foldr (fun L acc => L.vars ∪ acc) ∅
  | _ + 1, (_, fs) => fs.foldr (fun p acc => p.2 ∪ acc) ∅

/-- Formal polynomial evaluation of a `RawProdML R n d` tree in `MvPolynomial (Fin n) R`. -/
noncomputable def RawProdML.eval {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d : Nat}, RawProdML R n d → MvPolynomial (Fin n) R
  | 0, (c, fs) => MvPolynomial.C c * (fs.map RawLinForm.eval).prod
  | _ + 1, (c, fs) =>
      MvPolynomial.C c * (fs.map fun p => (p.1.map RawProdML.eval).sum).prod

/-- Syntactic multilinearity and non-empty-factor validity for `RawProdML R n d`. -/
def RawProdML.IsValid {R : Type} {n : Nat} : ∀ {d : Nat}, RawProdML R n d → Prop
  | 0, (_, fs) =>
      (fs.map RawLinForm.vars).Pairwise Disjoint ∧
      ∀ L ∈ fs, L.IsValid ∧ L.vars.Nonempty
  | _ + 1, (_, fs) =>
      (fs.map Prod.snd).Pairwise Disjoint ∧
      ∀ p ∈ fs, p.2.Nonempty ∧ ∀ t ∈ p.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ p.2

/-- Upper bound `B` on the fan-in of every internal `Σ` gate inside a `RawProdML R n d` tree. -/
def RawProdML.InternalSumFanInLe {R : Type} {n : Nat} (B : Nat) :
    ∀ {d : Nat}, RawProdML R n d → Prop
  | 0, (_, _) => True
  | _ + 1, (_, fs) =>
      ∀ p ∈ fs, p.1.length ≤ B ∧ ∀ t ∈ p.1, RawProdML.InternalSumFanInLe B t

/-- Scale the outer scalar multiplier of a `RawProdML R n d` tree by `a : R`. -/
def RawProdML.scale {R : Type} [Mul R] {n : Nat} (a : R) :
    ∀ {d : Nat}, RawProdML R n d → RawProdML R n d
  | 0, (c, fs) => (a * c, fs)
  | _ + 1, (c, fs) => (a * c, fs)

/-- `RawProdML.scale` preserves `vars`. -/
@[simp] theorem RawProdML.vars_scale {R : Type} [Mul R] {n d : Nat}
    (a : R) (t : RawProdML R n d) : RawProdML.vars (RawProdML.scale a t) = RawProdML.vars t := by
  cases d <;> rcases t with ⟨c, fs⟩ <;> rfl

/-- `RawProdML.scale` multiplies `eval` by `MvPolynomial.C a`. -/
theorem RawProdML.eval_scale {R : Type} [CommSemiring R] {n d : Nat}
    (a : R) (t : RawProdML R n d) :
    RawProdML.eval (RawProdML.scale a t) = MvPolynomial.C a * RawProdML.eval t := by
  cases d <;> rcases t with ⟨c, fs⟩ <;> simp [RawProdML.scale, RawProdML.eval, map_mul, mul_assoc]

/-- `RawProdML.scale` preserves `IsValid`. -/
theorem RawProdML.isValid_scale {R : Type} [Mul R] {n d : Nat}
    (a : R) {t : RawProdML R n d} (ht : RawProdML.IsValid t) :
    RawProdML.IsValid (RawProdML.scale a t) := by
  cases d <;> rcases t with ⟨c, fs⟩ <;> exact ht

/-- `RawProdML.scale` preserves `InternalSumFanInLe B`. -/
theorem RawProdML.internalSumFanInLe_scale {R : Type} [Mul R] {n d B : Nat}
    (a : R) {t : RawProdML R n d} (ht : RawProdML.InternalSumFanInLe B t) :
    RawProdML.InternalSumFanInLe B (RawProdML.scale a t) := by
  cases d <;> rcases t with ⟨c, fs⟩ <;> exact ht

/-- Constant tree of product depth `d + 1` with empty factor list. -/
def RawProdML.const {R : Type} {n : Nat} (c : R) : (d : Nat) → RawProdML R n d
  | 0 => (c, [])
  | _ + 1 => (c, [])

/-- `RawProdML.const c d` has empty variable set. -/
@[simp] theorem RawProdML.vars_const {R : Type} {n : Nat} (c : R) (d : Nat) :
    RawProdML.vars (RawProdML.const (n := n) c d) = ∅ := by
  cases d <;> rfl

/-- `RawProdML.const c d` evaluates to `MvPolynomial.C c`. -/
@[simp] theorem RawProdML.eval_const {R : Type} [CommSemiring R] {n : Nat} (c : R) (d : Nat) :
    RawProdML.eval (RawProdML.const (n := n) c d) = MvPolynomial.C c := by
  cases d <;> simp [RawProdML.const, RawProdML.eval]

/-- `RawProdML.const c d` is valid. -/
theorem RawProdML.isValid_const {R : Type} {n : Nat} (c : R) (d : Nat) :
    RawProdML.IsValid (RawProdML.const (n := n) c d) := by
  cases d <;> simp [RawProdML.const, RawProdML.IsValid]

/-- `RawProdML.const c d` satisfies `InternalSumFanInLe B` for every `B`. -/
theorem RawProdML.internalSumFanInLe_const {R : Type} {n : Nat} (c : R) (d B : Nat) :
    RawProdML.InternalSumFanInLe B (RawProdML.const (n := n) c d) := by
  cases d <;> simp [RawProdML.const, RawProdML.InternalSumFanInLe]

private theorem mem_foldr_union_iff {α β : Type} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨b, hb, hxb⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr hb, hxb⟩
      · rintro ⟨b, rfl | hb, hxb⟩
        · exact Or.inl hxb
        · exact Or.inr ⟨b, hb, hxb⟩

private theorem foldr_union_append {α β : Type} [DecidableEq β]
    (f : α → Finset β) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun a acc => f a ∪ acc) ∅ =
      l₁.foldr (fun a acc => f a ∪ acc) ∅ ∪ l₂.foldr (fun a acc => f a ∪ acc) ∅ := by
  ext x
  simp only [mem_foldr_union_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, h1 | h2, hx⟩
    · exact Or.inl ⟨a, h1, hx⟩
    · exact Or.inr ⟨a, h2, hx⟩
  · rintro (⟨a, h1, hx⟩ | ⟨a, h2, hx⟩)
    · exact ⟨a, Or.inl h1, hx⟩
    · exact ⟨a, Or.inr h2, hx⟩

private theorem dependsOnlyOn_list_sum {R : Type} [CommSemiring R] {n : Nat}
    {V : Finset (Fin n)} (Ps : List (MvPolynomial (Fin n) R))
    (h : ∀ P ∈ Ps, DependsOnlyOn P V) : DependsOnlyOn Ps.sum V := by
  induction Ps with
  | nil => simpa using dependsOnlyOn_zero (R := R) V
  | cons P tl ih =>
      simp only [List.sum_cons]
      exact dependsOnlyOn_add (h P List.mem_cons_self)
        (ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ))

private theorem dependsOnlyOn_list_prod {R : Type} [CommSemiring R] {n : Nat} {α : Type}
    (g : α → MvPolynomial (Fin n) R) (v : α → Finset (Fin n)) (l : List α)
    (h : ∀ a ∈ l, DependsOnlyOn (g a) (v a)) :
    DependsOnlyOn (l.map g).prod (l.foldr (fun a acc => v a ∪ acc) ∅) := by
  induction l with
  | nil => simpa using dependsOnlyOn_C (1 : R) (∅ : Finset (Fin n))
  | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.foldr_cons]
      exact dependsOnlyOn_mul (h a List.mem_cons_self)
        (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Every valid `RawProdML R n d` tree depends only on its syntactic variable set `t.vars`. -/
theorem RawProdML.eval_dependsOnlyOn {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d : Nat} (t : RawProdML R n d), RawProdML.IsValid t →
      DependsOnlyOn (RawProdML.eval t) (RawProdML.vars t)
  | 0, (c, fs), hval => by
      have hprod := dependsOnlyOn_list_prod RawLinForm.eval RawLinForm.vars fs
        (fun L hL => RawLinForm.eval_dependsOnlyOn (hval.2 L hL).1)
      have hmul := dependsOnlyOn_mul (dependsOnlyOn_C c (∅ : Finset (Fin n))) hprod
      simpa [RawProdML.eval, RawProdML.vars] using hmul
  | _ + 1, (c, fs), hval => by
      have hprod := dependsOnlyOn_list_prod
        (fun p => (p.1.map RawProdML.eval).sum) Prod.snd fs fun p hp => by
          refine dependsOnlyOn_list_sum _ fun P hP => ?_
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
          have htval := (hval.2 p hp).2 t ht
          exact dependsOnlyOn_mono htval.2 (RawProdML.eval_dependsOnlyOn t htval.1)
      have hmul := dependsOnlyOn_mul (dependsOnlyOn_C c (∅ : Finset (Fin n))) hprod
      simpa [RawProdML.eval, RawProdML.vars] using hmul

/-- Disjoint-variable merging of two same-depth `RawProdML R n d` product trees. -/
def RawProdML.merge {R : Type} [Mul R] {n : Nat} :
    ∀ {d : Nat}, RawProdML R n d → RawProdML R n d → RawProdML R n d
  | 0, (c₁, fs₁), (c₂, fs₂) => (c₁ * c₂, fs₁ ++ fs₂)
  | _ + 1, (c₁, fs₁), (c₂, fs₂) => (c₁ * c₂, fs₁ ++ fs₂)

/-- `RawProdML.merge` takes the union of variable sets. -/
theorem RawProdML.vars_merge {R : Type} [Mul R] {n d : Nat}
    (t₁ t₂ : RawProdML R n d) :
    RawProdML.vars (RawProdML.merge t₁ t₂) = RawProdML.vars t₁ ∪ RawProdML.vars t₂ := by
  cases d <;> rcases t₁ with ⟨c₁, fs₁⟩ <;> rcases t₂ with ⟨c₂, fs₂⟩ <;>
    exact foldr_union_append _ _ _

/-- `RawProdML.merge` multiplies formal evaluations identically. -/
theorem RawProdML.eval_merge {R : Type} [CommSemiring R] {n d : Nat}
    (t₁ t₂ : RawProdML R n d) :
    RawProdML.eval (RawProdML.merge t₁ t₂) = RawProdML.eval t₁ * RawProdML.eval t₂ := by
  cases d <;> rcases t₁ with ⟨c₁, fs₁⟩ <;> rcases t₂ with ⟨c₂, fs₂⟩ <;>
    (simp only [RawProdML.merge, RawProdML.eval, List.map_append, List.prod_append, map_mul]; ring)

/-- `RawProdML.merge` preserves `IsValid` whenever the two trees have disjoint variable sets. -/
theorem RawProdML.isValid_merge {R : Type} [Mul R] {n d : Nat}
    {t₁ t₂ : RawProdML R n d} (h₁ : RawProdML.IsValid t₁) (h₂ : RawProdML.IsValid t₂)
    (hdisj : Disjoint (RawProdML.vars t₁) (RawProdML.vars t₂)) :
    RawProdML.IsValid (RawProdML.merge t₁ t₂) := by
  cases d with
  | zero =>
      rcases t₁ with ⟨c₁, fs₁⟩
      rcases t₂ with ⟨c₂, fs₂⟩
      refine ⟨?_, fun L hL => ?_⟩
      · rw [List.map_append, List.pairwise_append]
        refine ⟨h₁.1, h₂.1, fun V₁ hV₁ V₂ hV₂ => ?_⟩
        obtain ⟨L₁, hL₁, rfl⟩ := List.mem_map.mp hV₁
        obtain ⟨L₂, hL₂, rfl⟩ := List.mem_map.mp hV₂
        have h1sub : L₁.vars ⊆ RawProdML.vars (d := 0) (c₁, fs₁) := fun x hx =>
          (mem_foldr_union_iff RawLinForm.vars fs₁ x).mpr ⟨L₁, hL₁, hx⟩
        have h2sub : L₂.vars ⊆ RawProdML.vars (d := 0) (c₂, fs₂) := fun x hx =>
          (mem_foldr_union_iff RawLinForm.vars fs₂ x).mpr ⟨L₂, hL₂, hx⟩
        exact hdisj.mono h1sub h2sub
      · rcases List.mem_append.mp hL with h | h
        · exact h₁.2 L h
        · exact h₂.2 L h
  | succ d' =>
      rcases t₁ with ⟨c₁, fs₁⟩
      rcases t₂ with ⟨c₂, fs₂⟩
      refine ⟨?_, fun p hp => ?_⟩
      · rw [List.map_append, List.pairwise_append]
        refine ⟨h₁.1, h₂.1, fun V₁ hV₁ V₂ hV₂ => ?_⟩
        obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hV₁
        obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hV₂
        have h1sub : p₁.2 ⊆ RawProdML.vars (d := d' + 1) (c₁, fs₁) := fun x hx =>
          (mem_foldr_union_iff Prod.snd fs₁ x).mpr ⟨p₁, hp₁, hx⟩
        have h2sub : p₂.2 ⊆ RawProdML.vars (d := d' + 1) (c₂, fs₂) := fun x hx =>
          (mem_foldr_union_iff Prod.snd fs₂ x).mpr ⟨p₂, hp₂, hx⟩
        exact hdisj.mono h1sub h2sub
      · rcases List.mem_append.mp hp with h | h
        · exact h₁.2 p h
        · exact h₂.2 p h

/-- `RawProdML.merge` preserves `InternalSumFanInLe B`. -/
theorem RawProdML.internalSumFanInLe_merge {R : Type} [Mul R] {n d B : Nat}
    {t₁ t₂ : RawProdML R n d} (h₁ : RawProdML.InternalSumFanInLe B t₁)
    (h₂ : RawProdML.InternalSumFanInLe B t₂) :
    RawProdML.InternalSumFanInLe B (RawProdML.merge t₁ t₂) := by
  cases d with
  | zero => trivial
  | succ d' =>
      rcases t₁ with ⟨c₁, fs₁⟩
      rcases t₂ with ⟨c₂, fs₂⟩
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact h₁ p h
      · exact h₂ p h

/-- Lift a `RawProdML R n d` by one product-depth level (`d → d + 1`), extracting its constant
coefficient when its variable set is empty. -/
noncomputable def RawProdML.liftExact {R : Type} [CommSemiring R] {n : Nat} {d : Nat}
    (t : RawProdML R n d) : RawProdML R n (d + 1) :=
  if (RawProdML.vars t).Nonempty then (1, [([t], RawProdML.vars t)])
  else ((RawProdML.eval t).coeff 0, [])

/-- `RawProdML.liftExact` preserves `vars`. -/
theorem RawProdML.vars_liftExact {R : Type} [CommSemiring R] {n d : Nat}
    (t : RawProdML R n d) : RawProdML.vars (RawProdML.liftExact t) = RawProdML.vars t := by
  by_cases h : (RawProdML.vars t).Nonempty
  · have hdef : RawProdML.liftExact t = (1, [([t], RawProdML.vars t)]) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp [RawProdML.vars]
  · have hdef : RawProdML.liftExact t = ((RawProdML.eval t).coeff 0, []) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp only [RawProdML.vars, List.foldr_nil]
    exact (Finset.not_nonempty_iff_eq_empty.mp h).symm

/-- `RawProdML.liftExact` preserves `eval` for every valid `t`. -/
theorem RawProdML.eval_liftExact {R : Type} [CommSemiring R] {n d : Nat}
    {t : RawProdML R n d} (ht : RawProdML.IsValid t) :
    RawProdML.eval (RawProdML.liftExact t) = RawProdML.eval t := by
  by_cases h : (RawProdML.vars t).Nonempty
  · have hdef : RawProdML.liftExact t = (1, [([t], RawProdML.vars t)]) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp [RawProdML.eval]
  · have hdef : RawProdML.liftExact t = ((RawProdML.eval t).coeff 0, []) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp only [RawProdML.eval, List.map_nil, List.prod_nil, mul_one]
    have hemp : RawProdML.vars t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hdep : DependsOnlyOn (RawProdML.eval t) ∅ := hemp ▸ RawProdML.eval_dependsOnlyOn t ht
    exact (eq_C_of_dependsOnlyOn_empty hdep).symm

/-- `RawProdML.liftExact` preserves `IsValid`. -/
theorem RawProdML.isValid_liftExact {R : Type} [CommSemiring R] {n d : Nat}
    {t : RawProdML R n d} (ht : RawProdML.IsValid t) :
    RawProdML.IsValid (RawProdML.liftExact t) := by
  by_cases h : (RawProdML.vars t).Nonempty
  · have hdef : RawProdML.liftExact t = (1, [([t], RawProdML.vars t)]) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp only [RawProdML.IsValid]
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨h, fun u hu => ?_⟩
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨ht, Finset.Subset.refl _⟩
  · have hdef : RawProdML.liftExact t = ((RawProdML.eval t).coeff 0, []) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp [RawProdML.IsValid]

/-- `RawProdML.liftExact` preserves `InternalSumFanInLe B` whenever `1 ≤ B`. -/
theorem RawProdML.internalSumFanInLe_liftExact {R : Type} [CommSemiring R] {n d B : Nat}
    (hB : 1 ≤ B) {t : RawProdML R n d} (ht : RawProdML.InternalSumFanInLe B t) :
    RawProdML.InternalSumFanInLe B (RawProdML.liftExact t) := by
  by_cases h : (RawProdML.vars t).Nonempty
  · have hdef : RawProdML.liftExact t = (1, [([t], RawProdML.vars t)]) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp only [RawProdML.InternalSumFanInLe]
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simpa using hB, fun u hu => ?_⟩
    simp only [List.mem_singleton] at hu
    subst hu
    exact ht
  · have hdef : RawProdML.liftExact t = ((RawProdML.eval t).coeff 0, []) := by
      simp only [RawProdML.liftExact, h, ↓reduceIte]; rfl
    rw [hdef]; simp [RawProdML.InternalSumFanInLe]

/-- Lift a `RawProdML R n d₁` tree to any higher product depth `d₂ ≥ d₁`. -/
noncomputable def RawProdML.liftTo {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ → RawProdML R n d₁ → RawProdML R n d₂
  | d₁, d₂, hle, t =>
      if h : d₁ = d₂ then h ▸ t
      else
        match d₂, hle, h with
        | 0, hle', hne => False.elim (hne (Nat.eq_zero_of_le_zero hle'))
        | _ + 1, hle', hne =>
            RawProdML.liftExact
              (RawProdML.liftTo (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle' hne)) t)

/-- `RawProdML.liftTo` preserves `vars`. -/
theorem RawProdML.vars_liftTo {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (t : RawProdML R n d₁),
      RawProdML.vars (RawProdML.liftTo hle t) = RawProdML.vars t
  | d₁, d₂, hle, t => by
      unfold RawProdML.liftTo
      split_ifs with h
      · subst h; rfl
      · cases d₂ with
        | zero => omega
        | succ d₂' =>
            dsimp only
            rw [RawProdML.vars_liftExact, RawProdML.vars_liftTo]

/-- `RawProdML.liftTo` preserves `IsValid`. -/
theorem RawProdML.isValid_liftTo {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {t : RawProdML R n d₁},
      RawProdML.IsValid t → RawProdML.IsValid (RawProdML.liftTo hle t)
  | d₁, d₂, hle, t, ht => by
      unfold RawProdML.liftTo
      split_ifs with h
      · subst h; exact ht
      · cases d₂ with
        | zero => omega
        | succ d₂' =>
            dsimp only
            exact RawProdML.isValid_liftExact (RawProdML.isValid_liftTo _ ht)

/-- `RawProdML.liftTo` preserves `eval` for valid trees. -/
theorem RawProdML.eval_liftTo {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {t : RawProdML R n d₁},
      RawProdML.IsValid t → RawProdML.eval (RawProdML.liftTo hle t) = RawProdML.eval t
  | d₁, d₂, hle, t, ht => by
      unfold RawProdML.liftTo
      split_ifs with h
      · subst h; rfl
      · cases d₂ with
        | zero => omega
        | succ d₂' =>
            dsimp only
            rw [RawProdML.eval_liftExact (RawProdML.isValid_liftTo _ ht),
              RawProdML.eval_liftTo _ ht]

/-- `RawProdML.liftTo` preserves `InternalSumFanInLe B` for `1 ≤ B`. -/
theorem RawProdML.internalSumFanInLe_liftTo {R : Type} [CommSemiring R] {n B : Nat}
    (hB : 1 ≤ B) :
    ∀ {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {t : RawProdML R n d₁},
      RawProdML.InternalSumFanInLe B t → RawProdML.InternalSumFanInLe B (RawProdML.liftTo hle t)
  | d₁, d₂, hle, t, ht => by
      unfold RawProdML.liftTo
      split_ifs with h
      · subst h; exact ht
      · cases d₂ with
        | zero => omega
        | succ d₂' =>
            dsimp only
            exact RawProdML.internalSumFanInLe_liftExact hB (RawProdML.internalSumFanInLe_liftTo hB _ ht)

/-- Map the scalar coefficients of a `RawProdML R n d` tree along `ψ : R →+* S`. -/
def RawProdML.mapCoeff {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) : ∀ {d : Nat}, RawProdML R n d → RawProdML S n d
  | 0, (c, fs) => (ψ c, fs.map (RawLinForm.mapCoeff ψ))
  | _ + 1, (c, fs) => (ψ c, fs.map fun p => (p.1.map (RawProdML.mapCoeff ψ), p.2))

/-- `RawProdML.mapCoeff` commutes with `MvPolynomial.map ψ`. -/
theorem RawProdML.eval_mapCoeff {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) : ∀ {d : Nat} (t : RawProdML R n d),
      RawProdML.eval (RawProdML.mapCoeff ψ t) = MvPolynomial.map ψ (RawProdML.eval t)
  | 0, (c, fs) => by
      simp only [RawProdML.mapCoeff, RawProdML.eval, map_mul, MvPolynomial.map_C]
      congr 1
      induction fs with
      | nil => simp
      | cons L tl ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, RawLinForm.eval_mapCoeff, ih]
  | _ + 1, (c, fs) => by
      simp only [RawProdML.mapCoeff, RawProdML.eval, map_mul, MvPolynomial.map_C]
      congr 1
      induction fs with
      | nil => simp
      | cons p tl ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, ih]
          congr 1
          induction p.1 with
          | nil => simp
          | cons u us ihu =>
              simp only [List.map_cons, List.sum_cons, map_add, RawProdML.eval_mapCoeff ψ u, ihu]

/-- **Base Product-of-Linear-Forms Rank Bound (`base_prod_rank_le_two_pow`):**
Over any field `F`, any valid `RawProdML F n 0` (product of `k` variable-disjoint linear forms)
has `(partMatrix Y Z (RawProdML.eval t)).rank ≤ 2 ^ k` for every disjoint `(Y, Z)`. -/
theorem base_prod_rank_le_two_pow {F : Type} [Field F] {n : Nat}
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    {c : F} {fs : List (RawLinForm F n)} (hval : RawProdML.IsValid (d := 0) (c, fs)) :
    (partMatrix Y Z (RawProdML.eval (d := 0) (c, fs))).rank ≤ 2 ^ fs.length := by
  have hsmul : (partMatrix Y Z (RawProdML.eval (d := 0) (c, fs))).rank ≤
      (partMatrix Y Z (fs.map RawLinForm.eval).prod).rank := by
    have heq : RawProdML.eval (d := 0) (c, fs) = c • (fs.map RawLinForm.eval).prod := by
      simp [RawProdML.eval, MvPolynomial.smul_eq_C_mul]
    rw [heq]
    exact partMatrix_rank_smul_le Y Z c _
  refine hsmul.trans ?_
  have haux : ∀ (ls : List (RawLinForm F n)),
      (ls.map RawLinForm.vars).Pairwise Disjoint →
      (∀ L ∈ ls, L.IsValid) →
      (partMatrix Y Z (ls.map RawLinForm.eval).prod).rank ≤ 2 ^ ls.length := by
    intro ls hpd hlv
    induction ls with
    | nil =>
        simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.pow_zero]
        have h1 : DependsOnlyOn (1 : MvPolynomial (Fin n) F) ∅ := by
          simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n))
        rw [partMatrix_rank_eq_inter Y Z ∅ _ h1]
        have hmin := partMatrix_rank_le_two_pow_min (Y ∩ ∅) (Z ∩ ∅) (1 : MvPolynomial (Fin n) F)
        simpa using hmin
    | cons L tl ih =>
        obtain ⟨hLdisj, htl_pd⟩ := List.pairwise_cons.mp hpd
        have hdisj_tl : Disjoint L.vars (tl.foldr (fun L' acc => L'.vars ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro x hxL hxtl
          obtain ⟨L', hL', hxL'⟩ := (mem_foldr_union_iff RawLinForm.vars tl x).mp hxtl
          exact Finset.disjoint_left.mp (hLdisj L'.vars (List.mem_map.mpr ⟨L', hL', rfl⟩)) hxL hxL'
        have hdepL : DependsOnlyOn L.eval L.vars :=
          RawLinForm.eval_dependsOnlyOn (hlv L List.mem_cons_self)
        have hdepTl : DependsOnlyOn (tl.map RawLinForm.eval).prod
            (tl.foldr (fun L' acc => L'.vars ∪ acc) ∅) :=
          dependsOnlyOn_list_prod RawLinForm.eval RawLinForm.vars tl
            (fun L' hL' => RawLinForm.eval_dependsOnlyOn (hlv L' (List.mem_cons_of_mem L hL')))
        simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
        rw [partMatrix_mul_rank_eq Y Z _ _ _ _ hdepL hdepTl hdisj_tl, Nat.mul_comm]
        exact Nat.mul_le_mul (ih htl_pd fun L' hL' => hlv L' (List.mem_cons_of_mem L hL'))
          (partMatrix_rank_linear_le_two hdisj (RawLinForm.eval_isLinearPoly L))
  exact haux fs hval.1 (fun L hL => (hval.2 L hL).1)

/-- Convert any valid `RawProdML R n d` tree into a `BlockProd R n` exposing its top-level
pairwise-disjoint non-empty variable blocks. -/
noncomputable def RawProdML.toBlockProd {R : Type} [CommSemiring R] {n : Nat} :
    ∀ {d : Nat} (t : RawProdML R n d), RawProdML.IsValid t → BlockProd R n
  | 0, (_, fs), hval =>
      { blocks := fs.map fun L => (L.vars, L.eval)
        pairwiseDisjoint := by
          rw [List.pairwise_map]
          exact List.pairwise_map.mp hval.1
        supported := fun p hp => by
          obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hp
          exact RawLinForm.eval_dependsOnlyOn (hval.2 L hL).1 }
  | _ + 1, (_, fs), hval =>
      { blocks := fs.map fun p => (p.2, (p.1.map RawProdML.eval).sum)
        pairwiseDisjoint := by
          rw [List.pairwise_map]
          exact List.pairwise_map.mp hval.1
        supported := fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          refine dependsOnlyOn_list_sum _ fun P hP => ?_
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
          have htval := (hval.2 p hp).2 t ht
          exact dependsOnlyOn_mono htval.2 (RawProdML.eval_dependsOnlyOn t htval.1) }

/-- Outer scalar factor of a `RawProdML R n d` tree. -/
def RawProdML.outerCoeff {R : Type} {n : Nat} : ∀ {d : Nat}, RawProdML R n d → R
  | 0, (c, _) => c
  | _ + 1, (c, _) => c

/-- Top-level product fan-in (number of non-empty variable-disjoint factors) of `RawProdML R n d`. -/
def RawProdML.topProdFanIn {R : Type} {n : Nat} : ∀ {d : Nat}, RawProdML R n d → Nat
  | 0, (_, fs) => fs.length
  | _ + 1, (_, fs) => fs.length

/-- `RawProdML.toBlockProd` recovers `t.eval` up to the outer scalar `t.outerCoeff`. -/
theorem RawProdML.eval_eq_outerCoeff_mul_toBlockProd {R : Type} [CommSemiring R] {n d : Nat}
    (t : RawProdML R n d) (ht : RawProdML.IsValid t) :
    RawProdML.eval t = MvPolynomial.C (RawProdML.outerCoeff t) * (RawProdML.toBlockProd t ht).eval := by
  cases d <;> rcases t with ⟨c, fs⟩ <;>
    (simp [RawProdML.eval, RawProdML.outerCoeff, RawProdML.toBlockProd, BlockProd.eval,
      List.map_map]; rfl)

/-- Every block of `t.toBlockProd ht` is non-empty, and the number of blocks equals `t.topProdFanIn`. -/
theorem RawProdML.toBlockProd_spec {R : Type} [CommSemiring R] {n d : Nat}
    (t : RawProdML R n d) (ht : RawProdML.IsValid t) :
    (RawProdML.toBlockProd t ht).blocks.length = RawProdML.topProdFanIn t ∧
    ∀ b ∈ (RawProdML.toBlockProd t ht).blocks, b.1.Nonempty := by
  cases d with
  | zero =>
      rcases t with ⟨c, fs⟩
      refine ⟨by simp [RawProdML.toBlockProd, RawProdML.topProdFanIn], fun b hb => ?_⟩
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hb
      exact (ht.2 L hL).2
  | succ d' =>
      rcases t with ⟨c, fs⟩
      refine ⟨by simp [RawProdML.toBlockProd, RawProdML.topProdFanIn], fun b hb => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      exact (ht.2 p hp).1

/-- Alternating syntactically multilinear `Σ`-rooted formula tree of product depth `d + 1`
over a commutative semiring `R`. -/
structure SumMLTree (R : Type) [CommSemiring R] (n d : Nat) where
  -- Summands (each a valid `RawProdML R n d` product tree).
  terms : List (RawProdML R n d)
  -- Syntactic multilinearity validity of every summand.
  valid : ∀ t ∈ terms, RawProdML.IsValid t

/-- Formal polynomial evaluated by a `SumMLTree R n d`. -/
noncomputable def SumMLTree.eval {R : Type} [CommSemiring R] {n d : Nat}
    (Φ : SumMLTree R n d) : MvPolynomial (Fin n) R :=
  (Φ.terms.map RawProdML.eval).sum

/-- Predicate asserting that every internal `Σ` gate inside `Φ` has fan-in at most `B`. -/
def SumMLTree.InternalSumFanInLe {R : Type} [CommSemiring R] {n d : Nat}
    (Φ : SumMLTree R n d) (B : Nat) : Prop :=
  ∀ t ∈ Φ.terms, RawProdML.InternalSumFanInLe B t

/-! ## Section 3: Unbounded-Fan-In Constant-Depth Syntactically Multilinear DAG Circuits -/

/-- Gate of an unbounded-fan-in arithmetic DAG circuit over `R` on `n` variables with `numGates`
gates: constants, input variables, weighted sums `∑ c_i u_i`, and products `c · ∏ u_i`. -/
inductive AC0Gate (R : Type) (n numGates : Nat)
  | const (c : R)
  | var (i : Fin n)
  | sum (terms : List (R × Fin numGates))
  | prod (c : R) (factors : List (Fin numGates))

/-- Fan-in (number of incoming wires) of a single `AC0Gate`. -/
def AC0Gate.fanIn {R : Type} {n numGates : Nat} : AC0Gate R n numGates → Nat
  | .const _ => 0
  | .var _ => 0
  | .sum ts => ts.length
  | .prod _ fs => fs.length

/-- Whether an `AC0Gate` is a `.sum` gate. -/
def AC0Gate.isSum {R : Type} {n numGates : Nat} : AC0Gate R n numGates → Bool
  | .sum _ => true
  | _ => false

/-- An **Unbounded-Fan-In Constant-Depth Syntactically Multilinear Arithmetic Circuit** (DAG)
over a commutative semiring `R` on `n` variables, with alternating `Σ`/`Π` layers (no `Σ` child
directly beneath a `Σ` gate), explicit syntactic variable sets `vars`, circuit depth `depth`,
and product depth `prodDepth`. -/
structure MultilinAC0Circuit (R : Type) [CommSemiring R] (n : Nat) where
  -- Number of gates in the DAG.
  numGates : Nat
  -- Gate specification for each node `g : Fin numGates`.
  gates : Fin numGates → AC0Gate R n numGates
  -- Designated output gate.
  output : Fin numGates
  -- Syntactic variable set `Var(g)` for each gate.
  vars : Fin numGates → Finset (Fin n)
  -- Acyclic depth annotation for each gate.
  depth : Fin numGates → Nat
  -- Product-depth annotation (maximum number of `Π` gates along any path from `g` to a leaf).
  prodDepth : Fin numGates → Nat
  -- Gate-by-gate structural, acyclicity, alternation, and syntactic multilinearity invariants.
  valid : ∀ g : Fin numGates, match gates g with
    | .const _ => vars g = ∅
    | .var i => vars g = {i}
    | .sum ts =>
        (∀ p ∈ ts,
          depth p.2 < depth g ∧
          prodDepth p.2 ≤ prodDepth g ∧
          vars p.2 ⊆ vars g ∧
          (gates p.2).isSum = false)
    | .prod _ fs =>
        1 ≤ prodDepth g ∧
        (fs.map vars).Pairwise Disjoint ∧
        (∀ u ∈ fs,
          depth u < depth g ∧
          prodDepth u + 1 ≤ prodDepth g ∧
          vars u ⊆ vars g)

/-- Total wire-plus-gate size `∑ g, (1 + (gates g).fanIn)` of a `MultilinAC0Circuit`. -/
def MultilinAC0Circuit.size {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) : Nat :=
  ∑ g : Fin C.numGates, (1 + (C.gates g).fanIn)

/-- Every gate's fan-in is bounded by `C.size`, and `1 ≤ C.size` (since `output : Fin numGates`). -/
theorem MultilinAC0Circuit.fanIn_le_size {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) (g : Fin C.numGates) :
    (C.gates g).fanIn ≤ C.size ∧ 1 ≤ C.size := by
  have hsingle : 1 + (C.gates g).fanIn ≤ C.size :=
    Finset.single_le_sum (f := fun x : Fin C.numGates => 1 + (C.gates x).fanIn)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  exact ⟨by omega, by omega⟩

/-- Evaluate gate `g` of `C` recursively by well-founded induction on `C.depth g`. -/
noncomputable def MultilinAC0Circuit.evalGate {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) (g : Fin C.numGates) : MvPolynomial (Fin n) R :=
  match hg : C.gates g with
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .sum ts =>
      (ts.attach.map fun ⟨p, hp⟩ =>
        have hlt : C.depth p.2 < C.depth g := by
          have hv := C.valid g; rw [hg] at hv; exact (hv p hp).1
        MvPolynomial.C p.1 * C.evalGate p.2).sum
  | .prod c fs =>
      MvPolynomial.C c *
        (fs.attach.map fun ⟨u, hu⟩ =>
          have hlt : C.depth u < C.depth g := by
            have hv := C.valid g; rw [hg] at hv; exact (hv.2.2 u hu).1
          C.evalGate u).prod
termination_by C.depth g

/-- Formal polynomial evaluated at the output gate of `C`. -/
noncomputable def MultilinAC0Circuit.eval {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) : MvPolynomial (Fin n) R :=
  C.evalGate C.output

/-- Unfolding lemma for `MultilinAC0Circuit.evalGate` on a `.const` gate. -/
theorem MultilinAC0Circuit.evalGate_const {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) {g : Fin C.numGates} {c : R} (hg : C.gates g = .const c) :
    C.evalGate g = MvPolynomial.C c := by
  rw [MultilinAC0Circuit.evalGate]
  split
  · rename_i c' hc; rw [hg] at hc; cases hc; rfl
  · rename_i i hi; rw [hg] at hi; cases hi
  · rename_i ts hts; rw [hg] at hts; cases hts
  · rename_i c' fs hfs; rw [hg] at hfs; cases hfs

/-- Unfolding lemma for `MultilinAC0Circuit.evalGate` on a `.var` gate. -/
theorem MultilinAC0Circuit.evalGate_var {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) {g : Fin C.numGates} {i : Fin n} (hg : C.gates g = .var i) :
    C.evalGate g = MvPolynomial.X i := by
  rw [MultilinAC0Circuit.evalGate]
  split
  · rename_i c hc; rw [hg] at hc; cases hc
  · rename_i i' hi; rw [hg] at hi; cases hi; rfl
  · rename_i ts hts; rw [hg] at hts; cases hts
  · rename_i c fs hfs; rw [hg] at hfs; cases hfs

/-- Unfolding lemma for `MultilinAC0Circuit.evalGate` on a `.sum` gate. -/
theorem MultilinAC0Circuit.evalGate_sum {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) {g : Fin C.numGates} {ts : List (R × Fin C.numGates)}
    (hg : C.gates g = .sum ts) :
    C.evalGate g = (ts.map fun p => MvPolynomial.C p.1 * C.evalGate p.2).sum := by
  rw [MultilinAC0Circuit.evalGate]
  split
  · rename_i c hc; rw [hg] at hc; cases hc
  · rename_i i hi; rw [hg] at hi; cases hi
  · rename_i ts' hts; rw [hg] at hts; cases hts
    congr 1
    rw [List.map_attach_eq_pmap]
    simp [List.pmap_eq_map]
  · rename_i c fs hfs; rw [hg] at hfs; cases hfs

/-- Unfolding lemma for `MultilinAC0Circuit.evalGate` on a `.prod` gate. -/
theorem MultilinAC0Circuit.evalGate_prod {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) {g : Fin C.numGates} {c : R} {fs : List (Fin C.numGates)}
    (hg : C.gates g = .prod c fs) :
    C.evalGate g = MvPolynomial.C c * (fs.map C.evalGate).prod := by
  rw [MultilinAC0Circuit.evalGate]
  split
  · rename_i c' hc; rw [hg] at hc; cases hc
  · rename_i i hi; rw [hg] at hi; cases hi
  · rename_i ts hts; rw [hg] at hts; cases hts
  · rename_i c' fs' hfs; rw [hg] at hfs; cases hfs
    congr 2
    rw [List.map_attach_eq_pmap]
    simp [List.pmap_eq_map]

/-- Every gate `g` of `MultilinAC0Circuit` depends only on `C.vars g`. -/
theorem MultilinAC0Circuit.evalGate_dependsOnlyOn {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) : ∀ g : Fin C.numGates, DependsOnlyOn (C.evalGate g) (C.vars g) := by
  intro g
  suffices h : ∀ k (g : Fin C.numGates), C.depth g ≤ k → DependsOnlyOn (C.evalGate g) (C.vars g) from
    h (C.depth g) g (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          rw [C.evalGate_const hg]
          exact dependsOnlyOn_C c (C.vars g)
      | var i =>
          rw [C.evalGate_var hg]
          rw [hg] at hv
          exact dependsOnlyOn_X (by rw [hv]; simp)
      | sum ts =>
          rw [C.evalGate_sum hg]
          rw [hg] at hv
          cases ts with
          | nil => simpa using dependsOnlyOn_zero (R := R) (C.vars g)
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [C.evalGate_prod hg]
          rw [hg] at hv
          cases fs with
          | nil => simpa using dependsOnlyOn_C c (C.vars g)
          | cons u _ => have := (hv.2.2 u List.mem_cons_self).1; omega
  | succ k ih =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          rw [C.evalGate_const hg]
          exact dependsOnlyOn_C c (C.vars g)
      | var i =>
          rw [C.evalGate_var hg]
          rw [hg] at hv
          exact dependsOnlyOn_X (by rw [hv]; simp)
      | sum ts =>
          rw [C.evalGate_sum hg]
          rw [hg] at hv
          refine dependsOnlyOn_list_sum _ fun P hP => ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
          have hdep := ih p.2 (by have := (hv p hp).1; omega)
          have hmul := dependsOnlyOn_mul (dependsOnlyOn_C p.1 (∅ : Finset (Fin n)))
            (dependsOnlyOn_mono (hv p hp).2.2.1 hdep)
          simpa using hmul
      | prod c fs =>
          rw [C.evalGate_prod hg]
          rw [hg] at hv
          have hprod : DependsOnlyOn (fs.map C.evalGate).prod (C.vars g) := by
            have haux : ∀ (us : List (Fin C.numGates)),
                (∀ u ∈ us, C.depth u < C.depth g ∧ C.vars u ⊆ C.vars g) →
                DependsOnlyOn (us.map C.evalGate).prod (C.vars g) := by
              intro us hus
              induction us with
              | nil => simpa using dependsOnlyOn_C (1 : R) (C.vars g)
              | cons u tl ihtl =>
                  simp only [List.map_cons, List.prod_cons]
                  have hu := hus u List.mem_cons_self
                  have h1 := dependsOnlyOn_mono hu.2 (ih u (by omega))
                  have h2 := ihtl fun w hw => hus w (List.mem_cons_of_mem u hw)
                  have hmul := dependsOnlyOn_mul h1 h2
                  simpa using hmul
            exact haux fs fun u hu => ⟨(hv.2.2 u hu).1, (hv.2.2 u hu).2.2⟩
          have hmul := dependsOnlyOn_mul (dependsOnlyOn_C c (∅ : Finset (Fin n))) hprod
          simpa using hmul

/-- Projection of a `MultilinAC0Circuit F N` onto a `k`-variable subset via `(emb, inv)`:
variables outside the image of `emb` become scalar constants in `MvPolynomial (Fin N) F`,
preserving `numGates`, `size`, `depth`, `prodDepth`, alternation, and syntactic multilinearity. -/
noncomputable def MultilinAC0Circuit.project {F : Type} [CommSemiring F] {N k : Nat}
    (emb : Fin k → Fin N) (inv : Fin N → Option (Fin k))
    (_hleft : ∀ j, inv (emb j) = some j)
    (hright : ∀ v j, inv v = some j → emb j = v)
    (C : MultilinAC0Circuit F N) :
    MultilinAC0Circuit (MvPolynomial (Fin N) F) k where
  numGates := C.numGates
  gates g := match C.gates g with
    | .const c => .const (MvPolynomial.C c)
    | .var v => match inv v with
        | some j => .var j
        | none => .const (MvPolynomial.X v)
    | .sum ts => .sum (ts.map fun p => (MvPolynomial.C p.1, p.2))
    | .prod c fs => .prod (MvPolynomial.C c) fs
  output := C.output
  vars g := (C.vars g).biUnion fun v => match inv v with
    | some j => {j}
    | none => ∅
  depth := C.depth
  prodDepth := C.prodDepth
  valid g := by
    have hv := C.valid g
    cases hg : C.gates g with
    | const c =>
        rw [hg] at hv
        simp [hv]
    | var v =>
        rw [hg] at hv
        cases hinv : inv v with
        | some j => simp [hv, hinv]
        | none => simp [hv, hinv]
    | sum ts =>
        rw [hg] at hv
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hqv := hv q hq
        refine ⟨hqv.1, hqv.2.1, ?_, ?_⟩
        · intro j hj
          obtain ⟨v, hv1, hv2⟩ := Finset.mem_biUnion.mp hj
          exact Finset.mem_biUnion.mpr ⟨v, hqv.2.2.1 hv1, hv2⟩
        · cases hgq : C.gates q.2 with
          | const _ => simp [AC0Gate.isSum]
          | var v =>
              dsimp only
              cases inv v <;> rfl
          | sum _ =>
              have hs := hqv.2.2.2
              rw [hgq] at hs
              simp [AC0Gate.isSum] at hs
          | prod _ _ => simp [AC0Gate.isSum]
    | prod c fs =>
        rw [hg] at hv
        refine ⟨hv.1, ?_, fun u hu => ?_⟩
        · rw [List.pairwise_map]
          have hpd := List.pairwise_map.mp hv.2.1
          refine hpd.imp fun {u₁ u₂} hd => ?_
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          obtain ⟨v₁, hv₁, hjv₁⟩ := Finset.mem_biUnion.mp hj₁
          obtain ⟨v₂, hv₂, hjv₂⟩ := Finset.mem_biUnion.mp hj₂
          cases h1 : inv v₁ with
          | none => simp [h1] at hjv₁
          | some j₁ =>
              cases h2 : inv v₂ with
              | none => simp [h2] at hjv₂
              | some j₂ =>
                  simp only [h1, Finset.mem_singleton] at hjv₁
                  simp only [h2, Finset.mem_singleton] at hjv₂
                  subst hjv₁; subst hjv₂
                  have heq : v₁ = v₂ := (hright v₁ j h1).symm.trans (hright v₂ j h2)
                  exact Finset.disjoint_left.mp hd hv₁ (heq ▸ hv₂)
        · have huv := hv.2.2 u hu
          refine ⟨huv.1, huv.2.1, fun j hj => ?_⟩
          obtain ⟨v, hv1, hv2⟩ := Finset.mem_biUnion.mp hj
          exact Finset.mem_biUnion.mpr ⟨v, huv.2.2 hv1, hv2⟩

/-- `MultilinAC0Circuit.project` preserves exact wire-plus-gate size. -/
theorem MultilinAC0Circuit.project_size {F : Type} [CommSemiring F] {N k : Nat}
    (emb : Fin k → Fin N) (inv : Fin N → Option (Fin k))
    (hleft : ∀ j, inv (emb j) = some j)
    (hright : ∀ v j, inv v = some j → emb j = v)
    (C : MultilinAC0Circuit F N) :
    (C.project emb inv hleft hright).size = C.size := by
  unfold MultilinAC0Circuit.size
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only [MultilinAC0Circuit.project]
  cases hg : C.gates g with
  | const _ => rfl
  | var v =>
      dsimp only
      cases inv v <;> rfl
  | sum ts => simp [AC0Gate.fanIn]
  | prod _ _ => rfl

/-- Evaluating the projected circuit's polynomial under `MvPolynomial.map (MvPolynomial.eval assign)`
equals substituting `X j` for `inv v = some j` and `C (assign v)` for `inv v = none` in `C.eval`. -/
theorem MultilinAC0Circuit.map_eval_project {F : Type} [CommSemiring F] {N k : Nat}
    (emb : Fin k → Fin N) (inv : Fin N → Option (Fin k))
    (hleft : ∀ j, inv (emb j) = some j)
    (hright : ∀ v j, inv v = some j → emb j = v)
    (assign : Fin N → F) (C : MultilinAC0Circuit F N) :
    MvPolynomial.map (MvPolynomial.eval assign) (C.project emb inv hleft hright).eval =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun v => match inv v with | some j => MvPolynomial.X j | none => MvPolynomial.C (assign v))
        C.eval := by
  let subst : Fin N → MvPolynomial (Fin k) F := fun v =>
    match inv v with | some j => MvPolynomial.X j | none => MvPolynomial.C (assign v)
  suffices h : ∀ d (g : Fin C.numGates), C.depth g ≤ d →
      MvPolynomial.map (MvPolynomial.eval assign) ((C.project emb inv hleft hright).evalGate g) =
        MvPolynomial.eval₂ MvPolynomial.C subst (C.evalGate g) from
    h (C.depth C.output) C.output (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          have hgp : (C.project emb inv hleft hright).gates g = .const (MvPolynomial.C c) := by
            simp [MultilinAC0Circuit.project, hg]
          rw [C.evalGate_const hg, (C.project emb inv hleft hright).evalGate_const hgp]
          simp
      | var v =>
          rw [C.evalGate_var hg]
          cases hinv : inv v with
          | some j =>
              have hgp : (C.project emb inv hleft hright).gates g = .var j := by
                simp [MultilinAC0Circuit.project, hg, hinv]
              rw [(C.project emb inv hleft hright).evalGate_var hgp]
              simp [subst, hinv]
          | none =>
              have hgp : (C.project emb inv hleft hright).gates g = .const (MvPolynomial.X v) := by
                simp [MultilinAC0Circuit.project, hg, hinv]
              rw [(C.project emb inv hleft hright).evalGate_const hgp]
              simp [subst, hinv]
      | sum ts =>
          rw [hg] at hv
          cases ts with
          | nil =>
              have hgp : (C.project emb inv hleft hright).gates g = .sum [] := by
                simp [MultilinAC0Circuit.project, hg]
              rw [C.evalGate_sum hg, (C.project emb inv hleft hright).evalGate_sum hgp]
              simp
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [hg] at hv
          cases fs with
          | nil =>
              have hgp : (C.project emb inv hleft hright).gates g = .prod (MvPolynomial.C c) [] := by
                simp [MultilinAC0Circuit.project, hg]
              rw [C.evalGate_prod hg, (C.project emb inv hleft hright).evalGate_prod hgp]
              simp
          | cons u _ => have := (hv.2.2 u List.mem_cons_self).1; omega
  | succ d ih =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          have hgp : (C.project emb inv hleft hright).gates g = .const (MvPolynomial.C c) := by
            simp [MultilinAC0Circuit.project, hg]
          rw [C.evalGate_const hg, (C.project emb inv hleft hright).evalGate_const hgp]
          simp
      | var v =>
          rw [C.evalGate_var hg]
          cases hinv : inv v with
          | some j =>
              have hgp : (C.project emb inv hleft hright).gates g = .var j := by
                simp [MultilinAC0Circuit.project, hg, hinv]
              rw [(C.project emb inv hleft hright).evalGate_var hgp]
              simp [subst, hinv]
          | none =>
              have hgp : (C.project emb inv hleft hright).gates g = .const (MvPolynomial.X v) := by
                simp [MultilinAC0Circuit.project, hg, hinv]
              rw [(C.project emb inv hleft hright).evalGate_const hgp]
              simp [subst, hinv]
      | sum ts =>
          rw [hg] at hv
          have hgp : (C.project emb inv hleft hright).gates g =
              .sum (ts.map fun p => (MvPolynomial.C p.1, p.2)) := by
            simp [MultilinAC0Circuit.project, hg]
          rw [C.evalGate_sum hg, (C.project emb inv hleft hright).evalGate_sum hgp]
          change MvPolynomial.map (MvPolynomial.eval assign) _ =
            MvPolynomial.eval₂Hom MvPolynomial.C subst _
          have hsum_map : ∀ (l : List (F × Fin C.numGates)),
              (∀ p ∈ l, C.depth p.2 ≤ d) →
              MvPolynomial.map (MvPolynomial.eval assign)
                ((l.map fun p => MvPolynomial.C (MvPolynomial.C p.1) *
                  (C.project emb inv hleft hright).evalGate p.2).sum) =
              MvPolynomial.eval₂Hom MvPolynomial.C subst
                ((l.map fun p => MvPolynomial.C p.1 * C.evalGate p.2).sum) := by
            intro l hl
            induction l with
            | nil => simp
            | cons p tl ihtl =>
                simp only [List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.map_C,
                  MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C]
                rw [ih p.2 (hl p List.mem_cons_self), ihtl fun q hq => hl q (List.mem_cons_of_mem p hq)]
                rfl
          rw [List.map_map]
          exact hsum_map ts fun p hp => by have := (hv p hp).1; omega
      | prod c fs =>
          rw [hg] at hv
          have hgp : (C.project emb inv hleft hright).gates g = .prod (MvPolynomial.C c) fs := by
            simp [MultilinAC0Circuit.project, hg]
          rw [C.evalGate_prod hg, (C.project emb inv hleft hright).evalGate_prod hgp]
          change MvPolynomial.map (MvPolynomial.eval assign) _ =
            MvPolynomial.eval₂Hom MvPolynomial.C subst _
          simp only [map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C]
          congr 1
          let fP : Fin C.numGates → MvPolynomial (Fin k) (MvPolynomial (Fin N) F) :=
            fun u => (C.project emb inv hleft hright).evalGate u
          have hprod_map : ∀ (us : List (Fin C.numGates)),
              (∀ u ∈ us, C.depth u ≤ d) →
              MvPolynomial.map (MvPolynomial.eval assign) ((us.map fP).prod) =
              MvPolynomial.eval₂Hom MvPolynomial.C subst ((us.map C.evalGate).prod) := by
            intro us hus
            induction us with
            | nil => simp
            | cons u tl ihtl =>
                simp only [List.map_cons, List.prod_cons, map_mul]
                have h1 : MvPolynomial.map (MvPolynomial.eval assign) (fP u) =
                    MvPolynomial.eval₂Hom MvPolynomial.C subst (C.evalGate u) :=
                  ih u (hus u List.mem_cons_self)
                have h2 := ihtl fun w hw => hus w (List.mem_cons_of_mem u hw)
                rw [h1, h2]
          exact hprod_map fs fun u hu => by have := (hv.2.2 u hu).1; omega

/-- Convert any gate of `prodDepth = 0` in a `MultilinAC0Circuit` into a `RawLinForm R n`
preserving exact evaluation and syntactic variable set. -/
noncomputable def MultilinAC0Circuit.gateToLinForm {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) (g : Fin C.numGates) (h0 : C.prodDepth g = 0) :
    RawLinForm R n :=
  match hg : C.gates g with
  | .const c => (c, [], C.vars g)
  | .var i => (0, [(1, i)], C.vars g)
  | .sum ts =>
      let pairs : List (R × RawLinForm R n) :=
        ts.attach.map fun ⟨p, hp⟩ =>
          have hlt : C.depth p.2 < C.depth g := by
            have hv := C.valid g; rw [hg] at hv; exact (hv p hp).1
          have hp0 : C.prodDepth p.2 = 0 := by
            have hv := C.valid g; rw [hg] at hv; have := (hv p hp).2.1; omega
          (p.1, C.gateToLinForm p.2 hp0)
      let c0 : R := (pairs.map fun q => q.1 * q.2.1).sum
      let lt : List (R × Fin n) :=
        pairs.flatMap fun q => q.2.2.1.map fun r => (q.1 * r.1, r.2)
      (c0, lt, C.vars g)
  | .prod _ _ =>
      False.elim (by have hv := C.valid g; rw [hg] at hv; omega)
termination_by C.depth g

/-- Correctness of `MultilinAC0Circuit.gateToLinForm`: preserves `vars`, `IsValid`, and `eval`. -/
theorem MultilinAC0Circuit.gateToLinForm_spec {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) :
    ∀ (g : Fin C.numGates) (h0 : C.prodDepth g = 0),
      (C.gateToLinForm g h0).vars = C.vars g ∧
      (C.gateToLinForm g h0).IsValid ∧
      (C.gateToLinForm g h0).eval = C.evalGate g := by
  suffices h : ∀ k (g : Fin C.numGates) (h0 : C.prodDepth g = 0), C.depth g ≤ k →
      (C.gateToLinForm g h0).vars = C.vars g ∧
      (C.gateToLinForm g h0).IsValid ∧
      (C.gateToLinForm g h0).eval = C.evalGate g from
    fun g h0 => h (C.depth g) g h0 (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
      intro g h0 hdg
      have hv := C.valid g
      rw [MultilinAC0Circuit.gateToLinForm]
      split
      · rename_i c hg
        rw [C.evalGate_const hg]
        exact ⟨rfl, by simp [RawLinForm.IsValid], by simp [RawLinForm.eval]⟩
      · rename_i i hg
        rw [C.evalGate_var hg]; rw [hg] at hv
        refine ⟨rfl, fun p hp => ?_, by simp [RawLinForm.eval]⟩
        simp only [List.mem_singleton] at hp; subst hp; rw [hv]; simp
      · rename_i ts hg
        rw [hg] at hv
        cases ts with
        | nil =>
            rw [C.evalGate_sum hg]
            exact ⟨rfl, by simp [RawLinForm.IsValid], by simp [RawLinForm.eval]⟩
        | cons p _ => have := (hv p List.mem_cons_self).1; omega
      · rename_i _ _ hg; rw [hg] at hv; omega
  | succ k ih =>
      intro g h0 hdg
      have hv := C.valid g
      rw [MultilinAC0Circuit.gateToLinForm]
      split
      · rename_i c hg
        rw [C.evalGate_const hg]
        exact ⟨rfl, by simp [RawLinForm.IsValid], by simp [RawLinForm.eval]⟩
      · rename_i i hg
        rw [C.evalGate_var hg]; rw [hg] at hv
        refine ⟨rfl, fun p hp => ?_, by simp [RawLinForm.eval]⟩
        simp only [List.mem_singleton] at hp; subst hp; rw [hv]; simp
      · rename_i ts hg
        rw [hg] at hv
        rw [C.evalGate_sum hg]
        refine ⟨rfl, ?_, ?_⟩
        · intro r hr
          obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
          obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hq
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hrq
          have hp0 : C.prodDepth p.2 = 0 := by have := (hv p hp).2.1; omega
          have hsp := ih p.2 hp0 (by have := (hv p hp).1; omega)
          have hr0v : r0.2 ∈ C.vars p.2 := hsp.1 ▸ hsp.2.1 r0 hr0
          exact (hv p hp).2.2.1 hr0v
        · unfold RawLinForm.eval
          dsimp only
          have hpair_eval : ∀ (l : List (R × RawLinForm R n)),
              MvPolynomial.C (l.map fun q => q.1 * q.2.1).sum +
                ((l.flatMap fun q => q.2.2.1.map fun r => (q.1 * r.1, r.2)).map
                  fun r => MvPolynomial.C r.1 * MvPolynomial.X r.2).sum =
              (l.map fun q => MvPolynomial.C q.1 * q.2.eval).sum := by
            intro l
            induction l with
            | nil => simp
            | cons q tl ihtl =>
                simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                  List.sum_append, map_add, map_mul]
                have hinner : ((q.2.2.1.map fun r => (q.1 * r.1, r.2)).map
                    fun r => MvPolynomial.C r.1 * MvPolynomial.X r.2).sum =
                    MvPolynomial.C q.1 * (q.2.2.1.map fun r =>
                      MvPolynomial.C r.1 * MvPolynomial.X r.2).sum := by
                  induction q.2.2.1 with
                  | nil => simp
                  | cons r rs ihr =>
                      simp only [List.map_cons, List.sum_cons, map_mul, mul_add, mul_assoc, ihr]
                rw [hinner, ← ihtl]
                unfold RawLinForm.eval
                ring
          rw [hpair_eval]
          rw [List.map_map]
          have hcongr : (ts.attach.map
              ((fun q : R × RawLinForm R n => MvPolynomial.C q.1 * q.2.eval) ∘
                fun ⟨p, hp⟩ => (p.1, C.gateToLinForm p.2 (by have := (hv p hp).2.1; omega)))) =
              ts.map fun p => MvPolynomial.C p.1 * C.evalGate p.2 := by
            rw [List.map_attach_eq_pmap]
            have hpm : ∀ (l : List (R × Fin C.numGates)) (P : R × Fin C.numGates → Prop)
                (hP : ∀ p, P p → C.prodDepth p.2 = 0 ∧ C.depth p.2 ≤ k)
                (hl : ∀ p ∈ l, P p),
                l.pmap (fun p hp => MvPolynomial.C p.1 * (C.gateToLinForm p.2 (hP p hp).1).eval) hl =
                l.map fun p => MvPolynomial.C p.1 * C.evalGate p.2 := by
              intro l P hP hl
              induction l with
              | nil => rfl
              | cons p tl ihtl =>
                  simp only [List.pmap, List.map_cons]
                  have hsp := ih p.2 (hP p (hl p List.mem_cons_self)).1
                    (hP p (hl p List.mem_cons_self)).2
                  rw [hsp.2.2, ihtl (fun q hq => hl q (List.mem_cons_of_mem p hq))]
            exact hpm ts (fun p => p ∈ ts)
              (fun p hp => ⟨by have := (hv p hp).2.1; omega, by have := (hv p hp).1; omega⟩)
              (fun _ hp => hp)
          exact congrArg List.sum hcongr
      · rename_i _ _ hg; rw [hg] at hv; omega

-- Helper to combine a list of child `SumMLTree` terms into a single `RawProdML R n (d + 1)`,
-- absorbing empty-variable (constant) children into the outer scalar `c`.
private noncomputable def packProdFactors {R : Type} [CommSemiring R] {n d : Nat}
    (c : R) (children : List (List (RawProdML R n d) × Finset (Fin n))) :
    RawProdML R n (d + 1) :=
  let constProd : R := (children.filterMap fun p =>
    if p.2.Nonempty then none else some ((p.1.map RawProdML.eval).sum.coeff 0)).prod
  let nonEmptyFactors := children.filter fun p => decide p.2.Nonempty
  (c * constProd, nonEmptyFactors)

private theorem packProdFactors_spec {R : Type} [CommSemiring R] {n d B : Nat}
    (c : R) (children : List (List (RawProdML R n d) × Finset (Fin n)))
    (hpd : (children.map Prod.snd).Pairwise Disjoint)
    (hsup : ∀ p ∈ children, p.1.length ≤ B ∧
      ∀ t ∈ p.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ p.2 ∧ RawProdML.InternalSumFanInLe B t) :
    RawProdML.IsValid (packProdFactors c children) ∧
    RawProdML.InternalSumFanInLe B (packProdFactors c children) ∧
    RawProdML.vars (packProdFactors c children) ⊆ children.foldr (fun p acc => p.2 ∪ acc) ∅ ∧
    RawProdML.eval (packProdFactors c children) =
      MvPolynomial.C c * (children.map fun p => (p.1.map RawProdML.eval).sum).prod := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_⟩
    · have hsub : ((children.filter fun p => decide p.2.Nonempty).map Prod.snd).Sublist
          (children.map Prod.snd) := List.Sublist.map _ (List.filter_sublist)
      exact hpd.sublist hsub
    · have hp' := List.mem_filter.mp hp
      exact ⟨of_decide_eq_true hp'.2, fun t ht =>
        ⟨((hsup p hp'.1).2 t ht).1, ((hsup p hp'.1).2 t ht).2.1⟩⟩
  · intro p hp
    have hp' := List.mem_filter.mp hp
    exact ⟨(hsup p hp'.1).1, fun t ht => ((hsup p hp'.1).2 t ht).2.2⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := (mem_foldr_union_iff Prod.snd _ x).mp hx
    exact (mem_foldr_union_iff Prod.snd children x).mpr ⟨p, (List.mem_filter.mp hp).1, hxp⟩
  · unfold packProdFactors
    change MvPolynomial.C (c * _) * _ = _
    rw [map_mul, mul_assoc]
    congr 1
    induction children with
    | nil => simp
    | cons p tl ih =>
        have hsup_tl : ∀ q ∈ tl, q.1.length ≤ B ∧
            ∀ t ∈ q.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ q.2 ∧
              RawProdML.InternalSumFanInLe B t :=
          fun q hq => hsup q (List.mem_cons_of_mem p hq)
        have hpd_tl : (tl.map Prod.snd).Pairwise Disjoint := (List.pairwise_cons.mp hpd).2
        have ihtl := ih hpd_tl hsup_tl
        by_cases hne : p.2.Nonempty
        · simp only [List.filterMap_cons, hne, ↓reduceIte, List.filter_cons, decide_true,
            List.map_cons, List.prod_cons]
          rw [← mul_left_comm, ihtl]
        · simp only [List.filterMap_cons, hne, ↓reduceIte, List.prod_cons, map_mul,
            List.filter_cons, decide_false, Bool.false_eq_true, List.map_cons]
          have hemp : p.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hdep : DependsOnlyOn (p.1.map RawProdML.eval).sum ∅ := by
            refine dependsOnlyOn_list_sum _ fun P hP => ?_
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
            have ht' := (hsup p List.mem_cons_self).2 t ht
            exact dependsOnlyOn_mono (hemp ▸ ht'.2.1) (RawProdML.eval_dependsOnlyOn t ht'.1)
          rw [mul_assoc, ihtl, ← eq_C_of_dependsOnlyOn_empty hdep]

-- Helper to combine a list of child `RawLinForm`s into a single `RawProdML R n 0`, absorbing
-- empty-variable (constant) linear forms into the outer scalar `c`.
private def packBaseFactors {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (children : List (RawLinForm R n)) : RawProdML R n 0 :=
  let constProd : R := (children.filterMap fun L =>
    if L.vars.Nonempty then none else some L.1).prod
  let nonEmptyFactors := children.filter fun L => decide L.vars.Nonempty
  (c * constProd, nonEmptyFactors)

private theorem packBaseFactors_spec {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (children : List (RawLinForm R n))
    (hpd : (children.map RawLinForm.vars).Pairwise Disjoint)
    (hval : ∀ L ∈ children, L.IsValid) :
    RawProdML.IsValid (packBaseFactors c children) ∧
    RawProdML.vars (packBaseFactors c children) ⊆ children.foldr (fun L acc => L.vars ∪ acc) ∅ ∧
    RawProdML.eval (packBaseFactors c children) =
      MvPolynomial.C c * (children.map RawLinForm.eval).prod := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hpd.sublist (List.Sublist.map _ List.filter_sublist), fun L hL => ?_⟩
    have hL' := List.mem_filter.mp hL
    exact ⟨hval L hL'.1, of_decide_eq_true hL'.2⟩
  · intro x hx
    obtain ⟨L, hL, hxL⟩ := (mem_foldr_union_iff RawLinForm.vars _ x).mp hx
    exact (mem_foldr_union_iff RawLinForm.vars children x).mpr ⟨L, (List.mem_filter.mp hL).1, hxL⟩
  · unfold packBaseFactors
    change MvPolynomial.C (c * _) * _ = _
    rw [map_mul, mul_assoc]
    congr 1
    induction children with
    | nil => simp
    | cons L tl ih =>
        have hpd_tl := (List.pairwise_cons.mp hpd).2
        have hval_tl : ∀ L' ∈ tl, L'.IsValid := fun L' hL' => hval L' (List.mem_cons_of_mem L hL')
        have ihtl := ih hpd_tl hval_tl
        by_cases hne : L.vars.Nonempty
        · simp only [List.filterMap_cons, hne, ↓reduceIte, List.filter_cons, decide_true,
            List.map_cons, List.prod_cons]
          rw [← mul_left_comm, ihtl]
        · simp only [List.filterMap_cons, hne, ↓reduceIte, List.prod_cons, map_mul,
            List.filter_cons, decide_false, Bool.false_eq_true, List.map_cons]
          have hemp : L.vars = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hnil : L.2.1 = [] := by
            cases hts : L.2.1 with
            | nil => rfl
            | cons p _ =>
                have hmem := hval L List.mem_cons_self p (by rw [hts]; exact List.mem_cons_self)
                change p.2 ∈ L.vars at hmem
                rw [hemp] at hmem; simp at hmem
          have hLeval : L.eval = MvPolynomial.C L.1 := by
            unfold RawLinForm.eval; rw [hnil]; simp
          rw [mul_assoc, ihtl, hLeval]

/-- Unwind any gate `g` of `C` with `C.prodDepth g ≤ d + 1` into a list of `RawProdML R n d`
trees of length `≤ C.size` (length `1` for every non-`.sum` gate!) with internal `Σ` fan-in
bounded by `C.size`. -/
theorem MultilinAC0Circuit.exists_unwind_gate {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) :
    ∀ (k : Nat) (g : Fin C.numGates) (d : Nat),
      C.depth g ≤ k → C.prodDepth g ≤ d + 1 →
      ∃ ts : List (RawProdML R n d),
        ts.length ≤ C.size ∧
        ((C.gates g).isSum = false → ts.length ≤ 1) ∧
        (∀ t ∈ ts, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ C.vars g ∧
          RawProdML.InternalSumFanInLe C.size t) ∧
        (ts.map RawProdML.eval).sum = C.evalGate g := by
  intro k
  induction k with
  | zero =>
      intro g d hdg hpd
      have hv := C.valid g
      have hsz1 : 1 ≤ C.size := (C.fanIn_le_size g).2
      cases hg : C.gates g with
      | const c =>
          refine ⟨[RawProdML.const c d], by simpa using hsz1, by simp, fun t ht => ?_, ?_⟩
          · simp only [List.mem_singleton] at ht; subst ht
            exact ⟨RawProdML.isValid_const c d, by simp, RawProdML.internalSumFanInLe_const c d _⟩
          · rw [C.evalGate_const hg]; simp
      | var i =>
          let L : RawLinForm R n := (0, [(1, i)], {i})
          let t0 : RawProdML R n 0 := (1, [L])
          let t : RawProdML R n d := RawProdML.liftTo (Nat.zero_le d) t0
          have hLval : L.IsValid := fun p hp => by
            simp only [L, List.mem_singleton] at hp; rw [hp]; simp [L]
          have ht0val : RawProdML.IsValid t0 := ⟨by simp, fun L' hL' => by
            simp only [List.mem_singleton] at hL'; subst hL'
            exact ⟨hLval, by simp [L, RawLinForm.vars]⟩⟩
          have ht0vars : RawProdML.vars t0 = {i} := by simp [t0, L, RawProdML.vars, RawLinForm.vars]
          have ht0eval : RawProdML.eval t0 = MvPolynomial.X i := by
            simp [t0, L, RawProdML.eval, RawLinForm.eval]
          rw [hg] at hv
          refine ⟨[t], by simpa using hsz1, by simp, fun u hu => ?_, ?_⟩
          · simp only [List.mem_singleton] at hu; subst hu
            refine ⟨RawProdML.isValid_liftTo _ ht0val, ?_,
              RawProdML.internalSumFanInLe_liftTo hsz1 _ trivial⟩
            rw [RawProdML.vars_liftTo, ht0vars, hv]
          · rw [C.evalGate_var hg]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, t]
            rw [RawProdML.eval_liftTo _ ht0val, ht0eval]
      | sum ts =>
          rw [hg] at hv
          cases ts with
          | nil =>
              rw [C.evalGate_sum hg]
              exact ⟨[], by simp, by simp, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [hg] at hv
          cases fs with
          | nil =>
              rw [C.evalGate_prod hg]
              refine ⟨[RawProdML.const c d], by simpa using hsz1, by simp, fun t ht => ?_, ?_⟩
              · simp only [List.mem_singleton] at ht; subst ht
                exact ⟨RawProdML.isValid_const c d, by simp, RawProdML.internalSumFanInLe_const c d _⟩
              · simp
          | cons u _ => have := (hv.2.2 u List.mem_cons_self).1; omega
  | succ k ih =>
      intro g d hdg hpd
      have hv := C.valid g
      have hsz1 : 1 ≤ C.size := (C.fanIn_le_size g).2
      have hfan : (C.gates g).fanIn ≤ C.size := (C.fanIn_le_size g).1
      cases hg : C.gates g with
      | const c =>
          refine ⟨[RawProdML.const c d], by simpa using hsz1, by simp, fun t ht => ?_, ?_⟩
          · simp only [List.mem_singleton] at ht; subst ht
            exact ⟨RawProdML.isValid_const c d, by simp, RawProdML.internalSumFanInLe_const c d _⟩
          · rw [C.evalGate_const hg]; simp
      | var i =>
          let L : RawLinForm R n := (0, [(1, i)], {i})
          let t0 : RawProdML R n 0 := (1, [L])
          let t : RawProdML R n d := RawProdML.liftTo (Nat.zero_le d) t0
          have hLval : L.IsValid := fun p hp => by
            simp only [L, List.mem_singleton] at hp; rw [hp]; simp [L]
          have ht0val : RawProdML.IsValid t0 := ⟨by simp, fun L' hL' => by
            simp only [List.mem_singleton] at hL'; subst hL'
            exact ⟨hLval, by simp [L, RawLinForm.vars]⟩⟩
          have ht0vars : RawProdML.vars t0 = {i} := by simp [t0, L, RawProdML.vars, RawLinForm.vars]
          have ht0eval : RawProdML.eval t0 = MvPolynomial.X i := by
            simp [t0, L, RawProdML.eval, RawLinForm.eval]
          rw [hg] at hv
          refine ⟨[t], by simpa using hsz1, by simp, fun u hu => ?_, ?_⟩
          · simp only [List.mem_singleton] at hu; subst hu
            refine ⟨RawProdML.isValid_liftTo _ ht0val, ?_,
              RawProdML.internalSumFanInLe_liftTo hsz1 _ trivial⟩
            rw [RawProdML.vars_liftTo, ht0vars, hv]
          · rw [C.evalGate_var hg]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, t]
            rw [RawProdML.eval_liftTo _ ht0val, ht0eval]
      | sum ts =>
          rw [hg] at hv hfan
          have hlen_ts : ts.length ≤ C.size := hfan
          have hchild : ∀ p ∈ ts, ∃ u : List (RawProdML R n d),
              u.length ≤ 1 ∧
              (∀ t ∈ u, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ C.vars g ∧
                RawProdML.InternalSumFanInLe C.size t) ∧
              (u.map RawProdML.eval).sum = MvPolynomial.C p.1 * C.evalGate p.2 := by
            intro p hp
            have hpv := hv p hp
            obtain ⟨u, _, hu1, huvalid, hueval⟩ :=
              ih p.2 d (by omega) (hpv.2.1.trans hpd)
            refine ⟨u.map (RawProdML.scale p.1), by simpa using hu1 hpv.2.2.2, fun t ht => ?_, ?_⟩
            · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
              have h0 := huvalid t0 ht0
              exact ⟨RawProdML.isValid_scale p.1 h0.1,
                by rw [RawProdML.vars_scale]; exact h0.2.1.trans hpv.2.2.1,
                RawProdML.internalSumFanInLe_scale p.1 h0.2.2⟩
            · rw [← hueval, List.map_map]
              have hscale : ∀ (l : List (RawProdML R n d)),
                  (l.map (RawProdML.eval ∘ RawProdML.scale p.1)).sum =
                    MvPolynomial.C p.1 * (l.map RawProdML.eval).sum := by
                intro l
                induction l with
                | nil => simp
                | cons a tl iha =>
                    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
                    rw [RawProdML.eval_scale, iha]
                    ring
              exact hscale u
          have haux : ∀ (l : List (R × Fin C.numGates)),
              (∀ p ∈ l, ∃ u : List (RawProdML R n d),
                u.length ≤ 1 ∧
                (∀ t ∈ u, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ C.vars g ∧
                  RawProdML.InternalSumFanInLe C.size t) ∧
                (u.map RawProdML.eval).sum = MvPolynomial.C p.1 * C.evalGate p.2) →
              ∃ us : List (RawProdML R n d),
                us.length ≤ l.length ∧
                (∀ t ∈ us, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ C.vars g ∧
                  RawProdML.InternalSumFanInLe C.size t) ∧
                (us.map RawProdML.eval).sum =
                  (l.map fun p => MvPolynomial.C p.1 * C.evalGate p.2).sum := by
            intro l hl
            induction l with
            | nil => exact ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
            | cons p tl ihtl =>
                obtain ⟨u, hu1, huv, hue⟩ := hl p List.mem_cons_self
                obtain ⟨us, husl, husv, huse⟩ := ihtl fun q hq => hl q (List.mem_cons_of_mem p hq)
                refine ⟨u ++ us, by simp; omega, fun t ht => ?_, ?_⟩
                · rcases List.mem_append.mp ht with h1 | h2
                  · exact huv t h1
                  · exact husv t h2
                · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hue, huse]
          obtain ⟨us, husl, husv, huse⟩ := haux ts hchild
          refine ⟨us, husl.trans hlen_ts, fun hns => by simp [AC0Gate.isSum] at hns, husv, ?_⟩
          rw [huse, C.evalGate_sum hg]
      | prod c fs =>
          rw [hg] at hv
          cases d with
          | zero =>
              have hch0 : ∀ u ∈ fs, C.prodDepth u = 0 := fun u hu => by
                have := (hv.2.2 u hu).2.1; omega
              let children : List (RawLinForm R n) :=
                fs.attach.map fun ⟨u, hu⟩ => C.gateToLinForm u (hch0 u hu)
              have hch_vars : children.map RawLinForm.vars = fs.map C.vars := by
                dsimp only [children]
                rw [List.map_map, List.map_attach_eq_pmap]
                have hpm : ∀ (l : List (Fin C.numGates)) (P : Fin C.numGates → Prop)
                    (hP : ∀ u, P u → C.prodDepth u = 0) (hl : ∀ u ∈ l, P u),
                    l.pmap (fun u hu => (C.gateToLinForm u (hP u hu)).vars) hl =
                      l.map C.vars := by
                  intro l P hP hl
                  induction l with
                  | nil => rfl
                  | cons u tl ihtl =>
                      simp only [List.pmap, List.map_cons]
                      rw [(C.gateToLinForm_spec u (hP u (hl u List.mem_cons_self))).1,
                        ihtl (fun w hw => hl w (List.mem_cons_of_mem u hw))]
                exact hpm fs (fun u => u ∈ fs) hch0 (fun _ hu => hu)
              have hch_eval : children.map RawLinForm.eval = fs.map C.evalGate := by
                dsimp only [children]
                rw [List.map_map, List.map_attach_eq_pmap]
                have hpm : ∀ (l : List (Fin C.numGates)) (P : Fin C.numGates → Prop)
                    (hP : ∀ u, P u → C.prodDepth u = 0) (hl : ∀ u ∈ l, P u),
                    l.pmap (fun u hu => (C.gateToLinForm u (hP u hu)).eval) hl =
                      l.map C.evalGate := by
                  intro l P hP hl
                  induction l with
                  | nil => rfl
                  | cons u tl ihtl =>
                      simp only [List.pmap, List.map_cons]
                      rw [(C.gateToLinForm_spec u (hP u (hl u List.mem_cons_self))).2.2,
                        ihtl (fun w hw => hl w (List.mem_cons_of_mem u hw))]
                exact hpm fs (fun u => u ∈ fs) hch0 (fun _ hu => hu)
              have hch_val : ∀ L ∈ children, L.IsValid := by
                intro L hL
                obtain ⟨⟨u, hu⟩, _, rfl⟩ := List.mem_map.mp hL
                exact (C.gateToLinForm_spec u (hch0 u hu)).2.1
              have hpack := packBaseFactors_spec c children (hch_vars ▸ hv.2.1) hch_val
              refine ⟨[packBaseFactors c children], by simpa using hsz1, by simp, fun t ht => ?_, ?_⟩
              · simp only [List.mem_singleton] at ht; subst ht
                refine ⟨hpack.1, ?_, trivial⟩
                refine hpack.2.1.trans fun x hx => ?_
                obtain ⟨L, hL, hxL⟩ := (mem_foldr_union_iff RawLinForm.vars children x).mp hx
                obtain ⟨⟨u, hu⟩, _, rfl⟩ := List.mem_map.mp hL
                rw [(C.gateToLinForm_spec u (hch0 u hu)).1] at hxL
                exact (hv.2.2 u hu).2.2 hxL
              · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hpack.2.2, hch_eval, C.evalGate_prod hg]
          | succ d' =>
              have haux : ∀ (us : List (Fin C.numGates)),
                  (∀ u ∈ us, C.depth u ≤ k ∧ C.prodDepth u ≤ d' + 1) →
                  ∃ ch : List (List (RawProdML R n d') × Finset (Fin n)),
                    ch.map Prod.snd = us.map C.vars ∧
                    (∀ p ∈ ch, p.1.length ≤ C.size ∧
                      ∀ t ∈ p.1, RawProdML.IsValid t ∧ RawProdML.vars t ⊆ p.2 ∧
                        RawProdML.InternalSumFanInLe C.size t) ∧
                    (ch.map fun p => (p.1.map RawProdML.eval).sum) = us.map C.evalGate := by
                intro us hus
                induction us with
                | nil => exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
                | cons u tl ihtl =>
                    have hu := hus u List.mem_cons_self
                    obtain ⟨ts, htsl, _, htsv, htse⟩ := ih u d' hu.1 hu.2
                    obtain ⟨ch, hchv, hchsup, hche⟩ :=
                      ihtl fun w hw => hus w (List.mem_cons_of_mem u hw)
                    refine ⟨(ts, C.vars u) :: ch, by simp [hchv], fun p hp => ?_, by simp [htse, hche]⟩
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨htsl, htsv⟩
                    · exact hchsup p hp'
              obtain ⟨ch, hchv, hchsup, hche⟩ := haux fs fun u hu =>
                ⟨by have := (hv.2.2 u hu).1; omega, by have := (hv.2.2 u hu).2.1; omega⟩
              have hpack := packProdFactors_spec c ch (hchv ▸ hv.2.1) hchsup
              refine ⟨[packProdFactors c ch], by simpa using hsz1, by simp, fun t ht => ?_, ?_⟩
              · simp only [List.mem_singleton] at ht; subst ht
                refine ⟨hpack.1, ?_, hpack.2.1⟩
                refine hpack.2.2.1.trans fun x hx => ?_
                obtain ⟨p, hp, hxp⟩ := (mem_foldr_union_iff Prod.snd ch x).mp hx
                have hmem : p.2 ∈ fs.map C.vars := hchv ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
                obtain ⟨u, hu, hequ⟩ := List.mem_map.mp hmem
                exact (hv.2.2 u hu).2.2 (hequ ▸ hxp)
              · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hpack.2.2.2, hche, C.evalGate_prod hg]

/-- **Fan-In-Preserving Unwinding (`MultilinAC0Circuit.exists_sumMLTree`):**
Every alternating syntactically multilinear circuit `C` of product depth `≤ d + 1` unwinds to a
`SumMLTree R n d` with exact same formal polynomial `Φ.eval = C.eval`, top fan-in `≤ C.size`, and
every internal `Σ` gate fan-in `≤ C.size`. -/
theorem MultilinAC0Circuit.exists_sumMLTree {R : Type} [CommSemiring R] {n d : Nat}
    (C : MultilinAC0Circuit R n) (hpd : C.prodDepth C.output ≤ d + 1) :
    ∃ Φ : SumMLTree R n d,
      Φ.terms.length ≤ C.size ∧
      Φ.InternalSumFanInLe C.size ∧
      Φ.eval = C.eval := by
  obtain ⟨ts, hlen, _, hval, heval⟩ :=
    C.exists_unwind_gate (C.depth C.output) C.output d (Nat.le_refl _) hpd
  exact ⟨⟨ts, fun t ht => (hval t ht).1⟩, hlen, fun t ht => (hval t ht).2.2, heval⟩

/-! ## Section 4: Explicit Full-Rank Polynomials (`sumPairProdPoly`, `razWitnessPoly`, `Perm`, `Det`) -/

/-- Fixed-partition paired-sum product polynomial `∏ k : Fin m, (X (y k) + X (z k))`. -/
noncomputable def sumPairProdPoly {m n : Nat} {F : Type} [CommSemiring F]
    (y z : Fin m → Fin n) : MvPolynomial (Fin n) F :=
  ∏ k : Fin m, (MvPolynomial.X (y k) + MvPolynomial.X (z k))

private theorem prod_linear_subset_eq_monomial {m n : Nat} {F : Type} [CommSemiring F]
    {f : Fin m → Fin n} (hf : Function.Injective f) (I : Finset (Fin m)) :
    (∏ k ∈ I, (MvPolynomial.X (f k) : MvPolynomial (Fin n) F)) =
      MvPolynomial.monomial (subsetMono (I.image f)) 1 := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 1
      have hnotin : f a ∉ I.image f := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro k hk hEq; exact ha (hf hEq ▸ hk)
      rw [Finset.image_insert]
      unfold subsetMono
      rw [Finset.sum_insert hnotin]

/-- **Full-Rank Theorem for `∏ k, (X (y k) + X (z k))` (`sumPairProd_partMatrix_rank_eq`):**
Over every field `F`, `sumPairProdPoly y z` achieves exact full partition-matrix rank `2 ^ m`
whenever `y` and `z` bijectively enumerate the disjoint halves `Y` and `Z`. -/
theorem sumPairProd_partMatrix_rank_eq {m n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    {y z : Fin m → Fin n} (hy : Function.Injective y) (hz : Function.Injective z)
    (hY : Finset.univ.image y = Y) (hZ : Finset.univ.image z = Z) :
    (partMatrix Y Z (sumPairProdPoly y z : MvPolynomial (Fin n) F)).rank = 2 ^ m := by
  classical
  let e : ↥(Y.powerset) ≃ ↥(Z.powerset) :=
    { toFun := fun S =>
        ⟨(Finset.univ.filter fun k => y k ∉ S.1).image z,
          Finset.mem_powerset.mpr (hZ ▸ Finset.image_subset_image (Finset.subset_univ _))⟩
      invFun := fun T =>
        ⟨(Finset.univ.filter fun k => z k ∉ T.1).image y,
          Finset.mem_powerset.mpr (hY ▸ Finset.image_subset_image (Finset.subset_univ _))⟩
      left_inv := fun S => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_contra hnot
          exact hk k hnot rfl
        · intro hxS
          have hxY : x ∈ Y := Finset.mem_powerset.mp S.2 hxS
          rw [← hY] at hxY
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxY
          exact ⟨k, fun k' hk' hzk => hk' (hz hzk ▸ hxS), rfl⟩
      right_inv := fun T => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_contra hnot
          exact hk k hnot rfl
        · intro hxT
          have hxZ : x ∈ Z := Finset.mem_powerset.mp T.2 hxT
          rw [← hZ] at hxZ
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxZ
          exact ⟨k, fun k' hk' hyk => hk' (hy hyk ▸ hxT), rfl⟩ }
  have hdiag : (partMatrix Y Z (sumPairProdPoly y z : MvPolynomial (Fin n) F)).submatrix
      (Equiv.refl _) e = (1 : Matrix ↥(Y.powerset) ↥(Y.powerset) F) := by
    ext S₁ S₂
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, partMatrix, Matrix.of_apply,
      Matrix.one_apply]
    unfold sumPairProdPoly
    rw [Finset.prod_add, MvPolynomial.coeff_sum]
    let I₁ : Finset (Fin m) := Finset.univ.filter fun k => y k ∈ S₁.1
    have hI₁_y : I₁.image y = S₁.1 := by
      ext x
      simp only [I₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, h⟩ => h ▸ hk, fun hx => by
        have hxY : x ∈ Y := Finset.mem_powerset.mp S₁.2 hx
        rw [← hY] at hxY; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxY; exact ⟨k, hx, rfl⟩⟩
    have hterm : ∀ I : Finset (Fin m),
        ((∏ k ∈ I, (MvPolynomial.X (y k) : MvPolynomial (Fin n) F)) *
          (∏ k ∈ Finset.univ \ I, (MvPolynomial.X (z k) : MvPolynomial (Fin n) F))).coeff
            (subsetMono (S₁.1 ∪ (e S₂).1)) =
        if I.image y ∪ (Finset.univ \ I).image z = S₁.1 ∪ (e S₂).1 then 1 else 0 := by
      intro I
      rw [prod_linear_subset_eq_monomial hy I, prod_linear_subset_eq_monomial hz (Finset.univ \ I),
        MvPolynomial.monomial_mul_monomial, mul_one]
      have hdI : Disjoint (I.image y) ((Finset.univ \ I).image z) :=
        hdisj.mono (hY ▸ Finset.image_subset_image (Finset.subset_univ _))
          (hZ ▸ Finset.image_subset_image (Finset.subset_univ _))
      rw [← subsetMono_union hdI, MvPolynomial.coeff_monomial]
      simp only [(subsetMono_injective n).eq_iff]
    rw [Finset.sum_eq_single I₁]
    · rw [hterm I₁]
      by_cases hEq : S₁ = S₂
      · subst hEq
        have heS : (e S₁).1 = (Finset.univ \ I₁).image z := by
          dsimp only [e, Equiv.coe_fn_mk, I₁]; congr 1; ext k; simp
        rw [hI₁_y, heS]
        simp
      · simp only [hEq, ↓reduceIte]
        have hne_u : I₁.image y ∪ (Finset.univ \ I₁).image z ≠ S₁.1 ∪ (e S₂).1 := by
          intro hU
          apply hEq
          have hZeq : (Finset.univ \ I₁).image z = (e S₂).1 := by
            ext x
            have h1Z : (Finset.univ \ I₁).image z ⊆ Z :=
              hZ ▸ Finset.image_subset_image (Finset.subset_univ _)
            have h2Z : (e S₂).1 ⊆ Z := Finset.mem_powerset.mp (e S₂).2
            have h1Y : I₁.image y ⊆ Y := hY ▸ Finset.image_subset_image (Finset.subset_univ _)
            have h2Y : S₁.1 ⊆ Y := Finset.mem_powerset.mp S₁.2
            constructor
            · intro hx
              have hxU : x ∈ S₁.1 ∪ (e S₂).1 := hU ▸ Finset.mem_union_right _ hx
              exact (Finset.mem_union.mp hxU).resolve_left
                (fun hxS => Finset.disjoint_left.mp hdisj (h2Y hxS) (h1Z hx))
            · intro hx
              have hxU : x ∈ I₁.image y ∪ (Finset.univ \ I₁).image z :=
                hU.symm ▸ Finset.mem_union_right _ hx
              exact (Finset.mem_union.mp hxU).resolve_left
                (fun hxY => Finset.disjoint_left.mp hdisj (h1Y hxY) (h2Z hx))
          have heS₁ : (e S₁).1 = (Finset.univ \ I₁).image z := by
            dsimp only [e, Equiv.coe_fn_mk, I₁]; congr 1; ext k; simp
          exact e.injective (Subtype.ext (heS₁.trans hZeq))
        simp [hne_u]
    · intro I _ hne
      rw [hterm I]
      have hne_u : I.image y ∪ (Finset.univ \ I).image z ≠ S₁.1 ∪ (e S₂).1 := by
        intro hU
        apply hne
        have hYeq : I.image y = S₁.1 := by
          ext x
          have h1Y : I.image y ⊆ Y := hY ▸ Finset.image_subset_image (Finset.subset_univ _)
          have h2Y : S₁.1 ⊆ Y := Finset.mem_powerset.mp S₁.2
          have h1Z : (Finset.univ \ I).image z ⊆ Z :=
            hZ ▸ Finset.image_subset_image (Finset.subset_univ _)
          have h2Z : (e S₂).1 ⊆ Z := Finset.mem_powerset.mp (e S₂).2
          constructor
          · intro hx
            have hxU : x ∈ S₁.1 ∪ (e S₂).1 := hU ▸ Finset.mem_union_left _ hx
            exact (Finset.mem_union.mp hxU).resolve_right
              (fun hxE => Finset.disjoint_left.mp hdisj (h1Y hx) (h2Z hxE))
          · intro hx
            have hxU : x ∈ I.image y ∪ (Finset.univ \ I).image z :=
              hU.symm ▸ Finset.mem_union_left _ hx
            exact (Finset.mem_union.mp hxU).resolve_right
              (fun hxZ => Finset.disjoint_left.mp hdisj (h2Y hx) (h1Z hxZ))
        ext k
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hYeq, Finset.mem_image]
        exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨k', hk', heq⟩ => hy heq ▸ hk'⟩
      simp [hne_u]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ I₁)) hnot
  have hdet : ((partMatrix Y Z (sumPairProdPoly y z : MvPolynomial (Fin n) F)).submatrix
      (Equiv.refl _) e).det ≠ 0 := by
    rw [hdiag, Matrix.det_one]; exact one_ne_zero
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [matrix_rank_submatrix_equiv _ (Equiv.refl _) e] at hrank
  rw [hrank, Fintype.card_coe, Finset.card_powerset, ← hY,
    Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]

/-- Linear-size depth-2 (`ΠΣ`, `prodDepth = 1`) syntactically multilinear circuit computing
`∏ k : Fin m, (X (2 * k) + X (2 * k + 1))` on `Fin (2 * m)`. -/
def canonicalPairProdCircuit (F : Type) [CommSemiring F] (m : Nat) :
    MultilinAC0Circuit F (2 * m) where
  numGates := 3 * m + 1
  gates g :=
    if h1 : g.val < 2 * m then .var ⟨g.val, h1⟩
    else if h2 : g.val < 3 * m then
      let k := g.val - 2 * m
      .sum [(1, ⟨2 * k, by omega⟩), (1, ⟨2 * k + 1, by omega⟩)]
    else .prod 1 ((List.finRange m).map fun k => ⟨2 * m + k.val, by omega⟩)
  output := ⟨3 * m, by omega⟩
  vars g :=
    if h1 : g.val < 2 * m then ({(⟨g.val, h1⟩ : Fin (2 * m))} : Finset (Fin (2 * m)))
    else if h2 : g.val < 3 * m then
      insert (⟨2 * (g.val - 2 * m), by omega⟩ : Fin (2 * m))
        ({(⟨2 * (g.val - 2 * m) + 1, by omega⟩ : Fin (2 * m))} : Finset (Fin (2 * m)))
    else Finset.univ
  depth g := if g.val < 2 * m then 0 else if g.val < 3 * m then 1 else 2
  prodDepth g := if g.val < 3 * m then 0 else 1
  valid g := by
    by_cases h1 : g.val < 2 * m
    · simp [h1]
    · by_cases h2 : g.val < 3 * m
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · have hlt2 : 2 * (g.val - 2 * m) < 2 * m := by omega
          have hlt3 : 2 * (g.val - 2 * m) < 3 * m := by omega
          refine ⟨by simp [hlt2], by simp [hlt3], ?_, by simp [hlt2, AC0Gate.isSum]⟩
          simp [hlt2]
        · have hlt2 : 2 * (g.val - 2 * m) + 1 < 2 * m := by omega
          have hlt3 : 2 * (g.val - 2 * m) + 1 < 3 * m := by omega
          refine ⟨by simp [hlt2], by simp [hlt3], ?_, by simp [hlt2, AC0Gate.isSum]⟩
          simp [hlt2]
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        refine ⟨Nat.le_refl 1, ?_, fun u hu => ?_⟩
        · rw [List.map_map, List.pairwise_map]
          have hlt : (List.finRange m).Pairwise (fun a b : Fin m => a.val < b.val) := by
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij; simpa using hij
          refine hlt.imp fun {a b} hab => ?_
          have ha1 : ¬ 2 * m + a.val < 2 * m := by omega
          have ha2 : 2 * m + a.val < 3 * m := by omega
          have hb1 : ¬ 2 * m + b.val < 2 * m := by omega
          have hb2 : 2 * m + b.val < 3 * m := by omega
          simp only [Function.comp_apply, ha1, ha2, hb1, hb2, ↓reduceDIte]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
            (have hv := congrArg Fin.val h; dsimp at hv; omega)
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
          have hk1 : ¬ 2 * m + k.val < 2 * m := by omega
          have hk2 : 2 * m + k.val < 3 * m := by omega
          exact ⟨by simp [hk1, hk2], by simp [hk2], Finset.subset_univ _⟩

/-- Specification of `canonicalPairProdCircuit`: exact evaluation as `sumPairProdPoly`,
depth `2`, product depth `1`, and linear wire-plus-gate size `6 * m + 1`. -/
theorem canonicalPairProdCircuit_spec (F : Type) [CommSemiring F] (m : Nat) :
    (canonicalPairProdCircuit F m).eval =
      sumPairProdPoly (F := F)
        (fun k : Fin m => ⟨2 * k.val, by omega⟩)
        (fun k : Fin m => ⟨2 * k.val + 1, by omega⟩) ∧
    (canonicalPairProdCircuit F m).depth (canonicalPairProdCircuit F m).output = 2 ∧
    (canonicalPairProdCircuit F m).prodDepth (canonicalPairProdCircuit F m).output = 1 ∧
    (canonicalPairProdCircuit F m).size = 6 * m + 1 := by
  have hvar : ∀ (i : Fin (2 * m)),
      (canonicalPairProdCircuit F m).evalGate
        (⟨i.val, show i.val < 3 * m + 1 by omega⟩) =
      MvPolynomial.X i := by
    intro i
    have hg : (canonicalPairProdCircuit F m).gates
        (⟨i.val, show i.val < 3 * m + 1 by omega⟩) = .var i := by
      simp [canonicalPairProdCircuit, i.isLt]
    exact (canonicalPairProdCircuit F m).evalGate_var hg
  have hsum : ∀ (k : Fin m),
      (canonicalPairProdCircuit F m).evalGate
        (⟨2 * m + k.val, show 2 * m + k.val < 3 * m + 1 by omega⟩) =
      MvPolynomial.X (⟨2 * k.val, by omega⟩ : Fin (2 * m)) +
        MvPolynomial.X (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) := by
    intro k
    have hk1 : ¬ 2 * m + k.val < 2 * m := by omega
    have hk2 : 2 * m + k.val < 3 * m := by omega
    have hg : (canonicalPairProdCircuit F m).gates
        (⟨2 * m + k.val, show 2 * m + k.val < 3 * m + 1 by omega⟩) =
        .sum [(1, ⟨2 * k.val, show 2 * k.val < 3 * m + 1 by omega⟩),
              (1, ⟨2 * k.val + 1, show 2 * k.val + 1 < 3 * m + 1 by omega⟩)] := by
      simp [canonicalPairProdCircuit, hk1, hk2]
    rw [(canonicalPairProdCircuit F m).evalGate_sum hg]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one, one_mul, add_zero]
    rw [hvar ⟨2 * k.val, by omega⟩, hvar ⟨2 * k.val + 1, by omega⟩]
  have hout : (canonicalPairProdCircuit F m).gates (canonicalPairProdCircuit F m).output =
      .prod 1 ((List.finRange m).map fun k =>
        ⟨2 * m + k.val, show 2 * m + k.val < 3 * m + 1 by omega⟩) := by
    simp [canonicalPairProdCircuit, show ¬ 3 * m < 2 * m by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MultilinAC0Circuit.eval
    rw [(canonicalPairProdCircuit F m).evalGate_prod hout, map_one, one_mul, List.map_map]
    have hmap : ((List.finRange m).map ((canonicalPairProdCircuit F m).evalGate ∘ fun k : Fin m =>
        ⟨2 * m + k.val, show 2 * m + k.val < 3 * m + 1 by omega⟩)) =
        (List.finRange m).map fun k : Fin m =>
          (MvPolynomial.X (⟨2 * k.val, by omega⟩ : Fin (2 * m)) +
            MvPolynomial.X (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) :
            MvPolynomial (Fin (2 * m)) F) := by
      refine List.map_congr_left fun k _ => hsum k
    rw [hmap]
    have hfin : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by ext k; simp
    unfold sumPairProdPoly
    rw [← hfin, ← List.prod_toFinset _ (List.nodup_finRange m)]
  · by_cases hm : m = 0
    · subst hm; simp [canonicalPairProdCircuit]
    · simp [canonicalPairProdCircuit, show ¬ 3 * m < 2 * m by omega]
  · simp [canonicalPairProdCircuit]
  · change ∑ g : Fin (3 * m + 1), (1 + ((canonicalPairProdCircuit F m).gates g).fanIn) = 6 * m + 1
    have hsum_val : ∑ g : Fin (3 * m + 1), (1 + ((canonicalPairProdCircuit F m).gates g).fanIn) =
        ∑ g : Fin (3 * m + 1),
          (if g.val < 2 * m then 1 else if g.val < 3 * m then 3 else 1 + m) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [canonicalPairProdCircuit]
      by_cases h1 : g.val < 2 * m
      · simp [h1, AC0Gate.fanIn]
      · by_cases h2 : g.val < 3 * m
        · simp [h1, h2, AC0Gate.fanIn]
        · simp [h1, h2, AC0Gate.fanIn]
    rw [hsum_val, Fin.sum_univ_eq_sum_range (fun i =>
      if i < 2 * m then 1 else if i < 3 * m then 3 else 1 + m)]
    rw [Finset.sum_range_succ, ite_eq_right (show ¬ 3 * m < 2 * m by omega),
      ite_eq_right (show ¬ 3 * m < 3 * m by omega)]
    have hsplit : Finset.range (3 * m) = Finset.range (2 * m) ∪ Finset.Ico (2 * m) (3 * m) := by
      ext i; simp; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega)]
    have hs1 : ∑ i ∈ Finset.range (2 * m),
        (if i < 2 * m then 1 else if i < 3 * m then 3 else 1 + m) = 2 * m := by
      calc ∑ i ∈ Finset.range (2 * m),
            (if i < 2 * m then 1 else if i < 3 * m then 3 else 1 + m)
          = ∑ _i ∈ Finset.range (2 * m), 1 :=
            Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
        _ = 2 * m := by simp
    have hs2 : ∑ i ∈ Finset.Ico (2 * m) (3 * m),
        (if i < 2 * m then 1 else if i < 3 * m then 3 else 1 + m) = 3 * m := by
      calc ∑ i ∈ Finset.Ico (2 * m) (3 * m),
            (if i < 2 * m then 1 else if i < 3 * m then 3 else 1 + m)
          = ∑ _i ∈ Finset.Ico (2 * m) (3 * m), 3 :=
            Finset.sum_congr rfl fun i hi => by
              have hhi := Finset.mem_Ico.mp hi
              simp [show ¬ i < 2 * m by omega, hhi.2]
        _ = (3 * m - 2 * m) * 3 := by simp
        _ = 3 * m := by omega
    rw [hs1, hs2]; omega

/-- Substitution map induced by a partial inverse `inv : Fin N → Option (Fin k)` and a scalar
assignment `σ : Fin N → F` to the non-projected variables. -/
noncomputable def projSubst {F : Type} [CommSemiring F] {N k : Nat}
    (inv : Fin N → Option (Fin k)) (σ : Fin N → F) (v : Fin N) : MvPolynomial (Fin k) F :=
  match inv v with
  | some j => MvPolynomial.X j
  | none => MvPolynomial.C (σ v)

/-- All-partition full-rank specialization property for a polynomial `P : MvPolynomial (Fin N) F`
with respect to a `2 * m`-variable projection `(emb, inv)`: for every balanced bipartition `(Y, Z)`
of `Fin (2 * m)`, there exists an assignment `σ : Fin N → F` to the remaining variables specializing
`P` to exact full partition-matrix rank `2 ^ m`. -/
def HasAllPartitionFullRank {F : Type} [Field F] {N m : Nat}
    (emb : Fin (2 * m) → Fin N) (inv : Fin N → Option (Fin (2 * m)))
    (P : MvPolynomial (Fin N) F) : Prop :=
  (∀ j, inv (emb j) = some j) ∧
  (∀ v j, inv v = some j → emb j = v) ∧
  ∀ {Y Z : Finset (Fin (2 * m))},
    Disjoint Y Z → Y ∪ Z = Finset.univ → Y.card = m → Z.card = m →
    ∃ σ : Fin N → F,
      (partMatrix Y Z (MvPolynomial.eval₂ MvPolynomial.C (projSubst inv σ) P)).rank = 2 ^ m

/-- `razWitnessPoly F m` satisfies `HasAllPartitionFullRank` over every field `F`. -/
theorem razWitnessPoly_hasAllPartitionFullRank (F : Type) [Field F] (m : Nat) :
    HasAllPartitionFullRank (razXIdx m) (razXInv m) (razWitnessPoly F m) := by
  refine ⟨razXInv_razXIdx m, razXIdx_of_razXInv_some m, fun hdisj hcov hY hZ => ?_⟩
  obtain ⟨σ, hrank⟩ := exists_razWitness_fullRank_assign (F := F) hdisj hcov hY hZ
  refine ⟨σ, ?_⟩
  have hfun : projSubst (razXInv m) σ = razSubst F m σ := by
    funext v
    unfold projSubst razSubst razXInv
    split_ifs with h <;> rfl
  rw [hfun]
  exact hrank

/-- `permPoly F n` satisfies `HasAllPartitionFullRank` on `m = n / 2` diagonal pairs over every
field `F`. -/
theorem permPoly_hasAllPartitionFullRank (F : Type) [Field F] (n : Nat) :
    HasAllPartitionFullRank (diagEmb n) (diagInv n) (permPoly F n) := by
  refine ⟨diagInv_diagEmb n, diagEmb_of_diagInv_some n, fun {Y Z} hdisj hcov hY hZ => ?_⟩
  obtain ⟨π, hπY, hπZ⟩ := exists_perm_of_balanced_partition hdisj hcov hY hZ
  refine ⟨blockDiagAssign n π F, ?_⟩
  have hfun : projSubst (diagInv n) (blockDiagAssign n π F) = blockDiagSubst n π F := by
    funext v; unfold projSubst blockDiagSubst; cases diagInv n v <;> rfl
  rw [hfun, eval₂_blockDiagSubst_permPoly n π F]
  have hy_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hz_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  exact pairedProd_partMatrix_rank_eq hdisj hy_inj hz_inj hπY hπZ (one_ne_zero (α := F))

/-- `detPoly F n` satisfies `HasAllPartitionFullRank` on `m = n / 2` diagonal pairs over every
field `F`. -/
theorem detPoly_hasAllPartitionFullRank (F : Type) [Field F] (n : Nat) :
    HasAllPartitionFullRank (diagEmb n) (diagInv n) (detPoly F n) := by
  refine ⟨diagInv_diagEmb n, diagEmb_of_diagInv_some n, fun {Y Z} hdisj hcov hY hZ => ?_⟩
  obtain ⟨π, hπY, hπZ⟩ := exists_perm_of_balanced_partition hdisj hcov hY hZ
  refine ⟨blockDiagAssign n π F, ?_⟩
  have hfun : projSubst (diagInv n) (blockDiagAssign n π F) = blockDiagSubst n π F := by
    funext v; unfold projSubst blockDiagSubst; cases diagInv n v <;> rfl
  rw [hfun, eval₂_blockDiagSubst_detPoly n π F]
  have hy_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  have hz_inj : Function.Injective (fun k : Fin (n / 2) => π ⟨2 * k.val + 1, by omega⟩) :=
    fun a b h => Fin.ext (by have := congrArg Fin.val (π.injective h); dsimp at this; omega)
  exact pairedProd_partMatrix_rank_eq hdisj hy_inj hz_inj hπY hπZ
    (neg_ne_zero.mpr (one_ne_zero (α := F)))

end PNP.ConstDepthMultilinearCircuitCore
