/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import PNP.CommROABPFiniteDiffOperatorCore
import PNP.Nisan91ExactRankCharCore
import PNP.NisanWigdersonDetPermDepth3LB

/-!
# Commutative Set-Multilinear ABPs from Partial Derivatives (`BT24` §4.3, Theorem 1.8)

This module formalizes partitioned set-multilinear polynomials, set-multilinear Algebraic
Branching Programs (`SetMultilinABP`), commutative and diagonal `SetMultilinABP`s, the exact
arbitrary-field **Theorem 1.8** construction from partial derivatives, the bridge to Nisan's
rank characterization (`PNP.Nisan91ExactRankCharCore`), and Ryser's diagonal `SetMultilinABP`
for the Permanent (`Bhargava–Tengse`, *FSTTCS 2024*, `doi:10.4230/lipics.fsttcs.2024.10`,
`doi:10.48550/arXiv.2407.10143`):

1. **Set-Multilinear Polynomials & `SetMultilinABP` (`Section 1`):**
   - Defines `IsSetMultilinear part f` (every monomial in `f.support` has total degree `1` in each
     block `part⁻¹({j})`), proves linearity and homogeneity (`isSetMultilinear_isHomogeneous`), and
     extracts the unique active variable in each block (`isSetMultilinear_existsUnique_var`).
   - Defines `SetMultilinABP R n d w part`, `evalHom`, `eval`, `toMvPoly`, `IsCommutativeSMABP`,
     `IsDiagonalSMABP`, `reorderSMABP`, proves `toMvPoly_isSetMultilinear` and arbitrary-ordering
     equivalence (`HasCommSMABPWidth.toAnyOrder`).
2. **Theorem 1.8 Over Every Field (`Section 2`):**
   - Synthesizes `commSMABPOperator F part f` directly in the partial-derivative space
     `pdSpaceAll F f` (`commSMABPOperator_isCommutative`, `commSMABPOperator_toMvPoly`),
     proving `commSMABP_width_le_pdDimAll : HasCommSMABPWidth F part f (pdDimAll F f)` over
     **every** `[Field F]` of **arbitrary characteristic** (no `char > d` hypothesis required, since
     multilinear layers use only first-order derivatives `1! = 1`).
3. **Nisan91 Rank Bridge (`Section 3`):**
   - Translates any `SetMultilinABP F n d w part` into a layered `NCABP F n d` (`toNCABP`)
     preserving `ncToMvPoly B.toNCABP.evalPoly = B.toMvPoly` (`toNCABP_evalPoly`) and deduces
     Nisan's layer-wise matrix rank bounds (`setMultilinABP_nisan_rank_le`).
4. **Ryser's Width-`2^n` Diagonal `SetMultilinABP` for `permPoly` (`Section 4`):**
   - Constructs a computable bitmask-indexed diagonal `SetMultilinABP R (n * n) n (2 ^ n) flatMatRow`
     for the `n × n` formal permanent `permPoly R n` over **every** `[CommRing R]`
     (`permRyserDiagSMABP_isDiagonal`, `permRyserDiagSMABP_toMvPoly`), contrasting with
     commutative non-diagonalizable determinant realizations.
-/

namespace PNP.CommSetMultilinABPDerivCore

open scoped BigOperators
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.NW97PartialDerivativeDimCore
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.CommROABPFiniteDiffOperatorCore

/-! ## Section 1: Set-Multilinear Polynomials & `SetMultilinABP` Hierarchy -/

section SetMultilinDefs

/-- Variable block `Finset.univ.filter (fun v => part v = j)` for partition `part : Fin n → Fin d`. -/
def partBlock {n d : Nat} (part : Fin n → Fin d) (j : Fin d) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => part v = j

/-- Membership criterion for `partBlock part j`. -/
@[simp] theorem mem_partBlock_iff {n d : Nat} (part : Fin n → Fin d) (j : Fin d) (v : Fin n) :
    v ∈ partBlock part j ↔ part v = j := by
  simp [partBlock]

/-- A polynomial `f : MvPolynomial (Fin n) R` is set-multilinear with respect to
`part : Fin n → Fin d` when every monomial in `f.support` has total exponent `1` in each block
`partBlock part j`. -/
def IsSetMultilinear {R : Type} [CommSemiring R] {n d : Nat}
    (part : Fin n → Fin d) (f : MvPolynomial (Fin n) R) : Prop :=
  ∀ μ ∈ f.support, ∀ j : Fin d, (∑ v ∈ partBlock part j, μ v) = 1

/-- The zero polynomial is set-multilinear for every partition. -/
theorem isSetMultilinear_zero {R : Type} [CommSemiring R] {n d : Nat}
    (part : Fin n → Fin d) :
    IsSetMultilinear part (0 : MvPolynomial (Fin n) R) := by
  intro μ hμ
  simp at hμ

/-- Sum of two set-multilinear polynomials under `part` is set-multilinear under `part`. -/
theorem isSetMultilinear_add {R : Type} [CommSemiring R] {n d : Nat}
    (part : Fin n → Fin d) {f g : MvPolynomial (Fin n) R}
    (hf : IsSetMultilinear part f) (hg : IsSetMultilinear part g) :
    IsSetMultilinear part (f + g) := by
  intro μ hμ j
  have hmem := MvPolynomial.support_add hμ
  rcases Finset.mem_union.mp hmem with hmf | hmg
  · exact hf μ hmf j
  · exact hg μ hmg j

/-- Scalar multiplication preserves `IsSetMultilinear`. -/
theorem isSetMultilinear_smul {R : Type} [CommSemiring R] {n d : Nat}
    (part : Fin n → Fin d) (c : R) {f : MvPolynomial (Fin n) R}
    (hf : IsSetMultilinear part f) :
    IsSetMultilinear part (c • f) := by
  intro μ hμ j
  exact hf μ (MvPolynomial.support_smul hμ) j

private theorem sum_partBlock_eq_sum_univ {n d : Nat}
    (part : Fin n → Fin d) (g : Fin n → Nat) :
    (∑ j : Fin d, ∑ v ∈ partBlock part j, g v) = ∑ v : Fin n, g v := by
  classical
  have hbi : (Finset.univ : Finset (Fin d)).biUnion (partBlock part) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, mem_partBlock_iff, true_and, iff_true]
    exact ⟨part v, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) (partBlock part) := by
    intro j₁ _ j₂ _ hj
    change Disjoint (partBlock part j₁) (partBlock part j₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_partBlock_iff] at hv₁ hv₂
    exact hj (hv₁.symm.trans hv₂)
  rw [← Finset.sum_biUnion hdisj, hbi]

/-- Every set-multilinear polynomial wrt `part : Fin n → Fin d` is homogeneous of degree `d`. -/
theorem isSetMultilinear_isHomogeneous {R : Type} [CommSemiring R] {n d : Nat}
    (part : Fin n → Fin d) {f : MvPolynomial (Fin n) R} (hf : IsSetMultilinear part f) :
    f.IsHomogeneous d := by
  intro μ hμ
  have hw : Finsupp.weight (1 : Fin n → Nat) μ = ∑ v : Fin n, μ v := by
    rw [Finsupp.weight_apply]
    change ∑ v ∈ μ.support, μ v * 1 = ∑ v : Fin n, μ v
    have h1 : (∑ v ∈ μ.support, μ v * 1) = ∑ v ∈ μ.support, μ v := by
      refine Finset.sum_congr rfl fun v _ => mul_one _
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
      Finsupp.notMem_support_iff.mp hv
  rw [hw, ← sum_partBlock_eq_sum_univ part (fun v => μ v)]
  have hblock : ∀ j ∈ (Finset.univ : Finset (Fin d)), (∑ v ∈ partBlock part j, μ v) = 1 :=
    fun j _ => hf μ (MvPolynomial.mem_support_iff.mpr hμ) j
  rw [Finset.sum_congr rfl hblock]
  simp

/-- In any monomial `μ` whose block sum `(∑ v ∈ partBlock part j, μ v)` equals `1`, there is a
unique variable `v ∈ partBlock part j` with `μ v = 1`, and `μ v' = 0` for all `v' ≠ v` in the block. -/
theorem existsUnique_var_of_blockSum_one {n d : Nat}
    (part : Fin n → Fin d) (j : Fin d) (μ : Fin n →₀ Nat)
    (hsum : (∑ v ∈ partBlock part j, μ v) = 1) :
    ∃ v ∈ partBlock part j, μ v = 1 ∧ ∀ w ∈ partBlock part j, w ≠ v → μ w = 0 := by
  classical
  have hex : ∃ v ∈ partBlock part j, μ v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hz : (∑ v ∈ partBlock part j, μ v) = 0 := Finset.sum_eq_zero hnone
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := hex
  have hsplit := Finset.add_sum_erase (partBlock part j) (fun w => μ w) hv_mem
  rw [hsum] at hsplit
  have hv_le : μ v ≤ 1 := by omega
  have hv1 : μ v = 1 := by omega
  have hrest : (∑ w ∈ (partBlock part j).erase v, μ w) = 0 := by omega
  refine ⟨v, hv_mem, hv1, fun w hw hne => ?_⟩
  have hw_erase : w ∈ (partBlock part j).erase v := Finset.mem_erase.mpr ⟨hne, hw⟩
  have hle0 : μ w ≤ ∑ u ∈ (partBlock part j).erase v, μ u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw_erase
  omega

/-- Every partial derivative `MvPolynomial.pderiv v f` annihilates variables in block `part v` when
`f` has block-`part v` sum `≤ 1`, and preserves block-`j'` degree `1` for all blocks `j' ≠ part v`. -/
theorem blockSum_pderiv_of_blockSum_one {R : Type} [CommSemiring R] {n d : Nat}
    (part : Fin n → Fin d) (v : Fin n) {g : MvPolynomial (Fin n) R}
    {j' : Fin d} (hj' : j' ≠ part v)
    (hg : ∀ μ ∈ g.support, (∑ w ∈ partBlock part j', μ w) = 1) :
    ∀ γ ∈ (MvPolynomial.pderiv v g).support, (∑ w ∈ partBlock part j', γ w) = 1 := by
  intro γ hγ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hγ
  have hmul_ne : g.coeff (γ + Finsupp.single v 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hγ
    exact hγ rfl
  have hmem := hg _ (MvPolynomial.mem_support_iff.mpr hmul_ne)
  rw [← hmem]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwv : w ≠ v := by
    intro heq; subst heq
    rw [mem_partBlock_iff] at hw
    exact hj' hw.symm
  simp [Finsupp.add_apply, hwv]

/-- Set-multilinear Algebraic Branching Program (`SetMultilinABP R n d w part`, Definition 4.2 in
`BT24`): layer `k` selects part `order.posToVar k` and combines variables `v` in that block linearly
as `∑ v ∈ partBlock part (order.posToVar k), x_v • (coeffMat v)`. -/
structure SetMultilinABP (R : Type) (n d w : Nat) (part : Fin n → Fin d) where
  order : VarOrder d
  init : Fin w → R
  coeffMat : Fin n → Matrix (Fin w) (Fin w) R
  final : Fin w → R

/-- Layer width of a `SetMultilinABP`. -/
def SetMultilinABP.width {R : Type} {n d w : Nat} {part : Fin n → Fin d}
    (_B : SetMultilinABP R n d w part) : Nat :=
  w

/-- Total matrix entry product matrix `M_j(x) = ∑_{v : part v = j} x_v • A_v` at block `j`. -/
def SetMultilinABP.evalPartMat {R S : Type} [CommSemiring R] [CommSemiring S]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (ι : R →+* S) (x : Fin n → S) (j : Fin d) :
    Matrix (Fin w) (Fin w) S :=
  ∑ v ∈ partBlock part j, (x v) • (B.coeffMat v).map ι

/-- Layer-`k` matrix `M_{order.posToVar k}(x)` evaluated in commutative semiring `S`. -/
def SetMultilinABP.evalPartLayer {R S : Type} [CommSemiring R] [CommSemiring S]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (ι : R →+* S) (x : Fin n → S) (k : Fin d) :
    Matrix (Fin w) (Fin w) S :=
  B.evalPartMat ι x (B.order.posToVar k)

/-- Product of `evalPartLayer` over a list of layer positions `ks`. -/
def SetMultilinABP.evalLayerList {R S : Type} [CommRing R] [CommRing S]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (ι : R →+* S) (x : Fin n → S)
    (ks : List (Fin d)) : Matrix (Fin w) (Fin w) S :=
  prodMatList (ks.map (B.evalPartLayer ι x))

/-- Evaluation of a `SetMultilinABP` over a ring homomorphism `ι : R →+* S` at `x : Fin n → S`. -/
def SetMultilinABP.evalHom {R S : Type} [CommRing R] [CommRing S]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (ι : R →+* S) (x : Fin n → S) : S :=
  dotProduct (fun i => ι (B.init i))
    ((B.evalLayerList ι x (List.finRange d)) *ᵥ (fun i => ι (B.final i)))

/-- Base-ring evaluation of a `SetMultilinABP` at `x : Fin n → R`. -/
def SetMultilinABP.eval {R : Type} [CommRing R] {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (x : Fin n → R) : R :=
  B.evalHom (RingHom.id R) x

/-- Formal polynomial `B.toMvPoly : MvPolynomial (Fin n) R` computed by a `SetMultilinABP`. -/
noncomputable def SetMultilinABP.toMvPoly {R : Type} [CommRing R]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) : MvPolynomial (Fin n) R :=
  B.evalHom MvPolynomial.C MvPolynomial.X

private theorem prodMatList_map_ringHom {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (φ : R →+* S) (Ms : List (Matrix (Fin w) (Fin w) R)) :
    (prodMatList Ms).map φ = prodMatList (Ms.map (Matrix.map · φ)) := by
  induction Ms with
  | nil =>
      ext i j
      by_cases hij : i = j
      · subst hij; simp [prodMatList]
      · simp [prodMatList, hij]
  | cons M tl ih =>
      rw [prodMatList, List.map_cons, prodMatList, ← ih]
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]

/-- `SetMultilinABP.evalHom` equals `MvPolynomial.eval₂ ι x B.toMvPoly`. -/
theorem SetMultilinABP.evalHom_toMvPoly {R S : Type} [CommRing R] [CommRing S]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (ι : R →+* S) (x : Fin n → S) :
    B.evalHom ι x = MvPolynomial.eval₂ ι x B.toMvPoly := by
  let φ : MvPolynomial (Fin n) R →+* S := MvPolynomial.eval₂Hom ι x
  have hlayer : ∀ k : Fin d,
      (B.evalPartLayer MvPolynomial.C MvPolynomial.X k).map φ = B.evalPartLayer ι x k := by
    intro k
    ext r c
    simp only [SetMultilinABP.evalPartLayer, SetMultilinABP.evalPartMat, Matrix.map_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [φ]
  have hlist : (B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange d)).map φ =
      B.evalLayerList ι x (List.finRange d) := by
    unfold SetMultilinABP.evalLayerList
    rw [prodMatList_map_ringHom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hlayer k
  have hdot : ∀ {U : Type} [CommSemiring U] (u v : Fin w → U) (M : Matrix (Fin w) (Fin w) U),
      dotProduct u (M *ᵥ v) = ∑ r : Fin w, ∑ c : Fin w, u r * M r c * v c := by
    intro U _ u v M
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  change _ = φ B.toMvPoly
  unfold SetMultilinABP.toMvPoly SetMultilinABP.evalHom
  rw [hdot, hdot]
  change (∑ r : Fin w, ∑ c : Fin w, ι (B.init r) *
        B.evalLayerList ι x (List.finRange d) r c * ι (B.final c)) =
      φ (∑ r : Fin w, ∑ c : Fin w, MvPolynomial.C (B.init r) *
        B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange d) r c *
        MvPolynomial.C (B.final c))
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_mul]
  have hij : φ ((B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange d)) r c) =
      (B.evalLayerList ι x (List.finRange d)) r c := by
    rw [← hlist, Matrix.map_apply]
  have hi : φ (MvPolynomial.C (B.init r)) = ι (B.init r) := by simp [φ]
  have hj : φ (MvPolynomial.C (B.final c)) = ι (B.final c) := by simp [φ]
  rw [hi, hj, hij]

/-- Base-ring evaluation `B.eval x` equals `MvPolynomial.eval x B.toMvPoly`. -/
theorem SetMultilinABP.eval_toMvPoly {R : Type} [CommRing R]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (x : Fin n → R) :
    B.eval x = MvPolynomial.eval x B.toMvPoly := by
  simpa [SetMultilinABP.eval, MvPolynomial.eval_eq] using B.evalHom_toMvPoly (RingHom.id R) x

/-- Every `SetMultilinABP R n d w part` computes a set-multilinear polynomial wrt `part`. -/
theorem SetMultilinABP.toMvPoly_isSetMultilinear {R : Type} [CommRing R]
    {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) :
    IsSetMultilinear part B.toMvPoly := by
  have hlist : ∀ (ks : List (Fin d)), ks.Nodup →
      ∀ r c : Fin w, ∀ μ ∈ ((B.evalLayerList MvPolynomial.C MvPolynomial.X ks) r c).support,
        ∀ j : Fin d, (∑ v ∈ partBlock part j, μ v) =
          if ∃ k ∈ ks, B.order.posToVar k = j then 1 else 0 := by
    intro ks hnd
    induction ks with
    | nil =>
        intro r c μ hμ j
        have h1 : (B.evalLayerList MvPolynomial.C MvPolynomial.X [] r c) =
            if r = c then 1 else 0 := by
          simp [SetMultilinABP.evalLayerList, prodMatList, Matrix.one_apply]
        rw [h1] at hμ
        by_cases hrc : r = c
        · simp only [hrc, ite_true] at hμ
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hμ
          split_ifs at hμ with hz
          · subst hz; simp
          · contradiction
        · simp [hrc] at hμ
    | cons k tl ih =>
        rw [List.nodup_cons] at hnd
        intro r c μ hμ j
        have hmul_eq : B.evalLayerList MvPolynomial.C MvPolynomial.X (k :: tl) r c =
            ∑ q : Fin w, ∑ v ∈ partBlock part (B.order.posToVar k),
              MvPolynomial.C (B.coeffMat v r q) *
                (MvPolynomial.X v *
                  B.evalLayerList MvPolynomial.C MvPolynomial.X tl q c) := by
          unfold SetMultilinABP.evalLayerList
          rw [List.map_cons, prodMatList, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [SetMultilinABP.evalPartLayer, SetMultilinABP.evalPartMat, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
        rw [hmul_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
        obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
        rw [MvPolynomial.coeff_sum] at hq
        obtain ⟨v, hv_mem, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [MvPolynomial.coeff_C_mul] at hv_ne
        have hxv := right_ne_zero_of_mul hv_ne
        rw [MvPolynomial.coeff_X_mul'] at hxv
        split_ifs at hxv with hvμ
        · let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
          have hμ'_supp : μ' ∈ (B.evalLayerList MvPolynomial.C MvPolynomial.X tl q c).support :=
            MvPolynomial.mem_support_iff.mpr hxv
          have ih' := ih hnd.2 q c μ' hμ'_supp j
          have hμ_eq : μ = μ' + Finsupp.single v 1 := by
            ext u
            by_cases huv : u = v
            · subst huv
              have hv_ne0 : μ u ≠ 0 := Finsupp.mem_support_iff.mp hvμ
              have hv1 : 1 ≤ μ u := Nat.pos_of_ne_zero hv_ne0
              simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_true]
              omega
            · simp [μ', Finsupp.add_apply, Finsupp.tsub_apply, huv]
          have hvp : part v = B.order.posToVar k := (mem_partBlock_iff part _ v).mp hv_mem
          have hsum_step : (∑ u ∈ partBlock part j, μ u) =
              (∑ u ∈ partBlock part j, μ' u) + if B.order.posToVar k = j then 1 else 0 := by
            rw [hμ_eq]
            simp only [Finsupp.add_apply, Finset.sum_add_distrib]
            congr 1
            by_cases hkj : B.order.posToVar k = j
            · subst hkj
              have hvm : v ∈ partBlock part (part v) := by simp
              rw [hvp] at hvm
              rw [Finset.sum_eq_single v]
              · simp
              · intro u _ huv; simp [huv]
              · intro hn; exact absurd hvm hn
            · simp only [hkj, ite_false]
              refine Finset.sum_eq_zero fun u hu => ?_
              have huv : u ≠ v := by
                intro heq; subst heq
                rw [mem_partBlock_iff] at hu
                exact hkj (hvp.symm.trans hu)
              simp [huv]
          rw [hsum_step, ih']
          by_cases hkj : B.order.posToVar k = j
          · have hnot : ¬ ∃ k' ∈ tl, B.order.posToVar k' = j := by
              rintro ⟨k', hk', hkk'⟩
              have heq := B.order.posToVar_injective (hkj.trans hkk'.symm)
              subst heq
              exact hnd.1 hk'
            simp only [hkj, List.mem_cons, exists_eq_or_imp, hnot, or_false, ite_true, ite_false]
          · by_cases htl : ∃ k' ∈ tl, B.order.posToVar k' = j
            · simp [hkj, htl]
            · simp [hkj, htl]
        · exact absurd rfl hxv
  intro μ hμ j
  have hto : B.toMvPoly =
      ∑ r : Fin w, ∑ c : Fin w, MvPolynomial.C (B.init r * B.final c) *
        B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange d) r c := by
    unfold SetMultilinABP.toMvPoly SetMultilinABP.evalHom
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul]
    ring
  rw [hto, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [MvPolynomial.coeff_sum] at hr
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  rw [MvPolynomial.coeff_C_mul] at hc
  have hmem := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
  have hfin := hlist (List.finRange d) (List.nodup_finRange d) r c μ hmem j
  have hex : ∃ k ∈ List.finRange d, B.order.posToVar k = j :=
    ⟨B.order.varToPos j, List.mem_finRange _, B.order.right_inv j⟩
  simp only [hex, ite_true] at hfin
  exact hfin

/-- A `SetMultilinABP` is **commutative** (`Definition 4.3`) if all its variable coefficient
matrices `B.coeffMat v` commute pairwise. -/
def IsCommutativeSMABP {R : Type} [AddCommMonoid R] [Mul R] {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) : Prop :=
  ∀ v₁ v₂ : Fin n, B.coeffMat v₁ * B.coeffMat v₂ = B.coeffMat v₂ * B.coeffMat v₁

/-- A `SetMultilinABP` is **diagonal** if every coefficient matrix `B.coeffMat v` has zero
off-diagonal entries (`∀ v ⦃i j⦄, i ≠ j → B.coeffMat v i j = 0`). -/
def IsDiagonalSMABP {R : Type} [Zero R] {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) : Prop :=
  ∀ v : Fin n, ∀ ⦃i j : Fin w⦄, i ≠ j → B.coeffMat v i j = 0

/-- Every diagonal `SetMultilinABP` is commutative (`diag-smABP ⊆ comm-smABP`). -/
theorem IsDiagonalSMABP.isCommutative {R : Type} [CommSemiring R]
    {n d w : Nat} {part : Fin n → Fin d} {B : SetMultilinABP R n d w part}
    (hdiag : IsDiagonalSMABP B) : IsCommutativeSMABP B := by
  intro v₁ v₂
  ext i j
  simp only [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · exact mul_comm _ _
    · intro k _ hki
      have h1 : B.coeffMat v₂ i k = 0 := hdiag v₂ hki.symm
      rw [h1, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hki
      have h1 : B.coeffMat v₁ i k = 0 := hdiag v₁ hki.symm
      rw [h1, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _
      by_cases hik : i = k
      · subst hik
        have h2 : B.coeffMat v₁ i j = 0 := hdiag v₁ hij
        rw [h2, mul_zero]
      · have h1 : B.coeffMat v₂ i k = 0 := hdiag v₂ hik
        rw [h1, zero_mul]
    · intro k _
      by_cases hik : i = k
      · subst hik
        have h2 : B.coeffMat v₂ i j = 0 := hdiag v₂ hij
        rw [h2, mul_zero]
      · have h1 : B.coeffMat v₁ i k = 0 := hdiag v₁ hik
        rw [h1, zero_mul]

/-- Predicate: `f` admits a commutative `SetMultilinABP` wrt `part` of width `w`. -/
def HasCommSMABPWidth (R : Type) [CommRing R] {n d : Nat}
    (part : Fin n → Fin d) (f : MvPolynomial (Fin n) R) (w : Nat) : Prop :=
  ∃ B : SetMultilinABP R n d w part, IsCommutativeSMABP B ∧ B.toMvPoly = f

/-- Predicate: `f` admits a diagonal `SetMultilinABP` wrt `part` of width `w`. -/
def HasDiagSMABPWidth (R : Type) [CommRing R] {n d : Nat}
    (part : Fin n → Fin d) (f : MvPolynomial (Fin n) R) (w : Nat) : Prop :=
  ∃ B : SetMultilinABP R n d w part, IsDiagonalSMABP B ∧ B.toMvPoly = f

/-- Predicate: `f` admits a `SetMultilinABP` of width `w` under **every** block ordering `σ`. -/
def HasAnyOrderSMABPWidth (R : Type) [CommRing R] {n d : Nat}
    (part : Fin n → Fin d) (f : MvPolynomial (Fin n) R) (w : Nat) : Prop :=
  ∀ σ : VarOrder d,
    ∃ B : SetMultilinABP R n d w part, B.order = σ ∧ B.toMvPoly = f

/-- Reorder a `SetMultilinABP` to any block order `σ : VarOrder d`. -/
def reorderSMABP {R : Type} {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP R n d w part) (σ : VarOrder d) : SetMultilinABP R n d w part where
  order := σ
  init := B.init
  coeffMat := B.coeffMat
  final := B.final

/-- Every layer evaluation matrix `evalPartMat` commutes across parts whenever `IsCommutativeSMABP B`. -/
theorem evalPartMat_comm_of_isCommutative {R S : Type} [CommSemiring R] [CommSemiring S]
    {n d w : Nat} {part : Fin n → Fin d} {B : SetMultilinABP R n d w part}
    (hcomm : IsCommutativeSMABP B) (ι : R →+* S) (x : Fin n → S) (j₁ j₂ : Fin d) :
    B.evalPartMat ι x j₁ * B.evalPartMat ι x j₂ =
      B.evalPartMat ι x j₂ * B.evalPartMat ι x j₁ := by
  simp only [SetMultilinABP.evalPartMat, Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmc : (B.coeffMat v₁).map ι * (B.coeffMat v₂).map ι =
      (B.coeffMat v₂).map ι * (B.coeffMat v₁).map ι := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm v₁ v₂]
  rw [hmc, mul_comm (x v₁) (x v₂)]

/-- Reordering a commutative `SetMultilinABP` preserves `evalHom` in every commutative algebra. -/
theorem reorderSMABP_evalHom_eq {R S : Type} [CommRing R] [CommRing S]
    {n d w : Nat} {part : Fin n → Fin d} {B : SetMultilinABP R n d w part}
    (hcomm : IsCommutativeSMABP B) (σ : VarOrder d) (ι : R →+* S) (x : Fin n → S) :
    (reorderSMABP B σ).evalHom ι x = B.evalHom ι x := by
  unfold SetMultilinABP.evalHom SetMultilinABP.evalLayerList
  let l₁ := (List.finRange d).map (fun k => B.evalPartMat ι x (σ.posToVar k))
  let l₂ := (List.finRange d).map (fun k => B.evalPartMat ι x (B.order.posToVar k))
  have hperm_idx :
      ((List.finRange d).map σ.posToVar).Perm ((List.finRange d).map B.order.posToVar) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
    · exact (List.nodup_finRange d).map σ.posToVar_injective
    · exact (List.nodup_finRange d).map B.order.posToVar_injective
    · intro j
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun _ => ⟨B.order.varToPos j, B.order.right_inv j⟩,
        fun _ => ⟨σ.varToPos j, σ.right_inv j⟩⟩
  have hperm : l₁.Perm l₂ := by
    change ((List.finRange d).map ((B.evalPartMat ι x) ∘ σ.posToVar)).Perm
      ((List.finRange d).map ((B.evalPartMat ι x) ∘ B.order.posToVar))
    rw [← List.map_map, ← List.map_map]
    exact hperm_idx.map (B.evalPartMat ι x)
  have hc : ∀ M ∈ l₁, ∀ N ∈ l₁, M * N = N * M := by
    intro M hM N hN
    obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hM
    obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp hN
    exact evalPartMat_comm_of_isCommutative hcomm ι x _ _
  have hprod : prodMatList l₁ = prodMatList l₂ := prodMatList_perm_of_comm hperm hc
  change dotProduct (fun i => ι (B.init i)) (prodMatList l₁ *ᵥ (fun i => ι (B.final i))) =
    dotProduct (fun i => ι (B.init i)) (prodMatList l₂ *ᵥ (fun i => ι (B.final i)))
  rw [hprod]

/-- Reordering a commutative `SetMultilinABP` preserves `toMvPoly` identically. -/
theorem reorderSMABP_toMvPoly_eq {R : Type} [CommRing R]
    {n d w : Nat} {part : Fin n → Fin d} {B : SetMultilinABP R n d w part}
    (hcomm : IsCommutativeSMABP B) (σ : VarOrder d) :
    (reorderSMABP B σ).toMvPoly = B.toMvPoly :=
  reorderSMABP_evalHom_eq hcomm σ MvPolynomial.C MvPolynomial.X

/-- Diagonal `SetMultilinABP` implies commutative `SetMultilinABP` of the same width. -/
theorem HasDiagSMABPWidth.asCommSMABPWidth {R : Type} [CommRing R]
    {n d w : Nat} {part : Fin n → Fin d} {f : MvPolynomial (Fin n) R}
    (h : HasDiagSMABPWidth R part f w) : HasCommSMABPWidth R part f w :=
  let ⟨B, hdiag, hB⟩ := h
  ⟨B, hdiag.isCommutative, hB⟩

/-- Commutative `SetMultilinABP` implies any-order `SetMultilinABP` of the same width. -/
theorem HasCommSMABPWidth.toAnyOrder {R : Type} [CommRing R]
    {n d w : Nat} {part : Fin n → Fin d} {f : MvPolynomial (Fin n) R}
    (h : HasCommSMABPWidth R part f w) : HasAnyOrderSMABPWidth R part f w := by
  intro σ
  obtain ⟨B, hcomm, hB⟩ := h
  exact ⟨reorderSMABP B σ, rfl, (reorderSMABP_toMvPoly_eq hcomm σ).trans hB⟩

end SetMultilinDefs

/-! ## Section 2: Direct Operator Construction & Theorem 1.8 Over Every Field -/

section SetMultilinOperatorThm18

/-- First-order partial-derivative matrix `∂_{X_v}|_{pdSpaceAll F f}` in `pdSpaceAllBasis F f`. -/
noncomputable def smABPDerivMat (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (v : Fin n) :
    Matrix (Fin (pdDimAll F f)) (Fin (pdDimAll F f)) F :=
  LinearMap.toMatrix (pdSpaceAllBasis F f) (pdSpaceAllBasis F f) (pderivRestrict f v)

/-- All coefficient matrices `smABPDerivMat F f v` commute pairwise across all variables. -/
theorem smABPDerivMat_comm (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (v₁ v₂ : Fin n) :
    smABPDerivMat F f v₁ * smABPDerivMat F f v₂ =
      smABPDerivMat F f v₂ * smABPDerivMat F f v₁ := by
  unfold smABPDerivMat
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, pderivRestrict_comm]

/-- Canonical commutative `SetMultilinABP` of width `pdDimAll F f` over **every** `[Field F]`. -/
noncomputable def commSMABPOperator (F : Type) [Field F] {n d : Nat}
    (part : Fin n → Fin d) (f : MvPolynomial (Fin n) F) :
    SetMultilinABP F n d (pdDimAll F f) part where
  order := VarOrder.id d
  init j := MvPolynomial.eval 0 (pdSpaceAllBasis F f j).1
  coeffMat := smABPDerivMat F f
  final := (pdSpaceAllBasis F f).repr ⟨f, self_mem_pdSpaceAll f⟩

/-- `commSMABPOperator F part f` is always a commutative `SetMultilinABP`. -/
theorem commSMABPOperator_isCommutative (F : Type) [Field F] {n d : Nat}
    (part : Fin n → Fin d) (f : MvPolynomial (Fin n) F) :
    IsCommutativeSMABP (commSMABPOperator F part f) :=
  fun v₁ v₂ => smABPDerivMat_comm F f v₁ v₂

/-- Block-evaluation algebra endomorphism replacing `X v` by `C (x v)` iff `part v = j`. -/
noncomputable def partEval {S : Type} [CommRing S] {n d : Nat}
    (part : Fin n → Fin d) (j : Fin d) (x : Fin n → S) :
    MvPolynomial (Fin n) S →ₐ[S] MvPolynomial (Fin n) S :=
  MvPolynomial.aeval fun v => if part v = j then MvPolynomial.C (x v) else MvPolynomial.X v

private theorem X_pow_eq_monomial' {S : Type} [CommSemiring S] {n : Nat} (j : Fin n) (k : Nat) :
    (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ k =
      MvPolynomial.monomial (Finsupp.single j k) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
  ext a; by_cases ha : a = j <;> simp [ha]

private theorem prod_monomial_finset' {R : Type} [CommSemiring R] {n : Nat} {ι : Type*}
    (s : Finset ι) (e : ι → (Fin n →₀ Nat)) (c : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (c i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
        Finset.sum_insert ha, Finset.prod_insert ha]

private theorem sum_single_fin' {n : Nat} (ν : Fin n →₀ Nat) :
    (∑ j : Fin n, Finsupp.single j (ν j)) = ν := by
  ext a
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [hja]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem partEval_monomial_of_blockSum_one {S : Type} [CommRing S] {n d : Nat}
    (part : Fin n → Fin d) (j : Fin d) (x : Fin n → S)
    (μ : Fin n →₀ Nat) (hblock : (∑ v ∈ partBlock part j, μ v) = 1) :
    ∃ v ∈ partBlock part j, μ v = 1 ∧ (∀ w ∈ partBlock part j, w ≠ v → μ w = 0) ∧
      partEval part j x (MvPolynomial.monomial μ (1 : S)) =
        MvPolynomial.C (x v) * MvPolynomial.monomial (μ - Finsupp.single v 1) (1 : S) := by
  obtain ⟨v, hv_mem, hv1, hv_other⟩ := existsUnique_var_of_blockSum_one part j μ hblock
  refine ⟨v, hv_mem, hv1, hv_other, ?_⟩
  unfold partEval
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  have hsub : μ.support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.prod_subset hsub (fun w _ hw => by simp [Finsupp.notMem_support_iff.mp hw])]
  have hv_p : part v = j := (mem_partBlock_iff part j v).mp hv_mem
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun w => (if part w = j then MvPolynomial.C (x w) else MvPolynomial.X w) ^ μ w)
    (Finset.mem_univ v)
  rw [← hsplit, hv_p, hv1, pow_one]
  simp only [ite_true]
  congr 1
  have hterm : ∀ w ∈ (Finset.univ : Finset (Fin n)).erase v,
      (if part w = j then MvPolynomial.C (x w) else MvPolynomial.X w) ^ μ w =
        MvPolynomial.monomial (Finsupp.single w (if part w = j then 0 else μ w)) (1 : S) := by
    intro w hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    by_cases hwj : part w = j
    · have h0 : μ w = 0 := hv_other w ((mem_partBlock_iff part j w).mpr hwj) hwv
      simp [hwj, h0]
    · simp only [hwj, ite_false, X_pow_eq_monomial']
  rw [Finset.prod_congr rfl hterm, prod_monomial_finset', Finset.prod_const_one]
  apply congrArg (fun ν => MvPolynomial.monomial ν (1 : S))
  ext u
  by_cases huv : u = v
  · subst huv
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true, hv1, Nat.sub_self]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    simp [Ne.symm hwu]
  · have hu_mem : u ∈ (Finset.univ : Finset (Fin n)).erase v :=
      Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
    have hvu : v ≠ u := Ne.symm huv
    rw [Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single u]
    · by_cases huj : part u = j
      · have h0 : μ u = 0 := hv_other u ((mem_partBlock_iff part j u).mpr huj) huv
        simp [huj, h0, hvu]
      · simp [huj, hvu]
    · intro w _ hwu
      simp [Ne.symm hwu]
    · intro hnu; exact absurd hu_mem hnu

private theorem blockSum_pderiv_eq_partEval {S : Type} [CommRing S] {n d : Nat}
    (part : Fin n → Fin d) (j : Fin d) (x : Fin n → S) (g : MvPolynomial (Fin n) S)
    (hg : ∀ μ ∈ g.support, (∑ v ∈ partBlock part j, μ v) = 1) :
    (∑ v ∈ partBlock part j, (x v) • MvPolynomial.pderiv v g) = partEval part j x g := by
  classical
  have hg_sum : g = ∑ μ ∈ g.support, g.coeff μ • MvPolynomial.monomial μ (1 : S) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  conv_lhs => rw [hg_sum]
  conv_rhs => rw [hg_sum, map_sum]
  have hp_sum : ∀ v : Fin n,
      MvPolynomial.pderiv v (∑ μ ∈ g.support, g.coeff μ • MvPolynomial.monomial μ (1 : S)) =
        ∑ μ ∈ g.support, g.coeff μ • MvPolynomial.pderiv v (MvPolynomial.monomial μ (1 : S)) := by
    intro v
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, Derivation.leibniz, MvPolynomial.pderiv_C,
      smul_zero, add_zero, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul]
  simp_rw [hp_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨v, hv_mem, hv1, hv_other, hpe⟩ := partEval_monomial_of_blockSum_one part j x μ (hg μ hμ)
  rw [map_smul, hpe, ← MvPolynomial.smul_eq_C_mul]
  rw [Finset.sum_eq_single v]
  · rw [smul_comm]
    congr 1
    ext γ
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hγ : γ = μ - Finsupp.single v (1 : Nat)
    · subst hγ
      have hadd : μ - Finsupp.single v (1 : Nat) + Finsupp.single v (1 : Nat) = μ := by
        ext u
        by_cases huv : u = v
        · subst huv; simp [hv1]
        · simp [Ne.symm huv]
      have hv_sub : (μ - Finsupp.single v (1 : Nat)) v = 0 := by simp [hv1]
      simp [hadd, hv_sub]
    · have hne : γ + Finsupp.single v (1 : Nat) ≠ μ := by
        intro heq
        apply hγ
        ext u
        have hu := DFunLike.congr_fun heq u
        by_cases huv : u = v
        · subst huv
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hu
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true]
          omega
        · have hvu : v ≠ u := Ne.symm huv
          simp only [Finsupp.add_apply, Finsupp.single_apply, hvu, ite_false, add_zero] at hu
          simp [Finsupp.tsub_apply, hvu, hu]
      simp [hne.symm, Ne.symm hγ]
  · intro w hw hwv
    have hw0 : μ w = 0 := hv_other w hw hwv
    have hp0 : MvPolynomial.pderiv w (MvPolynomial.monomial μ (1 : S)) = 0 := by
      ext γ
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have hwi := DFunLike.congr_fun heq w
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hwi
        omega
      · simp
    simp [hp0]
  · intro hn; exact absurd hv_mem hn

private theorem partEval_blockSum_invariant {S : Type} [CommRing S] {n d : Nat}
    (part : Fin n → Fin d) (j : Fin d) (x : Fin n → S) (g : MvPolynomial (Fin n) S)
    (hgj : ∀ μ ∈ g.support, (∑ v ∈ partBlock part j, μ v) = 1)
    {j' : Fin d} (hj' : j' ≠ j)
    (hgj' : ∀ μ ∈ g.support, (∑ v ∈ partBlock part j', μ v) = 1) :
    ∀ γ ∈ (partEval part j x g).support, (∑ v ∈ partBlock part j', γ v) = 1 := by
  classical
  have hg_sum : g = ∑ μ ∈ g.support, MvPolynomial.C (g.coeff μ) * MvPolynomial.monomial μ (1 : S) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    refine Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.C_mul_monomial, mul_one]
  intro γ hγ
  rw [hg_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hγ
  obtain ⟨μ, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hpc : partEval part j x (MvPolynomial.C (g.coeff μ)) = MvPolynomial.C (g.coeff μ) := by
    simp [partEval]
  obtain ⟨v, hv_mem, _, _, hpe⟩ := partEval_monomial_of_blockSum_one part j x μ (hgj μ hμ)
  rw [map_mul, hpc, hpe, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul] at hterm
  have hnz := right_ne_zero_of_mul hterm
  rw [MvPolynomial.coeff_monomial] at hnz
  split_ifs at hnz with heq
  · subst heq
    have hv_p : part v = j := (mem_partBlock_iff part j v).mp hv_mem
    have hsum_eq : (∑ w ∈ partBlock part j', (μ - Finsupp.single v (1 : Nat)) w) =
        ∑ w ∈ partBlock part j', μ w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hvw : v ≠ w := by
        intro heq; subst heq
        rw [mem_partBlock_iff] at hw
        exact hj' (hw.symm.trans hv_p)
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, hvw, ite_false, Nat.sub_zero]
    rw [hsum_eq]
    exact hgj' μ hμ
  · exact absurd rfl hnz

private theorem partEval_eval {S : Type} [CommRing S] {n d : Nat}
    (part : Fin n → Fin d) (j : Fin d) (x u : Fin n → S) (p : MvPolynomial (Fin n) S) :
    MvPolynomial.eval u (partEval part j x p) =
      MvPolynomial.eval (fun v => if part v = j then x v else u v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [partEval]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
      simp only [map_mul, hp]
      by_cases hvj : part v = j
      · simp [partEval, hvj]
      · simp [partEval, hvj]

/-- `commSMABPOperator F part f` computes `f` identically over **every** field `F`
(arbitrary characteristic), **without** requiring `char F > d` (`Theorem 1.8`). -/
theorem commSMABPOperator_evalHom (F : Type) [Field F] {S : Type} [CommRing S] {n d : Nat}
    (part : Fin n → Fin d) {f : MvPolynomial (Fin n) F} (hf : IsSetMultilinear part f)
    (ι : F →+* S) (x : Fin n → S) :
    (commSMABPOperator F part f).evalHom ι x = MvPolynomial.eval₂ ι x f := by
  let b := pdSpaceAllBasis F f
  let liftVec (c : Fin (pdDimAll F f) → S) : MvPolynomial (Fin n) S :=
    ∑ r : Fin (pdDimAll F f), MvPolynomial.C (c r) * MvPolynomial.map ι (b r).1
  have hinit_lift : ∀ c : Fin (pdDimAll F f) → S,
      (fun r => ι ((commSMABPOperator F part f).init r)) ⬝ᵥ c = MvPolynomial.eval 0 (liftVec c) := by
    intro c
    simp only [dotProduct, commSMABPOperator, liftVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : MvPolynomial.eval 0 (MvPolynomial.map ι (b r).1) =
        ι (MvPolynomial.eval 0 (b r).1) := by
      simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_map]
    rw [MvPolynomial.eval_C, hconst, mul_comm]
  have hfinal_lift :
      liftVec (fun r => ι ((commSMABPOperator F part f).final r)) = MvPolynomial.map ι f := by
    have hrepr := congrArg (fun (v : pdSpaceAll F f) => MvPolynomial.map ι v.1)
      (b.sum_repr ⟨f, self_mem_pdSpaceAll f⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.map_C] at hrepr
    exact hrepr
  have hmat_step : ∀ (v : Fin n) (c : Fin (pdDimAll F f) → S),
      liftVec ((smABPDerivMat F f v).map ι *ᵥ c) = MvPolynomial.pderiv v (liftVec c) := by
    intro v c
    let L := pderivRestrict f v
    have hLval : ∀ q : Fin (pdDimAll F f),
        MvPolynomial.map ι (L (b q)).1 = MvPolynomial.pderiv v (MvPolynomial.map ι (b q).1) := by
      intro q
      change MvPolynomial.map ι (MvPolynomial.pderiv v (b q).1) =
        MvPolynomial.pderiv v (MvPolynomial.map ι (b q).1)
      ext γ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_map]
      simp [map_mul, map_add, map_natCast]
    have hleft : liftVec ((smABPDerivMat F f v).map ι *ᵥ c) =
        ∑ q : Fin (pdDimAll F f), MvPolynomial.C (c q) * MvPolynomial.map ι (L (b q)).1 := by
      unfold liftVec
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hrepr := congrArg (fun (u : pdSpaceAll F f) => MvPolynomial.map ι u.1)
        (b.sum_repr (L (b q)))
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eq_C_mul,
        map_mul, MvPolynomial.map_C] at hrepr
      calc ∑ r : Fin (pdDimAll F f),
            MvPolynomial.C (ι (smABPDerivMat F f v r q) * c q) * MvPolynomial.map ι (b r).1
          = ∑ r : Fin (pdDimAll F f),
              MvPolynomial.C (c q) * (MvPolynomial.C (ι (smABPDerivMat F f v r q)) *
                MvPolynomial.map ι (b r).1) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_mul]; ring
        _ = MvPolynomial.C (c q) * ∑ r : Fin (pdDimAll F f),
              MvPolynomial.C (ι (smABPDerivMat F f v r q)) * MvPolynomial.map ι (b r).1 := by
            rw [← Finset.mul_sum]
        _ = MvPolynomial.C (c q) * MvPolynomial.map ι (L (b q)).1 := by
            congr 1
            convert hrepr using 2 with r
            simp only [smABPDerivMat, LinearMap.toMatrix_apply]
            rfl
    rw [hleft]
    simp_rw [hLval, liftVec, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  have hlayer_step : ∀ (j : Fin d) (c : Fin (pdDimAll F f) → S) (g : MvPolynomial (Fin n) S),
      liftVec c = g →
      (∀ μ ∈ g.support, (∑ v ∈ partBlock part j, μ v) = 1) →
      liftVec (((commSMABPOperator F part f).evalPartMat ι x j) *ᵥ c) =
        partEval part j x g := by
    intro j c g hcg hgblock
    have hsum_vec_gen : ∀ s : Finset (Fin n),
        (∑ v ∈ s, (x v) • (smABPDerivMat F f v).map ι) *ᵥ c =
          ∑ v ∈ s, (x v) • ((smABPDerivMat F f v).map ι *ᵥ c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => ext r; simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
          congr 1
          ext r
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hlift_sum : ∀ (s : Finset (Fin n)) (vec : Fin n → Fin (pdDimAll F f) → S),
        liftVec (∑ v ∈ s, vec v) = ∑ v ∈ s, liftVec (vec v) := by
      intro s vec
      induction s using Finset.induction_on with
      | empty => simp [liftVec]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp [liftVec, ← Finset.sum_add_distrib, map_add, add_mul]
    have hlift_smul : ∀ (a : S) (vec : Fin (pdDimAll F f) → S),
        liftVec (a • vec) = a • liftVec vec := by
      intro a vec
      simp [liftVec, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc, map_mul]
    dsimp only [SetMultilinABP.evalPartMat, commSMABPOperator]
    rw [hsum_vec_gen, hlift_sum]
    have hterm : (∑ v ∈ partBlock part j,
          liftVec ((x v) • ((smABPDerivMat F f v).map ι *ᵥ c))) =
        ∑ v ∈ partBlock part j, (x v) • MvPolynomial.pderiv v g := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hlift_smul, hmat_step, hcg]
    rw [hterm]
    exact blockSum_pderiv_eq_partEval part j x g hgblock
  have hprod_eval : ∀ (ks : List (Fin d)), ks.Nodup →
      ∃ g : MvPolynomial (Fin n) S,
        liftVec (((commSMABPOperator F part f).evalLayerList ι x ks) *ᵥ
          (fun r => ι ((commSMABPOperator F part f).final r))) = g ∧
        (∀ j : Fin d, j ∉ ks → ∀ μ ∈ g.support, (∑ v ∈ partBlock part j, μ v) = 1) ∧
        g = ks.foldr (fun k acc => partEval part k x acc) (MvPolynomial.map ι f) := by
    intro ks hnd
    induction ks with
    | nil =>
        refine ⟨MvPolynomial.map ι f, ?_, ?_, rfl⟩
        · change liftVec (prodMatList ([] : List (Matrix (Fin (pdDimAll F f)) (Fin (pdDimAll F f)) S)) *ᵥ
            fun r => ι ((commSMABPOperator F part f).final r)) = MvPolynomial.map ι f
          rw [prodMatList, Matrix.one_mulVec, hfinal_lift]
        · intro j _ μ hμ
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hμ
          have hfμ : f.coeff μ ≠ 0 := fun h0 => hμ (by simp [h0])
          exact hf μ (MvPolynomial.mem_support_iff.mpr hfμ) j
    | cons k tl ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨g, hg_lift, hg_blk, hg_fold⟩ := ih hnd.2
        have hstep := hlayer_step k _ g hg_lift (hg_blk k hnd.1)
        refine ⟨partEval part k x g, ?_, ?_, ?_⟩
        · have hord : (commSMABPOperator F part f).order.posToVar k = k := rfl
          simpa [SetMultilinABP.evalLayerList, SetMultilinABP.evalPartLayer, prodMatList,
            Matrix.mulVec_mulVec, hord] using hstep
        · intro j hj
          have hjk : j ≠ k := fun heq => hj (heq ▸ List.mem_cons_self)
          have hjtl : j ∉ tl := fun hm => hj (List.mem_cons_of_mem k hm)
          exact partEval_blockSum_invariant part k x g (hg_blk k hnd.1) hjk (hg_blk j hjtl)
        · rw [List.foldr_cons, hg_fold]
  obtain ⟨g, hg_lift, _, hg_fold⟩ := hprod_eval (List.finRange d) (List.nodup_finRange d)
  change dotProduct (fun r => ι ((commSMABPOperator F part f).init r))
      (((commSMABPOperator F part f).evalLayerList ι x (List.finRange d)) *ᵥ
        (fun r => ι ((commSMABPOperator F part f).final r))) = _
  rw [hinit_lift, hg_lift, hg_fold]
  have heval_fold : ∀ (ks : List (Fin d)), ks.Nodup →
      ∀ (u : Fin n → S) (p : MvPolynomial (Fin n) S),
        MvPolynomial.eval u (ks.foldr (fun k acc => partEval part k x acc) p) =
          MvPolynomial.eval (fun v => if part v ∈ ks then x v else u v) p := by
    intro ks hnd
    induction ks with
    | nil => intro u p; simp
    | cons k tl ih =>
        rw [List.nodup_cons] at hnd
        intro u p
        rw [List.foldr_cons, partEval_eval, ih hnd.2]
        refine congrArg (fun fn => MvPolynomial.eval fn p) (funext fun v => ?_)
        by_cases hvk : part v = k
        · simp [hvk]
        · have hvmem : (part v ∈ k :: tl) ↔ part v ∈ tl := by simp [hvk]
          simp [hvk, hvmem]
  rw [heval_fold (List.finRange d) (List.nodup_finRange d) 0 (MvPolynomial.map ι f)]
  have hxall : (fun v : Fin n => if part v ∈ List.finRange d then x v else (0 : Fin n → S) v) = x := by
    funext v; simp [List.mem_finRange]
  rw [hxall, MvPolynomial.eval_map]

/-- `commSMABPOperator F part f` computes `f` identically as a formal polynomial over **every**
field `[Field F]`, with zero characteristic hypothesis (`Theorem 1.8`). -/
theorem commSMABPOperator_toMvPoly (F : Type) [Field F] {n d : Nat}
    (part : Fin n → Fin d) {f : MvPolynomial (Fin n) F} (hf : IsSetMultilinear part f) :
    (commSMABPOperator F part f).toMvPoly = f := by
  unfold SetMultilinABP.toMvPoly
  rw [commSMABPOperator_evalHom F part hf]
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X]

/-- **BT24 Theorem 1.8 (`commSMABP_width_le_pdDimAll`):**
For every field `F` (arbitrary characteristic) and every set-multilinear polynomial `f` under
`part : Fin n → Fin d`, `f` admits a commutative set-multilinear ABP of width `pdDimAll F f`. -/
theorem commSMABP_width_le_pdDimAll (F : Type) [Field F] {n d : Nat}
    (part : Fin n → Fin d) {f : MvPolynomial (Fin n) F} (hf : IsSetMultilinear part f) :
    HasCommSMABPWidth F part f (pdDimAll F f) :=
  ⟨commSMABPOperator F part f, commSMABPOperator_isCommutative F part f,
    commSMABPOperator_toMvPoly F part hf⟩

/-- **BT24 Theorem 1.8 (Any-Order Form):**
Under every block ordering `σ : VarOrder d`, any set-multilinear `f` admits a `SetMultilinABP`
of width `pdDimAll F f` over any field `F`. -/
theorem commSMABP_width_le_pdDimAll_anyOrder (F : Type) [Field F] {n d : Nat}
    (part : Fin n → Fin d) {f : MvPolynomial (Fin n) F} (hf : IsSetMultilinear part f) :
    HasAnyOrderSMABPWidth F part f (pdDimAll F f) :=
  (commSMABP_width_le_pdDimAll F part hf).toAnyOrder

end SetMultilinOperatorThm18

/-! ## Section 3: Bridge to `Nisan91ExactRankCharCore` (`NCABP`) -/

section Nisan91Bridge

/-- Compile a `SetMultilinABP F n d w part` into a layered non-commutative `NCABP F n d`
of uniform layer width `w`. -/
def SetMultilinABP.toNCABP {F : Type} [Zero F] {n d w : Nat} {part : Fin n → Fin d}
    (B : SetMultilinABP F n d w part) : NCABP F n d where
  width _ := w
  init := B.init
  final := B.final
  edge k hk v := if part v = B.order.posToVar ⟨k, hk⟩ then B.coeffMat v else 0

private theorem prodMatList_append {R : Type} [CommRing R] {w : Nat}
    (l₁ l₂ : List (Matrix (Fin w) (Fin w) R)) :
    prodMatList (l₁ ++ l₂) = prodMatList l₁ * prodMatList l₂ := by
  induction l₁ with
  | nil => simp [prodMatList]
  | cons a tl ih => simp [prodMatList, ih, Matrix.mul_assoc]

private theorem finRange_succ_last (m : Nat) :
    List.finRange (m + 1) =
      (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases him : i < m
    · have hl : i < ((List.finRange m).map Fin.castSucc).length := by simp [him]
      rw [List.getElem_append_left hl]
      simp
    · have hi_len : (List.map Fin.castSucc (List.finRange m)).length ≤ i := by simp; omega
      rw [List.getElem_append_right hi_len]
      apply Fin.ext
      simp; omega

private def snocFin {m n : Nat} (u : Fin m → Fin n) (a : Fin n) : Fin (m + 1) → Fin n :=
  Fin.snoc u a

private def toNCABPPrefixEntry {F : Type} [Field F]
    {n d w : Nat} {part : Fin n → Fin d} (B : SetMultilinABP F n d w part)
    (m : Nat) (hm : m ≤ d) (u : Fin m → Fin n) (r c : Fin w) : F :=
  B.toNCABP.evalPrefix m hm u ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩

private theorem toNCABP_evalPrefix_zero {F : Type} [Field F]
    {n d w : Nat} {part : Fin n → Fin d} (B : SetMultilinABP F n d w part)
    (hm : 0 ≤ d) (u : Fin 0 → Fin n) (r c : Fin w) :
    toNCABPPrefixEntry B 0 hm u r c = if r = c then 1 else 0 := by
  unfold toNCABPPrefixEntry
  by_cases hrc : r = c
  · subst hrc; simp [NCABP.evalPrefix]
  · have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
    simp [NCABP.evalPrefix, Matrix.one_apply, Fin.ext_iff, hrc, hval]

private theorem toNCABP_evalPrefix_succ {F : Type} [Field F]
    {n d w m : Nat} {part : Fin n → Fin d} (B : SetMultilinABP F n d w part)
    (hm : m + 1 ≤ d) (hm' : m ≤ d) (u : Fin m → Fin n) (a : Fin n) (r c : Fin w) :
    toNCABPPrefixEntry B (m + 1) hm (snocFin u a) r c =
      ∑ q : Fin w,
        toNCABPPrefixEntry B m hm' u r q *
          (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0) := by
  unfold toNCABPPrefixEntry snocFin
  have h1 : (fun j : Fin m => Fin.snoc (α := fun _ => Fin n) u a j.castSucc) = u := by
    funext j; simp
  have h2 : Fin.snoc (α := fun _ => Fin n) u a ⟨m, Nat.lt_succ_self m⟩ = a := by
    change @Fin.snoc m (fun _ => Fin n) u a (Fin.last m) = a; simp
  change (B.toNCABP.evalPrefix m hm' (fun j => Fin.snoc (α := fun _ => Fin n) u a j.castSucc) *
      B.toNCABP.edge m hm (Fin.snoc (α := fun _ => Fin n) u a ⟨m, Nat.lt_succ_self m⟩))
      ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩ = _
  rw [h1, h2, Matrix.mul_apply]
  let eW : Fin (B.toNCABP.width ⟨m, Nat.lt_succ_of_le hm'⟩) ≃ Fin w :=
    { toFun := fun q => ⟨q.val, q.isLt⟩
      invFun := fun q => ⟨q.val, q.isLt⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  refine Fintype.sum_equiv eW _ _ fun q => ?_
  dsimp only [eW, Equiv.coe_fn_mk, SetMultilinABP.toNCABP]
  split_ifs <;> rfl

private theorem toNCABP_evalWordCoeff_eq {F : Type} [Field F]
    {n d w : Nat} {part : Fin n → Fin d} (B : SetMultilinABP F n d w part)
    (u : Fin d → Fin n) :
    B.toNCABP.evalWordCoeff u =
      ∑ r : Fin w, ∑ c : Fin w,
        B.init r * toNCABPPrefixEntry B d (le_refl d) u r c * B.final c := by
  unfold NCABP.evalWordCoeff
  simp only [dotProduct, Matrix.mulVec]
  let e0 : Fin (B.toNCABP.width ⟨0, Nat.zero_lt_succ d⟩) ≃ Fin w :=
    { toFun := fun q => ⟨q.val, q.isLt⟩
      invFun := fun q => ⟨q.val, q.isLt⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  let eD : Fin (B.toNCABP.width ⟨d, Nat.lt_succ_self d⟩) ≃ Fin w :=
    { toFun := fun q => ⟨q.val, q.isLt⟩
      invFun := fun q => ⟨q.val, q.isLt⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  rw [← Equiv.sum_comp e0.symm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp eD.symm]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only [e0, eD, Equiv.coe_fn_symm_mk, toNCABPPrefixEntry]
  change B.init r *
      (B.toNCABP.evalPrefix d (le_refl d) u ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩ * B.final c) = _
  ring

private theorem toNCABP_lastMat {F : Type} [Field F]
    {n d w m : Nat} {part : Fin n → Fin d} (B : SetMultilinABP F n d w part)
    (hm : m + 1 ≤ d) (q c : Fin w) :
    B.evalPartMat MvPolynomial.C MvPolynomial.X (B.order.posToVar ⟨m, hm⟩) q c =
      ∑ a : Fin n,
        MvPolynomial.X a *
          MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0) := by
  unfold SetMultilinABP.evalPartMat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hite : ∀ a : Fin n,
      MvPolynomial.X a *
        MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0) =
      if a ∈ partBlock part (B.order.posToVar ⟨m, hm⟩) then
        MvPolynomial.X a * MvPolynomial.C (B.coeffMat a q c)
      else 0 := by
    intro a
    by_cases ha : part a = B.order.posToVar ⟨m, hm⟩
    · simp [partBlock, ha]
    · simp [partBlock, ha]
  simp_rw [hite, ← Finset.sum_filter]
  congr 1
  ext a
  simp

private def snocEquivFin (m n : Nat) : (Fin m → Fin n) × Fin n ≃ (Fin (m + 1) → Fin n) where
  toFun p := snocFin p.1 p.2
  invFun u := (fun j => u j.castSucc, u (Fin.last m))
  left_inv p := by ext j <;> simp [snocFin]
  right_inv u := by
    ext j
    cases j using Fin.lastCases <;> simp [snocFin]

private theorem sum_finSucc_snoc {m n : Nat} {M : Type*} [AddCommMonoid M]
    (g : (Fin (m + 1) → Fin n) → M) :
    (∑ u : Fin (m + 1) → Fin n, g u) =
      ∑ u : Fin m → Fin n, ∑ a : Fin n, g (snocFin u a) := by
  rw [← Equiv.sum_comp (snocEquivFin m n), Fintype.sum_prod_type]
  rfl

/-- Abelianizing `(B.toNCABP).evalPoly` via `ncToMvPoly` recovers `B.toMvPoly` identically
over every `[Field F]`. -/
theorem SetMultilinABP.toNCABP_evalPoly {F : Type} [Field F]
    {n d w : Nat} {part : Fin n → Fin d} (B : SetMultilinABP F n d w part) :
    ncToMvPoly B.toNCABP.evalPoly = B.toMvPoly := by
  have hpref : ∀ (m : Nat) (hm : m ≤ d) (r c : Fin w),
      (∑ u : Fin m → Fin n,
        (∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
          MvPolynomial.C (toNCABPPrefixEntry B m hm u r c)) =
        prodMatList ((List.finRange m).map fun j =>
          B.evalPartMat MvPolynomial.C MvPolynomial.X
            (B.order.posToVar ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) r c := by
    intro m
    induction m with
    | zero =>
        intro hm r c
        simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
          Finset.prod_empty, one_mul, List.finRange_zero, List.map_nil, prodMatList,
          toNCABP_evalPrefix_zero, Matrix.one_apply]
        by_cases hrc : r = c <;> simp [hrc]
    | succ m ih =>
        intro hm r c
        have hm' : m ≤ d := Nat.le_of_succ_le hm
        rw [finRange_succ_last m, List.map_append, List.map_singleton, List.map_map,
          prodMatList_append, prodMatList, prodMatList, Matrix.mul_one, Matrix.mul_apply]
        rw [sum_finSucc_snoc]
        have hstep_sum : ∀ (u : Fin m → Fin n) (a : Fin n),
            (∏ j : Fin (m + 1), (MvPolynomial.X (snocFin u a j) : MvPolynomial (Fin n) F)) *
              MvPolynomial.C (toNCABPPrefixEntry B (m + 1) hm (snocFin u a) r c) =
            ∑ q : Fin w,
              ((∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
                MvPolynomial.C (toNCABPPrefixEntry B m hm' u r q)) *
                (MvPolynomial.X a *
                  MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0)) := by
          intro u a
          have hprod_succ :
              (∏ j : Fin (m + 1), (MvPolynomial.X (snocFin u a j) : MvPolynomial (Fin n) F)) =
              (∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
                MvPolynomial.X a := by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun j _ => ?_
              simp [snocFin]
            · change MvPolynomial.X (@Fin.snoc m (fun _ => Fin n) u a (Fin.last m)) = _; simp
          rw [hprod_succ, toNCABP_evalPrefix_succ B hm hm' u a r c, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_mul]
          ring
        simp_rw [hstep_sum]
        have hswap1 :
            (∑ u : Fin m → Fin n, ∑ a : Fin n, ∑ q : Fin w,
              ((∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
                MvPolynomial.C (toNCABPPrefixEntry B m hm' u r q)) *
                (MvPolynomial.X a *
                  MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0))) =
            ∑ q : Fin w,
              (∑ u : Fin m → Fin n,
                (∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
                  MvPolynomial.C (toNCABPPrefixEntry B m hm' u r q)) *
                (∑ a : Fin n,
                  MvPolynomial.X a *
                    MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0)) := by
          rw [Finset.sum_comm]
          have hs2 :
              (∑ a : Fin n, ∑ u : Fin m → Fin n, ∑ q : Fin w,
                ((∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
                  MvPolynomial.C (toNCABPPrefixEntry B m hm' u r q)) *
                  (MvPolynomial.X a *
                    MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0))) =
              ∑ a : Fin n, ∑ q : Fin w, ∑ u : Fin m → Fin n,
                ((∏ j : Fin m, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
                  MvPolynomial.C (toNCABPPrefixEntry B m hm' u r q)) *
                  (MvPolynomial.X a *
                    MvPolynomial.C (if part a = B.order.posToVar ⟨m, hm⟩ then B.coeffMat a q c else 0)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hs2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hlast := (toNCABP_lastMat B hm q c).symm
        have ihq := ih hm' r q
        have hjcast : ((List.finRange m).map fun j : Fin m =>
            B.evalPartMat MvPolynomial.C MvPolynomial.X
              (B.order.posToVar ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hm⟩)) =
            (List.finRange m).map fun j : Fin m =>
              B.evalPartMat MvPolynomial.C MvPolynomial.X
                (B.order.posToVar ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm'⟩) := by
          apply List.map_congr_left
          intro j _
          exact congrArg (B.evalPartMat MvPolynomial.C MvPolynomial.X)
            (congrArg B.order.posToVar (Fin.ext rfl))
        change _ = prodMatList ((List.finRange m).map fun j : Fin m =>
            B.evalPartMat MvPolynomial.C MvPolynomial.X
              (B.order.posToVar ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hm⟩)) r q *
          B.evalPartMat MvPolynomial.C MvPolynomial.X
            (B.order.posToVar ⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩) q c
        have hlast_fin :
            (⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩ : Fin d) = ⟨m, hm⟩ :=
          Fin.ext (Fin.val_last m)
        rw [hjcast, hlast_fin, ← ihq, ← hlast]
  unfold NCABP.evalPoly
  rw [map_sum]
  simp_rw [ncToMvPoly_ncMonomial]
  have hnc_prod : ∀ u : Fin d → Fin n,
      (MvPolynomial.C (B.toNCABP.evalWordCoeff u) *
        ((List.ofFn u).map (MvPolynomial.X (R := F))).prod) =
      ∑ r : Fin w, ∑ c : Fin w,
        MvPolynomial.C (B.init r) * MvPolynomial.C (B.final c) *
          ((∏ j : Fin d, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
            MvPolynomial.C (toNCABPPrefixEntry B d (le_refl d) u r c)) := by
    intro u
    have hlist_prod : ((List.ofFn u).map (MvPolynomial.X (R := F))).prod =
        ∏ j : Fin d, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F) := by
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
    rw [hlist_prod, toNCABP_evalWordCoeff_eq]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul]
    ring
  simp_rw [hnc_prod]
  rw [Finset.sum_comm]
  have hswap : (∑ r : Fin w, ∑ u : Fin d → Fin n, ∑ c : Fin w,
        MvPolynomial.C (B.init r) * MvPolynomial.C (B.final c) *
          ((∏ j : Fin d, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
            MvPolynomial.C (toNCABPPrefixEntry B d (le_refl d) u r c))) =
      ∑ r : Fin w, ∑ c : Fin w,
        MvPolynomial.C (B.init r) * MvPolynomial.C (B.final c) *
          (∑ u : Fin d → Fin n,
            (∏ j : Fin d, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F)) *
              MvPolynomial.C (toNCABPPrefixEntry B d (le_refl d) u r c)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  conv_rhs =>
    unfold SetMultilinABP.toMvPoly SetMultilinABP.evalHom SetMultilinABP.evalLayerList
      SetMultilinABP.evalPartLayer
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hpref d (le_refl d) r c]
  have hmat_eq : prodMatList ((List.finRange d).map fun j =>
        B.evalPartMat MvPolynomial.C MvPolynomial.X (B.order.posToVar ⟨j.val, j.isLt⟩)) =
      prodMatList ((List.finRange d).map fun k =>
        B.evalPartMat MvPolynomial.C MvPolynomial.X (B.order.posToVar k)) := by
    congr 1
  rw [hmat_eq]
  ring

/-- **Nisan91 Layer-`k` Matrix-Rank Lower Bound for `SetMultilinABP`:**
For any `B : SetMultilinABP F n d w part`, at every layer `k : Fin (d + 1)`, Nisan's `k`-th
non-commutative coefficient matrix of `B.toNCABP.evalPoly` has rank at most `w`, and the sum of
all layer ranks is at most `(d + 1) * w`. -/
theorem setMultilinABP_nisan_rank_le {F : Type} [Field F] {n d w : Nat}
    {part : Fin n → Fin d} (B : SetMultilinABP F n d w part) :
    (∀ k : Fin (d + 1), (nisanMat B.toNCABP.evalPoly d k.val).rank ≤ w) ∧
    (∑ k : Fin (d + 1), (nisanMat B.toNCABP.evalPoly d k.val).rank ≤ (d + 1) * w) ∧
    ncToMvPoly B.toNCABP.evalPoly = B.toMvPoly := by
  refine ⟨fun k => ?_, ?_, B.toNCABP_evalPoly⟩
  · exact nisan91_abp_width_ge_rank B.toNCABP rfl k
  · have hsz := nisan91_abp_size_ge_sum_ranks B.toNCABP rfl
    have htot : B.toNCABP.totalSize = (d + 1) * w := by
      simp [NCABP.totalSize, SetMultilinABP.toNCABP]
    omega

end Nisan91Bridge

/-! ## Section 4: Ryser's Width-`2^n` Diagonal `SetMultilinABP` for `permPoly` -/

section PermRyserDiagSMABP

private def natTestBit (x k : Nat) : Bool :=
  (x / 2 ^ k) % 2 == 1

private theorem natTestBit_lt_pow {a m : Nat} (ha : a < 2 ^ m) :
    natTestBit a m = false := by
  unfold natTestBit
  rw [Nat.div_eq_of_lt ha]
  simp

private theorem natTestBit_add_pow_self {a m : Nat} (ha : a < 2 ^ m) :
    natTestBit (a + 2 ^ m) m = true := by
  unfold natTestBit
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha, zero_add]
  simp

private theorem natTestBit_add_pow_lt {a m k : Nat} (hkm : k < m) :
    natTestBit (a + 2 ^ m) k = natTestBit a k := by
  unfold natTestBit
  have hexp : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
    rw [← pow_succ', ← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  rw [hexp, mul_comm (2 ^ k), Nat.add_mul_div_right _ _ hpos]
  exact Nat.add_mul_mod_self_left (a / 2 ^ k) 2 (2 ^ (m - k - 1)) ▸ rfl

private theorem sum_pow_two_natTestBit :
    ∀ (m x : Nat),
      (∑ i ∈ Finset.range m, if natTestBit x i then 2 ^ i else 0) = x % 2 ^ m
  | 0, x => by simp [Nat.mod_one]
  | m + 1, x => by
      rw [Finset.sum_range_succ, sum_pow_two_natTestBit m x]
      have hdecomp : x = 2 ^ (m + 1) * (x / 2 ^ m / 2) + ((x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m) := by
        have hq : x / 2 ^ m = 2 * (x / 2 ^ m / 2) + (x / 2 ^ m) % 2 := (Nat.div_add_mod _ _).symm
        calc x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := (Nat.div_add_mod x (2 ^ m)).symm
          _ = 2 ^ m * (2 * (x / 2 ^ m / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by
              conv_lhs => rw [hq]
          _ = 2 ^ (m + 1) * (x / 2 ^ m / 2) + ((x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m) := by
              rw [Nat.pow_succ]; ring
      have hlt_pow : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.pow_pos (by omega))
      have hbound : (x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m < 2 ^ (m + 1) := by
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with hm | hm
        · rw [hm, Nat.pow_succ]; omega
        · rw [hm, Nat.pow_succ]; omega
      have hxmod : x % 2 ^ (m + 1) = (x / 2 ^ m) % 2 * 2 ^ m + x % 2 ^ m := by
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
      rw [hxmod]
      unfold natTestBit
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1
      · simp [h0]
      · simp [h1]; omega

private theorem sum_range_pow_two : ∀ m : Nat, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have := sum_range_pow_two m
      omega

private theorem testBit_sum_pow_two_lt :
    ∀ (m : Nat) (f : Nat → Bool) (k : Nat), k < m →
      natTestBit (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) k = f k
  | 0, _, k, hk => by omega
  | m + 1, f, k, hk => by
      have hsum_eq : (∑ i ∈ Finset.range (m + 1), if f i then 2 ^ i else 0) =
          (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) +
            (if f m then 2 ^ m else 0) :=
        Finset.sum_range_succ _ m
      have hlt_pow : (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) < 2 ^ m := by
        have hle : (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) ≤
            ∑ i ∈ Finset.range m, 2 ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> simp
        have hs := sum_range_pow_two m
        omega
      rw [hsum_eq]
      by_cases hkm : k = m
      · subst hkm
        cases hfm : f k
        · simp [natTestBit_lt_pow hlt_pow]
        · simp [natTestBit_add_pow_self hlt_pow]
      · have hlt : k < m := by omega
        cases hfm : f m
        · simp [testBit_sum_pow_two_lt m f k hlt]
        · simp only [ite_true, natTestBit_add_pow_lt hlt, testBit_sum_pow_two_lt m f k hlt]

/-- Decode an integer bitmask `s : Fin (2 ^ n)` into its corresponding subset `S ⊆ Fin n`. -/
def bitmaskToSubset {n : Nat} (s : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => natTestBit s.val j.val

/-- Encode a subset `S ⊆ Fin n` into its bitmask `∑ j ∈ S, 2 ^ j.val : Fin (2 ^ n)`. -/
def subsetToBitmask {n : Nat} (S : Finset (Fin n)) : Fin (2 ^ n) :=
  ⟨∑ j ∈ S, 2 ^ j.val, by
    have hle : (∑ j ∈ S, 2 ^ j.val) ≤ ∑ j : Fin n, 2 ^ j.val :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hsum : (∑ j : Fin n, 2 ^ j.val) + 1 = 2 ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n]
      exact sum_range_pow_two n
    omega⟩

/-- Computable equivalence `Fin (2 ^ n) ≃ Finset (Fin n)` via `bitmaskToSubset` and
`subsetToBitmask`. -/
def bitmaskSubsetEquiv (n : Nat) : Fin (2 ^ n) ≃ Finset (Fin n) where
  toFun := bitmaskToSubset
  invFun := subsetToBitmask
  left_inv s := by
    apply Fin.ext
    dsimp only [bitmaskToSubset, subsetToBitmask]
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n => natTestBit s.val j.val), 2 ^ j.val) =
        ∑ j ∈ Finset.range n, if natTestBit s.val j then 2 ^ j else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if natTestBit s.val j then 2 ^ j else 0) n]
      rw [← Finset.sum_filter]
    rw [hsum, sum_pow_two_natTestBit n s.val, Nat.mod_eq_of_lt s.isLt]
  right_inv S := by
    ext j
    rw [bitmaskToSubset, subsetToBitmask, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change natTestBit (∑ k ∈ S, 2 ^ k.val) j.val = true ↔ j ∈ S
    let f : Nat → Bool := fun k => if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ S) else false
    have hsum : (∑ k ∈ S, 2 ^ k.val) =
        ∑ k ∈ Finset.range n, if f k then 2 ^ k else 0 := by
      have hite : (∑ k ∈ S, 2 ^ k.val) =
          ∑ k : Fin n, if k ∈ S then 2 ^ k.val else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp) fun _ _ => rfl
      rw [hite]
      have hf : (fun k : Fin n => if k ∈ S then 2 ^ k.val else 0) =
          fun k : Fin n => if f k.val then 2 ^ k.val else 0 := by
        funext k
        simp [f, k.isLt]
      rw [hf, Fin.sum_univ_eq_sum_range (fun k => if f k then 2 ^ k else 0) n]
    rw [hsum, testBit_sum_pow_two_lt n f j.val j.isLt]
    simp [f, j.isLt]

private theorem prodMatList_diagonal {R : Type} [CommRing R] {w : Nat}
    (d : List (Fin w → R)) :
    prodMatList (d.map Matrix.diagonal) =
      Matrix.diagonal (fun s => (d.map (fun v => v s)).prod) := by
  induction d with
  | nil => simp [prodMatList, Matrix.diagonal_one]
  | cons v tl ih =>
      simp only [List.map_cons, prodMatList, ih, Matrix.diagonal_mul_diagonal, List.prod_cons]

private theorem sum_powerset_neg_one_card {R : Type} [CommRing R] {α : Type*} [DecidableEq α]
    (u : Finset α) :
    (∑ t ∈ u.powerset, (-1 : R) ^ t.card) = if u = ∅ then 1 else 0 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a s has _ =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rw [Finset.mem_powerset] at ht₁
        rw [Finset.mem_image] at ht₂
        obtain ⟨t', _, rfl⟩ := ht₂
        exact has (ht₁ (Finset.mem_insert_self a t'))
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image]
      · have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
        have hsum_neg : (∑ x ∈ s.powerset, (-1 : R) ^ (insert a x).card) =
            - ∑ x ∈ s.powerset, (-1 : R) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => has ((Finset.mem_powerset.mp hx) h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [hsum_neg, add_neg_cancel]
        split_ifs
        · contradiction
        · rfl
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : a ∉ x₁ := fun h => has ((Finset.mem_powerset.mp hx₁) h)
        have h2 : a ∉ x₂ := fun h => has ((Finset.mem_powerset.mp hx₂) h)
        have := congrArg (fun t => Finset.erase t a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

/-- **Ryser's Diagonal `SetMultilinABP` for the Permanent (`permRyserDiagSMABP`):**
Width-`2^n` diagonal (hence commutative) row-partitioned `SetMultilinABP` over **every**
`[CommRing R]` computing `permPoly R n`. -/
def permRyserDiagSMABP (R : Type) [CommRing R] (n : Nat) :
    SetMultilinABP R (n * n) n (2 ^ n) flatMatRow where
  order := VarOrder.id n
  init s := (-1 : R) ^ (n - (bitmaskToSubset s).card)
  coeffMat idx := Matrix.diagonal fun s : Fin (2 ^ n) =>
    if flatMatCol idx ∈ bitmaskToSubset s then 1 else 0
  final _ := 1

/-- `permRyserDiagSMABP R n` is diagonal (`IsDiagonalSMABP`). -/
theorem permRyserDiagSMABP_isDiagonal (R : Type) [CommRing R] (n : Nat) :
    IsDiagonalSMABP (permRyserDiagSMABP R n) := by
  intro idx i j hij
  exact Matrix.diagonal_apply_ne _ hij

/-- `permRyserDiagSMABP R n` is commutative (`IsCommutativeSMABP`). -/
theorem permRyserDiagSMABP_isCommutative (R : Type) [CommRing R] (n : Nat) :
    IsCommutativeSMABP (permRyserDiagSMABP R n) :=
  (permRyserDiagSMABP_isDiagonal R n).isCommutative

/-- **Ryser Formula Exactness (`permRyserDiagSMABP_toMvPoly`):**
Over **every** `[CommRing R]`, `permRyserDiagSMABP R n` computes `permPoly R n` identically. -/
theorem permRyserDiagSMABP_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (permRyserDiagSMABP R n).toMvPoly = permPoly R n := by
  classical
  have hpart : ∀ i : Fin n,
      (permRyserDiagSMABP R n).evalPartLayer MvPolynomial.C MvPolynomial.X i =
        Matrix.diagonal fun s : Fin (2 ^ n) =>
          ∑ j ∈ bitmaskToSubset s,
            (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R) := by
    intro i
    have hord : (permRyserDiagSMABP R n).order.posToVar i = i := rfl
    rw [SetMultilinABP.evalPartLayer, hord, SetMultilinABP.evalPartMat]
    have hblock : partBlock flatMatRow i = Finset.univ.image (flatMatIdx i) := by
      ext idx
      simp only [mem_partBlock_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hrow
        refine ⟨flatMatCol idx, ?_⟩
        rw [← hrow, flatMatIdx_row_col]
      · rintro ⟨j, rfl⟩
        exact flatMatRow_flatMatIdx i j
    rw [hblock, Finset.sum_image (fun j₁ _ j₂ _ h => (flatMatIdx_injective h).2)]
    ext s₁ s₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      permRyserDiagSMABP, Matrix.diagonal_apply, flatMatCol_flatMatIdx]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [ite_true]
      have hite_sum :
          (∑ x : Fin n,
            (MvPolynomial.X (flatMatIdx i x) : MvPolynomial (Fin (n * n)) R) *
              MvPolynomial.C (if x ∈ bitmaskToSubset s₁ then (1 : R) else 0)) =
          ∑ x : Fin n,
            if x ∈ bitmaskToSubset s₁ then
              (MvPolynomial.X (flatMatIdx i x) : MvPolynomial (Fin (n * n)) R)
            else 0 := by
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hite_sum, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun j : Fin n => j ∈ bitmaskToSubset s₁) =
          bitmaskToSubset s₁ := by
        ext j; simp
      rw [hfilt]
    · simp [hs]
  have hlist : (permRyserDiagSMABP R n).evalLayerList MvPolynomial.C MvPolynomial.X
        (List.finRange n) =
      Matrix.diagonal fun s : Fin (2 ^ n) =>
        ∏ i : Fin n, ∑ j ∈ bitmaskToSubset s,
          (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R) := by
    unfold SetMultilinABP.evalLayerList
    have hmap : (List.finRange n).map
        ((permRyserDiagSMABP R n).evalPartLayer MvPolynomial.C MvPolynomial.X) =
        ((List.finRange n).map fun i => fun s : Fin (2 ^ n) =>
          ∑ j ∈ bitmaskToSubset s,
            (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R)).map
          Matrix.diagonal := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact hpart i
    rw [hmap, prodMatList_diagonal]
    ext s₁ s₂
    simp only [Matrix.diagonal_apply]
    split_ifs
    · have hlist_prod : ∀ (m : Nat) (g : Fin m → MvPolynomial (Fin (n * n)) R),
          ((List.finRange m).map g).prod = ∏ i : Fin m, g i := by
        intro m
        induction m with
        | zero => intro g; simp
        | succ m ih =>
            intro g
            rw [finRange_succ_last m, List.map_append, List.map_singleton, List.map_map,
              List.prod_append, List.prod_singleton, ih (g ∘ Fin.castSucc),
              Fin.prod_univ_castSucc]
            rfl
      rw [List.map_map, hlist_prod]
      simp only [Function.comp_apply]
    · rfl
  have hsum_ryser : (permRyserDiagSMABP R n).toMvPoly =
      ∑ s : Fin (2 ^ n), MvPolynomial.C ((-1 : R) ^ (n - (bitmaskToSubset s).card)) *
        ∏ i : Fin n, ∑ j ∈ bitmaskToSubset s,
          (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R) := by
    unfold SetMultilinABP.toMvPoly SetMultilinABP.evalHom
    rw [hlist]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, permRyserDiagSMABP,
      map_one, mul_one]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      simp [hts.symm]
    · intro hns; exact absurd (Finset.mem_univ s) hns
  rw [hsum_ryser]
  have hreidx : (∑ s : Fin (2 ^ n),
        MvPolynomial.C ((-1 : R) ^ (n - (bitmaskToSubset s).card)) *
          ∏ i : Fin n, ∑ j ∈ bitmaskToSubset s,
            (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R)) =
      ∑ S : Finset (Fin n),
        MvPolynomial.C ((-1 : R) ^ (n - S.card)) *
          ∏ i : Fin n, ∑ j : Fin n,
            (if j ∈ S then (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R)
             else 0) := by
    refine Fintype.sum_equiv (bitmaskSubsetEquiv n) _ _ fun s => ?_
    have hbt : (bitmaskSubsetEquiv n) s = bitmaskToSubset s := rfl
    rw [hbt]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  rw [hreidx]
  have hexp_prod : ∀ S : Finset (Fin n),
      (∏ i : Fin n, ∑ j : Fin n,
        (if j ∈ S then (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) R) else 0)) =
      ∑ f : Fin n → Fin n,
        if ∀ i : Fin n, f i ∈ S then
          ∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (f i)) : MvPolynomial (Fin (n * n)) R)
        else 0 := by
    intro S
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · exact Finset.prod_congr rfl fun i _ => by simp [hf i]
    · push Not at hf
      obtain ⟨i₀, hi0⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi0])
  simp_rw [hexp_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hfn_sum : (∑ f : Fin n → Fin n, ∑ S : Finset (Fin n),
        MvPolynomial.C ((-1 : R) ^ (n - S.card)) *
          (if ∀ i : Fin n, f i ∈ S then
            ∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (f i)) : MvPolynomial (Fin (n * n)) R)
          else 0)) =
      ∑ f : Fin n → Fin n,
        MvPolynomial.C (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ∀ i, f i ∈ S),
          (-1 : R) ^ (n - S.card)) *
          ∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (f i)) : MvPolynomial (Fin (n * n)) R) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [hfn_sum]
  have hcoeff : ∀ f : Fin n → Fin n,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ∀ i, f i ∈ S),
        (-1 : R) ^ (n - S.card)) =
      if Function.Bijective f then 1 else 0 := by
    intro f
    let img : Finset (Fin n) := Finset.univ.image f
    let comp : Finset (Fin n) := Finset.univ \ img
    have hbij_S :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ∀ i, f i ∈ S),
          (-1 : R) ^ (n - S.card)) =
        ∑ T ∈ comp.powerset, (-1 : R) ^ T.card := by
      refine Finset.sum_bij (fun S _ => comp \ (S \ img)) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        have himg₁ : img ⊆ S₁ := fun y hy => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact hS₁ i
        have himg₂ : img ⊆ S₂ := fun y hy => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact hS₂ i
        ext y
        by_cases hy : y ∈ img
        · simp [himg₁ hy, himg₂ hy]
        · have hyc : y ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
          have hmem := congrArg (y ∈ ·) heq
          simp only [Finset.mem_sdiff, hyc, hy, not_false_eq_true, and_true, true_and] at hmem
          exact not_iff_not.mp (iff_of_eq hmem)
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨img ∪ (comp \ T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩, ?_⟩
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union, comp]
        by_cases hy : y ∈ img
        · have hyT : y ∉ T := fun h => (Finset.mem_sdiff.mp (hT h)).2 hy
          simp [hy, hyT]
        · have hyu : y ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ y
          by_cases hyT : y ∈ T
          · simp [hy, hyu, hyT]
          · simp [hy, hyu, hyT]
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have himg : img ⊆ S := fun y hy => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact hS i
        have hsub_u : S ⊆ Finset.univ := Finset.subset_univ S
        have hcard1 : (comp \ (S \ img)).card = (Finset.univ \ S).card := by
          congr 1
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, comp]
          by_cases hy : y ∈ img
          · simp [hy, himg hy]
          · simp [hy]
        have hcard2 : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_univ, Fintype.card_fin]
        rw [hcard1, hcard2]
    rw [hbij_S, sum_powerset_neg_one_card]
    have heqv : comp = ∅ ↔ Function.Bijective f := by
      have hsurj : comp = ∅ ↔ Function.Surjective f := by
        constructor
        · intro h y
          have hy : y ∉ comp := by simp [h]
          simp only [comp, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hy
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
          exact ⟨i, hi⟩
        · intro hs
          ext y
          simp only [comp, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_not]
          obtain ⟨i, hi⟩ := hs y
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      rw [hsurj]
      exact ⟨fun hs => ⟨(Finite.surjective_iff_bijective (f := f)).mp hs |>.1, hs⟩,
        fun hb => hb.2⟩
    by_cases hcomp : comp = ∅
    · have hbij : Function.Bijective f := heqv.mp hcomp
      simp only [hcomp, hbij, ite_true]
    · have hnb : ¬ Function.Bijective f := fun hb => hcomp (heqv.mpr hb)
      simp only [hcomp, hnb, ite_false]
  simp_rw [hcoeff]
  have hfilter : (∑ f : Fin n → Fin n,
        MvPolynomial.C (if Function.Bijective f then (1 : R) else 0) *
          ∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (f i)) : MvPolynomial (Fin (n * n)) R)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => Function.Bijective f),
        ∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (f i)) : MvPolynomial (Fin (n * n)) R) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  rw [hfilter]
  unfold permPoly
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro f₁ _ f₂ _ heq
    funext i
    exact congrArg (fun (σ : Equiv.Perm (Fin n)) => σ i) heq
  · intro σ _
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext i; rfl⟩
  · intro f _; rfl

/-- Over **every** `[CommRing R]`, `permPoly R n` admits a diagonal (and hence commutative)
`SetMultilinABP` of width `2 ^ n` with respect to row partition `flatMatRow`. -/
theorem permPoly_hasDiagSMABPWidth (R : Type) [CommRing R] (n : Nat) :
    HasDiagSMABPWidth R flatMatRow (permPoly R n) (2 ^ n) :=
  ⟨permRyserDiagSMABP R n, permRyserDiagSMABP_isDiagonal R n, permRyserDiagSMABP_toMvPoly R n⟩

end PermRyserDiagSMABP

end PNP.CommSetMultilinABPDerivCore
