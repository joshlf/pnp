/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore
import PNP.SWPartialDerivativeLinearRankCore
import PNP.EGOWSubadditiveRankMeasureCore

/-!
# Nisan–Wigderson Partial-Derivative Subspaces, Product Ceilings, and Affine Monotonicity

This module develops the characteristic-free linear-algebraic foundation for the partial-derivative
lower-bound method of Noam Nisan and Avi Wigderson (*FOCS* 1995, pp. 16–25,
`doi:10.1109/sfcs.1995.492458`; *Comput. Complex.* 6(3):217–234, 1996, `doi:10.1007/bf01294256`),
extending `PNP.Depth3HomogeneousCircuitAndPDCore` and bridging directly to
`PNP.SWPartialDerivativeLinearRankCore` and `PNP.EGOWSubadditiveRankMeasureCore`:

1. **All-Orders Partial-Derivative Space `∂*(f)` & Degree Stabilization (`Section 1`):**
   - Proves that every partial derivative of order `k > f.totalDegree` vanishes
     (`tuplePDeriv_eq_zero_of_totalDegree_lt`), so the unbounded all-orders partial-derivative
     subspace `pdSpaceAll F f := ⨆ k : Nat, pdSpaceEq F k f` stabilizes at
     `pdSpaceLe F f.totalDegree f`, is always finite-dimensional (`pdSpaceAll_finite`), and is
     closed under `MvPolynomial.pderiv i`.
   - Defines `pdDimAll F f := Module.finrank F (pdSpaceAll F f)` and proves exact direct-sum
     additivity `pdDimAll F f = ∑ r ∈ Finset.range (d + 1), pdDimEq F r f` for every homogeneous
     polynomial of degree `d`.
2. **Subadditivity & `SubadditiveMeasure` Packaging (`Section 2`):**
   - Proves subadditivity (`pdDimAll_add_le`), scalar monotonicity (`pdDimAll_smul_le`), and
     finite/list sum bounds for `pdDimAll`, and packages `pdDimEq`, `pdDim`, and `pdDimAll` as
     `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` instances (`pdDimEqMeasure`,
     `pdDimLeMeasure`, `pdDimAllMeasure`).
3. **Multiplicative Submultiplicativity & Product-of-Linear-Forms Ceilings (`Section 3`):**
   - Proves the Leibniz product bound `pdDimAll F (f * g) ≤ pdDimAll F f * pdDimAll F g` over every
     field `F` of arbitrary characteristic via finite-dimensional spanning bases.
   - Establishes the exact Nisan–Wigderson ceilings on any product `∏ j : Fin d, (L j).toMvPoly` of
     `d` affine or homogeneous linear forms: `pdDimEq F k ≤ Nat.choose d k` and
     `pdDimAll F ≤ 2 ^ d`, lifting immediately to `Depth3ProdGate`, degree-`d` `SigmaPiSigma`, and
     `HomogSigmaPiSigma F n d` (`pdDimEq ≤ C.size * Nat.choose d k` and
     `pdDimAll ≤ C.size * 2 ^ d`).
4. **Chain Rule & Affine-Substitution Monotonicity (`Section 4`):**
   - Proves the exact multivariable chain rule for `SWPartialDerivativeLinearRankCore.substLinearForm`
     and deduces that affine variable substitutions never increase `pdDimEq`, `pdDim`, or
     `pdDimAll`, with exact invariance under invertible affine transformations.
-/

namespace PNP.NW97PartialDerivativeDimCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.SWPartialDerivativeLinearRankCore
open PNP.EGOWSubadditiveRankMeasureCore

/-! ## Section 1: All-Orders Partial-Derivative Subspace `∂*(f)` & Stabilization -/

/-- Applying a first-order formal partial derivative `MvPolynomial.pderiv i` annihilates constants
and decreases any positive `totalDegree` bound by at least `1`. -/
theorem totalDegree_pderiv_le_pred {F : Type} [CommSemiring F] {n d : Nat}
    (i : Fin n) {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) :
    (d = 0 → MvPolynomial.pderiv i f = 0) ∧
      (0 < d → (MvPolynomial.pderiv i f).totalDegree ≤ d - 1) := by
  have hzero : ∀ μ : Fin n →₀ Nat, d < (μ + Finsupp.single i 1).sum (fun _ e => e) →
      f.coeff (μ + Finsupp.single i 1) = 0 := by
    intro μ hlt
    by_contra hne
    have hle : (μ + Finsupp.single i 1).sum (fun _ e => e) ≤ f.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    omega
  have hsum_add : ∀ μ : Fin n →₀ Nat,
      (μ + Finsupp.single i 1).sum (fun _ e => e) = μ.sum (fun _ e => e) + 1 := by
    intro μ
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  constructor
  · intro hd
    subst hd
    ext μ
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hgt : 0 < (μ + Finsupp.single i 1).sum (fun _ e => e) := by
      rw [hsum_add]; omega
    rw [hzero μ hgt, zero_mul]
  · intro hd
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro μ hμ
    by_contra hlt
    have hcoeff : (MvPolynomial.pderiv i f).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    have hgt : d < (μ + Finsupp.single i 1).sum (fun _ e => e) := by
      rw [hsum_add]; omega
    rw [hzero μ hgt, zero_mul] at hcoeff
    exact hcoeff rfl

private theorem pderiv_tuplePDeriv_comm {F : Type} [CommSemiring F] {n : Nat} (i : Fin n) :
    ∀ {k : Nat} (u : Fin k → Fin n) (f : MvPolynomial (Fin n) F),
      MvPolynomial.pderiv i (tuplePDeriv u f) = tuplePDeriv u (MvPolynomial.pderiv i f)
  | 0, _, _ => rfl
  | _ + 1, u, f => by
      rw [tuplePDeriv_succ, tuplePDeriv_succ, pderiv_comm]
      exact congrArg (MvPolynomial.pderiv (u 0))
        (pderiv_tuplePDeriv_comm i (fun j => u j.succ) f)

/-- Any `k`-th iterated partial derivative vanishes when `f.totalDegree < k`. -/
theorem tuplePDeriv_eq_zero_of_totalDegree_lt {F : Type} [CommSemiring F] {n : Nat} :
    ∀ {k : Nat} (w : Fin k → Fin n) {f : MvPolynomial (Fin n) F},
      f.totalDegree < k → tuplePDeriv w f = 0
  | 0, _, _, hlt => by omega
  | k + 1, w, f, hlt => by
      rw [tuplePDeriv_succ]
      by_cases h0 : f.totalDegree = 0
      · have htail_le : (tuplePDeriv (fun j => w j.succ) f).totalDegree ≤ 0 := by
          cases k with
          | zero => simpa [tuplePDeriv_zero] using le_of_eq h0
          | succ k' =>
              have hz := tuplePDeriv_eq_zero_of_totalDegree_lt (fun j => w j.succ) (f := f)
                (by omega)
              rw [hz, MvPolynomial.totalDegree_zero]
        exact (totalDegree_pderiv_le_pred (w 0) htail_le).1 rfl
      · have hdeg : (MvPolynomial.pderiv (w 0) f).totalDegree ≤ f.totalDegree - 1 :=
          (totalDegree_pderiv_le_pred (w 0) (le_refl _)).2 (by omega)
        rw [pderiv_tuplePDeriv_comm]
        exact tuplePDeriv_eq_zero_of_totalDegree_lt (fun j => w j.succ) (by omega)

/-- Every exact-order partial-derivative subspace of order strictly exceeding `f.totalDegree`
is the zero subspace `⊥`. -/
theorem pdSpaceEq_eq_bot_of_totalDegree_lt (F : Type) [Field F] {n k : Nat}
    {f : MvPolynomial (Fin n) F} (hlt : f.totalDegree < k) :
    pdSpaceEq F k f = ⊥ := by
  rw [pdSpaceEq, Submodule.span_eq_bot]
  rintro _ ⟨w, rfl⟩
  exact tuplePDeriv_eq_zero_of_totalDegree_lt w hlt

/-- The **all-orders partial-derivative subspace** `∂*(f)` of a polynomial `f`, defined as the
supremum over all orders `k : Nat` of `pdSpaceEq F k f`. -/
noncomputable def pdSpaceAll (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : Submodule F (MvPolynomial (Fin n) F) :=
  ⨆ k : Nat, pdSpaceEq F k f

/-- Whenever `f.totalDegree ≤ d`, the all-orders subspace `pdSpaceAll F f` coincides with the
bounded-order subspace `pdSpaceLe F d f`. -/
theorem pdSpaceAll_eq_pdSpaceLe_of_totalDegree_le (F : Type) [Field F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) :
    pdSpaceAll F f = pdSpaceLe F d f := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    by_cases hkd : k ≤ d
    · exact le_iSup₂ (f := fun r _ => pdSpaceEq F r f) k (Finset.mem_range.mpr (by omega))
    · rw [pdSpaceEq_eq_bot_of_totalDegree_lt F (by omega)]
      exact bot_le
  · refine iSup₂_le fun r _ => ?_
    exact le_iSup (fun k : Nat => pdSpaceEq F k f) r

/-- Exact stabilization of `pdSpaceAll F f` at `f.totalDegree`. -/
theorem pdSpaceAll_eq_pdSpaceLe_totalDegree (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    pdSpaceAll F f = pdSpaceLe F f.totalDegree f :=
  pdSpaceAll_eq_pdSpaceLe_of_totalDegree_le F (le_refl _)

/-- `pdSpaceAll F f` is finite-dimensional over `F` for every polynomial `f`. -/
theorem pdSpaceAll_finite (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    Module.Finite F (pdSpaceAll F f) := by
  rw [pdSpaceAll_eq_pdSpaceLe_totalDegree]
  exact pdSpaceLe_finite F f.totalDegree f

/-- Dimension `dim_F(∂*(f))` of the all-orders partial-derivative subspace `pdSpaceAll F f`. -/
noncomputable def pdDimAll (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) : Nat :=
  Module.finrank F (pdSpaceAll F f)

/-- `pdDimAll F f = pdDim F d f` whenever `f.totalDegree ≤ d`. -/
theorem pdDimAll_eq_pdDim_of_totalDegree_le (F : Type) [Field F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) :
    pdDimAll F f = pdDim F d f := by
  rw [pdDimAll, pdDim, pdSpaceAll_eq_pdSpaceLe_of_totalDegree_le F hf]

/-- `pdDimAll F f = pdDim F f.totalDegree f`. -/
theorem pdDimAll_eq_pdDim_totalDegree (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    pdDimAll F f = pdDim F f.totalDegree f :=
  pdDimAll_eq_pdDim_of_totalDegree_le F (le_refl _)

/-- Exact-order subspace inclusion `pdSpaceEq F k f ≤ pdSpaceAll F f`. -/
theorem pdSpaceEq_le_pdSpaceAll (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    pdSpaceEq F k f ≤ pdSpaceAll F f :=
  le_iSup (fun r : Nat => pdSpaceEq F r f) k

/-- Bounded-order subspace inclusion `pdSpaceLe F k f ≤ pdSpaceAll F f`. -/
theorem pdSpaceLe_le_pdSpaceAll (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    pdSpaceLe F k f ≤ pdSpaceAll F f :=
  iSup₂_le fun r _ => pdSpaceEq_le_pdSpaceAll F r f

/-- Dimension monotonicity `pdDimEq F k f ≤ pdDimAll F f`. -/
theorem pdDimEq_le_pdDimAll (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    pdDimEq F k f ≤ pdDimAll F f := by
  have := pdSpaceAll_finite F f
  exact Submodule.finrank_mono (pdSpaceEq_le_pdSpaceAll F k f)

/-- Dimension monotonicity `pdDim F k f ≤ pdDimAll F f`. -/
theorem pdDim_le_pdDimAll (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    pdDim F k f ≤ pdDimAll F f := by
  have := pdSpaceAll_finite F f
  exact Submodule.finrank_mono (pdSpaceLe_le_pdSpaceAll F k f)

/-- Every iterated partial derivative `tuplePDeriv w f` belongs to `pdSpaceAll F f`. -/
theorem tuplePDeriv_mem_pdSpaceAll {F : Type} [Field F] {n k : Nat}
    (w : Fin k → Fin n) (f : MvPolynomial (Fin n) F) :
    tuplePDeriv w f ∈ pdSpaceAll F f :=
  pdSpaceEq_le_pdSpaceAll F k f (tuplePDeriv_mem_pdSpaceEq w f)

/-- Every subset partial derivative `subsetPDeriv S f` belongs to `pdSpaceAll F f`. -/
theorem subsetPDeriv_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) :
    subsetPDeriv S f ∈ pdSpaceAll F f :=
  pdSpaceEq_le_pdSpaceAll F S.card f (subsetPDeriv_mem_pdSpaceEq rfl f)

/-- Every polynomial `f` lies in its own all-orders partial-derivative subspace `pdSpaceAll F f`. -/
theorem self_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    f ∈ pdSpaceAll F f :=
  pdSpaceEq_le_pdSpaceAll F 0 f (self_mem_pdSpaceEq_zero f)

/-- `pdSpaceAll F f` is closed under every first-order partial derivative `MvPolynomial.pderiv i`. -/
theorem pderiv_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (i : Fin n) {f g : MvPolynomial (Fin n) F} (hg : g ∈ pdSpaceAll F f) :
    MvPolynomial.pderiv i g ∈ pdSpaceAll F f := by
  have hle : pdSpaceAll F f ≤ (pdSpaceAll F f).comap (MvPolynomial.pderiv i).toLinearMap := by
    refine iSup_le fun k => ?_
    intro h hh
    exact pdSpaceEq_le_pdSpaceAll F (k + 1) f (pderiv_mem_pdSpaceEq_succ i hh)
  exact hle hg

/-- For a homogeneous polynomial `f` of degree `d`, `pdSpaceAll F f = pdSpaceLe F d f` and
`pdDimAll F f = ∑ r ∈ Finset.range (d + 1), pdDimEq F r f`. -/
theorem pdDimAll_eq_sum_pdDimEq_of_isHomogeneous (F : Type) [Field F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) :
    pdDimAll F f = ∑ r ∈ Finset.range (d + 1), pdDimEq F r f := by
  have hdeg : f.totalDegree ≤ d := by
    by_cases h0 : f = 0
    · subst h0; simp
    · exact le_of_eq (hf.totalDegree h0)
  rw [pdDimAll_eq_pdDim_of_totalDegree_le F hdeg, pdDim_eq_sum_pdDimEq_of_isHomogeneous hf]

/-! ## Section 2: Subadditivity & `SubadditiveMeasure` Integration -/

/-- `pdSpaceAll F 0 = ⊥`. -/
@[simp] theorem pdSpaceAll_zero (F : Type) [Field F] {n : Nat} :
    pdSpaceAll F (0 : MvPolynomial (Fin n) F) = ⊥ := by
  simp [pdSpaceAll]

/-- `pdDimAll F 0 = 0`. -/
@[simp] theorem pdDimAll_zero (F : Type) [Field F] {n : Nat} :
    pdDimAll F (0 : MvPolynomial (Fin n) F) = 0 := by
  rw [pdDimAll, pdSpaceAll_zero, finrank_bot]

/-- Subspace subadditivity for `pdSpaceAll`:
`pdSpaceAll F (f + g) ≤ pdSpaceAll F f ⊔ pdSpaceAll F g`. -/
theorem pdSpaceAll_add_le (F : Type) [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    pdSpaceAll F (f + g) ≤ pdSpaceAll F f ⊔ pdSpaceAll F g := by
  refine iSup_le fun k => ?_
  exact (pdSpaceEq_add_le F k f g).trans
    (sup_le_sup (pdSpaceEq_le_pdSpaceAll F k f) (pdSpaceEq_le_pdSpaceAll F k g))

/-- **Subadditivity of all-orders partial-derivative dimension:**
`pdDimAll F (f + g) ≤ pdDimAll F f + pdDimAll F g`. -/
theorem pdDimAll_add_le (F : Type) [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    pdDimAll F (f + g) ≤ pdDimAll F f + pdDimAll F g := by
  have := pdSpaceAll_finite F f
  have := pdSpaceAll_finite F g
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (pdSpaceAll F f) (pdSpaceAll F g)
  have hmono : pdDimAll F (f + g) ≤ Module.finrank F (↥(pdSpaceAll F f ⊔ pdSpaceAll F g)) :=
    Submodule.finrank_mono (pdSpaceAll_add_le F f g)
  dsimp only [pdDimAll] at hmono ⊢
  omega

/-- Scalar multiplication cannot enlarge `pdSpaceAll`. -/
theorem pdSpaceAll_smul_le (F : Type) [Field F] {n : Nat} (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdSpaceAll F (c • f) ≤ pdSpaceAll F f :=
  iSup_le fun k => (pdSpaceEq_smul_le F k c f).trans (pdSpaceEq_le_pdSpaceAll F k f)

/-- Scalar multiplication cannot increase `pdDimAll`. -/
theorem pdDimAll_smul_le (F : Type) [Field F] {n : Nat} (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdDimAll F (c • f) ≤ pdDimAll F f := by
  have := pdSpaceAll_finite F f
  exact Submodule.finrank_mono (pdSpaceAll_smul_le F c f)

/-- Constant polynomial multiplication cannot increase `pdDimAll`. -/
theorem pdDimAll_C_mul_le (F : Type) [Field F] {n : Nat} (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdDimAll F (MvPolynomial.C c * f) ≤ pdDimAll F f := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact pdDimAll_smul_le F c f

/-- List-sum subadditivity for `pdDimAll`. -/
theorem pdDimAll_list_sum_le (F : Type) [Field F] {n : Nat}
    (ps : List (MvPolynomial (Fin n) F)) :
    pdDimAll F ps.sum ≤ (ps.map (pdDimAll F)).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (pdDimAll_add_le F p tl.sum).trans (Nat.add_le_add_left ih _)

/-- Finset-sum subadditivity for `pdDimAll`. -/
theorem pdDimAll_finset_sum_le (F : Type) [Field F] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    pdDimAll F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pdDimAll F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (pdDimAll_add_le F _ _).trans (Nat.add_le_add_left ih _)

/-- Exact-order partial-derivative dimension `pdDimEq F k` packaged as an
`EGOWSubadditiveRankMeasureCore.SubadditiveMeasure`. -/
noncomputable def pdDimEqMeasure (F : Type) [Field F] (n k : Nat) :
    SubadditiveMeasure F (MvPolynomial (Fin n) F) where
  val := pdDimEq F k
  zero_eq := pdDimEq_zero F k
  add_le := pdDimEq_add_le F k
  smul_le := pdDimEq_smul_le F k

/-- Bounded-order partial-derivative dimension `pdDim F k` packaged as an
`EGOWSubadditiveRankMeasureCore.SubadditiveMeasure`. -/
noncomputable def pdDimLeMeasure (F : Type) [Field F] (n k : Nat) :
    SubadditiveMeasure F (MvPolynomial (Fin n) F) where
  val := pdDim F k
  zero_eq := pdDim_zero F k
  add_le := pdDim_add_le F k
  smul_le := pdDim_smul_le F k

/-- All-orders partial-derivative dimension `pdDimAll F` packaged as an
`EGOWSubadditiveRankMeasureCore.SubadditiveMeasure`. -/
noncomputable def pdDimAllMeasure (F : Type) [Field F] (n : Nat) :
    SubadditiveMeasure F (MvPolynomial (Fin n) F) where
  val := pdDimAll F
  zero_eq := pdDimAll_zero F
  add_le := pdDimAll_add_le F
  smul_le := pdDimAll_smul_le F

/-- Generic division lower bound for `pdDimEq` derived via `SubadditiveMeasure.subadditive_lb_div`. -/
theorem pdDimEq_subadditive_lb_div (F : Type) [Field F] {n k : Nat}
    (S : Set (MvPolynomial (Fin n) F)) (B : Nat) (hBpos : 0 < B)
    (hB : ∀ g ∈ S, pdDimEq F k g ≤ B)
    (terms : List (F × MvPolynomial (Fin n) F)) (hmem : ∀ p ∈ terms, p.2 ∈ S)
    {f : MvPolynomial (Fin n) F} (hf : f = (terms.map fun p => p.1 • p.2).sum) :
    pdDimEq F k f / B ≤ terms.length ∧ (pdDimEq F k f + B - 1) / B ≤ terms.length :=
  (pdDimEqMeasure F n k).subadditive_lb_div S B hBpos hB terms hmem hf

/-- Generic division lower bound for `pdDimAll` derived via `SubadditiveMeasure.subadditive_lb_div`. -/
theorem pdDimAll_subadditive_lb_div (F : Type) [Field F] {n : Nat}
    (S : Set (MvPolynomial (Fin n) F)) (B : Nat) (hBpos : 0 < B)
    (hB : ∀ g ∈ S, pdDimAll F g ≤ B)
    (terms : List (F × MvPolynomial (Fin n) F)) (hmem : ∀ p ∈ terms, p.2 ∈ S)
    {f : MvPolynomial (Fin n) F} (hf : f = (terms.map fun p => p.1 • p.2).sum) :
    pdDimAll F f / B ≤ terms.length ∧ (pdDimAll F f + B - 1) / B ≤ terms.length :=
  (pdDimAllMeasure F n).subadditive_lb_div S B hBpos hB terms hmem hf

/-! ## Section 3: Product Submultiplicativity & Nisan–Wigderson `C(d, k)` / `2^d` Ceilings -/

/-- The `F`-linear span of all pairwise products `a * b` with `a ∈ A` and `b ∈ B`. -/
noncomputable def mulSpan (F : Type) [Field F] {n : Nat}
    (A B : Submodule F (MvPolynomial (Fin n) F)) : Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F { p : MvPolynomial (Fin n) F | ∃ a ∈ A, ∃ b ∈ B, p = a * b }

/-- Every product `a * b` with `a ∈ A` and `b ∈ B` belongs to `mulSpan F A B`. -/
theorem mul_mem_mulSpan {F : Type} [Field F] {n : Nat}
    {A B : Submodule F (MvPolynomial (Fin n) F)} {a b : MvPolynomial (Fin n) F}
    (ha : a ∈ A) (hb : b ∈ B) :
    a * b ∈ mulSpan F A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- `finrank (mulSpan F A B) ≤ finrank A * finrank B` for finite-dimensional subspaces `A, B`. -/
theorem finrank_mulSpan_le (F : Type) [Field F] {n : Nat}
    (A B : Submodule F (MvPolynomial (Fin n) F)) [Module.Finite F A] [Module.Finite F B] :
    Module.Finite F (mulSpan F A B) ∧
      Module.finrank F (mulSpan F A B) ≤ Module.finrank F A * Module.finrank F B := by
  let bA := Module.finBasis F A
  let bB := Module.finBasis F B
  let gens : Fin (Module.finrank F A) × Fin (Module.finrank F B) → MvPolynomial (Fin n) F :=
    fun p => (bA p.1 : MvPolynomial (Fin n) F) * (bB p.2 : MvPolynomial (Fin n) F)
  have hle : mulSpan F A B ≤ Submodule.span F (Set.range gens) := by
    rw [mulSpan, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha_eq : a = ∑ i : Fin (Module.finrank F A),
        bA.repr ⟨a, ha⟩ i • (bA i : MvPolynomial (Fin n) F) := by
      have h := congrArg A.subtype (bA.sum_repr ⟨a, ha⟩)
      rw [map_sum] at h
      simpa only [map_smul, Submodule.coe_subtype] using h.symm
    have hb_eq : b = ∑ j : Fin (Module.finrank F B),
        bB.repr ⟨b, hb⟩ j • (bB j : MvPolynomial (Fin n) F) := by
      have h := congrArg B.subtype (bB.sum_repr ⟨b, hb⟩)
      rw [map_sum] at h
      simpa only [map_smul, Submodule.coe_subtype] using h.symm
    rw [ha_eq, hb_eq, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩))
  have hfinSpan : Module.Finite F (Submodule.span F (Set.range gens)) :=
    Module.Finite.span_of_finite F (Set.finite_range gens)
  have hfin : Module.Finite F (mulSpan F A B) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  refine ⟨hfin, ?_⟩
  classical
  calc Module.finrank F (mulSpan F A B)
      ≤ Module.finrank F (Submodule.span F (Set.range gens)) := Submodule.finrank_mono hle
    _ ≤ (Set.range gens).toFinset.card := finrank_span_le_card (Set.range gens)
    _ ≤ Fintype.card (Fin (Module.finrank F A) × Fin (Module.finrank F B)) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = Module.finrank F A * Module.finrank F B := by simp

/-- Every iterated partial derivative of `f * g` lies in `mulSpan F (pdSpaceAll F f) (pdSpaceAll F g)`. -/
theorem tuplePDeriv_mul_mem_mulSpan (F : Type) [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    ∀ {k : Nat} (w : Fin k → Fin n),
      tuplePDeriv w (f * g) ∈ mulSpan F (pdSpaceAll F f) (pdSpaceAll F g)
  | 0, _ => by
      rw [tuplePDeriv_zero]
      exact mul_mem_mulSpan (self_mem_pdSpaceAll f) (self_mem_pdSpaceAll g)
  | k + 1, w => by
      rw [tuplePDeriv_succ]
      have ih := tuplePDeriv_mul_mem_mulSpan F f g (fun j => w j.succ)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Submodule.add_mem _
          (mul_mem_mulSpan ha (pderiv_mem_pdSpaceAll (w 0) hb))
          (by rw [mul_comm]; exact mul_mem_mulSpan (pderiv_mem_pdSpaceAll (w 0) ha) hb)
      · simp
      · intro x y _ _ hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [pderiv_smul]
        exact Submodule.smul_mem _ c hx

/-- **Leibniz Product Bound on `pdDimAll` (`pdDimAll_mul_le`):**
Over every field `F` of arbitrary characteristic,
`pdDimAll F (f * g) ≤ pdDimAll F f * pdDimAll F g`. -/
theorem pdDimAll_mul_le (F : Type) [Field F] {n : Nat}
    (f g : MvPolynomial (Fin n) F) :
    pdDimAll F (f * g) ≤ pdDimAll F f * pdDimAll F g := by
  have := pdSpaceAll_finite F f
  have := pdSpaceAll_finite F g
  obtain ⟨hfinMul, hrankMul⟩ := finrank_mulSpan_le F (pdSpaceAll F f) (pdSpaceAll F g)
  have hle : pdSpaceAll F (f * g) ≤ mulSpan F (pdSpaceAll F f) (pdSpaceAll F g) := by
    refine iSup_le fun k => ?_
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact tuplePDeriv_mul_mem_mulSpan F f g w
  exact (Submodule.finrank_mono hle).trans hrankMul

/-- An affine linear form has `totalDegree ≤ 1`. -/
theorem totalDegree_linearForm_le_one {F : Type} [CommSemiring F] {n : Nat}
    (L : LinearForm F n) : L.toMvPoly.totalDegree ≤ 1 := by
  unfold LinearForm.toMvPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_C L.const).le.trans (by omega)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC := (MvPolynomial.totalDegree_C (σ := Fin n) (L.coeffs i)).le
    have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial F with _ | _
      · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin n) F) 0]
      · exact (MvPolynomial.totalDegree_X (R := F) i).le
    omega

/-- A product of `d` affine linear forms has `totalDegree ≤ d`. -/
theorem totalDegree_prod_linear_le {F : Type} [CommSemiring F] {n d : Nat}
    (L : Fin d → LinearForm F n) :
    (∏ j : Fin d, (L j).toMvPoly).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ fun j => (L j).toMvPoly).trans ?_
  calc (∑ j : Fin d, (L j).toMvPoly.totalDegree)
      ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ => totalDegree_linearForm_le_one (L j)
    _ = d := by simp

/-- **Nisan–Wigderson Exact-Order Ceiling on a Product of Linear Forms (`pdDimEq_prod_affine_le`):**
`pdDimEq F k (∏ j : Fin d, (L j).toMvPoly) ≤ Nat.choose d k` over every field `F`. -/
theorem pdDimEq_prod_affine_le (F : Type) [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) (k : Nat) :
    pdDimEq F k (∏ j : Fin d, (L j).toMvPoly) ≤ Nat.choose d k :=
  pdDimEq_prod_linear_le F L k

/-- **Nisan–Wigderson All-Orders `2^d` Ceiling on a Product of Linear Forms (`pdDimAll_prod_affine_le`):**
Over every field `F` of arbitrary characteristic,
`pdDimAll F (∏ j : Fin d, (L j).toMvPoly) ≤ 2 ^ d`. -/
theorem pdDimAll_prod_affine_le (F : Type) [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) :
    pdDimAll F (∏ j : Fin d, (L j).toMvPoly) ≤ 2 ^ d := by
  rw [pdDimAll_eq_pdDim_of_totalDegree_le F (totalDegree_prod_linear_le L)]
  calc pdDim F d (∏ j : Fin d, (L j).toMvPoly)
      ≤ ∑ r ∈ Finset.range (d + 1), Nat.choose d r := pdDim_prod_linear_le F L d
    _ = 2 ^ d := Nat.sum_range_choose d

/-- All-orders partial-derivative bound for a single `Depth3ProdGate`: `≤ 2 ^ G.factors.length`. -/
theorem depth3ProdGate_pdDimAll_le (F : Type) [Field F] {n : Nat}
    (G : Depth3ProdGate F n) :
    pdDimAll F G.toMvPoly ≤ 2 ^ G.factors.length := by
  unfold Depth3ProdGate.toMvPoly
  refine (pdDimAll_C_mul_le F G.coeff _).trans ?_
  have hprod : (G.factors.map LinearForm.toMvPoly).prod =
      ∏ j : Fin G.factors.length, (G.factors.get j).toMvPoly := by
    rw [Fin.prod_univ_def]
    congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  rw [hprod]
  exact pdDimAll_prod_affine_le F (fun j => G.factors.get j)

/-- **Nisan–Wigderson All-Orders Ceiling for Degree-Bounded `SigmaPiSigma` Circuits:**
If every product gate of `C : SigmaPiSigma F n` has fan-in at most `d`, then
`pdDimAll F C.toMvPoly ≤ C.size * 2 ^ d`. -/
theorem depth3SPS_pdDimAll_le_of_degBound (F : Type) [Field F] {n d : Nat}
    (C : SigmaPiSigma F n) (hD : C.HasProdDegreeBound d) :
    pdDimAll F C.toMvPoly ≤ C.size * 2 ^ d := by
  unfold Depth3SPS.toMvPoly Depth3SPS.size
  refine (pdDimAll_list_sum_le F _).trans ?_
  rw [List.map_map]
  have haux : ∀ gs : List (Depth3ProdGate F n),
      (∀ G ∈ gs, G.factors.length ≤ d) →
      (gs.map (pdDimAll F ∘ Depth3ProdGate.toMvPoly)).sum ≤ gs.length * 2 ^ d := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons G tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
        have h1 : pdDimAll F G.toMvPoly ≤ 2 ^ d :=
          (depth3ProdGate_pdDimAll_le F G).trans
            (Nat.pow_le_pow_right (by omega) (h G (by simp)))
        have h2 := ih fun G' hG' => h G' (by simp [hG'])
        nlinarith
  exact haux C.gates hD

/-- **Nisan–Wigderson All-Orders Ceiling for Homogeneous `ΣΠΣ` Circuits
(`homogSigmaPiSigma_pdDimAll_le`):**
For every `C : HomogSigmaPiSigma F n d`, `pdDimAll F C.eval ≤ C.size * 2 ^ d`. -/
theorem homogSigmaPiSigma_pdDimAll_le (F : Type) [Field F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    pdDimAll F C.eval ≤ C.size * 2 ^ d := by
  rw [← C.toSigmaPiSigma_toMvPoly, ← C.toSigmaPiSigma_size]
  exact depth3SPS_pdDimAll_le_of_degBound F C.toSigmaPiSigma C.toSigmaPiSigma_hasProdDegreeBound

/-- Packaged Nisan–Wigderson partial-derivative ceilings for any homogeneous depth-3 circuit
`C : HomogSigmaPiSigma F n d`: simultaneously `pdDimEq F k C.eval ≤ C.size * Nat.choose d k` for
every `k` and `pdDimAll F C.eval ≤ C.size * 2 ^ d` over every `[Field F]`. -/
theorem homogSigmaPiSigma_pdDim_ceilings (F : Type) [Field F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    (∀ k : Nat, pdDimEq F k C.eval ≤ C.size * Nat.choose d k) ∧
      pdDimAll F C.eval ≤ C.size * 2 ^ d :=
  ⟨fun k => homogSigmaPiSigma_pdDimEq_le F C k, homogSigmaPiSigma_pdDimAll_le F C⟩

/-! ## Section 4: Chain Rule & Affine-Substitution Monotonicity -/

/-- `substLinearForm φ` promoted to an `F`-algebra homomorphism
`MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin m) F`. -/
noncomputable def substLinearFormAlgHom {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun i => (φ i).toMvPoly

/-- `substLinearFormAlgHom φ` agrees pointwise with `substLinearForm φ`. -/
@[simp] theorem substLinearFormAlgHom_apply {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (f : MvPolynomial (Fin n) F) :
    substLinearFormAlgHom φ f = substLinearForm φ f :=
  rfl

/-- **Multivariable Chain Rule for Affine Substitutions (`pderiv_substLinearForm`):**
For any `φ : Fin n → LinearForm F m`, `j : Fin m`, and `f : MvPolynomial (Fin n) F`,
`pderiv j (substLinearForm φ f) = ∑ i : Fin n, C ((φ i).coeffs j) * substLinearForm φ (pderiv i f)`. -/
theorem pderiv_substLinearForm {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (j : Fin m) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv j (substLinearForm φ f) =
      ∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
        substLinearForm φ (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp [substLinearForm]
  | add p q ihp ihq =>
      rw [map_add, map_add, ihp, ihq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_add, mul_add]
  | mul_X p a ih =>
      have hXa : MvPolynomial.pderiv j (φ a).toMvPoly = MvPolynomial.C ((φ a).coeffs j) := by
        unfold LinearForm.toMvPoly
        rw [map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Finset.sum_eq_single j]
        · rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
            smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
        · intro b _ hbj
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hbj,
            smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hsubX : substLinearForm φ (MvPolynomial.X a) = (φ a).toMvPoly := by
        simp [substLinearForm]
      rw [map_mul, hsubX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hXa]
      have hsum_eq :
          (∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
            substLinearForm φ (MvPolynomial.pderiv i (p * MvPolynomial.X a))) =
          (∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
            (substLinearForm φ (MvPolynomial.pderiv i p) * (φ a).toMvPoly)) +
          MvPolynomial.C ((φ a).coeffs j) * substLinearForm φ p := by
        have hterm : ∀ i : Fin n,
            MvPolynomial.C ((φ i).coeffs j) *
              substLinearForm φ (MvPolynomial.pderiv i (p * MvPolynomial.X a)) =
            MvPolynomial.C ((φ i).coeffs j) *
              (substLinearForm φ (MvPolynomial.pderiv i p) * (φ a).toMvPoly) +
            (if i = a then MvPolynomial.C ((φ a).coeffs j) * substLinearForm φ p else 0) := by
          intro i
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hsubX]
          by_cases hia : i = a
          · subst hia
            rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mul_add]
            simp only [↓reduceIte]
            ring
          · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hia), map_zero, mul_zero, zero_add]
            simp only [hia, ↓reduceIte, add_zero]
            ring
        calc (∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
                substLinearForm φ (MvPolynomial.pderiv i (p * MvPolynomial.X a)))
            = ∑ i : Fin n, (MvPolynomial.C ((φ i).coeffs j) *
                (substLinearForm φ (MvPolynomial.pderiv i p) * (φ a).toMvPoly) +
                (if i = a then MvPolynomial.C ((φ a).coeffs j) * substLinearForm φ p else 0)) :=
              Finset.sum_congr rfl fun i _ => hterm i
          _ = (∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
                (substLinearForm φ (MvPolynomial.pderiv i p) * (φ a).toMvPoly)) +
              ∑ i : Fin n,
                (if i = a then MvPolynomial.C ((φ a).coeffs j) * substLinearForm φ p else 0) :=
              Finset.sum_add_distrib
          _ = (∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
                (substLinearForm φ (MvPolynomial.pderiv i p) * (φ a).toMvPoly)) +
              MvPolynomial.C ((φ a).coeffs j) * substLinearForm φ p := by
              congr 1
              rw [Finset.sum_ite_eq' Finset.univ a]
              simp
      have hcomm :
          (φ a).toMvPoly * (∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
            substLinearForm φ (MvPolynomial.pderiv i p)) =
          ∑ i : Fin n, MvPolynomial.C ((φ i).coeffs j) *
            (substLinearForm φ (MvPolynomial.pderiv i p) * (φ a).toMvPoly) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum_eq, ← hcomm]
      ring

/-- Every `k`-th partial derivative of `substLinearForm φ f` lies in the image of `pdSpaceEq F k f`
under the `F`-linear map `(substLinearFormAlgHom φ).toLinearMap`. -/
theorem pdSpaceEq_substLinearForm_le_map (F : Type) [Field F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (f : MvPolynomial (Fin n) F) :
    ∀ k : Nat,
      pdSpaceEq F k (substLinearForm φ f) ≤
        (pdSpaceEq F k f).map (substLinearFormAlgHom φ).toLinearMap
  | 0 => by
      rw [pdSpaceEq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      dsimp only
      rw [tuplePDeriv_zero]
      exact ⟨f, self_mem_pdSpaceEq_zero f, rfl⟩
  | k + 1 => by
      rw [pdSpaceEq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      dsimp only
      rw [tuplePDeriv_succ]
      have ih : tuplePDeriv (fun j => w j.succ) (substLinearForm φ f) ∈
          (pdSpaceEq F k f).map (substLinearFormAlgHom φ).toLinearMap :=
        pdSpaceEq_substLinearForm_le_map F φ f k (tuplePDeriv_mem_pdSpaceEq _ _)
      rcases ih with ⟨g, hg, hgeq⟩
      rw [← hgeq, AlgHom.toLinearMap_apply, substLinearFormAlgHom_apply, pderiv_substLinearForm]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      refine Submodule.smul_mem _ ((φ i).coeffs (w 0)) ?_
      exact ⟨MvPolynomial.pderiv i g, pderiv_mem_pdSpaceEq_succ i hg, rfl⟩

/-- **Affine-Substitution Monotonicity of `pdDimEq` (`pdDimEq_substLinearForm_le`):**
Substituting any affine linear forms `φ : Fin n → LinearForm F m` cannot increase exact-order
partial-derivative dimension. -/
theorem pdDimEq_substLinearForm_le (F : Type) [Field F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (k : Nat) (f : MvPolynomial (Fin n) F) :
    pdDimEq F k (substLinearForm φ f) ≤ pdDimEq F k f := by
  have := pdSpaceEq_finite F k f
  have hfinMap : Module.Finite F
      ((pdSpaceEq F k f).map (substLinearFormAlgHom φ).toLinearMap) :=
    Module.Finite.map (pdSpaceEq F k f) (substLinearFormAlgHom φ).toLinearMap
  exact (Submodule.finrank_mono (pdSpaceEq_substLinearForm_le_map F φ f k)).trans
    (Submodule.finrank_map_le (substLinearFormAlgHom φ).toLinearMap (pdSpaceEq F k f))

/-- **Affine-Substitution Monotonicity of `pdDim` (`pdDim_substLinearForm_le`):**
Substituting any affine linear forms `φ` cannot increase bounded-order partial-derivative
dimension. -/
theorem pdDim_substLinearForm_le (F : Type) [Field F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (k : Nat) (f : MvPolynomial (Fin n) F) :
    pdDim F k (substLinearForm φ f) ≤ pdDim F k f := by
  have := pdSpaceLe_finite F k f
  have hfinMap : Module.Finite F
      ((pdSpaceLe F k f).map (substLinearFormAlgHom φ).toLinearMap) :=
    Module.Finite.map (pdSpaceLe F k f) (substLinearFormAlgHom φ).toLinearMap
  have hle : pdSpaceLe F k (substLinearForm φ f) ≤
      (pdSpaceLe F k f).map (substLinearFormAlgHom φ).toLinearMap := by
    refine iSup₂_le fun r hr => ?_
    refine (pdSpaceEq_substLinearForm_le_map F φ f r).trans ?_
    exact Submodule.map_mono (le_iSup₂ (f := fun j _ => pdSpaceEq F j f) r hr)
  exact (Submodule.finrank_mono hle).trans
    (Submodule.finrank_map_le (substLinearFormAlgHom φ).toLinearMap (pdSpaceLe F k f))

/-- **Affine-Substitution Monotonicity of `pdDimAll` (`pdDimAll_substLinearForm_le`):**
Substituting any affine linear forms `φ` cannot increase all-orders partial-derivative dimension. -/
theorem pdDimAll_substLinearForm_le (F : Type) [Field F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (f : MvPolynomial (Fin n) F) :
    pdDimAll F (substLinearForm φ f) ≤ pdDimAll F f := by
  have := pdSpaceAll_finite F f
  have hfinMap : Module.Finite F
      ((pdSpaceAll F f).map (substLinearFormAlgHom φ).toLinearMap) :=
    Module.Finite.map (pdSpaceAll F f) (substLinearFormAlgHom φ).toLinearMap
  have hle : pdSpaceAll F (substLinearForm φ f) ≤
      (pdSpaceAll F f).map (substLinearFormAlgHom φ).toLinearMap := by
    refine iSup_le fun r => ?_
    refine (pdSpaceEq_substLinearForm_le_map F φ f r).trans ?_
    exact Submodule.map_mono (pdSpaceEq_le_pdSpaceAll F r f)
  exact (Submodule.finrank_mono hle).trans
    (Submodule.finrank_map_le (substLinearFormAlgHom φ).toLinearMap (pdSpaceAll F f))

/-- **Invertible Affine Invariance of `pdDimEq` (`pdDimEq_substLinearForm_eq_of_inv`):**
If `ψ` is a left inverse to `φ` (`substComp φ ψ = varLinearForm F`), then
`pdDimEq F k (substLinearForm φ f) = pdDimEq F k f`. -/
theorem pdDimEq_substLinearForm_eq_of_inv (F : Type) [Field F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (ψ : Fin m → LinearForm F n)
    (hinv : substComp φ ψ = varLinearForm F (n := n))
    (k : Nat) (f : MvPolynomial (Fin n) F) :
    pdDimEq F k (substLinearForm φ f) = pdDimEq F k f := by
  apply le_antisymm (pdDimEq_substLinearForm_le F φ k f)
  have hback := pdDimEq_substLinearForm_le F ψ k (substLinearForm φ f)
  rw [← substLinearForm_comp, hinv, substLinearForm_varLinearForm] at hback
  exact hback

/-- **Invertible Affine Invariance of `pdDimAll` (`pdDimAll_substLinearForm_eq_of_inv`):**
If `ψ` is a left inverse to `φ`, then `pdDimAll F (substLinearForm φ f) = pdDimAll F f`. -/
theorem pdDimAll_substLinearForm_eq_of_inv (F : Type) [Field F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (ψ : Fin m → LinearForm F n)
    (hinv : substComp φ ψ = varLinearForm F (n := n))
    (f : MvPolynomial (Fin n) F) :
    pdDimAll F (substLinearForm φ f) = pdDimAll F f := by
  apply le_antisymm (pdDimAll_substLinearForm_le F φ f)
  have hback := pdDimAll_substLinearForm_le F ψ (substLinearForm φ f)
  rw [← substLinearForm_comp, hinv, substLinearForm_varLinearForm] at hback
  exact hback

end PNP.NW97PartialDerivativeDimCore
