/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NW97PartialDerivativeDimCore
import PNP.NisanWigdersonESymDepth3LB
import PNP.NisanWigdersonDetPermDepth3LB
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Nisan–Wigderson Symmetric-Polynomial, Determinant, and Permanent Partial-Derivative Bounds

This module establishes the exact partial-derivative dimension profiles and quantitative
homogeneous depth-3 (`ΣΠΣ`) lower bounds of Noam Nisan and Avi Wigderson (*FOCS* 1995, pp. 16–25,
`doi:10.1109/sfcs.1995.492458`; *Comput. Complex.* 6(3):217–234, 1996, `doi:10.1007/bf01294256`)
for the elementary symmetric polynomials `e_d^n`, the formal determinant `Det_n`, and the formal
permanent `Perm_n`:

1. **Subset Derivatives & Disjointness-Matrix Transpose Duality (`Section 1`):**
   - Proves the exact characteristic-free subset derivative formula
     `nw97_subsetPDeriv_esymm`: `subsetPDeriv T (esymm (Fin n) F d) = esymmOn (univ \ T) (d - |T|)`
     for `|T| ≤ d` (and `0` for `|T| > d`).
   - Defines the Kneser / disjointness matrix `disjointnessMatrix F n k r` (`[Disjoint T U]`) and
     proves `pdDimEq_esymm_eq_rank_disjointnessMatrix` over **every** field `[Field F]`.
   - Deduces exact order-reflection symmetry `nw97_esym_pdDimEq_symm`:
     `pdDimEq F k (esymm (Fin n) F d) = pdDimEq F (d - k) (esymm (Fin n) F d)` for all `k ≤ d`
     over every field `F` of arbitrary characteristic.
2. **Complete Exact Partial-Derivative Profiles for `e_d^n` (`Section 2`):**
   - Extends `esym_pdDimEq_eq_choose_charZero` across **all** orders `0 ≤ k ≤ d ≤ n` via transpose
     duality: `pdDimEq F k (esymm (Fin n) F d) = Nat.choose n (min k (d - k))`, yielding the exact
     all-orders dimension `pdDimAll F (esymm (Fin n) F d) = ∑ r ≤ d, C(n, min r (d - r))`.
   - Pairs this with the universal characteristic-free ballot lower bound over every `[Field F]`.
3. **Binomial Ratio Inequalities & `Ω((n/(2d))^{⌊d/2⌋})` Lower Bounds (`Section 3`):**
   - Proves the exact integer inequality `n ^ k * C(d, k) ≤ d ^ k * C(n, k)` for all `k ≤ d ≤ n`
     and the ballot-ratio bound `C(m, k) ≤ 2 * (C(m, k) - C(m, k - 1))` for `1 ≤ k`, `4 * k ≤ m`.
   - Deduces `(n / d) ^ (d / 2) ≤ C.size` over `[Field F] [CharZero F]` (`1 ≤ d ≤ n`) and the
     characteristic-free power bound `(n / (2 * d)) ^ (d / 2) ≤ 2 * C.size` over **every**
     `[Field F]` (`2 ≤ d`, `2 * d ≤ n`).
4. **Vandermonde `C(2n, n)` All-Orders Dimension & Total-Size Bounds for `Det_n` / `Perm_n`
   (`Section 4`):**
   - Proves `pdDimAll F (detPoly F n) = Nat.choose (2 * n) n` and
     `pdDimAll F (permPoly F n) = Nat.choose (2 * n) n` over every `[Field F]` via Vandermonde's
     identity `∑ r ≤ n, C(n, r)^2 = C(2 * n, n)`.
   - Derives exact wire and total-size lower bounds `2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma`
     and `(n + 1) * Nat.choose n (n / 2) ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma` for every
     homogeneous depth-3 circuit computing `detPoly F n` or `permPoly F n`.
-/

namespace PNP.NW97HomogDepth3SymPolyLBCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.NW97PartialDerivativeDimCore

/-! ## Section 1: Subset Derivatives & Disjointness-Matrix Transpose Duality for `e_d^n` -/

/-- Exact characteristic-free subset partial derivative of `MvPolynomial.esymm (Fin n) F d`:
removing variables in `T` yields `esymmOn (Finset.univ \ T) (d - T.card)` when `T.card ≤ d`,
and `0` when `d < T.card`. -/
theorem nw97_subsetPDeriv_esymm {n : Nat} {F : Type} [CommSemiring F]
    (T : Finset (Fin n)) (d : Nat) :
    (T.card ≤ d →
      subsetPDeriv T (MvPolynomial.esymm (Fin n) F d) =
        esymmOn (F := F) (Finset.univ \ T) (d - T.card)) ∧
    (d < T.card → subsetPDeriv T (MvPolynomial.esymm (Fin n) F d) = 0) := by
  constructor
  · intro hle
    rw [← esymmOn_univ]
    exact subsetPDeriv_esymmOn T Finset.univ (Finset.subset_univ T) d hle
  · intro hlt
    rw [← esymmOn_univ]
    have hdeg : (esymmOn (F := F) (Finset.univ : Finset (Fin n)) d).totalDegree ≤ d := by
      have hhom := esymmOn_isHomogeneous (F := F) (Finset.univ : Finset (Fin n)) d
      by_cases h0 : esymmOn (F := F) (Finset.univ : Finset (Fin n)) d = 0
      · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le d
      · exact le_of_eq (hhom.totalDegree h0)
    rw [subsetPDeriv, listPDeriv_eq_tuplePDeriv]
    have hlen : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort _
    exact tuplePDeriv_eq_zero_of_totalDegree_lt _ (by omega)

/-- The `C(n, k) × C(n, r)` Kneser / disjointness matrix over `F`: entry `(T, U)` is `1` if
`Disjoint T U` and `0` otherwise. -/
def disjointnessMatrix (F : Type) [CommSemiring F] (n k r : Nat) :
    Matrix ↥((Finset.univ : Finset (Fin n)).powersetCard k)
           ↥((Finset.univ : Finset (Fin n)).powersetCard r) F :=
  fun T U => if Disjoint T.1 U.1 then 1 else 0

/-- Transposing `disjointnessMatrix F n k r` swaps `k` and `r`. -/
theorem disjointnessMatrix_transpose (F : Type) [CommSemiring F] (n k r : Nat) :
    (disjointnessMatrix F n k r)ᵀ = disjointnessMatrix F n r k := by
  ext U T
  simp only [Matrix.transpose_apply, disjointnessMatrix, disjoint_comm]

/-- Linear embedding of `r`-subset coefficient vectors into `MvPolynomial (Fin n) F` via
squarefree monomials `subsetMono U`. -/
noncomputable def squarefreeMonoEmbed (F : Type) [CommSemiring F] (n r : Nat) :
    (↥((Finset.univ : Finset (Fin n)).powersetCard r) → F) →ₗ[F] MvPolynomial (Fin n) F where
  toFun v := ∑ U : ↥((Finset.univ : Finset (Fin n)).powersetCard r),
    v U • MvPolynomial.monomial (subsetMono U.1) (1 : F)
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- `squarefreeMonoEmbed F n r` is injective over every `[CommSemiring F]`. -/
theorem squarefreeMonoEmbed_injective (F : Type) [CommSemiring F] (n r : Nat) :
    Function.Injective (squarefreeMonoEmbed F n r) := by
  classical
  intro v w hEq
  funext U
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (subsetMono U.1)) hEq
  dsimp only [squarefreeMonoEmbed, LinearMap.coe_mk, AddHom.coe_mk] at hcoeff
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
  have hsingle : ∀ x : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F,
      (∑ V : ↥((Finset.univ : Finset (Fin n)).powersetCard r),
        (x V • MvPolynomial.monomial (subsetMono V.1) (1 : F)).coeff (subsetMono U.1)) = x U := by
    intro x
    rw [Finset.sum_eq_single U]
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]; simp
    · intro V _ hVU
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hne : subsetMono V.1 ≠ subsetMono U.1 := fun h =>
        hVU (Subtype.ext (subsetMono_injective n h))
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ U) hnot
  rw [hsingle v, hsingle w] at hcoeff
  exact hcoeff

/-- Each column `T` of `disjointnessMatrix F n (d - k) k`, embedded via `squarefreeMonoEmbed`,
recovers `subsetPDeriv T (esymm (Fin n) F d)`. -/
theorem squarefreeMonoEmbed_disjointness_col (F : Type) [CommSemiring F] {n d k : Nat}
    (hkd : k ≤ d) (T : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    squarefreeMonoEmbed F n (d - k) (fun U => disjointnessMatrix F n (d - k) k U T) =
      subsetPDeriv T.1 (MvPolynomial.esymm (Fin n) F d) := by
  classical
  have hTcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
  rw [(nw97_subsetPDeriv_esymm T.1 d).1 (by omega), hTcard]
  ext μ
  dsimp only [squarefreeMonoEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  rw [MvPolynomial.coeff_sum, esymmOn_coeff]
  by_cases h : ∃ S ∈ (Finset.univ \ T.1).powersetCard (d - k), subsetMono S = μ
  · obtain ⟨S, hS, rfl⟩ := h
    have hSm := Finset.mem_powersetCard.mp hS
    have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - k) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSm.2⟩
    have hdisj : Disjoint S T.1 := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      exact (Finset.mem_sdiff.mp (hSm.1 hxS)).2 hxT
    have hex : ∃ S' ∈ (Finset.univ \ T.1).powersetCard (d - k), subsetMono S' = subsetMono S :=
      ⟨S, hS, rfl⟩
    simp only [hex, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨S, hSmem⟩ : ↥((Finset.univ : Finset (Fin n)).powersetCard (d - k)))]
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      simp [disjointnessMatrix, hdisj]
    · intro U _ hUS
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hne : subsetMono U.1 ≠ subsetMono S := fun hEq =>
        hUS (Subtype.ext (subsetMono_injective n hEq))
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun U _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    by_cases hU : subsetMono U.1 = μ
    · have hnotDisj : ¬ Disjoint U.1 T.1 := by
        intro hdisj
        apply h
        refine ⟨U.1, Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp U.2).2⟩, hU⟩
        intro x hxU
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hxU⟩
      simp [disjointnessMatrix, hnotDisj]
    · simp [hU]

private theorem tuplePDeriv_esymmOn_eq_zero_or_subset {n : Nat} {F : Type} [CommSemiring F] :
    ∀ {k : Nat} (U : Finset (Fin n)) (d : Nat) (w : Fin k → Fin n),
      tuplePDeriv w (esymmOn (F := F) U d) = 0 ∨
        ∃ T ∈ U.powersetCard k, tuplePDeriv w (esymmOn (F := F) U d) =
          subsetPDeriv T (esymmOn (F := F) U d)
  | 0, U, d, w => by
      right
      refine ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩, ?_⟩
      simp [tuplePDeriv_zero, subsetPDeriv, listPDeriv]
  | k + 1, U, d, w => by
      classical
      rw [tuplePDeriv_succ]
      rcases tuplePDeriv_esymmOn_eq_zero_or_subset (F := F) U d (fun j => w j.succ) with h0 | ⟨T, hT, hEq⟩
      · left; rw [h0, map_zero]
      · rw [hEq]
        have hTm := Finset.mem_powersetCard.mp hT
        by_cases hkd : k ≤ d
        · rw [subsetPDeriv_esymmOn T U hTm.1 d (by omega), hTm.2]
          by_cases hmem : w 0 ∈ U \ T
          · cases hdk : d - k with
            | zero =>
                left
                rw [esymmOn_zero]
                simp
            | succ r =>
                right
                have hwU : w 0 ∈ U := (Finset.mem_sdiff.mp hmem).1
                have hwT : w 0 ∉ T := (Finset.mem_sdiff.mp hmem).2
                have hins_mem : insert (w 0) T ∈ U.powersetCard (k + 1) :=
                  Finset.mem_powersetCard.mpr
                    ⟨Finset.insert_subset_iff.mpr ⟨hwU, hTm.1⟩, by
                      rw [Finset.card_insert_of_notMem hwT, hTm.2]⟩
                refine ⟨insert (w 0) T, hins_mem, ?_⟩
                rw [pderiv_esymmOn_of_mem hmem r,
                  subsetPDeriv_esymmOn (insert (w 0) T) U
                    (Finset.mem_powersetCard.mp hins_mem).1 d (by
                      rw [Finset.card_insert_of_notMem hwT, hTm.2]; omega),
                  Finset.card_insert_of_notMem hwT, hTm.2]
                have hdiff : (U \ T).erase (w 0) = U \ insert (w 0) T := by
                  ext x
                  simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
                  tauto
                have hsub : d - (k + 1) = r := by omega
                rw [hdiff, hsub]
          · left
            exact pderiv_esymmOn_of_notMem hmem (d - k)
        · left
          have hdeg : (esymmOn (F := F) U d).totalDegree ≤ d := by
            have hhom := esymmOn_isHomogeneous (F := F) U d
            by_cases hzero : esymmOn (F := F) U d = 0
            · rw [hzero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le d
            · exact le_of_eq (hhom.totalDegree hzero)
          have hsub0 : subsetPDeriv T (esymmOn (F := F) U d) = 0 := by
            rw [subsetPDeriv, listPDeriv_eq_tuplePDeriv]
            have hlen : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort _
            exact tuplePDeriv_eq_zero_of_totalDegree_lt _ (by omega)
          rw [hsub0, map_zero]

/-- **Exact Matrix-Rank Characterization of `pdDimEq F k (esymm (Fin n) F d)`:**
Over **every** field `[Field F]` of **arbitrary characteristic** and all `k ≤ d`,
`pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = (disjointnessMatrix F n k (d - k)).rank`. -/
theorem pdDimEq_esymm_eq_rank_disjointnessMatrix (F : Type) [Field F] {n d k : Nat}
    (hkd : k ≤ d) :
    pdDimEq F k (MvPolynomial.esymm (Fin n) F d) =
      (disjointnessMatrix F n k (d - k)).rank := by
  classical
  let M := disjointnessMatrix F n (d - k) k
  let ι := squarefreeMonoEmbed F n (d - k)
  have hrange :
      LinearMap.range (ι.comp M.mulVecLin) =
        pdSpaceEq F k (MvPolynomial.esymm (Fin n) F d) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      simp only [LinearMap.comp_apply]
      have hvec : M.mulVecLin v =
          ∑ T : ↥((Finset.univ : Finset (Fin n)).powersetCard k),
            v T • fun U => M U T := by
        funext U
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hvec, map_sum]
      refine Submodule.sum_mem _ fun T _ => ?_
      rw [map_smul, squarefreeMonoEmbed_disjointness_col F hkd T]
      exact Submodule.smul_mem _ (v T)
        (subsetPDeriv_mem_pdSpaceEq (Finset.mem_powersetCard.mp T.2).2 _)
    · rw [pdSpaceEq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      dsimp only
      rw [← esymmOn_univ]
      rcases tuplePDeriv_esymmOn_eq_zero_or_subset (F := F) Finset.univ d w with h0 | ⟨T, hT, hEq⟩
      · rw [h0]; exact Submodule.zero_mem _
      · rw [hEq, esymmOn_univ,
          ← squarefreeMonoEmbed_disjointness_col F hkd ⟨T, hT⟩]
        refine ⟨Pi.single ⟨T, hT⟩ (1 : F), ?_⟩
        simp only [LinearMap.comp_apply]
        congr 1
        funext U
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, M]
  have hinj : Function.Injective ι := squarefreeMonoEmbed_injective F n (d - k)
  have hfinrank :
      Module.finrank F (LinearMap.range (ι.comp M.mulVecLin)) =
        Module.finrank F (LinearMap.range M.mulVecLin) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective ι hinj (LinearMap.range M.mulVecLin)).symm.finrank_eq
  calc pdDimEq F k (MvPolynomial.esymm (Fin n) F d)
      = Module.finrank F (LinearMap.range (ι.comp M.mulVecLin)) := by rw [pdDimEq, hrange]
    _ = Module.finrank F (LinearMap.range M.mulVecLin) := hfinrank
    _ = M.rank := rfl
    _ = Mᵀ.rank := (Matrix.rank_transpose M).symm
    _ = (disjointnessMatrix F n k (d - k)).rank := by
        rw [disjointnessMatrix_transpose]

/-- **Characteristic-Free Order-Reflection Symmetry for `e_d^n` (`nw97_esym_pdDimEq_symm`):**
Over **every** field `[Field F]` of **arbitrary characteristic** and all `k ≤ d`,
`pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = pdDimEq F (d - k) (MvPolynomial.esymm (Fin n) F d)`. -/
theorem nw97_esym_pdDimEq_symm (F : Type) [Field F] {n d k : Nat} (hkd : k ≤ d) :
    pdDimEq F k (MvPolynomial.esymm (Fin n) F d) =
      pdDimEq F (d - k) (MvPolynomial.esymm (Fin n) F d) := by
  rw [pdDimEq_esymm_eq_rank_disjointnessMatrix F hkd,
    pdDimEq_esymm_eq_rank_disjointnessMatrix F (Nat.sub_le d k),
    Nat.sub_sub_self hkd, ← disjointnessMatrix_transpose, Matrix.rank_transpose]

/-! ## Section 2: Complete Exact Partial-Derivative Profiles for `e_d^n` -/

/-- **Complete Exact Characteristic-Zero Formula for `pdDimEq` of `e_d^n`:**
Over every `[Field F] [CharZero F]` and **all** `0 ≤ k ≤ d ≤ n` (removing the `2 * k ≤ d`
restriction via `nw97_esym_pdDimEq_symm`),
`pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n (min k (d - k))`. -/
theorem nw97_esym_pdDimEq_exact_charZero (F : Type) [Field F] [CharZero F] {n d k : Nat}
    (hkd : k ≤ d) (hdn : d ≤ n) :
    pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n (min k (d - k)) := by
  by_cases h2k : 2 * k ≤ d
  · have hmin : min k (d - k) = k := Nat.min_eq_left (by omega)
    rw [hmin]
    exact esym_pdDimEq_eq_choose_charZero F h2k hdn
  · have hmin : min k (d - k) = d - k := Nat.min_eq_right (by omega)
    rw [hmin, nw97_esym_pdDimEq_symm F hkd]
    exact esym_pdDimEq_eq_choose_charZero F (by omega) hdn

/-- **Exact All-Orders Partial-Derivative Dimension of `e_d^n` over `CharZero`:**
For every `[Field F] [CharZero F]` and `d ≤ n`,
`pdDimAll F (MvPolynomial.esymm (Fin n) F d) =
  ∑ r ∈ Finset.range (d + 1), Nat.choose n (min r (d - r))`. -/
theorem nw97_esym_pdDimAll_exact_charZero (F : Type) [Field F] [CharZero F] {n d : Nat}
    (hdn : d ≤ n) :
    pdDimAll F (MvPolynomial.esymm (Fin n) F d) =
      ∑ r ∈ Finset.range (d + 1), Nat.choose n (min r (d - r)) := by
  have hhom : (MvPolynomial.esymm (Fin n) F d).IsHomogeneous d := by
    rw [← esymmOn_univ]
    exact esymmOn_isHomogeneous Finset.univ d
  rw [pdDimAll_eq_sum_pdDimEq_of_isHomogeneous F hhom]
  refine Finset.sum_congr rfl fun r hr => ?_
  exact nw97_esym_pdDimEq_exact_charZero F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hdn

/-- **Characteristic-Free Lower Bound on `pdDimEq` of `e_d^n` (Nisan–Wigderson / Ballot Bound):**
Over every `[Field F]` of arbitrary characteristic, for `1 ≤ k` and `2 * k ≤ d ≤ n`,
`Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
  pdDimEq F k (MvPolynomial.esymm (Fin n) F d)`. -/
theorem nw97_esym_pdDimEq_ge_charFree (F : Type) [Field F] {n d k : Nat}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ d) (hdn : d ≤ n) :
    Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
      pdDimEq F k (MvPolynomial.esymm (Fin n) F d) :=
  esym_pdDimEq_ge_charFree F hk h2k hdn

/-- Characteristic-free lower bound on `pdDimAll F (esymm (Fin n) F d)` via the direct-sum
decomposition over orders `0 ≤ r ≤ d`. -/
theorem nw97_esym_pdDimAll_ge_charFree (F : Type) [Field F] {n d k : Nat}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ d) (hdn : d ≤ n) :
    Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
      pdDimAll F (MvPolynomial.esymm (Fin n) F d) :=
  (esym_pdDimEq_ge_charFree F hk h2k hdn).trans (pdDimEq_le_pdDimAll F k _)

/-! ## Section 3: Binomial Ratio Estimates & `Ω((n/(2d))^{⌊d/2⌋})` Power Lower Bounds -/

/-- Exact integer binomial-ratio inequality: for all `k ≤ d ≤ n`,
`n ^ k * Nat.choose d k ≤ d ^ k * Nat.choose n k`. -/
theorem pow_mul_choose_le_pow_mul_choose {n d k : Nat} (hkd : k ≤ d) (hdn : d ≤ n) :
    n ^ k * Nat.choose d k ≤ d ^ k * Nat.choose n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_le : k ≤ d := Nat.le_of_succ_le hkd
      have hih := ih hk_le
      have hstep_n : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
        Nat.choose_succ_right_eq n k
      have hstep_d : Nat.choose d (k + 1) * (k + 1) = Nat.choose d k * (d - k) :=
        Nat.choose_succ_right_eq d k
      have hcross : n * (d - k) ≤ d * (n - k) := by
        have h1 : n * (d - k) + n * k = n * d := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hk_le]
        have h2 : d * (n - k) + d * k = d * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (hk_le.trans hdn)]
        have h3 : d * k ≤ n * k := Nat.mul_le_mul_right k hdn
        have hcomm : n * d = d * n := Nat.mul_comm n d
        omega
      have hmul : (n ^ (k + 1) * Nat.choose d (k + 1)) * (k + 1) ≤
          (d ^ (k + 1) * Nat.choose n (k + 1)) * (k + 1) := by
        calc (n ^ (k + 1) * Nat.choose d (k + 1)) * (k + 1)
            = n ^ (k + 1) * (Nat.choose d (k + 1) * (k + 1)) := by ring
          _ = n ^ (k + 1) * (Nat.choose d k * (d - k)) := by rw [hstep_d]
          _ = (n ^ k * Nat.choose d k) * (n * (d - k)) := by rw [Nat.pow_succ]; ring
          _ ≤ (d ^ k * Nat.choose n k) * (d * (n - k)) := Nat.mul_le_mul hih hcross
          _ = d ^ (k + 1) * (Nat.choose n k * (n - k)) := by rw [Nat.pow_succ]; ring
          _ = d ^ (k + 1) * (Nat.choose n (k + 1) * (k + 1)) := by rw [← hstep_n]
          _ = (d ^ (k + 1) * Nat.choose n (k + 1)) * (k + 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- From `Nat.choose n k ≤ s * Nat.choose d k` (`k ≤ d ≤ n`, `0 < d`), extract both
`n ^ k ≤ d ^ k * s` and the integer power bound `(n / d) ^ k ≤ s`. -/
theorem div_pow_le_of_choose_le_mul_choose {n d k s : Nat}
    (hd : 0 < d) (hkd : k ≤ d) (hdn : d ≤ n)
    (h : Nat.choose n k ≤ s * Nat.choose d k) :
    n ^ k ≤ d ^ k * s ∧ (n / d) ^ k ≤ s := by
  have hpos_ch : 0 < Nat.choose d k := Nat.choose_pos hkd
  have hmul : n ^ k * Nat.choose d k ≤ (d ^ k * s) * Nat.choose d k := by
    calc n ^ k * Nat.choose d k
        ≤ d ^ k * Nat.choose n k := pow_mul_choose_le_pow_mul_choose hkd hdn
      _ ≤ d ^ k * (s * Nat.choose d k) := Nat.mul_le_mul_left (d ^ k) h
      _ = (d ^ k * s) * Nat.choose d k := by ring
  have hpow : n ^ k ≤ d ^ k * s := Nat.le_of_mul_le_mul_right hmul hpos_ch
  have hdiv_mul : (n / d) * d ≤ n := Nat.div_mul_le_self n d
  have hq : (n / d) ^ k * d ^ k ≤ s * d ^ k := by
    calc (n / d) ^ k * d ^ k
        = ((n / d) * d) ^ k := (Nat.mul_pow _ _ _).symm
      _ ≤ n ^ k := Nat.pow_le_pow_left hdiv_mul k
      _ ≤ d ^ k * s := hpow
      _ = s * d ^ k := Nat.mul_comm _ _
  exact ⟨hpow, Nat.le_of_mul_le_mul_right hq (Nat.pow_pos hd)⟩

/-- Ballot-difference half-factor lemma: whenever `1 ≤ k` and `4 * k ≤ m`,
`Nat.choose m k ≤ 2 * (Nat.choose m k - Nat.choose m (k - 1))`. -/
theorem choose_le_two_mul_ballot_diff {m k : Nat} (hk : 1 ≤ k) (h4k : 4 * k ≤ m) :
    Nat.choose m k ≤ 2 * (Nat.choose m k - Nat.choose m (k - 1)) := by
  have hk1 : (k - 1) + 1 = k := by omega
  have hrec := Nat.choose_succ_right_eq m (k - 1)
  rw [hk1] at hrec
  have h2le : 2 * k ≤ m - (k - 1) := by omega
  have hmul : (2 * Nat.choose m (k - 1)) * (m - (k - 1)) ≤ Nat.choose m k * (m - (k - 1)) := by
    calc (2 * Nat.choose m (k - 1)) * (m - (k - 1))
        = 2 * (Nat.choose m (k - 1) * (m - (k - 1))) := by ring
      _ = 2 * (Nat.choose m k * k) := by rw [← hrec]
      _ = Nat.choose m k * (2 * k) := by ring
      _ ≤ Nat.choose m k * (m - (k - 1)) := Nat.mul_le_mul_left _ h2le
  have hhalf : 2 * Nat.choose m (k - 1) ≤ Nat.choose m k :=
    Nat.le_of_mul_le_mul_right hmul (by omega)
  omega

/-- **Nisan–Wigderson `Ω((n/d)^{⌊d/2⌋})` Homogeneous Depth-3 Lower Bound over `CharZero`:**
Over every `[Field F] [CharZero F]`, for all `1 ≤ d ≤ n`, every `C : HomogSigmaPiSigma F n d`
computing `esymm (Fin n) F d` satisfies
`Nat.choose n (d / 2) ≤ C.size * Nat.choose d (d / 2)`,
`n ^ (d / 2) ≤ d ^ (d / 2) * C.size`, `(n / d) ^ (d / 2) ≤ C.size`, and
`(n / (2 * d)) ^ (d / 2) ≤ C.size`. -/
theorem nw97_esym_homog_depth3_power_lb_charZero (F : Type) [Field F] [CharZero F]
    {n d : Nat} (hd : 1 ≤ d) (hdn : d ≤ n)
    (C : HomogSigmaPiSigma F n d) (hC : C.eval = MvPolynomial.esymm (Fin n) F d) :
    Nat.choose n (d / 2) ≤ C.size * Nat.choose d (d / 2) ∧
      n ^ (d / 2) ≤ d ^ (d / 2) * C.size ∧
      (n / d) ^ (d / 2) ≤ C.size ∧
      (n / (2 * d)) ^ (d / 2) ≤ C.size := by
  have hch := nisan_wigderson_esym_homog_depth3_lb_charZero F (k := d / 2) (by omega) hdn C hC
  obtain ⟨hpow, hdiv⟩ := div_pow_le_of_choose_le_mul_choose (by omega) (by omega) hdn hch
  have h2div : n / (2 * d) ≤ n / d := Nat.div_le_div_left (by omega) (by omega)
  exact ⟨hch, hpow, hdiv, (Nat.pow_le_pow_left h2div _).trans hdiv⟩

/-- **Nisan–Wigderson Characteristic-Free `Ω((n/(2d))^{⌊d/2⌋})` Homogeneous Depth-3 Lower Bound:**
Over **every** field `[Field F]` of **arbitrary characteristic**, for all `2 ≤ d` and `2 * d ≤ n`,
every `C : HomogSigmaPiSigma F n d` computing `esymm (Fin n) F d` satisfies
`(n / (2 * d)) ^ (d / 2) ≤ 2 * C.size`. -/
theorem nw97_esym_homog_depth3_power_lb_charFree (F : Type) [Field F]
    {n d : Nat} (hd : 2 ≤ d) (h2dn : 2 * d ≤ n)
    (C : HomogSigmaPiSigma F n d) (hC : C.eval = MvPolynomial.esymm (Fin n) F d) :
    (n / (2 * d)) ^ (d / 2) ≤ 2 * C.size := by
  set k : Nat := d / 2
  set m : Nat := n - (d - 2 * k)
  have hk : 1 ≤ k := by omega
  have h2k : 2 * k ≤ d := by omega
  have hdn : d ≤ n := by omega
  have h4k : 4 * k ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hbal_lb := nisan_wigderson_esym_homog_depth3_lb F hk h2k hdn C hC
  have hhalf := choose_le_two_mul_ballot_diff hk h4k
  have hch : Nat.choose m k ≤ (2 * C.size) * Nat.choose d k := by
    calc Nat.choose m k
        ≤ 2 * (Nat.choose m k - Nat.choose m (k - 1)) := hhalf
      _ ≤ 2 * (C.size * Nat.choose d k) := Nat.mul_le_mul_left 2 hbal_lb
      _ = (2 * C.size) * Nat.choose d k := by ring
  obtain ⟨_, hdiv_m⟩ := div_pow_le_of_choose_le_mul_choose (by omega) (by omega) hdm hch
  have hq_le : n / (2 * d) ≤ m / d := by
    have hmul : (n / (2 * d)) * (2 * d) ≤ n := Nat.div_mul_le_self n (2 * d)
    have hpos_q : 1 ≤ n / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmd : (n / (2 * d)) * d ≤ m := by
      have h2x : 2 * ((n / (2 * d)) * d) ≤ n := by linarith
      have hxge : 2 ≤ (n / (2 * d)) * d := by nlinarith
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmd
  exact (Nat.pow_le_pow_left hq_le k).trans hdiv_m

/-! ## Section 4: Vandermonde `C(2n, n)` All-Orders Dimension & Total-Size Bounds for `Det`/`Perm` -/

/-- Vandermonde's central-binomial identity:
`∑ r ∈ Finset.range (n + 1), Nat.choose n r ^ 2 = Nat.choose (2 * n) n`. -/
theorem sum_range_choose_sq_eq_central (n : Nat) :
    ∑ r ∈ Finset.range (n + 1), Nat.choose n r ^ 2 = Nat.choose (2 * n) n := by
  have hv := Nat.add_choose_eq n n n
  have h2n : n + n = 2 * n := by omega
  rw [h2n] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose n i * Nat.choose n j)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.choose_symm hrn, sq]

/-- **Exact All-Orders Partial-Derivative Dimension of `Det_n`:**
Over **every** field `[Field F]` of **arbitrary characteristic** and every `n : Nat`,
`pdDimAll F (detPoly F n) = Nat.choose (2 * n) n`. -/
theorem detPoly_pdDimAll_eq (F : Type) [Field F] (n : Nat) :
    pdDimAll F (detPoly F n) = Nat.choose (2 * n) n := by
  rw [pdDimAll_eq_sum_pdDimEq_of_isHomogeneous F (detPoly_isHomogeneous F n)]
  calc (∑ r ∈ Finset.range (n + 1), pdDimEq F r (detPoly F n))
      = ∑ r ∈ Finset.range (n + 1), Nat.choose n r ^ 2 :=
        Finset.sum_congr rfl fun r _ => detPoly_pdDimEq_eq F n r
    _ = Nat.choose (2 * n) n := sum_range_choose_sq_eq_central n

/-- **Exact All-Orders Partial-Derivative Dimension of `Perm_n`:**
Over **every** field `[Field F]` of **arbitrary characteristic** and every `n : Nat`,
`pdDimAll F (permPoly F n) = Nat.choose (2 * n) n`. -/
theorem permPoly_pdDimAll_eq (F : Type) [Field F] (n : Nat) :
    pdDimAll F (permPoly F n) = Nat.choose (2 * n) n := by
  rw [pdDimAll_eq_sum_pdDimEq_of_isHomogeneous F (permPoly_isHomogeneous F n)]
  calc (∑ r ∈ Finset.range (n + 1), pdDimEq F r (permPoly F n))
      = ∑ r ∈ Finset.range (n + 1), Nat.choose n r ^ 2 :=
        Finset.sum_congr rfl fun r _ => permPoly_pdDimEq_eq F n r
    _ = Nat.choose (2 * n) n := sum_range_choose_sq_eq_central n

/-- All-orders partial-derivative dimension agrees identically on `detPoly F n` and `permPoly F n`
over every `[Field F]`. -/
theorem detPoly_pdDimAll_eq_permPoly (F : Type) [Field F] (n : Nat) :
    pdDimAll F (detPoly F n) = pdDimAll F (permPoly F n) := by
  rw [detPoly_pdDimAll_eq, permPoly_pdDimAll_eq]

/-- Bottom multiplication wire count of a `HomogSigmaPiSigma F n d` circuit is exactly `d * C.size`. -/
theorem homogSigmaPiSigma_bottomProdWires {F : Type} [Zero F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    sigmaPiSigmaBottomProdWires C.toSigmaPiSigma = d * C.size := by
  unfold sigmaPiSigmaBottomProdWires HomogSigmaPiSigma.toSigmaPiSigma HomogSigmaPiSigma.size
  rw [List.map_map]
  have hfun : (fun x : HomogProdGate F n d => x.toDepth3ProdGate.factors.length) = fun _ => d := by
    funext G
    simp [HomogProdGate.toDepth3ProdGate]
  have hcomp : ((fun G : Depth3ProdGate F n => G.factors.length) ∘ HomogProdGate.toDepth3ProdGate) =
      fun _ => d := hfun
  rw [hcomp, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Total size (`size + bottomProdWires`) of a `HomogSigmaPiSigma F n d` circuit is exactly
`(d + 1) * C.size`. -/
theorem homogSigmaPiSigma_totalSize {F : Type} [Zero F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    sigmaPiSigmaTotalSize C.toSigmaPiSigma = (d + 1) * C.size := by
  unfold sigmaPiSigmaTotalSize
  rw [C.toSigmaPiSigma_size, homogSigmaPiSigma_bottomProdWires]
  ring

/-- **Exponential Fan-In and Total-Size Homogeneous `ΣΠΣ` Lower Bounds for `Det_n` and `Perm_n`:**
Over **every** field `[Field F]` of **arbitrary characteristic** and every `n : Nat`, every
homogeneous depth-3 `ΣΠΣ` circuit computing `detPoly F n` or `permPoly F n` satisfies
`Nat.choose n (n / 2) ≤ C.size`, `2 ^ n ≤ (n + 1) * C.size`,
`n * Nat.choose n (n / 2) ≤ sigmaPiSigmaBottomProdWires C.toSigmaPiSigma`,
`(n + 1) * Nat.choose n (n / 2) ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma`, and
`2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma`. -/
theorem nw97_det_perm_homog_depth3_totalSize_lb (F : Type) [Field F] (n : Nat) :
    (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPoly F n →
      Nat.choose n (n / 2) ≤ C.size ∧
      2 ^ n ≤ (n + 1) * C.size ∧
      n * Nat.choose n (n / 2) ≤ sigmaPiSigmaBottomProdWires C.toSigmaPiSigma ∧
      (n + 1) * Nat.choose n (n / 2) ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma ∧
      2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma) ∧
    (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPoly F n →
      Nat.choose n (n / 2) ≤ C.size ∧
      2 ^ n ≤ (n + 1) * C.size ∧
      n * Nat.choose n (n / 2) ≤ sigmaPiSigmaBottomProdWires C.toSigmaPiSigma ∧
      (n + 1) * Nat.choose n (n / 2) ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma ∧
      2 ^ n ≤ sigmaPiSigmaTotalSize C.toSigmaPiSigma) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_⟩
  · obtain ⟨hch, h2n⟩ := nisan_wigderson_det_homog_depth3_exp_lb F n C hC
    rw [homogSigmaPiSigma_bottomProdWires, homogSigmaPiSigma_totalSize]
    exact ⟨hch, h2n, Nat.mul_le_mul_left n hch, Nat.mul_le_mul_left (n + 1) hch, h2n⟩
  · obtain ⟨hch, h2n⟩ := nisan_wigderson_perm_homog_depth3_exp_lb F n C hC
    rw [homogSigmaPiSigma_bottomProdWires, homogSigmaPiSigma_totalSize]
    exact ⟨hch, h2n, Nat.mul_le_mul_left n hch, Nat.mul_le_mul_left (n + 1) hch, h2n⟩

end PNP.NW97HomogDepth3SymPolyLBCore
