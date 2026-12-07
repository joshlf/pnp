/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination

/-!
# Nisan–Wigderson Exponential Homogeneous Depth-3 Lower Bounds & Ben-Or Separation for `ESym`

This module formalizes the Nisan–Wigderson (*FOCS 1995*, pp. 16–25; *Comput. Complex.*
6(3):217–234, 1997) exponential homogeneous depth-3 (`ΣΠΣ`) lower bound for the elementary
symmetric polynomials `ESym_{n, d}` together with Ben-Or's matching `O(n²)` non-homogeneous
`ΣΠΣ` upper bound, establishing an unconditional exponential separation between homogeneous
and non-homogeneous depth-3 arithmetic circuits:

1. **Subset Elementary Symmetric Polynomials & Exact Difference-Derivation Identity (Section 1):**
   - Defines `esymmOn U d = ∑ S ∈ U.powersetCard d, ∏ i ∈ S, X_i` agreeing with Mathlib's
     `MvPolynomial.esymm (Fin n) F d` at `U = Finset.univ`.
   - Proves exact partial-derivative and difference-derivation identities:
     `pderiv a (esymmOn U (d + 2)) - pderiv b (esymmOn U (d + 2)) = (X b - X a) * esymmOn ((U.erase a).erase b) d`,
     iterating across `k` disjoint pairs `(a_j, b_j)` via `iterDiffPDeriv`.
2. **Ballot Subsets, Reflection Principle, & Characteristic-Free `ESym` Rank Bound (Section 2):**
   - Formalizes ballot-valid `k`-subsets `ballotSubsets m k` (`2 * |B ∩ {≤ t}| ≤ t + 1`) and
     proves the exact reflection-principle cardinality `Nat.choose m k - Nat.choose m (k - 1)`
     for `1 ≤ k` and `2 * k ≤ m`.
   - Uses `iterDiffPDeriv` along the matched prefix partners `a_j < b_j` together with
     `pdDimEq_ge_of_triangular_coeff` to prove the universal characteristic-free bound
     `Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤ pdDimEq F k (esymm (Fin n) F d)`
     over **every** `[Field F]` of **any** characteristic (`esym_pdDimEq_ge_charFree`), matching
     Wilson's finite-field rank bound (witnessed tightly over `ZMod 3` by
     `esym_4_2_zmod3_pderiv_sum_zero`).
3. **Exact Characteristic-Zero Full-Rank Theorem (`esym_pdDimEq_eq_choose_charZero`, Section 3):**
   - Proves the `sl_2` up/down commutator identity on the Boolean lattice and Hard Lefschetz
     injectivity of iterated up-operators, deducing Gottlieb's theorem and the exact full rank
     `pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n k` for all `2 * k ≤ d ≤ n`
     over every `[Field F] [CharZero F]`.
4. **Unconditional Exponential Homogeneous `ΣΠΣ` Lower Bounds (Section 4):**
   - Proves `nisan_wigderson_esym_homog_depth3_lb` (characteristic-free) and
     `nisan_wigderson_esym_homog_depth3_lb_charZero`, yielding explicit exponential lower bounds
     `2 ^ (d / 2) ≤ 2 * C.size` for `ESym_{2d, d}` over every `[Field F]` and
     `2 ^ k ≤ C.size` for `ESym_{4k, 2k}` over `[CharZero F]`.
5. **Ben-Or's `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound & Homogenization Separation (Section 5):**
   - Uses Lagrange coefficient extraction on `∏ i : Fin n, (1 + X_i * T)` at any `n + 1` distinct
     field points `α : Fin (n + 1) → F` to construct `benOrESymCircuit α d : SigmaPiSigma F n`
     of top fan-in `n + 1`, product fan-in `n`, total gate count `(n + 1)² + 1`, and sparse wire
     size `≤ (n + 1) * (3 * n + 1)`.
   - Combines both bounds into `homog_vs_nonhomog_depth3_exp_sep`: `ESym_{2d, d}` has `O(d²)`
     non-homogeneous `ΣΠΣ` circuits yet requires `2^{Ω(d)}` homogeneous `ΣΠΣ` circuits.
-/

namespace PNP.NisanWigdersonESymDepth3LB

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.Depth3HomogeneousCircuitAndPDCore

/-! ## Section 1: Subset Elementary Symmetric Polynomials & Difference-Derivation Identity -/

/-- Elementary symmetric polynomial of degree `d` restricted to a subset `U ⊆ Fin n` of variables:
`esymmOn U d = ∑ S ∈ U.powersetCard d, ∏ i ∈ S, X_i`. -/
noncomputable def esymmOn {n : Nat} {F : Type} [CommSemiring F]
    (U : Finset (Fin n)) (d : Nat) : MvPolynomial (Fin n) F :=
  ∑ S ∈ U.powersetCard d, ∏ i ∈ S, MvPolynomial.X i

/-- Product of distinct variables `∏ i ∈ S, X_i` equals `MvPolynomial.monomial (subsetMono S) 1`. -/
theorem prod_X_eq_monomial_subsetMono {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F)) =
      MvPolynomial.monomial (subsetMono S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      congr 1
      have hdisj : Disjoint ({a} : Finset (Fin n)) T := Finset.disjoint_singleton_left.mpr ha
      have hunion : insert a T = {a} ∪ T := by ext x; simp
      rw [hunion, subsetMono_union hdisj]
      simp [subsetMono]

/-- `esymmOn Finset.univ d` equals Mathlib's `MvPolynomial.esymm (Fin n) F d`. -/
theorem esymmOn_univ {n : Nat} {F : Type} [CommSemiring F] (d : Nat) :
    esymmOn (Finset.univ : Finset (Fin n)) d = MvPolynomial.esymm (Fin n) F d := by
  unfold esymmOn
  rw [MvPolynomial.esymm_eq_sum_monomial]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prod_X_eq_monomial_subsetMono]
  rfl

/-- `esymmOn U 0 = 1`. -/
@[simp] theorem esymmOn_zero {n : Nat} {F : Type} [CommSemiring F] (U : Finset (Fin n)) :
    esymmOn (F := F) U 0 = 1 := by
  simp [esymmOn]

/-- `esymmOn U d = 0` whenever `U.card < d`. -/
theorem esymmOn_eq_zero_of_lt {n : Nat} {F : Type} [CommSemiring F]
    (U : Finset (Fin n)) {d : Nat} (h : U.card < d) :
    esymmOn (F := F) U d = 0 := by
  unfold esymmOn
  rw [Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

/-- Exact multilinear coefficient lookup for `esymmOn U d`. -/
theorem esymmOn_coeff_subsetMono {n : Nat} {F : Type} [CommSemiring F]
    (U S : Finset (Fin n)) (d : Nat) :
    (esymmOn (F := F) U d).coeff (subsetMono S) =
      if S ⊆ U ∧ S.card = d then 1 else 0 := by
  classical
  unfold esymmOn
  rw [MvPolynomial.coeff_sum]
  by_cases hS : S ⊆ U ∧ S.card = d
  · simp only [hS]
    rw [Finset.sum_eq_single S]
    · rw [prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]; simp
    · intro R _ hRS
      rw [prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
      have hne : subsetMono R ≠ subsetMono S := fun hEq => hRS (subsetMono_injective n hEq)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr hS) hnot
  · simp only [hS, ↓reduceIte]
    refine Finset.sum_eq_zero fun R hR => ?_
    rw [prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
    have hne : subsetMono R ≠ subsetMono S := by
      intro hEq
      have hRS := subsetMono_injective n hEq
      subst hRS
      exact hS (Finset.mem_powersetCard.mp hR)
    simp [hne]

/-- Exact general coefficient lookup for `esymmOn U d`. -/
theorem esymmOn_coeff {n : Nat} {F : Type} [CommSemiring F]
    (U : Finset (Fin n)) (d : Nat) (μ : Fin n →₀ Nat) :
    (esymmOn (F := F) U d).coeff μ =
      if ∃ S ∈ U.powersetCard d, subsetMono S = μ then 1 else 0 := by
  classical
  by_cases h : ∃ S ∈ U.powersetCard d, subsetMono S = μ
  · obtain ⟨S, hS, rfl⟩ := h
    have hex : ∃ S' ∈ U.powersetCard d, subsetMono S' = subsetMono S := ⟨S, hS, rfl⟩
    have hSm := Finset.mem_powersetCard.mp hS
    rw [esymmOn_coeff_subsetMono]
    simp only [hSm, and_self, hex, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    unfold esymmOn
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun R hR => ?_
    rw [prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
    have hne : subsetMono R ≠ μ := fun hEq => h ⟨R, hR, hEq⟩
    simp [hne]

/-- `esymmOn U d` is homogeneous of degree `d`. -/
theorem esymmOn_isHomogeneous {n : Nat} {F : Type} [CommSemiring F]
    (U : Finset (Fin n)) (d : Nat) :
    (esymmOn (F := F) U d).IsHomogeneous d := by
  unfold esymmOn
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS => ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hprod := MvPolynomial.IsHomogeneous.prod S
    (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) F))
    (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X F i
  simpa [hcard] using hprod

/-- Pascal splitting of `esymmOn U (d + 1)` at an element `a ∈ U`:
`esymmOn U (d + 1) = X a * esymmOn (U.erase a) d + esymmOn (U.erase a) (d + 1)`. -/
theorem esymmOn_split {n : Nat} {F : Type} [CommSemiring F]
    {U : Finset (Fin n)} {a : Fin n} (ha : a ∈ U) (d : Nat) :
    esymmOn (F := F) U (d + 1) =
      MvPolynomial.X a * esymmOn (U.erase a) d + esymmOn (U.erase a) (d + 1) := by
  classical
  ext μ
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, esymmOn_coeff, esymmOn_coeff]
  have hmul : (MvPolynomial.X a * esymmOn (F := F) (U.erase a) d).coeff μ =
      if ∃ T ∈ (U.erase a).powersetCard d, subsetMono (insert a T) = μ then 1 else 0 := by
    unfold esymmOn
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    by_cases h : ∃ T ∈ (U.erase a).powersetCard d, subsetMono (insert a T) = μ
    · obtain ⟨T, hT, rfl⟩ := h
      have haT : a ∉ T := fun hmem =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 hmem)).1 rfl
      have hex : ∃ T' ∈ (U.erase a).powersetCard d, subsetMono (insert a T') = subsetMono (insert a T) :=
        ⟨T, hT, rfl⟩
      simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_single T]
      · rw [← Finset.prod_insert haT, prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]; simp
      · intro R hR hRT
        have haR : a ∉ R := fun hmem =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR).1 hmem)).1 rfl
        rw [← Finset.prod_insert haR, prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
        have hne : subsetMono (insert a R) ≠ subsetMono (insert a T) := by
          intro hEq
          have hins := subsetMono_injective n hEq
          have hRT' : R = T := by
            ext x
            have hx := Finset.ext_iff.mp hins x
            by_cases hxa : x = a
            · subst hxa; simp [haR, haT]
            · simpa [Finset.mem_insert, hxa] using hx
          exact hRT hRT'
        simp [hne]
      · intro hnot; exact absurd hT hnot
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun R hR => ?_
      have haR : a ∉ R := fun hmem =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR).1 hmem)).1 rfl
      rw [← Finset.prod_insert haR, prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
      have hne : subsetMono (insert a R) ≠ μ := fun hEq => h ⟨R, hR, hEq⟩
      simp [hne]
  rw [hmul]
  by_cases h1 : ∃ T ∈ (U.erase a).powersetCard d, subsetMono (insert a T) = μ
  · obtain ⟨T, hT, rfl⟩ := h1
    have hTsub := (Finset.mem_powersetCard.mp hT).1
    have hTcard := (Finset.mem_powersetCard.mp hT).2
    have haT : a ∉ T := fun hmem => (Finset.mem_erase.mp (hTsub hmem)).1 rfl
    have hL : ∃ S ∈ U.powersetCard (d + 1), subsetMono S = subsetMono (insert a T) := by
      refine ⟨insert a T, Finset.mem_powersetCard.mpr
        ⟨?_, by rw [Finset.card_insert_of_notMem haT, hTcard]⟩, rfl⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact ha
      · exact Finset.mem_of_mem_erase (hTsub hxT)
    have hR1 : ∃ T' ∈ (U.erase a).powersetCard d, subsetMono (insert a T') = subsetMono (insert a T) :=
      ⟨T, hT, rfl⟩
    have hR2 : ¬ ∃ S ∈ (U.erase a).powersetCard (d + 1), subsetMono S = subsetMono (insert a T) := by
      rintro ⟨S, hS, hEq⟩
      have hST := subsetMono_injective n hEq
      have haS : a ∈ S := hST ▸ Finset.mem_insert_self a T
      exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 haS)).1 rfl
    simp only [hL, hR1, hR2, ↓reduceIte, add_zero]
  · simp only [h1, ↓reduceIte, zero_add]
    by_cases h2 : ∃ S ∈ (U.erase a).powersetCard (d + 1), subsetMono S = μ
    · obtain ⟨S, hS, rfl⟩ := h2
      have hSsub := (Finset.mem_powersetCard.mp hS).1
      have hScard := (Finset.mem_powersetCard.mp hS).2
      have hL : ∃ S' ∈ U.powersetCard (d + 1), subsetMono S' = subsetMono S :=
        ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.erase_subset a U), hScard⟩, rfl⟩
      have hR : ∃ S' ∈ (U.erase a).powersetCard (d + 1), subsetMono S' = subsetMono S := ⟨S, hS, rfl⟩
      simp only [hL, hR, ↓reduceIte]
    · have hL : ¬ ∃ S ∈ U.powersetCard (d + 1), subsetMono S = μ := by
        rintro ⟨S, hS, rfl⟩
        have hSsub := (Finset.mem_powersetCard.mp hS).1
        have hScard := (Finset.mem_powersetCard.mp hS).2
        by_cases haS : a ∈ S
        · apply h1
          refine ⟨S.erase a, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            exact Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hx).1, hSsub (Finset.mem_of_mem_erase hx)⟩
          · rw [Finset.card_erase_of_mem haS, hScard]; omega
          · rw [Finset.insert_erase haS]
        · apply h2
          refine ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩, rfl⟩
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxa => haS (hxa ▸ hx), hSsub hx⟩
      simp only [hL, h2, ↓reduceIte]

/-- Differentiating `esymmOn U d` by a variable `a ∉ U` yields `0`. -/
theorem pderiv_esymmOn_of_notMem {n : Nat} {F : Type} [CommSemiring F]
    {U : Finset (Fin n)} {a : Fin n} (ha : a ∉ U) (d : Nat) :
    MvPolynomial.pderiv a (esymmOn (F := F) U d) = 0 := by
  classical
  unfold esymmOn
  rw [map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [pderiv_finset_prod]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hja : j ≠ a := fun h => ha (h ▸ (Finset.mem_powersetCard.mp hS).1 hj)
  rw [MvPolynomial.pderiv_X_of_ne hja, zero_mul]

/-- Differentiating `esymmOn U (d + 1)` by a variable `a ∈ U` yields `esymmOn (U.erase a) d`. -/
theorem pderiv_esymmOn_of_mem {n : Nat} {F : Type} [CommSemiring F]
    {U : Finset (Fin n)} {a : Fin n} (ha : a ∈ U) (d : Nat) :
    MvPolynomial.pderiv a (esymmOn (F := F) U (d + 1)) = esymmOn (U.erase a) d := by
  rw [esymmOn_split ha d, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
    pderiv_esymmOn_of_notMem (Finset.notMem_erase a U) d,
    pderiv_esymmOn_of_notMem (Finset.notMem_erase a U) (d + 1)]
  simp [smul_eq_mul]

/-- Iterated subset partial derivative of `esymmOn U d`: for `T ⊆ U` with `|T| ≤ d`,
`subsetPDeriv T (esymmOn U d) = esymmOn (U \ T) (d - T.card)`. -/
theorem subsetPDeriv_esymmOn {n : Nat} {F : Type} [CommSemiring F]
    (T U : Finset (Fin n)) (hTU : T ⊆ U) (d : Nat) (hTd : T.card ≤ d) :
    subsetPDeriv T (esymmOn (F := F) U d) = esymmOn (U \ T) (d - T.card) := by
  classical
  induction T using Finset.induction_on generalizing U d with
  | empty => simp
  | insert a S ha ih =>
      have haU : a ∈ U := hTU (Finset.mem_insert_self a S)
      have hSU : S ⊆ U.erase a := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hx), hTU (Finset.mem_insert_of_mem hx)⟩
      have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hcomm : subsetPDeriv (insert a S) (esymmOn (F := F) U (d' + 1)) =
          subsetPDeriv S (MvPolynomial.pderiv a (esymmOn U (d' + 1))) := by
        have haux : ∀ R : Finset (Fin n), ∀ q : MvPolynomial (Fin n) F,
            MvPolynomial.pderiv a (subsetPDeriv R q) = subsetPDeriv R (MvPolynomial.pderiv a q) := by
          intro R
          induction R using Finset.induction_on with
          | empty => intro q; simp
          | insert b R' hb ihR =>
              intro q
              rw [subsetPDeriv_insert hb, subsetPDeriv_insert hb, pderiv_comm, ihR]
        rw [subsetPDeriv_insert ha, haux S]
      rw [hcomm, pderiv_esymmOn_of_mem haU d', ih (U.erase a) hSU d' (by omega)]
      have hsdiff : U.erase a \ S = U \ insert a S := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [hsdiff, hcard]
      congr 1
      omega

/-- **Exact Difference-Derivation Identity on `esymmOn`:**
For any distinct `a, b ∈ U`,
`pderiv a (esymmOn U (d + 2)) - pderiv b (esymmOn U (d + 2)) = (X b - X a) * esymmOn ((U.erase a).erase b) d`. -/
theorem diffPDeriv_esymmOn {n : Nat} {F : Type} [CommRing F]
    {U : Finset (Fin n)} {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (d : Nat) :
    MvPolynomial.pderiv a (esymmOn (F := F) U (d + 2)) -
        MvPolynomial.pderiv b (esymmOn (F := F) U (d + 2)) =
      (MvPolynomial.X b - MvPolynomial.X a) * esymmOn ((U.erase a).erase b) d := by
  have hb' : b ∈ U.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have ha' : a ∈ U.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have herase : (U.erase b).erase a = (U.erase a).erase b := by
    ext x; simp [Finset.mem_erase]; tauto
  rw [pderiv_esymmOn_of_mem ha (d + 1), pderiv_esymmOn_of_mem hb (d + 1),
    esymmOn_split hb' d, esymmOn_split ha' d, herase]
  ring

/-- Iterated difference derivation `∏_{j < k} (∂_{a_j} - ∂_{b_j}) f` along two `k`-tuples of
variables `a, b : Fin k → Fin n`. -/
noncomputable def iterDiffPDeriv {n : Nat} {F : Type} [CommRing F] :
    {k : Nat} → (Fin k → Fin n) → (Fin k → Fin n) →
      MvPolynomial (Fin n) F → MvPolynomial (Fin n) F
  | 0, _, _, f => f
  | _ + 1, a, b, f =>
      let tail := iterDiffPDeriv (fun j => a j.succ) (fun j => b j.succ) f
      MvPolynomial.pderiv (a 0) tail - MvPolynomial.pderiv (b 0) tail

/-- Every `iterDiffPDeriv a b f` lies inside `pdSpaceEq F k f`. -/
theorem iterDiffPDeriv_mem_pdSpaceEq {n : Nat} {F : Type} [Field F] :
    {k : Nat} → (a b : Fin k → Fin n) → (f : MvPolynomial (Fin n) F) →
      iterDiffPDeriv a b f ∈ pdSpaceEq F k f
  | 0, _, _, f => self_mem_pdSpaceEq_zero f
  | _ + 1, a, b, f =>
      diffPDeriv_mem_pdSpaceEq_succ (a 0) (b 0)
        (iterDiffPDeriv_mem_pdSpaceEq (fun j => a j.succ) (fun j => b j.succ) f)

/-- Helper: if `x` does not occur among `a j` or `b j`, then `pderiv x` annihilates
`∏ j, (X (b j) - X (a j))`. -/
private theorem pderiv_prod_sub_eq_zero {n k : Nat} {F : Type} [CommRing F]
    (x : Fin n) (a b : Fin k → Fin n)
    (ha : ∀ j : Fin k, a j ≠ x) (hb : ∀ j : Fin k, b j ≠ x) :
    MvPolynomial.pderiv x (∏ j : Fin k, (MvPolynomial.X (b j) - MvPolynomial.X (a j) :
      MvPolynomial (Fin n) F)) = 0 := by
  classical
  rw [pderiv_finset_prod]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sub, MvPolynomial.pderiv_X_of_ne (hb j), MvPolynomial.pderiv_X_of_ne (ha j),
    sub_self, zero_mul]

/-- **Exact Iterated Difference-Derivation Formula on `esymmOn`:**
For any `k` pairwise disjoint pairs `(a_j, b_j)` inside `U` (`2 * k ≤ d`),
`iterDiffPDeriv a b (esymmOn U d) = (∏ j : Fin k, (X (b j) - X (a j))) * esymmOn (U \ (img a ∪ img b)) (d - 2 * k)`. -/
theorem iterDiffPDeriv_esymmOn {n : Nat} {F : Type} [CommRing F] :
    {k : Nat} → (a b : Fin k → Fin n) →
      Function.Injective a → Function.Injective b →
      (∀ i j : Fin k, a i ≠ b j) →
      (U : Finset (Fin n)) →
      (∀ j : Fin k, a j ∈ U) → (∀ j : Fin k, b j ∈ U) →
      (d : Nat) → 2 * k ≤ d →
      iterDiffPDeriv a b (esymmOn (F := F) U d) =
        (∏ j : Fin k, (MvPolynomial.X (b j) - MvPolynomial.X (a j))) *
          esymmOn (U \ (Finset.univ.image a ∪ Finset.univ.image b)) (d - 2 * k)
  | 0, _, _, _, _, _, U, _, _, d, _ => by
      simp only [iterDiffPDeriv, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Finset.image_empty, Finset.union_empty, Finset.sdiff_empty, Nat.mul_zero, Nat.sub_zero]
  | k + 1, a, b, ha_inj, hb_inj, hab, U, haU, hbU, d, h2k => by
      let a' : Fin k → Fin n := fun j => a j.succ
      let b' : Fin k → Fin n := fun j => b j.succ
      have ha'_inj : Function.Injective a' := fun i j h => Fin.succ_injective _ (ha_inj h)
      have hb'_inj : Function.Injective b' := fun i j h => Fin.succ_injective _ (hb_inj h)
      have hab' : ∀ i j : Fin k, a' i ≠ b' j := fun i j => hab i.succ j.succ
      have ha'U : ∀ j : Fin k, a' j ∈ U := fun j => haU j.succ
      have hb'U : ∀ j : Fin k, b' j ∈ U := fun j => hbU j.succ
      have ih := iterDiffPDeriv_esymmOn (F := F) a' b' ha'_inj hb'_inj hab' U ha'U hb'U d (by omega)
      change MvPolynomial.pderiv (a 0) (iterDiffPDeriv a' b' (esymmOn U d)) -
          MvPolynomial.pderiv (b 0) (iterDiffPDeriv a' b' (esymmOn U d)) = _
      rw [ih]
      set P : MvPolynomial (Fin n) F := ∏ j : Fin k, (MvPolynomial.X (b' j) - MvPolynomial.X (a' j))
      set U' : Finset (Fin n) := U \ (Finset.univ.image a' ∪ Finset.univ.image b')
      have hPa : MvPolynomial.pderiv (a 0) P = 0 :=
        pderiv_prod_sub_eq_zero (a 0) a' b'
          (fun j h => Fin.succ_ne_zero j (ha_inj h))
          (fun j h => (hab 0 j.succ) h.symm)
      have hPb : MvPolynomial.pderiv (b 0) P = 0 :=
        pderiv_prod_sub_eq_zero (b 0) a' b'
          (fun j h => hab j.succ 0 h)
          (fun j h => Fin.succ_ne_zero j (hb_inj h))
      have ha0U' : a 0 ∈ U' := by
        simp only [U', Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, not_or, not_exists]
        exact ⟨haU 0, fun j h => Fin.succ_ne_zero j (ha_inj h),
          fun j h => (hab 0 j.succ) h.symm⟩
      have hb0U' : b 0 ∈ U' := by
        simp only [U', Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, not_or, not_exists]
        exact ⟨hbU 0, fun j h => hab j.succ 0 h,
          fun j h => Fin.succ_ne_zero j (hb_inj h)⟩
      have hsub_eq : d - 2 * k = (d - 2 * (k + 1)) + 2 := by omega
      rw [Derivation.leibniz, Derivation.leibniz, hPa, hPb]
      simp only [smul_eq_mul, mul_zero, add_zero]
      rw [← mul_sub, hsub_eq, diffPDeriv_esymmOn ha0U' hb0U' (hab 0 0) (d - 2 * (k + 1))]
      have hU_eq : (U'.erase (a 0)).erase (b 0) =
          U \ (Finset.univ.image a ∪ Finset.univ.image b) := by
        ext x
        simp only [U', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxb, hxa, hxU, hnot⟩
          refine ⟨hxU, ?_⟩
          rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact hxa rfl
            · exact hnot (Or.inl ⟨j', rfl⟩)
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact hxb rfl
            · exact hnot (Or.inr ⟨j', rfl⟩)
        · rintro ⟨hxU, hnot⟩
          refine ⟨fun h => hnot (Or.inr ⟨0, h.symm⟩), fun h => hnot (Or.inl ⟨0, h.symm⟩), hxU, ?_⟩
          rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · exact hnot (Or.inl ⟨j.succ, rfl⟩)
          · exact hnot (Or.inr ⟨j.succ, rfl⟩)
      rw [hU_eq, Fin.prod_univ_succ]
      change P * ((MvPolynomial.X (b 0) - MvPolynomial.X (a 0)) * _) =
        (MvPolynomial.X (b 0) - MvPolynomial.X (a 0)) * P * _
      ring

/-! ## Section 2: Ballot Subsets, Reflection Principle, & Characteristic-Free `ESym` Bound -/

/-- Helper: partitioning a `Finset` by a decidable predicate preserves cardinality. -/
private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : (s.filter p) ∪ (s.filter fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- A subset `B ⊆ Fin m` is **ballot-valid** if in every prefix `{0, ..., t}`, the number of
elements of `B` is at most the number of elements outside `B`: `2 * |B ∩ {≤ t}| ≤ t + 1`. -/
def isBallotSubset (m : Nat) (B : Finset (Fin m)) : Prop :=
  ∀ t : Fin m, 2 * (B.filter fun x => x ≤ t).card ≤ t.val + 1

instance (m : Nat) : DecidablePred (isBallotSubset m) :=
  fun _ => Fintype.decidableForallFintype

/-- The collection of all ballot-valid `k`-subsets of `Fin m`. -/
def ballotSubsets (m k : Nat) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard k).filter (isBallotSubset m)

/-- The collection of all non-ballot `k`-subsets of `Fin m`. -/
def nonBallotSubsets (m k : Nat) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard k).filter fun B => ¬ isBallotSubset m B

/-- Helper: count of elements in `B` up to `t` plus count of elements outside `B` up to `t`
equals `t.val + 1`. -/
private theorem card_filter_le_add_compl {m : Nat} (B : Finset (Fin m)) (t : Fin m) :
    (B.filter fun x => x ≤ t).card + ((Finset.univ \ B).filter fun x => x ≤ t).card =
      t.val + 1 := by
  have hunion : (B.filter fun x => x ≤ t) ∪ ((Finset.univ \ B).filter fun x => x ≤ t) =
      Finset.univ.filter fun x : Fin m => x ≤ t := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (B.filter fun x => x ≤ t) ((Finset.univ \ B).filter fun x => x ≤ t) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2 (Finset.mem_filter.mp hx₁).1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have heq : (Finset.univ.filter fun x : Fin m => x ≤ t) = Finset.Iic t := by ext x; simp
  rw [heq, Fin.card_Iic]

/-- Reflect a subset `B ⊆ Fin m` on the prefix `{0, ..., t₀}`: flip membership for `x ≤ t₀` and
preserve membership for `t₀ < x`. -/
private def reflectPrefix {m : Nat} (t₀ : Fin m) (B : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m => if x ≤ t₀ then x ∉ B else x ∈ B

private theorem reflectPrefix_involutive {m : Nat} (t₀ : Fin m) (B : Finset (Fin m)) :
    reflectPrefix t₀ (reflectPrefix t₀ B) = B := by
  ext x
  simp only [reflectPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

private theorem card_reflectPrefix_filter_le {m : Nat} (t₀ : Fin m) (B : Finset (Fin m))
    {t : Fin m} (ht : t ≤ t₀) :
    ((reflectPrefix t₀ B).filter fun x => x ≤ t).card =
      (t.val + 1) - (B.filter fun x => x ≤ t).card := by
  have heq : ((reflectPrefix t₀ B).filter fun x => x ≤ t) =
      ((Finset.univ \ B).filter fun x => x ≤ t) := by
    ext x
    simp only [reflectPrefix, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
    constructor
    · rintro ⟨hif, hxt⟩
      have hxt₀ : x ≤ t₀ := hxt.trans ht
      simp only [hxt₀, ↓reduceIte] at hif
      exact ⟨hif, hxt⟩
    · rintro ⟨hxB, hxt⟩
      have hxt₀ : x ≤ t₀ := hxt.trans ht
      simp only [hxt₀, ↓reduceIte]
      exact ⟨hxB, hxt⟩
  rw [heq]
  have hsum := card_filter_le_add_compl B t
  omega

private theorem card_reflectPrefix_of_excess_one {m : Nat} (t₀ : Fin m) (B : Finset (Fin m))
    (hex : 2 * (B.filter fun x => x ≤ t₀).card = t₀.val + 2) :
    (reflectPrefix t₀ B).card + 1 = B.card := by
  have hsplit_ref := (card_filter_add_not (reflectPrefix t₀ B) (fun x => x ≤ t₀)).symm
  have hsplit_B := (card_filter_add_not B (fun x => x ≤ t₀)).symm
  have htail : ((reflectPrefix t₀ B).filter fun x => ¬ x ≤ t₀) =
      (B.filter fun x => ¬ x ≤ t₀) := by
    ext x
    simp only [reflectPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hif, hnot⟩
      simp only [hnot, ↓reduceIte] at hif
      exact ⟨hif, hnot⟩
    · rintro ⟨hxB, hnot⟩
      exact ⟨by simp only [hnot, ↓reduceIte]; exact hxB, hnot⟩
  have hhead := card_reflectPrefix_filter_le t₀ B le_rfl
  rw [htail] at hsplit_ref
  omega

private theorem card_reflectPrefix_of_deficit_one {m : Nat} (t₀ : Fin m) (C : Finset (Fin m))
    (hdef : 2 * (C.filter fun x => x ≤ t₀).card = t₀.val) :
    (reflectPrefix t₀ C).card = C.card + 1 := by
  have hsplit_ref := (card_filter_add_not (reflectPrefix t₀ C) (fun x => x ≤ t₀)).symm
  have hsplit_C := (card_filter_add_not C (fun x => x ≤ t₀)).symm
  have htail : ((reflectPrefix t₀ C).filter fun x => ¬ x ≤ t₀) =
      (C.filter fun x => ¬ x ≤ t₀) := by
    ext x
    simp only [reflectPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hif, hnot⟩
      simp only [hnot, ↓reduceIte] at hif
      exact ⟨hif, hnot⟩
    · rintro ⟨hxC, hnot⟩
      exact ⟨by simp only [hnot, ↓reduceIte]; exact hxC, hnot⟩
  have hhead := card_reflectPrefix_filter_le t₀ C le_rfl
  rw [htail] at hsplit_ref
  omega

private theorem card_filter_le_succ {m : Nat} (B : Finset (Fin m)) (t : Nat) (ht1 : t + 1 < m) :
    (B.filter fun x : Fin m => x ≤ ⟨t + 1, ht1⟩).card ≤
      (B.filter fun x : Fin m => x ≤ ⟨t, by omega⟩).card + 1 := by
  have hsub : (B.filter fun x : Fin m => x ≤ ⟨t + 1, ht1⟩) ⊆
      insert (⟨t + 1, ht1⟩ : Fin m) (B.filter fun x : Fin m => x ≤ ⟨t, by omega⟩) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [Finset.mem_insert, Finset.mem_filter]
    by_cases hxeq : x.val = t + 1
    · left; exact Fin.ext hxeq
    · right
      refine ⟨hx.1, ?_⟩
      change x.val ≤ t
      have hle : x.val ≤ t + 1 := hx.2
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private theorem card_filter_le_mono {m : Nat} (B : Finset (Fin m)) (t : Nat) (ht1 : t + 1 < m) :
    (B.filter fun x : Fin m => x ≤ ⟨t, by omega⟩).card ≤
      (B.filter fun x : Fin m => x ≤ ⟨t + 1, ht1⟩).card := by
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, le_trans hx.2 (by change t ≤ t + 1; omega)⟩

/-- **Bertrand Ballot Reflection Principle (`card_nonBallotSubsets`):**
For `1 ≤ k` and `2 * k ≤ m`, the number of non-ballot `k`-subsets of `Fin m` equals
`Nat.choose m (k - 1)`. -/
theorem card_nonBallotSubsets {m k : Nat} (hk : 1 ≤ k) (hm : 2 * k ≤ m) :
    (nonBallotSubsets m k).card = Nat.choose m (k - 1) := by
  classical
  let badIdx (B : Finset (Fin m)) : Finset (Fin m) :=
    Finset.univ.filter fun t : Fin m => t.val + 1 < 2 * (B.filter fun x => x ≤ t).card
  let defIdx (C : Finset (Fin m)) : Finset (Fin m) :=
    Finset.univ.filter fun t : Fin m => 2 * (C.filter fun x => x ≤ t).card < t.val + 1
  have hbad_ne : ∀ B ∈ nonBallotSubsets m k, (badIdx B).Nonempty := by
    intro B hB
    have hnot : ¬ isBallotSubset m B := (Finset.mem_filter.mp hB).2
    unfold isBallotSubset at hnot
    push Not at hnot
    obtain ⟨t, ht⟩ := hnot
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  have hdef_ne : ∀ C ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1), (defIdx C).Nonempty := by
    intro C hC
    have hCcard : C.card = k - 1 := (Finset.mem_powersetCard.mp hC).2
    let last : Fin m := ⟨m - 1, by omega⟩
    refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ last, ?_⟩⟩
    have hfilt : (C.filter fun x => x ≤ last) = C := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _; change x.val ≤ m - 1; omega
    rw [hfilt, hCcard]
    change 2 * (k - 1) < (m - 1) + 1
    omega
  let f : (B : Finset (Fin m)) → B ∈ nonBallotSubsets m k → Finset (Fin m) :=
    fun B hB => reflectPrefix ((badIdx B).min' (hbad_ne B hB)) B
  let g : (C : Finset (Fin m)) → C ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1) →
      Finset (Fin m) :=
    fun C hC => reflectPrefix ((defIdx C).min' (hdef_ne C hC)) C
  have hbad_exact : ∀ B (hB : B ∈ nonBallotSubsets m k),
      2 * (B.filter fun x => x ≤ (badIdx B).min' (hbad_ne B hB)).card =
        ((badIdx B).min' (hbad_ne B hB)).val + 2 := by
    intro B hB
    set t₀ := (badIdx B).min' (hbad_ne B hB)
    have ht₀_mem : t₀ ∈ badIdx B := Finset.min'_mem (badIdx B) (hbad_ne B hB)
    have ht₀_gt : t₀.val + 1 < 2 * (B.filter fun x => x ≤ t₀).card :=
      (Finset.mem_filter.mp ht₀_mem).2
    rcases Nat.eq_zero_or_pos t₀.val with h0 | hpos
    · have hsum := card_filter_le_add_compl B t₀
      omega
    · let tprev : Fin m := ⟨t₀.val - 1, by omega⟩
      have hlt : tprev < t₀ := by change t₀.val - 1 < t₀.val; omega
      have hnotmem : tprev ∉ badIdx B := fun hmem =>
        not_le_of_gt hlt (Finset.min'_le _ _ hmem)
      simp only [badIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
      have hstep := card_filter_le_succ B (t₀.val - 1) (by omega)
      have heq_t₀ : (⟨t₀.val - 1 + 1, by omega⟩ : Fin m) = t₀ := Fin.ext (by dsimp; omega)
      rw [heq_t₀] at hstep
      change (B.filter fun x => x ≤ t₀).card ≤ (B.filter fun x => x ≤ tprev).card + 1 at hstep
      change 2 * (B.filter fun x => x ≤ tprev).card ≤ t₀.val - 1 + 1 at hnotmem
      omega
  have hdef_exact : ∀ C (hC : C ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1)),
      2 * (C.filter fun x => x ≤ (defIdx C).min' (hdef_ne C hC)).card =
        ((defIdx C).min' (hdef_ne C hC)).val := by
    intro C hC
    set t₁ := (defIdx C).min' (hdef_ne C hC)
    have ht₁_mem : t₁ ∈ defIdx C := Finset.min'_mem (defIdx C) (hdef_ne C hC)
    have ht₁_lt : 2 * (C.filter fun x => x ≤ t₁).card < t₁.val + 1 :=
      (Finset.mem_filter.mp ht₁_mem).2
    rcases Nat.eq_zero_or_pos t₁.val with h0 | hpos
    · omega
    · let tprev : Fin m := ⟨t₁.val - 1, by omega⟩
      have hlt : tprev < t₁ := by change t₁.val - 1 < t₁.val; omega
      have hnotmem : tprev ∉ defIdx C := fun hmem =>
        not_le_of_gt hlt (Finset.min'_le _ _ hmem)
      simp only [defIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
      have hmono := card_filter_le_mono C (t₁.val - 1) (by omega)
      have heq_t₁ : (⟨t₁.val - 1 + 1, by omega⟩ : Fin m) = t₁ := Fin.ext (by dsimp; omega)
      rw [heq_t₁] at hmono
      change (C.filter fun x => x ≤ tprev).card ≤ (C.filter fun x => x ≤ t₁).card at hmono
      change t₁.val - 1 + 1 ≤ 2 * (C.filter fun x => x ≤ tprev).card at hnotmem
      omega
  have hf_mem : ∀ B (hB : B ∈ nonBallotSubsets m k),
      f B hB ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1) := by
    intro B hB
    have hBcard : B.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    have hcard := card_reflectPrefix_of_excess_one _ B (hbad_exact B hB)
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only [f]; omega⟩
  have hg_mem : ∀ C (hC : C ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1)),
      g C hC ∈ nonBallotSubsets m k := by
    intro C hC
    have hCcard : C.card = k - 1 := (Finset.mem_powersetCard.mp hC).2
    have hdef := hdef_exact C hC
    have hcard := card_reflectPrefix_of_deficit_one _ C hdef
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only [g]; omega⟩, ?_⟩
    intro hbal
    set t₁ := (defIdx C).min' (hdef_ne C hC)
    have h1 : 2 * ((reflectPrefix t₁ C).filter fun x => x ≤ t₁).card ≤ t₁.val + 1 := hbal t₁
    have h2 := card_reflectPrefix_filter_le t₁ C le_rfl
    omega
  have hfg_min : ∀ B (hB : B ∈ nonBallotSubsets m k),
      (defIdx (f B hB)).min' (hdef_ne _ (hf_mem B hB)) = (badIdx B).min' (hbad_ne B hB) := by
    intro B hB
    set t₀ := (badIdx B).min' (hbad_ne B hB)
    have hex : 2 * (B.filter fun x => x ≤ t₀).card = t₀.val + 2 := hbad_exact B hB
    apply le_antisymm
    · refine Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ?_⟩)
      have h2 := card_reflectPrefix_filter_le t₀ B le_rfl
      change 2 * ((reflectPrefix t₀ B).filter fun x => x ≤ t₀).card < t₀.val + 1
      omega
    · refine Finset.le_min' _ _ _ fun t ht => ?_
      by_contra hnotle
      have hlt : t < t₀ := lt_of_not_ge hnotle
      have ht_notbad : t ∉ badIdx B := fun hmem =>
        not_le_of_gt hlt (Finset.min'_le _ _ hmem)
      simp only [badIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht_notbad
      have ht_def : 2 * ((reflectPrefix t₀ B).filter fun x => x ≤ t).card < t.val + 1 :=
        (Finset.mem_filter.mp ht).2
      have h2 := card_reflectPrefix_filter_le t₀ B (le_of_lt hlt)
      omega
  have hgf_min : ∀ C (hC : C ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1)),
      (badIdx (g C hC)).min' (hbad_ne _ (hg_mem C hC)) = (defIdx C).min' (hdef_ne C hC) := by
    intro C hC
    set t₁ := (defIdx C).min' (hdef_ne C hC)
    have hdef : 2 * (C.filter fun x => x ≤ t₁).card = t₁.val := hdef_exact C hC
    apply le_antisymm
    · refine Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ?_⟩)
      have h2 := card_reflectPrefix_filter_le t₁ C le_rfl
      change t₁.val + 1 < 2 * ((reflectPrefix t₁ C).filter fun x => x ≤ t₁).card
      omega
    · refine Finset.le_min' _ _ _ fun t ht => ?_
      by_contra hnotle
      have hlt : t < t₁ := lt_of_not_ge hnotle
      have ht_notdef : t ∉ defIdx C := fun hmem =>
        not_le_of_gt hlt (Finset.min'_le _ _ hmem)
      simp only [defIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht_notdef
      have ht_bad : t.val + 1 < 2 * ((reflectPrefix t₁ C).filter fun x => x ≤ t).card :=
        (Finset.mem_filter.mp ht).2
      have h2 := card_reflectPrefix_filter_le t₁ C (le_of_lt hlt)
      omega
  have hg_congr : ∀ C₁ C₂ h₁ h₂, C₁ = C₂ → g C₁ h₁ = g C₂ h₂ := by
    rintro C _ _ _ rfl; rfl
  have hcard_eq : (nonBallotSubsets m k).card =
      ((Finset.univ : Finset (Fin m)).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun B hB => f B hB) (fun B hB => hf_mem B hB) ?_ ?_
    · intro B₁ hB₁ B₂ hB₂ hEq
      have h1 : g (f B₁ hB₁) (hf_mem B₁ hB₁) = B₁ := by
        simp only [g, hfg_min B₁ hB₁, f]
        exact reflectPrefix_involutive _ B₁
      have h2 : g (f B₂ hB₂) (hf_mem B₂ hB₂) = B₂ := by
        simp only [g, hfg_min B₂ hB₂, f]
        exact reflectPrefix_involutive _ B₂
      exact h1.symm.trans ((hg_congr _ _ (hf_mem B₁ hB₁) (hf_mem B₂ hB₂) hEq).trans h2)
    · intro C hC
      refine ⟨g C hC, hg_mem C hC, ?_⟩
      simp only [f, hgf_min C hC, g]
      exact reflectPrefix_involutive _ C
  rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Exact Cardinality of Ballot Subsets (`card_ballotSubsets`):**
For `1 ≤ k` and `2 * k ≤ m`,
`(ballotSubsets m k).card = Nat.choose m k - Nat.choose m (k - 1)`. -/
theorem card_ballotSubsets {m k : Nat} (hk : 1 ≤ k) (hm : 2 * k ≤ m) :
    (ballotSubsets m k).card = Nat.choose m k - Nat.choose m (k - 1) := by
  have hpart := card_filter_add_not
    ((Finset.univ : Finset (Fin m)).powersetCard k) (isBallotSubset m)
  change (ballotSubsets m k).card + (nonBallotSubsets m k).card =
    ((Finset.univ : Finset (Fin m)).powersetCard k).card at hpart
  rw [card_nonBallotSubsets hk hm, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hpart
  omega

/-- For any ballot-valid `k`-subset `B ⊆ Fin m`, the `j`-th smallest element `a_j` of `Fin m \ B`
is strictly smaller than the `j`-th smallest element `b_j` of `B`. -/
private theorem ballot_partner_lt {m k : Nat} (hm : 2 * k ≤ m)
    {B : Finset (Fin m)} (hB : B ∈ ballotSubsets m k) :
    let hBcard : B.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    let hCcard : (Finset.univ \ B).card = m - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hBcard]
    ∀ j : Fin k,
      (Finset.univ \ B).orderEmbOfFin hCcard ⟨j.val, by omega⟩ < B.orderEmbOfFin hBcard j := by
  intro hBcard hCcard j
  set b := B.orderEmbOfFin hBcard
  set c := (Finset.univ \ B).orderEmbOfFin hCcard
  have hbal : isBallotSubset m B := (Finset.mem_filter.mp hB).2
  have hb_cnt : (B.filter fun x => x ≤ b j).card = j.val + 1 := by
    have himg : (B.filter fun x => x ≤ b j) =
        (Finset.univ.filter fun i : Fin k => i ≤ j).image b := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxB, hxb⟩
        have hmem_range : x ∈ Set.range b := by
          rw [Finset.range_orderEmbOfFin]; exact hxB
        obtain ⟨i, rfl⟩ := hmem_range
        exact ⟨i, b.le_iff_le.mp hxb, rfl⟩
      · rintro ⟨i, hij, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem B hBcard i, b.monotone hij⟩
    rw [himg, Finset.card_image_of_injective _ b.injective]
    have heq : (Finset.univ.filter fun i : Fin k => i ≤ j) = Finset.Iic j := by ext i; simp
    rw [heq, Fin.card_Iic]
  have hsum := card_filter_le_add_compl B (b j)
  have hbal_j := hbal (b j)
  have hcompl_ge : j.val + 1 ≤ ((Finset.univ \ B).filter fun x => x ≤ b j).card := by omega
  by_contra hnotlt
  have hle : b j ≤ c ⟨j.val, by omega⟩ := le_of_not_gt hnotlt
  have hsub : ((Finset.univ \ B).filter fun x => x ≤ b j) ⊆
      (Finset.univ.filter fun i : Fin (m - k) => i.val < j.val).image c := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hmem_range : x ∈ Set.range c := by
      rw [Finset.range_orderEmbOfFin]; exact hx.1
    obtain ⟨i, rfl⟩ := hmem_range
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
    have hlt_c : c i < c ⟨j.val, by omega⟩ := by
      refine lt_of_le_of_ne (hx.2.trans hle) ?_
      intro hEq
      have hbj_eq : b j = c i := le_antisymm (hEq ▸ hle) hx.2
      have hbj_mem : b j ∈ B := Finset.orderEmbOfFin_mem B hBcard j
      have hci_not : c i ∉ B := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ hCcard i)).2
      exact hci_not (hbj_eq ▸ hbj_mem)
    exact c.lt_iff_lt.mp hlt_c
  have hcard_le := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlt_card : (Finset.univ.filter fun i : Fin (m - k) => i.val < j.val).card ≤ j.val := by
    have hinj : (Finset.univ.filter fun i : Fin (m - k) => i.val < j.val).image Fin.val ⊆
        Finset.range j.val := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have h1 := Finset.card_le_card hinj
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
    exact h1
  omega

private theorem prod_sub_X_eq_sum_bool {n k : Nat} {F : Type} [CommRing F]
    (a b : Fin k → Fin n) :
    (∏ j : Fin k, (MvPolynomial.X (b j) - MvPolynomial.X (a j) : MvPolynomial (Fin n) F)) =
      ∑ σ : Fin k → Bool,
        (∏ j : Fin k, if σ j then (1 : F) else -1) •
          ∏ j : Fin k, MvPolynomial.X (if σ j then b j else a j) := by
  classical
  have hstep : ∀ (j : Fin k),
      (MvPolynomial.X (b j) - MvPolynomial.X (a j) : MvPolynomial (Fin n) F) =
        ∑ s : Bool, (if s then (1 : F) else -1) • MvPolynomial.X (if s then b j else a j) := by
    intro j
    rw [Fintype.sum_bool]
    simp [sub_eq_add_neg]
  conv_lhs =>
    arg 2; ext j; rw [hstep j]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_smul]

private theorem boolChoice_injective {n k : Nat} {a b : Fin k → Fin n}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j : Fin k, a i ≠ b j) (σ : Fin k → Bool) :
    Function.Injective (fun j : Fin k => if σ j then b j else a j) := by
  intro i j h
  cases hi : σ i <;> cases hj : σ j <;> simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at h
  · exact ha h
  · exact absurd h (hab i j)
  · exact absurd h.symm (hab j i)
  · exact hb h

/-- **Universal Characteristic-Free `ESym` Partial-Derivative Dimension Lower Bound
(`esym_pdDimEq_ge_charFree`):**
Over **every** field `[Field F]` of **any** characteristic, for all `1 ≤ k` and `2 * k ≤ d ≤ n`:
`Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
  pdDimEq F k (MvPolynomial.esymm (Fin n) F d)`. -/
theorem esym_pdDimEq_ge_charFree (F : Type) [Field F] {n d k : Nat}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ d) (hdn : d ≤ n) :
    Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
      pdDimEq F k (MvPolynomial.esymm (Fin n) F d) := by
  classical
  set m : Nat := n - (d - 2 * k) with hm_def
  have h2km : 2 * k ≤ m := by omega
  have hmn : m ≤ n := by omega
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let E : Finset (Fin n) := Finset.univ.filter fun x : Fin n => m ≤ x.val
  have hE_card : E.card = d - 2 * k := by
    have hcomp : E = Finset.univ \ (Finset.univ.map emb) := by
      ext x
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      constructor
      · intro hge
        rintro ⟨y, hy⟩
        have hval := congrArg Fin.val hy
        dsimp at hval
        omega
      · intro hnot
        by_contra hlt
        push Not at hlt
        exact hnot ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hBcard : ∀ B : ↥(ballotSubsets m k), B.1.card = k :=
    fun B => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp B.2).1).2
  have hCcard : ∀ B : ↥(ballotSubsets m k), (Finset.univ \ B.1).card = m - k := fun B => by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hBcard B]
  let bOf (B : ↥(ballotSubsets m k)) : Fin k → Fin n := fun j =>
    emb (B.1.orderEmbOfFin (hBcard B) j)
  let aOf (B : ↥(ballotSubsets m k)) : Fin k → Fin n := fun j =>
    emb ((Finset.univ \ B.1).orderEmbOfFin (hCcard B) ⟨j.val, by have := j.isLt; omega⟩)
  let g (B : ↥(ballotSubsets m k)) : MvPolynomial (Fin n) F :=
    iterDiffPDeriv (aOf B) (bOf B) (MvPolynomial.esymm (Fin n) F d)
  let weight (B : ↥(ballotSubsets m k)) : Nat := ∑ x ∈ B.1, x.val
  let witness (B : ↥(ballotSubsets m k)) : Fin n →₀ Nat := subsetMono (B.1.map emb ∪ E)
  have ha_lt_b : ∀ (B : ↥(ballotSubsets m k)) (j : Fin k), (aOf B j).val < (bOf B j).val :=
    fun B j => ballot_partner_lt h2km B.2 j
  have ha_inj : ∀ B, Function.Injective (aOf B) := by
    intro B i j h
    have h1 := emb.injective h
    have h2 := ((Finset.univ \ B.1).orderEmbOfFin (hCcard B)).injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hb_inj : ∀ B, Function.Injective (bOf B) := by
    intro B i j h
    exact (B.1.orderEmbOfFin (hBcard B)).injective (emb.injective h)
  have hab : ∀ B (i j : Fin k), aOf B i ≠ bOf B j := by
    intro B i j h
    have hi : i.val < m - k := by have := i.isLt; omega
    have h1 := emb.injective h
    have hm1 := Finset.orderEmbOfFin_mem (Finset.univ \ B.1) (hCcard B) ⟨i.val, hi⟩
    have hm2 := Finset.orderEmbOfFin_mem B.1 (hBcard B) j
    exact (Finset.mem_sdiff.mp hm1).2 (h1 ▸ hm2)
  have hg_eq : ∀ B, g B =
      (∏ j : Fin k, (MvPolynomial.X (bOf B j) - MvPolynomial.X (aOf B j))) *
        esymmOn (Finset.univ \ (Finset.univ.image (aOf B) ∪ Finset.univ.image (bOf B)))
          (d - 2 * k) := by
    intro B
    dsimp only [g]
    rw [← esymmOn_univ]
    exact iterDiffPDeriv_esymmOn (aOf B) (bOf B) (ha_inj B) (hb_inj B) (hab B)
      Finset.univ (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) d h2k
  have hb_img : ∀ B, Finset.univ.image (bOf B) = B.1.map emb := by
    intro B
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, bOf]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, Finset.orderEmbOfFin_mem B.1 (hBcard B) j, rfl⟩
    · rintro ⟨y, hyB, rfl⟩
      have hmem : y ∈ Set.range (B.1.orderEmbOfFin (hBcard B)) := by
        rw [Finset.range_orderEmbOfFin]; exact hyB
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, rfl⟩
  have ha_val_lt : ∀ B (j : Fin k), (aOf B j).val < m := fun B j =>
    ((Finset.univ \ B.1).orderEmbOfFin (hCcard B) ⟨j.val, by have := j.isLt; omega⟩).isLt
  have hb_val_lt : ∀ B (j : Fin k), (bOf B j).val < m := fun B j =>
    (B.1.orderEmbOfFin (hBcard B) j).isLt
  have hE_disj_img : ∀ B, Disjoint E (Finset.univ.image (aOf B) ∪ Finset.univ.image (bOf B)) := by
    intro B
    rw [Finset.disjoint_left]
    intro x hxE hxU
    have hxge : m ≤ x.val := (Finset.mem_filter.mp hxE).2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hxU
    rcases hxU with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hlt := ha_val_lt B j; omega
    · have hlt := hb_val_lt B j; omega
  have hcoeff_formula : ∀ A B : ↥(ballotSubsets m k),
      (g B).coeff (witness A) =
        ∑ σ : Fin k → Bool,
          if (Finset.univ.image (fun j : Fin k => if σ j then bOf B j else aOf B j)) = A.1.map emb
          then ∏ j : Fin k, if σ j then (1 : F) else -1
          else 0 := by
    intro A B
    rw [hg_eq B, prod_sub_X_eq_sum_bool, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    set U_B := Finset.univ \ (Finset.univ.image (aOf B) ∪ Finset.univ.image (bOf B))
    set choice : Fin k → Fin n := fun j => if σ j then bOf B j else aOf B j
    set C_σ : Finset (Fin n) := Finset.univ.image choice
    have hch_inj := boolChoice_injective (ha_inj B) (hb_inj B) (hab B) σ
    have hprod_eq : (∏ j : Fin k, (MvPolynomial.X (choice j) : MvPolynomial (Fin n) F)) =
        ∏ x ∈ C_σ, MvPolynomial.X x := by
      rw [Finset.prod_image (fun i _ j _ h => hch_inj h)]
    rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, hprod_eq]
    unfold esymmOn
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hC_sub_m : ∀ x ∈ C_σ, x.val < m := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [choice]
      split_ifs
      · exact hb_val_lt B j
      · exact ha_val_lt B j
    have hE_mem_U : E ∈ U_B.powersetCard (d - 2 * k) := by
      refine Finset.mem_powersetCard.mpr ⟨?_, hE_card⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp (hE_disj_img B) hx⟩
    have hterm : ∀ D ∈ U_B.powersetCard (d - 2 * k),
        ((∏ x ∈ C_σ, MvPolynomial.X x) * (∏ x ∈ D, MvPolynomial.X x : MvPolynomial (Fin n) F)).coeff
            (witness A) =
          if C_σ = A.1.map emb ∧ D = E then 1 else 0 := by
      intro D hD
      have hdisj_CD : Disjoint C_σ D := by
        rw [Finset.disjoint_left]
        intro x hxC hxD
        have hxU := (Finset.mem_powersetCard.mp hD).1 hxD
        have hnot := (Finset.mem_sdiff.mp hxU).2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC
        dsimp only [choice] at hnot
        split_ifs at hnot
        · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
        · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      rw [← Finset.prod_union hdisj_CD, prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
      have hiff : subsetMono (C_σ ∪ D) = witness A ↔ C_σ = A.1.map emb ∧ D = E := by
        constructor
        · intro hEq
          have hset : C_σ ∪ D = A.1.map emb ∪ E := subsetMono_injective n hEq
          have hEsubD : E ⊆ D := by
            intro x hxE
            have hxU : x ∈ C_σ ∪ D := hset ▸ Finset.mem_union_right _ hxE
            rcases Finset.mem_union.mp hxU with hxC | hxD
            · exfalso
              have h1 := hC_sub_m x hxC
              have h2 : m ≤ x.val := (Finset.mem_filter.mp hxE).2
              omega
            · exact hxD
          have hDE : D = E :=
            (Finset.eq_of_subset_of_card_le hEsubD (by
              rw [hE_card, (Finset.mem_powersetCard.mp hD).2])).symm
          have hdisj_AE : Disjoint (A.1.map emb) E := by
            rw [Finset.disjoint_left]
            intro x hxA hxE
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxA
            have h1 : y.val < m := y.isLt
            have h2 : m ≤ (emb y).val := (Finset.mem_filter.mp hxE).2
            dsimp [emb] at h2
            omega
          have hCA : C_σ = A.1.map emb := by
            subst hDE
            calc C_σ = (C_σ ∪ E) \ E := (Finset.union_sdiff_cancel_right hdisj_CD).symm
              _ = (A.1.map emb ∪ E) \ E := by rw [hset]
              _ = A.1.map emb := Finset.union_sdiff_cancel_right hdisj_AE
          exact ⟨hCA, hDE⟩
        · rintro ⟨hCA, hDE⟩
          rw [hCA, hDE]
      simp only [hiff]
    rw [Finset.sum_congr rfl hterm]
    by_cases hCA : C_σ = A.1.map emb
    · simp only [hCA, ↓reduceIte]
      rw [Finset.sum_eq_single E]
      · simp
      · intro D _ hDE; simp [hDE]
      · intro hnot; exact absurd hE_mem_U hnot
    · simp [hCA]
  have hweight_choice : ∀ A B (σ : Fin k → Bool),
      Finset.univ.image (fun j : Fin k => if σ j then bOf B j else aOf B j) = A.1.map emb →
      weight A ≤ weight B ∧ (weight A = weight B → σ = fun _ => true) := by
    intro A B σ hEq
    have hsumA : weight A = ∑ x ∈ A.1.map emb, x.val := by
      unfold weight; rw [Finset.sum_map]; rfl
    have hsumB : weight B = ∑ j : Fin k, (bOf B j).val := by
      have hBmap : weight B = ∑ x ∈ B.1.map emb, x.val := by
        unfold weight; rw [Finset.sum_map]; rfl
      rw [hBmap, ← hb_img B, Finset.sum_image (fun i _ j _ h => hb_inj B h)]
    have hch_inj := boolChoice_injective (ha_inj B) (hb_inj B) (hab B) σ
    have hsumσ : (∑ x ∈ A.1.map emb, x.val) =
        ∑ j : Fin k, (if σ j then bOf B j else aOf B j).val := by
      rw [← hEq, Finset.sum_image (fun i _ j _ h => hch_inj h)]
    have hle_pt : ∀ j : Fin k, (if σ j then bOf B j else aOf B j).val ≤ (bOf B j).val := by
      intro j
      cases hσj : σ j
      · exact le_of_lt (ha_lt_b B j)
      · exact le_rfl
    have hle : weight A ≤ weight B := by
      rw [hsumA, hsumσ, hsumB]
      exact Finset.sum_le_sum fun j _ => hle_pt j
    refine ⟨hle, fun hweq => ?_⟩
    funext j
    by_contra hne
    have hfalse : σ j = false := by cases h : σ j <;> simp_all
    have hlt_j : (if σ j then bOf B j else aOf B j).val < (bOf B j).val := by
      rw [hfalse]; exact ha_lt_b B j
    have hstrict : (∑ i : Fin k, (if σ i then bOf B i else aOf B i).val) <
        ∑ i : Fin k, (bOf B i).val :=
      Finset.sum_lt_sum (fun i _ => hle_pt i) ⟨j, Finset.mem_univ j, hlt_j⟩
    rw [hsumA, hsumσ, hsumB] at hweq
    omega
  have hdiag : ∀ A : ↥(ballotSubsets m k), (g A).coeff (witness A) ≠ 0 := by
    intro A
    rw [hcoeff_formula A A, Finset.sum_eq_single (fun _ : Fin k => true)]
    · have htr : Finset.univ.image (fun j : Fin k => bOf A j) = A.1.map emb := hb_img A
      simp [htr]
    · intro σ _ hne
      have hne_img : Finset.univ.image (fun j : Fin k => if σ j then bOf A j else aOf A j) ≠
          A.1.map emb := fun hEq => hne ((hweight_choice A A σ hEq).2 rfl)
      simp [hne_img]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have htri : ∀ A B : ↥(ballotSubsets m k), A ≠ B →
      (g B).coeff (witness A) ≠ 0 → weight A < weight B := by
    intro A B hAB hne
    rw [hcoeff_formula A B] at hne
    have hex : ∃ σ : Fin k → Bool,
        Finset.univ.image (fun j : Fin k => if σ j then bOf B j else aOf B j) = A.1.map emb := by
      by_contra hnot
      push Not at hnot
      exact hne (Finset.sum_eq_zero fun σ _ => by simp [hnot σ])
    obtain ⟨σ, hEq⟩ := hex
    obtain ⟨hle, hiff⟩ := hweight_choice A B σ hEq
    refine lt_of_le_of_ne hle fun hweq => hAB ?_
    have hσ := hiff hweq
    rw [hσ] at hEq
    simp only [↓reduceIte] at hEq
    rw [hb_img B] at hEq
    exact Subtype.ext (Finset.map_injective emb hEq.symm)
  have hbound := pdDimEq_ge_of_triangular_coeff g
    (fun B => iterDiffPDeriv_mem_pdSpaceEq (aOf B) (bOf B) _) weight witness hdiag htri
  rw [Fintype.card_coe, card_ballotSubsets hk h2km] at hbound
  exact hbound

/-- Special case `d = 2 * k`: over **every** `[Field F]` of **any** characteristic,
`Nat.choose n k - Nat.choose n (k - 1) ≤ pdDimEq F k (MvPolynomial.esymm (Fin n) F (2 * k))`. -/
theorem esym_two_mul_pdDimEq_ge_charFree (F : Type) [Field F] {n k : Nat}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    Nat.choose n k - Nat.choose n (k - 1) ≤
      pdDimEq F k (MvPolynomial.esymm (Fin n) F (2 * k)) := by
  simpa using esym_pdDimEq_ge_charFree F hk (le_refl (2 * k)) h2k

/-- Tightness witness in positive characteristic: over `ZMod 3`, the `4` first-order partial
derivatives of `ESym_{4, 2}` sum identically to `0`, showing why `C(n, k)` fails in positive
characteristic while `esym_two_mul_pdDimEq_ge_charFree` achieves the exact tight rank `3`. -/
theorem esym_4_2_zmod3_pderiv_sum_zero :
    (∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.esymm (Fin 4) (ZMod 3) 2)) = 0 := by
  have h1 : ∀ i : Fin 4,
      MvPolynomial.pderiv i (MvPolynomial.esymm (Fin 4) (ZMod 3) 2) =
        esymmOn ((Finset.univ : Finset (Fin 4)).erase i) 1 := fun i => by
    rw [← esymmOn_univ]
    exact pderiv_esymmOn_of_mem (Finset.mem_univ i) 1
  simp_rw [h1]
  ext μ
  rw [MvPolynomial.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases h : ∃ j : Fin 4, subsetMono ({j} : Finset (Fin 4)) = μ
  · obtain ⟨j, rfl⟩ := h
    have hterm : ∀ i : Fin 4,
        (esymmOn (F := ZMod 3) ((Finset.univ : Finset (Fin 4)).erase i) 1).coeff (subsetMono {j}) =
          if i = j then 0 else 1 := by
      intro i
      rw [esymmOn_coeff_subsetMono]
      by_cases hij : i = j
      · subst hij; simp
      · have hcond : ({j} : Finset (Fin 4)) ⊆ (Finset.univ : Finset (Fin 4)).erase i ∧
            ({j} : Finset (Fin 4)).card = 1 :=
          ⟨by simp [Finset.singleton_subset_iff, Finset.mem_erase, Ne.symm hij], by simp⟩
        simp [hcond, hij]
    simp_rw [hterm]
    fin_cases j <;> decide
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [esymmOn_coeff]
    have hnot : ¬ ∃ S ∈ ((Finset.univ : Finset (Fin 4)).erase i).powersetCard 1,
        subsetMono S = μ := by
      rintro ⟨S, hS, rfl⟩
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
      exact h ⟨j, rfl⟩
    simp only [hnot, ↓reduceIte]

/-! ## Section 3: Exact Characteristic-Zero Full-Rank Theorem (`pdDimEq = C(n, k)`) -/

private def upOp {F : Type} [AddCommMonoid F] (n r : Nat)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F) :
    ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) → F :=
  fun B => ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r |>.attach,
    if A.1 ⊆ B.1 then v A else 0

private def downOp {F : Type} [AddCommMonoid F] (n r : Nat)
    (w : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) → F) :
    ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F :=
  fun A => ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1) |>.attach,
    if A.1 ⊆ B.1 then w B else 0

private def iterUp {F : Type} [AddCommMonoid F] (n r : Nat) :
    (m : Nat) → (↥((Finset.univ : Finset (Fin n)).powersetCard r) → F) →
      (↥((Finset.univ : Finset (Fin n)).powersetCard (r + m)) → F)
  | 0, v => v
  | m + 1, v => upOp n (r + m) (iterUp n r m v)

private def inclOp {F : Type} [AddCommMonoid F] (n k s : Nat)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → F) :
    ↥((Finset.univ : Finset (Fin n)).powersetCard s) → F :=
  fun S => ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k |>.attach,
    if T.1 ⊆ S.1 then v T else 0

private theorem upOp_zero {F : Type} [AddCommMonoid F] (n r : Nat) :
    upOp (F := F) n r 0 = 0 := by
  funext B; unfold upOp; simp

private theorem upOp_add {F : Type} [AddCommMonoid F] (n r : Nat)
    (u v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F) :
    upOp n r (u + v) = upOp n r u + upOp n r v := by
  funext B; unfold upOp
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> simp

private theorem upOp_smul {F : Type} [CommRing F] (n r : Nat) (c : F)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F) :
    upOp n r (fun A => c * v A) = fun B => c * upOp n r v B := by
  funext B; unfold upOp; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

private theorem iterUp_zero {F : Type} [AddCommMonoid F] (n r : Nat) :
    ∀ m : Nat, iterUp (F := F) n r m 0 = 0
  | 0 => rfl
  | m + 1 => by simp [iterUp, iterUp_zero n r m, upOp_zero]

private theorem downOp_zero {F : Type} [AddCommMonoid F] (n r : Nat) :
    downOp (F := F) n r 0 = 0 := by
  funext A; unfold downOp; simp

/-- Helper: transporting an element of `powersetCard s₁` to `powersetCard s₂` when `s₁ = s₂`. -/
private def castPSet {n s₁ s₂ : Nat} (h : s₁ = s₂)
    (S : ↥((Finset.univ : Finset (Fin n)).powersetCard s₁)) :
    ↥((Finset.univ : Finset (Fin n)).powersetCard s₂) :=
  ⟨S.1, Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp S.2).1,
    (Finset.mem_powersetCard.mp S.2).2.trans h⟩⟩

private theorem inclOp_castPSet {F : Type} [AddCommMonoid F] {n k s₁ s₂ : Nat}
    (h : s₁ = s₂) (v : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → F)
    (S : ↥((Finset.univ : Finset (Fin n)).powersetCard s₁)) :
    inclOp n k s₂ v (castPSet h S) = inclOp n k s₁ v S := rfl

private theorem upOp_comp_inclOp {F : Type} [CommRing F] (n k s : Nat) (_hks : k ≤ s)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → F)
    (B : ↥((Finset.univ : Finset (Fin n)).powersetCard (s + 1))) :
    upOp n s (inclOp n k s v) B = ((s + 1 - k : Nat) : F) * inclOp n k (s + 1) v B := by
  classical
  unfold upOp inclOp
  simp only [Finset.mul_sum]
  have hpush :
      (∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).attach,
          if A.1 ⊆ B.1 then
            ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              if T.1 ⊆ A.1 then v T else 0
          else 0) =
        ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).attach,
          ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
            if A.1 ⊆ B.1 ∧ T.1 ⊆ A.1 then v T else 0 := by
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h1 : A.1 ⊆ B.1 <;> simp [h1]
  rw [hpush, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hTB : T.1 ⊆ B.1
  · simp only [hTB, ↓reduceIte]
    have hcnt : (((Finset.univ : Finset (Fin n)).powersetCard s).attach.filter
        fun A => A.1 ⊆ B.1 ∧ T.1 ⊆ A.1).card = s + 1 - k := by
      have hBcard : B.1.card = s + 1 := (Finset.mem_powersetCard.mp B.2).2
      have hTcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
      have hbij : (((Finset.univ : Finset (Fin n)).powersetCard s).attach.filter
          fun A => A.1 ⊆ B.1 ∧ T.1 ⊆ A.1).card = (B.1 \ T.1).card := by
        refine Finset.card_bij
          (fun A hA =>
            have hAsub : A.1 ⊆ B.1 := (Finset.mem_filter.mp hA).2.1
            have hAcard : A.1.card = s := (Finset.mem_powersetCard.mp A.2).2
            have hd : (B.1 \ A.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hAsub, hBcard, hAcard]; omega
            (Finset.card_eq_one.mp hd).choose)
          (fun A hA => by
            have hAsub : A.1 ⊆ B.1 := (Finset.mem_filter.mp hA).2.1
            have hTsubA : T.1 ⊆ A.1 := (Finset.mem_filter.mp hA).2.2
            have hAcard : A.1.card = s := (Finset.mem_powersetCard.mp A.2).2
            have hd : (B.1 \ A.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hAsub, hBcard, hAcard]; omega
            set x := (Finset.card_eq_one.mp hd).choose
            have hspec : B.1 \ A.1 = {x} := (Finset.card_eq_one.mp hd).choose_spec
            have hmem : x ∈ B.1 \ A.1 := by rw [hspec]; exact Finset.mem_singleton_self x
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1,
              fun hxT => (Finset.mem_sdiff.mp hmem).2 (hTsubA hxT)⟩)
          ?_ ?_
        · intro A₁ hA₁ A₂ hA₂ hEq
          have hA₁sub : A₁.1 ⊆ B.1 := (Finset.mem_filter.mp hA₁).2.1
          have hA₂sub : A₂.1 ⊆ B.1 := (Finset.mem_filter.mp hA₂).2.1
          have hA₁card : A₁.1.card = s := (Finset.mem_powersetCard.mp A₁.2).2
          have hA₂card : A₂.1.card = s := (Finset.mem_powersetCard.mp A₂.2).2
          have hd₁ : (B.1 \ A₁.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hA₁sub, hBcard, hA₁card]; omega
          have hd₂ : (B.1 \ A₂.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hA₂sub, hBcard, hA₂card]; omega
          have hsdiff : B.1 \ A₁.1 = B.1 \ A₂.1 :=
            (Finset.card_eq_one.mp hd₁).choose_spec.trans
              (by rw [hEq]; exact (Finset.card_eq_one.mp hd₂).choose_spec.symm)
          apply Subtype.ext
          ext x
          by_cases hxB : x ∈ B.1
          · have hx := Finset.ext_iff.mp hsdiff x
            simp only [Finset.mem_sdiff, hxB, true_and] at hx
            tauto
          · exact ⟨fun h => absurd (hA₁sub h) hxB, fun h => absurd (hA₂sub h) hxB⟩
        · intro x hx
          have hxB : x ∈ B.1 := (Finset.mem_sdiff.mp hx).1
          have hxT : x ∉ T.1 := (Finset.mem_sdiff.mp hx).2
          have hcard_er : (B.1.erase x).card = s := by
            rw [Finset.card_erase_of_mem hxB, hBcard]; omega
          let A : ↥((Finset.univ : Finset (Fin n)).powersetCard s) :=
            ⟨B.1.erase x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_er⟩⟩
          have hA_mem : A ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).attach.filter
              fun A => A.1 ⊆ B.1 ∧ T.1 ⊆ A.1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.erase_subset x B.1, ?_⟩
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun hyx => hxT (hyx ▸ hy), hTB hy⟩
          refine ⟨A, hA_mem, ?_⟩
          have hd : (B.1 \ A.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.erase_subset x B.1), hBcard, hcard_er]; omega
          have hdiff : B.1 \ A.1 = {x} := by
            ext y
            simp only [A, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases hyx : y = x
            · subst hyx; simp [hxB]
            · simp [hyx]
          exact Finset.singleton_injective ((Finset.card_eq_one.mp hd).choose_spec.symm.trans hdiff)
      rw [hbij, Finset.card_sdiff_of_subset hTB, hBcard, hTcard]
    have hsum : (∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).attach,
        if A.1 ⊆ B.1 ∧ T.1 ⊆ A.1 then v T else 0) =
        ((((Finset.univ : Finset (Fin n)).powersetCard s).attach.filter
          fun A => A.1 ⊆ B.1 ∧ T.1 ⊆ A.1).card : F) * v T := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hcnt]
  · simp only [hTB, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun A _ => ?_
    have hnot : ¬ (A.1 ⊆ B.1 ∧ T.1 ⊆ A.1) := fun h => hTB (h.2.trans h.1)
    simp [hnot]

private theorem iterUp_eq_factorial_mul_inclOp {F : Type} [CommRing F] (n k : Nat) :
    ∀ (m : Nat) (v : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → F)
      (S : ↥((Finset.univ : Finset (Fin n)).powersetCard (k + m))),
      iterUp n k m v S = (m.factorial : F) * inclOp n k (k + m) v S
  | 0, v, S => by
      simp only [iterUp, Nat.factorial_zero, Nat.cast_one, one_mul, inclOp]
      symm
      let S' : ↥((Finset.univ : Finset (Fin n)).powersetCard k) := S
      rw [Finset.sum_eq_single S']
      · simp [S']
      · intro T _ hne
        have hnot : ¬ T.1 ⊆ S.1 := by
          intro hsub
          have hTc : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
          have hSc : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
          exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hSc])))
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_attach _ S') hnot
  | m + 1, v, S => by
      change upOp n (k + m) (iterUp n k m v) S = _
      have ih : iterUp n k m v = fun A => (m.factorial : F) * inclOp n k (k + m) v A :=
        funext fun A => iterUp_eq_factorial_mul_inclOp n k m v A
      rw [ih, upOp_smul]
      dsimp only
      rw [upOp_comp_inclOp n k (k + m) (by omega)]
      have hsub : k + m + 1 - k = m + 1 := by omega
      have hEq : inclOp n k (k + m + 1) v S = inclOp n k (k + (m + 1)) v S := rfl
      rw [hsub, hEq, Nat.factorial_succ]
      push_cast
      ring

private theorem downOp_upOp_sub_upOp_downOp {F : Type} [CommRing F] (n r : Nat)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) → F)
    (A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1))) :
    downOp n (r + 1) (upOp n (r + 1) v) A + (((r + 1 : Nat) : F) * v A) =
      upOp n r (downOp n r v) A + (((n - (r + 1) : Nat) : F) * v A) := by
  classical
  have hAcard : A.1.card = r + 1 := (Finset.mem_powersetCard.mp A.2).2
  have hLHS :
      downOp n (r + 1) (upOp n (r + 1) v) A =
        ∑ A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach,
          ((((Finset.univ : Finset (Fin n)).powersetCard (r + 2)).attach.filter
              fun B => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1).card : F) * v A' := by
    unfold downOp upOp
    have hpush :
        (∑ B ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 2)).attach,
            if A.1 ⊆ B.1 then
              ∑ A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach,
                if A'.1 ⊆ B.1 then v A' else 0
            else 0) =
          ∑ B ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 2)).attach,
            ∑ A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach,
              if A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1 then v A' else 0 := by
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases h : A.1 ⊆ B.1 <;> simp [h]
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hRHS :
      upOp n r (downOp n r v) A =
        ∑ A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach,
          ((((Finset.univ : Finset (Fin n)).powersetCard r).attach.filter
              fun C => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1).card : F) * v A' := by
    unfold upOp downOp
    have hpush :
        (∑ C ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).attach,
            if C.1 ⊆ A.1 then
              ∑ A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach,
                if C.1 ⊆ A'.1 then v A' else 0
            else 0) =
          ∑ C ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).attach,
            ∑ A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach,
              if C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1 then v A' else 0 := by
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases h : C.1 ⊆ A.1 <;> simp [h]
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcnt_up : ∀ A' : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)),
      (((Finset.univ : Finset (Fin n)).powersetCard (r + 2)).attach.filter
          fun B => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1).card =
        if A' = A then n - (r + 1) else if (A.1 ∪ A'.1).card = r + 2 then 1 else 0 := by
    intro A'
    have hA'card : A'.1.card = r + 1 := (Finset.mem_powersetCard.mp A'.2).2
    by_cases hEq : A' = A
    · rw [hEq]
      simp only [↓reduceIte]
      have hbij : (((Finset.univ : Finset (Fin n)).powersetCard (r + 2)).attach.filter
          fun B => A.1 ⊆ B.1 ∧ A.1 ⊆ B.1).card = (Finset.univ \ A.1).card := by
        refine Finset.card_bij
          (fun B hB =>
            have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.mp hB).2.1
            have hBc : B.1.card = r + 2 := (Finset.mem_powersetCard.mp B.2).2
            have hd : (B.1 \ A.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hAB, hBc, hAcard]; omega
            (Finset.card_eq_one.mp hd).choose)
          (fun B hB => by
            have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.mp hB).2.1
            have hBc : B.1.card = r + 2 := (Finset.mem_powersetCard.mp B.2).2
            have hd : (B.1 \ A.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hAB, hBc, hAcard]; omega
            set x := (Finset.card_eq_one.mp hd).choose
            have hspec : B.1 \ A.1 = {x} := (Finset.card_eq_one.mp hd).choose_spec
            have hmem : x ∈ B.1 \ A.1 := by rw [hspec]; exact Finset.mem_singleton_self x
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hmem).2⟩)
          ?_ ?_
        · intro B₁ hB₁ B₂ hB₂ hxEq
          have hAB₁ : A.1 ⊆ B₁.1 := (Finset.mem_filter.mp hB₁).2.1
          have hAB₂ : A.1 ⊆ B₂.1 := (Finset.mem_filter.mp hB₂).2.1
          have hBc₁ : B₁.1.card = r + 2 := (Finset.mem_powersetCard.mp B₁.2).2
          have hBc₂ : B₂.1.card = r + 2 := (Finset.mem_powersetCard.mp B₂.2).2
          have hd₁ : (B₁.1 \ A.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAB₁, hBc₁, hAcard]; omega
          have hd₂ : (B₂.1 \ A.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAB₂, hBc₂, hAcard]; omega
          have hsdiff : B₁.1 \ A.1 = B₂.1 \ A.1 :=
            (Finset.card_eq_one.mp hd₁).choose_spec.trans
              (by rw [hxEq]; exact (Finset.card_eq_one.mp hd₂).choose_spec.symm)
          apply Subtype.ext
          rw [← Finset.sdiff_union_of_subset hAB₁, ← Finset.sdiff_union_of_subset hAB₂, hsdiff]
        · intro x hx
          have hxA : x ∉ A.1 := (Finset.mem_sdiff.mp hx).2
          have hins_card : (insert x A.1).card = r + 2 := by
            rw [Finset.card_insert_of_notMem hxA, hAcard]
          let B : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 2)) :=
            ⟨insert x A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hins_card⟩⟩
          refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.subset_insert _ _,
            Finset.subset_insert _ _⟩, ?_⟩
          have hd : (B.1 \ A.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_insert _ _), hins_card, hAcard]; omega
          have hdiff : B.1 \ A.1 = {x} := by
            ext y; simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            by_cases hyx : y = x
            · subst hyx; simp [hxA]
            · simp [hyx]
          exact Finset.singleton_injective ((Finset.card_eq_one.mp hd).choose_spec.symm.trans hdiff)
      rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hAcard]
    · simp only [hEq, ↓reduceIte]
      by_cases hu : (A.1 ∪ A'.1).card = r + 2
      · simp only [hu, ↓reduceIte]
        let B₀ : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 2)) :=
          ⟨A.1 ∪ A'.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu⟩⟩
        have hsing : (((Finset.univ : Finset (Fin n)).powersetCard (r + 2)).attach.filter
            fun B => A.1 ⊆ B.1 ∧ A'.1 ⊆ B.1) = {B₀} := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hAB, hA'B⟩
            have hsub : A.1 ∪ A'.1 ⊆ B.1 := Finset.union_subset hAB hA'B
            have hBc : B.1.card = r + 2 := (Finset.mem_powersetCard.mp B.2).2
            exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          · rintro rfl
            exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hu, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B _ hpair
        have hsub : A.1 ∪ A'.1 ⊆ B.1 := Finset.union_subset hpair.1 hpair.2
        have hBc : B.1.card = r + 2 := (Finset.mem_powersetCard.mp B.2).2
        have hle : (A.1 ∪ A'.1).card ≤ r + 2 := (Finset.card_le_card hsub).trans (by omega)
        have hgt : r + 1 < (A.1 ∪ A'.1).card := by
          by_contra hnot
          have heq1 : A.1 = A.1 ∪ A'.1 :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
          have heq2 : A'.1 = A.1 ∪ A'.1 :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
          exact hEq (Subtype.ext (heq2.trans heq1.symm))
        omega
  have hcnt_down : ∀ A' : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)),
      (((Finset.univ : Finset (Fin n)).powersetCard r).attach.filter
          fun C => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1).card =
        if A' = A then r + 1 else if (A.1 ∪ A'.1).card = r + 2 then 1 else 0 := by
    intro A'
    have hA'card : A'.1.card = r + 1 := (Finset.mem_powersetCard.mp A'.2).2
    have hinc_exc : (A.1 ∪ A'.1).card + (A.1 ∩ A'.1).card = (r + 1) + (r + 1) := by
      have h := Finset.card_union_add_card_inter A.1 A'.1
      omega
    by_cases hEq : A' = A
    · rw [hEq]
      simp only [↓reduceIte]
      have hbij : (((Finset.univ : Finset (Fin n)).powersetCard r).attach.filter
          fun C => C.1 ⊆ A.1 ∧ C.1 ⊆ A.1).card = A.1.card := by
        refine Finset.card_bij
          (fun C hC =>
            have hCA : C.1 ⊆ A.1 := (Finset.mem_filter.mp hC).2.1
            have hCc : C.1.card = r := (Finset.mem_powersetCard.mp C.2).2
            have hd : (A.1 \ C.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hCA, hAcard, hCc]; omega
            (Finset.card_eq_one.mp hd).choose)
          (fun C hC => by
            have hCA : C.1 ⊆ A.1 := (Finset.mem_filter.mp hC).2.1
            have hCc : C.1.card = r := (Finset.mem_powersetCard.mp C.2).2
            have hd : (A.1 \ C.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hCA, hAcard, hCc]; omega
            set x := (Finset.card_eq_one.mp hd).choose
            have hspec : A.1 \ C.1 = {x} := (Finset.card_eq_one.mp hd).choose_spec
            have hmem : x ∈ A.1 \ C.1 := by rw [hspec]; exact Finset.mem_singleton_self x
            exact (Finset.mem_sdiff.mp hmem).1)
          ?_ ?_
        · intro C₁ hC₁ C₂ hC₂ hxEq
          have hCA₁ : C₁.1 ⊆ A.1 := (Finset.mem_filter.mp hC₁).2.1
          have hCA₂ : C₂.1 ⊆ A.1 := (Finset.mem_filter.mp hC₂).2.1
          have hCc₁ : C₁.1.card = r := (Finset.mem_powersetCard.mp C₁.2).2
          have hCc₂ : C₂.1.card = r := (Finset.mem_powersetCard.mp C₂.2).2
          have hd₁ : (A.1 \ C₁.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hCA₁, hAcard, hCc₁]; omega
          have hd₂ : (A.1 \ C₂.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hCA₂, hAcard, hCc₂]; omega
          have hsdiff : A.1 \ C₁.1 = A.1 \ C₂.1 :=
            (Finset.card_eq_one.mp hd₁).choose_spec.trans
              (by rw [hxEq]; exact (Finset.card_eq_one.mp hd₂).choose_spec.symm)
          apply Subtype.ext
          ext x
          by_cases hxA : x ∈ A.1
          · have hx := Finset.ext_iff.mp hsdiff x
            simp only [Finset.mem_sdiff, hxA, true_and] at hx
            tauto
          · exact ⟨fun h => absurd (hCA₁ h) hxA, fun h => absurd (hCA₂ h) hxA⟩
        · intro x hxA
          have her_card : (A.1.erase x).card = r := by
            rw [Finset.card_erase_of_mem hxA, hAcard]; omega
          let C : ↥((Finset.univ : Finset (Fin n)).powersetCard r) :=
            ⟨A.1.erase x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, her_card⟩⟩
          refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.erase_subset _ _,
            Finset.erase_subset _ _⟩, ?_⟩
          have hd : (A.1 \ C.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.erase_subset _ _), hAcard, her_card]; omega
          have hdiff : A.1 \ C.1 = {x} := by
            ext y; simp only [C, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases hyx : y = x
            · subst hyx; simp [hxA]
            · simp [hyx]
          exact Finset.singleton_injective ((Finset.card_eq_one.mp hd).choose_spec.symm.trans hdiff)
      rw [hbij, hAcard]
    · simp only [hEq, ↓reduceIte]
      by_cases hu : (A.1 ∪ A'.1).card = r + 2
      · simp only [hu, ↓reduceIte]
        have hinter : (A.1 ∩ A'.1).card = r := by omega
        let C₀ : ↥((Finset.univ : Finset (Fin n)).powersetCard r) :=
          ⟨A.1 ∩ A'.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hinter⟩⟩
        have hsing : (((Finset.univ : Finset (Fin n)).powersetCard r).attach.filter
            fun C => C.1 ⊆ A.1 ∧ C.1 ⊆ A'.1) = {C₀} := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hCA, hCA'⟩
            have hsub : C.1 ⊆ A.1 ∩ A'.1 := Finset.subset_inter hCA hCA'
            have hCc : C.1.card = r := (Finset.mem_powersetCard.mp C.2).2
            exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hinter, hCc]))
          · rintro rfl
            exact ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hu, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _ hpair
        have hsub : C.1 ⊆ A.1 ∩ A'.1 := Finset.subset_inter hpair.1 hpair.2
        have hCc : C.1.card = r := (Finset.mem_powersetCard.mp C.2).2
        have hge : r ≤ (A.1 ∩ A'.1).card := by
          have := Finset.card_le_card hsub; omega
        have hlt : (A.1 ∩ A'.1).card < r + 1 := by
          by_contra hnot
          have h1 : A.1 ∩ A'.1 = A.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : A.1 ∩ A'.1 = A'.1 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hEq (Subtype.ext (h2.symm.trans h1))
        omega
  rw [hLHS, hRHS]
  simp_rw [hcnt_up, hcnt_down]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ A),
    ← Finset.add_sum_erase _ _ (Finset.mem_attach _ A)]
  simp only [↓reduceIte]
  have hrest :
      (∑ A' ∈ (((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach).erase A,
          ((if A' = A then n - (r + 1) else if (A.1 ∪ A'.1).card = r + 2 then 1 else 0 : Nat) : F) *
            v A') =
        ∑ A' ∈ (((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).attach).erase A,
          ((if A' = A then r + 1 else if (A.1 ∪ A'.1).card = r + 2 then 1 else 0 : Nat) : F) *
            v A' := by
    refine Finset.sum_congr rfl fun A' hA' => ?_
    have hne : A' ≠ A := (Finset.mem_erase.mp hA').1
    simp [hne]
  rw [hrest]
  ring

private theorem downOp_upOp_eq_add_int {F : Type} [CommRing F] (n r : Nat) (hr : r + 1 ≤ n)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) → F)
    (A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1))) :
    downOp n (r + 1) (upOp n (r + 1) v) A =
      upOp n r (downOp n r v) A + (((n : Int) - 2 * ((r + 1 : Nat) : Int)) : F) * v A := by
  have h := downOp_upOp_sub_upOp_downOp n r v A
  have h1 : (((n - (r + 1) : Nat) : F)) = (n : F) - ((r + 1 : Nat) : F) := by
    have hnat : (n - (r + 1)) + (r + 1) = n := Nat.sub_add_cancel hr
    have hcast : (((n - (r + 1) + (r + 1) : Nat) : F)) = (n : F) := congrArg Nat.cast hnat
    rw [Nat.cast_add] at hcast
    linear_combination hcast
  have h2 : (((n : Int) - 2 * ((r + 1 : Nat) : Int)) : F) =
      (n : F) - 2 * ((r + 1 : Nat) : F) := by
    push_cast; ring
  rw [h2]
  linear_combination h + v A * h1

private theorem downOp_iterUp {F : Type} [CommRing F] (n r : Nat) :
    ∀ (m : Nat), (hm : 1 ≤ m) → (hrm : r + 1 + m ≤ n) →
      ∀ (v : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) → F)
        (A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m))),
        downOp n (r + m) (fun B => iterUp n (r + 1) m v (castPSet (by omega) B)) A =
          iterUp n r m (downOp n r v) A +
            (((m : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) - (m : Int))) : F) *
              iterUp n (r + 1) (m - 1) v (castPSet (by omega) A)
  | 0, hm, _, _, _ => by omega
  | 1, _, hrm, v, A => by
      have h := downOp_upOp_eq_add_int n r (by omega) v A
      have hfun : (fun B : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1 + 1)) =>
          iterUp n (r + 1) 1 v (castPSet (by omega) B)) = upOp n (r + 1) v := by
        funext B; rfl
      rw [hfun, h]
      have hsc : ((((1 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
          ((1 : Nat) : Int))) : F) = (((n : Int) - 2 * ((r + 1 : Nat) : Int)) : F) := by
        push_cast; ring
      rw [hsc]
      rfl
  | m + 2, _, hrm, v, A => by
      let u : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + (m + 1) + 1)) → F :=
        fun B => iterUp n (r + 1) (m + 1) v (castPSet (by omega) B)
      have hfun : (fun B : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + (m + 2) + 1)) =>
          iterUp n (r + 1) (m + 2) v (castPSet (by omega) B)) = upOp n (r + (m + 1) + 1) u := by
        funext B
        change upOp n (r + 1 + (m + 1)) (iterUp n (r + 1) (m + 1) v) (castPSet (by omega) B) =
          upOp n (r + (m + 1) + 1) u B
        unfold upOp
        refine Finset.sum_bij (fun C _ => castPSet (by omega) C)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (by simpa [castPSet] using congrArg Subtype.val h))
          (fun C _ => ⟨castPSet (by omega) C, Finset.mem_attach _ _, Subtype.ext rfl⟩)
          (fun C _ => by simp only [u, castPSet]; split_ifs <;> rfl)
      rw [hfun]
      have h1 := downOp_upOp_eq_add_int n (r + (m + 1)) (by omega) u A
      change downOp n (r + (m + 1) + 1) (upOp n (r + (m + 1) + 1) u) A = _
      rw [h1]
      have hih : downOp n (r + (m + 1)) u =
          fun B => iterUp n r (m + 1) (downOp n r v) B +
            ((((m + 1 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
              ((m + 1 : Nat) : Int))) : F) *
              iterUp n (r + 1) m v (castPSet (by omega) B) := by
        funext B
        exact downOp_iterUp n r (m + 1) (by omega) (by omega) v B
      have hup_eq : upOp n (r + (m + 1)) (downOp n (r + (m + 1)) u) A =
          iterUp n r (m + 2) (downOp n r v) A +
            ((((m + 1 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
              ((m + 1 : Nat) : Int))) : F) * u A := by
        rw [hih]
        have hadd := upOp_add n (r + (m + 1))
          (iterUp n r (m + 1) (downOp n r v))
          (fun B => ((((m + 1 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
            ((m + 1 : Nat) : Int))) : F) * iterUp n (r + 1) m v (castPSet (by omega) B))
        have hsm := upOp_smul n (r + (m + 1))
          ((((m + 1 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
            ((m + 1 : Nat) : Int))) : F)
          (fun B => iterUp n (r + 1) m v (castPSet (by omega) B))
        have hA := congrFun hadd A
        rw [Pi.add_apply, congrFun hsm A] at hA
        have hstep_u : upOp n (r + (m + 1))
            (fun B => iterUp n (r + 1) m v (castPSet (by omega) B)) A = u A := by
          dsimp only [u]
          change upOp n (r + (m + 1)) _ A = upOp n (r + 1 + m) (iterUp n (r + 1) m v) _
          unfold upOp
          refine Finset.sum_bij (fun C _ => castPSet (by omega) C)
            (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ _ _ h => Subtype.ext (by simpa [castPSet] using congrArg Subtype.val h))
            (fun C _ => ⟨castPSet (by omega) C, Finset.mem_attach _ _, Subtype.ext rfl⟩)
            (fun C _ => by by_cases h : C.1 ⊆ A.1 <;> simp [h, castPSet])
        rw [hstep_u] at hA
        exact hA
      rw [hup_eq]
      have hcast_eq :
          ((((m + 1 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
            ((m + 1 : Nat) : Int))) : F) +
          (((n : Int) - 2 * ((r + (m + 1) + 1 : Nat) : Int)) : F) =
          ((((m + 2 : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
            ((m + 2 : Nat) : Int))) : F) := by
        push_cast
        ring
      have huA : u A = iterUp n (r + 1) (m + 2 - 1) v (castPSet (by omega) A) := rfl
      rw [huA]
      linear_combination iterUp n (r + 1) (m + 2 - 1) v (castPSet (by omega) A) * hcast_eq

private theorem iterUp_add_steps {F : Type} [AddCommMonoid F] (n r : Nat) :
    ∀ (a b : Nat) (v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F)
      (S : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + (a + b)))),
      iterUp n r (a + b) v S =
        iterUp n (r + a) b (iterUp n r a v) (castPSet (by omega) S)
  | a, 0, v, S => rfl
  | a, b + 1, v, S => by
      change upOp n (r + (a + b)) (iterUp n r (a + b) v) S =
        upOp n (r + a + b) (iterUp n (r + a) b (iterUp n r a v)) (castPSet (by omega) S)
      have hih : iterUp n r (a + b) v = fun T =>
          iterUp n (r + a) b (iterUp n r a v) (castPSet (by omega) T) :=
        funext fun T => iterUp_add_steps n r a b v T
      unfold upOp
      refine Finset.sum_bij (fun A _ => castPSet (by omega) A)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (by simpa [castPSet] using congrArg Subtype.val h))
        (fun B _ => ⟨castPSet (by omega) B, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun A _ => by rw [hih]; rfl)

private theorem iterUp_pos_eq_upOp {F : Type} [AddCommMonoid F] {n r m : Nat} (hm : 1 ≤ m)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F)
    (B : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m))) :
    iterUp n r m v B =
      upOp n (r + (m - 1)) (iterUp n r (m - 1) v) (castPSet (by omega) B) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

private theorem iterUp_congr {F : Type} [AddCommMonoid F] {n r m₁ m₂ : Nat} (hm : m₁ = m₂)
    (v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F)
    (S : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m₁))) :
    iterUp n r m₁ v S = iterUp n r m₂ v (castPSet (by omega) S) := by
  subst hm; rfl

/-- **Hard Lefschetz Theorem on the Boolean Lattice (`iterUp_lefschetz_injective`):**
Over every `[Field F] [CharZero F]` and every `2 * r ≤ n`, `iterUp n r (n - 2 * r)` is injective. -/
private theorem iterUp_lefschetz_injective {F : Type} [Field F] [CharZero F] (n : Nat) :
    ∀ (r : Nat), 2 * r ≤ n →
      ∀ (v : ↥((Finset.univ : Finset (Fin n)).powersetCard r) → F),
        iterUp n r (n - 2 * r) v = 0 → v = 0
  | 0, _, v, hv => by
      funext A
      have hA0 : A.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp A.2).2
      let U : ↥((Finset.univ : Finset (Fin n)).powersetCard (0 + (n - 2 * 0))) :=
        ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, by simp⟩⟩
      have hU := congrFun hv U
      rw [iterUp_eq_factorial_mul_inclOp] at hU
      have hincl : inclOp n 0 (0 + (n - 2 * 0)) v U = v A := by
        unfold inclOp
        rw [Finset.sum_eq_single A]
        · simp [U]
        · intro T _ hne
          exfalso
          have hT0 : T.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp T.2).2
          exact hne (Subtype.ext (hT0.trans hA0.symm))
        · intro hnot; exact absurd (Finset.mem_attach _ A) hnot
      rw [hincl] at hU
      have hne : ((n - 2 * 0).factorial : F) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_eq_zero.mp hU).resolve_left hne
  | r + 1, hr, v, hv => by
      set m : Nat := n - 2 * (r + 1) with hm_def
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · funext A
        have hA := congrFun hv (castPSet (by omega) A)
        have h0 := iterUp_congr (r := r + 1) (m₁ := n - 2 * (r + 1)) (m₂ := 0) (by omega) v
          (castPSet (by omega) A)
        rw [hA] at h0
        simpa [iterUp, castPSet] using h0.symm
      · have hv_fun : (fun B : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m + 1)) =>
            iterUp n (r + 1) m v (castPSet (by omega) B)) = 0 := by
          funext B; exact congrFun hv (castPSet (by omega) B)
        have hcomm : ∀ A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m)),
            iterUp n r m (downOp n r v) A + (m : F) * iterUp n (r + 1) (m - 1) v
              (castPSet (by omega) A) = 0 := by
          intro A
          have hd := downOp_iterUp n r m (by omega) (by omega) v A
          rw [hv_fun, downOp_zero] at hd
          have hscalar : (((m : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) - (m : Int))) : F) =
              (m : F) := by
            have hnat : m + 2 * (r + 1) = n := by omega
            have hc := congrArg (Nat.cast : Nat → F) hnat
            push_cast at hc ⊢
            linear_combination -(m : F) * hc
          rw [hscalar] at hd
          exact hd.symm
        have hup1 : iterUp n r (m + 1) (downOp n r v) = 0 := by
          funext B
          have hsum_eq :
              (fun A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m)) =>
                iterUp n r m (downOp n r v) A +
                  (m : F) * iterUp n (r + 1) (m - 1) v (castPSet (by omega) A)) = 0 :=
            funext hcomm
          have hup0 : upOp n (r + m) (iterUp n r m (downOp n r v)) B +
              (m : F) * upOp n (r + m)
                (fun A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m)) =>
                  iterUp n (r + 1) (m - 1) v (castPSet (by omega) A)) B = 0 := by
            have h1 := congrFun (congrArg (upOp n (r + m)) hsum_eq) B
            rw [upOp_zero] at h1
            have h2 := congrFun (upOp_add n (r + m) (iterUp n r m (downOp n r v))
              (fun A => (m : F) * iterUp n (r + 1) (m - 1) v (castPSet (by omega) A))) B
            rw [Pi.add_apply, congrFun (upOp_smul n (r + m) (m : F) _) B] at h2
            exact h2.symm.trans h1
          have hsec : upOp n (r + m)
              (fun A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m)) =>
                iterUp n (r + 1) (m - 1) v (castPSet (by omega) A)) B = 0 := by
            let B' : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + 1 + m)) :=
              castPSet (by omega) B
            have hvB' : iterUp n (r + 1) m v B' = 0 := congrFun hv B'
            rw [iterUp_pos_eq_upOp hm_pos v B'] at hvB'
            have hsum_eq' :
                upOp n (r + m)
                  (fun A : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + m)) =>
                    iterUp n (r + 1) (m - 1) v (castPSet (by omega) A)) B =
                upOp n (r + 1 + (m - 1)) (iterUp n (r + 1) (m - 1) v)
                  (castPSet (by omega) B') := by
              unfold upOp
              refine Finset.sum_bij (fun A _ => castPSet (by omega) A)
                (fun _ _ => Finset.mem_attach _ _)
                (fun _ _ _ _ h => Subtype.ext (by simpa [castPSet] using congrArg Subtype.val h))
                (fun C _ => ⟨castPSet (by omega) C, Finset.mem_attach _ _, Subtype.ext rfl⟩)
                (fun A _ => rfl)
            exact hsum_eq'.trans hvB'
          rw [hsec, mul_zero, add_zero] at hup0
          exact hup0
        have hup2 : iterUp n r (n - 2 * r) (downOp n r v) = 0 := by
          funext S
          have hS := congrFun (show iterUp n r (m + 2) (downOp n r v) = 0 by
            change upOp n (r + (m + 1)) (iterUp n r (m + 1) (downOp n r v)) = 0
            rw [hup1, upOp_zero]) (castPSet (by omega) S)
          exact (iterUp_congr (by omega) (downOp n r v) S).trans hS
        have hdv : downOp n r v = 0 :=
          iterUp_lefschetz_injective n r (by omega) (downOp n r v) hup2
        have hdesc : ∀ d : Nat, d ≤ m → iterUp n (r + 1) (m - d) v = 0 := by
          intro d
          induction d with
          | zero => intro _; simpa using hv
          | succ d ihd =>
              intro hdm
              have hprev : iterUp n (r + 1) (m - d) v = 0 := ihd (by omega)
              have hprev_fun : (fun B : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + (m - d) + 1)) =>
                  iterUp n (r + 1) (m - d) v (castPSet (by omega) B)) = 0 := by
                funext B; exact congrFun hprev (castPSet (by omega) B)
              funext A
              let A' : ↥((Finset.univ : Finset (Fin n)).powersetCard (r + (m - d))) :=
                castPSet (by omega) A
              have hd := downOp_iterUp n r (m - d) (by omega) (by omega) v A'
              rw [hprev_fun, downOp_zero, hdv, iterUp_zero] at hd
              simp only [Pi.zero_apply, zero_add] at hd
              have hpos_coeff :
                  (((m - d : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
                    ((m - d : Nat) : Int))) =
                  (((m - d) * (d + 1) : Nat) : Int) := by
                push_cast
                have hnm : (n : Int) - 2 * ((r + 1 : Nat) : Int) = (m : Int) := by omega
                push_cast at hnm
                have hle : ((m - d : Nat) : Int) = (m : Int) - (d : Int) :=
                  Int.ofNat_sub (by omega)
                rw [hle]
                linear_combination ((m : Int) - (d : Int)) * hnm
              have hcast :
                  ((((m - d : Nat) : Int) * ((n : Int) + 1 - 2 * ((r + 1 : Nat) : Int) -
                    ((m - d : Nat) : Int))) : F) =
                  (((m - d) * (d + 1) : Nat) : F) := by
                have := congrArg (Int.cast : Int → F) hpos_coeff
                simpa using this
              rw [hcast] at hd
              have hne : (((m - d) * (d + 1) : Nat) : F) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
              have hval := (mul_eq_zero.mp hd.symm).resolve_left hne
              have hfin := iterUp_congr (r := r + 1) (m₁ := m - (d + 1)) (m₂ := m - d - 1)
                (by omega) v A
              exact hfin.trans (by simpa [A', castPSet] using hval)
        have h0 := hdesc m le_rfl
        funext A
        have h0A := congrFun h0 (castPSet (by omega) A)
        have hfin := iterUp_congr (r := r + 1) (m₁ := 0) (m₂ := m - m) (by omega) v A
        exact hfin.trans h0A

/-- **Gottlieb's Theorem in Characteristic Zero (`inclOp_injective_charZero`):**
Over every `[Field F] [CharZero F]`, `inclOp n k s` is injective whenever `k ≤ s` and `s + k ≤ n`. -/
private theorem inclOp_injective_charZero {F : Type} [Field F] [CharZero F] {n k s : Nat}
    (hks : k ≤ s) (hsn : s + k ≤ n) :
    Function.Injective (inclOp (F := F) n k s) := by
  intro v₁ v₂ hEq
  have hker : ∀ v, inclOp (F := F) n k s v = 0 → v = 0 := by
    intro v hv
    have h1 : iterUp n k (s - k) v = 0 := by
      funext S
      rw [iterUp_eq_factorial_mul_inclOp, ← inclOp_castPSet (by omega : k + (s - k) = s) v S,
        congrFun hv _, Pi.zero_apply, mul_zero]
      rfl
    have h2 : iterUp n k (n - 2 * k) v = 0 := by
      funext U
      rw [iterUp_congr (by omega : n - 2 * k = (s - k) + (n - k - s)) v U,
        iterUp_add_steps, h1, iterUp_zero]
      rfl
    exact iterUp_lefschetz_injective n k (by omega) v h2
  have hdiff : inclOp n k s (fun T => v₁ T - v₂ T) = 0 := by
    funext S
    have hS := congrFun hEq S
    unfold inclOp at hS ⊢
    have hsub :
        (∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
            if T.1 ⊆ S.1 then v₁ T - v₂ T else 0) =
          (∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              if T.1 ⊆ S.1 then v₁ T else 0) -
          (∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              if T.1 ⊆ S.1 then v₂ T else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    rw [hsub, hS, sub_self]
    rfl
  have hz := hker _ hdiff
  funext T
  exact sub_eq_zero.mp (congrFun hz T)

private theorem listPDeriv_zero_poly {n : Nat} {F : Type} [CommSemiring F] :
    ∀ l : List (Fin n), listPDeriv l (0 : MvPolynomial (Fin n) F) = 0
  | [] => rfl
  | a :: tl => by change MvPolynomial.pderiv a (listPDeriv tl 0) = 0; rw [listPDeriv_zero_poly tl, map_zero]

private theorem pderiv_listPDeriv_comm {n : Nat} {F : Type} [CommSemiring F] (a : Fin n) :
    ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) F),
      MvPolynomial.pderiv a (listPDeriv l q) = listPDeriv l (MvPolynomial.pderiv a q)
  | [], _ => rfl
  | b :: tl, q => by
      change MvPolynomial.pderiv a (MvPolynomial.pderiv b (listPDeriv tl q)) =
        MvPolynomial.pderiv b (listPDeriv tl (MvPolynomial.pderiv a q))
      rw [pderiv_comm, pderiv_listPDeriv_comm a tl q]

private theorem listPDeriv_esymmOn_eq_zero_of_bad {n : Nat} {F : Type} [CommSemiring F] :
    ∀ (l : List (Fin n)) (U : Finset (Fin n)) (d : Nat),
      (¬ l.Nodup ∨ ∃ x ∈ l, x ∉ U) → listPDeriv l (esymmOn (F := F) U d) = 0
  | [], _, _, h => by
      rcases h with hnd | ⟨_, hx, _⟩
      · exact absurd List.nodup_nil hnd
      · cases hx
  | a :: tl, U, d, h => by
      change MvPolynomial.pderiv a (listPDeriv tl (esymmOn U d)) = 0
      by_cases ha_mem : a ∈ tl
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_mem
        have hperm : (a :: (l₁ ++ a :: l₂)).Perm (a :: a :: (l₁ ++ l₂)) :=
          List.Perm.cons a List.perm_middle
        have hstep : MvPolynomial.pderiv a (listPDeriv (l₁ ++ a :: l₂) (esymmOn (F := F) U d)) =
            listPDeriv (a :: (l₁ ++ a :: l₂)) (esymmOn U d) := rfl
        rw [hstep, listPDeriv_perm hperm]
        change MvPolynomial.pderiv a (MvPolynomial.pderiv a (listPDeriv (l₁ ++ l₂) (esymmOn U d))) = 0
        rw [pderiv_listPDeriv_comm, pderiv_listPDeriv_comm]
        by_cases haU : a ∈ U
        · cases d with
          | zero =>
              have h0 : MvPolynomial.pderiv a (esymmOn (F := F) U 0) = 0 := by simp
              rw [h0, map_zero, listPDeriv_zero_poly]
          | succ d' =>
              rw [pderiv_esymmOn_of_mem haU d',
                pderiv_esymmOn_of_notMem (Finset.notMem_erase a U) d', listPDeriv_zero_poly]
        · rw [pderiv_esymmOn_of_notMem haU d, map_zero, listPDeriv_zero_poly]
      · by_cases haU : a ∈ U
        · rcases h with hnd | ⟨x, hx, hxU⟩
          · rw [List.nodup_cons] at hnd
            have htl_nd : ¬ tl.Nodup := fun htl => hnd ⟨ha_mem, htl⟩
            rw [listPDeriv_esymmOn_eq_zero_of_bad tl U d (Or.inl htl_nd), map_zero]
          · rcases List.mem_cons.mp hx with rfl | hxtl
            · exact absurd haU hxU
            · rw [listPDeriv_esymmOn_eq_zero_of_bad tl U d (Or.inr ⟨x, hxtl, hxU⟩), map_zero]
        · rw [pderiv_listPDeriv_comm, pderiv_esymmOn_of_notMem haU d, listPDeriv_zero_poly]

private theorem tuplePDeriv_eq_listPDeriv_ofFn {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → (f : MvPolynomial (Fin n) F) →
      tuplePDeriv w f = listPDeriv (List.ofFn w) f
  | 0, _, _ => rfl
  | _ + 1, w, f => by
      rw [tuplePDeriv_succ, List.ofFn_succ]
      change MvPolynomial.pderiv (w 0) (tuplePDeriv (fun j => w j.succ) f) =
        MvPolynomial.pderiv (w 0) (listPDeriv (List.ofFn fun j => w j.succ) f)
      rw [tuplePDeriv_eq_listPDeriv_ofFn]

private theorem tuplePDeriv_esymmOn_mem_span {F : Type} [Field F] {n : Nat}
    (U : Finset (Fin n)) (d k : Nat) (w : Fin k → Fin n) :
    tuplePDeriv w (esymmOn (F := F) U d) ∈
      Submodule.span F (Set.range fun T : ↥(U.powersetCard k) =>
        subsetPDeriv T.1 (esymmOn (F := F) U d)) := by
  classical
  rw [tuplePDeriv_eq_listPDeriv_ofFn]
  set l : List (Fin n) := List.ofFn w
  by_cases hgood : l.Nodup ∧ ∀ x ∈ l, x ∈ U
  · let T : Finset (Fin n) := l.toFinset
    have hTsub : T ⊆ U := fun x hx => hgood.2 x (List.mem_toFinset.mp hx)
    have hTcard : T.card = k := by
      rw [List.toFinset_card_of_nodup hgood.1]
      exact List.length_ofFn
    have hperm : l.Perm (T.sort (· ≤ ·)) := by
      refine (List.perm_ext_iff_of_nodup hgood.1 (Finset.sort_nodup _ _)).mpr fun x => ?_
      simp [T, Finset.mem_sort]
    rw [listPDeriv_perm hperm]
    exact Submodule.subset_span
      ⟨⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩, rfl⟩
  · have hbad : ¬ l.Nodup ∨ ∃ x ∈ l, x ∉ U := by
      by_contra hnot
      push Not at hnot
      exact hgood hnot
    rw [listPDeriv_esymmOn_eq_zero_of_bad l U d hbad]
    exact Submodule.zero_mem _

/-- Upper bound `pdDimEq F k (MvPolynomial.esymm (Fin n) F d) ≤ Nat.choose n k` over every `[Field F]`. -/
theorem esym_pdDimEq_le_choose (F : Type) [Field F] (n d k : Nat) :
    pdDimEq F k (MvPolynomial.esymm (Fin n) F d) ≤ Nat.choose n k := by
  classical
  let spanS : Submodule F (MvPolynomial (Fin n) F) :=
    Submodule.span F (Set.range fun T : ↥((Finset.univ : Finset (Fin n)).powersetCard k) =>
      subsetPDeriv T.1 (esymmOn (F := F) Finset.univ d))
  have hle : pdSpaceEq F k (MvPolynomial.esymm (Fin n) F d) ≤ spanS := by
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rw [← esymmOn_univ]
    exact tuplePDeriv_esymmOn_mem_span Finset.univ d k w
  have : Module.Finite F spanS := Module.Finite.span_of_finite F (Set.finite_range _)
  calc pdDimEq F k (MvPolynomial.esymm (Fin n) F d)
      ≤ Module.finrank F spanS := Submodule.finrank_mono hle
    _ ≤ (Set.range fun T : ↥((Finset.univ : Finset (Fin n)).powersetCard k) =>
          subsetPDeriv T.1 (esymmOn (F := F) Finset.univ d)).toFinset.card :=
        finrank_span_le_card _
    _ = Fintype.card (Set.range fun T : ↥((Finset.univ : Finset (Fin n)).powersetCard k) =>
          subsetPDeriv T.1 (esymmOn (F := F) Finset.univ d)) := Set.toFinset_card _
    _ ≤ Fintype.card ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
        Fintype.card_range_le _
    _ = Nat.choose n k := by simp

/-- **Exact Characteristic-Zero Full-Rank Theorem (`esym_pdDimEq_eq_choose_charZero`):**
Over every `[Field F] [CharZero F]` and all `2 * k ≤ d ≤ n`:
`pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n k`. -/
theorem esym_pdDimEq_eq_choose_charZero (F : Type) [Field F] [CharZero F] {n d k : Nat}
    (h2k : 2 * k ≤ d) (hdn : d ≤ n) :
    pdDimEq F k (MvPolynomial.esymm (Fin n) F d) = Nat.choose n k := by
  classical
  refine le_antisymm (esym_pdDimEq_le_choose F n d k) ?_
  let g : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → MvPolynomial (Fin n) F :=
    fun T => subsetPDeriv T.1 (MvPolynomial.esymm (Fin n) F d)
  have hmem : ∀ T : ↥((Finset.univ : Finset (Fin n)).powersetCard k),
      g T ∈ pdSpaceEq F k (MvPolynomial.esymm (Fin n) F d) :=
    fun T => subsetPDeriv_mem_pdSpaceEq (Finset.mem_powersetCard.mp T.2).2 _
  have hli : LinearIndependent F g := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    set s : Nat := n - (d - k)
    have hks : k ≤ s := by omega
    have hsn : s + k ≤ n := by omega
    have hincl_zero : inclOp n k s c = 0 := by
      funext S
      let R : Finset (Fin n) := Finset.univ \ S.1
      have hRcard : R.card = d - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, (Finset.mem_powersetCard.mp S.2).2]
        omega
      have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (subsetMono R)) hsum
      rw [MvPolynomial.coeff_sum] at hcoeff
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
      have hterm : ∀ T : ↥((Finset.univ : Finset (Fin n)).powersetCard k),
          (c T • g T).coeff (subsetMono R) = if T.1 ⊆ S.1 then c T else 0 := by
        intro T
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        dsimp only [g]
        rw [← esymmOn_univ, subsetPDeriv_esymmOn T.1 Finset.univ (Finset.subset_univ _) d (by
          rw [(Finset.mem_powersetCard.mp T.2).2]; omega),
          (Finset.mem_powersetCard.mp T.2).2, esymmOn_coeff_subsetMono]
        have hiff : (R ⊆ Finset.univ \ T.1 ∧ R.card = d - k) ↔ T.1 ⊆ S.1 := by
          constructor
          · rintro ⟨hsub, _⟩ x hxT
            by_contra hxS
            have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
            exact (Finset.mem_sdiff.mp (hsub hxR)).2 hxT
          · intro hTS
            refine ⟨?_, hRcard⟩
            intro x hxR
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
              fun hxT => (Finset.mem_sdiff.mp hxR).2 (hTS hxT)⟩
        by_cases hTS : T.1 ⊆ S.1
        · have h1 := hiff.mpr hTS
          simp [h1, hTS]
        · have h1 : ¬ (R ⊆ Finset.univ \ T.1 ∧ R.card = d - k) := fun h => hTS (hiff.mp h)
          simp [h1, hTS]
      have hsum_eq : (∑ T : ↥((Finset.univ : Finset (Fin n)).powersetCard k),
          (c T • g T).coeff (subsetMono R)) = inclOp n k s c S := by
        unfold inclOp
        have huniv : (Finset.univ : Finset ↥((Finset.univ : Finset (Fin n)).powersetCard k)) =
            ((Finset.univ : Finset (Fin n)).powersetCard k).attach := by
          ext x; simp
        rw [huniv]
        exact Finset.sum_congr rfl fun T _ => hterm T
      rw [← hsum_eq]
      exact hcoeff
    have hzero : c = 0 := inclOp_injective_charZero hks hsn (by
      rw [hincl_zero]; funext S; unfold inclOp; simp)
    intro T
    exact congrFun hzero T
  have hge := pdDimEq_ge_of_linearIndependent g hmem hli
  simpa using hge

/-! ## Section 4: Unconditional Exponential Homogeneous `ΣΠΣ` Lower Bounds for `ESym` -/

/-- **Nisan–Wigderson Characteristic-Free Homogeneous `ΣΠΣ` Lower Bound for `ESym_{n, d}`
(`nisan_wigderson_esym_homog_depth3_lb`):**
Over **every** field `[Field F]` of **any** characteristic, for all `1 ≤ k` and `2 * k ≤ d ≤ n`,
every homogeneous depth-3 circuit `C : HomogSigmaPiSigma F n d` computing `ESym_{n, d}` obeys
`Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤ C.size * Nat.choose d k`. -/
theorem nisan_wigderson_esym_homog_depth3_lb (F : Type) [Field F] {n d k : Nat}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ d) (hdn : d ≤ n)
    (C : HomogSigmaPiSigma F n d) (hC : C.eval = MvPolynomial.esymm (Fin n) F d) :
    Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
      C.size * Nat.choose d k := by
  have hlb := esym_pdDimEq_ge_charFree F hk h2k hdn
  have hub := homogSigmaPiSigma_pdDimEq_le F C k
  rw [hC] at hub
  exact hlb.trans hub

/-- Degree-bounded `SigmaPiSigma` (`Depth3SPS`) generalization of
`nisan_wigderson_esym_homog_depth3_lb`: holds for ANY `Depth3SPS` circuit whose product gates have
fan-in at most `d`, even with affine (non-homogeneous) linear forms. -/
theorem nisan_wigderson_esym_degBound_depth3_lb (F : Type) [Field F] {n d k : Nat}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ d) (hdn : d ≤ n)
    (C : SigmaPiSigma F n) (hD : C.HasProdDegreeBound d)
    (hC : C.toMvPoly = MvPolynomial.esymm (Fin n) F d) :
    Nat.choose (n - (d - 2 * k)) k - Nat.choose (n - (d - 2 * k)) (k - 1) ≤
      C.size * Nat.choose d k := by
  have hlb := esym_pdDimEq_ge_charFree F hk h2k hdn
  have hub := depth3SPS_pdDimEq_le_of_degBound F C hD k
  rw [hC] at hub
  exact hlb.trans hub

/-- **Nisan–Wigderson Exact Characteristic-Zero Homogeneous `ΣΠΣ` Lower Bound for `ESym_{n, d}`
(`nisan_wigderson_esym_homog_depth3_lb_charZero`):**
Over every `[Field F] [CharZero F]`, for all `2 * k ≤ d ≤ n`, every `C : HomogSigmaPiSigma F n d`
computing `ESym_{n, d}` obeys `Nat.choose n k ≤ C.size * Nat.choose d k`. -/
theorem nisan_wigderson_esym_homog_depth3_lb_charZero (F : Type) [Field F] [CharZero F]
    {n d k : Nat} (h2k : 2 * k ≤ d) (hdn : d ≤ n)
    (C : HomogSigmaPiSigma F n d) (hC : C.eval = MvPolynomial.esymm (Fin n) F d) :
    Nat.choose n k ≤ C.size * Nat.choose d k := by
  have heq := esym_pdDimEq_eq_choose_charZero F h2k hdn
  have hub := homogSigmaPiSigma_pdDimEq_le F C k
  rw [hC, heq] at hub
  exact hub

/-- Helper: single-step binomial absorption `(m + 1) * C(m, k) = (m + 1 - k) * C(m + 1, k)`. -/
private theorem choose_succ_left_mul (m k : Nat) (hkm : k ≤ m) :
    (m + 1) * Nat.choose m k = (m + 1 - k) * Nat.choose (m + 1) k := by
  have hsym1 : Nat.choose (m + 1) k = Nat.choose (m + 1) (m + 1 - k) :=
    (Nat.choose_symm (by omega)).symm
  have hsym2 : Nat.choose m k = Nat.choose m (m - k) := (Nat.choose_symm hkm).symm
  have hstep := Nat.add_one_mul_choose_eq m (m - k)
  have hsub : m - k + 1 = m + 1 - k := by omega
  rw [hsub, ← hsym1, ← hsym2] at hstep
  linarith

/-- Elementary binomial growth lemma: `2 ^ k * Nat.choose (2 * k) k ≤ Nat.choose (4 * k) k`
for all `k : Nat`. -/
theorem two_pow_mul_choose_le_choose_four_mul (k : Nat) :
    2 ^ k * Nat.choose (2 * k) k ≤ Nat.choose (4 * k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hC4 : (k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (4 * (k + 1)) (k + 1) =
          (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.choose (4 * k) k := by
        have h1 : (4 * k + 4) * Nat.choose (4 * k + 3) k = (k + 1) * Nat.choose (4 * k + 4) (k + 1) := by
          have := Nat.add_one_mul_choose_eq (4 * k + 3) k; linarith
        have h2 : (4 * k + 3) * Nat.choose (4 * k + 2) k = (3 * k + 3) * Nat.choose (4 * k + 3) k := by
          have := choose_succ_left_mul (4 * k + 2) k (by omega)
          have hsub : 4 * k + 2 + 1 - k = 3 * k + 3 := by omega
          simpa [hsub] using this
        have h3 : (4 * k + 2) * Nat.choose (4 * k + 1) k = (3 * k + 2) * Nat.choose (4 * k + 2) k := by
          have := choose_succ_left_mul (4 * k + 1) k (by omega)
          have hsub : 4 * k + 1 + 1 - k = 3 * k + 2 := by omega
          simpa [hsub] using this
        have h4 : (4 * k + 1) * Nat.choose (4 * k) k = (3 * k + 1) * Nat.choose (4 * k + 1) k := by
          have := choose_succ_left_mul (4 * k) k (by omega)
          have hsub : 4 * k + 1 - k = 3 * k + 1 := by omega
          simpa [hsub] using this
        have h4eq : 4 * (k + 1) = 4 * k + 4 := by omega
        rw [h4eq]
        calc (k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (4 * k + 4) (k + 1)
            = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * ((k + 1) * Nat.choose (4 * k + 4) (k + 1)) := by ring
          _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * ((4 * k + 4) * Nat.choose (4 * k + 3) k) := by rw [← h1]
          _ = (4 * k + 4) * (3 * k + 2) * (3 * k + 1) * ((3 * k + 3) * Nat.choose (4 * k + 3) k) := by ring
          _ = (4 * k + 4) * (3 * k + 2) * (3 * k + 1) * ((4 * k + 3) * Nat.choose (4 * k + 2) k) := by rw [← h2]
          _ = (4 * k + 4) * (4 * k + 3) * (3 * k + 1) * ((3 * k + 2) * Nat.choose (4 * k + 2) k) := by ring
          _ = (4 * k + 4) * (4 * k + 3) * (3 * k + 1) * ((4 * k + 2) * Nat.choose (4 * k + 1) k) := by rw [← h3]
          _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * ((3 * k + 1) * Nat.choose (4 * k + 1) k) := by ring
          _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * ((4 * k + 1) * Nat.choose (4 * k) k) := by rw [← h4]
          _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.choose (4 * k) k := by ring
      have hC2 : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
        have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k = (k + 1) * Nat.choose (2 * k + 2) (k + 1) := by
          have := Nat.add_one_mul_choose_eq (2 * k + 1) k; linarith
        have h2 : (2 * k + 1) * Nat.choose (2 * k) k = (k + 1) * Nat.choose (2 * k + 1) k := by
          have := choose_succ_left_mul (2 * k) k (by omega)
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          simpa [hsub] using this
        have h2eq : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2eq]
        have hmul : (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) =
            (k + 1) * ((4 * k + 2) * Nat.choose (2 * k) k) := by
          calc (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1))
              = (k + 1) * ((2 * k + 2) * Nat.choose (2 * k + 1) k) := by rw [← h1]
            _ = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) k) := by ring
            _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h2]
            _ = (k + 1) * ((4 * k + 2) * Nat.choose (2 * k) k) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul
      have hpos : 0 < (k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) := by positivity
      have hpoly : 2 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) ≤
          (4 * k + 4) * (4 * k + 3) * (4 * k + 1) := by
        have hgap : 2 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) +
            (10 * k ^ 3 + 20 * k ^ 2 + 10 * k) =
            (4 * k + 4) * (4 * k + 3) * (4 * k + 1) := by ring
        omega
      have hmul :
          (k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            (2 ^ (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ≤
          (k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            Nat.choose (4 * (k + 1)) (k + 1) := by
        rw [hC4, Nat.pow_succ]
        calc (k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              (2 ^ k * 2 * Nat.choose (2 * (k + 1)) (k + 1))
            = 2 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              (2 ^ k * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1))) := by ring
          _ = 2 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              (2 ^ k * ((4 * k + 2) * Nat.choose (2 * k) k)) := by rw [hC2]
          _ = (2 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1)) * (4 * k + 2) *
              (2 ^ k * Nat.choose (2 * k) k) := by ring
          _ ≤ ((4 * k + 4) * (4 * k + 3) * (4 * k + 1)) * (4 * k + 2) *
              (2 ^ k * Nat.choose (2 * k) k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly)
          _ ≤ ((4 * k + 4) * (4 * k + 3) * (4 * k + 1)) * (4 * k + 2) *
              Nat.choose (4 * k) k := Nat.mul_le_mul_left _ ih
          _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.choose (4 * k) k := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem choose_le_two_mul_ballot {m k : Nat} (hk : 1 ≤ k) (h3k : 3 * k ≤ m) :
    Nat.choose m k ≤ 2 * (Nat.choose m k - Nat.choose m (k - 1)) := by
  have hrec : Nat.choose m k * k = Nat.choose m (k - 1) * (m - (k - 1)) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa [Nat.mul_comm] using Nat.choose_succ_right_eq m k'
  have hle : 2 * Nat.choose m (k - 1) ≤ Nat.choose m k := by
    have hmul : k * (2 * Nat.choose m (k - 1)) ≤ k * Nat.choose m k := by
      calc k * (2 * Nat.choose m (k - 1))
          = Nat.choose m (k - 1) * (2 * k) := by ring
        _ ≤ Nat.choose m (k - 1) * (m - (k - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = Nat.choose m k * k := hrec.symm
        _ = k * Nat.choose m k := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

/-- **Unconditional Exponential Homogeneous `ΣΠΣ` Lower Bound for `ESym_{2d, d}` over EVERY Field
(`nisan_wigderson_esym_half_deg_exp_lb`):**
For every `[Field F]` of any characteristic and every `d ≥ 2`, every homogeneous depth-3 circuit
`C : HomogSigmaPiSigma F (2 * d) d` computing `MvPolynomial.esymm (Fin (2 * d)) F d` obeys
`2 ^ (d / 2) ≤ 2 * C.size` (and hence `2 ^ (d / 2 - 1) ≤ C.size`). -/
theorem nisan_wigderson_esym_half_deg_exp_lb (F : Type) [Field F] {d : Nat} (hd : 2 ≤ d)
    (C : HomogSigmaPiSigma F (2 * d) d) (hC : C.eval = MvPolynomial.esymm (Fin (2 * d)) F d) :
    2 ^ (d / 2) ≤ 2 * C.size ∧ 2 ^ (d / 2 - 1) ≤ C.size := by
  set k : Nat := d / 2
  have hk : 1 ≤ k := by omega
  have h2k : 2 * k ≤ d := by omega
  have hdn : d ≤ 2 * d := by omega
  have hlb := nisan_wigderson_esym_homog_depth3_lb F hk h2k hdn C hC
  have hpos_ch : 0 < Nat.choose d k := Nat.choose_pos (by omega)
  have h2C : 2 ^ k ≤ 2 * C.size := by
    rcases Nat.even_or_odd d with ⟨j, hdj⟩ | ⟨j, hdj⟩
    · have hd2k : d = 2 * k := by omega
      have hm_eq : 2 * d - (d - 2 * k) = 4 * k := by omega
      have hcd : Nat.choose d k = Nat.choose (2 * k) k := by rw [hd2k]
      rw [hm_eq, hcd] at hlb
      have hbal := choose_le_two_mul_ballot hk (m := 4 * k) (by omega)
      have hgrow := two_pow_mul_choose_le_choose_four_mul k
      have hmul : 2 ^ k * Nat.choose (2 * k) k ≤ (2 * C.size) * Nat.choose (2 * k) k := by
        calc 2 ^ k * Nat.choose (2 * k) k
            ≤ Nat.choose (4 * k) k := hgrow
          _ ≤ 2 * (Nat.choose (4 * k) k - Nat.choose (4 * k) (k - 1)) := hbal
          _ ≤ 2 * (C.size * Nat.choose (2 * k) k) := Nat.mul_le_mul_left 2 hlb
          _ = (2 * C.size) * Nat.choose (2 * k) k := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by rw [← hcd]; exact hpos_ch)
    · have hd2k : d = 2 * k + 1 := by omega
      have hm_eq : 2 * d - (d - 2 * k) = 4 * k + 1 := by omega
      have hcd : Nat.choose d k = Nat.choose (2 * k + 1) k := by rw [hd2k]
      rw [hm_eq, hcd] at hlb
      have hbal_odd : (3 * k + 2) * (Nat.choose (4 * k + 1) k - Nat.choose (4 * k + 1) (k - 1)) =
          (2 * k + 2) * Nat.choose (4 * k + 1) k := by
        have hrec : Nat.choose (4 * k + 1) k * k = Nat.choose (4 * k + 1) (k - 1) * (3 * k + 2) := by
          have hk1 : (k - 1) + 1 = k := by omega
          have h := Nat.choose_succ_right_eq (4 * k + 1) (k - 1)
          have hsub : 4 * k + 1 - (k - 1) = 3 * k + 2 := by omega
          rw [hk1, hsub] at h
          exact h
        have hle : Nat.choose (4 * k + 1) (k - 1) ≤ Nat.choose (4 * k + 1) k := by
          have : k * Nat.choose (4 * k + 1) (k - 1) ≤ k * Nat.choose (4 * k + 1) k := by nlinarith
          exact Nat.le_of_mul_le_mul_left this (by omega)
        zify [hle]
        have hrecZ : (Nat.choose (4 * k + 1) k : Int) * (k : Int) =
            (Nat.choose (4 * k + 1) (k - 1) : Int) * (3 * (k : Int) + 2) := by exact_mod_cast hrec
        linarith
      have hodd_grow : ∀ t : Nat,
          2 ^ (t + 1) * (3 * (t + 1) + 2) * Nat.choose (2 * (t + 1) + 1) (t + 1) ≤
            4 * ((t + 1) + 1) * Nat.choose (4 * (t + 1) + 1) (t + 1) := by
        intro t
        induction t with
        | zero => decide
        | succ t iht =>
            set m : Nat := t + 1
            have h2step : (m + 2) * Nat.choose (2 * m + 3) (m + 1) =
                2 * (2 * m + 3) * Nat.choose (2 * m + 1) m := by
              have h1 := choose_succ_left_mul (2 * m + 2) (m + 1) (by omega)
              have h2 := Nat.choose_succ_right_eq (2 * m + 2) m
              have hs1 : 2 * m + 2 + 1 - (m + 1) = m + 2 := by omega
              have hs2 : 2 * m + 2 - m = m + 2 := by omega
              rw [hs1] at h1
              rw [hs2] at h2
              have h3 : (m + 2) * ((m + 1) * Nat.choose (2 * m + 3) (m + 1)) =
                  (m + 1) * (2 * (2 * m + 3) * Nat.choose (2 * m + 1) m) := by
                have h4 := choose_succ_left_mul (2 * m + 1) m (by omega)
                have hs3 : 2 * m + 1 + 1 - m = m + 2 := by omega
                rw [hs3] at h4
                have hA : (m + 2) * Nat.choose (2 * m + 3) (m + 1) =
                    (2 * m + 3) * Nat.choose (2 * m + 2) (m + 1) := h1.symm
                have hB : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
                    Nat.choose (2 * m + 2) m * (m + 2) := h2
                have hC : (m + 2) * Nat.choose (2 * m + 2) m =
                    (2 * m + 2) * Nat.choose (2 * m + 1) m := h4.symm
                nlinarith
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1)
                (by linarith)
            have h4step : (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * Nat.choose (4 * m + 5) (m + 1) =
                4 * (4 * m + 5) * (4 * m + 3) * (4 * m + 2) * Nat.choose (4 * m + 1) m := by
              have ha : (3 * m + 4) * Nat.choose (4 * m + 5) (m + 1) =
                  (4 * m + 5) * Nat.choose (4 * m + 4) (m + 1) := by
                have h := choose_succ_left_mul (4 * m + 4) (m + 1) (by omega)
                have hs : 4 * m + 4 + 1 - (m + 1) = 3 * m + 4 := by omega
                simpa [hs] using h.symm
              have hb : (3 * m + 3) * Nat.choose (4 * m + 4) (m + 1) =
                  (4 * m + 4) * Nat.choose (4 * m + 3) (m + 1) := by
                have h := choose_succ_left_mul (4 * m + 3) (m + 1) (by omega)
                have hs : 4 * m + 3 + 1 - (m + 1) = 3 * m + 3 := by omega
                simpa [hs] using h.symm
              have hc : (3 * m + 2) * Nat.choose (4 * m + 3) (m + 1) =
                  (4 * m + 3) * Nat.choose (4 * m + 2) (m + 1) := by
                have h := choose_succ_left_mul (4 * m + 2) (m + 1) (by omega)
                have hs : 4 * m + 2 + 1 - (m + 1) = 3 * m + 2 := by omega
                simpa [hs] using h.symm
              have hd : Nat.choose (4 * m + 2) (m + 1) * (m + 1) =
                  Nat.choose (4 * m + 2) m * (3 * m + 2) := by
                have h := Nat.choose_succ_right_eq (4 * m + 2) m
                have hs : 4 * m + 2 - m = 3 * m + 2 := by omega
                simpa [hs] using h
              have he : (3 * m + 2) * Nat.choose (4 * m + 2) m =
                  (4 * m + 2) * Nat.choose (4 * m + 1) m := by
                have h := choose_succ_left_mul (4 * m + 1) m (by omega)
                have hs : 4 * m + 1 + 1 - m = 3 * m + 2 := by omega
                simpa [hs] using h.symm
              have hmul_m1 : (m + 1) * ((3 * m + 4) * (3 * m + 3) * (3 * m + 2) *
                  Nat.choose (4 * m + 5) (m + 1)) =
                  (m + 1) * (4 * (4 * m + 5) * (4 * m + 3) * (4 * m + 2) *
                  Nat.choose (4 * m + 1) m) := by
                calc (m + 1) * ((3 * m + 4) * (3 * m + 3) * (3 * m + 2) *
                        Nat.choose (4 * m + 5) (m + 1))
                    = (m + 1) * (3 * m + 3) * (3 * m + 2) *
                        ((3 * m + 4) * Nat.choose (4 * m + 5) (m + 1)) := by ring
                  _ = (m + 1) * (3 * m + 3) * (3 * m + 2) *
                        ((4 * m + 5) * Nat.choose (4 * m + 4) (m + 1)) := by rw [ha]
                  _ = (m + 1) * (4 * m + 5) * (3 * m + 2) *
                        ((3 * m + 3) * Nat.choose (4 * m + 4) (m + 1)) := by ring
                  _ = (m + 1) * (4 * m + 5) * (3 * m + 2) *
                        ((4 * m + 4) * Nat.choose (4 * m + 3) (m + 1)) := by rw [hb]
                  _ = (m + 1) * (4 * m + 5) * (4 * m + 4) *
                        ((3 * m + 2) * Nat.choose (4 * m + 3) (m + 1)) := by ring
                  _ = (m + 1) * (4 * m + 5) * (4 * m + 4) *
                        ((4 * m + 3) * Nat.choose (4 * m + 2) (m + 1)) := by rw [hc]
                  _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) *
                        (Nat.choose (4 * m + 2) (m + 1) * (m + 1)) := by ring
                  _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) *
                        (Nat.choose (4 * m + 2) m * (3 * m + 2)) := by rw [hd]
                  _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) *
                        ((3 * m + 2) * Nat.choose (4 * m + 2) m) := by ring
                  _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) *
                        ((4 * m + 2) * Nat.choose (4 * m + 1) m) := by rw [he]
                  _ = (m + 1) * (4 * (4 * m + 5) * (4 * m + 3) * (4 * m + 2) *
                        Nat.choose (4 * m + 1) m) := by ring
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) hmul_m1
            have hpoly : (3 * m + 5) * (2 * m + 3) * (m + 1) * (3 * m + 4) * (3 * m + 3) ≤
                (m + 2) * (m + 2) * (4 * m + 5) * (4 * m + 3) * (4 * m + 2) := by
              have hgap : (3 * (t + 1) + 5) * (2 * (t + 1) + 3) * ((t + 1) + 1) *
                    (3 * (t + 1) + 4) * (3 * (t + 1) + 3) +
                    (42 + 588 * t + 858 * t ^ 2 + 477 * t ^ 3 + 115 * t ^ 4 + 10 * t ^ 5) =
                  ((t + 1) + 2) * ((t + 1) + 2) * (4 * (t + 1) + 5) * (4 * (t + 1) + 3) *
                    (4 * (t + 1) + 2) := by ring
              exact Nat.le.intro hgap
            have hfac : 0 < (m + 2) * (m + 1) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2) := by
              have h1 : 0 < m + 2 := by omega
              have h2 : 0 < m + 1 := by omega
              have h3 : 0 < 3 * m + 4 := by omega
              have h4 : 0 < 3 * m + 3 := by omega
              have h5 : 0 < 3 * m + 2 := by omega
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5
            have hmul :
                (m + 2) * (m + 1) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2) *
                  (2 ^ (m + 1) * (3 * (m + 1) + 2) * Nat.choose (2 * (m + 1) + 1) (m + 1)) ≤
                (m + 2) * (m + 1) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2) *
                  (4 * ((m + 1) + 1) * Nat.choose (4 * (m + 1) + 1) (m + 1)) := by
              have h2eq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
              have h4eq : 4 * (m + 1) + 1 = 4 * m + 5 := by omega
              rw [h2eq, h4eq, Nat.pow_succ]
              calc (m + 2) * (m + 1) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2) *
                      (2 ^ m * 2 * (3 * (m + 1) + 2) * Nat.choose (2 * m + 3) (m + 1))
                  = 2 * (3 * m + 5) * (m + 1) * (3 * m + 4) * (3 * m + 3) *
                      (2 ^ m * (3 * m + 2) * ((m + 2) * Nat.choose (2 * m + 3) (m + 1))) := by ring
                _ = 2 * (3 * m + 5) * (m + 1) * (3 * m + 4) * (3 * m + 3) *
                      (2 ^ m * (3 * m + 2) * (2 * (2 * m + 3) * Nat.choose (2 * m + 1) m)) := by
                        rw [h2step]
                _ = 4 * ((3 * m + 5) * (2 * m + 3) * (m + 1) * (3 * m + 4) * (3 * m + 3)) *
                      (2 ^ m * (3 * m + 2) * Nat.choose (2 * m + 1) m) := by ring
                _ ≤ 4 * ((m + 2) * (m + 2) * (4 * m + 5) * (4 * m + 3) * (4 * m + 2)) *
                      (2 ^ m * (3 * m + 2) * Nat.choose (2 * m + 1) m) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
                _ ≤ 4 * ((m + 2) * (m + 2) * (4 * m + 5) * (4 * m + 3) * (4 * m + 2)) *
                      (4 * (m + 1) * Nat.choose (4 * m + 1) m) :=
                        Nat.mul_le_mul_left _ iht
                _ = 4 * (m + 2) * (m + 2) * (m + 1) *
                      (4 * (4 * m + 5) * (4 * m + 3) * (4 * m + 2) * Nat.choose (4 * m + 1) m) := by
                        ring
                _ = 4 * (m + 2) * (m + 2) * (m + 1) *
                      ((3 * m + 4) * (3 * m + 3) * (3 * m + 2) * Nat.choose (4 * m + 5) (m + 1)) := by
                        rw [← h4step]
                _ = (m + 2) * (m + 1) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2) *
                      (4 * ((m + 1) + 1) * Nat.choose (4 * m + 5) (m + 1)) := by ring
            exact Nat.le_of_mul_le_mul_left hmul hfac
      have hgrow_k : 2 ^ k * (3 * k + 2) * Nat.choose (2 * k + 1) k ≤
          4 * (k + 1) * Nat.choose (4 * k + 1) k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        simpa [← hk_eq] using hodd_grow (k - 1)
      have hfac_pos : 0 < (3 * k + 2) * Nat.choose (2 * k + 1) k := by
        have hc : 0 < Nat.choose (2 * k + 1) k := by rw [← hcd]; exact hpos_ch
        exact Nat.mul_pos (by omega) hc
      have hmul :
          (3 * k + 2) * Nat.choose (2 * k + 1) k * 2 ^ k ≤
          (3 * k + 2) * Nat.choose (2 * k + 1) k * (2 * C.size) := by
        calc (3 * k + 2) * Nat.choose (2 * k + 1) k * 2 ^ k
            = 2 ^ k * (3 * k + 2) * Nat.choose (2 * k + 1) k := by ring
          _ ≤ 4 * (k + 1) * Nat.choose (4 * k + 1) k := hgrow_k
          _ = 2 * ((2 * k + 2) * Nat.choose (4 * k + 1) k) := by ring
          _ = 2 * ((3 * k + 2) * (Nat.choose (4 * k + 1) k - Nat.choose (4 * k + 1) (k - 1))) := by
                rw [← hbal_odd]
          _ ≤ 2 * ((3 * k + 2) * (C.size * Nat.choose (2 * k + 1) k)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (3 * k + 2) hlb)
          _ = (3 * k + 2) * Nat.choose (2 * k + 1) k * (2 * C.size) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hfac_pos
  refine ⟨h2C, ?_⟩
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- **Exact Characteristic-Zero Exponential Bound for `ESym_{4k, 2k}`:**
Over every `[Field F] [CharZero F]`, every homogeneous `ΣΠΣ` circuit computing `ESym_{4k, 2k}`
satisfies `2 ^ k ≤ C.size`. -/
theorem nisan_wigderson_esym_even_exp_lb_charZero (F : Type) [Field F] [CharZero F] (k : Nat)
    (C : HomogSigmaPiSigma F (4 * k) (2 * k))
    (hC : C.eval = MvPolynomial.esymm (Fin (4 * k)) F (2 * k)) :
    2 ^ k ≤ C.size := by
  have hlb := nisan_wigderson_esym_homog_depth3_lb_charZero F (le_refl (2 * k)) (by omega) C hC
  have hgrow := two_pow_mul_choose_le_choose_four_mul k
  have hpos : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (hgrow.trans hlb) hpos

/-! ## Section 5: Ben-Or's `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound & Homogenization Separation -/

/-- Generating polynomial identity: `MvPolynomial.esymm (Fin n) F d` is the `T^d`-coefficient of
`∏ i : Fin n, (1 + C (X i) * T)` in `(MvPolynomial (Fin n) F)[X]`. -/
theorem esymm_eq_prod_one_add_X_coeff (F : Type) [CommSemiring F] (n d : Nat) :
    MvPolynomial.esymm (Fin n) F d =
      (∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F) * Polynomial.X)).coeff d := by
  classical
  have hexp :
      (∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F) * Polynomial.X)) =
        ∑ S : Finset (Fin n),
          Polynomial.C (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F)) *
            Polynomial.X ^ S.card := by
    have hcomm :
        (∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F) * Polynomial.X)) =
        ∏ i : Fin n, (Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F) * Polynomial.X + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  rw [hexp, Polynomial.finsetSum_coeff, ← esymmOn_univ, esymmOn]
  have hterm : ∀ S : Finset (Fin n),
      (Polynomial.C (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F)) *
          Polynomial.X ^ S.card).coeff d =
        if S.card = d then ∏ i ∈ S, MvPolynomial.X i else 0 := by
    intro S
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : d = S.card
    · subst h; simp
    · have h' : S.card ≠ d := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp [Finset.mem_powersetCard]

/-- **General `[Field F]` Lagrange Coefficient Extraction into `MvPolynomial (Fin n) F`:**
Given `N` distinct field points `α : Fin N → F` and any univariate polynomial
`P : Polynomial (MvPolynomial (Fin n) F)` of degree `< N`, its `d`-th coefficient is the
`F`-linear combination of evaluations `P.eval (MvPolynomial.C (α j))` weighted by
`(Lagrange.basis Finset.univ α j).coeff d`. -/
theorem lagrange_coeff_extract_mvPoly {F : Type} [Field F] {n N : Nat}
    (α : Fin N → F) (hα : Function.Injective α)
    (P : Polynomial (MvPolynomial (Fin n) F)) (hdeg : P.degree < (N : WithBot ℕ)) (d : Nat) :
    P.coeff d =
      ∑ j : Fin N,
        MvPolynomial.C ((Lagrange.basis Finset.univ α j).coeff d) *
          P.eval (MvPolynomial.C (α j)) := by
  classical
  let R := MvPolynomial (Fin n) F
  let Q : Polynomial R :=
    ∑ j : Fin N, Polynomial.C (P.eval (MvPolynomial.C (α j))) *
      (Lagrange.basis Finset.univ α j).map (MvPolynomial.C : F →+* R)
  have hQ_deg : Q.degree < (N : WithBot ℕ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hQ0 : Q = 0 := by simp [Q]
      rw [hQ0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 0
    · have hQ_le : Q.degree ≤ ((N - 1 : Nat) : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (Polynomial.degree_mul_le _ _).trans ?_
        have hC : (Polynomial.C (P.eval (MvPolynomial.C (α j)))).degree ≤ 0 := Polynomial.degree_C_le
        have hb : ((Lagrange.basis Finset.univ α j).map (MvPolynomial.C : F →+* R)).degree ≤
            ((N - 1 : Nat) : WithBot ℕ) := by
          refine Polynomial.degree_map_le.trans ?_
          have hcard : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
          have hdb := Lagrange.degree_basis (s := (Finset.univ : Finset (Fin N))) (v := α)
            hα.injOn (Finset.mem_univ j)
          rw [hcard] at hdb
          exact hdb.le
        calc (Polynomial.C (P.eval (MvPolynomial.C (α j)))).degree +
              ((Lagrange.basis Finset.univ α j).map (MvPolynomial.C : F →+* R)).degree
            ≤ 0 + ((N - 1 : Nat) : WithBot ℕ) := add_le_add hC hb
          _ = ((N - 1 : Nat) : WithBot ℕ) := zero_add _
      exact lt_of_le_of_lt hQ_le (by exact_mod_cast (by omega : N - 1 < N))
  have hPQ_eval : ∀ i : Fin N, (P - Q).eval (MvPolynomial.C (α i)) = 0 := by
    intro i
    rw [Polynomial.eval_sub, sub_eq_zero]
    symm
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Lagrange.eval_basis_self hα.injOn (Finset.mem_univ i), map_one, mul_one]
    · intro j _ hji
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), map_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hPQ_zero : P - Q = 0 := by
    by_contra hne
    have hdeg_diff : (P - Q).degree < (N : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_sub_le P Q) (max_lt hdeg hQ_deg)
    have hnat_lt : (P - Q).natDegree < N := by
      have := Polynomial.degree_eq_natDegree hne
      rw [this] at hdeg_diff
      exact WithBot.coe_lt_coe.mp hdeg_diff
    have hroots_sub : (Finset.univ.image fun i : Fin N => MvPolynomial.C (α i)).val ⊆ (P - Q).roots := by
      intro r hr
      rw [Finset.mem_val, Finset.mem_image] at hr
      obtain ⟨i, _, rfl⟩ := hr
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hPQ_eval i
    have hcard_le : (Finset.univ.image fun i : Fin N => (MvPolynomial.C (α i) : R)).card ≤
        (P - Q).roots.card := by
      have hnd : (Finset.univ.image fun i : Fin N => (MvPolynomial.C (α i) : R)).val.Nodup :=
        Finset.nodup _
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hroots_sub)
    have himg_card : (Finset.univ.image fun i : Fin N => (MvPolynomial.C (α i) : R)).card = N := by
      rw [Finset.card_image_of_injective _ (fun i j h => hα (MvPolynomial.C_injective (Fin n) F h)),
        Finset.card_univ, Fintype.card_fin]
    have hroot_ub : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  have hPQ : P = Q := sub_eq_zero.mp hPQ_zero
  conv_lhs => rw [hPQ]
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_map, mul_comm]

/-- **Ben-Or's Explicit Non-Homogeneous Depth-3 (`ΣΠΣ`) Circuit for `ESym_{n, d}`:**
Given any `n + 1` distinct field elements `α : Fin (n + 1) → F`, produces a `SigmaPiSigma F n`
circuit of top fan-in `n + 1` and product fan-in `n` whose `j`-th product gate is
`((Lagrange.basis univ α j).coeff d) * ∏ i : Fin n, (1 + α j * X_i)`. -/
noncomputable def benOrESymCircuit {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) : SigmaPiSigma F n where
  gates := (List.finRange (n + 1)).map fun j : Fin (n + 1) =>
    ⟨(Lagrange.basis Finset.univ α j).coeff d,
      (List.finRange n).map fun i : Fin n =>
        ⟨1, fun r => if r = i then α j else 0⟩⟩

/-- Top fan-in (`size`) of `benOrESymCircuit α d` is exactly `n + 1`. -/
theorem benOrESymCircuit_size {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    (benOrESymCircuit α d).size = n + 1 := by
  simp [benOrESymCircuit, Depth3SPS.size]

/-- Every product gate of `benOrESymCircuit α d` has fan-in `n`. -/
theorem benOrESymCircuit_hasProdDegreeBound {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    (benOrESymCircuit α d).HasProdDegreeBound n := by
  intro G hG
  simp only [benOrESymCircuit, List.mem_map] at hG
  obtain ⟨j, _, rfl⟩ := hG
  simp

/-- Total gate count of `benOrESymCircuit α d` is `(n + 1) ^ 2 + 1 = O(n²)`. -/
theorem benOrESymCircuit_gateCount {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    sigmaPiSigmaGateCount (benOrESymCircuit α d) = (n + 1) ^ 2 + 1 := by
  unfold sigmaPiSigmaGateCount benOrESymCircuit
  simp only [List.length_map, List.length_finRange, List.map_map]
  have hmap : ((List.finRange (n + 1)).map
      ((fun G : Depth3ProdGate F n => G.factors.length) ∘
        fun j : Fin (n + 1) =>
          ⟨(Lagrange.basis Finset.univ α j).coeff d,
            (List.finRange n).map fun i : Fin n => ⟨1, fun r => if r = i then α j else 0⟩⟩)) =
      List.replicate (n + 1) n := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

/-- Sparse wire size of `benOrESymCircuit α d` is at most `(n + 1) * (3 * n + 1) = O(n²)`. -/
theorem benOrESymCircuit_sparseWireSize_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin (n + 1) → F) (d : Nat) :
    sigmaPiSigmaSparseWireSize (benOrESymCircuit α d) ≤ (n + 1) * (3 * n + 1) := by
  unfold sigmaPiSigmaSparseWireSize benOrESymCircuit
  simp only [List.length_map, List.length_finRange, List.map_map]
  have hlf : ∀ (j : Fin (n + 1)) (i : Fin n),
      linearFormSparseTerms (⟨1, fun r : Fin n => if r = i then α j else 0⟩ : LinearForm F n) ≤ 2 := by
    intro j i
    unfold linearFormSparseTerms
    dsimp only
    have h1 : (if (1 : F) = 0 then 0 else 1) = 1 := by simp
    have h2 : (Finset.univ.filter fun r : Fin n => (if r = i then α j else 0) ≠ 0).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun r : Fin n => (if r = i then α j else 0) ≠ 0) ⊆ {i} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [Finset.mem_singleton]
        by_contra hri
        simp [hri] at hr
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [h1]
    omega
  have hsum_le :
      ((List.finRange (n + 1)).map
          ((fun G : Depth3ProdGate F n =>
              G.factors.length + (G.factors.map linearFormSparseTerms).sum) ∘
            fun j : Fin (n + 1) =>
              ⟨(Lagrange.basis Finset.univ α j).coeff d,
                (List.finRange n).map fun i : Fin n => ⟨1, fun r => if r = i then α j else 0⟩⟩)).sum ≤
        (n + 1) * (3 * n) := by
    have hlist_le : ∀ (l : List (Fin (n + 1))),
        (l.map fun j =>
            n + (((List.finRange n).map fun i : Fin n =>
              linearFormSparseTerms (⟨1, fun r : Fin n => if r = i then α j else 0⟩ :
                LinearForm F n)).sum)).sum ≤ l.length * (3 * n) := by
      intro l
      induction l with
      | nil => simp
      | cons j tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hinner : ∀ (m : List (Fin n)),
              (m.map fun i : Fin n =>
                linearFormSparseTerms (⟨1, fun r : Fin n => if r = i then α j else 0⟩ :
                  LinearForm F n)).sum ≤ m.length * 2 := by
            intro m
            induction m with
            | nil => simp
            | cons i ms ihm =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have := hlf j i
                omega
          have h1 := hinner (List.finRange n)
          simp only [List.length_finRange] at h1
          nlinarith
    have hcomp :
        ((List.finRange (n + 1)).map
            ((fun G : Depth3ProdGate F n =>
                G.factors.length + (G.factors.map linearFormSparseTerms).sum) ∘
              fun j : Fin (n + 1) =>
                ⟨(Lagrange.basis Finset.univ α j).coeff d,
                  (List.finRange n).map fun i : Fin n => ⟨1, fun r => if r = i then α j else 0⟩⟩)) =
          (List.finRange (n + 1)).map fun j =>
            n + (((List.finRange n).map fun i : Fin n =>
              linearFormSparseTerms (⟨1, fun r : Fin n => if r = i then α j else 0⟩ :
                LinearForm F n)).sum) := by
      refine List.map_congr_left fun j _ => ?_
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    simpa [List.length_finRange] using hlist_le (List.finRange (n + 1))
  nlinarith

/-- **Correctness of Ben-Or's Non-Homogeneous `ΣΠΣ` Circuit (`benOrESymCircuit_toMvPoly`):**
Whenever `α : Fin (n + 1) → F` is injective, `(benOrESymCircuit α d).toMvPoly = MvPolynomial.esymm (Fin n) F d`. -/
theorem benOrESymCircuit_toMvPoly {F : Type} [Field F] {n : Nat}
    (α : Fin (n + 1) → F) (hα : Function.Injective α) (d : Nat) :
    (benOrESymCircuit α d).toMvPoly = MvPolynomial.esymm (Fin n) F d := by
  classical
  let P : Polynomial (MvPolynomial (Fin n) F) :=
    ∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X)
  have hdegP : P.degree < ((n + 1 : Nat) : WithBot ℕ) := by
    have hle : P.degree ≤ (n : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      calc (∑ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F) *
              Polynomial.X).degree)
          ≤ ∑ _i : Fin n, (1 : WithBot ℕ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
            · exact Polynomial.degree_one_le.trans (by exact_mod_cast (by omega : 0 ≤ 1))
            · refine (Polynomial.degree_mul_le _ _).trans ?_
              have h1 := Polynomial.degree_C_le (a := (MvPolynomial.X i : MvPolynomial (Fin n) F))
              have h2 : (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)).degree ≤ 1 :=
                Polynomial.degree_X_le
              calc (Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F)).degree +
                    (Polynomial.X : Polynomial (MvPolynomial (Fin n) F)).degree
                  ≤ 0 + 1 := add_le_add h1 h2
                _ = 1 := zero_add 1
        _ = (n : WithBot ℕ) := by simp
    exact lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self n)
  rw [esymm_eq_prod_one_add_X_coeff F n d]
  change (benOrESymCircuit α d).toMvPoly = P.coeff d
  rw [lagrange_coeff_extract_mvPoly α hα P hdegP d]
  unfold benOrESymCircuit Depth3SPS.toMvPoly
  rw [List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Depth3ProdGate.toMvPoly]
  congr 1
  rw [List.map_map, ← Fin.prod_univ_def]
  simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, LinearForm.toMvPoly, map_one]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro r _ hri; simp [hri]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- **Ben-Or's Sharp `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound (`benOr_esym_nonhomog_depth3_ub`):**
Over any `[Field F]` possessing `n + 1` distinct elements `α : Fin (n + 1) → F`, `ESym_{n, d}` is
computed by an explicit non-homogeneous `SigmaPiSigma F n` circuit of top fan-in `n + 1`, product
fan-in `n`, total gate count `(n + 1)^2 + 1`, and sparse wire size `≤ (n + 1) * (3 * n + 1)`. -/
theorem benOr_esym_nonhomog_depth3_ub {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin (n + 1) → F) (hα : Function.Injective α) (d : Nat) :
    let C := benOrESymCircuit α d
    C.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
    C.size = n + 1 ∧
    C.HasProdDegreeBound n ∧
    sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1 ∧
    sigmaPiSigmaSparseWireSize C ≤ (n + 1) * (3 * n + 1) :=
  ⟨benOrESymCircuit_toMvPoly α hα d,
   benOrESymCircuit_size α d,
   benOrESymCircuit_hasProdDegreeBound α d,
   benOrESymCircuit_gateCount α d,
   benOrESymCircuit_sparseWireSize_le α d⟩

/-- Ben-Or's `O(n²)` upper bound specialized to any characteristic-zero field `[Field F] [CharZero F]`,
using the canonical nodes `j ↦ (j.val : F)`. -/
theorem benOr_esym_nonhomog_depth3_ub_charZero (F : Type) [Field F] [CharZero F] [DecidableEq F]
    (n d : Nat) :
    ∃ C : SigmaPiSigma F n,
      C.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
      C.size = n + 1 ∧
      C.HasProdDegreeBound n ∧
      sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1 ∧
      sigmaPiSigmaSparseWireSize C ≤ (n + 1) * (3 * n + 1) := by
  let α : Fin (n + 1) → F := fun j => (j.val : F)
  have hα : Function.Injective α := fun i j h => Fin.ext (Nat.cast_injective h)
  exact ⟨benOrESymCircuit α d, benOr_esym_nonhomog_depth3_ub α hα d⟩

/-- **Unconditional Exponential Homogenization Separation at Depth 3
(`homog_vs_nonhomog_depth3_exp_sep`):**
Over every `[Field F] [CharZero F]`:
1. **Non-Homogeneous `O(d²)` Upper Bound (Ben-Or):** `ESym_{2d, d}` has an explicit non-homogeneous
   `SigmaPiSigma F (2 * d)` circuit of top fan-in `2 * d + 1`, gate count `(2 * d + 1)^2 + 1`, and
   sparse wire size `≤ (2 * d + 1) * (6 * d + 1)`.
2. **Homogeneous `2^{Ω(d)}` Lower Bound (Nisan–Wigderson):** Every homogeneous
   `HomogSigmaPiSigma F (2 * d) d` circuit (`d ≥ 2`) computing `ESym_{2d, d}` has top fan-in
   `2 ^ (d / 2 - 1) ≤ H.size` (and `2 ^ (d / 2) ≤ 2 * H.size`).
3. **Asymptotic Super-Polynomial Gap:** For every polynomial bound `c * (2 * d + 1)^p`, there
   exists `d₀` such that for all `d ≥ d₀`, every homogeneous `ΣΠΣ` circuit computing `ESym_{2d, d}`
   has top fan-in strictly exceeding `c * (2 * d + 1)^p`, whereas Ben-Or achieves `2 * d + 1`. -/
theorem homog_vs_nonhomog_depth3_exp_sep (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    (∀ d : Nat, 2 ≤ d →
      (∃ C : SigmaPiSigma F (2 * d),
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
        C.size = 2 * d + 1 ∧
        sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1 ∧
        sigmaPiSigmaSparseWireSize C ≤ (2 * d + 1) * (6 * d + 1)) ∧
      (∀ H : HomogSigmaPiSigma F (2 * d) d,
        H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
    (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
      ∀ H : HomogSigmaPiSigma F (2 * d) d,
        H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        c * (2 * d + 1) ^ p < H.size) := by
  refine ⟨fun d hd => ⟨?_, fun H hH => nisan_wigderson_esym_half_deg_exp_lb F hd H hH⟩, ?_⟩
  · obtain ⟨C, h1, h2, _, h4, h5⟩ := benOr_esym_nonhomog_depth3_ub_charZero F (2 * d) d
    exact ⟨C, h1, h2, h4, by simpa [show 3 * (2 * d) = 6 * d by omega] using h5⟩
  · intro c p
    have hexp : ∀ q : Nat, ∃ M : Nat, ∀ m ≥ M, (m + 1) ^ q < 2 ^ m := by
      intro q
      induction q with
      | zero =>
          exact ⟨1, fun m hm => by
            have hpow : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
            simp only [Nat.pow_zero, Nat.pow_one] at hpow ⊢
            omega⟩
      | succ q _ =>
          have hlin : ∀ (a b : Nat), 1 ≤ b → ∃ M : Nat, ∀ m ≥ M, a * m + 1 < 2 ^ (m / b) := by
            intro a b hb
            have hsq : ∀ t : Nat, 5 ≤ t → t * t < 2 ^ t := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => decide
              | succ t ht ih =>
                  rw [Nat.pow_succ]
                  nlinarith
            refine ⟨b * (a * b + 6) + b, fun m hm => ?_⟩
            set t : Nat := m / b
            have ht_ge : a * b + 6 ≤ t :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by
                have hle : b * (a * b + 6) ≤ b * (a * b + 6) + b := Nat.le_add_right _ _
                nlinarith)
            have hm_le : m < b * (t + 1) := by
              have hdiv := Nat.lt_div_mul_add (a := m) (b := b) (by omega)
              change m < t * b + b at hdiv
              nlinarith
            have h1 : a * m + 1 < t * t := by nlinarith
            exact h1.trans (hsq t (by omega))
          obtain ⟨M, hM⟩ := hlin 1 (q + 1) (by omega)
          refine ⟨M, fun m hm => ?_⟩
          have h1 : m + 1 < 2 ^ (m / (q + 1)) := by simpa using hM m hm
          calc (m + 1) ^ (q + 1)
              < (2 ^ (m / (q + 1))) ^ (q + 1) := Nat.pow_lt_pow_left h1 (by omega)
            _ = 2 ^ ((m / (q + 1)) * (q + 1)) := (Nat.pow_mul 2 _ _).symm
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self m (q + 1))
    obtain ⟨M, hM⟩ := hexp p
    let s : Nat := c + 4 * p + 1
    refine ⟨max 4 (2 * (M + 2 * s + 4)), fun d hd H hH => ?_⟩
    have hlb := (nisan_wigderson_esym_half_deg_exp_lb F (by omega) H hH).2
    set m : Nat := d / 2 - 1
    set m' : Nat := m - s
    have hm'_ge : M ≤ m' := by omega
    have hm_split : m = m' + s := by omega
    have h1 : (m' + 1) ^ p < 2 ^ m' := hM m' hm'_ge
    have hc_le : c ≤ 2 ^ (c + 1) := by
      have := Nat.lt_two_pow_self (n := c + 1)
      omega
    have h2d_le : 2 * d + 1 ≤ 16 * (m' + 1) := by omega
    have hscale : c * (2 * d + 1) ^ p < 2 ^ m := by
      calc c * (2 * d + 1) ^ p
          ≤ 2 ^ (c + 1) * (16 * (m' + 1)) ^ p :=
            Nat.mul_le_mul hc_le (Nat.pow_le_pow_left h2d_le p)
        _ = 2 ^ (c + 1) * (2 ^ (4 * p) * (m' + 1) ^ p) := by
            rw [Nat.mul_pow, show (16 : Nat) = 2 ^ 4 by norm_num, ← Nat.pow_mul]
        _ = 2 ^ s * (m' + 1) ^ p := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, show c + 1 + 4 * p = s by omega]
        _ < 2 ^ s * 2 ^ m' := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        _ = 2 ^ m := by rw [← Nat.pow_add, Nat.add_comm, ← hm_split]
    exact hscale.trans_le hlb

end PNP.NisanWigdersonESymDepth3LB
