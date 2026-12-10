/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACDM18ScaledHadamardRyserCore
import PNP.NonCommutativeFormulaAndABPCore
import PNP.RazShpilkaDeterministicNCPIT
import PNP.AJMRSparseAndPlusMinusRegularNCPIT
import Mathlib.Tactic.Ring

/-!
# Symmetrized Non-Commutative ABP PIT & Explicit Small-Char PHF PIT (`ACDM '18` Theorems 2 & 3)

This module formalizes **Claim 1**, **Proposition 1**, **Remark 4**, **Theorem 2**, **Lemma 6**,
**Claim 2**, and **Theorem 3** of V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha
Mukhopadhyay, *Beating Brute Force for Polynomial Identity Testing of General Depth-3 Circuits*,
ECCC `TR18-111` (`https://eccc.weizmann.ac.il/report/2018/111/`, `2018-06-04`; earlier arXiv
preprint *A Note on Polynomial Identity Testing for Depth-3 Circuits*, arXiv:1805.06692,
`https://doi.org/10.48550/arXiv.1805.06692`):

1. **Symmetrized Non-Commutative `HomogNCABP`, `Prop 1`, `Remark 4`, & `Theorem 2` (`char > d`):**
   - Lifts homogeneous linear forms and `HomogDepth3SPS R n d` gates to `NCPoly R n`, proves
     fraction-free word-coefficient extraction (`Claim 1`) and `C.toMvPoly = 0 ↔ C.symmNCPoly = 0`
     for `ringChar F = 0 ∨ d < ringChar F` (`Proposition 1`) and multilinear circuits in
     arbitrary characteristic (`Remark 4`).
   - Instantiates the noncommutative Ryser identity (`Lemma 1`) to build an explicit width-`(s · 2^d)`
     homogeneous noncommutative ABP `symmHomogNCABP C` and applies `RazShpilkaDeterministicNCPIT`
     with tightened `γ = 3` (`2^(3d) · poly(n, s, d)`, guarding `d = 0` and `s = 0`).
2. **Direct `k`-ary Monomial-Power Hadamard & Fraction-Free `Lemma 6` (`ACDM-E2`):**
   - Formalizes `allFinTuples`, `typePartList d e`, and `blockHadamardLF` (direct `k`-ary
     coordinatewise product preserving bottom linear fan-in `1`).
3. **Explicit Two-Level Prime–FKS Perfect Hash Family (`fksPrimePHF`) & `Theorem 3` (`char ≤ d`):**
   - Combines `AJMRSparseAndPlusMinusRegularNCPIT.exists_prime_not_dvd_of_lt_pow` (`p ≤ 16(K+1)^2`,
     `K = (Nat.log2 n + 1) * q.choose 2 + 1`) with 1-parameter FKS mod-`q^2` hashing for an explicit
     `(n, q)`-PHF of size `≤ (16(K+1)^2)^2 * (q^2).choose q`.
   - Builds the slot-indexed (`Fin (n * q)`) multilinear circuit `liftTypeCircuit C e` and outer
     bucket filter `phfBucketCircuit q ζ` (`[P2-ACDM18-E1-TWO-LAYER-GF2-FIX]`), proves `Theorem 3`
     (`2^(5d(log₂ d + 3)) · poly(n, s, d)`) over every `[Field F] [DecidableEq F]` (including
     `GF(2)`), and verifies explicit `GF(2)` and iterated-Hadamard regression counterexamples.
-/

set_option autoImplicit false

namespace PNP.ACDM18Depth3NonCommABPPIT

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ACDM18ScaledHadamardRyserCore

/-! ## Section 1: Non-Commutative Lifting & Word Coefficient Symmetrization (`Claim 1`) -/

/-- Non-commutative homogeneous linear form `∑ i, ncC (L i) * ncX i` in `NCPoly R n`. -/
noncomputable def homogLFToNCPoly {R : Type} [CommSemiring R] {n : Nat} (L : Fin n → R) :
    NCPoly R n :=
  ∑ i : Fin n, ncC (L i) * ncX i

/-- Abelianizing `homogLFToNCPoly L` yields `homogLFToMvPoly L`. -/
@[simp] theorem abelianize_homogLFToNCPoly {R : Type} [CommSemiring R] {n : Nat}
    (L : Fin n → R) :
    abelianize (homogLFToNCPoly L) = homogLFToMvPoly L := by
  simp [homogLFToNCPoly, homogLFToMvPoly, map_sum, map_mul, abelianize_ncC, abelianize_ncX]

/-- Permuted product polynomial `G.coeff * ∏_{j=0}^{d-1} L_{σ j}(x)` in `NCPoly R n`. -/
noncomputable def gatePermuteNCPoly {R : Type} [CommSemiring R] {n d : Nat}
    (G : HomogDepth3Gate R n d) (σ : Equiv.Perm (Fin d)) : NCPoly R n :=
  ncC G.coeff * ((List.finRange d).map fun j => homogLFToNCPoly (G.factors (σ j))).prod

/-- Symmetrized non-commutative polynomial `∑_{σ ∈ S_d} gatePermuteNCPoly G σ` of a gate `G`. -/
noncomputable def gateSymmNCPoly {R : Type} [CommSemiring R] {n d : Nat}
    (G : HomogDepth3Gate R n d) : NCPoly R n :=
  ∑ σ : Equiv.Perm (Fin d), gatePermuteNCPoly G σ

/-- Non-commutative circuit obtained by ordering every gate by `σ : Equiv.Perm (Fin d)`. -/
noncomputable def spsPermuteNCPoly {R : Type} [CommSemiring R] {n d : Nat}
    (C : HomogDepth3SPS R n d) (σ : Equiv.Perm (Fin d)) : NCPoly R n :=
  (C.gates.map fun G => gatePermuteNCPoly G σ).sum

/-- Symmetrized non-commutative polynomial computed by `C : HomogDepth3SPS R n d`:
`sym(C) = ∑_{σ ∈ S_d} C^σ(x)`. -/
noncomputable def spsSymmNCPoly {R : Type} [CommSemiring R] {n d : Nat}
    (C : HomogDepth3SPS R n d) : NCPoly R n :=
  (C.gates.map gateSymmNCPoly).sum

/-- **Claim 1 (Gate-Sum vs. Permutation-Sum Commutation):**
`spsSymmNCPoly C = ∑ σ : Equiv.Perm (Fin d), spsPermuteNCPoly C σ`. -/
theorem spsSymmNCPoly_eq_sum_permute {R : Type} [CommSemiring R] {n d : Nat}
    (C : HomogDepth3SPS R n d) :
    spsSymmNCPoly C = ∑ σ : Equiv.Perm (Fin d), spsPermuteNCPoly C σ := by
  unfold spsSymmNCPoly spsPermuteNCPoly gateSymmNCPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons G tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem coeff_ncX_mul_ncPoly {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (i : Fin n) (P : NCPoly R n) (w : NCMonomial n) :
    (ncC c * ncX i * P).coeff w =
      match w.toList with
      | [] => 0
      | b :: bs => if b = i then c * P.coeff (FreeMonoid.ofList bs) else 0 := by
  have hP : P = ∑ m ∈ P.coeff.support, MonoidAlgebra.single m (P.coeff m) := by
    have hs := MonoidAlgebra.sum_coeff_single P
    simpa [Finsupp.sum] using hs.symm
  have h1 : ncC c * ncX i = MonoidAlgebra.single (FreeMonoid.of i) c := by
    rw [ncX, ncC_mul_single]
  conv_lhs => rw [hP, h1, Finset.mul_sum]
  rw [coeff_finset_sum]
  simp_rw [MonoidAlgebra.single_mul_single, coeff_single_apply]
  cases hw : w.toList with
  | nil =>
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : FreeMonoid.of i * m ≠ w := by
        intro heq
        have hlen := congrArg (fun u => u.toList.length) heq
        simp [hw] at hlen
      simp [hne]
  | cons b bs =>
      have hw_eq : w = FreeMonoid.of b * FreeMonoid.ofList bs := by
        apply FreeMonoid.toList.injective
        simp [hw]
      rw [hw_eq]
      have hiff : ∀ m : NCMonomial n,
          (FreeMonoid.of i * m = FreeMonoid.of b * FreeMonoid.ofList bs) ↔
            (b = i ∧ m = FreeMonoid.ofList bs) := fun m => by
        constructor
        · intro heq
          have hl := congrArg FreeMonoid.toList heq
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
            List.singleton_append, List.cons.injEq] at hl
          exact ⟨hl.1.symm, FreeMonoid.toList.injective (by simp [hl.2])⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      by_cases hbi : b = i
      · simp only [hbi, ↓reduceIte]
        have hcancel : ∀ m : NCMonomial n,
            FreeMonoid.of i * m = FreeMonoid.of i * FreeMonoid.ofList bs →
              m = FreeMonoid.ofList bs := fun m heq => by
          have hl := congrArg FreeMonoid.toList heq
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
            List.singleton_append, List.cons.injEq, true_and] at hl
          exact FreeMonoid.toList.injective (by simp [hl])
        by_cases hmem : FreeMonoid.ofList bs ∈ P.coeff.support
        · rw [Finset.sum_eq_single (FreeMonoid.ofList bs)]
          · simp
          · intro m _ hm
            split_ifs with heq
            · exact absurd (hcancel m heq) hm
            · rfl
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
          refine Finset.sum_eq_zero fun m hm => ?_
          split_ifs with heq
          · have hm' : m = FreeMonoid.ofList bs := hcancel m heq
            exact absurd (hm' ▸ hm) hmem
          · rfl
      · simp only [hbi, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with heq
        · exact absurd ((hiff m).mp heq).1 hbi
        · rfl

private theorem coeff_homogLF_mul_ncPoly {R : Type} [CommSemiring R] {n : Nat}
    (L : Fin n → R) (P : NCPoly R n) (w : NCMonomial n) :
    (homogLFToNCPoly L * P).coeff w =
      match w.toList with
      | [] => 0
      | b :: bs => L b * P.coeff (FreeMonoid.ofList bs) := by
  unfold homogLFToNCPoly
  rw [Finset.sum_mul, coeff_finset_sum]
  simp_rw [coeff_ncX_mul_ncPoly]
  cases w.toList with
  | nil => simp
  | cons b bs =>
      rw [Finset.sum_ite_eq]
      simp

private theorem list_prod_homogLF_nc_coeff {R : Type} [CommSemiring R] {n d : Nat}
    (L : Fin d → Fin n → R) :
    ∀ (l : List (Fin d)) (w : NCMonomial n),
      ((l.map fun j => homogLFToNCPoly (L j)).prod).coeff w =
        if hw : w.toList.length = l.length then
          ∏ k : Fin l.length, L (l.get k) (w.toList.get ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hw.symm⟩)
        else 0 := by
  intro l
  induction l with
  | nil =>
      intro w
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      change (MonoidAlgebra.single (1 : NCMonomial n) (1 : R)).coeff w = _
      rw [coeff_single_apply]
      by_cases hw : w.toList.length = 0
      · have hw1 : w = 1 := FreeMonoid.toList.injective (List.length_eq_zero_iff.mp hw)
        rw [hw1]
        simp
      · have hw1 : w ≠ 1 := fun h => hw (by simp [h])
        simp [hw, Ne.symm hw1]
  | cons a tl ih =>
      intro w
      simp only [List.map_cons, List.prod_cons, List.length_cons, coeff_homogLF_mul_ncPoly]
      cases hwlist : w.toList with
      | nil =>
          simp
      | cons b bs =>
          dsimp only
          rw [ih (FreeMonoid.ofList bs)]
          simp only [FreeMonoid.toList_ofList]
          by_cases hbs : bs.length = tl.length
          · have hw_eq : (b :: bs).length = tl.length + 1 := by simp [hbs]
            simp only [hbs, hw_eq, ↓reduceDIte, Fin.prod_univ_succ]
            rfl
          · have hw_ne : (b :: bs).length ≠ tl.length + 1 := by simp [hbs]
            simp only [hbs, hw_ne, ↓reduceDIte, mul_zero]

/-- Word-coefficient extraction for a `d`-fold ordered product of noncommutative linear forms:
vanishes unless `w.toList.length = d`. -/
theorem coeff_prod_homogLF_nc_eq_zero_of_length_ne {R : Type} [CommSemiring R] {n d : Nat}
    (L : Fin d → Fin n → R) (w : NCMonomial n) (hw : w.toList.length ≠ d) :
    ((List.finRange d).map fun j => homogLFToNCPoly (L j)).prod.coeff w = 0 := by
  rw [list_prod_homogLF_nc_coeff L (List.finRange d) w]
  split_ifs with h
  · exact absurd (by simpa using h) hw
  · rfl

/-- Word-coefficient extraction at an explicit tuple word `FreeMonoid.ofList (List.ofFn u)`:
equals `∏ j : Fin d, L j (u j)`. -/
theorem coeff_prod_homogLF_nc_ofFn {R : Type} [CommSemiring R] {n d : Nat}
    (L : Fin d → Fin n → R) (u : Fin d → Fin n) :
    ((List.finRange d).map fun j => homogLFToNCPoly (L j)).prod.coeff
        (FreeMonoid.ofList (List.ofFn u)) =
      ∏ j : Fin d, L j (u j) := by
  rw [list_prod_homogLF_nc_coeff]
  have hlen : (FreeMonoid.ofList (List.ofFn u)).toList.length = (List.finRange d).length := by
    simp
  simp only [hlen, ↓reduceDIte]
  let e : Fin (List.finRange d).length ≃ Fin d := (Fin.castOrderIso List.length_finRange).toEquiv
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [e]

/-- Every word in `gateSymmNCPoly G` of length `≠ d` has coefficient `0`. -/
theorem coeff_gateSymmNCPoly_eq_zero_of_length_ne {R : Type} [CommSemiring R]
    {n d : Nat} (G : HomogDepth3Gate R n d) (w : NCMonomial n) (hw : w.toList.length ≠ d) :
    (gateSymmNCPoly G).coeff w = 0 := by
  unfold gateSymmNCPoly gatePermuteNCPoly
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hc : ∀ P : NCPoly R n, (ncC G.coeff * P).coeff w = G.coeff * P.coeff w := fun P => by
    have hP : P = ∑ m ∈ P.coeff.support, MonoidAlgebra.single m (P.coeff m) := by
      have hs := MonoidAlgebra.sum_coeff_single P
      simpa [Finsupp.sum] using hs.symm
    conv_lhs => rw [hP, Finset.mul_sum]
    simp_rw [ncC_eq_single, MonoidAlgebra.single_mul_single, one_mul]
    rw [coeff_finset_sum]
    simp_rw [coeff_single_apply]
    by_cases hmem : w ∈ P.coeff.support
    · rw [Finset.sum_eq_single w (fun m _ hm => by simp [hm]) (fun h => absurd hmem h)]
      simp
    · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
      exact Finset.sum_eq_zero fun m hm => by
        have hne : m ≠ w := fun h => hmem (h ▸ hm)
        simp [hne]
  rw [hc, coeff_prod_homogLF_nc_eq_zero_of_length_ne _ w hw, mul_zero]

/-- Exact word-coefficient formula for `spsSymmNCPoly C` (**Claim 1**):
vanishes if `w.toList.length ≠ d`. -/
theorem coeff_spsSymmNCPoly_eq_zero_of_length_ne {R : Type} [CommSemiring R]
    {n d : Nat} (C : HomogDepth3SPS R n d) (w : NCMonomial n) (hw : w.toList.length ≠ d) :
    (spsSymmNCPoly C).coeff w = 0 := by
  unfold spsSymmNCPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons G tl ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have hadd : ∀ a b : NCPoly R n, (a + b).coeff w = a.coeff w + b.coeff w := fun _ _ => rfl
      rw [hadd, coeff_gateSymmNCPoly_eq_zero_of_length_ne G w hw, ih, zero_add]

/-- **Claim 1 (Exact Non-Commutative Word Coefficient):**
For any `C : HomogDepth3SPS R n d` over `[CommRing R]` and any tuple `u : Fin d → Fin n`,
`[x_{u(0)} ⋯ x_{u(d-1)}] sym(C) = (wordToMonom u)! · [wordToMonom u] C.toMvPoly`. -/
theorem coeff_spsSymmNCPoly_ofFn {R : Type} [CommRing R] {n d : Nat}
    (C : HomogDepth3SPS R n d) (u : Fin d → Fin n) :
    (spsSymmNCPoly C).coeff (FreeMonoid.ofList (List.ofFn u)) =
      (monomFact (wordToMonom u) : R) * C.toMvPoly.coeff (wordToMonom u) := by
  have hgate : ∀ G : HomogDepth3Gate R n d,
      (gateSymmNCPoly G).coeff (FreeMonoid.ofList (List.ofFn u)) =
        (monomFact (wordToMonom u) : R) * G.toMvPoly.coeff (wordToMonom u) := fun G => by
    unfold gateSymmNCPoly gatePermuteNCPoly HomogDepth3Gate.toMvPoly
    rw [coeff_finset_sum]
    have hc : ∀ (c : R) (P : NCPoly R n) (w : NCMonomial n),
        (ncC c * P).coeff w = c * P.coeff w := fun c P w => by
      have hP : P = ∑ m ∈ P.coeff.support, MonoidAlgebra.single m (P.coeff m) := by
        have hs := MonoidAlgebra.sum_coeff_single P
        simpa [Finsupp.sum] using hs.symm
      conv_lhs => rw [hP, Finset.mul_sum]
      simp_rw [ncC_eq_single, MonoidAlgebra.single_mul_single, one_mul]
      rw [coeff_finset_sum]
      simp_rw [coeff_single_apply]
      by_cases hmem : w ∈ P.coeff.support
      · rw [Finset.sum_eq_single w (fun m _ hm => by simp [hm]) (fun h => absurd hmem h)]
        simp
      · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
        exact Finset.sum_eq_zero fun m hm => by
          have hne : m ≠ w := fun h => hmem (h ▸ hm)
          simp [hne]
    simp_rw [hc, coeff_prod_homogLF_nc_ofFn, ← Finset.mul_sum]
    rw [← lemma2_fractionFree_symm_coeff_eq G.factors u, MvPolynomial.coeff_C_mul]
    ring
  unfold spsSymmNCPoly HomogDepth3SPS.toMvPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons G tl ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have hnc : ∀ a b : NCPoly R n, (a + b).coeff (FreeMonoid.ofList (List.ofFn u)) =
          a.coeff (FreeMonoid.ofList (List.ofFn u)) +
            b.coeff (FreeMonoid.ofList (List.ofFn u)) := fun _ _ => rfl
      rw [hnc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hgate G, ih]
      ring

/-! ## Section 2: Characteristic `> d` (Proposition 1) & Multilinear `Remark 4` -/

private theorem natCast_ne_zero_of_pos_le {F : Type} [Field F] {d k : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (k : F) ≠ 0 := by
  intro hk0
  have hdvd : ringChar F ∣ k := (ringChar.spec F k).mp hk0
  rcases hchar with h0 | hgt
  · rw [h0] at hdvd
    exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
  · have hle : ringChar F ≤ k := Nat.le_of_dvd hk1 hdvd
    omega

private theorem factorial_ne_zero_of_le {F : Type} [Field F] {d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) :
    ∀ k : Nat, k ≤ d → (k.factorial : F) ≠ 0
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero
        (natCast_ne_zero_of_pos_le hchar (Nat.succ_pos k) hk)
        (factorial_ne_zero_of_le hchar k (Nat.le_of_succ_le hk))

/-- Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, every degree-`d` monomial `m`
satisfies `(monomFact m : F) ≠ 0`. -/
theorem monomFact_ne_zero_of_char_gt {F : Type} [Field F] {n d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) {m : Fin n →₀ Nat}
    (hm : (∑ i : Fin n, m i) = d) :
    (monomFact m : F) ≠ 0 := by
  unfold monomFact
  rw [Nat.cast_prod, Finset.prod_ne_zero_iff]
  intro i _
  have hle : m i ≤ d := by
    rw [← hm]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact factorial_ne_zero_of_le hchar (m i) hle

private theorem sum_wordToMonom {n d : Nat} (u : Fin d → Fin n) :
    (∑ i : Fin n, wordToMonom u i) = d := by
  unfold wordToMonom
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

/-- **Proposition 1 (`C = 0 ↔ sym(C) = 0` for `char F = 0` or `d < char F`):**
For any `HomogDepth3SPS F n d` circuit over a field `F` satisfying `ringChar F = 0 ∨ d < ringChar F`,
`C.toMvPoly = 0` iff `C.symmNCPoly = 0`. -/
theorem acdm18_prop1_char_gt_d_iff_ncZero {F : Type} [Field F] {n d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (C : HomogDepth3SPS F n d) :
    C.toMvPoly = 0 ↔ spsSymmNCPoly C = 0 := by
  constructor
  · intro hC
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    change (spsSymmNCPoly C).coeff w = 0
    by_cases hw : w.toList.length = d
    · let u : Fin d → Fin n := fun j => w.toList.get ⟨j.val, hw ▸ j.isLt⟩
      have hw_eq : w = FreeMonoid.ofList (List.ofFn u) := by
        apply FreeMonoid.toList.injective
        refine List.ext_getElem (by simp [hw]) fun k h1 h2 => ?_
        simp [u]
      rw [hw_eq, coeff_spsSymmNCPoly_ofFn C u, hC]
      change (monomFact (wordToMonom u) : F) * (0 : MvPolynomial (Fin n) F).coeff _ = 0
      have hz : (0 : MvPolynomial (Fin n) F).coeff (wordToMonom u) = 0 := rfl
      rw [hz, mul_zero]
    · exact coeff_spsSymmNCPoly_eq_zero_of_length_ne C w hw
  · intro hNC
    apply MvPolynomial.ext
    intro m
    change C.toMvPoly.coeff m = 0
    by_cases hdeg : (∑ i : Fin n, m i) = d
    · obtain ⟨u, rfl⟩ := exists_word_of_degree_eq m hdeg
      have hcoeff := coeff_spsSymmNCPoly_ofFn C u
      rw [hNC] at hcoeff
      have hz : (0 : NCPoly F n).coeff (FreeMonoid.ofList (List.ofFn u)) = 0 := rfl
      rw [hz] at hcoeff
      have hnz := monomFact_ne_zero_of_char_gt hchar (sum_wordToMonom u)
      exact (mul_eq_zero.mp hcoeff.symm).resolve_left hnz
    · by_contra hne
      exact hdeg (C.toMvPoly_isHomogDeg m (MvPolynomial.mem_support_iff.mpr hne))

/-- **Proposition 1 (Padded Affine Circuits):**
For any `Depth3SPS F n` circuit `C` with `C.HasProdDegreeBound d` over a field `F` satisfying
`ringChar F = 0 ∨ d < ringChar F`, `C.toMvPoly = 0` iff `spsSymmNCPoly (padDepth3Homog C d) = 0`. -/
theorem acdm18_prop1_depth3_char_gt_d_iff_ncZero {F : Type} [Field F] {n d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (C : Depth3SPS F n) (hd : C.HasProdDegreeBound d) :
    C.toMvPoly = 0 ↔ spsSymmNCPoly (padDepth3Homog C d) = 0 := by
  rw [padDepth3Homog_isZero_iff C hd]
  exact acdm18_prop1_char_gt_d_iff_ncZero hchar (padDepth3Homog C d)

/-- Multilinearity predicate: every variable occurs with exponent `≤ 1` in every monomial of `P`. -/
def IsMultilinear {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ m ∈ P.support, ∀ i : Fin n, m i ≤ 1

/-- **Remark 4 (Unconditional Equivalence for Multilinear Circuits in Arbitrary Characteristic):**
If `C.toMvPoly` is multilinear (`IsMultilinear C.toMvPoly`), then
`C.toMvPoly = 0 ↔ spsSymmNCPoly C = 0` holds over **every** field `F` (including `GF(2)` and
small characteristic `≤ d`). -/
theorem acdm18_remark4_multilinear_any_char {F : Type} [Field F] {n d : Nat}
    (C : HomogDepth3SPS F n d) (hml : IsMultilinear C.toMvPoly) :
    C.toMvPoly = 0 ↔ spsSymmNCPoly C = 0 := by
  constructor
  · intro hC
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    change (spsSymmNCPoly C).coeff w = 0
    by_cases hw : w.toList.length = d
    · let u : Fin d → Fin n := fun j => w.toList.get ⟨j.val, hw ▸ j.isLt⟩
      have hw_eq : w = FreeMonoid.ofList (List.ofFn u) := by
        apply FreeMonoid.toList.injective
        refine List.ext_getElem (by simp [hw]) fun k h1 h2 => ?_
        simp [u]
      rw [hw_eq, coeff_spsSymmNCPoly_ofFn C u, hC]
      have hz : (0 : MvPolynomial (Fin n) F).coeff (wordToMonom u) = 0 := rfl
      rw [hz, mul_zero]
    · exact coeff_spsSymmNCPoly_eq_zero_of_length_ne C w hw
  · intro hNC
    apply MvPolynomial.ext
    intro m
    change C.toMvPoly.coeff m = 0
    by_contra hne
    have hm_supp : m ∈ C.toMvPoly.support := MvPolynomial.mem_support_iff.mpr hne
    have hm_deg : (∑ i : Fin n, m i) = d := C.toMvPoly_isHomogDeg m hm_supp
    obtain ⟨u, rfl⟩ := exists_word_of_degree_eq m hm_deg
    have hcoeff := coeff_spsSymmNCPoly_ofFn C u
    rw [hNC] at hcoeff
    have hz : (0 : NCPoly F n).coeff (FreeMonoid.ofList (List.ofFn u)) = 0 := rfl
    rw [hz] at hcoeff
    have hfact1 : monomFact (wordToMonom u) = 1 := by
      unfold monomFact
      refine Finset.prod_eq_one fun i _ => ?_
      have hle : wordToMonom u i ≤ 1 := hml (wordToMonom u) hm_supp i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
    rw [hfact1, Nat.cast_one, one_mul] at hcoeff
    exact hne hcoeff.symm

/-! ## Section 3: Width-`s · 2^d` `HomogNCABP` Construction & `Theorem 2` -/

/-- Width-`1` homogeneous noncommutative ABP computing
`ncC (G.coeff * (-1)^(d - S.card)) * (∑_{j ∈ S} homogLFToNCPoly (G.factors j)) ^ d`. -/
def ryserSingleBlock {R : Type} [CommRing R] {n d : Nat}
    (G : HomogDepth3Gate R n d) (S : Finset (Fin d)) : HomogNCABP R n d 1 where
  startVec _ := G.coeff * (-1 : R) ^ (d - S.card)
  layerWeight _ i _ _ := ∑ j ∈ S, G.factors j i
  acceptVec _ := 1

/-- Formal noncommutative polynomial evaluated by `ryserSingleBlock G S`. -/
theorem ryserSingleBlock_evalFormal {R : Type} [CommRing R] {n d : Nat}
    (G : HomogDepth3Gate R n d) (S : Finset (Fin d)) :
    (ryserSingleBlock G S).evalFormal =
      ncC (G.coeff * (-1 : R) ^ (d - S.card)) *
        (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ d := by
  have hstate : ∀ (t : Nat) (ht : t ≤ d),
      (ryserSingleBlock G S).stateFormal t ht 0 =
        ncC (G.coeff * (-1 : R) ^ (d - S.card)) *
          (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ t := by
    intro t
    induction t with
    | zero =>
        intro ht
        simp [HomogNCABP.stateFormal, ryserSingleBlock]
    | succ t ih =>
        intro ht
        simp only [HomogNCABP.stateFormal, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        rw [ih (Nat.le_of_succ_le ht)]
        dsimp only [ryserSingleBlock]
        have hstep : (∑ i : Fin n,
            (ncC (G.coeff * (-1 : R) ^ (d - S.card)) *
              (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ t *
              ncC (∑ j ∈ S, G.factors j i)) * ncX i) =
            ncC (G.coeff * (-1 : R) ^ (d - S.card)) *
              (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ t *
              ∑ j ∈ S, homogLFToNCPoly (G.factors j) := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          unfold homogLFToNCPoly
          simp_rw [map_sum, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hstep, mul_assoc, ← pow_succ]
  simp only [HomogNCABP.evalFormal, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, ryserSingleBlock, map_one, mul_one]
  exact hstate d le_rfl

/-- Cast the width index of a `HomogNCABP` along a propositional width equality `W₁ = W₂`. -/
def castWidth {R : Type*} {n d W₁ W₂ : Nat} (h : W₁ = W₂)
    (A : HomogNCABP R n d W₁) : HomogNCABP R n d W₂ where
  startVec v := A.startVec (Fin.cast h.symm v)
  layerWeight t i u v := A.layerWeight t i (Fin.cast h.symm u) (Fin.cast h.symm v)
  acceptVec v := A.acceptVec (Fin.cast h.symm v)

/-- `castWidth` preserves `evalFormal`. -/
theorem evalFormal_castWidth {R : Type*} [CommRing R] {n d W₁ W₂ : Nat}
    (h : W₁ = W₂) (A : HomogNCABP R n d W₁) :
    (castWidth h A).evalFormal = A.evalFormal := by
  subst h
  rfl

/-- Construct the explicit width-`C.size * 2 ^ d` homogeneous noncommutative ABP computing
`spsSymmNCPoly C` by direct-summing all `C.size * 2 ^ d` rank-`1` Ryser blocks. -/
noncomputable def symmHomogNCABP {R : Type} [CommRing R] {n d : Nat}
    (C : HomogDepth3SPS R n d) : HomogNCABP R n d (C.size * 2 ^ d) :=
  let subsets : List (Finset (Fin d)) := (Finset.univ : Finset (Finset (Fin d))).toList
  have hsub_len : subsets.length = 2 ^ d := by
    simp [subsets]
  let blocks : Fin (C.gates.length * 2 ^ d) → HomogNCABP R n d 1 := fun p =>
    let idx := (finProdFinEquiv (m := C.gates.length) (n := 2 ^ d)).symm p
    let G := C.gates.get idx.1
    let S := subsets.get (Fin.cast hsub_len.symm idx.2)
    ryserSingleBlock G S
  castWidth (show C.gates.length * 2 ^ d * 1 = C.size * 2 ^ d from by simp [HomogDepth3SPS.size])
    (HomogNCABP.directSum blocks)

/-- Soundness of `symmHomogNCABP`: its formal noncommutative polynomial is `spsSymmNCPoly C`. -/
theorem symmHomogNCABP_evalFormal {R : Type} [CommRing R] {n d : Nat}
    (C : HomogDepth3SPS R n d) :
    (symmHomogNCABP C).evalFormal = spsSymmNCPoly C := by
  classical
  let subsets : List (Finset (Fin d)) := (Finset.univ : Finset (Finset (Fin d))).toList
  have hsub_len : subsets.length = 2 ^ d := by simp [subsets]
  unfold symmHomogNCABP
  rw [evalFormal_castWidth, HomogNCABP.evalFormal_directSum]
  let fProd : Fin C.gates.length × Fin (2 ^ d) → NCPoly R n := fun idx =>
    (ryserSingleBlock (C.gates.get idx.1) (subsets.get (Fin.cast hsub_len.symm idx.2))).evalFormal
  trans ∑ idx : Fin C.gates.length × Fin (2 ^ d), fProd idx
  · exact (Fintype.sum_equiv (finProdFinEquiv (m := C.gates.length) (n := 2 ^ d)).symm
      _ fProd (fun _ => rfl))
  rw [Fintype.sum_prod_type]
  have hgate_sum : ∀ gIdx : Fin C.gates.length,
      (∑ sIdx : Fin (2 ^ d),
        (ryserSingleBlock (C.gates.get gIdx)
          (subsets.get (Fin.cast hsub_len.symm sIdx))).evalFormal) =
      gateSymmNCPoly (C.gates.get gIdx) := fun gIdx => by
    let G := C.gates.get gIdx
    have hbij : (∑ sIdx : Fin (2 ^ d), (ryserSingleBlock G
          (subsets.get (Fin.cast hsub_len.symm sIdx))).evalFormal) =
        ∑ S : Finset (Fin d), (ryserSingleBlock G S).evalFormal := by
      let f : Finset (Fin d) → NCPoly R n := fun S => (ryserSingleBlock G S).evalFormal
      change (∑ sIdx : Fin (2 ^ d), f (subsets.get (Fin.cast hsub_len.symm sIdx))) =
        ∑ S : Finset (Fin d), f S
      have hlist : (∑ sIdx : Fin (2 ^ d), f (subsets.get (Fin.cast hsub_len.symm sIdx))) =
          ((List.finRange (2 ^ d)).map fun sIdx =>
            f (subsets.get (Fin.cast hsub_len.symm sIdx))).sum := by
        have h1 : ((List.finRange (2 ^ d)).map fun sIdx =>
              f (subsets.get (Fin.cast hsub_len.symm sIdx))) =
            List.ofFn fun sIdx => f (subsets.get (Fin.cast hsub_len.symm sIdx)) := by
          refine List.ext_getElem (by simp) fun k h1 h2 => by simp
        rw [h1, Fin.sum_ofFn]
      have hmap : ((List.finRange (2 ^ d)).map fun sIdx =>
            f (subsets.get (Fin.cast hsub_len.symm sIdx))) = subsets.map f := by
        refine List.ext_getElem (by simp [hsub_len]) fun k h1 h2 => by
          simp [List.get_eq_getElem]
      rw [hlist, hmap]
      calc (subsets.map f).sum
          = (↑(subsets.map f) : Multiset (NCPoly R n)).sum := by simp
        _ = ((↑subsets : Multiset (Finset (Fin d))).map f).sum := by simp
        _ = ((Finset.univ : Finset (Finset (Fin d))).1.map f).sum := by
            simp [subsets, Finset.coe_toList]
        _ = ∑ S : Finset (Fin d), f S := rfl
    rw [hbij]
    simp_rw [ryserSingleBlock_evalFormal]
    let B : Fin d → Fin d → NCPoly R n := fun _ j => homogLFToNCPoly (G.factors j)
    have hperm : ∀ S : Finset (Fin d),
        ((List.finRange d).map fun i => ∑ j ∈ S, B i j).prod =
          (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ d := fun S => by
      have hcon : (List.finRange d).map (fun i => ∑ j ∈ S, B i j) =
          List.replicate d (∑ j ∈ S, homogLFToNCPoly (G.factors j)) := by
        refine List.ext_getElem (by simp) fun k h1 h2 => by simp [B]
      rw [hcon, List.prod_replicate]
    have hryser := lemma1_nc_ryser_eq B
    unfold ncPerm ncRyser at hryser
    simp_rw [hperm] at hryser
    have hpull : (∑ S : Finset (Fin d),
        ncC (G.coeff * (-1 : R) ^ (d - S.card)) *
          (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ d) =
        ncC G.coeff * ∑ S : Finset (Fin d), (-1 : NCPoly R n) ^ (d - S.card) *
          (∑ j ∈ S, homogLFToNCPoly (G.factors j)) ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_mul, mul_assoc]
      congr 1
      simp [map_pow]
    rw [hpull, ← hryser, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rfl
  rw [Finset.sum_congr rfl fun gIdx _ => hgate_sum gIdx]
  unfold spsSymmNCPoly
  have hofFn : (List.finRange C.gates.length).map (fun gIdx => gateSymmNCPoly (C.gates.get gIdx)) =
      C.gates.map gateSymmNCPoly := by
    refine List.ext_getElem (by simp) fun k h1 h2 => by simp [List.get_eq_getElem]
  have hsum : (∑ gIdx : Fin C.gates.length, gateSymmNCPoly (C.gates.get gIdx)) =
      ((List.finRange C.gates.length).map (fun gIdx => gateSymmNCPoly (C.gates.get gIdx))).sum := by
    have h1 : ((List.finRange C.gates.length).map (fun gIdx => gateSymmNCPoly (C.gates.get gIdx))) =
        List.ofFn fun gIdx => gateSymmNCPoly (C.gates.get gIdx) := by
      refine List.ext_getElem (by simp) fun k h1 h2 => by simp
    rw [h1, Fin.sum_ofFn]
  rw [hsum, hofFn]

/-- Deterministic white-box PIT for `Depth3SPS F n` circuits of bounded product fan-in `d`
over fields `F` satisfying `ringChar F = 0 ∨ d < ringChar F` (**Theorem 2**). -/
noncomputable def acdm18Thm2PIT {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : Depth3SPS F n) (d : Nat) : Bool :=
  razShpilkaZeroTest (symmHomogNCABP (padDepth3Homog C d))

/-- Instrumented **Theorem 2** PIT returning both the Boolean verdict and exact Raz–Shpilka
field-operation count. -/
noncomputable def acdm18Thm2PITCounted {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : Depth3SPS F n) (d : Nat) : OpCounted Bool :=
  razShpilkaZeroTestCounted (symmHomogNCABP (padDepth3Homog C d))

/-- **Theorem 2 (`ACDM '18`, Arbitrary `F` with `char(F) = 0 ∨ d < char(F)`):**
Deterministic white-box PIT soundness and completeness for general `Depth3SPS F n` circuits of
product fan-in bounded by `d`. -/
theorem acdm18_thm2_finiteField_pit {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (C : Depth3SPS F n) (hd : C.HasProdDegreeBound d) :
    acdm18Thm2PIT C d = true ↔ C.toMvPoly = 0 := by
  unfold acdm18Thm2PIT
  rw [raz_shpilka_ncabp_zero_iff, symmHomogNCABP_evalFormal,
    ← acdm18_prop1_depth3_char_gt_d_iff_ncZero hchar C hd]

/-- Exact equivalence between `acdm18Thm2PITCounted` and `acdm18Thm2PIT`. -/
@[simp] theorem acdm18Thm2PITCounted_val {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (C : Depth3SPS F n) :
    (acdm18Thm2PITCounted C d).val = acdm18Thm2PIT C d :=
  razShpilkaZeroTestCounted_val _

/-- **Theorem 2 Field-Operation Bound (`γ = 3`, Explicit `2 ^ (3 * d) * poly(n, s, d)`):**
`acdm18Thm2PITCounted C d` performs at most
`2 ^ (3 * d) * (6 * d * (n + 1) * C.size ^ 3 + 2 * C.size ^ 2 + C.size + 1)` field operations,
valid unconditionally for every `n, d, C.size ≥ 0` (including `d = 0` and `s = 0`). -/
theorem acdm18_thm2_opCount_gamma3 {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (C : Depth3SPS F n) :
    (acdm18Thm2PITCounted C d).ops ≤
      2 ^ (3 * d) * (6 * d * (n + 1) * C.size ^ 3 + 2 * C.size ^ 2 + C.size + 1) := by
  have hraw := raz_shpilka_opCount_bound (symmHomogNCABP (padDepth3Homog C d))
  conv at hraw => rhs; rw [padDepth3Homog_size]
  have h2d1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d3 : 1 ≤ 2 ^ (3 * d) := Nat.one_le_two_pow
  have hle1 : 2 ^ d ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle2 : 2 ^ (2 * d) ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp1 : (C.size * 2 ^ d) ^ 3 = C.size ^ 3 * 2 ^ (3 * d) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  have hp2 : (C.size * 2 ^ d) ^ 2 = C.size ^ 2 * 2 ^ (2 * d) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  calc (acdm18Thm2PITCounted C d).ops
      ≤ 6 * d * (n + 1) * (C.size * 2 ^ d) ^ 3 + 2 * (C.size * 2 ^ d) ^ 2 +
          (C.size * 2 ^ d) + 1 := hraw
    _ = 6 * d * (n + 1) * C.size ^ 3 * 2 ^ (3 * d) +
          2 * C.size ^ 2 * 2 ^ (2 * d) + C.size * 2 ^ d + 1 := by
        rw [hp1, hp2]; ring
    _ ≤ 6 * d * (n + 1) * C.size ^ 3 * 2 ^ (3 * d) +
          2 * C.size ^ 2 * 2 ^ (3 * d) + C.size * 2 ^ (3 * d) + 2 ^ (3 * d) := by
        have ha : 2 * C.size ^ 2 * 2 ^ (2 * d) ≤ 2 * C.size ^ 2 * 2 ^ (3 * d) :=
          Nat.mul_le_mul_left _ hle2
        have hb : C.size * 2 ^ d ≤ C.size * 2 ^ (3 * d) := Nat.mul_le_mul_left _ hle1
        omega
    _ = 2 ^ (3 * d) * (6 * d * (n + 1) * C.size ^ 3 + 2 * C.size ^ 2 + C.size + 1) := by
        ring

/-- Multilinear specialization of **Theorem 2** holding over **every** `[Field F] [DecidableEq F]`
(including `GF(2)` and `ringChar F ≤ d`) whenever `(padDepth3Homog C d).toMvPoly` is multilinear. -/
theorem acdm18_remark4_multilinear_pit {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (C : Depth3SPS F n) (hd : C.HasProdDegreeBound d)
    (hml : IsMultilinear (padDepth3Homog C d).toMvPoly) :
    acdm18Thm2PIT C d = true ↔ C.toMvPoly = 0 := by
  unfold acdm18Thm2PIT
  rw [raz_shpilka_ncabp_zero_iff, symmHomogNCABP_evalFormal,
    ← acdm18_remark4_multilinear_any_char (padDepth3Homog C d) hml,
    ← padDepth3Homog_isZero_iff C hd]

end PNP.ACDM18Depth3NonCommABPPIT

namespace PNP.ACDM18ExplicitPHFCharLeqPITTheorem

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ACDM18ScaledHadamardRyserCore
open PNP.ACDM18Depth3NonCommABPPIT

/-! ## Section 4: Type Partitions, `k`-ary Block Hadamard, and `Lemma 6` -/

/-- Direct `k`-ary Hadamard product of the linear forms `L t` over indices `t ∈ I`:
maps variable `i : Fin n` to `∏ t ∈ I, L t i`, preserving linear degree `1`. -/
def blockHadamardLF {R : Type} [CommSemiring R] {n d : Nat}
    (I : Finset (Fin d)) (L : Fin d → Fin n → R) : Fin n → R :=
  fun i => ∏ t ∈ I, L t i

/-- Computable deduplicated list of all tuples `Fin d → Fin q`. -/
def allFinTuples : (d q : Nat) → List (Fin d → Fin q)
  | 0, _ => [fun i => i.elim0]
  | d + 1, q =>
      (List.finRange q).flatMap fun a =>
        (allFinTuples d q).map fun tl => Fin.cons a tl

/-- Length of `allFinTuples d q` is `q ^ d`. -/
theorem allFinTuples_length : ∀ (d q : Nat), (allFinTuples d q).length = q ^ d
  | 0, _ => by simp [allFinTuples]
  | d + 1, q => by
      simp only [allFinTuples, List.length_flatMap]
      have hlen_fn : ∀ a : Fin q,
          ((allFinTuples d q).map fun tl : Fin d → Fin q =>
            (Fin.cons a tl : Fin (d + 1) → Fin q)).length = q ^ d := fun _ => by
        rw [List.length_map, allFinTuples_length d q]
      have hmap : ((List.finRange q).map fun a : Fin q =>
          ((allFinTuples d q).map fun tl : Fin d → Fin q =>
            (Fin.cons a tl : Fin (d + 1) → Fin q)).length) =
          List.replicate q (q ^ d) := by
        refine List.ext_getElem (by simp) fun k h1 h2 => ?_
        simp [hlen_fn]
      rw [hmap, List.sum_replicate, smul_eq_mul, pow_succ']

/-- Exhaustiveness of `allFinTuples d q`: every `f : Fin d → Fin q` belongs to the list. -/
theorem mem_allFinTuples : ∀ (d q : Nat) (f : Fin d → Fin q), f ∈ allFinTuples d q
  | 0, q, f => by
      simp only [allFinTuples, List.mem_singleton]
      exact funext fun i => i.elim0
  | d + 1, q, f => by
      simp only [allFinTuples, List.mem_flatMap, List.mem_map]
      refine ⟨f 0, List.mem_finRange _, Fin.tail f, mem_allFinTuples d q _, ?_⟩
      ext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- Distinctness (`Nodup`) of `allFinTuples d q`. -/
theorem allFinTuples_nodup : ∀ (d q : Nat), (allFinTuples d q).Nodup
  | 0, _ => by simp [allFinTuples]
  | d + 1, q => by
      rw [allFinTuples, List.nodup_flatMap]
      refine ⟨fun a _ => ?_, ?_⟩
      · refine (allFinTuples_nodup d q).map ?_
        intro x y hxy
        exact funext fun i => by simpa using congrFun hxy i.succ
      · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange q)).imp ?_
        intro a₁ a₂ hne x hx₁ hx₂
        simp only [List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨tl₁, _, rfl⟩
        rcases hx₂ with ⟨tl₂, _, h2⟩
        have h0 := congrFun h2 0
        simp only [Fin.cons_zero] at h0
        exact hne h0.symm

/-- Decidable check asserting that `f : Fin d → Fin q` realizes fiber sizes `e`. -/
def isTypePart {d q : Nat} (e : Fin q → Nat) (f : Fin d → Fin q) : Bool :=
  decide (∀ j : Fin q, (Finset.univ.filter fun t => f t = j).card = e j)

/-- Computable list of all `f : Fin d → Fin q` having exact fiber-size profile `e`. -/
def typePartList (d : Nat) {q : Nat} (e : Fin q → Nat) : List (Fin d → Fin q) :=
  (allFinTuples d q).filter (isTypePart e)

/-- `typePartList d e` contains at most `q ^ d` elements. -/
theorem typePartList_length_le (d : Nat) {q : Nat} (e : Fin q → Nat) :
    (typePartList d e).length ≤ q ^ d := by
  calc (typePartList d e).length
      ≤ (allFinTuples d q).length := List.length_filter_le _ _
    _ = q ^ d := allFinTuples_length d q

/-- Membership equivalence for `typePartList d e`. -/
theorem mem_typePartList (d : Nat) {q : Nat} (e : Fin q → Nat) (f : Fin d → Fin q) :
    f ∈ typePartList d e ↔ ∀ j : Fin q, (Finset.univ.filter fun t => f t = j).card = e j := by
  simp [typePartList, isTypePart, mem_allFinTuples]

/-- Distinctness (`Nodup`) of `typePartList d e`. -/
theorem typePartList_nodup (d : Nat) {q : Nat} (e : Fin q → Nat) :
    (typePartList d e).Nodup :=
  (allFinTuples_nodup d q).filter _

/-- **Lemma 6 (Fraction-Free Type-Partition Monomial Extraction):**
For any injective variable map `u : Fin q → Fin n`, exponent profile `e : Fin q → Nat`
with `∑ j, e j = d`, and homogeneous linear forms `L : Fin d → Fin n → R` over any
`[CommSemiring R]`, the coefficient of `∏_j x_{u j}^{e j}` in `∏_t L t` equals
`∑_{f ∈ typePartList d e} ∏_{j : Fin q} blockHadamardLF (f⁻¹(j)) L (u j)`. -/
theorem lemma6_typePart_prod_coeff {R : Type} [CommSemiring R] {n d q : Nat}
    (L : Fin d → Fin n → R) (u : Fin q → Fin n) (hu : Function.Injective u)
    (e : Fin q → Nat) (_he : (∑ j : Fin q, e j) = d) :
    (∏ t : Fin d, homogLFToMvPoly (L t)).coeff (∑ j : Fin q, Finsupp.single (u j) (e j)) =
      ((typePartList d e).map fun f =>
        ∏ j : Fin q, blockHadamardLF (Finset.univ.filter fun t => f t = j) L (u j)).sum := by
  classical
  let mTarget : Fin n →₀ Nat := ∑ j : Fin q, Finsupp.single (u j) (e j)
  have hprod_exp : (∏ t : Fin d, homogLFToMvPoly (L t)) =
      ∑ g : Fin d → Fin n, MvPolynomial.monomial (wordToMonom g) (∏ t : Fin d, L t (g t)) := by
    unfold homogLFToMvPoly
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) _ _]
    have hx : (∏ t : Fin d, (MvPolynomial.X (g t) : MvPolynomial (Fin n) R)) =
        MvPolynomial.monomial (wordToMonom g) 1 := by
      unfold wordToMonom
      induction (Finset.univ : Finset (Fin d)) using Finset.induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hx, MvPolynomial.C_mul_monomial, mul_one]
  rw [hprod_exp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  let pFn : (Fin d → Fin q) → R := fun f =>
    ∏ j : Fin q, blockHadamardLF (Finset.univ.filter fun t => f t = j) L (u j)
  have hlist_sum : ((typePartList d e).map pFn).sum =
      ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin q =>
        ∀ j : Fin q, (Finset.univ.filter fun t => f t = j).card = e j), pFn f := by
    have hnd := typePartList_nodup d e
    rw [← List.sum_toFinset _ hnd]
    congr 1
    ext f
    simp [mem_typePartList]
  rw [hlist_sum]
  have hbij : (∑ g : Fin d → Fin n, if wordToMonom g = mTarget then ∏ t : Fin d, L t (g t) else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin q =>
        ∀ j : Fin q, (Finset.univ.filter fun t => f t = j).card = e j),
        ∏ t : Fin d, L t (u (f t)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun f _ => u ∘ f) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      ext i
      rw [wordToMonom, Finsupp.finsetSum_apply]
      simp only [mTarget, Finsupp.finsetSum_apply, Finsupp.single_apply, Function.comp_apply]
      have hpart : (∑ t : Fin d, (if u (f t) = i then 1 else 0)) =
          ∑ j : Fin q, ∑ t ∈ Finset.univ.filter (fun t => f t = j),
            if u (f t) = i then 1 else 0 := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin d)) f]
      rw [hpart]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : (∑ t ∈ Finset.univ.filter (fun t => f t = j),
          if u (f t) = i then 1 else 0) =
          (Finset.univ.filter (fun t => f t = j)).card * if u j = i then 1 else 0 := by
        have hin : ∀ t ∈ Finset.univ.filter (fun t => f t = j),
            (if u (f t) = i then 1 else 0) = if u j = i then 1 else 0 := fun t ht => by
          have hft := (Finset.mem_filter.mp ht).2
          rw [hft]
        rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]
      rw [hconst, hf j]
      split_ifs <;> simp
    · intro f₁ _ f₂ _ heq
      exact funext fun t => hu (congrFun heq t)
    · intro g hg
      have hwg : wordToMonom g = mTarget := (Finset.mem_filter.mp hg).2
      have hin_img : ∀ t : Fin d, ∃ j : Fin q, u j = g t := fun t => by
        have hpos : 0 < wordToMonom g (g t) := by
          rw [wordToMonom, Finsupp.finsetSum_apply]
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t, Finset.mem_univ t, by simp⟩
        rw [hwg] at hpos
        simp only [mTarget, Finsupp.finsetSum_apply, Finsupp.single_apply] at hpos
        by_contra hnone
        push Not at hnone
        have hz : (∑ j : Fin q, if u j = g t then e j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hnone j]
        omega
      let f : Fin d → Fin q := fun t => Classical.choose (hin_img t)
      have hf_eq : u ∘ f = g := funext fun t => Classical.choose_spec (hin_img t)
      have hcard : ∀ j : Fin q, (Finset.univ.filter fun t => f t = j).card = e j := fun j => by
        have hpt := congrFun (congrArg DFunLike.coe hwg) (u j)
        rw [wordToMonom, Finsupp.finsetSum_apply] at hpt
        simp only [mTarget, Finsupp.finsetSum_apply, Finsupp.single_apply] at hpt
        have hl : (∑ t : Fin d, if g t = u j then 1 else 0) =
            (Finset.univ.filter fun t => f t = j).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hgt : g t = u (f t) := (congrFun hf_eq t).symm
          simp_rw [hgt, hu.eq_iff]
        have hr : (∑ j' : Fin q, if u j' = u j then e j' else 0) = e j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'
            simp [hu.eq_iff, hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        omega
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hcard⟩, hf_eq⟩
    · intro _ _; rfl
  rw [hbij]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [pFn, blockHadamardLF]
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin d)) f]
  refine Finset.prod_congr rfl fun j _ => ?_
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.mp ht).2]

/-! ## Section 2: Compositions `|T_d| ≤ 2^d` and Computable Prime–FKS PHF -/

/-- Run-length decoder mapping Boolean split flags into positive part sizes summing to
`cur + bs.length`. -/
def decodeComp : List Bool → Nat → List Nat
  | [], cur => [cur]
  | true :: bs, cur => cur :: decodeComp bs 1
  | false :: bs, cur => decodeComp bs (cur + 1)

/-- Every part produced by `decodeComp bs cur` is at least `1` when `1 ≤ cur`. -/
theorem decodeComp_ge_one : ∀ (bs : List Bool) {cur : Nat}, 1 ≤ cur →
    ∀ x ∈ decodeComp bs cur, 1 ≤ x
  | [], cur, hcur, x, hx => by simp only [decodeComp, List.mem_singleton] at hx; omega
  | true :: bs, cur, hcur, x, hx => by
      simp only [decodeComp, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact hcur
      · exact decodeComp_ge_one bs (by decide) x htl
  | false :: bs, cur, hcur, x, hx =>
      decodeComp_ge_one bs (by omega) x hx

/-- Total sum of `decodeComp bs cur` equals `cur + bs.length`. -/
theorem decodeComp_sum : ∀ (bs : List Bool) (cur : Nat),
    (decodeComp bs cur).sum = cur + bs.length
  | [], cur => by simp [decodeComp]
  | true :: bs, cur => by
      simp only [decodeComp, List.sum_cons, List.length_cons, decodeComp_sum bs 1]
      omega
  | false :: bs, cur => by
      simp only [decodeComp, List.length_cons, decodeComp_sum bs (cur + 1)]
      omega

private def encodeCompRest : List Nat → List Bool
  | [] => []
  | k :: rest =>
      List.replicate (k - 1) false ++
        if rest.isEmpty then [] else true :: encodeCompRest rest

private theorem decodeComp_false_replicate (m cur : Nat) (bs : List Bool) :
    decodeComp (List.replicate m false ++ bs) cur = decodeComp bs (cur + m) := by
  induction m generalizing cur with
  | zero => simp
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, decodeComp, ih]
      congr 1; omega

private theorem decodeComp_encodeCompRest :
    ∀ (cs : List Nat), cs ≠ [] → (∀ x ∈ cs, 1 ≤ x) →
      decodeComp (encodeCompRest cs) 1 = cs ∧
        (encodeCompRest cs).length + 1 = cs.sum
  | [], hne, _ => absurd rfl hne
  | [k], _, h1 => by
      have hk : 1 ≤ k := h1 k List.mem_cons_self
      simp only [encodeCompRest, List.isEmpty_nil, ↓reduceIte, List.append_nil]
      rw [← List.append_nil (List.replicate (k - 1) false), decodeComp_false_replicate]
      refine ⟨by simp [decodeComp]; omega, by simp; omega⟩
  | k :: a :: rest, _, h1 => by
      have hk : 1 ≤ k := h1 k List.mem_cons_self
      have ih := decodeComp_encodeCompRest (a :: rest) (List.cons_ne_nil _ _)
        fun x hx => h1 x (List.mem_cons_of_mem _ hx)
      have hk1 : 1 + (k - 1) = k := by omega
      have houter : encodeCompRest (k :: a :: rest) =
          List.replicate (k - 1) false ++ true :: encodeCompRest (a :: rest) := rfl
      rw [houter]
      refine ⟨?_, ?_⟩
      · rw [decodeComp_false_replicate]
        simp only [decodeComp, hk1, ih.1]
      · rw [List.length_append, List.length_replicate, List.length_cons, List.sum_cons]
        have h2 := ih.2
        rw [List.sum_cons] at h2
        omega

/-- Enumerate all Boolean lists of exact length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

/-- `allBoolLists k` has length `2 ^ k`. -/
theorem allBoolLists_length : ∀ k : Nat, (allBoolLists k).length = 2 ^ k
  | 0 => by simp [allBoolLists]
  | k + 1 => by
      simp only [allBoolLists, List.length_append, List.length_map, allBoolLists_length k,
        Nat.pow_succ]
      omega

private theorem allBoolLists_elem_length :
    ∀ (k : Nat) (bs : List Bool), bs ∈ allBoolLists k → bs.length = k
  | 0, bs, hbs => by simp [allBoolLists] at hbs; simp [hbs]
  | k + 1, bs, hbs => by
      simp only [allBoolLists, List.mem_append, List.mem_map] at hbs
      rcases hbs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
        simp [allBoolLists_elem_length k t ht]

/-- Every `bs : List Bool` of length `k` lies in `allBoolLists k`. -/
theorem mem_allBoolLists : ∀ (k : Nat) (bs : List Bool), bs.length = k → bs ∈ allBoolLists k
  | 0, [], _ => by simp [allBoolLists]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, false :: bs, h => by
      simp only [allBoolLists, List.mem_append, List.mem_map]
      exact Or.inl ⟨bs, mem_allBoolLists k bs (Nat.succ.inj h), rfl⟩
  | k + 1, true :: bs, h => by
      simp only [allBoolLists, List.mem_append, List.mem_map]
      exact Or.inr ⟨bs, mem_allBoolLists k bs (Nat.succ.inj h), rfl⟩

/-- Computable list `allPosComps d` of all positive integer compositions summing to `d`. -/
def allPosComps (d : Nat) : List (List Nat) :=
  match d with
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map fun bs => decodeComp bs 1

/-- Every composition in `allPosComps d` consists of positive parts summing to `d`. -/
theorem allPosComps_spec (d : Nat) (cs : List Nat) :
    cs ∈ allPosComps d ↔ (∀ x ∈ cs, 1 ≤ x) ∧ cs.sum = d := by
  cases d with
  | zero =>
      simp only [allPosComps, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, hsum⟩
        cases cs with
        | nil => rfl
        | cons x _ =>
            have hx : 1 ≤ x := h1 x List.mem_cons_self
            simp at hsum
            omega
  | succ k =>
      constructor
      · intro h
        simp only [allPosComps, List.mem_map] at h
        rcases h with ⟨bs, hbs, rfl⟩
        have hlen : bs.length = k := allBoolLists_elem_length k bs hbs
        refine ⟨decodeComp_ge_one bs (by decide), ?_⟩
        rw [decodeComp_sum, hlen]
        omega
      · rintro ⟨h1, hsum⟩
        have hne : cs ≠ [] := by
          intro heq; subst heq; simp at hsum
        obtain ⟨hdec, hlen⟩ := decodeComp_encodeCompRest cs hne h1
        rw [hsum] at hlen
        simp only [allPosComps, List.mem_map]
        exact ⟨encodeCompRest cs, mem_allBoolLists k _ (by omega), hdec⟩

/-- Type bound `|T_d| ≤ 2 ^ d`. -/
theorem allPosComps_length_le (d : Nat) : (allPosComps d).length ≤ 2 ^ d := by
  cases d with
  | zero => simp [allPosComps]
  | succ k =>
      simp only [allPosComps, List.length_map, allBoolLists_length]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ k)

/-- Computable Pascal enumeration of all `k`-element descending lists from `{0, ..., n - 1}`. -/
def chooseLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | k + 1, n + 1 => chooseLists (k + 1) n ++ (chooseLists k n).map (n :: ·)

/-- Exact Pascal cardinality `(chooseLists k n).length = n.choose k`. -/
theorem chooseLists_length : ∀ (k n : Nat), (chooseLists k n).length = n.choose k
  | 0, _ => by simp [chooseLists]
  | k + 1, 0 => by simp [chooseLists]
  | k + 1, n + 1 => by
      simp only [chooseLists, List.length_append, List.length_map, chooseLists_length (k + 1) n,
        chooseLists_length k n, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      omega

/-- Every list in `chooseLists k n` has exact length `k`, no duplicates, and entries `< n`. -/
theorem chooseLists_elem_prop :
    ∀ (k n : Nat) (xs : List Nat), xs ∈ chooseLists k n →
      xs.length = k ∧ xs.Nodup ∧ (∀ x ∈ xs, x < n)
  | 0, _, xs, hx => by simp [chooseLists] at hx; subst hx; simp
  | _ + 1, 0, _, hx => by simp [chooseLists] at hx
  | k + 1, n + 1, xs, hx => by
      simp only [chooseLists, List.mem_append, List.mem_map] at hx
      rcases hx with h1 | ⟨tl, htl, rfl⟩
      · obtain ⟨hl, hnd, hlt⟩ := chooseLists_elem_prop (k + 1) n xs h1
        exact ⟨hl, hnd, fun x h => Nat.lt_succ_of_lt (hlt x h)⟩
      · obtain ⟨hl, hnd, hlt⟩ := chooseLists_elem_prop k n tl htl
        refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl n (hlt n hmem), hnd⟩, ?_⟩
        intro x hx'
        rcases List.mem_cons.mp hx' with hxn | hmem
        · rw [hxn]; exact Nat.lt_succ_self n
        · exact Nat.lt_succ_of_lt (hlt x hmem)

private theorem notMem_erase_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      by_cases hxa : x = a
      · subst hxa; simp [List.erase_cons_head, hnd.1]
      · simp [hxa, Ne.symm hxa, notMem_erase_of_nodup a hnd.2]

private theorem mem_chooseLists_of_nodup_lt :
    ∀ (n k : Nat) (xs : List Nat), xs.length = k → xs.Nodup →
      (∀ x ∈ xs, x < n) → ∃ ys ∈ chooseLists k n, ∀ x ∈ xs, x ∈ ys
  | 0, 0, xs, hl, _, _ => ⟨[], by simp [chooseLists], fun x hx => by
      have : xs = [] := List.eq_nil_of_length_eq_zero hl
      subst this; cases hx⟩
  | 0, _ + 1, _, hl, _, hlt => by
      have : _ ≠ [] := List.ne_nil_of_length_eq_add_one hl
      obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil this
      exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | _ + 1, 0, xs, hl, _, _ => ⟨[], by simp [chooseLists], fun x hx => by
      have : xs = [] := List.eq_nil_of_length_eq_zero hl
      subst this; cases hx⟩
  | n + 1, k + 1, xs, hl, hnd, hlt => by
      by_cases hn : n ∈ xs
      · obtain ⟨ys, hys, hsub⟩ := mem_chooseLists_of_nodup_lt n k (xs.erase n)
          (by rw [List.length_erase_of_mem hn, hl]; simp) (hnd.erase n)
          (fun x hx => by
            have hx_ne : x ≠ n := fun h => by
              rw [h] at hx
              exact (notMem_erase_of_nodup n hnd) hx
            have hx_xs := List.mem_of_mem_erase hx
            have := hlt x hx_xs
            omega)
        refine ⟨n :: ys, List.mem_append_right _ (List.mem_map.mpr ⟨ys, hys, rfl⟩), ?_⟩
        intro x hx
        by_cases hxn : x = n
        · subst hxn; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub x ((List.mem_erase_of_ne hxn).mpr hx))
      · obtain ⟨ys, hys, hsub⟩ := mem_chooseLists_of_nodup_lt n (k + 1) xs hl hnd
          (fun x hx => by
            have := hlt x hx
            have hne : x ≠ n := fun h => hn (h ▸ hx)
            omega)
        exact ⟨ys, List.mem_append_left _ hys, hsub⟩

private theorem chooseLists_mem_of_card_le {m q : Nat} (A : Finset (Fin m)) (hcard : A.card ≤ q)
    (hq : q ≤ m) :
    ∃ ys ∈ chooseLists q m, ∀ x ∈ A, x.val ∈ ys := by
  classical
  have hex : ∃ B : Finset (Fin m), A ⊆ B ∧ B.card = q := by
    have hdiff : ∀ (k : Nat) (S : Finset (Fin m)), S.card ≤ k → k ≤ m →
        ∃ T : Finset (Fin m), S ⊆ T ∧ T.card = k := by
      intro k
      induction k with
      | zero =>
          intro S hS _
          exact ⟨S, Finset.Subset.rfl, Nat.le_zero.mp hS⟩
      | succ k ih =>
          intro S hS hk
          by_cases hlt : S.card = k + 1
          · exact ⟨S, Finset.Subset.rfl, hlt⟩
          · obtain ⟨T, hST, hTc⟩ := ih S (by omega) (by omega)
            have hne : T ≠ Finset.univ := by
              intro hu
              have : T.card = m := by rw [hu, Finset.card_univ, Fintype.card_fin]
              omega
            obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (by rw [Finset.card_univ, Fintype.card_fin]; omega : T.card < (Finset.univ : Finset (Fin m)).card)
            exact ⟨insert z T, Finset.Subset.trans hST (Finset.subset_insert z T), by
              rw [Finset.card_insert_of_notMem hz.2, hTc]⟩
    exact hdiff q A hcard hq
  obtain ⟨B, hAB, hBcard⟩ := hex
  let L := ((List.finRange m).filter (fun y => decide (y ∈ B))).map Fin.val
  have hnd : L.Nodup := by
    refine List.Nodup.map Fin.val_injective ((List.nodup_finRange m).filter _)
  have hlen : L.length = q := by
    rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    rw [← hBcard]
    congr 1
    ext x
    simp
  have hlt : ∀ x ∈ L, x < m := fun x hx => by
    simp only [L, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
      true_and] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.isLt
  obtain ⟨ys, hys, hsub⟩ := mem_chooseLists_of_nodup_lt m q L hlen hnd hlt
  refine ⟨ys, hys, fun x hx => hsub x.val ?_⟩
  simp only [L, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact ⟨x, hAB hx, rfl⟩

/-- Computable rank map sending `x.val` via its index in `ys : List Nat` mod `q`. -/
def listRankMap (q : Nat) (hq : 0 < q) (m : Nat) (ys : List Nat) (x : Fin m) : Fin q :=
  ⟨ys.idxOf x.val % q, Nat.mod_lt _ hq⟩

/-- `listRankMap` is injective on `A` whenever `ys.length ≤ q` and `∀ x ∈ A, x.val ∈ ys`. -/
theorem listRankMap_injOn {q : Nat} (hq : 0 < q) (m : Nat) (ys : List Nat)
    (hlen : ys.length ≤ q) {A : Finset (Fin m)} (hsub : ∀ x ∈ A, x.val ∈ ys) :
    Set.InjOn (listRankMap q hq m ys) (A : Set (Fin m)) := by
  intro x hx y hy hxy
  simp only [listRankMap, Fin.mk.injEq] at hxy
  have hxL : x.val ∈ ys := hsub x hx
  have hyL : y.val ∈ ys := hsub y hy
  have hix : ys.idxOf x.val < q := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hxL) hlen
  have hiy : ys.idxOf y.val < q := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hyL) hlen
  have hid : ys.idxOf x.val = ys.idxOf y.val := by
    rwa [Nat.mod_eq_of_lt hix, Nat.mod_eq_of_lt hiy] at hxy
  have hget : ys[ys.idxOf x.val]'(List.idxOf_lt_length_iff.mpr hxL) =
      ys[ys.idxOf y.val]'(List.idxOf_lt_length_iff.mpr hyL) := by
    congr 1
  simp only [List.getElem_idxOf] at hget
  exact Fin.ext hget

/-- Parameterized Prime–FKS hash exponent `K(n, q) = (Nat.log2 n + 1) * q.choose 2 + 1`. -/
def fksPrimeLogBound (n q : Nat) : Nat :=
  (Nat.log2 n + 1) * q.choose 2 + 1

/-- Explicit polynomial prime search upper bound `16 * (K + 1) ^ 2`. -/
def fksPrimeMax (n q : Nat) : Nat :=
  16 * (fksPrimeLogBound n q + 1) ^ 2

/-- Computable explicit `(n, q)`-perfect hash family `fksPrimePHF n q hq` for `0 < q`:
- `q = 1`: single constant hash `fun _ => 0`.
- `q ≥ 2`: two-level Prime + linear mod `q ^ 2` hash composed with `listRankMap`. -/
def fksPrimePHF (n q : Nat) (hq : 0 < q) : List (Fin n → Fin q) :=
  if _ : q = 1 then
    [fun _ => ⟨0, hq⟩]
  else
    let P := fksPrimeMax n q
    let primes := (List.range (P + 1)).filter Nat.Prime
    let subsets := chooseLists q (q ^ 2)
    primes.flatMap fun p =>
      (List.range (max p 2)).flatMap fun a =>
        subsets.map fun ys (x : Fin n) =>
          let z : Nat := ((a * (x.val % p)) % p) % (q ^ 2)
          have hq2 : 0 < q ^ 2 := pow_pos hq 2
          listRankMap q hq (q ^ 2) ys ⟨z, Nat.mod_lt _ hq2⟩

/-- Explicit size upper bound `(fksPrimeMax n q + 1) ^ 2 * (q ^ 2).choose q` for `fksPrimePHF`. -/
theorem fksPrimePHF_length_le (n q : Nat) (hq : 0 < q) :
    (fksPrimePHF n q hq).length ≤ (fksPrimeMax n q + 1) ^ 2 * (q ^ 2).choose q := by
  by_cases hq1 : q = 1
  · subst hq1
    simp only [fksPrimePHF, ↓reduceDIte, List.length_singleton]
    have hpow : 1 ≤ (fksPrimeMax n 1 + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    simpa using hpow
  · simp only [fksPrimePHF, hq1, ↓reduceDIte]
    let P := fksPrimeMax n q
    let primes := (List.range (P + 1)).filter Nat.Prime
    let subsets := chooseLists q (q ^ 2)
    have hps_le : primes.length ≤ P + 1 :=
      le_trans (List.length_filter_le _ _) (by simp)
    have hsub_len : subsets.length = (q ^ 2).choose q := chooseLists_length q (q ^ 2)
    have hinner : ∀ p ∈ primes,
        ((List.range (max p 2)).flatMap fun a => subsets.map fun ys (x : Fin n) =>
          listRankMap q hq (q ^ 2) ys ⟨((a * (x.val % p)) % p) % q ^ 2,
            Nat.mod_lt _ (pow_pos hq 2)⟩).length ≤
        (P + 1) * (q ^ 2).choose q := by
      intro p hp
      have hp_le : p ≤ P := by
        have hmem := (List.mem_filter.mp hp).1
        rw [List.mem_range] at hmem
        omega
      have hmax : max p 2 ≤ P + 1 := by
        rcases le_or_gt p 2 with h | h
        · have h2 : max p 2 = 2 := max_eq_right h
          rw [h2]
          have hP : 1 ≤ P := by
            dsimp [P, fksPrimeMax, fksPrimeLogBound]
            exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) 2)
          omega
        · have : max p 2 = p := max_eq_left (Nat.le_of_lt h)
          omega
      rw [List.length_flatMap]
      have hconst : ((List.range (max p 2)).map fun _ => subsets.length).sum =
          max p 2 * subsets.length := by
        have hrep : (List.range (max p 2)).map (fun _ => subsets.length) =
            List.replicate (max p 2) subsets.length := by
          refine List.ext_getElem (by simp) fun k h1 h2 => by simp
        rw [hrep, List.sum_replicate, smul_eq_mul]
      have hlen_eq : ((List.range (max p 2)).map fun a =>
          (subsets.map fun ys (x : Fin n) => listRankMap q hq (q ^ 2) ys
            ⟨((a * (x.val % p)) % p) % q ^ 2, Nat.mod_lt _ (pow_pos hq 2)⟩).length) =
          (List.range (max p 2)).map fun _ => subsets.length := by
        refine List.map_congr_left fun a _ => List.length_map _
      rw [hlen_eq, hconst, hsub_len]
      exact Nat.mul_le_mul_right _ hmax
    have hflat_le : ∀ {α : Type} (l : List α) (f : α → Nat) (B : Nat),
        (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
      intro α l f B hB
      induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hB a List.mem_cons_self
          have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
          nlinarith
    rw [List.length_flatMap]
    have houter := hflat_le primes
      (fun p => ((List.range (max p 2)).flatMap fun a => subsets.map fun ys (x : Fin n) =>
        listRankMap q hq (q ^ 2) ys
          ⟨((a * (x.val % p)) % p) % q ^ 2, Nat.mod_lt _ (pow_pos hq 2)⟩).length)
      ((P + 1) * (q ^ 2).choose q) hinner
    calc (primes.map _).sum
        ≤ primes.length * ((P + 1) * (q ^ 2).choose q) := houter
      _ ≤ (P + 1) * ((P + 1) * (q ^ 2).choose q) := Nat.mul_le_mul_right _ hps_le
      _ = (fksPrimeMax n q + 1) ^ 2 * (q ^ 2).choose q := by
          dsimp [P]; ring

private theorem nat_lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; decide
  · exact Nat.lt_log2_self

private theorem fks_pair_product_lt {n q : Nat} (S : Finset (Fin n)) (hcard : S.card ≤ q) :
    let pairs := (S ×ˢ S).filter fun p => p.1.val < p.2.val
    0 < (∏ p ∈ pairs, (p.2.val - p.1.val)) ∧
    pairs.card ≤ q.choose 2 ∧
    (∏ p ∈ pairs, (p.2.val - p.1.val)) < 2 ^ fksPrimeLogBound n q := by
  classical
  intro pairs
  have hpos : 0 < ∏ p ∈ pairs, (p.2.val - p.1.val) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Finset.mem_filter.mp hp).2
  have hpc_le : pairs.card ≤ q.choose 2 := by
    have hmap : pairs.card = (S.powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hne : p.1 ≠ p.2 := fun h => by rw [h] at hmem; omega
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, Finset.card_pair hne⟩
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact (Finset.mem_product.mp hmem.1).1
        · rw [Finset.mem_singleton.mp hx2]; exact (Finset.mem_product.mp hmem.1).2
      · intro p1 hp1 p2 hp2 heq
        have hlt1 := (Finset.mem_filter.mp hp1).2
        have hlt2 := (Finset.mem_filter.mp hp2).2
        have h1mem : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        have h2mem : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp h1mem with h11 | h12
        · rcases Finset.mem_insert.mp h2mem with h21 | h22
          · rw [h11, h21] at hlt1; omega
          · exact Prod.ext h11 (Finset.mem_singleton.mp h22)
        · have h12' := Finset.mem_singleton.mp h12
          rcases Finset.mem_insert.mp h2mem with h21 | h22
          · rw [h12', h21] at hlt1; omega
          · rw [h12', Finset.mem_singleton.mp h22] at hlt1; omega
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        rcases Finset.card_eq_two.mp hT.2 with ⟨x, y, hxy, rfl⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
        · refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hT.1 (Finset.mem_insert_self _ _), hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
            hlt⟩, rfl⟩
        · refine ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              hT.1 (Finset.mem_insert_self _ _)⟩, hgt⟩, Finset.pair_comm y x⟩
    rw [hmap, Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 hcard
  refine ⟨hpos, hpc_le, ?_⟩
  have hterm_le : ∀ p ∈ pairs, p.2.val - p.1.val ≤ 2 ^ (Nat.log2 n + 1) := fun p _ =>
    le_trans (by omega : p.2.val - p.1.val ≤ n) (le_of_lt (nat_lt_two_pow_log2_succ n))
  calc (∏ p ∈ pairs, (p.2.val - p.1.val))
      ≤ ∏ _p ∈ pairs, 2 ^ (Nat.log2 n + 1) := by
        gcongr with p hp
        exact hterm_le p hp
    _ = (2 ^ (Nat.log2 n + 1)) ^ pairs.card := Finset.prod_const _
    _ = 2 ^ ((Nat.log2 n + 1) * pairs.card) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ ((Nat.log2 n + 1) * q.choose 2) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hpc_le)
    _ < 2 ^ fksPrimeLogBound n q :=
        Nat.pow_lt_pow_right (by decide) (by unfold fksPrimeLogBound; omega)

private theorem zmod_natCast_eq_iff {p a b : Nat} (ha : a < p) (hb : b < p) :
    ((a : ZMod p) = (b : ZMod p)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro hmod
    have hma := Nat.mod_eq_of_lt ha
    have hmb := Nat.mod_eq_of_lt hb
    rw [← hma, ← hmb]
    exact hmod
  · intro hab; subst hab; rfl

/-- **Explicit Perfect Hash Family Property:**
For any `S : Finset (Fin n)` of cardinality `S.card ≤ q` (`0 < q`), there exists
`ζ ∈ fksPrimePHF n q hq` injective on `S`. -/
theorem fksPrimePHF_is_injective {n q : Nat} (hq : 0 < q) {S : Finset (Fin n)}
    (hcard : S.card ≤ q) :
    ∃ ζ ∈ fksPrimePHF n q hq, Set.InjOn ζ (S : Set (Fin n)) := by
  classical
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨fun _ => ⟨0, hq⟩, by simp [fksPrimePHF], ?_⟩
    intro x hx y hy _
    exact (Finset.card_le_one.mp hcard) x hx y hy
  · have hq2 : 2 ≤ q := by omega
    have hq2_pos : 0 < q ^ 2 := pow_pos hq 2
    let pairs := (S ×ˢ S).filter fun p => p.1.val < p.2.val
    obtain ⟨hpos, hpc_le, hlt⟩ := fks_pair_product_lt S hcard
    obtain ⟨p, hp_mem, hp_ndvd⟩ :=
      PNP.AJMRSparseAndPlusMinusRegularNCPIT.exists_prime_not_dvd_of_lt_pow hpos hlt
    rw [Finset.mem_filter, Finset.mem_range] at hp_mem
    have hp_prime : Nat.Prime p := hp_mem.2
    have hp_fact : Fact p.Prime := ⟨hp_prime⟩
    have : Fact p.Prime := hp_fact
    have hinj_modp : Set.InjOn (fun x : Fin n => x.val % p) (S : Set (Fin n)) := by
      intro x hx y hy hmod
      by_contra hne
      have hdvd : ∀ u v : Fin n, u ∈ S → v ∈ S → u.val < v.val →
          u.val % p = v.val % p → False := fun u v hu hv huv hm => by
        have hdvd_diff : p ∣ (v.val - u.val) := (Nat.modEq_iff_dvd' (Nat.le_of_lt huv)).mp hm
        have hpair : (u, v) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
        have hdvd_prod : p ∣ ∏ pr ∈ pairs, (pr.2.val - pr.1.val) :=
          dvd_trans hdvd_diff (Finset.dvd_prod_of_mem _ hpair)
        exact hp_ndvd hdvd_prod
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_xy | hlt_yx
      · exact hdvd x y hx hy hlt_xy hmod
      · exact hdvd y x hy hx hlt_yx hmod.symm
    have hex_a : ∃ a : Nat, 1 ≤ a ∧ a < p ∧
        Set.InjOn (fun x : Fin n => ((a * (x.val % p)) % p) % (q ^ 2)) (S : Set (Fin n)) := by
      by_cases hp_le : p ≤ q ^ 2
      · refine ⟨1, le_rfl, hp_prime.one_lt, ?_⟩
        intro x hx y hy hxy
        have hlt_x : x.val % p < q ^ 2 := lt_of_lt_of_le (Nat.mod_lt _ hp_prime.pos) hp_le
        have hlt_y : y.val % p < q ^ 2 := lt_of_lt_of_le (Nat.mod_lt _ hp_prime.pos) hp_le
        simp only [Nat.one_mul, Nat.mod_mod_of_dvd _ (dvd_refl _),
          Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y] at hxy
        exact hinj_modp hx hy hxy
      · have hq2_lt_p : q ^ 2 < p := Nat.lt_of_not_le hp_le
        let R := (p - 1) / (q ^ 2)
        have hR_pos : 1 ≤ R := Nat.div_pos (by omega) hq2_pos
        have hbad_per_pair : ∀ pr ∈ pairs,
            ((Finset.Ico 1 p).filter fun a =>
              ((a * (pr.1.val % p)) % p) % (q ^ 2) =
                ((a * (pr.2.val % p)) % p) % (q ^ 2)).card ≤ 2 * R := by
          intro pr hpr
          have hm := Finset.mem_filter.mp hpr
          have h1S := (Finset.mem_product.mp hm.1).1
          have h2S := (Finset.mem_product.mp hm.1).2
          have hne_pair : pr.1 ≠ pr.2 := fun h => by rw [h] at hm; omega
          have hmod_ne : pr.1.val % p ≠ pr.2.val % p := fun h => hne_pair (hinj_modp h1S h2S h)
          let Δ : ZMod p := ((pr.1.val % p : Nat) : ZMod p) - ((pr.2.val % p : Nat) : ZMod p)
          have hΔ_nz : Δ ≠ 0 := by
            intro h0
            have heq_z : ((pr.1.val % p : Nat) : ZMod p) = ((pr.2.val % p : Nat) : ZMod p) :=
              sub_eq_zero.mp h0
            exact hmod_ne ((zmod_natCast_eq_iff
              (Nat.mod_lt _ hp_prime.pos) (Nat.mod_lt _ hp_prime.pos)).mp heq_z)
          let candPos : Finset (ZMod p) :=
            (Finset.Icc 1 R).image fun t => (((t * (q ^ 2) : Nat) : ZMod p) * Δ⁻¹)
          let candNeg : Finset (ZMod p) :=
            (Finset.Icc 1 R).image fun t => (-(((t * (q ^ 2) : Nat) : ZMod p) * Δ⁻¹))
          have hsub_cand : ((Finset.Ico 1 p).filter fun a =>
              ((a * (pr.1.val % p)) % p) % (q ^ 2) =
                ((a * (pr.2.val % p)) % p) % (q ^ 2)).image (fun a : Nat => (a : ZMod p)) ⊆
              candPos ∪ candNeg := by
            rintro z hz
            rw [Finset.mem_image] at hz
            rcases hz with ⟨a, ha, rfl⟩
            rw [Finset.mem_filter, Finset.mem_Ico] at ha
            let z1 := (a * (pr.1.val % p)) % p
            let z2 := (a * (pr.2.val % p)) % p
            have hz1_lt : z1 < p := Nat.mod_lt _ hp_prime.pos
            have hz2_lt : z2 < p := Nat.mod_lt _ hp_prime.pos
            have hz1_c : ((z1 : Nat) : ZMod p) = (a : ZMod p) * ((pr.1.val % p : Nat) : ZMod p) := by
              simp [z1, ZMod.natCast_mod, Nat.cast_mul]
            have hz2_c : ((z2 : Nat) : ZMod p) = (a : ZMod p) * ((pr.2.val % p : Nat) : ZMod p) := by
              simp [z2, ZMod.natCast_mod, Nat.cast_mul]
            have hz_ne : z1 ≠ z2 := by
              intro heq
              have heq_z : ((z1 : Nat) : ZMod p) = ((z2 : Nat) : ZMod p) := by rw [heq]
              have ha_nz : (a : ZMod p) ≠ 0 := by
                intro h0
                have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
                have := Nat.le_of_dvd ha.1.1 hdvd
                omega
              rw [hz1_c, hz2_c] at heq_z
              have hmul0 : (a : ZMod p) * Δ = 0 := by
                dsimp [Δ]; rw [mul_sub, sub_eq_zero]; exact heq_z
              rcases mul_eq_zero.mp hmul0 with h | h
              · exact ha_nz h
              · exact hΔ_nz h
            have hdiff_mem : ∀ u v : Nat, u < p → v < p → u < v → u % (q ^ 2) = v % (q ^ 2) →
                ∃ t ∈ Finset.Icc 1 R, v - u = t * (q ^ 2) := fun u v _ hv huv hmod => by
              have hdvd : q ^ 2 ∣ v - u := (Nat.modEq_iff_dvd' (Nat.le_of_lt huv)).mp hmod
              rcases hdvd with ⟨t, ht⟩
              have ht1 : 1 ≤ t := by
                by_contra h0
                have ht0 : t = 0 := by omega
                rw [ht0, mul_zero] at ht
                omega
              have hmul_le : t * q ^ 2 ≤ p - 1 := by
                rw [mul_comm, ← ht]
                omega
              have htR : t ≤ R := (Nat.le_div_iff_mul_le hq2_pos).mpr hmul_le
              exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, htR⟩, by rw [ht, mul_comm]⟩
            rcases lt_or_gt_of_ne hz_ne with h12 | h21
            · obtain ⟨t, ht, hdiff⟩ := hdiff_mem z1 z2 hz1_lt hz2_lt h12 ha.2
              have hzp : ((z2 : Nat) : ZMod p) - ((z1 : Nat) : ZMod p) =
                  ((t * q ^ 2 : Nat) : ZMod p) := by
                rw [← hdiff, Nat.cast_sub (Nat.le_of_lt h12)]
              have haΔ : (a : ZMod p) * Δ = -((t * q ^ 2 : Nat) : ZMod p) := by
                dsimp [Δ]
                rw [mul_sub, ← hz1_c, ← hz2_c, ← hzp]
                ring
              have ha_eq : (a : ZMod p) = -(((t * q ^ 2 : Nat) : ZMod p) * Δ⁻¹) := by
                calc (a : ZMod p)
                    = ((a : ZMod p) * Δ) * Δ⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hΔ_nz, mul_one]
                  _ = _ := by rw [haΔ, neg_mul]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, ha_eq.symm⟩)
            · obtain ⟨t, ht, hdiff⟩ := hdiff_mem z2 z1 hz2_lt hz1_lt h21 ha.2.symm
              have hzp : ((z1 : Nat) : ZMod p) - ((z2 : Nat) : ZMod p) =
                  ((t * q ^ 2 : Nat) : ZMod p) := by
                rw [← hdiff, Nat.cast_sub (Nat.le_of_lt h21)]
              have haΔ : (a : ZMod p) * Δ = ((t * q ^ 2 : Nat) : ZMod p) := by
                dsimp [Δ]
                rw [mul_sub, ← hz1_c, ← hz2_c, ← hzp]
              have ha_eq : (a : ZMod p) = ((t * q ^ 2 : Nat) : ZMod p) * Δ⁻¹ := by
                calc (a : ZMod p)
                    = ((a : ZMod p) * Δ) * Δ⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hΔ_nz, mul_one]
                  _ = _ := by rw [haΔ]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, ha_eq.symm⟩)
          have hinj_a : Set.InjOn (fun a : Nat => (a : ZMod p))
              ((Finset.Ico 1 p).filter fun a =>
                ((a * (pr.1.val % p)) % p) % q ^ 2 =
                  ((a * (pr.2.val % p)) % p) % q ^ 2 : Set Nat) := by
            intro a1 ha1 a2 ha2 heq
            have ha1_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha1).1).2
            have ha2_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha2).1).2
            exact (zmod_natCast_eq_iff ha1_lt ha2_lt).mp heq
          calc ((Finset.Ico 1 p).filter fun a =>
                ((a * (pr.1.val % p)) % p) % q ^ 2 =
                  ((a * (pr.2.val % p)) % p) % q ^ 2).card
              = (((Finset.Ico 1 p).filter fun a =>
                  ((a * (pr.1.val % p)) % p) % q ^ 2 =
                    ((a * (pr.2.val % p)) % p) % q ^ 2).image (fun a : Nat => (a : ZMod p))).card :=
                  (Finset.card_image_of_injOn hinj_a).symm
            _ ≤ (candPos ∪ candNeg).card := Finset.card_le_card hsub_cand
            _ ≤ candPos.card + candNeg.card := Finset.card_union_le _ _
            _ ≤ (Finset.Icc 1 R).card + (Finset.Icc 1 R).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * R := by simp [Nat.card_Icc]; omega
        let badA := pairs.biUnion fun pr =>
          (Finset.Ico 1 p).filter fun a =>
            ((a * (pr.1.val % p)) % p) % (q ^ 2) =
              ((a * (pr.2.val % p)) % p) % (q ^ 2)
        have hbad_lt : badA.card < (Finset.Ico 1 p).card := by
          have h1 : badA.card ≤ ∑ pr ∈ pairs,
              ((Finset.Ico 1 p).filter fun a =>
                ((a * (pr.1.val % p)) % p) % (q ^ 2) =
                  ((a * (pr.2.val % p)) % p) % (q ^ 2)).card := Finset.card_biUnion_le
          have h2 : (∑ pr ∈ pairs,
              ((Finset.Ico 1 p).filter fun a =>
                ((a * (pr.1.val % p)) % p) % (q ^ 2) =
                  ((a * (pr.2.val % p)) % p) % (q ^ 2)).card) ≤ pairs.card * (2 * R) := by
            calc _ ≤ ∑ _pr ∈ pairs, (2 * R) := Finset.sum_le_sum hbad_per_pair
              _ = pairs.card * (2 * R) := by rw [Finset.sum_const, smul_eq_mul]
          have h3 : q.choose 2 * (2 * R) ≤ q * (q - 1) * R := by
            have hc2 : q.choose 2 * 2 ≤ q * (q - 1) := by
              rw [Nat.choose_two_right, Nat.mul_comm]
              exact Nat.mul_div_le (q * (q - 1)) 2
            calc q.choose 2 * (2 * R) = (q.choose 2 * 2) * R := by ring
              _ ≤ (q * (q - 1)) * R := Nat.mul_le_mul_right R hc2
          have h4 : q * (q - 1) < q ^ 2 := by
            rw [sq]
            exact Nat.mul_lt_mul_of_pos_left (by omega) hq
          have h5 : q * (q - 1) * R < q ^ 2 * R := Nat.mul_lt_mul_of_pos_right h4 hR_pos
          have h6 : q ^ 2 * R ≤ p - 1 := by
            dsimp [R]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (q ^ 2)
          have hico : (Finset.Ico 1 p).card = p - 1 := by simp [Nat.card_Ico]
          have hmid : pairs.card * (2 * R) ≤ q.choose 2 * (2 * R) :=
            Nat.mul_le_mul_right _ hpc_le
          omega
        obtain ⟨a, ha_ico, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
        rw [Finset.mem_Ico] at ha_ico
        refine ⟨a, ha_ico.1, ha_ico.2, ?_⟩
        intro x hx y hy hxy
        by_contra hne
        have hin_pairs : ∀ u v : Fin n, u ∈ S → v ∈ S → u.val < v.val →
            ((a * (u.val % p)) % p) % (q ^ 2) = ((a * (v.val % p)) % p) % (q ^ 2) → False :=
          fun u v hu hv huv hm => by
            apply ha_not
            exact Finset.mem_biUnion.mpr ⟨(u, v),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ha_ico, hm⟩⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_xy | hlt_yx
        · exact hin_pairs x y hx hy hlt_xy hxy
        · exact hin_pairs y x hy hx hlt_yx hxy.symm
    obtain ⟨a, _, ha_lt, ha_inj⟩ := hex_a
    let hmod2 : Fin n → Fin (q ^ 2) := fun x =>
      ⟨((a * (x.val % p)) % p) % (q ^ 2), Nat.mod_lt _ hq2_pos⟩
    let img := S.image hmod2
    have himg_card : img.card ≤ q := le_trans Finset.card_image_le hcard
    have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
    obtain ⟨ys, hys_mem, hys_sub⟩ := chooseLists_mem_of_card_le img himg_card hq_le_q2
    have hys_len : ys.length ≤ q := le_of_eq (chooseLists_elem_prop q (q ^ 2) ys hys_mem).1
    let ζ : Fin n → Fin q := fun x => listRankMap q hq (q ^ 2) ys (hmod2 x)
    refine ⟨ζ, ?_, ?_⟩
    · simp only [fksPrimePHF, hq1, ↓reduceDIte, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range]
      refine ⟨p, ⟨hp_mem.1, decide_eq_true hp_prime⟩, a, ?_, ys, hys_mem, rfl⟩
      exact lt_of_lt_of_le ha_lt (le_max_left p 2)
    · intro x hx y hy hxy
      have hinj_rank := listRankMap_injOn hq (q ^ 2) ys hys_len hys_sub
      have heq_m := hinj_rank (Finset.mem_image_of_mem hmod2 hx)
        (Finset.mem_image_of_mem hmod2 hy) hxy
      exact ha_inj hx hy (congrArg Fin.val heq_m)

/-! ## Section 3: Slot-Indexed Multilinearization, Outer-Bucket `P_{ζ, e}`, and `Theorem 3` -/

/-- Lift `C : HomogDepth3SPS R m d` onto slot-indexed variables `Fin (m * q)` via `typePartList d e`
(`(i, j)` encoded by `finProdFinEquiv`), using `blockHadamardLF` for each slot (`[ACDM-E2]`). -/
def liftTypeCircuit {R : Type} [CommSemiring R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) : HomogDepth3SPS R (m * cs.length) cs.length where
  gates := C.gates.flatMap fun G =>
    (typePartList d cs.get).map fun f =>
      { coeff := G.coeff
        factors := fun j p =>
          let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
          if ij.2 = j then
            blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
          else 0 }

/-- Exact gate count of `liftTypeCircuit C cs`: `≤ C.size * cs.length ^ d`. -/
theorem liftTypeCircuit_size_le {R : Type} [CommSemiring R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) :
    (liftTypeCircuit C cs).size ≤ C.size * cs.length ^ d := by
  unfold liftTypeCircuit HomogDepth3SPS.size
  rw [List.length_flatMap]
  have h1 : ∀ l : List (HomogDepth3Gate R m d),
      (l.map fun _ => ((typePartList d cs.get).map fun _ => ()).length).sum ≤
        l.length * cs.length ^ d := fun l => by
    induction l with
    | nil => simp
    | cons _ tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map] at ih ⊢
        have htp := typePartList_length_le d cs.get
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have heq : (C.gates.map fun G => ((typePartList d cs.get).map fun f =>
      ({ coeff := G.coeff
         factors := fun j p =>
           let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
           if ij.2 = j then
             blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
           else 0 } : HomogDepth3Gate R (m * cs.length) cs.length)).length).sum =
      (C.gates.map fun _ => ((typePartList d cs.get).map fun _ => ()).length).sum := by
    congr 1
    refine List.map_congr_left fun _ _ => by simp
  rw [heq]
  exact h1 C.gates

/-- Single-gate outer-bucket PHF filter `P_{ζ, e} = ∏_k ∑_j ∑_{i ∈ ζ⁻¹(k)} z_{i, j}`
(`[P2-ACDM18-E1-TWO-LAYER-GF2-FIX]`), preventing collision and `GF(2)` multiset collapse. -/
def phfBucketGate (R : Type) [One R] [Zero R] {m q : Nat}
    (ζ : Fin m → Fin q) : HomogDepth3Gate R (m * q) q where
  coeff := 1
  factors k p :=
    if ζ ((finProdFinEquiv (m := m) (n := q)).symm p).1 = k then 1 else 0

/-- Single-gate circuit wrapping `phfBucketGate`. -/
def phfBucketCircuit (R : Type) [One R] [Zero R] {m q : Nat}
    (ζ : Fin m → Fin q) : HomogDepth3SPS R (m * q) q where
  gates := [phfBucketGate R ζ]

/-- Size of `phfBucketCircuit` is `1`. -/
@[simp] theorem phfBucketCircuit_size (R : Type) [One R] [Zero R] {m q : Nat}
    (ζ : Fin m → Fin q) :
    (phfBucketCircuit R ζ).size = 1 := rfl

/-- Filtered multilinear Ryser depth-3 circuit `C'_{ζ, e} = C'_e ∘_s P_{ζ, e}` via `Lemma 5`. -/
noncomputable def phfFilteredCircuit {R : Type} [CommRing R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) (ζ : Fin m → Fin cs.length) :
    HomogDepth3SPS R (m * cs.length) cs.length :=
  ryserScaledHadamardCircuit (liftTypeCircuit C cs) (phfBucketCircuit R ζ)

/-- Exact size upper bound for `phfFilteredCircuit`: `≤ C.size * cs.length ^ d * 2 ^ cs.length`. -/
theorem phfFilteredCircuit_size_le {R : Type} [CommRing R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) (ζ : Fin m → Fin cs.length) :
    (phfFilteredCircuit C cs ζ).size ≤ C.size * cs.length ^ d * 2 ^ cs.length := by
  unfold phfFilteredCircuit
  rw [(ryserScaledHadamardCircuit_spec _ _).1, phfBucketCircuit_size, mul_one]
  exact Nat.mul_le_mul_right _ (liftTypeCircuit_size_le C cs)

private theorem prod_fin_single_eq_monomial {R : Type} [CommSemiring R] {N q : Nat}
    (h : Fin q → Fin N) :
    (∏ k : Fin q, (MvPolynomial.X (h k) : MvPolynomial (Fin N) R)) =
      MvPolynomial.monomial (∑ k : Fin q, Finsupp.single (h k) 1) 1 := by
  induction (Finset.univ : Finset (Fin q)) using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- Every monomial in `(phfBucketCircuit R ζ).toMvPoly.support` is multilinear (`m p ≤ 1`). -/
theorem phfBucketCircuit_isMultilinear {R : Type} [CommRing R] {m q : Nat}
    (ζ : Fin m → Fin q) :
    IsMultilinear (phfBucketCircuit R ζ).toMvPoly := by
  classical
  have hpoly : (phfBucketCircuit R ζ).toMvPoly =
      ∑ h : Fin q → Fin (m * q),
        MvPolynomial.monomial (∑ k : Fin q, Finsupp.single (h k) 1)
          (∏ k : Fin q, if ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k then (1 : R) else 0) := by
    simp only [phfBucketCircuit, HomogDepth3SPS.toMvPoly, List.map_singleton, List.sum_singleton,
      HomogDepth3Gate.toMvPoly, phfBucketGate, map_one, one_mul, homogLFToMvPoly]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin (m * q)) R) _ _,
      prod_fin_single_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  intro μ hμ v
  rw [hpoly] at hμ
  have hmem : μ ∈ (Finset.univ : Finset (Fin q → Fin (m * q))).biUnion fun h =>
      (MvPolynomial.monomial (∑ k : Fin q, Finsupp.single (h k) 1)
        (∏ k : Fin q, if ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k then (1 : R) else 0)).support :=
    MvPolynomial.support_sum hμ
  rcases Finset.mem_biUnion.mp hmem with ⟨h, _, hh⟩
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hh)
  have hnz : (∏ k : Fin q, if ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k
      then (1 : R) else 0) ≠ 0 := fun hz => by
    rw [hz, MvPolynomial.monomial_zero] at hh
    simp at hh
  have hbucket : ∀ k : Fin q, ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k := fun k => by
    by_contra hne
    apply hnz
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases heqc : ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k
    · exact absurd heqc hne
    · simp only [heqc, ↓reduceIte]
  have hinj_h : Function.Injective h := fun k₁ k₂ h12 => by
    rw [← hbucket k₁, ← hbucket k₂, h12]
  subst heq
  rw [Finsupp.finsetSum_apply]
  by_cases hex : ∃ k : Fin q, h k = v
  · rcases hex with ⟨k₀, rfl⟩
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hinj_h.eq_iff, hk]
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  · rw [Finset.sum_eq_zero]
    · omega
    · intro k _
      have hne : h k ≠ v := fun he => hex ⟨k, he⟩
      rw [Finsupp.single_apply]
      split_ifs with heqc
      · exact absurd heqc hne
      · rfl

/-- **Multilinearity of `phfFilteredCircuit C cs ζ` over EVERY `[CommRing R]` (`GF(2)` included):**
every monomial in its support has degree `≤ 1` in each variable `z_{i, j}`. -/
theorem phfFilteredCircuit_isMultilinear {R : Type} [CommRing R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) (ζ : Fin m → Fin cs.length) :
    IsMultilinear (phfFilteredCircuit C cs ζ).toMvPoly := by
  unfold phfFilteredCircuit
  rw [(ryserScaledHadamardCircuit_spec _ _).2]
  intro μ hμ v
  have hmem : μ ∈ (phfBucketCircuit R ζ).toMvPoly.support := by
    rw [MvPolynomial.mem_support_iff, coeff_scaledHadamard] at hμ
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hμ)
  exact phfBucketCircuit_isMultilinear ζ μ hmem v

/-- Canonical slot-monomial `∏_{j : Fin q} z_{u j, j}` associated to `u : Fin q → Fin m`. -/
noncomputable def slotMonom {m q : Nat} (u : Fin q → Fin m) : Fin (m * q) →₀ Nat :=
  ∑ j : Fin q, Finsupp.single (finProdFinEquiv (m := m) (n := q) (u j, j)) 1

private theorem slotMonom_monomFact {m q : Nat} (u : Fin q → Fin m) :
    monomFact (slotMonom u) = 1 := by
  unfold monomFact slotMonom
  refine Finset.prod_eq_one fun p _ => ?_
  rw [Finsupp.finsetSum_apply]
  let j₀ := (finProdFinEquiv (m := m) (n := q)).symm p |>.2
  by_cases hp : finProdFinEquiv (m := m) (n := q) (u j₀, j₀) = p
  · rw [Finset.sum_eq_single j₀]
    · simp [hp]
    · intro j _ hj
      have hne : finProdFinEquiv (m := m) (n := q) (u j, j) ≠ p := fun heq => by
        have := congrArg (fun x => ((finProdFinEquiv (m := m) (n := q)).symm x).2) heq
        simp only [finProdFinEquiv.symm_apply_apply] at this
        exact hj this
      rw [Finsupp.single_apply]
      split_ifs with heqc
      · exact absurd heqc hne
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  · have hzero : (∑ j : Fin q, (Finsupp.single (finProdFinEquiv (m := m) (n := q) (u j, j)) 1) p) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : finProdFinEquiv (m := m) (n := q) (u j, j) ≠ p := fun heq => by
        have hj := congrArg (fun x => ((finProdFinEquiv (m := m) (n := q)).symm x).2) heq
        simp only [finProdFinEquiv.symm_apply_apply] at hj
        change j = j₀ at hj
        rw [← hj] at hp
        exact hp heq
      rw [Finsupp.single_apply]
      split_ifs with heqc
      · exact absurd heqc hne
      · rfl
    simp [hzero]

private theorem coeff_liftTypeCircuit_slotMonom {R : Type} [CommSemiring R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) (hsum : cs.sum = d)
    (u : Fin cs.length → Fin m) (hu : Function.Injective u) :
    (liftTypeCircuit C cs).toMvPoly.coeff (slotMonom u) =
      C.toMvPoly.coeff (∑ j : Fin cs.length, Finsupp.single (u j) (cs.get j)) := by
  classical
  have hslot_inj : Function.Injective (slotMonom (m := m) (q := cs.length)) := by
    intro v₁ v₂ heq
    ext j
    have hpt := congrFun (congrArg DFunLike.coe heq)
      (finProdFinEquiv (m := m) (n := cs.length) (v₁ j, j))
    simp only [slotMonom, Finsupp.finsetSum_apply] at hpt
    have hl : (∑ k : Fin cs.length,
        (Finsupp.single (finProdFinEquiv (m := m) (n := cs.length) (v₁ k, k)) 1)
          (finProdFinEquiv (m := m) (n := cs.length) (v₁ j, j))) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hne : finProdFinEquiv (m := m) (n := cs.length) (v₁ k, k) ≠
            finProdFinEquiv (m := m) (n := cs.length) (v₁ j, j) := fun h => by
          have := congrArg Prod.snd (finProdFinEquiv.injective h)
          exact hk this
        rw [Finsupp.single_apply]
        split_ifs with heqc
        · exact absurd heqc hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hl] at hpt
    have hmem : v₂ j = v₁ j := by
      by_contra hne
      have hzr : (∑ k : Fin cs.length,
          (Finsupp.single (finProdFinEquiv (m := m) (n := cs.length) (v₂ k, k)) 1)
            (finProdFinEquiv (m := m) (n := cs.length) (v₁ j, j))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne_p : finProdFinEquiv (m := m) (n := cs.length) (v₂ k, k) ≠
            finProdFinEquiv (m := m) (n := cs.length) (v₁ j, j) := fun h => by
          have hp := finProdFinEquiv.injective h
          have hk : k = j := congrArg Prod.snd hp
          subst hk
          exact hne (congrArg Prod.fst hp)
        rw [Finsupp.single_apply]
        split_ifs with heqc
        · exact absurd heqc hne_p
        · rfl
      omega
    exact congrArg Fin.val hmem.symm
  have hsum_cs : (∑ j : Fin cs.length, cs.get j) = d := by
    rw [← hsum]
    conv_rhs => rw [← List.ofFn_get cs]
    exact (Fin.sum_ofFn cs.get).symm
  have hgate : ∀ (G : HomogDepth3Gate R m d),
      ((typePartList d cs.get).map fun f =>
        ({ coeff := G.coeff
           factors := fun j p =>
             let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
             if ij.2 = j then
               blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
             else 0 } : HomogDepth3Gate R (m * cs.length) cs.length).toMvPoly).sum.coeff
          (slotMonom u) =
        G.toMvPoly.coeff (∑ j : Fin cs.length, Finsupp.single (u j) (cs.get j)) := fun G => by
    let gMv : (Fin d → Fin cs.length) → MvPolynomial (Fin (m * cs.length)) R := fun f =>
      ({ coeff := G.coeff
         factors := fun j p =>
           let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
           if ij.2 = j then
             blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
           else 0 } : HomogDepth3Gate R (m * cs.length) cs.length).toMvPoly
    have hmap_sum : ∀ l : List (Fin d → Fin cs.length),
        (l.map gMv).sum.coeff (slotMonom u) = (l.map fun f => (gMv f).coeff (slotMonom u)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    change ((typePartList d cs.get).map gMv).sum.coeff (slotMonom u) = _
    rw [hmap_sum]
    have hterm : ∀ f : Fin d → Fin cs.length,
        (gMv f).coeff (slotMonom u) =
          G.coeff * ∏ j : Fin cs.length,
            blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (u j) := fun f => by
      dsimp only [gMv, HomogDepth3Gate.toMvPoly]
      rw [MvPolynomial.coeff_C_mul]
      congr 1
      have hlfs : ∀ j : Fin cs.length,
          homogLFToMvPoly (fun p =>
            let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
            if ij.2 = j then
              blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
            else 0) =
          ∑ i : Fin m,
            MvPolynomial.C (blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors i) *
              MvPolynomial.X (finProdFinEquiv (m := m) (n := cs.length) (i, j)) := fun j => by
        unfold homogLFToMvPoly
        rw [← Fintype.sum_equiv (finProdFinEquiv (m := m) (n := cs.length)) _ _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun i _ => by simp
        · intro k _ hk
          refine Finset.sum_eq_zero fun i _ => by simp [hk]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [Finset.prod_congr rfl fun j _ => hlfs j, Fintype.prod_sum, MvPolynomial.coeff_sum]
      have hsingle : ∀ v : Fin cs.length → Fin m,
          (∏ j : Fin cs.length,
            MvPolynomial.C (blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (v j)) *
              (MvPolynomial.X (finProdFinEquiv (m := m) (n := cs.length) (v j, j)) :
                MvPolynomial (Fin (m * cs.length)) R)) =
          MvPolynomial.monomial (slotMonom v)
            (∏ j : Fin cs.length,
              blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (v j)) := fun v => by
        rw [Finset.prod_mul_distrib,
          ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin (m * cs.length)) R) _ _]
        have hx : (∏ j : Fin cs.length,
            (MvPolynomial.X (finProdFinEquiv (m := m) (n := cs.length) (v j, j)) :
              MvPolynomial (Fin (m * cs.length)) R)) =
            MvPolynomial.monomial (slotMonom v) 1 := prod_fin_single_eq_monomial _
        rw [hx, MvPolynomial.C_mul_monomial, mul_one]
      simp_rw [hsingle, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv
        have hne : slotMonom v ≠ slotMonom u := fun h => hv (hslot_inj h)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    have hmap_c : ((typePartList d cs.get).map fun f => (gMv f).coeff (slotMonom u)) =
        (typePartList d cs.get).map fun f =>
          G.coeff * ∏ j : Fin cs.length,
            blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (u j) :=
      List.map_congr_left fun f _ => hterm f
    rw [hmap_c]
    have hmul_sum : ∀ l : List (Fin d → Fin cs.length),
        (l.map fun f => G.coeff * ∏ j : Fin cs.length,
          blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (u j)).sum =
        G.coeff * (l.map fun f => ∏ j : Fin cs.length,
          blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (u j)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rw [hmul_sum, ← lemma6_typePart_prod_coeff G.factors u hu cs.get hsum_cs]
    simp [HomogDepth3Gate.toMvPoly, MvPolynomial.coeff_C_mul]
  unfold liftTypeCircuit HomogDepth3SPS.toMvPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons G tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ih ⊢
      rw [ih, List.map_map]
      congr 1
      exact hgate G

private theorem liftTypeCircuit_support_subset_slotMonom {R : Type} [CommSemiring R] {m d : Nat}
    (C : HomogDepth3SPS R m d) (cs : List Nat) {μ : Fin (m * cs.length) →₀ Nat}
    (hμ : μ ∈ (liftTypeCircuit C cs).toMvPoly.support) :
    ∃ u : Fin cs.length → Fin m, μ = slotMonom u := by
  classical
  unfold liftTypeCircuit HomogDepth3SPS.toMvPoly at hμ
  rw [MvPolynomial.mem_support_iff] at hμ
  have hex_gate : ∃ g ∈ C.gates.flatMap (fun G => (typePartList d cs.get).map fun f =>
      ({ coeff := G.coeff
         factors := fun j p =>
           let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
           if ij.2 = j then
             blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
           else 0 } : HomogDepth3Gate R (m * cs.length) cs.length)),
      g.toMvPoly.coeff μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hμ
    have hz : ∀ l : List (HomogDepth3Gate R (m * cs.length) cs.length),
        (∀ g ∈ l, g.toMvPoly.coeff μ = 0) → (l.map HomogDepth3Gate.toMvPoly).sum.coeff μ = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          rw [hl g List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), zero_add]
    exact hz _ hall
  rcases hex_gate with ⟨g, hg, hgnz⟩
  simp only [List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨G, _, f, _, rfl⟩
  dsimp only [HomogDepth3Gate.toMvPoly] at hgnz
  rw [MvPolynomial.coeff_C_mul] at hgnz
  have hpnz : (∏ j : Fin cs.length, homogLFToMvPoly (fun p =>
      let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
      if ij.2 = j then blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
      else 0)).coeff μ ≠ 0 := right_ne_zero_of_mul hgnz
  have hlfs : ∀ j : Fin cs.length,
      homogLFToMvPoly (fun p =>
        let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
        if ij.2 = j then blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1
        else 0) =
      ∑ i : Fin m,
        MvPolynomial.C (blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors i) *
          MvPolynomial.X (finProdFinEquiv (m := m) (n := cs.length) (i, j)) := fun j => by
    unfold homogLFToMvPoly
    rw [← Fintype.sum_equiv (finProdFinEquiv (m := m) (n := cs.length)) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun i _ => by simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun i _ => by simp [hk]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [Finset.prod_congr rfl fun j _ => hlfs j, Fintype.prod_sum, MvPolynomial.coeff_sum] at hpnz
  by_contra hno
  apply hpnz
  refine Finset.sum_eq_zero fun v _ => ?_
  have hsingle : (∏ j : Fin cs.length,
      MvPolynomial.C (blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (v j)) *
        (MvPolynomial.X (finProdFinEquiv (m := m) (n := cs.length) (v j, j)) :
          MvPolynomial (Fin (m * cs.length)) R)) =
      MvPolynomial.monomial (slotMonom v)
        (∏ j : Fin cs.length,
          blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors (v j)) := by
    have hx : (∏ j : Fin cs.length,
        (MvPolynomial.X (finProdFinEquiv (m := m) (n := cs.length) (v j, j)) :
          MvPolynomial (Fin (m * cs.length)) R)) =
        MvPolynomial.monomial (slotMonom v) 1 := prod_fin_single_eq_monomial _
    rw [Finset.prod_mul_distrib,
      ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin (m * cs.length)) R) _ _,
      hx, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsingle, MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exact absurd ⟨v, heq.symm⟩ hno
  · rfl

private theorem phfBucket_coeff_slotMonom_eq_zero_of_not_inj {R : Type} [CommRing R] {m q : Nat}
    (ζ : Fin m → Fin q) (u : Fin q → Fin m) (hnot : ¬ Function.Injective u) :
    (phfBucketCircuit R ζ).toMvPoly.coeff (slotMonom u) = 0 := by
  classical
  have hpoly : (phfBucketCircuit R ζ).toMvPoly =
      ∑ h : Fin q → Fin (m * q),
        MvPolynomial.monomial (∑ k : Fin q, Finsupp.single (h k) 1)
          (∏ k : Fin q, if ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k
            then (1 : R) else 0) := by
    simp only [phfBucketCircuit, HomogDepth3SPS.toMvPoly, List.map_singleton, List.sum_singleton,
      HomogDepth3Gate.toMvPoly, phfBucketGate, map_one, one_mul, homogLFToMvPoly]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin (m * q)) R) _ _,
      prod_fin_single_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hpoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with heq
  · by_cases hbuck : ∀ k : Fin q, ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k
    · exfalso
      apply hnot
      have hsurj : Function.Surjective (fun j : Fin q => ζ (u j)) := fun k => by
        have hpos : 0 < (∑ k' : Fin q, Finsupp.single (h k') 1) (h k) := by
          rw [Finsupp.finsetSum_apply]
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, by simp⟩
        rw [heq] at hpos
        simp only [slotMonom, Finsupp.finsetSum_apply, Finsupp.single_apply] at hpos
        by_contra hnone
        push Not at hnone
        have hex_j : ∃ j : Fin q, finProdFinEquiv (m := m) (n := q) (u j, j) = h k := by
          by_contra hnj
          push Not at hnj
          have hz : (∑ j : Fin q, if finProdFinEquiv (m := m) (n := q) (u j, j) = h k then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hnj j]
          omega
        rcases hex_j with ⟨j, hj⟩
        refine hnone j ?_
        have h1 := congrArg (fun x => ((finProdFinEquiv (m := m) (n := q)).symm x).1) hj
        simp only [finProdFinEquiv.symm_apply_apply] at h1
        rw [h1, hbuck k]
      have hinj_ζu := (Finite.surjective_iff_bijective.mp hsurj).1
      exact fun j₁ j₂ hj => hinj_ζu (congrArg ζ hj)
    · have hk0 : ∃ k : Fin q, ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 ≠ k := by
        by_contra hall; push Not at hall; exact hbuck hall
      rcases hk0 with ⟨k₀, hk₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      split_ifs with heqc
      · exact absurd heqc hk₀
      · rfl
  · rfl

private theorem phfBucket_coeff_slotMonom_of_bij {R : Type} [CommRing R] {m q : Nat}
    (ζ : Fin m → Fin q) (u : Fin q → Fin m) (hinj : Function.Injective (fun j => ζ (u j))) :
    (phfBucketCircuit R ζ).toMvPoly.coeff (slotMonom u) = 1 := by
  classical
  have hpoly : (phfBucketCircuit R ζ).toMvPoly =
      ∑ h : Fin q → Fin (m * q),
        MvPolynomial.monomial (∑ k : Fin q, Finsupp.single (h k) 1)
          (∏ k : Fin q, if ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k
            then (1 : R) else 0) := by
    simp only [phfBucketCircuit, HomogDepth3SPS.toMvPoly, List.map_singleton, List.sum_singleton,
      HomogDepth3Gate.toMvPoly, phfBucketGate, map_one, one_mul, homogLFToMvPoly]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod (MvPolynomial.C : R →+* MvPolynomial (Fin (m * q)) R) _ _,
      prod_fin_single_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  let σ : Equiv.Perm (Fin q) := Equiv.ofBijective (fun j => ζ (u j)) (Finite.injective_iff_bijective.mp hinj)
  let h₀ : Fin q → Fin (m * q) := fun k => finProdFinEquiv (m := m) (n := q) (u (σ.symm k), σ.symm k)
  rw [hpoly, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single h₀]
  · have hmon : (∑ k : Fin q, Finsupp.single (h₀ k) 1) = slotMonom u := by
      unfold slotMonom
      exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl
    rw [hmon, MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun k _ => ?_
    have hbuck : ζ ((finProdFinEquiv (m := m) (n := q)).symm (h₀ k)).1 = k := by
      simp only [h₀, finProdFinEquiv.symm_apply_apply]
      exact σ.apply_symm_apply k
    simp only [hbuck, ↓reduceIte]
  · intro h _ hh₀
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · by_cases hbuck : ∀ k : Fin q, ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 = k
      · exfalso
        apply hh₀
        ext k
        have hpos : 0 < (∑ k' : Fin q, Finsupp.single (h k') 1) (h k) := by
          rw [Finsupp.finsetSum_apply]
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, by simp⟩
        rw [heq] at hpos
        simp only [slotMonom, Finsupp.finsetSum_apply, Finsupp.single_apply] at hpos
        have hex_j : ∃ j : Fin q, finProdFinEquiv (m := m) (n := q) (u j, j) = h k := by
          by_contra hnj
          push Not at hnj
          have hz : (∑ j : Fin q, if finProdFinEquiv (m := m) (n := q) (u j, j) = h k then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hnj j]
          omega
        rcases hex_j with ⟨j, hj⟩
        have h1 := congrArg (fun x => ((finProdFinEquiv (m := m) (n := q)).symm x).1) hj
        simp only [finProdFinEquiv.symm_apply_apply] at h1
        have hζj : σ j = k := by
          change ζ (u j) = k
          rw [h1, hbuck k]
        have hj_eq : j = σ.symm k := by rw [← hζj, σ.symm_apply_apply]
        rw [← hj, hj_eq]
      · have hk0 : ∃ k : Fin q, ζ ((finProdFinEquiv (m := m) (n := q)).symm (h k)).1 ≠ k := by
          by_contra hall; push Not at hall; exact hbuck hall
        rcases hk0 with ⟨k₀, hk₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        split_ifs with heqc
        · exact absurd heqc hk₀
        · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ h₀) h

/-- **Claim 2 (Exact Zero Equivalence Across All `(cs, ζ)` in Arbitrary Characteristic):**
For any `C : HomogDepth3SPS F m d` with `1 ≤ d` over **any** `[Field F]`, `C.toMvPoly = 0` iff
`(phfFilteredCircuit C cs ζ).toMvPoly = 0` for all `cs ∈ allPosComps d` and
`ζ ∈ fksPrimePHF m cs.length hq`. -/
private theorem cast_mem_fksPrimePHF {n q₁ q₂ : Nat} (he : q₁ = q₂) (hq1 : 0 < q₁)
    (ζ : Fin n → Fin q₁) (hζ : ζ ∈ fksPrimePHF n q₁ hq1) :
    (fun i => Fin.cast he (ζ i)) ∈ fksPrimePHF n q₂ (he ▸ hq1) := by
  subst he
  exact hζ

/-- Forward direction of Claim 2: for any composition `cs` summing to `d` and **arbitrary**
map `ζ : Fin m → Fin cs.length`, `C.toMvPoly = 0` implies `(phfFilteredCircuit C cs ζ).toMvPoly = 0`. -/
theorem phfFilteredCircuit_toMvPoly_eq_zero_of_zero {F : Type} [Field F] {m d : Nat}
    (C : HomogDepth3SPS F m d) (hC : C.toMvPoly = 0)
    (cs : List Nat) (hsum : cs.sum = d) (ζ : Fin m → Fin cs.length) :
    (phfFilteredCircuit C cs ζ).toMvPoly = 0 := by
  classical
  unfold phfFilteredCircuit
  rw [(ryserScaledHadamardCircuit_spec _ _).2]
  apply MvPolynomial.ext
  intro μ
  change (scaledHadamard (liftTypeCircuit C cs).toMvPoly (phfBucketCircuit F ζ).toMvPoly).coeff μ = 0
  rw [coeff_scaledHadamard]
  by_cases hmem : μ ∈ (liftTypeCircuit C cs).toMvPoly.support
  · obtain ⟨u, rfl⟩ := liftTypeCircuit_support_subset_slotMonom C cs hmem
    by_cases hu : Function.Injective u
    · rw [coeff_liftTypeCircuit_slotMonom C cs hsum u hu, hC]
      have hz : (0 : MvPolynomial (Fin m) F).coeff (∑ j, Finsupp.single (u j) (cs.get j)) = 0 := rfl
      rw [hz, mul_zero, zero_mul]
    · rw [phfBucket_coeff_slotMonom_eq_zero_of_not_inj ζ u hu, mul_zero]
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero, zero_mul]

/-- **Claim 2 (Exact Zero Equivalence Across All `(cs, ζ)` in Arbitrary Characteristic):**
For any `C : HomogDepth3SPS F m d` with `1 ≤ d` over **any** `[Field F]`, `C.toMvPoly = 0` iff
`(phfFilteredCircuit C cs ζ).toMvPoly = 0` for all `cs ∈ allPosComps d` and
`ζ ∈ fksPrimePHF m cs.length hq`. -/
theorem acdm18_claim2_phf_iff_zero {F : Type} [Field F] {m d : Nat} (hd : 1 ≤ d)
    (C : HomogDepth3SPS F m d) :
    C.toMvPoly = 0 ↔
      ∀ cs ∈ allPosComps d, ∀ (hq : 0 < cs.length), ∀ ζ ∈ fksPrimePHF m cs.length hq,
        (phfFilteredCircuit C cs ζ).toMvPoly = 0 := by
  classical
  constructor
  · intro hC cs hcs _ ζ _
    exact phfFilteredCircuit_toMvPoly_eq_zero_of_zero C hC cs ((allPosComps_spec d cs).mp hcs).2 ζ
  · intro hall
    by_contra hne
    have hsupp_ne : C.toMvPoly.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
      hne (MvPolynomial.support_eq_empty.mp he)
    obtain ⟨μ, hμ⟩ := hsupp_ne
    have hμ_deg : (∑ i : Fin m, μ i) = d := C.toMvPoly_isHomogDeg μ hμ
    have hsupp_pos : 0 < μ.support.card := by
      by_contra h0
      have hemp : μ.support = ∅ := Finset.card_eq_zero.mp (by omega)
      have hz : (∑ i : Fin m, μ i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_contra hi
        have := Finsupp.mem_support_iff.mpr hi
        rw [hemp] at this
        simp at this
      omega
    let q := μ.support.card
    have hq_pos : 0 < q := hsupp_pos
    let iso : Fin q ≃o μ.support := μ.support.orderIsoOfFin rfl
    let u : Fin q → Fin m := fun j => (iso j).1
    have hu : Function.Injective u := fun j₁ j₂ h12 => iso.injective (Subtype.ext h12)
    let cs : List Nat := List.ofFn fun j : Fin q => μ (u j)
    have hcs_len : cs.length = q := List.length_ofFn
    have hcs_ge1 : ∀ x ∈ cs, 1 ≤ x := fun x hx => by
      simp only [cs, List.mem_ofFn] at hx
      rcases hx with ⟨j, rfl⟩
      have hj : u j ∈ μ.support := (iso j).2
      have hpos : 0 < μ (u j) := Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      exact hpos
    have hcs_sum : cs.sum = d := by
      have h1 : cs.sum = ∑ j : Fin q, μ (u j) := Fin.sum_ofFn _
      rw [h1]
      have h2 : (∑ j : Fin q, μ (u j)) = ∑ x ∈ μ.support, μ x := by
        refine Finset.sum_bij (fun j _ => u j) (fun j _ => (iso j).2)
          (fun a _ b _ h => hu h)
          (fun x hx => ⟨iso.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [u]⟩)
          (fun _ _ => rfl)
      rw [h2, ← hμ_deg]
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => Finsupp.notMem_support_iff.mp hx
    have hcs_mem : cs ∈ allPosComps d := (allPosComps_spec d cs).mpr ⟨hcs_ge1, hcs_sum⟩
    have hS_card : μ.support.card ≤ q := le_rfl
    obtain ⟨ζ, hζ_mem, hζ_inj⟩ := fksPrimePHF_is_injective hq_pos hS_card
    let eCast : Fin q ≃ Fin cs.length := (Fin.castOrderIso hcs_len.symm).toEquiv
    let ζ' : Fin m → Fin cs.length := fun i => Fin.cast hcs_len.symm (ζ i)
    have hζ'_mem : ζ' ∈ fksPrimePHF m cs.length (hcs_len.symm ▸ hq_pos) :=
      cast_mem_fksPrimePHF hcs_len.symm hq_pos ζ hζ_mem
    have hfilt := hall cs hcs_mem (hcs_len.symm ▸ hq_pos) ζ' hζ'_mem
    unfold phfFilteredCircuit at hfilt
    rw [(ryserScaledHadamardCircuit_spec _ _).2] at hfilt
    let u' : Fin cs.length → Fin m := fun j => u (eCast.symm j)
    have hu' : Function.Injective u' := fun a b hab => eCast.symm.injective (hu hab)
    have hcoeff_filt := congrArg (fun p : MvPolynomial (Fin (m * cs.length)) F =>
      p.coeff (slotMonom u')) hfilt
    have hzero : (0 : MvPolynomial (Fin (m * cs.length)) F).coeff (slotMonom u') = 0 := rfl
    rw [coeff_scaledHadamard, hzero, slotMonom_monomFact, Nat.cast_one, one_mul,
      coeff_liftTypeCircuit_slotMonom C cs hcs_sum u' hu'] at hcoeff_filt
    have hmon_eq : (∑ j : Fin cs.length, Finsupp.single (u' j) (cs.get j)) = μ := by
      have h1 : (∑ j : Fin cs.length, Finsupp.single (u' j) (cs.get j)) =
          ∑ j : Fin q, Finsupp.single (u j) (μ (u j)) := by
        rw [← Equiv.sum_comp eCast]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [u', Equiv.symm_apply_apply]
        congr 1
        simp [cs, eCast]
      rw [h1]
      ext x
      rw [Finsupp.finsetSum_apply]
      by_cases hx : x ∈ μ.support
      · let j₀ := iso.symm ⟨x, hx⟩
        have hj₀ : u j₀ = x := by simp [u, j₀]
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj
          have hne : u j ≠ x := fun h => hj (hu (h.trans hj₀.symm))
          rw [Finsupp.single_apply]
          split_ifs with heqc
          · exact absurd heqc hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · have hzero_x : μ x = 0 := Finsupp.notMem_support_iff.mp hx
        rw [hzero_x]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : u j ≠ x := fun h => hx (h ▸ (iso j).2)
        rw [Finsupp.single_apply]
        split_ifs with heqc
        · exact absurd heqc hne
        · rfl
    have hbij_ζ' : Function.Injective (fun j : Fin cs.length => ζ' (u' j)) := by
      intro a b hab
      have ha : ζ (u (eCast.symm a)) = ζ (u (eCast.symm b)) := eCast.injective hab
      have hsub := hζ_inj (iso (eCast.symm a)).2 (iso (eCast.symm b)).2 ha
      exact eCast.symm.injective (hu hsub)
    rw [hmon_eq, phfBucket_coeff_slotMonom_of_bij ζ' u' hbij_ζ', mul_one] at hcoeff_filt
    exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff_filt

/-- **Theorem 3 (`ACDM '18`, Arbitrary Field `F` — Including `GF(2)` and `Char(F) ≤ d`):**
Computable-architecture deterministic white-box PIT algorithm for `Depth3SPS F n` circuits of
product fan-in bounded by `d` over **every** field `F`. -/
noncomputable def acdm18Thm3PIT {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : Depth3SPS F n) (d : Nat) : Bool :=
  if d = 0 then
    decide ((C.gates.map fun G => G.coeff).sum = 0)
  else
    let H := padDepth3Homog C d
    (allPosComps d).all fun cs =>
      if hq : 0 < cs.length then
        (fksPrimePHF (n + 1) cs.length hq).all fun ζ =>
          razShpilkaZeroTest (symmHomogNCABP (phfFilteredCircuit H cs ζ))
      else true

/-- Instrumented **Theorem 3** PIT returning both the Boolean verdict and exact field-operation
count across all types `cs ∈ allPosComps d` and PHF maps `ζ ∈ fksPrimePHF`. -/
noncomputable def acdm18Thm3PITCounted {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : Depth3SPS F n) (d : Nat) : OpCounted Bool :=
  if d = 0 then
    ⟨decide ((C.gates.map fun G => G.coeff).sum = 0), C.size⟩
  else
    let H := padDepth3Homog C d
    (allPosComps d).foldl (fun acc cs =>
      if hq : 0 < cs.length then
        (fksPrimePHF (n + 1) cs.length hq).foldl (fun acc2 ζ =>
          let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
          ⟨acc2.val && r.val, acc2.ops + r.ops⟩) acc
      else acc) ⟨true, 0⟩

private theorem acdm18Thm3PITCounted_foldl_eq {F : Type} [Field F] [DecidableEq F]
    {m d : Nat} (H : HomogDepth3SPS F m d) (cs : List Nat) :
    ∀ (lζ : List (Fin m → Fin cs.length)) (ok0 : Bool) (ops0 : Nat),
      (lζ.foldl (fun (acc2 : OpCounted Bool) ζ =>
        let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
        (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool))
        (⟨ok0, ops0⟩ : OpCounted Bool)).val =
      (ok0 && lζ.all fun ζ => razShpilkaZeroTest (symmHomogNCABP (phfFilteredCircuit H cs ζ))) := by
  intro lζ
  induction lζ with
  | nil => intro ok0 _; simp
  | cons ζ tl ih =>
      intro ok0 ops0
      rw [List.foldl_cons, List.all_cons]
      dsimp only
      rw [ih, razShpilkaZeroTestCounted_val, Bool.and_assoc]

/-- Exact value equivalence between `acdm18Thm3PITCounted` and `acdm18Thm3PIT`. -/
theorem acdm18Thm3PITCounted_val {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (C : Depth3SPS F n) :
    (acdm18Thm3PITCounted C d).val = acdm18Thm3PIT C d := by
  unfold acdm18Thm3PITCounted acdm18Thm3PIT
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp only [hd0, ↓reduceIte]
    let H := padDepth3Homog C d
    have hfold : ∀ (l : List (List Nat)) (ok0 : Bool) (ops0 : Nat),
        (l.foldl (fun (acc : OpCounted Bool) cs =>
          if hq : 0 < cs.length then
            (fksPrimePHF (n + 1) cs.length hq).foldl (fun (acc2 : OpCounted Bool) ζ =>
              let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
              (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool)) acc
          else acc) (⟨ok0, ops0⟩ : OpCounted Bool)).val =
        (ok0 && l.all fun cs =>
          if hq : 0 < cs.length then
            (fksPrimePHF (n + 1) cs.length hq).all fun ζ =>
              razShpilkaZeroTest (symmHomogNCABP (phfFilteredCircuit H cs ζ))
          else true) := by
      intro l
      induction l with
      | nil => intro ok0 _; simp
      | cons cs tl ih =>
          intro ok0 ops0
          simp only [List.foldl_cons, List.all_cons]
          by_cases hq : 0 < cs.length
          · simp only [hq, ↓reduceDIte]
            have hstep := acdm18Thm3PITCounted_foldl_eq H cs
              (fksPrimePHF (n + 1) cs.length hq) ok0 ops0
            set inner : OpCounted Bool :=
              (fksPrimePHF (n + 1) cs.length hq).foldl (fun (acc2 : OpCounted Bool) ζ =>
                let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
                (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool))
                (⟨ok0, ops0⟩ : OpCounted Bool)
            have heq : inner = (⟨inner.val, inner.ops⟩ : OpCounted Bool) := rfl
            rw [heq, ih inner.val inner.ops, hstep, Bool.and_assoc]
          · simp only [hq, ↓reduceDIte]
            exact ih ok0 ops0
    simpa using hfold (allPosComps d) true 0

/-- **Theorem 3 (`ACDM '18` Soundness & Completeness over EVERY Field `F`):**
For any `C : Depth3SPS F n` with `C.HasProdDegreeBound d` over an **arbitrary** field
`F` (including `GF(2)` and small positive characteristic `ringChar F ≤ d`),
`acdm18Thm3PIT C d = true ↔ C.toMvPoly = 0`. -/
theorem acdm18_thm3_smallChar_pit {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (C : Depth3SPS F n) (hd : C.HasProdDegreeBound d) :
    acdm18Thm3PIT C d = true ↔ C.toMvPoly = 0 := by
  unfold acdm18Thm3PIT
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte, decide_eq_true_eq]
    have hsum : C.toMvPoly = MvPolynomial.C (C.gates.map fun G => G.coeff).sum := by
      unfold Depth3SPS.toMvPoly Depth3ProdGate.toMvPoly
      have hfac0 : ∀ G ∈ C.gates, G.factors = [] := fun G hG =>
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hd G hG))
      have hmap : C.gates.map (fun G => MvPolynomial.C G.coeff * (G.factors.map LinearForm.toMvPoly).prod) =
          (C.gates.map fun G => G.coeff).map MvPolynomial.C := by
        rw [List.map_map]
        refine List.map_congr_left fun G hG => ?_
        simp [hfac0 G hG]
      rw [hmap, map_list_sum]
    rw [hsum, MvPolynomial.C_eq_zero]
  · simp only [hd0, ↓reduceIte, List.all_eq_true]
    rw [padDepth3Homog_isZero_iff C hd,
      acdm18_claim2_phf_iff_zero (Nat.pos_iff_ne_zero.mpr hd0) (padDepth3Homog C d)]
    constructor
    · intro h cs hcs hq ζ hζ
      have hraz := h cs hcs
      simp only [hq, ↓reduceDIte, List.all_eq_true] at hraz
      have ht := hraz ζ hζ
      rw [raz_shpilka_ncabp_zero_iff, symmHomogNCABP_evalFormal] at ht
      exact (acdm18_remark4_multilinear_any_char (phfFilteredCircuit (padDepth3Homog C d) cs ζ)
        (phfFilteredCircuit_isMultilinear _ _ _)).mpr ht
    · intro h cs hcs
      by_cases hq : 0 < cs.length
      · simp only [hq, ↓reduceDIte, List.all_eq_true]
        intro ζ hζ
        rw [raz_shpilka_ncabp_zero_iff, symmHomogNCABP_evalFormal]
        exact (acdm18_remark4_multilinear_any_char (phfFilteredCircuit (padDepth3Homog C d) cs ζ)
          (phfFilteredCircuit_isMultilinear _ _ _)).mp (h cs hcs hq ζ hζ)
      · simp [hq]

/-- Explicit `2 ^ (5 * d * (Nat.log2 d + 3)) * poly(n, s, d)` field-operation bound for `Theorem 3`
(`[ACDM-E3]`, with `log2 (n + 1)` inside the polynomial factor `fksPrimeMax (n + 1) d`). -/
def acdm18Thm3OpBound (s n d : Nat) : Nat :=
  2 ^ (5 * d * (Nat.log2 d + 3)) *
    ((fksPrimeMax (n + 1) d + 1) ^ 2 *
      (6 * d ^ 2 * (n + 1) * s ^ 3 + 2 * s ^ 2 + s + 1)) + s

/-- **Theorem 3 Operation Complexity Bound (`γ = 3`, Explicit `2^((γ+2) d log₂ d) * poly(n, s, d)`):**
`(acdm18Thm3PITCounted C d).ops ≤ acdm18Thm3OpBound C.size n d` unconditionally for all
`n, d, C.size ≥ 0`. -/
private theorem length_le_sum_of_one_le :
    ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: tl, h => by
      have ha := h a List.mem_cons_self
      have htl := length_le_sum_of_one_le tl fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.sum_cons]
      omega

/-- **Theorem 3 Operation Complexity Bound (`γ = 3`, Explicit `2^((γ+2) d log₂ d) * poly(n, s, d)`):**
`(acdm18Thm3PITCounted C d).ops ≤ acdm18Thm3OpBound C.size n d` unconditionally for all
`n, d, C.size ≥ 0`. -/
theorem acdm18_thm3_opCount_bound {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (C : Depth3SPS F n) :
    (acdm18Thm3PITCounted C d).ops ≤ acdm18Thm3OpBound C.size n d := by
  unfold acdm18Thm3PITCounted acdm18Thm3OpBound
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte, Nat.le_add_left]
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 1 ≤ d := Nat.pos_iff_ne_zero.mpr hd0
    let H := padDepth3Homog C d
    have hHsz : H.size = C.size := padDepth3Homog_size C d
    let innerPoly := 6 * d ^ 2 * (n + 1) * C.size ^ 3 + 2 * C.size ^ 2 + C.size + 1
    let perPair := d ^ (3 * d) * 64 ^ d * innerPoly
    have hpair_le : ∀ cs ∈ allPosComps d, ∀ (hq : 0 < cs.length),
        ∀ ζ : Fin (n + 1) → Fin cs.length,
        (razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))).ops ≤ perPair := by
      intro cs hcs hq ζ
      have hspec := (allPosComps_spec d cs).mp hcs
      have hcs_le : cs.length ≤ d := (length_le_sum_of_one_le cs hspec.1).trans_eq hspec.2
      have hraw := raz_shpilka_opCount_bound (symmHomogNCABP (phfFilteredCircuit H cs ζ))
      have hfsz : (phfFilteredCircuit H cs ζ).size ≤ C.size * d ^ d * 2 ^ d := by
        have h1 : cs.length ^ d ≤ d ^ d := Nat.pow_le_pow_left hcs_le d
        have h2 : 2 ^ cs.length ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hcs_le
        calc (phfFilteredCircuit H cs ζ).size
            ≤ H.size * cs.length ^ d * 2 ^ cs.length := phfFilteredCircuit_size_le H cs ζ
          _ = C.size * cs.length ^ d * 2 ^ cs.length := by rw [hHsz]
          _ ≤ C.size * d ^ d * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      have hW_le : (phfFilteredCircuit H cs ζ).size * 2 ^ cs.length ≤ C.size * d ^ d * 4 ^ d := by
        have h2c : 2 ^ cs.length ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hcs_le
        calc (phfFilteredCircuit H cs ζ).size * 2 ^ cs.length
            ≤ (C.size * d ^ d * 2 ^ d) * 2 ^ d := Nat.mul_le_mul hfsz h2c
          _ = C.size * d ^ d * (2 ^ d * 2 ^ d) := by ring
          _ = C.size * d ^ d * 4 ^ d := by
              rw [← mul_pow, show (2 * 2 : Nat) = 4 by decide]
      have hW1 : (C.size * d ^ d * 4 ^ d) ^ 3 = d ^ (3 * d) * 64 ^ d * C.size ^ 3 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        rw [show d * 3 = 3 * d by ring,
          show (4 : Nat) ^ (3 * d) = 64 ^ d by rw [pow_mul]; norm_num]
        ring
      have hW2 : (C.size * d ^ d * 4 ^ d) ^ 2 ≤ d ^ (3 * d) * 64 ^ d * C.size ^ 2 := by
        have hdd : d ^ (2 * d) ≤ d ^ (3 * d) := Nat.pow_le_pow_right hd_pos (by omega)
        have h4d : 16 ^ d ≤ 64 ^ d := Nat.pow_le_pow_left (by decide) d
        calc (C.size * d ^ d * 4 ^ d) ^ 2
            = C.size ^ 2 * d ^ (2 * d) * 16 ^ d := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
              rw [show d * 2 = 2 * d by ring,
                show (4 : Nat) ^ (2 * d) = 16 ^ d by rw [pow_mul]; norm_num]
          _ ≤ C.size ^ 2 * d ^ (3 * d) * 64 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_left _ hdd) h4d
          _ = d ^ (3 * d) * 64 ^ d * C.size ^ 2 := by ring
      have hW3 : C.size * d ^ d * 4 ^ d ≤ d ^ (3 * d) * 64 ^ d * C.size := by
        have hdd : d ^ d ≤ d ^ (3 * d) := Nat.pow_le_pow_right hd_pos (by omega)
        have h4d : 4 ^ d ≤ 64 ^ d := Nat.pow_le_pow_left (by decide) d
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdd) h4d).trans_eq (by ring)
      have h1_le : 1 ≤ d ^ (3 * d) * 64 ^ d :=
        Nat.mul_pos (pow_pos hd_pos _) (pow_pos (by decide) _)
      have hcs2 : cs.length * ((n + 1) * cs.length) ≤ d ^ 2 * (n + 1) := by
        calc cs.length * ((n + 1) * cs.length)
            = cs.length ^ 2 * (n + 1) := by ring
          _ ≤ d ^ 2 * (n + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcs_le 2)
      have ht1 : 6 * cs.length * ((n + 1) * cs.length) *
          ((phfFilteredCircuit H cs ζ).size * 2 ^ cs.length) ^ 3 ≤
          6 * (d ^ 2 * (n + 1)) * (C.size * d ^ d * 4 ^ d) ^ 3 :=
        Nat.mul_le_mul
          (by rw [mul_assoc 6]; exact Nat.mul_le_mul_left 6 hcs2)
          (Nat.pow_le_pow_left hW_le 3)
      have ht2 : 2 * ((phfFilteredCircuit H cs ζ).size * 2 ^ cs.length) ^ 2 ≤
          2 * (C.size * d ^ d * 4 ^ d) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hW_le 2)
      have ht2' : 2 * (C.size * d ^ d * 4 ^ d) ^ 2 ≤ 2 * (d ^ (3 * d) * 64 ^ d * C.size ^ 2) :=
        Nat.mul_le_mul_left 2 hW2
      have hrhs1 : 6 * (d ^ 2 * (n + 1)) * (C.size * d ^ d * 4 ^ d) ^ 3 =
          6 * d ^ 2 * (n + 1) * (d ^ (3 * d) * 64 ^ d * C.size ^ 3) := by
        rw [hW1]; ring
      calc (razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))).ops
          ≤ 6 * cs.length * ((n + 1) * cs.length) *
              ((phfFilteredCircuit H cs ζ).size * 2 ^ cs.length) ^ 3 +
              2 * ((phfFilteredCircuit H cs ζ).size * 2 ^ cs.length) ^ 2 +
              ((phfFilteredCircuit H cs ζ).size * 2 ^ cs.length) + 1 := hraw
        _ ≤ 6 * (d ^ 2 * (n + 1)) * (C.size * d ^ d * 4 ^ d) ^ 3 +
              2 * (C.size * d ^ d * 4 ^ d) ^ 2 + (C.size * d ^ d * 4 ^ d) + 1 := by omega
        _ ≤ 6 * d ^ 2 * (n + 1) * (d ^ (3 * d) * 64 ^ d * C.size ^ 3) +
              2 * (d ^ (3 * d) * 64 ^ d * C.size ^ 2) +
              (d ^ (3 * d) * 64 ^ d * C.size) + d ^ (3 * d) * 64 ^ d := by
            rw [hrhs1]; omega
        _ = d ^ (3 * d) * 64 ^ d * innerPoly := by dsimp [innerPoly]; ring
    have hfold_inner : ∀ (cs : List Nat) (hq : 0 < cs.length)
        (lζ : List (Fin (n + 1) → Fin cs.length)) (b0 : Bool) (o0 : Nat),
        cs ∈ allPosComps d →
        (lζ.foldl (fun (acc2 : OpCounted Bool) ζ =>
          let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
          (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool))
          (⟨b0, o0⟩ : OpCounted Bool)).ops ≤
          o0 + lζ.length * perPair := by
      intro cs hq lζ b0 o0 hcs
      induction lζ generalizing b0 o0 with
      | nil => simp
      | cons ζ tl ih =>
          rw [List.foldl_cons, List.length_cons]
          dsimp only
          let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
          have hr : r.ops ≤ perPair := hpair_le cs hcs hq ζ
          have hih := ih (b0 && r.val) (o0 + r.ops)
          have hadd : (tl.length + 1) * perPair = tl.length * perPair + perPair := by ring
          exact le_trans hih (by omega)
    have hfold_outer : ∀ (lcs : List (List Nat)) (b0 : Bool) (o0 : Nat),
        (∀ cs ∈ lcs, cs ∈ allPosComps d) →
        (lcs.foldl (fun (acc : OpCounted Bool) cs =>
          if hq : 0 < cs.length then
            (fksPrimePHF (n + 1) cs.length hq).foldl (fun (acc2 : OpCounted Bool) ζ =>
              let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
              (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool)) acc
          else acc) (⟨b0, o0⟩ : OpCounted Bool)).ops ≤
          o0 + lcs.length * ((fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * perPair) := by
      intro lcs
      induction lcs with
      | nil => intro _ _; simp
      | cons cs tl ih =>
          intro b0 o0 hlcs
          simp only [List.foldl_cons, List.length_cons]
          have hcs := hlcs cs List.mem_cons_self
          have htl := fun x hx => hlcs x (List.mem_cons_of_mem _ hx)
          by_cases hq : 0 < cs.length
          · simp only [hq, ↓reduceDIte]
            have hspec := (allPosComps_spec d cs).mp hcs
            have hcs_le : cs.length ≤ d := (length_le_sum_of_one_le cs hspec.1).trans_eq hspec.2
            have hin := hfold_inner cs hq (fksPrimePHF (n + 1) cs.length hq) b0 o0 hcs
            have hphf_le : (fksPrimePHF (n + 1) cs.length hq).length ≤
                (fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) := by
              have hlen1 := fksPrimePHF_length_le (n + 1) cs.length hq
              have hch_le : (cs.length ^ 2).choose cs.length ≤ (cs.length ^ 2) ^ cs.length := by
                have hfac : 0 < cs.length.factorial := Nat.factorial_pos _
                have h1 : (cs.length ^ 2).choose cs.length ≤
                    cs.length.factorial * (cs.length ^ 2).choose cs.length :=
                  Nat.le_mul_of_pos_left _ hfac
                rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
                exact h1.trans (Nat.descFactorial_le_pow _ _)
              have hpow_le : (cs.length ^ 2) ^ cs.length ≤ d ^ (2 * d) := by
                rw [← pow_mul]
                exact le_trans (Nat.pow_le_pow_left hcs_le _)
                  (Nat.pow_le_pow_right hd_pos (by nlinarith))
              have hpm : fksPrimeMax (n + 1) cs.length ≤ fksPrimeMax (n + 1) d := by
                unfold fksPrimeMax fksPrimeLogBound
                gcongr
              exact le_trans hlen1 (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
                (le_trans hch_le hpow_le))
            let inner : OpCounted Bool :=
              (fksPrimePHF (n + 1) cs.length hq).foldl (fun (acc2 : OpCounted Bool) ζ =>
                let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
                (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool))
                (⟨b0, o0⟩ : OpCounted Bool)
            have hih := ih inner.val inner.ops htl
            have h1 : inner.ops ≤ o0 + (fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * perPair :=
              le_trans hin (Nat.add_le_add_left (Nat.mul_le_mul_right _ hphf_le) _)
            have heq : inner = (⟨inner.val, inner.ops⟩ : OpCounted Bool) := rfl
            calc (tl.foldl _ inner).ops
                = (tl.foldl _ (⟨inner.val, inner.ops⟩ : OpCounted Bool)).ops := by rw [← heq]
              _ ≤ inner.ops + tl.length * ((fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * perPair) := hih
              _ ≤ o0 + (tl.length + 1) * ((fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * perPair) := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
          · simp only [hq, ↓reduceDIte]
            have hih := ih b0 o0 htl
            exact le_trans hih (Nat.add_le_add_left (by
              rw [Nat.add_mul, one_mul]; exact Nat.le_add_right _ _) _)
    have hfin := hfold_outer (allPosComps d) true 0 (fun _ h => h)
    have htc := allPosComps_length_le d
    have hcomb : 2 ^ d * (d ^ (2 * d) * (d ^ (3 * d) * 64 ^ d)) = d ^ (5 * d) * 128 ^ d := by
      rw [show d ^ (2 * d) * (d ^ (3 * d) * 64 ^ d) = (d ^ (2 * d) * d ^ (3 * d)) * 64 ^ d by ring,
        ← pow_add, show 2 * d + 3 * d = 5 * d by ring,
        show 2 ^ d * (d ^ (5 * d) * 64 ^ d) = d ^ (5 * d) * (2 ^ d * 64 ^ d) by ring,
        ← mul_pow, show (2 * 64 : Nat) = 128 by decide]
    have hlog : d ^ (5 * d) * 128 ^ d ≤ 2 ^ (5 * d * (Nat.log2 d + 3)) := by
      have hdlt := nat_lt_two_pow_log2_succ d
      have hdpow : d ^ (5 * d) ≤ 2 ^ (5 * d * (Nat.log2 d + 1)) := by
        calc d ^ (5 * d) ≤ (2 ^ (Nat.log2 d + 1)) ^ (5 * d) := Nat.pow_le_pow_left (le_of_lt hdlt) _
          _ = 2 ^ ((Nat.log2 d + 1) * (5 * d)) := (pow_mul 2 _ _).symm
          _ = 2 ^ (5 * d * (Nat.log2 d + 1)) := by ring_nf
      have h128 : 128 ^ d = 2 ^ (7 * d) := by
        rw [show (128 : Nat) = 2 ^ 7 by decide, ← pow_mul]
      calc d ^ (5 * d) * 128 ^ d
          ≤ 2 ^ (5 * d * (Nat.log2 d + 1)) * 2 ^ (7 * d) := Nat.mul_le_mul hdpow (le_of_eq h128)
        _ = 2 ^ (5 * d * (Nat.log2 d + 1) + 7 * d) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (5 * d * (Nat.log2 d + 3)) :=
            Nat.pow_le_pow_right (by decide) (by rw [mul_add, mul_add]; omega)
    have hfin' : ((allPosComps d).foldl (fun (acc : OpCounted Bool) cs =>
        if hq : 0 < cs.length then
          (fksPrimePHF (n + 1) cs.length hq).foldl (fun (acc2 : OpCounted Bool) ζ =>
            let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
            (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool)) acc
        else acc) (⟨true, 0⟩ : OpCounted Bool)).ops ≤
        (allPosComps d).length * ((fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * perPair) := by
      simpa only [Nat.zero_add] using hfin
    calc ((allPosComps d).foldl (fun (acc : OpCounted Bool) cs =>
          if hq : 0 < cs.length then
            (fksPrimePHF (n + 1) cs.length hq).foldl (fun (acc2 : OpCounted Bool) ζ =>
              let r := razShpilkaZeroTestCounted (symmHomogNCABP (phfFilteredCircuit H cs ζ))
              (⟨acc2.val && r.val, acc2.ops + r.ops⟩ : OpCounted Bool)) acc
          else acc) (⟨true, 0⟩ : OpCounted Bool)).ops
        ≤ (allPosComps d).length * ((fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * perPair) := hfin'
      _ ≤ 2 ^ d * ((fksPrimeMax (n + 1) d + 1) ^ 2 * d ^ (2 * d) * (d ^ (3 * d) * 64 ^ d * innerPoly)) :=
            Nat.mul_le_mul_right _ htc
      _ = (2 ^ d * (d ^ (2 * d) * (d ^ (3 * d) * 64 ^ d))) *
            ((fksPrimeMax (n + 1) d + 1) ^ 2 * innerPoly) := by ring
      _ = (d ^ (5 * d) * 128 ^ d) * ((fksPrimeMax (n + 1) d + 1) ^ 2 * innerPoly) := by rw [hcomb]
      _ ≤ 2 ^ (5 * d * (Nat.log2 d + 3)) * ((fksPrimeMax (n + 1) d + 1) ^ 2 * innerPoly) :=
            Nat.mul_le_mul_right _ hlog
      _ ≤ 2 ^ (5 * d * (Nat.log2 d + 3)) * ((fksPrimeMax (n + 1) d + 1) ^ 2 * innerPoly) + C.size :=
            Nat.le_add_right _ _

/-! ## Section 4: Explicit `[ACDM-E1]` (`GF(2)`) and `[ACDM-E2]` Regression Witnesses -/

/-- Explicit `[ACDM-E1]` falsification witness over `GF(2)` (`ZMod 2`):
1. The naive `z_{i, e_j}` collapse (`e = [1, 1]`) on `C = x_0 * x_1` sums two symmetric
   terms `(z_{0,1} * z_{1,1}) + (z_{1,1} * z_{0,1}) = 2 * z_{0,1} * z_{1,1} = 0` in `GF(2)`
   even though `C.toMvPoly ≠ 0`.
2. Our repaired slot-indexed `phfFilteredCircuit` + `acdm18Thm3PIT` faithfully detects `C ≠ 0`
   (`acdm18Thm3PIT C 2 = false`), while returning `true` on `x_0^2 + x_1^2 + (x_0 + x_1)^2 = 0`
   over `ZMod 2`. -/
theorem acdm18_e1_gf2_buggy_counterexample :
    let L0 : LinearForm (ZMod 2) 2 := ⟨0, ![1, 0]⟩
    let L1 : LinearForm (ZMod 2) 2 := ⟨0, ![0, 1]⟩
    let Lsum : LinearForm (ZMod 2) 2 := ⟨0, ![1, 1]⟩
    let Cnz : Depth3SPS (ZMod 2) 2 := ⟨[⟨1, [L0, L1]⟩]⟩
    let Cz : Depth3SPS (ZMod 2) 2 :=
      ⟨[⟨1, [L0, L0]⟩, ⟨1, [L1, L1]⟩, ⟨1, [Lsum, Lsum]⟩]⟩
    let collapsedE1 : MvPolynomial (Fin 2) (ZMod 2) :=
      (MvPolynomial.X 0 * MvPolynomial.X 1) + (MvPolynomial.X 1 * MvPolynomial.X 0)
    collapsedE1 = 0 ∧
    Cnz.HasProdDegreeBound 2 ∧
    Cnz.toMvPoly ≠ 0 ∧
    acdm18Thm3PIT Cnz 2 = false ∧
    Cz.HasProdDegreeBound 2 ∧
    Cz.toMvPoly = 0 ∧
    acdm18Thm3PIT Cz 2 = true := by
  intro L0 L1 Lsum Cnz Cz collapsedE1
  have hcol : collapsedE1 = 0 := by
    dsimp [collapsedE1]
    rw [mul_comm (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial.X 0), ← two_mul]
    have h2m : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C (2 : ZMod 2) by rfl,
        h2z, map_zero]
    rw [h2m, zero_mul]
  have hbd_nz : Cnz.HasProdDegreeBound 2 := by
    intro G hG
    simp only [Cnz, List.mem_singleton] at hG
    subst hG
    decide
  have hnz : Cnz.toMvPoly ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 1]) h0
    simp [Cnz, Depth3SPS.toMvPoly, Depth3ProdGate.toMvPoly, LinearForm.toMvPoly,
      L0, L1, Fin.sum_univ_two] at hev
  have hpit_nz : acdm18Thm3PIT Cnz 2 = false := by
    cases h : acdm18Thm3PIT Cnz 2 with
    | false => rfl
    | true => exact absurd ((acdm18_thm3_smallChar_pit Cnz hbd_nz).mp h) hnz
  have hbd_z : Cz.HasProdDegreeBound 2 := by
    intro G hG
    simp only [Cz, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl <;> decide
  have hz : Cz.toMvPoly = 0 := by
    simp [Cz, Depth3SPS.toMvPoly, Depth3ProdGate.toMvPoly, LinearForm.toMvPoly,
      L0, L1, Lsum, Fin.sum_univ_two]
    have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C (2 : ZMod 2) by rfl,
        h2z, map_zero]
    calc (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) * MvPolynomial.X 0 +
          (MvPolynomial.X 1 * MvPolynomial.X 1 +
            (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1))
        = 2 * (MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 1 +
            MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hpit_z : acdm18Thm3PIT Cz 2 = true :=
    (acdm18_thm3_smallChar_pit Cz hbd_z).mpr hz
  exact ⟨hcol, hbd_nz, hnz, hpit_nz, hbd_z, hz, hpit_z⟩

/-- Explicit `[ACDM-E2]` regression witness:
ordinary Hadamard `(x_0 + x_1) ∘ (x_0 - x_1)` raises polynomial degree to `2 ≠ 1`,
whereas `blockHadamardLF Finset.univ ![ ![1, 1], ![1, -1] ]` yields `x_0 - x_1` of exact
homogeneous degree `1` (`IsHomogDeg 1`). -/
theorem acdm18_e2_iterated_hadamard_degree_counterexample :
    let L : Fin 2 → Fin 2 → ℚ := ![ ![1, 1], ![1, -1] ]
    let iteratedSq : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 1
    ¬ IsHomogDeg 1 iteratedSq ∧
    homogLFToMvPoly (blockHadamardLF Finset.univ L) =
      MvPolynomial.X 0 - MvPolynomial.X 1 ∧
    IsHomogDeg 1 (homogLFToMvPoly (blockHadamardLF Finset.univ L)) := by
  intro L iteratedSq
  refine ⟨?_, ?_, homogLFToMvPoly_isHomogDeg _⟩
  · intro hhom
    have hmem : (Finsupp.single (0 : Fin 2) 2) ∈ iteratedSq.support := by
      rw [MvPolynomial.mem_support_iff]
      have hc : iteratedSq.coeff (Finsupp.single (0 : Fin 2) 2) = 1 := by
        have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) 1 := rfl
        have hx1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 := rfl
        have h1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).coeff
            (Finsupp.single (0 : Fin 2) 2) = 1 := by
          rw [hx0, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
          have heq : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 =
              Finsupp.single (0 : Fin 2) 2 := by
            ext i
            simp only [Finsupp.add_apply, Finsupp.single_apply]
            by_cases h0i : (0 : Fin 2) = i <;> simp [h0i]
          rw [heq]
          simp only [↓reduceIte]
        have h2 : (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).coeff
            (Finsupp.single (0 : Fin 2) 2) = 0 := by
          rw [hx1, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
              Finsupp.single (0 : Fin 2) 2 := by
            intro h
            have := congrFun (congrArg DFunLike.coe h) 0
            simp at this
          split_ifs with heq
          · exact absurd heq hne
          · rfl
        dsimp [iteratedSq]
        change ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0).coeff
            (Finsupp.single (0 : Fin 2) 2) -
          ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1).coeff
            (Finsupp.single (0 : Fin 2) 2) = 1
        rw [h1, h2, sub_zero]
      rw [hc]
      norm_num
    have hd := hhom _ hmem
    simp [Finsupp.single_apply] at hd
  · unfold homogLFToMvPoly blockHadamardLF
    simp [L, Fin.sum_univ_two, sub_eq_add_neg]

end PNP.ACDM18ExplicitPHFCharLeqPITTheorem
