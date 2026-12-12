/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BL13ModQIdealImmunityCore
import PNP.CH90LucasBinomialAndModPCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Beck–Li (2013) Exact Immunity of `¬MOD_q`, Tensor Nondegeneracy, & Symmetric `MOD_q` Bounds

This module formalizes Sections 5 and 6 of Chris Beck and Yuan Li, *"Represent MOD function by low
degree polynomial with unbounded one-sided error"*, `arXiv:1304.0713v1`
(`https://doi.org/10.48550/arXiv.1304.0713`), anchored on `PNP.BL13ModQIdealImmunityCore` and
`PNP.CH90LucasBinomialAndModPCore`:

1. **Elementary Symmetric Polynomials & `Lemma 5.1` (`Section 1`):**
   - Defines elementary symmetric polynomials `elemSymPoly F n k`, proves exact Hamming-weight
     evaluation `elemSymPoly F n k x = C(|x|, k)` and exact basis characterization of symmetric
     polynomials in `PolyLe F n d`.
   - Proves the universal rational binomial-Vandermonde determinant identity
     (`bl13_binMat_det_mul_fact_rat`) via `Matrix.det_vandermonde` and
     `Matrix.det_matrixOfPolynomials`, avoiding division by `p` in finite characteristic and yielding
     the exact integer identity **`Lemma 5.1` (`bl13_lem5_1_det_int`)**:
     `det (C(a + i*q, j))_{0 ≤ i, j < d} = q^{d(d-1)/2}` over `ℤ` and over every commutative ring `R`,
     plus linear independence / basis property of `ψ_d(a), ..., ψ_d(a + (d - 1)q)` whenever
     `(q : F) ≠ 0`.
2. **Tensor Nondegeneracy (`Definition 5.3` & `Theorem 5.4`) & Second Proof via Lucas (`Section 2`):**
   - Defines `StrongNondegenerate`, `WeakNondegenerate`, and Kronecker/tensor products `kronMat` and
     `kronPow`.
   - Proves **Theorem 5.4 (`bl13_thm5_4_kron_strong_weak`, `bl13_thm5_4_tensor_strong_is_weak`)**:
     the Kronecker product of a strong nondegenerate matrix with a weak nondegenerate matrix is weak
     nondegenerate (hence any tensor power of strong nondegenerate matrices is weak nondegenerate).
   - Instantiates `pascalMat p` (`C(i, j) mod p`), links `kronPow (pascalMat p) k` to binomial
     coefficients via `CH90LucasBinomialAndModPCore.{lucas_step_nat, lucas_choose_prime_pow}`, and
     obtains Beck–Li's second proof of `Lemma 5.1` (`bl13_lem5_1_via_thm5_4_lucas`).
3. **Exact `¬MOD_q` Immunity `⌊(n + q - 1)/q⌋` (`Theorem 5.2`, `Section 3`):**
   - Combines `bl13_cor4_2_symmetrization_iff` with `Lemma 5.1` and a tight `ℓ = 1` linear-algebra
     witness to prove **Theorem 5.2 (`bl13_thm5_2_negModQ_exact_immunity`)**: over every field `F`
     with `(q : F) ≠ 0` (`q ≥ 2`, `n ≥ 1`), `imm_F(¬χ_q) = ⌊(n + q - 1)/q⌋`, completely independent
     of the prime characteristic `p ∤ q`.
4. **Symmetric `⟨χ_q⟩` Immunity (`Proposition 6.1`, `Lemma 6.2`, Repaired `Cor 6.4`, & `Cor 6.5`,
   `Section 4`):**
   - Proves exact binomial Möbius inversion and **Proposition 6.1 (`bl13_prop6_1_mobius_duality`)**.
   - Proves **Lemma 6.2 (`bl13_lem6_2_lucas_weight_lb`)** via `lucas_step_nat` and unitriangular
     evaluation (with the paper's `F_2` / `2^{n-ℓ}` typos corrected to `F_p` / `p^{n-ℓ}`).
   - Proves **Corollary 6.4 (`bl13_cor6_4_sym_modQ_lb`)**, its repaired upper bound
     (`bl13_cor6_4_repaired_sym_ub`: `n - ⌊n/q⌋` equations in `n - ⌊n/q⌋ + 1` variables, fixing the
     paper's off-by-1), the concrete **`n = 4, q = 3, p = 2`** full-rank-`3` refutation witness
     (`bl13_cor6_4_n4_q3_p2_witness`), and **Corollary 6.5 (`bl13_cor6_5_general_n_sym_modQ_lb`)**.
-/

set_option autoImplicit false

namespace PNP.BL13ExactNegModQImmunityTheorem

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.BL13ModQIdealImmunityCore
open PNP.CH90LucasBinomialAndModPCore

/-! ## Section 1: Elementary Symmetric Polynomials & `Lemma 5.1` (`det = q^{d(d-1)/2}`) -/

/-- The `k`-th elementary symmetric multilinear polynomial `σ_k(x) = ∑_{|T| = k} ∏_{i ∈ T} x_i`. -/
def elemSymPoly (F : Type*) [CommSemiring F] (n k : Nat) : FuncSpace F n :=
  ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), monomialFun F T

/-- `elemSymPoly F n k` belongs to `PolyLe F n k`. -/
theorem elemSymPoly_mem_polyLe (F : Type*) [Field F] (n k : Nat) :
    elemSymPoly F n k ∈ PolyLe F n k := by
  dsimp only [elemSymPoly]
  apply Submodule.sum_mem
  intro T hT
  exact monomialFun_mem_polyLe F (le_of_eq (Finset.mem_powersetCard.mp hT).2)

/-- Exact Hamming-weight evaluation: `elemSymPoly F n k x = (Nat.choose (hammingWeight x) k : F)`. -/
theorem elemSymPoly_eval_hammingWeight (F : Type*) [CommSemiring F] (n k : Nat) (x : Cube n) :
    elemSymPoly F n k x = (Nat.choose (hammingWeight x) k : F) := by
  dsimp only [elemSymPoly]
  rw [Finset.sum_apply]
  let Sx : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hSx_card : Sx.card = hammingWeight x := rfl
  have hterm : ∀ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      monomialFun F T x = if T ⊆ Sx then (1 : F) else 0 := by
    intro T _
    rw [monomialFun_eq_ite]
    have hiff : (∀ i ∈ T, x i = true) ↔ T ⊆ Sx := by
      simp [Sx, Finset.subset_iff]
    by_cases h : T ⊆ Sx
    · simp only [h, hiff, ↓reduceIte]
    · simp only [h, hiff, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  have hfilt : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun T => T ⊆ Sx) =
      Finset.powersetCard k Sx := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hfilt, Finset.card_powersetCard, hSx_card]

/-- Every elementary symmetric polynomial `elemSymPoly F n k` is symmetric. -/
theorem elemSymPoly_isSymmetric (F : Type*) [CommSemiring F] (n k : Nat) :
    IsSymmetricFun (elemSymPoly F n k) := by
  intro σ x
  rw [elemSymPoly_eval_hammingWeight, elemSymPoly_eval_hammingWeight, hammingWeight_comp_perm]

private theorem exists_perm_map_finset {n : Nat} (T₁ T₂ : Finset (Fin n))
    (hcard : T₁.card = T₂.card) :
    ∃ σ : Equiv.Perm (Fin n), T₁.map σ.toEmbedding = T₂ := by
  have hcard_c : T₁ᶜ.card = T₂ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have e₁ : {i : Fin n // i ∈ T₁} ≃ {i : Fin n // i ∈ T₂} :=
    Fintype.equivOfCardEq (by simp [hcard])
  have e₂ : {i : Fin n // i ∉ T₁} ≃ {i : Fin n // i ∉ T₂} :=
    Fintype.equivOfCardEq (by
      have hc₁ : Fintype.card {i : Fin n // i ∉ T₁} = T₁ᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      have hc₂ : Fintype.card {i : Fin n // i ∉ T₂} = T₂ᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      rw [hc₁, hc₂, hcard_c])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if h : i ∈ T₁ then (e₁ ⟨i, h⟩).1 else (e₂ ⟨i, h⟩).1
      invFun := fun j => if h : j ∈ T₂ then (e₁.symm ⟨j, h⟩).1 else (e₂.symm ⟨j, h⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ T₁
        · simp only [h, ↓reduceDIte, (e₁ ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (e₂ ⟨i, h⟩).1 ∉ T₂ := (e₂ ⟨i, h⟩).2
          simp only [h, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases h : j ∈ T₂
        · simp only [h, ↓reduceDIte, (e₁.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot : (e₂.symm ⟨j, h⟩).1 ∉ T₁ := (e₂.symm ⟨j, h⟩).2
          simp only [h, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change (if h : i ∈ T₁ then (e₁ ⟨i, h⟩).1 else (e₂ ⟨i, h⟩).1) ∈ T₂
    simp only [hi, ↓reduceDIte]
    exact (e₁ ⟨i, hi⟩).2
  · intro hj
    refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
    change (if h : (e₁.symm ⟨j, hj⟩).1 ∈ T₁ then (e₁ ⟨(e₁.symm ⟨j, hj⟩).1, h⟩).1
      else (e₂ ⟨(e₁.symm ⟨j, hj⟩).1, h⟩).1) = j
    simp only [(e₁.symm ⟨j, hj⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Every symmetric polynomial `g ∈ PolyLe F n d` is a unique `F`-linear combination of
`elemSymPoly F n 0, ..., elemSymPoly F n (min d n)`. -/
theorem symmetric_mem_polyLe_exists_elemSym (F : Type*) [Field F] {n d : Nat}
    {g : FuncSpace F n} (hsym : IsSymmetricFun g) (hdeg : g ∈ PolyLe F n d) :
    ∃ c : Nat → F, (∀ k, d < k → c k = 0) ∧ (∀ k, n < k → c k = 0) ∧
      g = ∑ k ∈ Finset.range (n + 1), c k • elemSymPoly F n k := by
  rcases (mem_polyLe_iff_exists_coeffs F g).mp hdeg with ⟨a, ha_out, hg_eq⟩
  have ha_eq : ∀ T₁ T₂ : Finset (Fin n), T₁.card = T₂.card → a T₁ = a T₂ := by
    intro T₁ T₂ hcard
    obtain ⟨σ, hσ⟩ := exists_perm_map_finset T₁ T₂ hcard
    have hperm : permFun σ g = g := funext fun x => hsym σ x
    have h1 : permFun σ g = ∑ T : Finset (Fin n), a T • monomialFun F (T.map σ.toEmbedding) := by
      funext x
      change g (x ∘ σ) = _
      rw [hg_eq, Finset.sum_apply, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro T _
      simp only [Pi.smul_apply, smul_eq_mul, monomialFun]
      rw [Finset.prod_map]
      rfl
    have h2 : ∑ T : Finset (Fin n), a T • monomialFun F (T.map σ.toEmbedding) =
        ∑ U : Finset (Fin n), a (U.map σ.symm.toEmbedding) • monomialFun F U := by
      let mapEquiv : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := fun T => T.map σ.toEmbedding
          invFun := fun U => U.map σ.symm.toEmbedding
          left_inv := fun T => by
            ext i; simp
          right_inv := fun U => by
            ext i; simp }
      refine Fintype.sum_equiv mapEquiv _ _ ?_
      intro T
      have hleft : (T.map σ.toEmbedding).map σ.symm.toEmbedding = T := mapEquiv.left_inv T
      change a T • monomialFun F (T.map σ.toEmbedding) =
        a ((T.map σ.toEmbedding).map σ.symm.toEmbedding) • monomialFun F (T.map σ.toEmbedding)
      rw [hleft]
    rw [h1, h2] at hperm
    have hdiff : ∑ U : Finset (Fin n),
        (a (U.map σ.symm.toEmbedding) - a U) • monomialFun F U = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hperm, ← hg_eq, sub_self]
    have hli := (Fintype.linearIndependent_iff.mp (monomialFun_linearIndependent F n)) _ hdiff T₂
    have hback : T₂.map σ.symm.toEmbedding = T₁ := by
      rw [← hσ]
      ext i; simp
    rw [hback] at hli
    exact sub_eq_zero.mp hli
  let canonSet (k : Nat) : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i.val < k)
  have hcanon_card : ∀ k ≤ n, (canonSet k).card = k := by
    intro k hk
    trans (Finset.univ : Finset (Fin k)).card
    · symm
      apply Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin n))
      · intro j _; simp [canonSet]
      · intro j₁ _ j₂ _ hEq
        have hv : j₁.val = j₂.val := congrArg (Fin.val : Fin n → Nat) hEq
        exact Fin.ext hv
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · simp
  let c : Nat → F := fun k => if k ≤ n then a (canonSet k) else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k hdk
    dsimp only [c]
    split_ifs with hkn
    · exact ha_out (canonSet k) (by rw [hcanon_card k hkn]; omega)
    · rfl
  · intro k hnk
    dsimp only [c]
    have hnot : ¬ k ≤ n := by omega
    simp [hnot]
  · rw [hg_eq]
    have hpart : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.range (n + 1)).biUnion
          (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      have hcard : T.card ≤ n := by simpa using Finset.card_le_univ T
      exact ⟨T.card, by omega, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      dsimp only [elemSymPoly]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
      have hEq : a T = c k := by
        dsimp only [c]
        simp only [hkn, ↓reduceIte]
        exact ha_eq T (canonSet k) (hTk.trans (hcanon_card k hkn).symm)
      rw [hEq]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hi hj
      exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

/-- Weight-`w` canonical input vector `weightVec n w hw : Cube n` with `hammingWeight = w`. -/
def weightVec (n w : Nat) : Cube n :=
  fun i => decide (i.val < w)

/-- `weightVec n w` has exact Hamming weight `w` whenever `w ≤ n`. -/
theorem hammingWeight_weightVec {n w : Nat} (hw : w ≤ n) :
    hammingWeight (weightVec n w) = w := by
  dsimp only [hammingWeight, weightVec]
  trans (Finset.univ : Finset (Fin w)).card
  · symm
    apply Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin n))
    · intro j _; simp
    · intro j₁ _ j₂ _ hEq
      have hv : j₁.val = j₂.val := congrArg (Fin.val : Fin n → Nat) hEq
      exact Fin.ext hv
    · intro i hi
      have hlt : i.val < w := by simpa using (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · simp

/-- Evaluating a linear combination of `elemSymPoly F n k` at weight `w` yields
`∑_{k ≤ n} c k * C(w, k)`. -/
theorem sum_elemSymPoly_eval (F : Type*) [CommSemiring F] (n : Nat) (c : Nat → F) (x : Cube n) :
    (∑ k ∈ Finset.range (n + 1), c k • elemSymPoly F n k) x =
      ∑ k ∈ Finset.range (n + 1), c k * (Nat.choose (hammingWeight x) k : F) := by
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.smul_apply, smul_eq_mul, elemSymPoly_eval_hammingWeight]

/-- Elementary symmetric polynomials `σ_0, ..., σ_n` are linearly independent over any field `F`. -/
theorem elemSymPoly_linearIndependent (F : Type*) [Field F] (n : Nat) :
    LinearIndependent F (fun k : Fin (n + 1) => elemSymPoly F n k.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    have hev := congrFun hc (weightVec n m)
    rw [Finset.sum_apply] at hev
    have hzero : ∀ j : Fin (n + 1), j ≠ k →
        (c j • elemSymPoly F n j.val) (weightVec n m) = 0 := by
      intro j hne
      simp only [Pi.smul_apply, smul_eq_mul, elemSymPoly_eval_hammingWeight,
        hammingWeight_weightVec (show m ≤ n by omega)]
      by_cases hlt : j.val < m
      · rw [ih j.val hlt j rfl, zero_mul]
      · have hgt : m < j.val := by
          have : j.val ≠ m := fun h => hne (Fin.ext (h.trans hk.symm))
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    rw [Finset.sum_eq_single k (fun j _ hne => hzero j hne) (by simp)] at hev
    simp only [Pi.smul_apply, smul_eq_mul, elemSymPoly_eval_hammingWeight,
      hammingWeight_weightVec (show m ≤ n by omega), hk, Nat.choose_self, Nat.cast_one,
      mul_one] at hev
    exact hev

/-- Binomial evaluation vector `ψ_d(i) = (C(i, 0), C(i, 1), ..., C(i, d - 1)) ∈ R^d`. -/
def psiVec (R : Type*) [CommRing R] (d i : Nat) : Fin d → R :=
  fun k => (Nat.choose i k.val : R)

/-- General `d × d` binomial matrix `(C(v i, j))` over any commutative ring `R`. -/
def binMat (R : Type*) [CommRing R] {d : Nat} (v : Fin d → Nat) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => (Nat.choose (v i) j.val : R)

private noncomputable def fallPolyRat (k : Nat) : Polynomial Rat :=
  ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : Rat))

private theorem fallPolyRat_monic (k : Nat) : (fallPolyRat k).Monic := by
  dsimp only [fallPolyRat]
  exact Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (r : Rat)

private theorem fallPolyRat_natDegree (k : Nat) : (fallPolyRat k).natDegree = k := by
  dsimp only [fallPolyRat]
  rw [Polynomial.natDegree_prod_of_monic (Finset.range k)
    (fun r => Polynomial.X - Polynomial.C (r : Rat))
    (fun r _ => Polynomial.monic_X_sub_C (r : Rat))]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

private theorem fallPolyRat_eval_nat (m k : Nat) :
    (fallPolyRat k).eval (m : Rat) = (k.factorial : Rat) * (Nat.choose m k : Rat) := by
  have hdesc : (fallPolyRat k).eval (m : Rat) = (Nat.descFactorial m k : Rat) := by
    induction k with
    | zero => simp [fallPolyRat]
    | succ k ih =>
      dsimp only [fallPolyRat] at ih ⊢
      rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
      by_cases hkm : k ≤ m
      · rw [Nat.cast_mul, Nat.cast_sub hkm]
        ring
      · have h0 : Nat.descFactorial m k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h0' : Nat.descFactorial m (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [h0, Nat.cast_zero, zero_mul, Nat.mul_zero, Nat.cast_zero]
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- **Universal Binomial-Vandermonde Determinant Formula over `ℚ`:**
For any `v : Fin d → ℕ`,
`det (C(v i, j)) * ∏_{j < d} j! = ∏_{0 ≤ i < j < d} (v j - v i)` in `ℚ`. -/
theorem bl13_binMat_det_mul_fact_rat {d : Nat} (v : Fin d → Nat) :
    (binMat Rat v).det * (∏ j : Fin d, (j.val.factorial : Rat)) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((v j : Rat) - (v i : Rat)) := by
  let V : Matrix (Fin d) (Fin d) Rat := Matrix.vandermonde (fun i => (v i : Rat))
  let P : Matrix (Fin d) (Fin d) Rat :=
    Matrix.of fun r j => (fallPolyRat j.val).coeff r.val
  let D : Matrix (Fin d) (Fin d) Rat := Matrix.diagonal (fun j : Fin d => (j.val.factorial : Rat))
  have hmul : binMat Rat v * D = V * P := by
    ext i j
    simp only [Matrix.mul_apply, binMat, D, V, P, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.vandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_comm, ← fallPolyRat_eval_nat (v i) j.val]
    rw [Polynomial.eval_eq_sum_range' (n := d) (by rw [fallPolyRat_natDegree]; exact j.isLt)]
    rw [Fin.sum_univ_eq_sum_range (fun r => (v i : Rat) ^ r * (fallPolyRat j.val).coeff r) d]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hdet_P : P.det = 1 :=
    Matrix.det_matrixOfPolynomials (fun j : Fin d => fallPolyRat j.val)
      (fun j => fallPolyRat_natDegree j.val) (fun j => fallPolyRat_monic j.val)
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde,
    hdet_P, mul_one] at hdet_eq
  exact hdet_eq

private theorem prod_Ioi_sub_eq_prod_fact_rat (d : Nat) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((j.val : Rat) - (i.val : Rat)) =
      ∏ j : Fin d, (j.val.factorial : Rat) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast_empty : (Finset.Ioi (Fin.last d)).prod
        (fun j : Fin (d + 1) => ((j.val : Rat) - ((Fin.last d).val : Rat))) = 1 := by
      have hempty : Finset.Ioi (Fin.last d) = ∅ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last j
      rw [hempty, Finset.prod_empty]
    rw [hlast_empty, mul_one]
    have hsplit : ∀ i : Fin d,
        ∏ j ∈ Finset.Ioi i.castSucc, ((j.val : Rat) - (i.castSucc.val : Rat)) =
          (∏ j ∈ Finset.Ioi i, ((j.val : Rat) - (i.val : Rat))) * ((d : Rat) - (i.val : Rat)) := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last d) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hlt
          by_cases hj : j = Fin.last d
          · exact Or.inl hj
          · right
            refine ⟨⟨j.val, by
              have hne : j.val ≠ d := fun h => hj (Fin.ext h)
              omega⟩, ?_, Fin.ext rfl⟩
            exact Fin.lt_def.mpr hlt
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hk
      have hnot : Fin.last d ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro k _ hEq
        have := congrArg Fin.val hEq
        simp at this
        omega
      rw [hset, Finset.prod_insert hnot, Finset.prod_map, mul_comm]
      congr 1
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, ih]
    congr 1
    change (∏ i : Fin d, ((d : Rat) - (i.val : Rat))) = (d.factorial : Rat)
    have hrev : ∏ i : Fin d, ((d : Rat) - (i.val : Rat)) =
        ∏ k : Fin d, ((k.val + 1 : Nat) : Rat) := by
      refine Fintype.prod_equiv (Fin.revPerm) _ _ ?_
      intro i
      change ((d : Rat) - (i.val : Rat)) = (((d - (i.val + 1)) + 1 : Nat) : Rat)
      have hi : i.val < d := i.isLt
      have hsub : d - (i.val + 1) + 1 = d - i.val := by omega
      rw [hsub, Nat.cast_sub (le_of_lt hi)]
    rw [hrev, Fin.prod_univ_eq_prod_range (fun k => ((k + 1 : Nat) : Rat)) d, ← Nat.cast_prod]
    congr 1
    clear ih hlast_empty hsplit hrev
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.prod_range_succ, ihd, Nat.factorial_succ, mul_comm]

private theorem card_pairs_lt_fin (d : Nat) :
    ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.Ioi (Fin.last d)).card = 0 := by
      have hempty : Finset.Ioi (Fin.last d) = ∅ := by
        ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last j
      rw [hempty, Finset.card_empty]
    have hstep : ∀ i : Fin d, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last d) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hlt
          by_cases hj : j = Fin.last d
          · exact Or.inl hj
          · right
            refine ⟨⟨j.val, by have : j.val ≠ d := fun h => hj (Fin.ext h); omega⟩,
              Fin.lt_def.mpr hlt, Fin.ext rfl⟩
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hk
      have hnot : Fin.last d ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro k _ hEq
        have := congrArg Fin.val hEq; simp at this; omega
      rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih, hlast, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    cases d with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h2 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      rcases h2 with ⟨t, ht⟩
      have h3 : (m + 1 + 1) * (m + 1) = 2 * (t + (m + 1)) := by linarith
      rw [ht, h3, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- **Lemma 5.1 (Beck–Li 2013 — Exact Integer Determinant Identity):**
For all `a, q, d : ℕ`, `det (C(a + i*q, j))_{0 ≤ i, j < d} = q^{d(d-1)/2}` in `ℤ`. -/
theorem bl13_lem5_1_det_int (a q d : Nat) :
    (binMat Int (fun i : Fin d => a + i.val * q)).det = (q : Int) ^ (d * (d - 1) / 2) := by
  apply Int.cast_injective (α := Rat)
  have hmap : (((binMat Int (fun i : Fin d => a + i.val * q)).det : Int) : Rat) =
      (binMat Rat (fun i : Fin d => a + i.val * q)).det := by
    change (Int.castRingHom Rat) (binMat Int (fun i : Fin d => a + i.val * q)).det = _
    rw [RingHom.map_det]
    congr 1
  rw [hmap]
  have hrat := bl13_binMat_det_mul_fact_rat (fun i : Fin d => a + i.val * q)
  have hfact_ne : (∏ j : Fin d, (j.val.factorial : Rat)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
  have hrhs : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
      (((a + j.val * q : Nat) : Rat) - ((a + i.val * q : Nat) : Rat))) =
      (q : Rat) ^ (d * (d - 1) / 2) * (∏ j : Fin d, (j.val.factorial : Rat)) := by
    have hterm : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
        (((a + j.val * q : Nat) : Rat) - ((a + i.val * q : Nat) : Rat)) =
          (q : Rat) * ((j.val : Rat) - (i.val : Rat)) := by
      intro i j _
      push_cast
      ring
    calc ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
            (((a + j.val * q : Nat) : Rat) - ((a + i.val * q : Nat) : Rat))
        = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((q : Rat) * ((j.val : Rat) - (i.val : Rat))) := by
            apply Finset.prod_congr rfl; intro i _; exact Finset.prod_congr rfl (hterm i)
      _ = (∏ i : Fin d, (q : Rat) ^ (Finset.Ioi i).card) *
            (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((j.val : Rat) - (i.val : Rat))) := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (q : Rat) ^ (∑ i : Fin d, (Finset.Ioi i).card) *
            (∏ j : Fin d, (j.val.factorial : Rat)) := by
            rw [← Finset.prod_pow_eq_pow_sum, prod_Ioi_sub_eq_prod_fact_rat]
      _ = (q : Rat) ^ (d * (d - 1) / 2) * (∏ j : Fin d, (j.val.factorial : Rat)) := by
            rw [card_pairs_lt_fin]
  rw [hrhs] at hrat
  have hfin := mul_right_cancel₀ hfact_ne hrat
  simpa using hfin

/-- **Lemma 5.1 (Beck–Li 2013 — Arbitrary Commutative Ring Specialization):**
Over any commutative ring `R`, `det (C(a + i*q, j))_{0 ≤ i, j < d} = (q : R)^{d(d-1)/2}`. -/
theorem bl13_lem5_1_det_ring (R : Type*) [CommRing R] (a q d : Nat) :
    (binMat R (fun i : Fin d => a + i.val * q)).det = (q : R) ^ (d * (d - 1) / 2) := by
  have hmap := RingHom.map_det (Int.castRingHom R) (binMat Int (fun i : Fin d => a + i.val * q))
  rw [bl13_lem5_1_det_int] at hmap
  have hmat : (Int.castRingHom R).mapMatrix (binMat Int (fun i : Fin d => a + i.val * q)) =
      binMat R (fun i : Fin d => a + i.val * q) := by
    ext i j
    simp [binMat]
  rw [hmat] at hmap
  simpa using hmap.symm

/-- **Lemma 5.1 (Beck–Li 2013 — Linear Independence & Basis of `ψ_d(a + i*q)`):**
Over any field `F` with `(q : F) ≠ 0`, the `d` vectors `ψ_d(a), ψ_d(a + q), ..., ψ_d(a + (d-1)q)`
are linearly independent and span `Fin d → F`. -/
theorem bl13_lem5_1_psiVec_linearIndependent (F : Type*) [Field F] {q : Nat}
    (hqF : (q : F) ≠ 0) (a d : Nat) :
    LinearIndependent F (fun i : Fin d => psiVec F d (a + i.val * q)) := by
  have hdet : (binMat F (fun i : Fin d => a + i.val * q)).det ≠ 0 := by
    rw [bl13_lem5_1_det_ring]
    exact pow_ne_zero _ hqF
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-! ## Section 2: Tensor Nondegeneracy (`Def 5.3`, `Thm 5.4`) & Second Proof via Lucas -/

/-- **Definition 5.3a (Beck–Li 2013):** `A ∈ M_{n × n}(F)` is *strong nondegenerate* if for every
`t ≤ n` and every injective choice of `t` rows, the leading `t × t` submatrix has full rank `t`. -/
def StrongNondegenerate {F : Type*} [Field F] {n : Nat} (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ (t : Nat) (ht : t ≤ n) (rows : Fin t → Fin n), Function.Injective rows →
    LinearIndependent F (fun k : Fin t => fun j : Fin t => A (rows k) ⟨j.val, by omega⟩)

/-- **Definition 5.3b (Beck–Li 2013):** `A ∈ M_{n × n}(F)` (`n ≥ 1`) is *weak nondegenerate* if for
every `t ≤ n`, every `a`, and every `q` coprime to `n`, the rows `a + k*q (mod n)` restricted to
the first `t` columns are linearly independent. -/
def WeakNondegenerate {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ (t : Nat) (ht : t ≤ n) (a q : Nat), Nat.Coprime q n →
    LinearIndependent F (fun k : Fin t => fun j : Fin t =>
      A ⟨(a + k.val * q) % n, Nat.mod_lt _ (by omega)⟩ ⟨j.val, by omega⟩)

/-- Every strong nondegenerate matrix (`n ≥ 1`) is weak nondegenerate. -/
theorem StrongNondegenerate.toWeak {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) F} (hA : StrongNondegenerate A) :
    WeakNondegenerate hn A := by
  intro t ht a q hcop
  apply hA t ht (fun k : Fin t => ⟨(a + k.val * q) % n, Nat.mod_lt _ (by omega)⟩)
  intro k₁ k₂ hEq
  have hmod : (a + k₁.val * q) % n = (a + k₂.val * q) % n := congrArg Fin.val hEq
  have hcong : k₁.val * q ≡ k₂.val * q [MOD n] :=
    Nat.ModEq.add_left_cancel' a hmod
  have hcancel : k₁.val ≡ k₂.val [MOD n] := Nat.ModEq.cancel_right_of_coprime hcop.symm hcong
  have h1 : k₁.val < n := lt_of_lt_of_le k₁.isLt ht
  have h2 : k₂.val < n := lt_of_lt_of_le k₂.isLt ht
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcancel
  exact Fin.ext hcancel

/-- Kronecker/tensor product `(A ⊗ B)_{r, c} = A_{r / ℓ, c / ℓ} * B_{r % ℓ, c % ℓ}` in block form. -/
def kronMat {R : Type*} [Mul R] {m ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin ℓ) (Fin ℓ) R) :
    Matrix (Fin (m * ℓ)) (Fin (m * ℓ)) R :=
  Matrix.of fun r c =>
    A ⟨r.val / ℓ, Nat.div_lt_of_lt_mul (mul_comm m ℓ ▸ r.isLt)⟩
      ⟨c.val / ℓ, Nat.div_lt_of_lt_mul (mul_comm m ℓ ▸ c.isLt)⟩ *
    B ⟨r.val % ℓ, Nat.mod_lt _ (by omega)⟩ ⟨c.val % ℓ, Nat.mod_lt _ (by omega)⟩

/-- `k`-fold Kronecker power `A^{⊗ k}` (`k ≥ 1`, size `m^k × m^k`). -/
def kronPow {R : Type*} [Mul R] {m : Nat} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin m) R) :
    (k : Nat) → Matrix (Fin (m ^ (k + 1))) (Fin (m ^ (k + 1))) R
  | 0 => Matrix.of fun r c => A ⟨r.val, by simpa using r.isLt⟩ ⟨c.val, by simpa using c.isLt⟩
  | k + 1 =>
    let B := kronPow hm A k
    let hpow : 1 ≤ m ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    let K := kronMat hpow A B
    Matrix.of fun r c =>
      K ⟨r.val, pow_succ' m (k + 1) ▸ r.isLt⟩
        ⟨c.val, pow_succ' m (k + 1) ▸ c.isLt⟩

private theorem div_mod_arith_progression {m ℓ a q s u : Nat} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    ((a + (s * ℓ + u) * q) % (m * ℓ)) / ℓ = ((a + u * q) / ℓ + s * q) % m ∧
    ((a + (s * ℓ + u) * q) % (m * ℓ)) % ℓ = (a + u * q) % ℓ := by
  set Q := (a + u * q) / ℓ
  set R := (a + u * q) % ℓ
  have hR_lt : R < ℓ := Nat.mod_lt _ (by omega)
  have hdecomp : a + u * q = ℓ * Q + R := (Nat.div_add_mod (a + u * q) ℓ).symm
  set K := (Q + s * q) / m
  set r := (Q + s * q) % m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have hQ_decomp : Q + s * q = m * K + r := (Nat.div_add_mod (Q + s * q) m).symm
  have hbig : a + (s * ℓ + u) * q = (m * ℓ) * K + (ℓ * r + R) := by
    calc a + (s * ℓ + u) * q
        = (a + u * q) + ℓ * (s * q) := by ring
      _ = (ℓ * Q + R) + ℓ * (s * q) := by rw [hdecomp]
      _ = ℓ * (Q + s * q) + R := by ring
      _ = ℓ * (m * K + r) + R := by rw [hQ_decomp]
      _ = (m * ℓ) * K + (ℓ * r + R) := by ring
  have hrem_lt : ℓ * r + R < m * ℓ := by
    have h1 : ℓ * r + R < ℓ * (r + 1) := by nlinarith
    have h2 : ℓ * (r + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ (by omega)
    linarith
  have hmod_ml : (a + (s * ℓ + u) * q) % (m * ℓ) = ℓ * r + R := by
    rw [hbig, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod_ml]
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hR_lt, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hR_lt]

private theorem linearIndependent_of_span_top_fin {F : Type*} [Field F] {d : Nat}
    (v : Fin d → (Fin d → F)) (hspan : Submodule.span F (Set.range v) = ⊤) :
    LinearIndependent F v := by
  let φ : (Fin d → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun c => ∑ k : Fin d, c k • v k
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective φ := by
    intro w
    have hw : w ∈ Submodule.span F (Set.range v) := hspan ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      refine ⟨fun j => if j = k then 1 else 0, ?_⟩
      change (∑ j : Fin d, (if j = k then (1 : F) else 0) • v j) = v k
      rw [Finset.sum_eq_single k (fun j _ hne => by simp [hne]) (by simp)]
      simp
    | zero => exact ⟨0, by simp [φ]⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩; rcases ih₂ with ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, map_add φ c₁ c₂⟩
    | smul r x _ ih =>
      rcases ih with ⟨c, rfl⟩; exact ⟨r • c, map_smul φ r c⟩
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc0 : c = 0 := hinj (by simpa [φ] using hc)
  exact congrFun hc0 k

private theorem span_top_of_linearIndependent_fin {F : Type*} [Field F] {d : Nat}
    (v : Fin d → (Fin d → F)) (hli : LinearIndependent F v) :
    Submodule.span F (Set.range v) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi_fintype]
  simp

private theorem invert_strong_rows_mem {F : Type*} [Field F] {m k : Nat} {V : Type*}
    [AddCommGroup V] [Module F V] (M : Submodule F V)
    {A : Matrix (Fin m) (Fin m) F} (hA : StrongNondegenerate A) (hk : k ≤ m)
    (rows : Fin k → Fin m) (hinj : Function.Injective rows)
    (w : Fin k → V) (hcomb : ∀ s : Fin k, (∑ c : Fin k, A (rows s) ⟨c.val, by omega⟩ • w c) ∈ M) :
    ∀ c : Fin k, w c ∈ M := by
  let A_sub : Matrix (Fin k) (Fin k) F := Matrix.of fun s c => A (rows s) ⟨c.val, by omega⟩
  have hli : LinearIndependent F A_sub := hA k hk rows hinj
  have hunit : IsUnit A_sub := Matrix.linearIndependent_rows_iff_isUnit.mp hli
  rcases hunit.exists_left_inv with ⟨C, hCA⟩
  intro c₀
  have hsum : ∑ s : Fin k, C c₀ s • (∑ c : Fin k, A (rows s) ⟨c.val, by omega⟩ • w c) ∈ M :=
    Submodule.sum_mem M fun s _ => Submodule.smul_mem M (C c₀ s) (hcomb s)
  have hEq : ∑ s : Fin k, C c₀ s • (∑ c : Fin k, A (rows s) ⟨c.val, by omega⟩ • w c) = w c₀ := by
    calc ∑ s : Fin k, C c₀ s • (∑ c : Fin k, A (rows s) ⟨c.val, by omega⟩ • w c)
        = ∑ s : Fin k, ∑ c : Fin k, (C c₀ s * A_sub s c) • w c := by
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro c _
            rw [smul_smul]; rfl
      _ = ∑ c : Fin k, (∑ s : Fin k, C c₀ s * A_sub s c) • w c := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_smul]
      _ = ∑ c : Fin k, (1 : Matrix (Fin k) (Fin k) F) c₀ c • w c := by
            apply Finset.sum_congr rfl; intro c _
            have hcell := congrFun (congrFun hCA c₀) c
            change (∑ s : Fin k, C c₀ s * A_sub s c) • w c = _
            rw [← hcell]; rfl
      _ = w c₀ := by
            rw [Finset.sum_eq_single c₀]
            · simp
            · intro c _ hne; simp [hne.symm]
            · simp
  rwa [hEq] at hsum

/-- **Theorem 5.4 (Beck–Li 2013 — Core Inductive Step: Strong `⊗` Weak is Weak):**
If `A` (`m × m`, `m ≥ 1`) is strong nondegenerate and `B` (`ℓ × ℓ`, `ℓ ≥ 1`) is weak nondegenerate,
then their Kronecker product `kronMat hℓ A B` (`(m * ℓ) × (m * ℓ)`) is weak nondegenerate. -/
theorem bl13_thm5_4_kron_strong_weak {F : Type*} [Field F] {m ℓ : Nat}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {A : Matrix (Fin m) (Fin m) F} (hA : StrongNondegenerate A)
    {B : Matrix (Fin ℓ) (Fin ℓ) F} (hB : WeakNondegenerate hℓ B) :
    WeakNondegenerate (Nat.mul_pos (by omega) (by omega)) (kronMat hℓ A B) := by
  intro d hd a q hcop
  have hcop_m : Nat.Coprime q m := hcop.coprime_dvd_right (dvd_mul_right m ℓ)
  have hcop_ℓ : Nat.Coprime q ℓ := hcop.coprime_dvd_right (dvd_mul_left ℓ m)
  let v : Fin d → (Fin d → F) := fun k col =>
    kronMat hℓ A B ⟨(a + k.val * q) % (m * ℓ), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
      ⟨col.val, lt_of_lt_of_le col.isLt hd⟩
  apply linearIndependent_of_span_top_fin v
  let M : Submodule F (Fin d → F) := Submodule.span F (Set.range v)
  let t : Nat := d / ℓ
  let d' : Nat := d % ℓ
  have hd_eq : t * ℓ + d' = d := by
    have := Nat.div_add_mod d ℓ; rw [mul_comm] at this; exact this
  have hd'_lt : d' < ℓ := Nat.mod_lt d (by omega)
  have ht_le : t ≤ m := by
    have : t * ℓ ≤ m * ℓ := by omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  let Bfull : Fin t → Fin ℓ → (Fin d → F) := fun c r col =>
    if col.val / ℓ = c.val then B r ⟨col.val % ℓ, Nat.mod_lt _ (by omega)⟩ else 0
  let Btail : Fin ℓ → (Fin d → F) := fun r col =>
    if col.val / ℓ = t then B r ⟨col.val % ℓ, Nat.mod_lt _ (by omega)⟩ else 0
  let r0 (u s : Nat) : Fin m := ⟨((a + u * q) / ℓ + s * q) % m, Nat.mod_lt _ (by omega)⟩
  let r1 (u : Nat) : Fin ℓ := ⟨(a + u * q) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hr0_inj : ∀ (u K : Nat), K ≤ m → Function.Injective (fun s : Fin K => r0 u s.val) := by
    intro u K hKm s₁ s₂ hEq
    have hmod : ((a + u * q) / ℓ + s₁.val * q) % m = ((a + u * q) / ℓ + s₂.val * q) % m :=
      congrArg Fin.val hEq
    have hcong : s₁.val * q ≡ s₂.val * q [MOD m] := Nat.ModEq.add_left_cancel' _ hmod
    have hcan : s₁.val ≡ s₂.val [MOD m] := Nat.ModEq.cancel_right_of_coprime hcop_m.symm hcong
    rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le s₁.isLt hKm),
      Nat.mod_eq_of_lt (lt_of_lt_of_le s₂.isLt hKm)] at hcan
    exact Fin.ext hcan
  have hv_decomp : ∀ (u s : Nat) (hsu : s * ℓ + u < d),
      v ⟨s * ℓ + u, hsu⟩ =
        (∑ c : Fin t, A (r0 u s) ⟨c.val, lt_of_lt_of_le c.isLt ht_le⟩ • Bfull c (r1 u)) +
        (if ht_lt : t < m then A (r0 u s) ⟨t, ht_lt⟩ • Btail (r1 u) else 0) := by
    intro u s hsu
    funext col
    have hdm := div_mod_arith_progression (m := m) (ℓ := ℓ) (a := a) (q := q) (s := s) (u := u) hm hℓ
    have hcol_div_le : col.val / ℓ ≤ t := by
      have h1 : col.val < t * ℓ + d' := by have := col.isLt; omega
      have h2 : col.val < ℓ * (t + 1) := by nlinarith
      have h3 : col.val / ℓ < t + 1 := Nat.div_lt_of_lt_mul h2
      omega
    dsimp only [v, kronMat, Matrix.of_apply]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hml_pos : 0 < m * ℓ := Nat.mul_pos (by omega) (by omega)
    have hr_div : (⟨((a + (s * ℓ + u) * q) % (m * ℓ)) / ℓ,
        Nat.div_lt_of_lt_mul (mul_comm m ℓ ▸ Nat.mod_lt _ hml_pos)⟩ :
        Fin m) = r0 u s := Fin.ext hdm.1
    have hr_mod : (⟨((a + (s * ℓ + u) * q) % (m * ℓ)) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
        r1 u := Fin.ext hdm.2
    rw [hr_div, hr_mod]
    by_cases hlt : col.val / ℓ < t
    · let c₀ : Fin t := ⟨col.val / ℓ, hlt⟩
      have hsum_single : ∑ c : Fin t, A (r0 u s) ⟨c.val, lt_of_lt_of_le c.isLt ht_le⟩ *
          Bfull c (r1 u) col =
          A (r0 u s) ⟨c₀.val, lt_of_lt_of_le c₀.isLt ht_le⟩ *
            B (r1 u) ⟨col.val % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        rw [Finset.sum_eq_single c₀]
        · simp [Bfull, c₀]
        · intro c _ hne
          have hne_val : col.val / ℓ ≠ c.val := fun h => hne (Fin.ext h.symm)
          simp [Bfull, hne_val]
        · simp
      have htail0 : (if ht_lt : t < m then A (r0 u s) ⟨t, ht_lt⟩ • Btail (r1 u) else 0) col = 0 := by
        split_ifs
        · simp [Btail, Nat.ne_of_lt hlt]
        · rfl
      rw [hsum_single, htail0, add_zero]
    · have hcol_eq_t : col.val / ℓ = t := by omega
      have hsum0 : ∑ c : Fin t, A (r0 u s) ⟨c.val, lt_of_lt_of_le c.isLt ht_le⟩ *
          Bfull c (r1 u) col = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        have hne : col.val / ℓ ≠ c.val := by omega
        simp [Bfull, hne]
      have ht_lt : t < m := by
        have hcol_ge : t * ℓ ≤ col.val := by
          have := Nat.div_add_mod col.val ℓ; rw [hcol_eq_t, mul_comm] at this; omega
        have hlt_ml : t * ℓ < m * ℓ := lt_of_le_of_lt hcol_ge (lt_of_lt_of_le col.isLt hd)
        exact Nat.lt_of_mul_lt_mul_right hlt_ml
      rw [hsum0, zero_add]
      simp only [ht_lt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Btail, hcol_eq_t, ↓reduceIte]
  -- Step 1: Every tail-block vector lies in `M`!
  have htail_sub : ∀ w : Fin d → F, (∀ col : Fin d, col.val / ℓ ≠ t → w col = 0) → w ∈ M := by
    intro w hw
    by_cases hd'0 : d' = 0
    · have hw0 : w = 0 := by
        funext col
        apply hw col
        have h1 : col.val < t * ℓ := by omega
        have h2 : col.val / ℓ < t := Nat.div_lt_of_lt_mul (by linarith)
        omega
      rw [hw0]; exact Submodule.zero_mem M
    · have ht1_le : t + 1 ≤ m := by
        have hlt_ml : t * ℓ < m * ℓ := by omega
        have := Nat.lt_of_mul_lt_mul_right hlt_ml
        omega
      have ht_lt : t < m := by omega
      have hBtail_mem : ∀ u : Fin d', Btail (r1 u.val) ∈ M := by
        intro u
        let ws : Fin (t + 1) → (Fin d → F) := fun c =>
          if h : c.val < t then Bfull ⟨c.val, h⟩ (r1 u.val) else Btail (r1 u.val)
        have hcomb : ∀ s : Fin (t + 1),
            (∑ c : Fin (t + 1), A (r0 u.val s.val) ⟨c.val, by omega⟩ • ws c) ∈ M := by
          intro s
          have hsu : s.val * ℓ + u.val < d := by
            have h1 : s.val ≤ t := by omega
            have h2 : s.val * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ h1
            have h3 : u.val < d' := u.isLt
            omega
          have hEq : ∑ c : Fin (t + 1), A (r0 u.val s.val) ⟨c.val, by omega⟩ • ws c =
              v ⟨s.val * ℓ + u.val, hsu⟩ := by
            rw [hv_decomp u.val s.val hsu, Fin.sum_univ_castSucc]
            simp only [ht_lt, ↓reduceDIte]
            congr 1
            · apply Finset.sum_congr rfl; intro c _
              simp [ws, c.isLt]
            · simp [ws]
          rw [hEq]
          exact Submodule.subset_span ⟨⟨s.val * ℓ + u.val, hsu⟩, rfl⟩
        have hmem := invert_strong_rows_mem M hA ht1_le (fun s : Fin (t + 1) => r0 u.val s.val)
          (hr0_inj u.val (t + 1) ht1_le) ws hcomb (Fin.last t)
        simpa [ws] using hmem
      have hB_li := hB d' (le_of_lt hd'_lt) a q hcop_ℓ
      have hB_span := span_top_of_linearIndependent_fin _ hB_li
      let w_proj : Fin d' → F := fun j => w ⟨t * ℓ + j.val, by omega⟩
      have hw_mem : w_proj ∈ Submodule.span F (Set.range (fun u : Fin d' => fun j : Fin d' =>
          B (r1 u.val) ⟨j.val, lt_trans j.isLt hd'_lt⟩)) := hB_span ▸ Submodule.mem_top
      let embedTail : (Fin d' → F) →ₗ[F] (Fin d → F) :=
        { toFun := fun z col => if h : t * ℓ ≤ col.val then z ⟨col.val - t * ℓ, by omega⟩ else 0
          map_add' := fun z₁ z₂ => by
            funext col; simp only [Pi.add_apply]; split_ifs <;> simp
          map_smul' := fun r z => by
            funext col; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
      have hw_eq : embedTail w_proj = w := by
        funext col
        dsimp only [embedTail, LinearMap.coe_mk, AddHom.coe_mk, w_proj]
        by_cases hge : t * ℓ ≤ col.val
        · simp only [hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [hge, ↓reduceDIte]
          have hlt : col.val / ℓ < t := Nat.div_lt_of_lt_mul (by linarith)
          exact (hw col (by omega)).symm
      rw [← hw_eq]
      have hmap : ∀ z ∈ Submodule.span F (Set.range (fun u : Fin d' => fun j : Fin d' =>
          B (r1 u.val) ⟨j.val, lt_trans j.isLt hd'_lt⟩)), embedTail z ∈ M := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨u, rfl⟩
          have hEq : embedTail (fun j : Fin d' => B (r1 u.val) ⟨j.val, lt_trans j.isLt hd'_lt⟩) =
              Btail (r1 u.val) := by
            funext col
            dsimp only [embedTail, LinearMap.coe_mk, AddHom.coe_mk, Btail]
            by_cases hge : t * ℓ ≤ col.val
            · have hdiv : col.val / ℓ = t := by
                have h1 : col.val < t * ℓ + ℓ := by omega
                have h2 : col.val / ℓ < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
                have h3 : t ≤ col.val / ℓ := Nat.le_div_iff_mul_le (by omega) |>.mpr hge
                omega
              have hmod : col.val % ℓ = col.val - t * ℓ := by
                have := Nat.div_add_mod col.val ℓ; rw [hdiv, mul_comm] at this; omega
              simp only [hge, ↓reduceDIte, hdiv, ↓reduceIte]
              congr 1; exact Fin.ext hmod.symm
            · have hdiv : col.val / ℓ ≠ t := by
                have : col.val / ℓ < t := Nat.div_lt_of_lt_mul (by linarith)
                omega
              simp [hge, hdiv]
          rw [hEq]
          exact hBtail_mem u
        | zero => rw [map_zero]; exact Submodule.zero_mem M
        | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem M ih₁ ih₂
        | smul r y _ ih => rw [map_smul]; exact Submodule.smul_mem M r ih
      exact hmap w_proj hw_mem
  -- Step 2: Every full block `c : Fin t` lies in `M`!
  have hblk_sub : ∀ (c : Fin t) (w : Fin d → F),
      (∀ col : Fin d, col.val / ℓ ≠ c.val → w col = 0) → w ∈ M := by
    intro c w hw
    have hBfull_mem : ∀ u : Fin ℓ, Bfull c (r1 u.val) ∈ M := by
      intro u
      have hcomb : ∀ s : Fin t,
          (∑ c' : Fin t, A (r0 u.val s.val) ⟨c'.val, lt_of_lt_of_le c'.isLt ht_le⟩ •
            Bfull c' (r1 u.val)) ∈ M := by
        intro s
        have hsu : s.val * ℓ + u.val < d := by
          have h1 : s.val + 1 ≤ t := s.isLt
          have h2 : s.val * ℓ + ℓ ≤ t * ℓ := by nlinarith
          have h3 : u.val < ℓ := u.isLt
          omega
        have hv_mem : v ⟨s.val * ℓ + u.val, hsu⟩ ∈ M :=
          Submodule.subset_span ⟨⟨s.val * ℓ + u.val, hsu⟩, rfl⟩
        rw [hv_decomp u.val s.val hsu] at hv_mem
        have htail_in : (if ht_lt : t < m then A (r0 u.val s.val) ⟨t, ht_lt⟩ • Btail (r1 u.val) else 0) ∈ M := by
          split_ifs
          · apply htail_sub
            intro col hne
            simp [Btail, hne]
          · exact Submodule.zero_mem M
        have hsub := Submodule.sub_mem M hv_mem htail_in
        simpa using hsub
      exact invert_strong_rows_mem M hA ht_le (fun s : Fin t => r0 u.val s.val)
        (hr0_inj u.val t ht_le) (fun c' => Bfull c' (r1 u.val)) hcomb c
    have hB_li := hB ℓ (le_refl ℓ) a q hcop_ℓ
    have hB_span := span_top_of_linearIndependent_fin _ hB_li
    let w_proj : Fin ℓ → F := fun j => w ⟨c.val * ℓ + j.val, by
      have h1 : c.val + 1 ≤ t := c.isLt
      have h2 : c.val * ℓ + ℓ ≤ t * ℓ := by nlinarith
      have h3 : j.val < ℓ := j.isLt
      omega⟩
    have hw_mem : w_proj ∈ Submodule.span F (Set.range (fun u : Fin ℓ => fun j : Fin ℓ =>
        B (r1 u.val) j)) := hB_span ▸ Submodule.mem_top
    let embedBlk : (Fin ℓ → F) →ₗ[F] (Fin d → F) :=
      { toFun := fun z col =>
          if col.val / ℓ = c.val then z ⟨col.val % ℓ, Nat.mod_lt _ (by omega)⟩ else 0
        map_add' := fun z₁ z₂ => by
          funext col; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun r z => by
          funext col; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    have hw_eq : embedBlk w_proj = w := by
      funext col
      dsimp only [embedBlk, LinearMap.coe_mk, AddHom.coe_mk, w_proj]
      by_cases hdiv : col.val / ℓ = c.val
      · simp only [hdiv, ↓reduceIte]
        congr 1
        apply Fin.ext
        have := Nat.div_add_mod col.val ℓ
        rw [hdiv] at this
        dsimp only
        linarith
      · simp only [hdiv, ↓reduceIte]
        exact (hw col hdiv).symm
    rw [← hw_eq]
    have hmap : ∀ z ∈ Submodule.span F (Set.range (fun u : Fin ℓ => fun j : Fin ℓ =>
        B (r1 u.val) j)), embedBlk z ∈ M := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨u, rfl⟩
        have hEq : embedBlk (fun j : Fin ℓ => B (r1 u.val) j) = Bfull c (r1 u.val) := rfl
        rw [hEq]
        exact hBfull_mem u
      | zero => rw [map_zero]; exact Submodule.zero_mem M
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem M ih₁ ih₂
      | smul r y _ ih => rw [map_smul]; exact Submodule.smul_mem M r ih
    exact hmap w_proj hw_mem
  -- Step 3: Decompose any `w : Fin d → F` across blocks `0..t-1` plus the tail block!
  rw [eq_top_iff]
  intro w _
  let wBlk (c : Fin t) : Fin d → F := fun col => if col.val / ℓ = c.val then w col else 0
  let wTail : Fin d → F := fun col => if col.val / ℓ = t then w col else 0
  have hw_sum : w = (∑ c : Fin t, wBlk c) + wTail := by
    funext col
    have hcol_div_le : col.val / ℓ ≤ t := by
      have h1 : col.val < t * ℓ + d' := by have := col.isLt; omega
      have h2 : col.val < ℓ * (t + 1) := by nlinarith
      have h3 : col.val / ℓ < t + 1 := Nat.div_lt_of_lt_mul h2
      omega
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hlt : col.val / ℓ < t
    · let c₀ : Fin t := ⟨col.val / ℓ, hlt⟩
      rw [Finset.sum_eq_single c₀]
      · simp [wBlk, wTail, c₀, Nat.ne_of_lt hlt]
      · intro c _ hne
        have hne_val : col.val / ℓ ≠ c.val := fun h => hne (Fin.ext h.symm)
        simp [wBlk, hne_val]
      · simp
    · have hcol_eq_t : col.val / ℓ = t := by omega
      have hsum0 : ∑ c : Fin t, wBlk c col = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        have hne : col.val / ℓ ≠ c.val := by omega
        simp [wBlk, hne]
      rw [hsum0, zero_add]
      simp [wTail, hcol_eq_t]
  rw [hw_sum]
  exact Submodule.add_mem M
    (Submodule.sum_mem M fun c _ => hblk_sub c (wBlk c) (fun col hne => by simp [wBlk, hne]))
    (htail_sub wTail (fun col hne => by simp [wTail, hne]))

/-- **Theorem 5.4 (Beck–Li 2013 — Arbitrary Tensor Power of Strong Nondegenerate Matrix):**
Every `(k + 1)`-fold tensor power `A^{⊗ (k + 1)}` of a strong nondegenerate matrix `A` (`m ≥ 1`)
is weak nondegenerate. -/
theorem bl13_thm5_4_tensor_strong_is_weak {F : Type*} [Field F] {m : Nat} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) F} (hA : StrongNondegenerate A) (k : Nat) :
    WeakNondegenerate (Nat.one_le_pow (k + 1) m (by omega)) (kronPow hm A k) := by
  induction k with
  | zero =>
    intro t ht a q hcop
    have ht' : t ≤ m := by simpa using ht
    have hcop' : Nat.Coprime q m := by simpa using hcop
    have h := hA.toWeak hm t ht' a q hcop'
    convert h using 1
    funext i j
    simp [kronPow]
  | succ k ih =>
    have hpow : 1 ≤ m ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hstep := bl13_thm5_4_kron_strong_weak hm hpow hA ih
    intro t ht a q hcop
    have hpow_eq : m ^ (k + 1 + 1) = m * m ^ (k + 1) := pow_succ' m (k + 1)
    have ht' : t ≤ m * m ^ (k + 1) := hpow_eq ▸ ht
    have hcop' : Nat.Coprime q (m * m ^ (k + 1)) := hpow_eq ▸ hcop
    have h := hstep t ht' a q hcop'
    convert h using 1
    funext i j
    simp only [kronPow, Matrix.of_apply]
    congr 1
    exact Fin.ext (by simp [hpow_eq])

/-- `p × p` Pascal binomial matrix `P_p(i, j) = C(i, j) mod p` over `ZMod p`. -/
def pascalMat (p : Nat) : Matrix (Fin p) (Fin p) (ZMod p) :=
  Matrix.of fun i j => (Nat.choose i.val j.val : ZMod p)

/-- Over `ZMod p` (`p` prime), `pascalMat p` is strong nondegenerate. -/
theorem pascalMat_strongNondegenerate (p : Nat) [Fact p.Prime] :
    StrongNondegenerate (pascalMat p) := by
  have hp : p.Prime := Fact.out
  intro t ht rows hinj
  let M_int : Matrix (Fin t) (Fin t) Int := binMat Int (fun k => (rows k).val)
  have hrat := bl13_binMat_det_mul_fact_rat (fun k => (rows k).val)
  have hcast_eq : (((M_int.det * (∏ j : Fin t, (j.val.factorial : Int))) : Int) : Rat) =
      (((∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((rows j).val : Int) - ((rows i).val : Int))) : Int) : Rat) := by
    push_cast
    have hmap : M_int.map (fun x : Int => (x : Rat)) = binMat Rat (fun k => (rows k).val) := by
      ext i j; simp [M_int, binMat]
    rw [hmap]
    exact hrat
  have hint_eq : M_int.det * (∏ j : Fin t, (j.val.factorial : Int)) =
      ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((rows j).val : Int) - ((rows i).val : Int)) :=
    Int.cast_injective hcast_eq
  have hzmod := congrArg (Int.castRingHom (ZMod p)) hint_eq
  rw [map_mul, RingHom.map_det] at hzmod
  have hM_eq : (Int.castRingHom (ZMod p)).mapMatrix M_int =
      Matrix.of (fun k j : Fin t => pascalMat p (rows k) ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) := by
    ext k j; simp [M_int, binMat, pascalMat]
  rw [hM_eq] at hzmod
  have hrhs_ne : (Int.castRingHom (ZMod p))
      (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((rows j).val : Int) - ((rows i).val : Int))) ≠ 0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hne : rows j ≠ rows i := fun h => (Finset.mem_Ioi.mp hj).ne' (hinj h)
    have hval_ne : (rows j).val ≠ (rows i).val := fun h => hne (Fin.ext h)
    intro h0
    have hcast0 : ((rows j).val : ZMod p) = ((rows i).val : ZMod p) := by
      simp only [map_sub, map_natCast] at h0
      exact sub_eq_zero.mp h0
    have hmod : (rows j).val % p = (rows i).val % p := by
      have := congrArg ZMod.val hcast0
      simpa [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt (rows j).isLt, Nat.mod_eq_of_lt (rows i).isLt] at hmod
    exact hval_ne hmod
  have hdet_ne : (Matrix.of (fun k j : Fin t =>
      pascalMat p (rows k) ⟨j.val, lt_of_lt_of_le j.isLt ht⟩)).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hzmod
    exact hrhs_ne hzmod.symm
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne

/-- By Lucas's theorem (`CH90LucasBinomialAndModPCore.lucas_step_nat`), the `(k + 1)`-fold tensor
power of `pascalMat p` equals the exact binomial matrix `(C(r, c) mod p)` on `Fin (p ^ (k + 1))`. -/
theorem kronPow_pascalMat_eq_choose (p : Nat) [Fact p.Prime] :
    ∀ (k : Nat) (r c : Fin (p ^ (k + 1))),
      kronPow (Fact.out : p.Prime).pos (pascalMat p) k r c = (Nat.choose r.val c.val : ZMod p) := by
  have hp : p.Prime := Fact.out
  intro k
  induction k with
  | zero =>
    intro r c
    simp [kronPow, pascalMat]
  | succ k ih =>
    intro r c
    dsimp only [kronPow, Matrix.of_apply, kronMat]
    rw [ih]
    have hstep_pow : ∀ m n : Nat,
        Nat.choose m n ≡
          Nat.choose (m / p ^ (k + 1)) (n / p ^ (k + 1)) *
          Nat.choose (m % p ^ (k + 1)) (n % p ^ (k + 1)) [MOD p] := by
      clear ih r c
      induction k + 1 with
      | zero => intro m n; simp [Nat.ModEq, Nat.mod_one]
      | succ s ihs =>
        intro m n
        have h1 := lucas_step_nat hp m n
        have h2 := ihs (m / p) (n / p)
        have h3 := h1.trans (h2.mul_right (Nat.choose (m % p) (n % p)))
        have hdiv_m : (m / p) / p ^ s = m / p ^ (s + 1) := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        have hdiv_n : (n / p) / p ^ s = n / p ^ (s + 1) := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        have hmod_step : Nat.choose (m % p ^ (s + 1)) (n % p ^ (s + 1)) ≡
            Nat.choose ((m / p) % p ^ s) ((n / p) % p ^ s) * Nat.choose (m % p) (n % p) [MOD p] := by
          have hls := lucas_step_nat hp (m % p ^ (s + 1)) (n % p ^ (s + 1))
          have hm1 : (m % p ^ (s + 1)) / p = (m / p) % p ^ s := by
            rw [pow_succ, Nat.mod_mul_left_div_self]
          have hn1 : (n % p ^ (s + 1)) / p = (n / p) % p ^ s := by
            rw [pow_succ, Nat.mod_mul_left_div_self]
          have hm2 : (m % p ^ (s + 1)) % p = m % p :=
            Nat.mod_mod_of_dvd m ⟨p ^ s, pow_succ' p s⟩
          have hn2 : (n % p ^ (s + 1)) % p = n % p :=
            Nat.mod_mod_of_dvd n ⟨p ^ s, pow_succ' p s⟩
          rwa [hm1, hn1, hm2, hn2] at hls
        rw [hdiv_m, hdiv_n, mul_assoc] at h3
        exact h3.trans (Nat.ModEq.mul_left _ hmod_step.symm)
    have hlucas := hstep_pow r.val c.val
    have hz := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hlucas
    simpa [pascalMat] using hz.symm

/-- **Second Proof of `Lemma 5.1` via `Theorem 5.4` & `CH90` Lucas's Theorem:**
Over `ZMod p` (`p` prime, `Nat.Coprime q p`), choosing `k` with `d ≤ p ^ (k + 1)` and applying
`bl13_thm5_4_tensor_strong_is_weak` to `kronPow (pascalMat p) k` yields linear independence of
`ψ_d(a), ..., ψ_d(a + (d - 1)q)`, alongside `CH90LucasBinomialAndModPCore.lucas_choose_prime_pow`
base-`p` digit extraction on the prime-power columns `c = p^j`. -/
theorem bl13_lem5_1_via_thm5_4_lucas {p q : Nat} [Fact p.Prime]
    (hcop : Nat.Coprime q p) (a d : Nat) :
    LinearIndependent (ZMod p) (fun i : Fin d => psiVec (ZMod p) d (a + i.val * q)) ∧
    (∀ j m : Nat, Nat.choose m (p ^ j) % p = (m / p ^ j) % p) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, fun j m => lucas_choose_prime_pow hp j m⟩
  have hd_lt : d ≤ p ^ (d + 1) := le_of_lt (
    calc d < 2 ^ d := Nat.lt_two_pow_self
      _ ≤ p ^ d := Nat.pow_le_pow_left hp.two_le d
      _ ≤ p ^ (d + 1) := Nat.pow_le_pow_right hp.pos (by omega))
  have hcop_pow : Nat.Coprime q (p ^ (d + 1)) := hcop.pow_right (d + 1)
  have hweak := bl13_thm5_4_tensor_strong_is_weak hp.pos (pascalMat_strongNondegenerate p) d
    d hd_lt a q hcop_pow
  have hEq : (fun k : Fin d => fun j : Fin d =>
      kronPow hp.pos (pascalMat p) d
        ⟨(a + k.val * q) % p ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hd_lt⟩) =
      (fun k : Fin d => psiVec (ZMod p) d (a + k.val * q)) := by
    funext k j
    rw [kronPow_pascalMat_eq_choose]
    dsimp only [psiVec]
    have hj_lt : j.val < p ^ (d + 1) := lt_of_lt_of_le j.isLt hd_lt
    -- `C(m % p^{d+1}, j) ≡ C(m, j) [MOD p]` whenever `j < p^{d+1}` by repeated Lucas steps!
    have hmod_choose : ∀ (s m c : Nat), c < p ^ s →
        Nat.choose (m % p ^ s) c ≡ Nat.choose m c [MOD p] := by
      intro s
      induction s with
      | zero =>
        intro m c hc
        have hc0 : c = 0 := by simpa using hc
        subst hc0; simp [Nat.ModEq]
      | succ s ihs =>
        intro m c hc
        have h1 := lucas_step_nat hp (m % p ^ (s + 1)) c
        have h2 := lucas_step_nat hp m c
        have hm1 : (m % p ^ (s + 1)) / p = (m / p) % p ^ s := by
          rw [pow_succ, Nat.mod_mul_left_div_self]
        have hm2 : (m % p ^ (s + 1)) % p = m % p :=
          Nat.mod_mod_of_dvd m ⟨p ^ s, pow_succ' p s⟩
        have hc_div : c / p < p ^ s := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
        rw [hm1, hm2] at h1
        exact (h1.trans ((ihs (m / p) (c / p) hc_div).mul_right _)).trans h2.symm
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hmod_choose (d + 1) (a + k.val * q) j.val hj_lt)
  rwa [hEq] at hweak

/-! ## Section 3: Exact Immunity `⌊(n + q - 1)/q⌋` of `¬MOD_q` (`Theorem 5.2`) -/

/-- Number of Hamming weights `w ∈ {0, ..., n - 2 * ℓ}` such that `q ∣ (ℓ + w)`. -/
def zeroWeightCount (q n ℓ : Nat) : Nat :=
  (Finset.range (n - 2 * ℓ + 1)).filter (fun w => (ℓ + w) % q = 0) |>.card

private theorem zeroWeightCount_formula {q n ℓ : Nat} (hq : 2 ≤ q) (hℓ : 2 * ℓ ≤ n) :
    (ℓ = 0 → zeroWeightCount q n 0 = n / q + 1) ∧
    (1 ≤ ℓ → zeroWeightCount q n ℓ = (n - ℓ) / q - (ℓ - 1) / q) := by
  have hcount_upto : ∀ M : Nat,
      ((Finset.range (M + 1)).filter (fun u => u % q = 0)).card = M / q + 1 := by
    intro M
    trans (Finset.range (M / q + 1)).card
    · symm
      apply Finset.card_bij (fun k _ => k * q)
      · intro k hk
        have hk_le : k ≤ M / q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.mul_mod_left k q⟩
        have : k * q ≤ (M / q) * q := Nat.mul_le_mul_right q hk_le
        have := Nat.div_mul_le_self M q
        omega
      · intro k₁ _ k₂ _ hEq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hEq
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_m⟩
        have hu_le : u ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_r)
        refine ⟨u / q, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hu_le)), ?_⟩
        exact Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hu_m)
    · simp
  constructor
  · intro h0
    subst h0
    simpa [zeroWeightCount] using hcount_upto n
  · intro hℓ1
    have hbij : zeroWeightCount q n ℓ =
        ((Finset.range (n - ℓ + 1)).filter (fun u => u % q = 0) \
         (Finset.range ℓ).filter (fun u => u % q = 0)).card := by
      dsimp only [zeroWeightCount]
      apply Finset.card_bij (fun w _ => ℓ + w)
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hw_r, hw_m⟩
        have hw_le : w ≤ n - 2 * ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw_r)
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨by omega, hw_m⟩, fun h => by omega⟩
      · intro w₁ _ w₂ _ hEq; omega
      · intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hu
        rcases hu with ⟨⟨hu_lt, hu_m⟩, hu_not⟩
        have hℓ_le : ℓ ≤ u := by
          by_contra hlt
          exact hu_not ⟨by omega, hu_m⟩
        refine ⟨u - ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        have hadd : ℓ + (u - ℓ) = u := by omega
        rwa [hadd]
    have hsub : (Finset.range ℓ).filter (fun u => u % q = 0) ⊆
        (Finset.range (n - ℓ + 1)).filter (fun u => u % q = 0) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_m⟩
      have hu_lt : u < ℓ := Finset.mem_range.mp hu_r
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu_m⟩
    rw [hbij, Finset.card_sdiff_of_subset hsub, hcount_upto (n - ℓ)]
    have hcount_ℓ : ((Finset.range ℓ).filter (fun u => u % q = 0)).card = (ℓ - 1) / q + 1 := by
      have hℓ_eq : (ℓ - 1) + 1 = ℓ := by omega
      rw [← hℓ_eq]
      exact hcount_upto (ℓ - 1)
    rw [hcount_ℓ]
    omega

private theorem bl13_thm5_2_min_arith {q n ℓ : Nat} (hq : 2 ≤ q) (hn : 1 ≤ n) (hℓ : 2 * ℓ ≤ n) :
    (n + q - 1) / q ≤ zeroWeightCount q n ℓ + ℓ := by
  have hf := zeroWeightCount_formula hq hℓ
  by_cases h0 : ℓ = 0
  · subst h0
    rw [hf.1 rfl, add_zero]
    have hlt_q : n + q - 1 < q * (n / q + 2) := by
      have h1 := Nat.div_add_mod n q
      have h2 := Nat.mod_lt n (by omega : 0 < q)
      have h3 : q * (n / q + 2) = q * (n / q) + q + q := by ring
      rw [h3]
      omega
    have hdiv := Nat.div_lt_of_lt_mul hlt_q
    omega
  · have hℓ1 : 1 ≤ ℓ := by omega
    rw [hf.2 hℓ1]
    have hLHS : (n + q - 1) / q = (n - 1) / q + 1 := by
      have heq : n + q - 1 = (n - 1) + q := by omega
      rw [heq, Nat.add_div_right _ (by omega)]
    rw [hLHS]
    set k := ℓ - 1
    set a := n - 1 - k
    have hn1 : n - 1 = a + k := by omega
    have hnl : n - ℓ = a := by omega
    rw [hn1, hnl]
    have hdiv_le : (a + k) / q + k / q ≤ a / q + k := by
      have hdm_a := Nat.div_add_mod a q
      have hdm_k := Nat.div_add_mod k q
      have hma := Nat.mod_lt a (by omega : 0 < q)
      have hmk := Nat.mod_lt k (by omega : 0 < q)
      by_cases hkm0 : k % q = 0
      · have hsum : (a + k) / q = a / q + k / q := by
          have hk_eq : k = q * (k / q) := by omega
          conv_lhs => rw [hk_eq]
          rw [mul_comm, Nat.add_mul_div_right _ _ (by omega)]
        rw [hsum]
        have h2q : 2 * (k / q) ≤ q * (k / q) := Nat.mul_le_mul_right _ hq
        omega
      · have hsum : (a + k) / q ≤ a / q + k / q + 1 := by
          have hlt : a + k < q * (a / q + k / q + 2) := by nlinarith
          have := Nat.div_lt_of_lt_mul hlt
          omega
        have h2q : 2 * (k / q) ≤ q * (k / q) := Nat.mul_le_mul_right _ hq
        omega
    have hsub_le : k / q ≤ a / q := Nat.div_le_div_right (by omega)
    omega

/-- **Theorem 5.2 (Beck–Li 2013 — Exact Immunity `⌊(n + q - 1)/q⌋` of `¬χ_q`):**
Over EVERY field `F` with `(q : F) ≠ 0`, for every `q ≥ 2` and `n ≥ 1`, the exact immunity of
`¬χ_q = modQBool q n` is `⌊(n + q - 1) / q⌋` (independent of the field/prime `p ∤ q`). -/
theorem bl13_thm5_2_negModQ_exact_immunity (F : Type*) [Field F] {q n : Nat}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hqF : (q : F) ≠ 0) :
    HasExactImmunity F (modQBool q n) ((n + q - 1) / q) := by
  constructor
  · -- Lower bound: via Corollary 4.2 + Lemma 5.1!
    intro d hd g hg_deg hg_ideal
    by_contra hg_ne
    obtain ⟨ℓ, hℓn, hℓd, g', hg'_sym, hg'_deg, hg'_ideal, hg'_ne⟩ :=
      (bl13_cor4_2_symmetrization_iff F (modQBool_isSymmetric q n)).mp ⟨g, hg_deg, hg_ideal, hg_ne⟩
    let m := n - 2 * ℓ
    let D := d - ℓ + 1
    have hZ_ge : D ≤ zeroWeightCount q n ℓ := by
      have harith := bl13_thm5_2_min_arith hq hn hℓn
      omega
    -- Enumerate the `zeroWeightCount q n ℓ` weights `w ≤ m` with `q ∣ (ℓ + w)` as `w_0 + i * q`!
    let w₀ : Nat := (q - ℓ % q) % q
    have hw₀_div : (ℓ + w₀) % q = 0 := by
      have hlt : ℓ % q < q := Nat.mod_lt ℓ (by omega)
      by_cases h0 : ℓ % q = 0
      · simp [w₀, h0]
      · have hw : w₀ = q - ℓ % q := Nat.mod_eq_of_lt (by omega)
        rw [hw]
        have hdm := Nat.div_add_mod ℓ q
        have hsum : ℓ + (q - ℓ % q) = q * (ℓ / q + 1) := by
          have hmul : q * (ℓ / q + 1) = q * (ℓ / q) + q := by ring
          omega
        rw [hsum, Nat.mul_mod_right]
    have hw_in : ∀ i : Fin D, w₀ + i.val * q ≤ m ∧ (ℓ + (w₀ + i.val * q)) % q = 0 := by
      intro i
      have hdiv : (ℓ + (w₀ + i.val * q)) % q = 0 := by
        rw [← add_assoc, Nat.add_mul_mod_self_right, hw₀_div]
      refine ⟨?_, hdiv⟩
      by_contra hgt
      push Not at hgt
      -- Every element `w` counted by `zeroWeightCount q n ℓ` satisfies `w = w₀ + k * q` with `k < i.val`!
      have hcard_lt : zeroWeightCount q n ℓ ≤ i.val := by
        trans (Finset.range i.val).card
        · apply Finset.card_le_card_of_injOn (fun w => (w - w₀) / q)
          · intro w hw
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp hw) with ⟨hw_r, hw_m⟩
            have hw_le : w ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw_r)
            have hw₀_le : w₀ ≤ w := by
              by_contra hltw
              have hlt_q : w < q := by
                have : w₀ < q := Nat.mod_lt _ (by omega); omega
              have hcong : (ℓ + w) % q = 0 := hw_m
              have hsub_mod : (ℓ % q + w) % q = 0 := by rwa [Nat.mod_add_mod]
              have hlt1 : ℓ % q < q := Nat.mod_lt ℓ (by omega)
              by_cases hl0 : ℓ % q = 0
              · simp [w₀, hl0] at hltw
              · have hw₀_eq : w₀ = q - ℓ % q := Nat.mod_eq_of_lt (by omega)
                have hpos : 0 < ℓ % q + w := by omega
                have hltq : ℓ % q + w < q := by omega
                rw [Nat.mod_eq_of_lt hltq] at hsub_mod
                omega
            have hdiv_sub : q ∣ (w - w₀) := by
              have h1 : q ∣ (ℓ + w) := Nat.dvd_iff_mod_eq_zero.mpr hw_m
              have h2 : q ∣ (ℓ + w₀) := Nat.dvd_iff_mod_eq_zero.mpr hw₀_div
              rcases h1 with ⟨a₁, ha₁⟩
              rcases h2 with ⟨a₂, ha₂⟩
              refine ⟨a₁ - a₂, ?_⟩
              have ha_le : a₂ ≤ a₁ := by nlinarith
              rw [Nat.mul_sub_left_distrib]
              omega
            have hq_mul : (w - w₀) / q * q = w - w₀ := Nat.div_mul_cancel hdiv_sub
            have hlt_i : (w - w₀) / q < i.val := by
              by_contra hge
              push Not at hge
              have hmul_le : i.val * q ≤ (w - w₀) / q * q := Nat.mul_le_mul_right q hge
              omega
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_i)
          · intro w₁ hw₁ w₂ hw₂ hEq
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
            have hw₀_le : ∀ w, (ℓ + w) % q = 0 → w₀ ≤ w ∧ q ∣ (w - w₀) := by
              intro w hwm
              have hle : w₀ ≤ w := by
                by_contra hltw
                have hlt1 : ℓ % q < q := Nat.mod_lt ℓ (by omega)
                have hsub_mod : (ℓ % q + w) % q = 0 := by rwa [Nat.mod_add_mod]
                by_cases hl0 : ℓ % q = 0
                · simp [w₀, hl0] at hltw
                · have hw₀_eq : w₀ = q - ℓ % q := Nat.mod_eq_of_lt (by omega)
                  have hltq : ℓ % q + w < q := by omega
                  rw [Nat.mod_eq_of_lt hltq] at hsub_mod
                  omega
              have hdvd : q ∣ (w - w₀) := by
                rcases Nat.dvd_iff_mod_eq_zero.mpr hwm with ⟨a₁, ha₁⟩
                rcases Nat.dvd_iff_mod_eq_zero.mpr hw₀_div with ⟨a₂, ha₂⟩
                refine ⟨a₁ - a₂, ?_⟩
                have ha_le : a₂ ≤ a₁ := by nlinarith
                rw [Nat.mul_sub_left_distrib]; omega
              exact ⟨hle, hdvd⟩
            rcases hw₀_le w₁ h1 with ⟨hle₁, hdvd₁⟩
            rcases hw₀_le w₂ h2 with ⟨hle₂, hdvd₂⟩
            have hm₁ := Nat.div_mul_cancel hdvd₁
            have hm₂ := Nat.div_mul_cancel hdvd₂
            dsimp only at hEq
            rw [hEq] at hm₁
            omega
        · simp
      have := i.isLt
      omega
    obtain ⟨c, hc_d, hc_m, hg'_eq⟩ := symmetric_mem_polyLe_exists_elemSym F hg'_sym hg'_deg
    have hcol_zero : ∑ j : Fin D, c j.val • (fun i : Fin D => psiVec F D (w₀ + i.val * q) j) = 0 := by
      funext i
      rw [Finset.sum_apply]
      have hvec_eval := hg'_ideal (weightVec m (w₀ + i.val * q)) (by
        dsimp only [restrictPairs, modQBool]
        rw [hammingWeight_prependAltPairs, hammingWeight_weightVec (hw_in i).1, (hw_in i).2]
        decide)
      rw [hg'_eq, sum_elemSymPoly_eval, hammingWeight_weightVec (hw_in i).1] at hvec_eval
      have htrunc : ∑ k ∈ Finset.range (m + 1), c k * (Nat.choose (w₀ + i.val * q) k : F) =
          ∑ j : Fin D, c j.val * (Nat.choose (w₀ + i.val * q) j.val : F) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => c k * (Nat.choose (w₀ + i.val * q) k : F)) D]
        by_cases hDm : D ≤ m + 1
        · symm
          apply Finset.sum_subset (Finset.range_mono hDm)
          intro k _ hnot
          have hgt : d - ℓ < k := by
            have := Finset.mem_range.not.mp hnot; dsimp [D] at this; omega
          rw [hc_d k hgt, zero_mul]
        · apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D))
          intro k _ hnot
          have hgt : m < k := by
            have := Finset.mem_range.not.mp hnot; omega
          rw [hc_m k hgt, zero_mul]
      rw [htrunc] at hvec_eval
      simpa [Pi.smul_apply, smul_eq_mul, psiVec] using hvec_eval
    have hdet : (binMat F (fun i : Fin D => w₀ + i.val * q)).det ≠ 0 := by
      rw [bl13_lem5_1_det_ring]
      exact pow_ne_zero _ hqF
    have hli_cols := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hc_zero_D := Fintype.linearIndependent_iff.mp hli_cols (fun j : Fin D => c j.val) hcol_zero
    apply hg'_ne
    rw [hg'_eq]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkd : k ≤ d - ℓ
    · have hkD : k < D := by dsimp [D]; omega
      rw [hc_zero_D ⟨k, hkD⟩, zero_smul]
    · rw [hc_d k (by omega), zero_smul]
  · -- Upper bound: explicit witness (`x_0` for `n = 1`, `ℓ = 1` linear-algebra kernel for `n ≥ 2`)!
    by_cases hn1 : n = 1
    · subst hn1
      have hd1 : (1 + q - 1) / q = 1 := by rw [Nat.add_sub_cancel_left, Nat.div_self (by omega)]
      rw [hd1]
      refine ⟨fun x => boolToField F (x ⟨0, by omega⟩), coord_mem_polyLe F ⟨0, by omega⟩, ?_, ?_⟩
      · intro x hfalse
        have hdiv : hammingWeight x % q = 0 := by simpa [modQBool] using hfalse
        have hw0 : hammingWeight x = 0 := by
          have hle : hammingWeight x ≤ 1 := hammingWeight_le x
          by_contra hne0
          have hw1 : hammingWeight x = 1 := by omega
          rw [hw1, Nat.mod_eq_of_lt (by omega)] at hdiv
          omega
        have hx0 : x ⟨0, by omega⟩ = false := by
          cases hx : x ⟨0, by omega⟩
          · rfl
          · exfalso
            have hpos : 0 < hammingWeight x := Finset.card_pos.mpr
              ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
            omega
        have h0 : x ⟨0, by omega⟩ = x 0 := rfl
        rw [h0] at hx0
        simp [hx0]
      · intro h0
        have h1 := congrFun h0 (fun _ => true)
        simp at h1
    · have hn2 : 2 ≤ n := by omega
      let m := n - 2
      let Z₁ := (n - 1) / q
      have hZ₁_eq : zeroWeightCount q n 1 = Z₁ := by
        have hf := (zeroWeightCount_formula hq hn2).2 (le_refl 1)
        simpa [Z₁] using hf
      have hZ₁_le_m : Z₁ ≤ m := by
        have h1 : (n - 1) / q ≤ (n - 1) / 2 := Nat.div_le_div_left hq (by decide)
        omega
      have hdeg_eq : Z₁ + 1 = (n + q - 1) / q := by
        have heq : n + q - 1 = (n - 1) + q := by omega
        rw [heq, Nat.add_div_right _ (by omega)]
      let Zset : Finset Nat := (Finset.range (m + 1)).filter (fun w => (1 + w) % q = 0)
      have hZset_card : Zset.card = Z₁ := hZ₁_eq
      let evalMap : (Fin (Z₁ + 1) → F) →ₗ[F] (Zset → F) :=
        { toFun := fun c w => ∑ k : Fin (Z₁ + 1), c k * (Nat.choose w.1 k.val : F)
          map_add' := fun c₁ c₂ => by
            funext w; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
              mul_assoc] }
      have hker_pos : 0 < Module.finrank F (LinearMap.ker evalMap) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
        have hdom : Module.finrank F (Fin (Z₁ + 1) → F) = Z₁ + 1 := by
          rw [Module.finrank_pi_fintype]; simp
        have hcod : Module.finrank F (LinearMap.range evalMap) ≤ Z₁ := by
          calc Module.finrank F (LinearMap.range evalMap)
              ≤ Module.finrank F (Zset → F) := Submodule.finrank_le _
            _ = Zset.card := by rw [Module.finrank_pi_fintype]; simp
            _ = Z₁ := hZset_card
        omega
      have hne_bot : LinearMap.ker evalMap ≠ ⊥ := fun h => by
        rw [h, finrank_bot] at hker_pos; omega
      obtain ⟨c, hc_ker, hc_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let g' : FuncSpace F m := ∑ k : Fin (Z₁ + 1), c k • elemSymPoly F m k.val
      have hg'_deg : g' ∈ PolyLe F m Z₁ :=
        Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (polyLe_mono F (by omega) (elemSymPoly_mem_polyLe F m k.val))
      have hg'_sym : IsSymmetricFun g' := by
        intro σ y
        dsimp only [g']
        rw [Finset.sum_apply, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Pi.smul_apply, smul_eq_mul, elemSymPoly_isSymmetric F m k.val σ y]
      have hg'_ideal : InBoolIdeal F (restrictPairs 1 hn2 (modQBool q n)) g' := by
        intro y hfy
        have hdiv : (1 + hammingWeight y) % q = 0 := by
          dsimp only [restrictPairs, modQBool] at hfy
          rw [hammingWeight_prependAltPairs] at hfy
          simpa using hfy
        have hw_mem : hammingWeight y ∈ Zset :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hammingWeight_le y)), hdiv⟩
        have hzero := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨hammingWeight y, hw_mem⟩
        dsimp only [g']
        rw [Finset.sum_apply]
        simpa [evalMap, Pi.smul_apply, smul_eq_mul, elemSymPoly_eval_hammingWeight] using hzero
      have hg'_ne : g' ≠ 0 := by
        intro h0
        have hli := (elemSymPoly_linearIndependent F m).comp
          (fun k : Fin (Z₁ + 1) => (⟨k.val, by omega⟩ : Fin (m + 1)))
          (fun k₁ k₂ h => Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) h))
        apply hc_ne0
        funext k
        exact Fintype.linearIndependent_iff.mp hli c h0 k
      apply (bl13_cor4_2_symmetrization_iff F (modQBool_isSymmetric q n)).mpr
      refine ⟨1, hn2, by omega, g', hg'_sym, ?_, hg'_ideal, hg'_ne⟩
      have hsub : (n + q - 1) / q - 1 = Z₁ := by omega
      rwa [hsub]

/-- Prime-field `ZMod p` specialization of Theorem 5.2 (independent of `p ∤ q`). -/
theorem bl13_thm5_2_negModQ_exact_immunity_zmod {p q n : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hndiv : ¬ p ∣ q) :
    HasExactImmunity (ZMod p) (modQBool q n) ((n + q - 1) / q) := by
  have hqF : (q : ZMod p) ≠ 0 := fun h0 => hndiv ((ZMod.natCast_eq_zero_iff q p).mp h0)
  exact bl13_thm5_2_negModQ_exact_immunity (ZMod p) hq hn hqF

/-! ## Section 4: Möbius Duality (`Prop 6.1`) & Symmetric `⟨χ_q⟩` Immunity (`Lem 6.2`, `Cor 6.4–6.5`) -/

private theorem alt_choose_sum_eq_ite {R : Type*} [CommRing R] (m : Nat) :
    (∑ r ∈ Finset.range (m + 1), ((-1 : R) ^ r) * (Nat.choose m r : R)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hbin := add_pow (-1 : R) (1 : R) m
    rw [neg_add_cancel, zero_pow hm] at hbin
    rw [hbin]
    apply Finset.sum_congr rfl
    intro r _
    simp [mul_comm]

/-- **Exact Binomial Möbius Inversion:** Over any commutative ring `R`, if
`v i = ∑_{j ≤ i} C(i, j) * c j` for all `i`, then `c i = ∑_{j ≤ i} (-1)^{i + j} * C(i, j) * v j`
(and conversely). -/
theorem binomial_mobius_inversion {R : Type*} [CommRing R] (c v : Nat → R)
    (hv : ∀ i : Nat, v i = ∑ j ∈ Finset.range (i + 1), (Nat.choose i j : R) * c j) :
    ∀ i : Nat, c i = ∑ j ∈ Finset.range (i + 1), ((-1 : R) ^ (i + j)) * (Nat.choose i j : R) * v j := by
  intro i
  simp_rw [hv]
  have hrew : ∑ j ∈ Finset.range (i + 1),
      ((-1 : R) ^ (i + j)) * (Nat.choose i j : R) *
        (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : R) * c k) =
      ∑ k ∈ Finset.range (i + 1),
        c k * ((Nat.choose i k : R) *
          (∑ r ∈ Finset.range (i - k + 1), ((-1 : R) ^ (i + (k + r))) * (Nat.choose (i - k) r : R))) := by
    have h1 : ∀ j ∈ Finset.range (i + 1),
        ((-1 : R) ^ (i + j)) * (Nat.choose i j : R) *
          (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : R) * c k) =
        ∑ k ∈ Finset.range (i + 1),
          if k ≤ j then ((-1 : R) ^ (i + j)) * (Nat.choose i j : R) * (Nat.choose j k : R) * c k else 0 := by
      intro j hj
      rw [Finset.mul_sum]
      have hj_le : j + 1 ≤ i + 1 := by have := Finset.mem_range.mp hj; omega
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (i + 1)).filter (fun k => k ≤ j) = Finset.range (j + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_bij (fun j _ => j - k)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_r, hkj⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_r; omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      omega
    · intro r hr
      have hr_le : r ≤ i - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine ⟨k + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_r, hkj⟩
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r)
      have hadd : k + (j - k) = j := by omega
      have hbin_nat : Nat.choose i j * Nat.choose j k = Nat.choose i k * Nat.choose (i - k) (j - k) :=
        @Nat.choose_mul i j k hkj
      have hbin : (Nat.choose i j : R) * (Nat.choose j k : R) =
          (Nat.choose i k : R) * (Nat.choose (i - k) (j - k) : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hbin_nat]
      rw [hadd]
      calc ((-1 : R) ^ (i + j)) * (Nat.choose i j : R) * (Nat.choose j k : R) * c k
          = ((-1 : R) ^ (i + j)) * ((Nat.choose i j : R) * (Nat.choose j k : R)) * c k := by ring
        _ = ((-1 : R) ^ (i + j)) * ((Nat.choose i k : R) * (Nat.choose (i - k) (j - k) : R)) * c k := by
            rw [hbin]
        _ = c k * ((Nat.choose i k : R) * (((-1 : R) ^ (i + j)) * (Nat.choose (i - k) (j - k) : R))) := by
            ring
  rw [hrew]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hne
    have hk_lt : k < i := by have := Finset.mem_range.mp hk; omega
    have hinner : ∑ r ∈ Finset.range (i - k + 1),
        ((-1 : R) ^ (i + (k + r))) * (Nat.choose (i - k) r : R) = 0 := by
      have hfactor : ∀ r, ((-1 : R) ^ (i + (k + r))) * (Nat.choose (i - k) r : R) =
          ((-1 : R) ^ (i + k)) * (((-1 : R) ^ r) * (Nat.choose (i - k) r : R)) := by
        intro r; rw [← add_assoc, pow_add]; ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, alt_choose_sum_eq_ite]
      have hnz : i - k ≠ 0 := by omega
      simp [hnz]
    rw [hinner, mul_zero, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self i))).elim

/-- **Proposition 6.1 (Beck–Li 2013 — Möbius Support/Zero Duality for Symmetric Functions):**
Over any field `F`, for any `n, d : ℕ` and weight subset `S : Finset Nat`, there exists a nonzero
symmetric polynomial `f` of degree `< d` supported only on inputs with `|x| ∈ S` if and only if
there exists a nonzero symmetric polynomial `g = ∑_{k ≤ n} c_k σ_k` supported only on monomial
degrees `k ∈ S` which vanishes on every input of Hamming weight `≥ d`. -/
theorem bl13_prop6_1_mobius_duality (F : Type*) [Field F] (n d : Nat) (S : Finset Nat) :
    (∃ c : Nat → F, (∃ k ≤ n, c k ≠ 0) ∧ (∀ k, d ≤ k → c k = 0) ∧
        (∀ w ≤ n, w ∉ S → (∑ k ∈ Finset.range (n + 1), c k * (Nat.choose w k : F)) = 0)) ↔
     (∃ b : Nat → F, (∃ k ≤ n, b k ≠ 0) ∧ (∀ k ≤ n, k ∉ S → b k = 0) ∧
        (∀ w ≤ n, d ≤ w → (∑ k ∈ Finset.range (n + 1), b k * (Nat.choose w k : F)) = 0)) := by
  constructor
  · rintro ⟨c, ⟨k₀, hk₀n, hc₀⟩, hc_deg, hc_supp⟩
    let v : Nat → F := fun w => ∑ j ∈ Finset.range (w + 1), (Nat.choose w j : F) * c j
    let b : Nat → F := fun j => ((-1 : F) ^ j) * v j
    have hv_full : ∀ w ≤ n, v w = ∑ k ∈ Finset.range (n + 1), c k * (Nat.choose w k : F) := by
      intro w hwn
      dsimp only [v]
      have hsub : Finset.range (w + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro k _; ring
      · intro k _ hnot
        have hgt : w < k := by have := Finset.mem_range.not.mp hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    have hinv := binomial_mobius_inversion c v (fun _ => rfl)
    have hval_b : ∀ i ≤ n,
        ∑ k ∈ Finset.range (n + 1), b k * (Nat.choose i k : F) = ((-1 : F) ^ i) * c i := by
      intro i hin
      have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · have hci := hinv i
        calc ∑ k ∈ Finset.range (i + 1), b k * (Nat.choose i k : F)
            = ((-1 : F) ^ i) *
                (∑ j ∈ Finset.range (i + 1), ((-1 : F) ^ (i + j)) * (Nat.choose i j : F) * v j) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                dsimp only [b]
                have hpow : (-1 : F) ^ i * (-1 : F) ^ (i + j) = (-1 : F) ^ j := by
                  rw [← pow_add, show i + (i + j) = 2 * i + j by omega, pow_add, pow_mul]
                  simp
                calc (-1 : F) ^ j * v j * (Nat.choose i j : F)
                    = ((-1 : F) ^ i * (-1 : F) ^ (i + j)) * (Nat.choose i j : F) * v j := by
                        rw [hpow]; ring
                  _ = (-1 : F) ^ i * ((-1 : F) ^ (i + j) * (Nat.choose i j : F) * v j) := by ring
          _ = ((-1 : F) ^ i) * c i := by rw [← hci]
      · intro k _ hnot
        have hgt : i < k := by have := Finset.mem_range.not.mp hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    refine ⟨b, ?_, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      have h0 := hval_b k₀ hk₀n
      have hsum0 : ∑ k ∈ Finset.range (n + 1), b k * (Nat.choose k₀ k : F) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [hall k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_mul]
      rw [hsum0] at h0
      have hsign : (-1 : F) ^ k₀ ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact hc₀ ((mul_eq_zero.mp h0.symm).resolve_left hsign)
    · intro k hkn hkS
      dsimp only [b]
      rw [hv_full k hkn, hc_supp k hkn hkS, mul_zero]
    · intro w hwn hdw
      rw [hval_b w hwn, hc_deg w hdw, mul_zero]
  · rintro ⟨b, ⟨k₀, hk₀n, hb₀⟩, hb_supp, hb_zero⟩
    let v : Nat → F := fun w => ∑ j ∈ Finset.range (w + 1), (Nat.choose w j : F) * b j
    let c : Nat → F := fun i => if i ≤ n then ((-1 : F) ^ i) * v i else 0
    have hv_full : ∀ w ≤ n, v w = ∑ k ∈ Finset.range (n + 1), b k * (Nat.choose w k : F) := by
      intro w hwn
      dsimp only [v]
      have hsub : Finset.range (w + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro k _; ring
      · intro k _ hnot
        have hgt : w < k := by have := Finset.mem_range.not.mp hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    have hinv := binomial_mobius_inversion b v (fun _ => rfl)
    have hval_c : ∀ i ≤ n,
        ∑ k ∈ Finset.range (n + 1), c k * (Nat.choose i k : F) = ((-1 : F) ^ i) * b i := by
      intro i hin
      have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · have hbi := hinv i
        calc ∑ k ∈ Finset.range (i + 1), c k * (Nat.choose i k : F)
            = ((-1 : F) ^ i) *
                (∑ j ∈ Finset.range (i + 1), ((-1 : F) ^ (i + j)) * (Nat.choose i j : F) * v j) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j hj
                have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
                dsimp only [c]
                simp only [hjn, ↓reduceIte]
                have hpow : (-1 : F) ^ i * (-1 : F) ^ (i + j) = (-1 : F) ^ j := by
                  rw [← pow_add, show i + (i + j) = 2 * i + j by omega, pow_add, pow_mul]
                  simp
                calc (-1 : F) ^ j * v j * (Nat.choose i j : F)
                    = ((-1 : F) ^ i * (-1 : F) ^ (i + j)) * (Nat.choose i j : F) * v j := by
                        rw [hpow]; ring
                  _ = (-1 : F) ^ i * ((-1 : F) ^ (i + j) * (Nat.choose i j : F) * v j) := by ring
          _ = ((-1 : F) ^ i) * b i := by rw [← hbi]
      · intro k _ hnot
        have hgt : i < k := by have := Finset.mem_range.not.mp hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    refine ⟨c, ?_, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      have h0 := hval_c k₀ hk₀n
      have hsum0 : ∑ k ∈ Finset.range (n + 1), c k * (Nat.choose k₀ k : F) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [hall k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_mul]
      rw [hsum0] at h0
      have hsign : (-1 : F) ^ k₀ ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact hb₀ ((mul_eq_zero.mp h0.symm).resolve_left hsign)
    · intro k hdk
      dsimp only [c]
      split_ifs with hkn
      · rw [hv_full k hkn, hb_zero k hkn hdk, mul_zero]
      · rfl
    · intro w hwn hwS
      rw [hval_c w hwn, hb_supp w hwn hwS, mul_zero]

private theorem choose_prime_pow_sub_one_ne_zero {p : Nat} [Fact p.Prime] :
    ∀ (r k : Nat), k < p ^ r → (Nat.choose (p ^ r - 1) k : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro r
  induction r with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | succ r ih =>
    intro k hk
    have hstep := lucas_step_nat hp (p ^ (r + 1) - 1) k
    have hpow_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hdiv : (p ^ (r + 1) - 1) / p = p ^ r - 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : p ^ (r + 1) - 1 = (p ^ r - 1) * p + (p - 1) := by
        have hmul : (p ^ r - 1) * p = p ^ r * p - p := by
          rw [Nat.mul_sub_right_distrib, one_mul]
        have hge : p ≤ p ^ r * p := by nlinarith
        rw [pow_succ, hmul]
        omega
      rw [h1, mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
    have hmod : (p ^ (r + 1) - 1) % p = p - 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : p ^ (r + 1) - 1 = p * (p ^ r - 1) + (p - 1) := by
        have hmul : p * (p ^ r - 1) = p * p ^ r - p := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hge : p ≤ p * p ^ r := by nlinarith
        rw [pow_succ', hmul]
        omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    rw [hdiv, hmod] at hstep
    have hz := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hstep
    rw [hz, Nat.cast_mul]
    apply mul_ne_zero
    · exact ih (k / p) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
    · intro h0
      have hdvd : p ∣ Nat.choose (p - 1) (k % p) := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have hkm : k % p ≤ p - 1 := by have := Nat.mod_lt k hp.pos; omega
      have hfact_eq := Nat.choose_mul_factorial_mul_factorial hkm
      have hp_dvd_fact : p ∣ (p - 1).factorial := by
        rw [← hfact_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hnot_dvd : ¬ p ∣ (p - 1).factorial := by
        rw [hp.dvd_factorial]
        have hp2 : 2 ≤ p := hp.two_le
        omega
      exact hnot_dvd hp_dvd_fact

private theorem lucas_pow_step {p : Nat} (hp : p.Prime) :
    ∀ (s m k : Nat),
      Nat.choose m k ≡ Nat.choose (m / p ^ s) (k / p ^ s) * Nat.choose (m % p ^ s) (k % p ^ s) [MOD p] := by
  intro s
  induction s with
  | zero => intro m k; simp [Nat.ModEq, Nat.mod_one]
  | succ s ih =>
    intro m k
    have h1 := lucas_step_nat hp m k
    have h2 := ih (m / p) (k / p)
    have h3 := h1.trans (h2.mul_right (Nat.choose (m % p) (k % p)))
    have hdm : (m / p) / p ^ s = m / p ^ (s + 1) := by rw [pow_succ', Nat.div_div_eq_div_mul]
    have hdk : (k / p) / p ^ s = k / p ^ (s + 1) := by rw [pow_succ', Nat.div_div_eq_div_mul]
    have hmod_step : Nat.choose (m % p ^ (s + 1)) (k % p ^ (s + 1)) ≡
        Nat.choose ((m / p) % p ^ s) ((k / p) % p ^ s) * Nat.choose (m % p) (k % p) [MOD p] := by
      have hls := lucas_step_nat hp (m % p ^ (s + 1)) (k % p ^ (s + 1))
      have hm1 : (m % p ^ (s + 1)) / p = (m / p) % p ^ s := by
        rw [pow_succ, Nat.mod_mul_left_div_self]
      have hk1 : (k % p ^ (s + 1)) / p = (k / p) % p ^ s := by
        rw [pow_succ, Nat.mod_mul_left_div_self]
      have hm2 : (m % p ^ (s + 1)) % p = m % p :=
        Nat.mod_mod_of_dvd m ⟨p ^ s, pow_succ' p s⟩
      have hk2 : (k % p ^ (s + 1)) % p = k % p :=
        Nat.mod_mod_of_dvd k ⟨p ^ s, pow_succ' p s⟩
      rwa [hm1, hk1, hm2, hk2] at hls
    rw [hdm, hdk, mul_assoc] at h3
    exact h3.trans (Nat.ModEq.mul_left _ hmod_step.symm)

/-- **Lemma 6.2 (Beck–Li 2013 — Lucas Restriction Lower Bound, Repaired `F_p` / `p^{m-ℓ}`):**
Let `p` be prime, `q ≥ 2` with `Nat.Coprime p q`, `m ≥ 1`, `N = p^m - 1`, `a : ℕ`, and
`ℓ = Nat.log p (q - 1)`. If `b : ℕ → ZMod p` is nonzero on `{0, ..., N}`, supported only on
indices `k ≡ a [MOD q]`, and satisfies `∑_{k ≤ N} b k * C(w, k) = 0` for all `d ≤ w ≤ N`, then
`N * (p ^ ℓ - 1) < p ^ ℓ * d` (and when `ℓ ≤ m`, `p ^ m - p ^ (m - ℓ) < d`). -/
theorem bl13_lem6_2_lucas_weight_lb {p q m a d : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hcop : Nat.Coprime p q) (hm : 1 ≤ m)
    (b : Nat → ZMod p) (hb_ne : ∃ k ≤ p ^ m - 1, b k ≠ 0)
    (hb_supp : ∀ k ≤ p ^ m - 1, k % q ≠ a % q → b k = 0)
    (hb_zero : ∀ w ≤ p ^ m - 1, d ≤ w →
      (∑ k ∈ Finset.range (p ^ m), b k * (Nat.choose w k : ZMod p)) = 0) :
    (p ^ m - 1) * (p ^ Nat.log p (q - 1) - 1) < p ^ Nat.log p (q - 1) * d ∧
    (Nat.log p (q - 1) ≤ m → p ^ m - p ^ (m - Nat.log p (q - 1)) < d) := by
  have hp : p.Prime := Fact.out
  have _ := hm
  let ℓ := Nat.log p (q - 1)
  have hpℓ_lt_q : p ^ ℓ < q := by
    have hle : p ^ ℓ ≤ q - 1 := Nat.pow_log_le_self p (by omega : q - 1 ≠ 0)
    omega
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.pos
  by_cases hℓm : ℓ ≤ m
  · -- Main case `ℓ ≤ m`: fix the top `ℓ` base-`p` digits to `p - 1`!
    let s := m - ℓ
    let wHi := (p ^ ℓ - 1) * p ^ s
    have hwHi_eq : wHi = p ^ m - p ^ s := by
      dsimp only [wHi]
      rw [Nat.mul_sub_right_distrib, one_mul, ← pow_add]
      have : ℓ + s = m := by omega
      rw [this]
    have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
    have hpm_eq : p ^ ℓ * p ^ s = p ^ m := by
      rw [← pow_add]; congr 1; omega
    -- Show `k ↦ k % p^s` is injective on `{k < p^m | k % q = a % q}`!
    have hmod_inj : ∀ k₁ k₂ : Nat, k₁ < p ^ m → k₂ < p ^ m →
        k₁ % q = a % q → k₂ % q = a % q → k₁ % p ^ s = k₂ % p ^ s → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ hq₁ hq₂ hp₁₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this k₂ k₁ hk₂ hk₁ hq₂ hq₁ hp₁₂.symm (by omega)).symm
      have hdiv_q : q ∣ (k₂ - k₁) := by
        have h1 : k₁ ≡ k₂ [MOD q] := hq₁.trans hq₂.symm
        exact (Nat.modEq_iff_dvd' hle).mp h1
      have hdiv_ps : p ^ s ∣ (k₂ - k₁) := (Nat.modEq_iff_dvd' hle).mp hp₁₂
      have hcop_s : Nat.Coprime (p ^ s) q := hcop.pow_left s
      have hdiv_prod : p ^ s * q ∣ (k₂ - k₁) := hcop_s.mul_dvd_of_dvd_of_dvd hdiv_ps hdiv_q
      have hlt_prod : k₂ - k₁ < p ^ s * q := by
        calc k₂ - k₁ ≤ k₂ := Nat.sub_le k₂ k₁
          _ < p ^ m := hk₂
          _ = p ^ s * p ^ ℓ := by rw [mul_comm, hpm_eq]
          _ < p ^ s * q := Nat.mul_lt_mul_of_pos_left hpℓ_lt_q (by omega)
      have h0 : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdiv_prod hlt_prod
      omega
    -- Define restricted support `{k % p^s | k < p^m, b k ≠ 0}` and pick its minimal element `r₀`!
    let activeK : Finset Nat := (Finset.range (p ^ m)).filter (fun k => b k ≠ 0)
    have hactive_ne : activeK.Nonempty := by
      rcases hb_ne with ⟨k₀, hk₀, hb₀⟩
      have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb₀⟩⟩
    let activeR : Finset Nat := activeK.image (fun k => k % p ^ s)
    have hR_ne : activeR.Nonempty := hactive_ne.image _
    let r₀ : Nat := activeR.min' hR_ne
    have hr₀_mem : r₀ ∈ activeR := Finset.min'_mem activeR hR_ne
    rcases Finset.mem_image.mp hr₀_mem with ⟨k₀, hk₀_act, hk₀_mod⟩
    rcases Finset.mem_filter.mp hk₀_act with ⟨hk₀_r, hbk₀⟩
    have hk₀_lt : k₀ < p ^ m := Finset.mem_range.mp hk₀_r
    have hr₀_lt : r₀ < p ^ s := by rw [← hk₀_mod]; exact Nat.mod_lt k₀ (by omega)
    -- Evaluate at `w = wHi + r₀ < p^m`!
    let w₀ : Nat := wHi + r₀
    have hw₀_lt : w₀ < p ^ m := by
      dsimp only [w₀]; rw [hwHi_eq]
      have : p ^ s ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hval_ne : (∑ k ∈ Finset.range (p ^ m), b k * (Nat.choose w₀ k : ZMod p)) ≠ 0 := by
      have hw₀_div : w₀ / p ^ s = p ^ ℓ - 1 := by
        dsimp only [w₀, wHi]
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₀_lt, add_zero]
      have hw₀_mod : w₀ % p ^ s = r₀ := by
        dsimp only [w₀, wHi]
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
      rw [Finset.sum_eq_single k₀]
      · have hluc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (lucas_pow_step hp s w₀ k₀)
        rw [hw₀_div, hw₀_mod, hk₀_mod, Nat.choose_self, mul_one] at hluc
        rw [hluc]
        have hk₀_div_lt : k₀ / p ^ s < p ^ ℓ :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm, hpm_eq])
        exact mul_ne_zero hbk₀ (choose_prime_pow_sub_one_ne_zero ℓ (k₀ / p ^ s) hk₀_div_lt)
      · intro k hk hne
        by_cases hbk : b k = 0
        · rw [hbk, zero_mul]
        · have hk_lt : k < p ^ m := Finset.mem_range.mp hk
          have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
          have hk_q : k % q = a % q := by
            by_contra hne_q; exact hbk (hb_supp k (by omega) hne_q)
          have hk₀_q : k₀ % q = a % q := by
            by_contra hne_q; exact hbk₀ (hb_supp k₀ (by omega) hne_q)
          have hmod_ne : k % p ^ s ≠ r₀ := by
            intro hEq
            exact hne (hmod_inj k k₀ hk_lt hk₀_lt hk_q hk₀_q (hEq.trans hk₀_mod.symm))
          have hmod_ge : r₀ ≤ k % p ^ s :=
            Finset.min'_le activeR (k % p ^ s)
              (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hbk⟩, rfl⟩)
          have hr₀_lt_k : r₀ < k % p ^ s := by omega
          have hluc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (lucas_pow_step hp s w₀ k)
          rw [hw₀_div, hw₀_mod, Nat.choose_eq_zero_of_lt hr₀_lt_k, mul_zero, Nat.cast_zero] at hluc
          rw [hluc, mul_zero]
      · intro hnot; exact (hnot hk₀_r).elim
    have hw₀_lt_d : w₀ < d := by
      by_contra hge
      have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      exact hval_ne (hb_zero w₀ (by omega) (by omega))
    have hstrict : p ^ m - p ^ s < d := by
      rw [← hwHi_eq]; dsimp only [w₀] at hw₀_lt_d; omega
    refine ⟨?_, fun _ => hstrict⟩
    have hmul_eq : p ^ ℓ * (p ^ m - p ^ s) = p ^ m * (p ^ ℓ - 1) := by
      rw [← hwHi_eq]
      dsimp only [wHi]
      calc p ^ ℓ * ((p ^ ℓ - 1) * p ^ s)
          = (p ^ ℓ * p ^ s) * (p ^ ℓ - 1) := by ring
        _ = p ^ m * (p ^ ℓ - 1) := by rw [hpm_eq]
    have hstep1 : (p ^ m - 1) * (p ^ ℓ - 1) ≤ p ^ m * (p ^ ℓ - 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have hstep2 : p ^ ℓ * (p ^ m - p ^ s) < p ^ ℓ * d :=
      Nat.mul_lt_mul_of_pos_left hstrict (by omega)
    change (p ^ m - 1) * (p ^ ℓ - 1) < p ^ ℓ * d
    omega
  · -- Boundary case `m < ℓ`: `p^m < p^ℓ < q`, so at most ONE index `k₀ < p^m` satisfies `k₀ ≡ a [MOD q]`!
    have hpm_lt_q : p ^ m < q :=
      lt_trans (Nat.pow_lt_pow_right hp.one_lt (by omega : m < ℓ)) hpℓ_lt_q
    rcases hb_ne with ⟨k₀, hk₀_le, hbk₀⟩
    have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    have hk₀_lt : k₀ < p ^ m := by omega
    have hk₀_q : k₀ % q = a % q := by
      by_contra hne_q; exact hbk₀ (hb_supp k₀ hk₀_le hne_q)
    have hval_N : (∑ k ∈ Finset.range (p ^ m), b k * (Nat.choose (p ^ m - 1) k : ZMod p)) ≠ 0 := by
      rw [Finset.sum_eq_single k₀]
      · exact mul_ne_zero hbk₀ (choose_prime_pow_sub_one_ne_zero m k₀ hk₀_lt)
      · intro k hk hne
        have hk_lt : k < p ^ m := Finset.mem_range.mp hk
        have hbk0 : b k = 0 := by
          apply hb_supp k (by omega)
          intro hkq
          have hEq : k % q = k₀ % q := hkq.trans hk₀_q.symm
          rw [Nat.mod_eq_of_lt (lt_trans hk_lt hpm_lt_q),
            Nat.mod_eq_of_lt (lt_trans hk₀_lt hpm_lt_q)] at hEq
          exact hne hEq
        rw [hbk0, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hk₀_lt)).elim
    have hN_lt_d : p ^ m - 1 < d := by
      by_contra hge
      exact hval_N (hb_zero (p ^ m - 1) (le_refl _) (by omega))
    refine ⟨?_, fun h => (hℓm h).elim⟩
    have h1 : (p ^ m - 1) * (p ^ ℓ - 1) ≤ (p ^ m - 1) * p ^ ℓ :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have h2 : (p ^ m - 1) * p ^ ℓ < d * p ^ ℓ :=
      Nat.mul_lt_mul_of_pos_right hN_lt_d (by omega)
    linarith

private theorem bl13_cor6_4_shifted_sym_lb {p q m n a d : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hcop : Nat.Coprime p q) (hm : 1 ≤ m) (hn : n + 1 = p ^ m)
    {f : FuncSpace (ZMod p) n} (hsym : IsSymmetricFun f)
    (hdeg : f ∈ PolyLe (ZMod p) n d)
    (hsupp : ∀ x : Cube n, hammingWeight x % q ≠ a % q → f x = 0)
    (hne : f ≠ 0) :
    n * (p ^ Nat.log p (q - 1) - 1) ≤ p ^ Nat.log p (q - 1) * d := by
  obtain ⟨c, hc_d, _, hf_eq⟩ := symmetric_mem_polyLe_exists_elemSym (ZMod p) hsym hdeg
  have hc_ne : ∃ k ≤ n, c k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; rw [hf_eq]
    apply Finset.sum_eq_zero; intro k hk
    rw [hall k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), zero_smul]
  let S : Finset Nat := (Finset.range (n + 1)).filter (fun w => w % q = a % q)
  have hc_supp : ∀ w ≤ n, w ∉ S →
      (∑ k ∈ Finset.range (n + 1), c k * (Nat.choose w k : ZMod p)) = 0 := by
    intro w hwn hwS
    have hndiv : w % q ≠ a % q := fun h0 =>
      hwS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hwn), h0⟩)
    have hval := hsupp (weightVec n w) (by rwa [hammingWeight_weightVec hwn])
    rw [hf_eq, sum_elemSymPoly_eval, hammingWeight_weightVec hwn] at hval
    exact hval
  have hdual := (bl13_prop6_1_mobius_duality (ZMod p) n (d + 1) S).mp
    ⟨c, hc_ne, fun k hk => hc_d k (by omega), hc_supp⟩
  rcases hdual with ⟨b, hb_ne, hb_supp, hb_zero⟩
  have hn_eq : n = p ^ m - 1 := by omega
  let ℓ := Nat.log p (q - 1)
  have hp : p.Prime := Fact.out
  change n * (p ^ ℓ - 1) ≤ p ^ ℓ * d
  by_cases hℓm : ℓ ≤ m
  · have hstrict : p ^ m - p ^ (m - ℓ) < d + 1 := (bl13_lem6_2_lucas_weight_lb (p := p) (q := q)
      (m := m) (a := a) (d := d + 1) hq hcop hm b (hn_eq ▸ hb_ne)
      (fun k hk hne_q => hb_supp k (by omega) (fun hmem =>
        hne_q (by simpa [S] using (Finset.mem_filter.mp hmem).2)))
      (fun w hw hdw => by
        have h1 := hb_zero w (by omega) hdw
        rwa [hn] at h1)).2 hℓm
    have hle_d : p ^ m - p ^ (m - ℓ) ≤ d := by omega
    have hpm_eq : p ^ ℓ * p ^ (m - ℓ) = p ^ m := by rw [← pow_add]; congr 1; omega
    have hmul_eq : p ^ ℓ * (p ^ m - p ^ (m - ℓ)) = p ^ m * (p ^ ℓ - 1) := by
      rw [Nat.mul_sub_left_distrib, hpm_eq, Nat.mul_sub_left_distrib, mul_one, mul_comm (p ^ ℓ)]
    have h1 : n * (p ^ ℓ - 1) ≤ p ^ m * (p ^ ℓ - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : p ^ ℓ * (p ^ m - p ^ (m - ℓ)) ≤ p ^ ℓ * d := Nat.mul_le_mul_left _ hle_d
    omega
  · have hpm_lt_q : p ^ m < q := by
      have hpℓ_lt_q : p ^ ℓ < q := by
        have hle : p ^ ℓ ≤ q - 1 := Nat.pow_log_le_self p (by omega : q - 1 ≠ 0)
        omega
      exact lt_trans (Nat.pow_lt_pow_right hp.one_lt (by omega : m < ℓ)) hpℓ_lt_q
    have hnd : n ≤ d := by
      rcases hb_ne with ⟨k₀, hk₀n, hbk₀⟩
      have hk₀_q : k₀ % q = a % q := by
        by_contra hne_q
        exact hbk₀ (hb_supp k₀ hk₀n (fun hmem => hne_q (Finset.mem_filter.mp hmem).2))
      by_contra hlt
      have h0 := hb_zero n (le_refl n) (by omega)
      rw [Finset.sum_eq_single k₀] at h0
      · have hne_ch : (Nat.choose n k₀ : ZMod p) ≠ 0 := by
          rw [hn_eq]
          exact choose_prime_pow_sub_one_ne_zero m k₀ (by omega)
        exact mul_ne_zero hbk₀ hne_ch h0
      · intro k hk hne_k
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnotS : k ∉ S := by
          intro hmem
          have hdiv : k % q = a % q := (Finset.mem_filter.mp hmem).2
          have hEq : k % q = k₀ % q := hdiv.trans hk₀_q.symm
          rw [Nat.mod_eq_of_lt (by omega : k < q), Nat.mod_eq_of_lt (by omega : k₀ < q)] at hEq
          exact hne_k hEq
        rw [hb_supp k hkn hnotS, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    calc n * (p ^ ℓ - 1) ≤ n * p ^ ℓ := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      _ = p ^ ℓ * n := mul_comm _ _
      _ ≤ p ^ ℓ * d := Nat.mul_le_mul_left _ hnd

/-- **Corollary 6.4 (Beck–Li 2013 — Lower Bound When `n + 1 = p^m`):**
When `n + 1 = p ^ m` (`m ≥ 1`, `p` prime, `q ≥ 2`, `Nat.Coprime p q`), every nonzero symmetric
polynomial `f ∈ PolyLe (ZMod p) n d ∩ ⟨χ_q⟩` satisfies `n * (p ^ ℓ - 1) ≤ p ^ ℓ * d`, where
`ℓ = Nat.log p (q - 1)`. -/
theorem bl13_cor6_4_sym_modQ_lb {p q m n d : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hcop : Nat.Coprime p q) (hm : 1 ≤ m) (hn : n + 1 = p ^ m)
    {f : FuncSpace (ZMod p) n} (hsym : IsSymmetricFun f)
    (hdeg : f ∈ PolyLe (ZMod p) n d) (hideal : InBoolIdeal (ZMod p) (modQZeroBool q n) f)
    (hne : f ≠ 0) :
    n * (p ^ Nat.log p (q - 1) - 1) ≤ p ^ Nat.log p (q - 1) * d :=
  bl13_cor6_4_shifted_sym_lb (a := 0) hq hcop hm hn hsym hdeg
    (fun x hx => hideal x (by simp only [modQZeroBool, decide_eq_false_iff_not]; simpa using hx)) hne

/-- **Repaired Corollary 6.4 Upper Bound (`L671` Off-by-1 Fix):**
Over ANY field `F`, for every `n ≥ 1` and `q ≥ 2`, `χ_q` vanishes on exactly `n - ⌊n/q⌋` Hamming
weights in `{0, ..., n}` (not `n - ⌊n/q⌋ - 1`), so solving `n - ⌊n/q⌋` homogeneous linear equations
in `n - ⌊n/q⌋ + 1` variables yields a nonzero symmetric polynomial in `⟨χ_q⟩` of degree
`≤ n - ⌊n/q⌋`. -/
theorem bl13_cor6_4_repaired_sym_ub (F : Type*) [Field F] {q n : Nat} (hq : 2 ≤ q) :
    let zeroW := (Finset.range (n + 1)).filter (fun w => w % q ≠ 0)
    zeroW.card = n - n / q ∧
    ∃ f : FuncSpace F n, IsSymmetricFun f ∧ f ∈ PolyLe F n (n - n / q) ∧
      InBoolIdeal F (modQZeroBool q n) f ∧ f ≠ 0 := by
  let zeroW := (Finset.range (n + 1)).filter (fun w => w % q ≠ 0)
  have hcard_one : ((Finset.range (n + 1)).filter (fun w => w % q = 0)).card = n / q + 1 := by
    have hf := (zeroWeightCount_formula (q := q) (n := n) (ℓ := 0) hq (Nat.zero_le n)).1 rfl
    simpa [zeroWeightCount] using hf
  have hcard_zero : zeroW.card = n - n / q := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
      (p := fun w => w % q = 0)
    rw [Finset.card_range, hcard_one] at htot
    have hfilt_eq : zeroW = (Finset.range (n + 1)).filter (fun w => ¬ w % q = 0) := rfl
    rw [hfilt_eq]
    omega
  refine ⟨hcard_zero, ?_⟩
  let m := n - n / q
  have hm_le : m ≤ n := Nat.sub_le n (n / q)
  let evalMap : (Fin (m + 1) → F) →ₗ[F] (zeroW → F) :=
    { toFun := fun c w => ∑ k : Fin (m + 1), c k * (Nat.choose w.1 k.val : F)
      map_add' := fun c₁ c₂ => by funext w; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank F (LinearMap.ker evalMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
    have hdom : Module.finrank F (Fin (m + 1) → F) = m + 1 := by
      rw [Module.finrank_pi_fintype]; simp
    have hcod : Module.finrank F (LinearMap.range evalMap) ≤ m := by
      calc Module.finrank F (LinearMap.range evalMap)
          ≤ Module.finrank F (zeroW → F) := Submodule.finrank_le _
        _ = zeroW.card := by rw [Module.finrank_pi_fintype]; simp
        _ = m := hcard_zero
    omega
  have hne_bot : LinearMap.ker evalMap ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let f : FuncSpace F n := ∑ k : Fin (m + 1), c k • elemSymPoly F n k.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro σ x
    dsimp only [f]
    rw [Finset.sum_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul, elemSymPoly_isSymmetric F n k.val σ x]
  · exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (polyLe_mono F (by omega) (elemSymPoly_mem_polyLe F n k.val))
  · intro x hfalse
    have hndiv : hammingWeight x % q ≠ 0 := by simpa [modQZeroBool] using hfalse
    have hw_mem : hammingWeight x ∈ zeroW :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hammingWeight_le x)), hndiv⟩
    have hzero := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨hammingWeight x, hw_mem⟩
    dsimp only [f]
    rw [Finset.sum_apply]
    simpa [evalMap, Pi.smul_apply, smul_eq_mul, elemSymPoly_eval_hammingWeight] using hzero
  · intro h0
    have hli := (elemSymPoly_linearIndependent F n).comp
      (fun k : Fin (m + 1) => (⟨k.val, by omega⟩ : Fin (n + 1)))
      (fun k₁ k₂ h => Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) h))
    apply hc_ne0
    funext k
    exact Fintype.linearIndependent_iff.mp hli c h0 k

/-- Explicit `3 × 3` symmetric evaluation matrix at `n = 4, q = 3` over `𝔽_2` (`w ∈ {1, 2, 4}`,
`j ∈ {0, 1, 2}`): full rank `3`, refuting the paper's `n - ⌊n/q⌋ - 1 = 2` claim. -/
def cor6_4WitnessMat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j =>
    let w : Nat := match i.val with | 0 => 1 | 1 => 2 | _ => 4
    (Nat.choose w j.val : ZMod 2)

/-- **Concrete `n = 4, q = 3, p = 2` Witness for Repaired Corollary 6.4 (`L671`):**
1. `cor6_4WitnessMat.det = 1 ≠ 0` over `ZMod 2` (exact `decide` check),
2. Every symmetric polynomial `f ∈ PolyLe (ZMod 2) 4 2 ∩ ⟨χ_3⟩` is identically `0` (refuting degree
   `n - ⌊n/q⌋ - 1 = 2`),
3. `elemSymPoly (ZMod 2) 4 3` is a nonzero symmetric polynomial of exact degree `3 = 4 - ⌊4/3⌋` in
   `⟨χ_3⟩`. -/
theorem bl13_cor6_4_n4_q3_p2_witness :
    cor6_4WitnessMat.det = 1 ∧
    (∀ f : FuncSpace (ZMod 2) 4, IsSymmetricFun f → f ∈ PolyLe (ZMod 2) 4 2 →
      InBoolIdeal (ZMod 2) (modQZeroBool 3 4) f → f = 0) ∧
    (IsSymmetricFun (elemSymPoly (ZMod 2) 4 3) ∧
      elemSymPoly (ZMod 2) 4 3 ∈ PolyLe (ZMod 2) 4 3 ∧
      InBoolIdeal (ZMod 2) (modQZeroBool 3 4) (elemSymPoly (ZMod 2) 4 3) ∧
      elemSymPoly (ZMod 2) 4 3 ≠ 0) := by
  have hdet : cor6_4WitnessMat.det = 1 := by decide
  refine ⟨hdet, ?_, elemSymPoly_isSymmetric (ZMod 2) 4 3, elemSymPoly_mem_polyLe (ZMod 2) 4 3, ?_, ?_⟩
  · intro f hsym hdeg hideal
    obtain ⟨c, hc_d, _, hf_eq⟩ := symmetric_mem_polyLe_exists_elemSym (ZMod 2) hsym hdeg
    have hev : ∀ w : Nat, w ≤ 4 → w % 3 ≠ 0 →
        c 0 * (Nat.choose w 0 : ZMod 2) + c 1 * (Nat.choose w 1 : ZMod 2) +
          c 2 * (Nat.choose w 2 : ZMod 2) = 0 := by
      intro w hw4 hndiv
      have hfalse : modQZeroBool 3 4 (weightVec 4 w) = false := by
        simp [modQZeroBool, hammingWeight_weightVec hw4, hndiv]
      have h0 := hideal (weightVec 4 w) hfalse
      rw [hf_eq, sum_elemSymPoly_eval, hammingWeight_weightVec hw4] at h0
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0
      rw [hc_d 3 (by decide), hc_d 4 (by decide), zero_mul, zero_mul, add_zero, add_zero] at h0
      exact h0
    have h1 := hev 1 (by decide) (by decide)
    have h2 := hev 2 (by decide) (by decide)
    have h4 := hev 4 (by decide) (by decide)
    have hc0 : c 0 = 0 := by
      have : (Nat.choose 4 0 : ZMod 2) = 1 ∧ (Nat.choose 4 1 : ZMod 2) = 0 ∧
          (Nat.choose 4 2 : ZMod 2) = 0 := by decide
      rw [this.1, this.2.1, this.2.2] at h4
      simpa using h4
    have hc1 : c 1 = 0 := by
      have : (Nat.choose 1 0 : ZMod 2) = 1 ∧ (Nat.choose 1 1 : ZMod 2) = 1 ∧
          (Nat.choose 1 2 : ZMod 2) = 0 := by decide
      rw [hc0, this.1, this.2.1, this.2.2] at h1
      simpa using h1
    have hc2 : c 2 = 0 := by
      have : (Nat.choose 2 0 : ZMod 2) = 1 ∧ (Nat.choose 2 1 : ZMod 2) = 0 ∧
          (Nat.choose 2 2 : ZMod 2) = 1 := by decide
      rw [hc0, hc1, this.1, this.2.1, this.2.2] at h2
      simpa using h2
    rw [hf_eq]
    apply Finset.sum_eq_zero
    intro k hk
    have hk4 : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    interval_cases k
    · rw [hc0, zero_smul]
    · rw [hc1, zero_smul]
    · rw [hc2, zero_smul]
    · rw [hc_d 3 (by decide), zero_smul]
    · rw [hc_d 4 (by decide), zero_smul]
  · intro x hfalse
    have hndiv : hammingWeight x % 3 ≠ 0 := by simpa [modQZeroBool] using hfalse
    have hle : hammingWeight x ≤ 4 := hammingWeight_le x
    rw [elemSymPoly_eval_hammingWeight]
    have hw : hammingWeight x = 1 ∨ hammingWeight x = 2 ∨ hammingWeight x = 4 := by omega
    rcases hw with hw | hw | hw <;> rw [hw] <;> decide
  · intro h0
    have h3 := congrFun h0 (weightVec 4 3)
    rw [elemSymPoly_eval_hammingWeight, hammingWeight_weightVec (by decide)] at h3
    change (Nat.choose 3 3 : ZMod 2) = 0 at h3
    simp at h3

/-- **Corollary 6.5 (Beck–Li 2013 — General `n` Symmetric `⟨χ_q⟩` Lower Bound via Restriction):**
For every `n ≥ 1`, prime `p`, and `q ≥ 2` with `Nat.Coprime p q`, letting
`n' = n + 1 - p ^ (Nat.log p (n + 1))` (so `n - n' + 1 = p ^ (Nat.log p (n + 1))`), every nonzero
symmetric polynomial `f ∈ PolyLe (ZMod p) n d ∩ ⟨χ_q⟩` satisfies
`(n - n') * (p ^ ℓ - 1) ≤ p ^ ℓ * d`, where `ℓ = Nat.log p (q - 1)`. -/
theorem bl13_cor6_5_general_n_sym_modQ_lb {p q n d : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {f : FuncSpace (ZMod p) n} (hsym : IsSymmetricFun f)
    (hdeg : f ∈ PolyLe (ZMod p) n d) (hideal : InBoolIdeal (ZMod p) (modQZeroBool q n) f)
    (hne : f ≠ 0) :
    let n' := n + 1 - p ^ (Nat.log p (n + 1))
    (n - n') * (p ^ Nat.log p (q - 1) - 1) ≤ p ^ Nat.log p (q - 1) * d := by
  have hp : p.Prime := Fact.out
  let m := Nat.log p (n + 1)
  have hpm_le : p ^ m ≤ n + 1 := Nat.pow_log_le_self p (Nat.succ_ne_zero n)
  have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
  by_cases hm0 : m = 0
  · dsimp only
    have hpow1 : p ^ Nat.log p (n + 1) = 1 := by change p ^ m = 1; rw [hm0, pow_zero]
    rw [hpow1]
    simp
  · have hm1 : 1 ≤ m := by omega
    let N := n - (n + 1 - p ^ m)
    have hN_eq : N + 1 = p ^ m := by dsimp only [N]; omega
    have hN_le : N ≤ n := Nat.sub_le n _
    have hex : ∃ x₀ : Cube n, f x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨x₀, hx₀⟩
    let extVec (y : Cube N) : Cube n := fun i => if h : i.val < N then y ⟨i.val, h⟩ else x₀ i
    let g : FuncSpace (ZMod p) N := fun y => f (extVec y)
    let tailWt : Nat := (Finset.univ.filter (fun i : Fin n => ¬ i.val < N ∧ x₀ i = true)).card
    have hwt_ext : ∀ y : Cube N, hammingWeight (extVec y) = hammingWeight y + tailWt := by
      intro y
      dsimp only [hammingWeight, tailWt]
      have hsplit : Finset.univ.filter (fun i : Fin n => extVec y i = true) =
          Finset.univ.filter (fun i : Fin n => i.val < N ∧ extVec y i = true) ∪
          Finset.univ.filter (fun i : Fin n => ¬ i.val < N ∧ extVec y i = true) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin n => i.val < N ∧ extVec y i = true))
          (Finset.univ.filter (fun i : Fin n => ¬ i.val < N ∧ extVec y i = true)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      have hL : (Finset.univ.filter (fun i : Fin n => i.val < N ∧ extVec y i = true)).card =
          (Finset.univ.filter (fun j : Fin N => y j = true)).card := by
        symm
        apply Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin n))
        · intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, ?_⟩
          simpa [extVec, j.isLt] using (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ hEq
          exact Fin.ext (congrArg (Fin.val : Fin n → Nat) hEq)
        · intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, hev⟩
          simp only [extVec, hlt, ↓reduceDIte] at hev
          exact ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩, Fin.ext rfl⟩
      have hR : Finset.univ.filter (fun i : Fin n => ¬ i.val < N ∧ extVec y i = true) =
          Finset.univ.filter (fun i : Fin n => ¬ i.val < N ∧ x₀ i = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : i.val < N
        · simp [hlt]
        · simp [hlt, extVec]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hL, hR]
    have hg_sym : IsSymmetricFun g := by
      intro σ y
      let τFun : Fin n → Fin n := fun i =>
        if h : i.val < N then ⟨(σ ⟨i.val, h⟩).val, by omega⟩ else i
      let τInv : Fin n → Fin n := fun i =>
        if h : i.val < N then ⟨(σ.symm ⟨i.val, h⟩).val, by omega⟩ else i
      let τ : Equiv.Perm (Fin n) :=
        { toFun := τFun
          invFun := τInv
          left_inv := fun i => by
            dsimp only [τFun, τInv]
            by_cases h : i.val < N
            · have hlt : (σ ⟨i.val, h⟩).val < N := (σ ⟨i.val, h⟩).isLt
              simp only [h, ↓reduceDIte, hlt]
              apply Fin.ext
              exact congrArg (Fin.val : Fin N → Nat) (Equiv.symm_apply_apply σ ⟨i.val, h⟩)
            · simp [h]
          right_inv := fun i => by
            dsimp only [τFun, τInv]
            by_cases h : i.val < N
            · have hlt : (σ.symm ⟨i.val, h⟩).val < N := (σ.symm ⟨i.val, h⟩).isLt
              simp only [h, ↓reduceDIte, hlt]
              apply Fin.ext
              exact congrArg (Fin.val : Fin N → Nat) (Equiv.apply_symm_apply σ ⟨i.val, h⟩)
            · simp [h] }
      have hcomp : extVec (y ∘ σ) = extVec y ∘ τ := by
        funext i
        change extVec (y ∘ σ) i = extVec y (τFun i)
        dsimp only [extVec, Function.comp_apply, τFun]
        by_cases h : i.val < N
        · have hlt : (σ ⟨i.val, h⟩).val < N := (σ ⟨i.val, h⟩).isLt
          simp only [h, ↓reduceDIte, hlt]
        · simp [h]
      dsimp only [g]
      rw [hcomp, hsym τ]
    have hg_deg : g ∈ PolyLe (ZMod p) N d := by
      have hcomp_poly : ∀ P : FuncSpace (ZMod p) n, P ∈ PolyLe (ZMod p) n d →
          (fun y : Cube N => P (extVec y)) ∈ PolyLe (ZMod p) N d := by
        intro P hP
        induction hP using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨⟨T, hT⟩, rfl⟩
          have hprod : (fun y : Cube N => monomialFun (ZMod p) T (extVec y)) =
              ∏ i ∈ T, fun y : Cube N => boolToField (ZMod p) (extVec y i) := by
            funext y; rw [Finset.prod_apply]; rfl
          rw [hprod]
          have hmem := polyLe_prod_mem (ZMod p) T
            (fun i => fun y : Cube N => boolToField (ZMod p) (extVec y i))
            (fun i => if i.val < N then 1 else 0)
            (fun i _ => by
              by_cases hi : i.val < N
              · simp only [hi, ↓reduceIte]
                have hEq : (fun y : Cube N => boolToField (ZMod p) (extVec y i)) =
                    (fun y : Cube N => boolToField (ZMod p) (y ⟨i.val, hi⟩)) := by
                  funext y; simp [extVec, hi]
                rw [hEq]
                exact coord_mem_polyLe (ZMod p) ⟨i.val, hi⟩
              · simp only [hi, ↓reduceIte]
                have hEq : (fun y : Cube N => boolToField (ZMod p) (extVec y i)) =
                    (fun _ : Cube N => boolToField (ZMod p) (x₀ i)) := by
                  funext y; simp [extVec, hi]
                rw [hEq]
                exact const_mem_polyLe (ZMod p) N 0 _)
          have hdeg_le : (∑ i ∈ T, if i.val < N then 1 else 0) ≤ d := by
            calc (∑ i ∈ T, if i.val < N then 1 else 0)
                ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
              _ = T.card := by simp
              _ ≤ d := hT
          exact polyLe_mono (ZMod p) hdeg_le hmem
        | zero => exact Submodule.zero_mem _
        | add u₁ u₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
        | smul r u _ ih => exact Submodule.smul_mem _ r ih
      exact hcomp_poly f hdeg
    have hg_ne : g ≠ 0 := by
      intro h0
      let y₀ : Cube N := fun j => x₀ ⟨j.val, by omega⟩
      have hext_y₀ : extVec y₀ = x₀ := by
        funext i; dsimp only [extVec, y₀]; split_ifs with h <;> rfl
      have hy0 := congrFun h0 y₀
      dsimp only [g] at hy0
      rw [hext_y₀] at hy0
      exact hx₀ hy0
    let a : Nat := (q - tailWt % q) % q
    have hg_supp : ∀ y : Cube N, hammingWeight y % q ≠ a % q → g y = 0 := by
      intro y hy
      apply hideal (extVec y)
      simp only [modQZeroBool, decide_eq_false_iff_not, hwt_ext y]
      intro hdiv
      apply hy
      have ha_lt : a < q := Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt ha_lt]
      have h1 : (hammingWeight y % q + tailWt % q) % q = 0 := by rwa [Nat.mod_add_mod, Nat.add_mod_mod]
      have hlt_y : hammingWeight y % q < q := Nat.mod_lt _ (by omega)
      have hlt_t : tailWt % q < q := Nat.mod_lt _ (by omega)
      by_cases ht0 : tailWt % q = 0
      · rw [ht0, add_zero, Nat.mod_eq_of_lt hlt_y] at h1
        simp [a, ht0, h1]
      · have ha_eq : a = q - tailWt % q := Nat.mod_eq_of_lt (by omega)
        rw [ha_eq]
        have hpos : 0 < hammingWeight y % q + tailWt % q := by omega
        have hlt2q : hammingWeight y % q + tailWt % q < 2 * q := by omega
        rcases Nat.dvd_iff_mod_eq_zero.mpr h1 with ⟨k, hk⟩
        rcases k with _ | _ | k
        · omega
        · omega
        · have : 2 * q ≤ q * (k + 1 + 1) := by nlinarith
          omega
    exact bl13_cor6_4_shifted_sym_lb (a := a) hq hcop hm1 hN_eq hg_sym hg_deg hg_supp hg_ne

end PNP.BL13ExactNegModQImmunityTheorem
