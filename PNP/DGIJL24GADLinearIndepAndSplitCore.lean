/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DGIJL24LocalBorderWaringCore
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Generalized Additive Decompositions, Border Splitting, & Differential Apolarity (`DGIJL 2024`)

This module formalizes the core splitting and apolarity machinery of Dutta, Gesmundo, Ikenmeyer,
Jindal, and Lysikov, *Fixed-Parameter Debordering of Waring Rank*, STACS 2024, LIPIcs Vol. 289,
pp. 30:1–30:15, `doi:10.4230/LIPIcs.STACS.2024.30` (extended version `arXiv:2401.07631v1`):

1. **Generalized Additive Decompositions (`Definition 8`) & Power-Product Linear Independence
   (`Lemma 9`, `Section 1`):**
   - Defines `GeneralizedAdditiveDecomp` using exact `Nat` exponents `d - (r_k - 1)` so the
     boundary `d = r_k - 1` evaluates cleanly to exponent `0`.
   - Proves the binary power-product linear independence lemma `dgijl_lemma9_binary` by induction
     on `m` (explicitly handling `m ≥ 2`, fixing the `m > 2` slip in the paper) via iterated
     partial differentiation `∂_2^{r_1}` and divisibility by `X 0`.
   - Lifts to arbitrary `n` variables (`dgijl_lemma9_gad_linear_indep`) over any `[Field K]
     [CharZero K]` using elementary infinite-field polynomial non-vanishing on 2-variable linear
     pullbacks (zero Zariski topology required).
2. **High-Degree Local Border Splitting (`Lemma 10`, `Section 2`):**
   - Partitions any weighted `r`-summand Laurent-series border decomposition (`1 ≤ r`, `r - 1 ≤ d`)
     by projective limit classes `[ℓ_i(0)]`, rescales each active class by `ε^{-q_k}` inside the
     scalar weights `c_i` (zero Puiseux root extraction), invokes `Lemma 7` and `Lemma 9` to rule
     out negative-order cross-class poles (`q < 0`), and produces a full Generalized Additive
     Decomposition (`dgijl_lemma10_gad_split_of_le`, with exact sum `∑ r_k = r` under minimality in
     `dgijl_lemma10_gad_split_minimal`).
3. **Differential Apolarity (`Proposition 19`, `Lemma 20`, `Corollary 21`, `Lemma 30`, `Section 3`):**
   - Defines the polynomial differential action `diffAct` of `T = K[∂_1, ..., ∂_n]` on
     `S = K[x_1, ..., x_n]`, proves its multiplicative homomorphic law, homogeneity degree shift,
     exact formula on powers `(linForm v)^d`, and nondegeneracy of the symmetric apolar pairing
     `apolarBilinForm` on `HomogPolySpace K n d` over `[CharZero K]`.
   - Deduces that `d`-th powers of linear forms span `HomogPolySpace K n d`, yielding the universal
     Waring rank bound `hasWeightedWaringRankLe_choose` (`WR_w(f) ≤ C(n + d - 1, d)`).
   - Proves `dgijl_prop19_homogeneous_ideal_iff_diff_closed`, `dgijl_lemma20_apolarity_lemma`,
     `dgijl_cor21_apolarity_waring_rank`, and `dgijl_lemma30_compressed_apolar_ideal`.
-/

namespace PNP.DGIJL24GADLinearIndepAndSplitCore

open scoped BigOperators
open HahnSeries MvPolynomial
open PNP.EGOWSimplePolyRankCeilingCore (HomogPolySpace homogMonoSet mem_homogMonoSet
  mem_homogPolySpace_iff finrank_homogPolySpace)
open PNP.DGIJL24LocalBorderWaringCore

/-! ## Section 1: Generalized Additive Decompositions (`Definition 8`) & Linear Independence (`Lemma 9`) -/

/-- A **Generalized Additive Decomposition** (`Definition 8`) of a degree-`d` homogeneous polynomial
`f` into `m` terms `∑_{k : Fin m} (linForm (ℓ k))^(d - (r k - 1)) * g k` with pairwise
non-proportional nonzero linear forms `ℓ k` and homogeneous `g k` of degree `r k - 1`. -/
structure GeneralizedAdditiveDecomp (K : Type) [Field K] (n d : Nat)
    (f : MvPolynomial (Fin n) K) where
  -- Number of local components `m`.
  m : Nat
  -- Local multiplicity sizes `r_1, ..., r_m ≥ 1`.
  r : Fin m → Nat
  -- Linear-form coefficient vectors `ℓ_1, ..., ℓ_m ∈ K^n \ {0}`.
  ℓ : Fin m → Fin n → K
  -- Homogeneous cofactor polynomials `g_k` of degree `r_k - 1`.
  g : Fin m → MvPolynomial (Fin n) K
  -- Positivity `1 ≤ r_k` for each component.
  hr_pos : ∀ k : Fin m, 1 ≤ r k
  -- Degree compatibility `r_k - 1 ≤ d` for each component.
  hr_le : ∀ k : Fin m, r k - 1 ≤ d
  -- Each base linear form is nonzero.
  hℓ_ne : ∀ k : Fin m, ℓ k ≠ 0
  -- Distinct components have non-proportional base linear forms.
  hnonprop : ∀ i j : Fin m, i ≠ j → ¬ LinearProportional (ℓ i) (ℓ j)
  -- Each cofactor `g_k` is homogeneous of degree `r_k - 1`.
  hg_hom : ∀ k : Fin m, (g k).IsHomogeneous (r k - 1)
  -- Exact decomposition identity `f = ∑ k, (linForm (ℓ k))^(d - (r k - 1)) * g k`.
  heq : f = ∑ k : Fin m, (linForm (ℓ k)) ^ (d - (r k - 1)) * g k

/-- Iterated partial derivative `(∂/∂x_1)^s` in two variables `MvPolynomial (Fin 2) K`. -/
noncomputable def pderiv1Iter {K : Type} [CommSemiring K] (s : Nat)
    (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  (MvPolynomial.pderiv (1 : Fin 2))^[s] h

/-- Exact monomial coefficient formula for `pderiv1Iter s h`. -/
theorem coeff_pderiv1Iter {K : Type} [CommSemiring K] (s : Nat)
    (h : MvPolynomial (Fin 2) K) (μ : Fin 2 →₀ Nat) :
    (pderiv1Iter s h).coeff μ =
      h.coeff (μ + Finsupp.single (1 : Fin 2) s) * (((μ 1 + s).descFactorial s : ℕ) : K) := by
  induction s generalizing μ with
  | zero =>
      simp [pderiv1Iter]
  | succ s' ih =>
      have hiter : pderiv1Iter (s' + 1) h = MvPolynomial.pderiv (1 : Fin 2) (pderiv1Iter s' h) := by
        simp [pderiv1Iter, Function.iterate_succ_apply']
      rw [hiter, MvPolynomial.coeff_pderiv, ih]
      have hadd : μ + Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) s' =
          μ + Finsupp.single (1 : Fin 2) (s' + 1) := by
        ext i
        by_cases hi : i = 1
        · subst hi; simp; omega
        · simp [hi]
      have hidx : (μ + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ Nat) 1 + s' = μ 1 + (s' + 1) := by
        simp; omega
      rw [hadd, hidx, mul_assoc]
      congr 1
      have hdesc : (μ 1 + (s' + 1)).descFactorial (s' + 1) =
          (μ 1 + 1) * (μ 1 + (s' + 1)).descFactorial s' := by
        rw [Nat.descFactorial_succ]
        have hsub : μ 1 + (s' + 1) - s' = μ 1 + 1 := by omega
        rw [hsub]
      rw [hdesc]
      push_cast
      ring

/-- `pderiv1Iter s` is additive. -/
theorem pderiv1Iter_add {K : Type} [CommSemiring K] (s : Nat) (p q : MvPolynomial (Fin 2) K) :
    pderiv1Iter s (p + q) = pderiv1Iter s p + pderiv1Iter s q := by
  induction s with
  | zero => rfl
  | succ s' ih =>
      simp only [pderiv1Iter, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, map_add]

/-- `pderiv1Iter s` distributes over finite sums. -/
theorem pderiv1Iter_sum {K : Type} [CommSemiring K] {ι : Type*} (s : Nat) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    pderiv1Iter s (∑ i ∈ t, f i) = ∑ i ∈ t, pderiv1Iter s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      induction s with
      | zero => rfl
      | succ s' ih => simp only [pderiv1Iter, Function.iterate_succ_apply'] at ih ⊢; rw [ih, map_zero]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pderiv1Iter_add, ih]

/-- Binary kernel characterization (`Lemma 9` Fact 1): for homogeneous `h ∈ K[y_0, y_1]_d`
(`1 ≤ s`, `s - 1 ≤ d`, `[CharZero K]`), `∂_1^s h = 0` iff `h = y_0^(d - (s - 1)) * g'` for
homogeneous `g'` of degree `s - 1`. -/
theorem pderiv1Iter_eq_zero_iff {K : Type} [Field K] [CharZero K] {d s : Nat}
    (hs : 1 ≤ s) (hsd : s - 1 ≤ d) {h : MvPolynomial (Fin 2) K} (hh : h.IsHomogeneous d) :
    pderiv1Iter s h = 0 ↔
      ∃ g' : MvPolynomial (Fin 2) K,
        g'.IsHomogeneous (s - 1) ∧ h = (MvPolynomial.X (0 : Fin 2)) ^ (d - (s - 1)) * g' := by
  classical
  have hdeg_of_mem : ∀ μ ∈ h.support, μ 0 + μ 1 = d := by
    intro μ hμ
    have hw := hh (MvPolynomial.mem_support_iff.mp hμ)
    have hsum : Finsupp.weight (1 : Fin 2 → Nat) μ = μ 0 + μ 1 := by
      change Finsupp.linearCombination ℕ (1 : Fin 2 → ℕ) μ = μ 0 + μ 1
      rw [Finsupp.linearCombination_apply]
      have hfin : (∑ i ∈ μ.support, μ i) = ∑ i : Fin 2, μ i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      simpa [Finsupp.sum, Fin.sum_univ_two] using hfin
    exact hsum.symm.trans hw
  constructor
  · intro hzero
    have hlt : ∀ μ ∈ h.support, μ 1 < s := by
      intro μ hμ
      by_contra hge
      have hsle : s ≤ μ 1 := not_lt.mp hge
      let ν : Fin 2 →₀ Nat := μ - Finsupp.single (1 : Fin 2) s
      have hν : ν + Finsupp.single (1 : Fin 2) s = μ := by
        ext i
        by_cases hi : i = 1
        · subst hi; simp [ν]; omega
        · simp [ν, hi]
      have hν1 : ν 1 + s = μ 1 := by
        have := congrArg (fun f => f 1) hν
        simpa using this
      have hc := congrArg (fun p => p.coeff ν) hzero
      rw [coeff_pderiv1Iter, hν, hν1] at hc
      have hdesc_ne : (((μ 1).descFactorial s : ℕ) : K) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hsle))
      have h0' : h.coeff μ * (((μ 1).descFactorial s : ℕ) : K) = 0 := by simpa using hc
      rcases mul_eq_zero.mp h0' with hc0 | hd0
      · exact (MvPolynomial.mem_support_iff.mp hμ) hc0
      · exact hdesc_ne hd0
    let k : Nat := d - (s - 1)
    let g' : MvPolynomial (Fin 2) K :=
      ∑ μ ∈ h.support, MvPolynomial.monomial (μ - Finsupp.single (0 : Fin 2) k) (h.coeff μ)
    refine ⟨g', ?_, ?_⟩
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
      apply MvPolynomial.isHomogeneous_monomial
      have hμdeg := hdeg_of_mem μ hμ
      have hμ1 := hlt μ hμ
      have hμ0 : k ≤ μ 0 := by omega
      have hfin : (μ - Finsupp.single (0 : Fin 2) k).degree =
          (μ - Finsupp.single (0 : Fin 2) k) 0 + (μ - Finsupp.single (0 : Fin 2) k) 1 := by
        rw [Finsupp.degree_apply]
        have := Finset.sum_subset (Finset.subset_univ (μ - Finsupp.single (0 : Fin 2) k).support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        simpa [Fin.sum_univ_two] using this
      rw [hfin]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
    · rw [MvPolynomial.as_sum h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμdeg := hdeg_of_mem μ hμ
      have hμ1 := hlt μ hμ
      have hμ0 : k ≤ μ 0 := by omega
      have hXk : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ k =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k) (1 : K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp)]
      rw [hXk, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e => MvPolynomial.monomial e (h.coeff μ)) ?_
      ext i
      by_cases hi : i = 0
      · subst hi; simp; omega
      · simp [hi]
  · rintro ⟨g', hg'_hom, rfl⟩
    ext μ
    rw [coeff_pderiv1Iter]
    have h0 : (0 : MvPolynomial (Fin 2) K).coeff μ = 0 := by simp
    rw [h0]
    have hcoeff0 : ((MvPolynomial.X (0 : Fin 2)) ^ (d - (s - 1)) * g').coeff
        (μ + Finsupp.single (1 : Fin 2) s) = 0 := by
      let k : Nat := d - (s - 1)
      have hXk : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ k =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k) (1 : K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp)]
      by_contra hne
      have hmem := MvPolynomial.mem_support_iff.mpr hne
      have hdeg := hdeg_of_mem (μ + Finsupp.single (1 : Fin 2) s) hmem
      have h1ge : s ≤ (μ + Finsupp.single (1 : Fin 2) s) 1 := by simp
      have h0lt : μ 0 < k := by
        have h0lt' : (μ + Finsupp.single (1 : Fin 2) s) 0 < k := by omega
        simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h0lt'
      rw [MvPolynomial.as_sum g', Finset.mul_sum, MvPolynomial.coeff_sum] at hne
      apply hne
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [hXk, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hne_exp : Finsupp.single (0 : Fin 2) k + ν ≠ μ + Finsupp.single (1 : Fin 2) s := by
        intro heq
        have h0eq := congrArg (fun f => f 0) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0eq
        omega
      simp [hne_exp]
    rw [hcoeff0, zero_mul]

/-- Binary product-derivative factoring (`Lemma 9` Fact 2): differentiating `ℓ^a * h` `t ≤ a` times
with respect to `y_1` produces `ℓ^(a - t) * h'` for homogeneous `h'` of the same degree `e` as `h`. -/
theorem pderiv1Iter_linForm_pow_mul {K : Type} [Field K] (ℓ : Fin 2 → K) :
    ∀ (t a e : Nat) (h : MvPolynomial (Fin 2) K),
      t ≤ a → h.IsHomogeneous e →
      ∃ h' : MvPolynomial (Fin 2) K,
        h'.IsHomogeneous e ∧
        pderiv1Iter t ((linForm ℓ) ^ a * h) = (linForm ℓ) ^ (a - t) * h' := by
  intro t
  induction t with
  | zero =>
      intro a e h _ hh
      exact ⟨h, hh, by simp [pderiv1Iter]⟩
  | succ t' ih =>
      intro a e h hta hh
      have h1 : t' ≤ a := by omega
      obtain ⟨h₁, hh₁, heq₁⟩ := ih a e h h1 hh
      have hpos : 1 ≤ a - t' := by omega
      have hiter : pderiv1Iter (t' + 1) ((linForm ℓ) ^ a * h) =
          MvPolynomial.pderiv (1 : Fin 2) (pderiv1Iter t' ((linForm ℓ) ^ a * h)) := by
        simp [pderiv1Iter, Function.iterate_succ_apply']
      rw [hiter, heq₁, Derivation.leibniz, pderiv_linForm_pow]
      simp only [smul_eq_mul]
      have hexp : a - t' = (a - (t' + 1)) + 1 := by omega
      have hsub1 : a - t' - 1 = a - (t' + 1) := by omega
      rw [hsub1]
      let h' : MvPolynomial (Fin 2) K :=
        MvPolynomial.C (((a - t' : ℕ) : K) * ℓ 1) * h₁ + linForm ℓ * MvPolynomial.pderiv (1 : Fin 2) h₁
      refine ⟨h', ?_, ?_⟩
      · have hterm1 : (MvPolynomial.C (((a - t' : ℕ) : K) * ℓ 1) * h₁).IsHomogeneous e := by
          have hm := (MvPolynomial.isHomogeneous_C (Fin 2) (((a - t' : ℕ) : K) * ℓ 1)).mul hh₁
          rwa [zero_add] at hm
        have hterm2 : (linForm ℓ * MvPolynomial.pderiv (1 : Fin 2) h₁).IsHomogeneous e := by
          cases e with
          | zero =>
              have hconst : MvPolynomial.pderiv (1 : Fin 2) h₁ = 0 := by
                rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
                  MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hh₁
                rw [hh₁, MvPolynomial.pderiv_C]
              rw [hconst, mul_zero]
              exact MvPolynomial.isHomogeneous_zero _ _ _
          | succ e' =>
              have hm := (linForm_isHomogeneous ℓ).mul (hh₁.pderiv (i := (1 : Fin 2)))
              have hdeg : 1 + (e' + 1 - 1) = e' + 1 := by omega
              rwa [hdeg] at hm
        exact hterm1.add hterm2
      · dsimp only [h']
        rw [show (linForm ℓ) ^ (a - t') = (linForm ℓ) ^ (a - (t' + 1)) * linForm ℓ by
          rw [hexp, pow_succ]]
        ring

/-- Evaluation homomorphism `X 0 ↦ 0, X 1 ↦ Polynomial.X` detecting divisibility by `X 0` in `K[X_0, X_1]`. -/
noncomputable def evalX0Zero {K : Type} [CommSemiring K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)

/-- `X 0 ∣ p` in `MvPolynomial (Fin 2) K` if and only if `evalX0Zero p = 0`. -/
theorem X0_dvd_iff_evalX0Zero {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.X (0 : Fin 2) ∣ p ↔ evalX0Zero p = 0 := by
  classical
  constructor
  · rintro ⟨q, rfl⟩
    simp [evalX0Zero, map_mul]
  · intro h0
    have hcoeff0 : ∀ μ ∈ p.support, 1 ≤ μ 0 := by
      intro μ hμ
      by_contra hlt
      have hμ0 : μ 0 = 0 := by omega
      have hc := congrArg (fun q => q.coeff (μ 1)) h0
      rw [Polynomial.coeff_zero] at hc
      have heval : (evalX0Zero p).coeff (μ 1) = p.coeff μ := by
        rw [MvPolynomial.as_sum p, map_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single μ]
        · rw [MvPolynomial.monomial_eq, map_mul]
          simp only [evalX0Zero, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
          have hprod : MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial K) else Polynomial.X)
              (Finsupp.prod μ fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k) = Polynomial.X ^ μ 1 := by
            have hfin : (Finsupp.prod μ fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k) =
                (MvPolynomial.X (0 : Fin 2)) ^ μ 0 * (MvPolynomial.X (1 : Fin 2)) ^ μ 1 := by
              rw [Finsupp.prod]
              have hsub : (∏ i ∈ μ.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ μ i) =
                  ∏ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ μ i :=
                Finset.prod_subset (Finset.subset_univ μ.support)
                  (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
              simpa [Fin.prod_univ_two] using hsub
            rw [hfin, hμ0, pow_zero, one_mul, map_pow, MvPolynomial.aeval_X]
            simp
          rw [hprod]
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro ν _ hνμ
          rw [MvPolynomial.monomial_eq, map_mul]
          simp only [evalX0Zero, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
          have hfin : (Finsupp.prod ν fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ k) =
              (MvPolynomial.X (0 : Fin 2)) ^ ν 0 * (MvPolynomial.X (1 : Fin 2)) ^ ν 1 := by
            rw [Finsupp.prod]
            have hsub : (∏ i ∈ ν.support, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ ν i) =
                ∏ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ ν i :=
              Finset.prod_subset (Finset.subset_univ ν.support)
                (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
            simpa [Fin.prod_univ_two] using hsub
          rw [hfin, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          by_cases hν0 : ν 0 = 0
          · have hν1ne : ν 1 ≠ μ 1 := by
              intro heq
              apply hνμ
              ext i
              fin_cases i
              · exact hν0.trans hμ0.symm
              · exact heq
            rw [hν0, pow_zero, one_mul]
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hν1ne.symm]
          · rw [zero_pow hν0, zero_mul, mul_zero, Polynomial.coeff_zero]
        · intro hnot; exact absurd hμ hnot
      rw [heval] at hc
      exact (MvPolynomial.mem_support_iff.mp hμ) hc
    refine ⟨∑ μ ∈ p.support, MvPolynomial.monomial (μ - Finsupp.single (0 : Fin 2) 1) (p.coeff μ), ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have h1 := hcoeff0 μ hμ
    have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : K) := by
      rw [MvPolynomial.X]
    rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (p.coeff μ)) ?_
    ext i
    by_cases hi : i = 0
    · subst hi; simp; omega
    · simp [hi]

/-- If `ℓ 1 ≠ 0` in `K^2`, then `(X 0)^s ∣ (linForm ℓ)^a * g` implies `(X 0)^s ∣ g`. -/
theorem X0_pow_dvd_of_dvd_linForm_pow_mul {K : Type} [Field K] {ℓ : Fin 2 → K} (hℓ1 : ℓ 1 ≠ 0) :
    ∀ (s a : Nat) (g : MvPolynomial (Fin 2) K),
      (MvPolynomial.X (0 : Fin 2)) ^ s ∣ (linForm ℓ) ^ a * g →
      (MvPolynomial.X (0 : Fin 2)) ^ s ∣ g := by
  intro s
  induction s with
  | zero => intro _ _ _; simp
  | succ s' ih =>
      intro a g hdvd
      have hd1 : MvPolynomial.X (0 : Fin 2) ∣ (linForm ℓ) ^ a * g :=
        dvd_trans ⟨(MvPolynomial.X (0 : Fin 2)) ^ s', by rw [pow_succ']⟩ hdvd
      have heval : evalX0Zero ((linForm ℓ) ^ a * g) = 0 := (X0_dvd_iff_evalX0Zero _).mp hd1
      rw [map_mul, map_pow] at heval
      have hlin_eval : evalX0Zero (linForm ℓ) = Polynomial.C (ℓ 1) * Polynomial.X := by
        simp [linForm, Fin.sum_univ_two, evalX0Zero]
      have hlin_ne : (evalX0Zero (linForm ℓ)) ^ a ≠ 0 := by
        rw [hlin_eval]
        exact pow_ne_zero a (mul_ne_zero (Polynomial.C_ne_zero.mpr hℓ1) Polynomial.X_ne_zero)
      have hg_eval : evalX0Zero g = 0 := (mul_eq_zero.mp heval).resolve_left hlin_ne
      obtain ⟨g₁, hg₁⟩ := (X0_dvd_iff_evalX0Zero g).mpr hg_eval
      rw [hg₁] at hdvd ⊢
      have hdvd' : (MvPolynomial.X (0 : Fin 2)) ^ s' ∣ (linForm ℓ) ^ a * g₁ := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hXne : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero _
        apply mul_left_cancel₀ hXne
        calc MvPolynomial.X (0 : Fin 2) * ((linForm ℓ) ^ a * g₁)
            = (linForm ℓ) ^ a * (MvPolynomial.X (0 : Fin 2) * g₁) := by ring
          _ = (MvPolynomial.X (0 : Fin 2)) ^ (s' + 1) * q := hq
          _ = MvPolynomial.X (0 : Fin 2) * ((MvPolynomial.X (0 : Fin 2)) ^ s' * q) := by
                rw [pow_succ']; ring
      obtain ⟨q₁, hq₁⟩ := ih a g₁ hdvd'
      exact ⟨q₁, by rw [hq₁, pow_succ']; ring⟩

/-- Any nonzero homogeneous polynomial `g` of degree `e` divisible by `(X 0)^s` satisfies `s ≤ e`. -/
theorem le_deg_of_X0_pow_dvd {K : Type} [Field K] {s e : Nat} {g : MvPolynomial (Fin 2) K}
    (hg : g ≠ 0) (hhom : g.IsHomogeneous e) (hdvd : (MvPolynomial.X (0 : Fin 2)) ^ s ∣ g) :
    s ≤ e := by
  classical
  rcases hdvd with ⟨q, rfl⟩
  have hne : (MvPolynomial.X (0 : Fin 2) ^ s * q).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hg
  obtain ⟨μ, hμ⟩ := hne
  have hdeg : μ.degree = e := by
    have hw := hhom (MvPolynomial.mem_support_iff.mp hμ)
    have hsum : Finsupp.weight (1 : Fin 2 → Nat) μ = μ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin 2 → ℕ) μ = ∑ i ∈ μ.support, μ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hsum.symm.trans hw
  have hμ0 : s ≤ μ 0 := by
    by_contra hlt
    have hXs : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ s =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) s) (1 : K) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp)]
    have hc0 : (MvPolynomial.X (0 : Fin 2) ^ s * q).coeff μ = 0 := by
      rw [MvPolynomial.as_sum q, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [hXs, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hne_exp : Finsupp.single (0 : Fin 2) s + ν ≠ μ := by
        intro heq
        have h0eq := congrArg (fun f => f 0) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0eq
        omega
      simp [hne_exp]
    exact (MvPolynomial.mem_support_iff.mp hμ) hc0
  have hle : μ 0 ≤ μ.degree := by
    rw [Finsupp.degree_apply]
    have hfin : (∑ i ∈ μ.support, μ i) = ∑ i : Fin 2, μ i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    rw [hfin, Fin.sum_univ_two]
    omega
  omega

/-- **DGIJL Lemma 9 — Binary Case (`dgijl_lemma9_binary`, explicitly handling all `m ≥ 2`):**
Over `[Field K] [CharZero K]`, if `ℓ_1, ..., ℓ_m ∈ K^2 \ {0}` are pairwise non-proportional,
`1 ≤ r_k`, `∑ r_k ≤ d + 1`, and `g_k ∈ K[y_0, y_1]_{r_k - 1}` satisfy
`∑ k, (linForm (ℓ k))^(d - (r k - 1)) * g k = 0`, then every `g k = 0`. -/
theorem dgijl_lemma9_binary {K : Type} [Field K] [CharZero K] :
    ∀ (m d : Nat) (r : Fin m → Nat) (ℓ : Fin m → Fin 2 → K) (g : Fin m → MvPolynomial (Fin 2) K),
      (∀ k, 1 ≤ r k) →
      (∑ k : Fin m, r k ≤ d + 1) →
      (∀ k, ℓ k ≠ 0) →
      (∀ i j, i ≠ j → ¬ LinearProportional (ℓ i) (ℓ j)) →
      (∀ k, (g k).IsHomogeneous (r k - 1)) →
      (∑ k : Fin m, (linForm (ℓ k)) ^ (d - (r k - 1)) * g k = 0) →
      ∀ k : Fin m, g k = 0 := by
  classical
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ k; exact Fin.elim0 k
  | succ m' ih =>
      intro d r ℓ g hr_pos hr_sum hℓ_ne hnonprop hg_hom hsum
      by_cases hm0 : m' = 0
      · subst hm0
        intro k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        rw [Fin.sum_univ_one] at hsum
        have hpow : (linForm (ℓ 0)) ^ (d - (r 0 - 1)) ≠ 0 :=
          pow_ne_zero _ (linForm_ne_zero_iff.mpr (hℓ_ne 0))
        exact (mul_eq_zero.mp hsum).resolve_left hpow
      · -- Case `m = m' + 1 ≥ 2`: reduce `ℓ 0` to `X 0` via an explicit invertible `GL_2(K)` map!
        have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero hm0
        -- Construct invertible `2 × 2` linear change mapping `linForm (ℓ 0)` to `X 0`.
        have hex_gl2 : ∃ (A B : Fin 2 → Fin 2 → K),
            (∀ f : MvPolynomial (Fin 2) K, linSubst A (linSubst B f) = f) ∧
            (∀ f : MvPolynomial (Fin 2) K, linSubst B (linSubst A f) = f) ∧
            linSubst B (linForm (ℓ 0)) = MvPolynomial.X (0 : Fin 2) := by
          by_cases h00 : ℓ 0 0 ≠ 0
          · obtain ⟨A, hA⟩ := coordPivotEquiv_eq_linSubst (ℓ 0) 0 h00
            obtain ⟨B, hB⟩ := coordPivotEquiv_symm_eq_linSubst (ℓ 0) 0 h00
            refine ⟨A, B, fun f => ?_, fun f => ?_, ?_⟩
            · rw [← hA, ← hB, AlgEquiv.apply_symm_apply]
            · rw [← hB, ← hA, AlgEquiv.symm_apply_apply]
            · rw [← hB, coordPivotEquiv_symm_linForm]
          · have h01 : ℓ 0 1 ≠ 0 := by
              intro h1
              apply hℓ_ne 0
              funext i
              fin_cases i
              · exact not_not.mp h00
              · exact h1
            -- Swap `(X 0, X 1)` after pivoting `ℓ 0` to `X 1`!
            obtain ⟨A₁, hA₁⟩ := coordPivotEquiv_eq_linSubst (ℓ 0) 1 h01
            obtain ⟨B₁, hB₁⟩ := coordPivotEquiv_symm_eq_linSubst (ℓ 0) 1 h01
            let S : Fin 2 → Fin 2 → K := fun i j => if i ≠ j then 1 else 0
            have hSS : ∀ f : MvPolynomial (Fin 2) K, linSubst S (linSubst S f) = f := by
              intro f
              rw [linSubst_comp]
              have h1 : (fun i t => ∑ j : Fin 2, S i j * S j t) =
                  (1 : Matrix (Fin 2) (Fin 2) K) := by
                funext i t; fin_cases i <;> fin_cases t <;> simp [S, Fin.sum_univ_two]
              rw [h1]; exact linSubst_one f
            let A : Fin 2 → Fin 2 → K := fun i t => ∑ j : Fin 2, S i j * A₁ j t
            let B : Fin 2 → Fin 2 → K := fun i t => ∑ j : Fin 2, B₁ i j * S j t
            refine ⟨A, B, fun f => ?_, fun f => ?_, ?_⟩
            · rw [← linSubst_comp B₁ S, ← linSubst_comp S A₁, hSS, ← hA₁, ← hB₁,
                AlgEquiv.apply_symm_apply]
            · rw [← linSubst_comp S A₁, ← linSubst_comp B₁ S, ← hA₁, ← hB₁,
                AlgEquiv.symm_apply_apply, hSS]
            · rw [← linSubst_comp B₁ S, ← hB₁, coordPivotEquiv_symm_linForm]
              simp [linSubst, linForm, S, Fin.sum_univ_two]
        obtain ⟨A, B, hAB, hBA, hB0⟩ := hex_gl2
        -- Transformed linear forms `ℓ' k` and cofactors `g' k := linSubst B (g k)`.
        let ℓ' : Fin (m' + 1) → Fin 2 → K := fun k j => ∑ i : Fin 2, ℓ k i * B i j
        let g' : Fin (m' + 1) → MvPolynomial (Fin 2) K := fun k => linSubst B (g k)
        have hℓ'_lin : ∀ k, linForm (ℓ' k) = linSubst B (linForm (ℓ k)) := fun k =>
          (linSubst_linForm B (ℓ k)).symm
        have hℓ'0 : linForm (ℓ' 0) = MvPolynomial.X (0 : Fin 2) := by
          rw [hℓ'_lin, hB0]
        have hℓ'_ne : ∀ k, ℓ' k ≠ 0 := by
          intro k h0
          have hlin0 : linSubst B (linForm (ℓ k)) = 0 := by rw [← hℓ'_lin, h0, linForm_zero]
          have horig : linForm (ℓ k) = 0 := by rw [← hAB (linForm (ℓ k)), hlin0, map_zero]
          exact hℓ_ne k (linForm_eq_zero_iff.mp horig)
        have hℓ'_nonprop : ∀ i j, i ≠ j → ¬ LinearProportional (ℓ' i) (ℓ' j) := by
          intro i j hij hprop
          obtain ⟨c, hc, heq⟩ := linearProportional_iff_linForm.mp hprop
          rw [hℓ'_lin, hℓ'_lin] at heq
          apply hnonprop i j hij
          rw [linearProportional_iff_linForm]
          refine ⟨c, hc, ?_⟩
          have hback := congrArg (linSubst A) heq
          rw [hAB, map_mul, show linSubst A (MvPolynomial.C c) = MvPolynomial.C c by simp [linSubst],
            hAB] at hback
          exact hback
        have hg'_hom : ∀ k, (g' k).IsHomogeneous (r k - 1) := fun k =>
          linSubst_isHomogeneous B (hg_hom k)
        have hsum' : ∑ k : Fin (m' + 1), (linForm (ℓ' k)) ^ (d - (r k - 1)) * g' k = 0 := by
          have hBsum := congrArg (linSubst B) hsum
          rw [map_sum, map_zero] at hBsum
          refine (Eq.trans ?_ hBsum)
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, hℓ'_lin]
        -- Differentiate `r 0` times with respect to `y_1` (`pderiv1Iter (r 0)`).
        have hr0_le_d : r 0 - 1 ≤ d := by
          have hle : r 0 ≤ ∑ k : Fin (m' + 1), r k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          omega
        have h0kill : pderiv1Iter (r 0) ((linForm (ℓ' 0)) ^ (d - (r 0 - 1)) * g' 0) = 0 := by
          rw [hℓ'0]
          have hhom0 : ((MvPolynomial.X (0 : Fin 2)) ^ (d - (r 0 - 1)) * g' 0).IsHomogeneous d := by
            have hm := ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (d - (r 0 - 1))).mul (hg'_hom 0)
            have h1 : (d - (r 0 - 1)) + (r 0 - 1) = d := by omega
            have hm' : ((MvPolynomial.X (0 : Fin 2)) ^ (d - (r 0 - 1)) * g' 0).IsHomogeneous
                ((d - (r 0 - 1)) + (r 0 - 1)) := by simpa using hm
            rwa [h1] at hm'
          exact (pderiv1Iter_eq_zero_iff (hr_pos 0) hr0_le_d hhom0).mpr ⟨g' 0, hg'_hom 0, rfl⟩
        -- For every `j : Fin m'`, `r 0 ≤ d - (r j.succ - 1)`.
        have hsum_succ : ∑ j : Fin m', r j.succ + r 0 = ∑ k : Fin (m' + 1), r k := by
          rw [Fin.sum_univ_succ, add_comm]
        have hsum_tail_le : ∑ j : Fin m', r j.succ ≤ (d - r 0) + 1 := by
          have hr_tail_pos : 1 ≤ ∑ j : Fin m', r j.succ := by
            have h0j : r (⟨0, hm'_pos⟩ : Fin m').succ ≤ ∑ j : Fin m', r j.succ :=
              Finset.single_le_sum (f := fun j : Fin m' => r j.succ) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ (⟨0, hm'_pos⟩ : Fin m'))
            have := hr_pos (⟨0, hm'_pos⟩ : Fin m').succ
            omega
          omega
        have htail_deriv : ∀ j : Fin m',
            ∃ h_j : MvPolynomial (Fin 2) K,
              h_j.IsHomogeneous (r j.succ - 1) ∧
              pderiv1Iter (r 0) ((linForm (ℓ' j.succ)) ^ (d - (r j.succ - 1)) * g' j.succ) =
                (linForm (ℓ' j.succ)) ^ ((d - r 0) - (r j.succ - 1)) * h_j := by
          intro j
          have hrj_le : r j.succ ≤ ∑ t : Fin m', r t.succ :=
            Finset.single_le_sum (f := fun t : Fin m' => r t.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hle_a : r 0 ≤ d - (r j.succ - 1) := by
            have := hr_pos j.succ
            omega
          obtain ⟨h_j, hh_j, heq_j⟩ := pderiv1Iter_linForm_pow_mul (ℓ' j.succ) (r 0)
            (d - (r j.succ - 1)) (r j.succ - 1) (g' j.succ) hle_a (hg'_hom j.succ)
          have hsub : d - (r j.succ - 1) - r 0 = (d - r 0) - (r j.succ - 1) := by omega
          rw [hsub] at heq_j
          exact ⟨h_j, hh_j, heq_j⟩
        choose htail htail_hom htail_eq using htail_deriv
        have htail_sum : ∑ j : Fin m',
            (linForm (ℓ' j.succ)) ^ ((d - r 0) - (r j.succ - 1)) * htail j = 0 := by
          have hd0 := congrArg (pderiv1Iter (r 0)) hsum'
          have hz : pderiv1Iter (r 0) (0 : MvPolynomial (Fin 2) K) = 0 := by
            induction r 0 with
            | zero => rfl
            | succ t iht => simp only [pderiv1Iter, Function.iterate_succ_apply'] at iht ⊢; rw [iht, map_zero]
          rw [hz, pderiv1Iter_sum, Fin.sum_univ_succ, h0kill, zero_add] at hd0
          refine (Eq.trans ?_ hd0)
          exact Finset.sum_congr rfl fun j _ => (htail_eq j).symm
        -- Apply IH to the `m'` tail terms!
        have htail_zero : ∀ j : Fin m', htail j = 0 :=
          ih (d - r 0) (fun j => r j.succ) (fun j => ℓ' j.succ) htail
            (fun j => hr_pos j.succ) hsum_tail_le (fun j => hℓ'_ne j.succ)
            (fun i j hij => hℓ'_nonprop i.succ j.succ (Fin.succ_injective _ |>.ne hij))
            htail_hom htail_sum
        -- Therefore `pderiv1Iter (r 0)` kills each tail term, so `(X 0)^(d - (r 0 - 1))` divides `g' j.succ`!
        have hg'_tail_zero : ∀ j : Fin m', g' j.succ = 0 := by
          intro j
          have hkill_j : pderiv1Iter (r 0)
              ((linForm (ℓ' j.succ)) ^ (d - (r j.succ - 1)) * g' j.succ) = 0 := by
            rw [htail_eq j, htail_zero j, mul_zero]
          have hhom_j : ((linForm (ℓ' j.succ)) ^ (d - (r j.succ - 1)) * g' j.succ).IsHomogeneous d := by
            have hrj_le : r j.succ ≤ ∑ t : Fin m', r t.succ :=
              Finset.single_le_sum (f := fun t : Fin m' => r t.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            have := hr_pos j.succ
            have hdeg : (d - (r j.succ - 1)) + (r j.succ - 1) = d := by omega
            have hm := ((linForm_isHomogeneous (ℓ' j.succ)).pow (d - (r j.succ - 1))).mul (hg'_hom j.succ)
            have hm' : ((linForm (ℓ' j.succ)) ^ (d - (r j.succ - 1)) * g' j.succ).IsHomogeneous
                ((d - (r j.succ - 1)) + (r j.succ - 1)) := by simpa using hm
            rwa [hdeg] at hm'
          obtain ⟨q_j, _, hq_j⟩ := (pderiv1Iter_eq_zero_iff (hr_pos 0) hr0_le_d hhom_j).mp hkill_j
          have hℓ'1_ne : ℓ' j.succ 1 ≠ 0 := by
            intro h1
            apply hℓ'_nonprop j.succ 0 (Fin.succ_ne_zero j)
            have hℓ'0_vec : ℓ' 0 = Pi.single (0 : Fin 2) (1 : K) := by
              apply linForm_injective
              rw [hℓ'0, linForm_single_one]
            have hℓ'j0_ne : ℓ' j.succ 0 ≠ 0 := by
              intro h0
              apply hℓ'_ne j.succ
              funext t; fin_cases t <;> assumption
            refine ⟨ℓ' j.succ 0, hℓ'j0_ne, ?_⟩
            funext t
            fin_cases t
            · simp [hℓ'0_vec]
            · simp [hℓ'0_vec, h1]
          have hdvd_g : (MvPolynomial.X (0 : Fin 2)) ^ (d - (r 0 - 1)) ∣ g' j.succ :=
            X0_pow_dvd_of_dvd_linForm_pow_mul hℓ'1_ne (d - (r 0 - 1)) (d - (r j.succ - 1)) (g' j.succ)
              ⟨q_j, hq_j⟩
          by_contra hgne
          have hle := le_deg_of_X0_pow_dvd hgne (hg'_hom j.succ) hdvd_g
          have hrj_le : r j.succ ≤ ∑ t : Fin m', r t.succ :=
            Finset.single_le_sum (f := fun t : Fin m' => r t.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have := hr_pos 0
          have := hr_pos j.succ
          omega
        -- Plugging back into `hsum'` gives `g' 0 = 0`, hence all `g k = 0`!
        have hg'0_zero : g' 0 = 0 := by
          rw [Fin.sum_univ_succ] at hsum'
          have hrest : ∑ j : Fin m', (linForm (ℓ' j.succ)) ^ (d - (r j.succ - 1)) * g' j.succ = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hg'_tail_zero j, mul_zero]
          rw [hrest, add_zero] at hsum'
          have hpow : (linForm (ℓ' 0)) ^ (d - (r 0 - 1)) ≠ 0 :=
            pow_ne_zero _ (linForm_ne_zero_iff.mpr (hℓ'_ne 0))
          exact (mul_eq_zero.mp hsum').resolve_left hpow
        intro k
        have hg'k : g' k = 0 := Fin.cases hg'0_zero hg'_tail_zero k
        rw [← hAB (g k), show linSubst B (g k) = g' k from rfl, hg'k, map_zero]

/-- Over an infinite field (in particular `[CharZero K]`), every nonzero multivariate polynomial
evaluates to a nonzero value at some point `a : Fin n → K`. -/
theorem exists_eval_ne_zero_of_ne_zero {K : Type} [Field K] [CharZero K] {n : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) :
    ∃ a : Fin n → K, MvPolynomial.eval a p ≠ 0 := by
  by_contra hall
  apply hp
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  by_contra hne
  exact hall ⟨a, hne⟩

/-- **DGIJL Lemma 9 — General Multivariate Case (`dgijl_lemma9_gad_linear_indep`):**
Over any `[Field K] [CharZero K]` and any number of variables `n`, if `ℓ_1, ..., ℓ_m ∈ K^n \ {0}`
are pairwise non-proportional, `1 ≤ r_k`, `∑ r_k ≤ d + 1`, and homogeneous `g_k ∈ K[x]_{r_k - 1}`
satisfy `∑ k, (linForm (ℓ k))^(d - (r k - 1)) * g k = 0`, then `∀ k, g k = 0`. -/
theorem dgijl_lemma9_gad_linear_indep {K : Type} [Field K] [CharZero K]
    {n m d : Nat} {r : Fin m → Nat} {ℓ : Fin m → Fin n → K} {g : Fin m → MvPolynomial (Fin n) K}
    (hr_pos : ∀ k, 1 ≤ r k)
    (hr_sum : ∑ k : Fin m, r k ≤ d + 1)
    (hℓ_ne : ∀ k, ℓ k ≠ 0)
    (hnonprop : ∀ i j, i ≠ j → ¬ LinearProportional (ℓ i) (ℓ j))
    (hg_hom : ∀ k, (g k).IsHomogeneous (r k - 1))
    (hsum : ∑ k : Fin m, (linForm (ℓ k)) ^ (d - (r k - 1)) * g k = 0) :
    ∀ k : Fin m, g k = 0 := by
  classical
  intro k₀
  by_contra hgk0
  -- Step 1: pick `a : Fin n → K` where `g k₀` and every `linForm (ℓ k)` are simultaneously nonzero.
  let P : MvPolynomial (Fin n) K := g k₀ * ∏ k : Fin m, linForm (ℓ k)
  have hP_ne : P ≠ 0 := by
    apply mul_ne_zero hgk0
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact linForm_ne_zero_iff.mpr (hℓ_ne k)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hP_ne
  rw [map_mul, map_prod] at ha
  have hag : MvPolynomial.eval a (g k₀) ≠ 0 := left_ne_zero_of_mul ha
  have haℓ : ∀ k : Fin m, MvPolynomial.eval a (linForm (ℓ k)) ≠ 0 := fun k =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) k (Finset.mem_univ k)
  -- Step 2: pick `b : Fin n → K` so all 2×2 determinants `(ℓ_i · a)(ℓ_j · b) - (ℓ_j · a)(ℓ_i · b)` are nonzero.
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let Q : MvPolynomial (Fin n) K :=
    ∏ p ∈ pairs,
      (MvPolynomial.C (MvPolynomial.eval a (linForm (ℓ p.1))) * linForm (ℓ p.2) -
       MvPolynomial.C (MvPolynomial.eval a (linForm (ℓ p.2))) * linForm (ℓ p.1))
  have hQ_ne : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    intro hdiff0
    have heq := sub_eq_zero.mp hdiff0
    apply hnonprop p.2 p.1 hpne.symm
    rw [linearProportional_iff_linForm]
    refine ⟨MvPolynomial.eval a (linForm (ℓ p.2)) * (MvPolynomial.eval a (linForm (ℓ p.1)))⁻¹,
      mul_ne_zero (haℓ p.2) (inv_ne_zero (haℓ p.1)), ?_⟩
    have hmul := congrArg (fun x => MvPolynomial.C (MvPolynomial.eval a (linForm (ℓ p.1)))⁻¹ * x) heq
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (haℓ p.1), map_one, one_mul] at hmul
    rw [mul_comm (MvPolynomial.eval a (linForm (ℓ p.2)))]
    exact hmul
  obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_ne_zero hQ_ne
  rw [map_prod] at hb
  have hdet_ne : ∀ i j : Fin m, i ≠ j →
      MvPolynomial.eval a (linForm (ℓ i)) * MvPolynomial.eval b (linForm (ℓ j)) -
        MvPolynomial.eval a (linForm (ℓ j)) * MvPolynomial.eval b (linForm (ℓ i)) ≠ 0 := by
    intro i j hij
    have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have h := (Finset.prod_ne_zero_iff.mp hb) (i, j) hmem
    simpa [map_sub, map_mul] using h
  -- Step 3: pull back via `A : (y_0, y_1) ↦ y_0 • a + y_1 • b` and apply `dgijl_lemma9_binary`.
  let A : Fin n → Fin 2 → K := fun i t => if t = 0 then a i else b i
  let ℓ2 : Fin m → Fin 2 → K := fun k t => ∑ i : Fin n, ℓ k i * A i t
  let g2 : Fin m → MvPolynomial (Fin 2) K := fun k => linSubst A (g k)
  have hℓ2_0 : ∀ k, ℓ2 k 0 = MvPolynomial.eval a (linForm (ℓ k)) := by
    intro k; simp [ℓ2, A, eval_linForm]
  have hℓ2_1 : ∀ k, ℓ2 k 1 = MvPolynomial.eval b (linForm (ℓ k)) := by
    intro k; simp [ℓ2, A, eval_linForm]
  have hℓ2_ne : ∀ k, ℓ2 k ≠ 0 := by
    intro k h0
    have := congrFun h0 0
    rw [hℓ2_0] at this
    exact haℓ k this
  have hℓ2_nonprop : ∀ i j, i ≠ j → ¬ LinearProportional (ℓ2 i) (ℓ2 j) := by
    rintro i j hij ⟨c, _, heq⟩
    have h0 : ℓ2 i 0 = c * ℓ2 j 0 := congrFun heq 0
    have h1 : ℓ2 i 1 = c * ℓ2 j 1 := congrFun heq 1
    apply hdet_ne i j hij
    rw [← hℓ2_0, ← hℓ2_1, ← hℓ2_0, ← hℓ2_1, h0, h1]
    ring
  have hsum2 : ∑ k : Fin m, (linForm (ℓ2 k)) ^ (d - (r k - 1)) * g2 k = 0 := by
    have hA := congrArg (linSubst A) hsum
    rw [map_sum, map_zero] at hA
    refine (Eq.trans ?_ hA)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, linSubst_linForm]
  have hg2_zero := dgijl_lemma9_binary m d r ℓ2 g2 hr_pos hr_sum hℓ2_ne hℓ2_nonprop
    (fun k => linSubst_isHomogeneous A (hg_hom k)) hsum2 k₀
  -- Evaluate `g2 k₀ = 0` at `![1, 0]` to contradict `eval a (g k₀) ≠ 0`!
  have hev := congrArg (MvPolynomial.eval (fun t : Fin 2 => if t = 0 then (1 : K) else 0)) hg2_zero
  rw [map_zero] at hev
  dsimp only [g2] at hev
  rw [eval_linSubst] at hev
  have hvec : (fun i : Fin n => ∑ j : Fin 2, A i j * (if j = 0 then (1 : K) else 0)) = a := by
    funext i
    simp [A]
  rw [hvec] at hev
  exact hag hev

/-! ## Section 2: High-Degree Local Border Splitting (`Lemma 10`) -/

/-- Minimum `ε`-order of a nonzero polynomial `S ∈ K((ε))[x]`, and rescaling `ε^{-q} * S` has
a nonzero homogeneous Laurent limit `f_I ≠ 0`. -/
theorem rescale_nonzero_laurent_poly {K : Type} [Field K] {n d : Nat}
    {S : MvPolynomial (Fin n) (LaurentSeries K)} (hS : S ≠ 0) (hShom : S.IsHomogeneous d) :
    ∃ (q : ℤ) (f : MvPolynomial (Fin n) K),
      f ≠ 0 ∧ f.IsHomogeneous d ∧
      (∀ μ : Fin n →₀ Nat, ∀ m : ℤ, m < q → (S.coeff μ).coeff m = 0) ∧
      (∀ μ : Fin n →₀ Nat, (S.coeff μ).coeff q = f.coeff μ) ∧
      HasLaurentLimit (MvPolynomial.C (HahnSeries.single (-q) (1 : K)) * S) f := by
  classical
  have hSne : S.support.Nonempty := MvPolynomial.support_nonempty.mpr hS
  let q : ℤ := S.support.inf' hSne (fun μ => (S.coeff μ).order)
  have hle_q : ∀ μ ∈ S.support, q ≤ (S.coeff μ).order := fun μ hμ =>
    Finset.inf'_le (f := fun ν => (S.coeff ν).order) hμ
  obtain ⟨μ₀, hμ₀S, hμ₀q⟩ := Finset.exists_mem_eq_inf' hSne (fun μ => (S.coeff μ).order)
  let f : MvPolynomial (Fin n) K :=
    ∑ μ ∈ S.support, MvPolynomial.monomial μ ((S.coeff μ).coeff q)
  have hf_coeff : ∀ μ, f.coeff μ = (S.coeff μ).coeff q := by
    intro μ
    dsimp only [f]
    rw [MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ S.support
    · rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hνμ; simp [MvPolynomial.coeff_monomial, hνμ]
      · intro hnot; exact absurd hμ hnot
    · rw [Finset.sum_eq_zero]
      · have h0 : S.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
        rw [h0]; simp
      · intro ν hν
        have hνμ : ν ≠ μ := fun h => hμ (h ▸ hν)
        simp [MvPolynomial.coeff_monomial, hνμ]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p => p.coeff μ₀) h0
    rw [hf_coeff μ₀] at hc
    have h0' : (S.coeff μ₀).coeff q = 0 := by simp at hc; exact hc
    rw [show q = (S.coeff μ₀).order from hμ₀q] at h0'
    have hne : S.coeff μ₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ₀S
    exact HahnSeries.coeff_order_eq_zero.not.mpr hne h0'
  have hf_hom : f.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    apply MvPolynomial.isHomogeneous_monomial
    have hw := hShom (MvPolynomial.mem_support_iff.mp hμ)
    have hsum : Finsupp.weight (1 : Fin n → Nat) μ = μ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) μ = ∑ i ∈ μ.support, μ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hsum.symm.trans hw
  have hlt_zero : ∀ μ : Fin n →₀ Nat, ∀ m : ℤ, m < q → (S.coeff μ).coeff m = 0 := by
    intro μ m hm
    by_cases hμ : μ ∈ S.support
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm (hle_q μ hμ))
    · have h0 : S.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [h0]; simp
  refine ⟨q, f, hf_ne, hf_hom, hlt_zero, fun μ => (hf_coeff μ).symm, ?_⟩
  intro μ
  rw [MvPolynomial.coeff_C_mul]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_single_mul, one_mul]
    have hlt : m - -q < q := by linarith
    exact hlt_zero μ (m - -q) hlt
  · rw [HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg, hf_coeff]

/-- **DGIJL Lemma 10 — General `≤ r` Form (`dgijl_lemma10_gad_split_of_le`):**
Over `[Field K] [CharZero K]`, if a homogeneous degree-`d` polynomial `f` has a weighted
`r`-summand Laurent-series border decomposition (`1 ≤ r`, `r - 1 ≤ d`), then `f` has a
Generalized Additive Decomposition `G` with `∑ k, G.r k ≤ r` such that every component
`f_k = (linForm (G.ℓ k))^(d - (G.r k - 1)) * G.g k` is nonzero and has a **local** weighted border
decomposition of `G.r k` summands based at `[G.ℓ k]`. -/
theorem dgijl_lemma10_gad_split_of_le {K : Type} [Field K] [CharZero K]
    {n d r : Nat} (hr : 1 ≤ r) (hd : r - 1 ≤ d)
    {f : MvPolynomial (Fin n) K} (_hf : f.IsHomogeneous d)
    (D : WeightedBorderDecomp K n d f r) :
    ∃ G : GeneralizedAdditiveDecomp K n d f,
      (∑ k : Fin G.m, G.r k) ≤ r ∧
      (∀ k : Fin G.m, (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k ≠ 0) ∧
      (∀ k : Fin G.m, ∃ Dk : WeightedBorderDecomp K n d
          ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k) (G.r k),
        IsLocalBorderDecomp Dk (G.ℓ k)) := by
  classical
  -- Partition `Fin r` into projective-limit equivalence classes.
  let cls : Fin r → Finset (Fin r) := fun k =>
    Finset.univ.filter (fun i => LinearProportional (limitVec (D.ℓ i)) (limitVec (D.ℓ k)))
  let classes : Finset (Finset (Fin r)) := Finset.univ.image cls
  have hmem_cls : ∀ k : Fin r, k ∈ cls k := fun k =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, linearProportional_refl _⟩
  have hcls_eq_of_mem : ∀ {k i : Fin r}, i ∈ cls k → cls i = cls k := by
    intro k i hi
    have hprop : LinearProportional (limitVec (D.ℓ i)) (limitVec (D.ℓ k)) :=
      (Finset.mem_filter.mp hi).2
    ext j
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => linearProportional_trans h hprop,
      fun h => linearProportional_trans h (linearProportional_symm hprop)⟩
  have hdisj : (classes : Set (Finset (Fin r))).PairwiseDisjoint id := by
    intro I hI J hJ hIJ
    rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hJ with ⟨b, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    apply hIJ
    rw [← hcls_eq_of_mem hxa, hcls_eq_of_mem hxb]
  have hbiUnion : classes.biUnion id = Finset.univ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, id_eq, iff_true]
    exact ⟨cls k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hmem_cls k⟩
  have hcard_sum : ∑ I ∈ classes, I.card = r := by
    have h1 := Finset.card_biUnion (s := classes) (t := id) (fun I hI J hJ hIJ => hdisj hI hJ hIJ)
    rw [hbiUnion, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hnonempty : ∀ I ∈ classes, I.Nonempty := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
    exact ⟨a, hmem_cls a⟩
  -- Define each class sum `S I`.
  let term : Fin r → MvPolynomial (Fin n) (LaurentSeries K) := fun i =>
    MvPolynomial.C (D.c i) * (psLinForm (D.ℓ i)) ^ d
  let S : Finset (Fin r) → MvPolynomial (Fin n) (LaurentSeries K) := fun I => ∑ i ∈ I, term i
  have hF_split : ∑ i : Fin r, term i = ∑ I ∈ classes, S I := by
    conv_lhs => rw [← hbiUnion]
    rw [Finset.sum_biUnion (fun I hI J hJ hIJ => hdisj hI hJ hIJ)]
    rfl
  have hS_hom : ∀ I : Finset (Fin r), (S I).IsHomogeneous d := by
    intro I
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    have hm := (MvPolynomial.isHomogeneous_C (Fin n) (D.c i)).mul
      ((linForm_isHomogeneous (fun j => HahnSeries.ofPowerSeries ℤ K (D.ℓ i j))).pow d)
    simpa [term, psLinForm] using hm
  -- Extract canonical rescaled data `(q I, f_I)` for every nonzero class `S I ≠ 0`.
  let nzClasses : Finset (Finset (Fin r)) := classes.filter (fun I => S I ≠ 0)
  have hres : ∀ I : Finset (Fin r), S I ≠ 0 →
      ∃ (q : ℤ) (fI : MvPolynomial (Fin n) K),
        fI ≠ 0 ∧ fI.IsHomogeneous d ∧
        (∀ μ, ∀ m : ℤ, m < q → (S I |>.coeff μ).coeff m = 0) ∧
        (∀ μ, (S I |>.coeff μ).coeff q = fI.coeff μ) ∧
        HasLaurentLimit (MvPolynomial.C (HahnSeries.single (-q) (1 : K)) * S I) fI :=
    fun I hne => rescale_nonzero_laurent_poly hne (hS_hom I)
  let qOf : (I : Finset (Fin r)) → S I ≠ 0 → ℤ := fun I h => (hres I h).choose
  let fOf : (I : Finset (Fin r)) → S I ≠ 0 → MvPolynomial (Fin n) K :=
    fun I h => (hres I h).choose_spec.choose
  have hspec : ∀ I (h : S I ≠ 0),
      fOf I h ≠ 0 ∧ (fOf I h).IsHomogeneous d ∧
      (∀ μ, ∀ m : ℤ, m < qOf I h → (S I |>.coeff μ).coeff m = 0) ∧
      (∀ μ, (S I |>.coeff μ).coeff (qOf I h) = (fOf I h).coeff μ) ∧
      HasLaurentLimit (MvPolynomial.C (HahnSeries.single (-qOf I h) (1 : K)) * S I) (fOf I h) :=
    fun I h => (hres I h).choose_spec.choose_spec
  -- Pick representative base vector `L_I` and apply Lemma 7 to every `I ∈ nzClasses`.
  have hlocal_and_factor : ∀ I (hI : I ∈ classes) (hne : S I ≠ 0),
      ∃ (v : Fin n → K) (gI : MvPolynomial (Fin n) K)
        (DI : WeightedBorderDecomp K n d (fOf I hne) I.card),
        (∀ i ∈ I, LinearProportional (limitVec (D.ℓ i)) v) ∧
        IsLocalBorderDecomp DI v ∧
        gI.IsHomogeneous (I.card - 1) ∧
        fOf I hne = (linForm v) ^ (d - (I.card - 1)) * gI := by
    intro I hI hne
    rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
    let v : Fin n → K := limitVec (D.ℓ a)
    have hv_ne : v ≠ 0 := (isNonzeroAtZero_iff_limitVec_ne_zero _).mp (D.hnonzero a)
    have hprop_all : ∀ i ∈ cls a, LinearProportional (limitVec (D.ℓ i)) v :=
      fun i hi => (Finset.mem_filter.mp hi).2
    let eI : Fin (cls a).card ≃ ↥(cls a) := (Finset.equivFin (cls a)).symm
    let cI : Fin (cls a).card → LaurentSeries K :=
      fun t => HahnSeries.single (-qOf (cls a) hne) (1 : K) * D.c (eI t).1
    let ℓI : Fin (cls a).card → Fin n → PowerSeries K := fun t => D.ℓ (eI t).1
    have hsum_I : ∑ t : Fin (cls a).card, MvPolynomial.C (cI t) * (psLinForm (ℓI t)) ^ d =
        MvPolynomial.C (HahnSeries.single (-qOf (cls a) hne) (1 : K)) * S (cls a) := by
      dsimp only [S, term, cI, ℓI]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (t : Fin (cls a).card) _ => (eI t).1)
        (fun t _ => (eI t).2)
        (fun t₁ _ t₂ _ heq => eI.injective (Subtype.ext heq))
        (fun i hi => ⟨eI.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) ?_
      intro t _
      rw [map_mul, mul_assoc]
    let DI : WeightedBorderDecomp K n d (fOf (cls a) hne) (cls a).card :=
      ⟨cI, ℓI, fun t => D.hnonzero (eI t).1, hsum_I ▸ (hspec (cls a) hne).2.2.2.2⟩
    have hlocI : IsLocalBorderDecomp DI v := ⟨hv_ne, fun t => hprop_all (eI t).1 (eI t).2⟩
    have hcard_pos : 1 ≤ (cls a).card := Finset.card_pos.mpr (hnonempty _ hI)
    have hcard_le_r : (cls a).card ≤ r := by
      have hsub : (cls a).card ≤ ∑ J ∈ classes, J.card :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
      omega
    have hcard_le_d : (cls a).card - 1 ≤ d := by omega
    obtain ⟨gI, hgI_hom, hgI_eq⟩ := dgijl_lemma7_local_border_factoring hcard_pos hcard_le_d
      (hspec (cls a) hne).2.1 DI hlocI
    exact ⟨v, gI, DI, hprop_all, hlocI, hgI_hom, hgI_eq⟩
  -- Prove NO class in `nzClasses` has `qOf I hne < 0`!
  have hq_nonneg : ∀ I ∈ classes, ∀ (hne : S I ≠ 0), 0 ≤ qOf I hne := by
    by_contra hbad
    push Not at hbad
    have hnz_ne : nzClasses.Nonempty := by
      rcases hbad with ⟨I, hI, hne, _⟩
      exact ⟨I, Finset.mem_filter.mpr ⟨hI, hne⟩⟩
    let qVal : Finset (Fin r) → ℤ := fun I => if h : S I ≠ 0 then qOf I h else 0
    have hqVal : ∀ I (hne : S I ≠ 0), qVal I = qOf I hne := by
      intro I hne; dsimp only [qVal]; split_ifs; rfl
    let qMin : ℤ := nzClasses.inf' hnz_ne qVal
    have hqMin_lt : qMin < 0 := by
      rcases hbad with ⟨I, hI, hne, hlt⟩
      have hle : qMin ≤ qVal I := Finset.inf'_le (f := qVal)
        (show I ∈ nzClasses from Finset.mem_filter.mpr ⟨hI, hne⟩)
      rw [hqVal I hne] at hle
      linarith
    have hqMin_le : ∀ I (hI : I ∈ classes) (hne : S I ≠ 0), qMin ≤ qOf I hne := by
      intro I hI hne
      have hle : qMin ≤ qVal I := Finset.inf'_le (f := qVal)
        (show I ∈ nzClasses from Finset.mem_filter.mpr ⟨hI, hne⟩)
      rwa [hqVal I hne] at hle
    let minClasses : Finset (Finset (Fin r)) :=
      nzClasses.filter (fun I => qVal I = qMin)
    have hmin_ne : minClasses.Nonempty := by
      obtain ⟨I, hI, hIq⟩ := Finset.exists_mem_eq_inf' hnz_ne qVal
      exact ⟨I, Finset.mem_filter.mpr ⟨hI, hIq.symm⟩⟩
    -- Extract the `ε^{qMin}` coefficient of `F = ∑ I ∈ classes, S I`: it is `0` because `qMin < 0`!
    have hsum_qMin : ∑ I ∈ minClasses,
        (if h : S I ≠ 0 then fOf I h else 0) = 0 := by
      ext μ
      rw [MvPolynomial.coeff_sum]
      have hz0 : (0 : MvPolynomial (Fin n) K).coeff μ = 0 := by simp
      rw [hz0]
      have hF_qMin : ((∑ i : Fin r, term i).coeff μ).coeff qMin = 0 :=
        (D.hlimit μ).1 qMin hqMin_lt
      rw [hF_split, MvPolynomial.coeff_sum, HahnSeries.coeff_sum] at hF_qMin
      rw [← hF_qMin]
      symm
      have hsub : minClasses ⊆ classes :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun I hI => ?_
        have hnzI : I ∈ nzClasses := (Finset.mem_filter.mp hI).1
        have hne : S I ≠ 0 := (Finset.mem_filter.mp hnzI).2
        have hqeq : qOf I hne = qMin := by
          have h : qVal I = qMin := (Finset.mem_filter.mp hI).2
          rwa [hqVal I hne] at h
        have hfval : (if h : S I ≠ 0 then fOf I h else 0) = fOf I hne := by
          split_ifs; rfl
        rw [hfval, ← hqeq]
        exact (hspec I hne).2.2.2.1 μ
      · intro I hI hnot
        by_cases hne : S I = 0
        · rw [hne]; simp
        · have hnzI : I ∈ nzClasses := Finset.mem_filter.mpr ⟨hI, hne⟩
          have hqne : qOf I hne ≠ qMin := by
            intro heq
            apply hnot
            exact Finset.mem_filter.mpr ⟨hnzI, (hqVal I hne).trans heq⟩
          have hqgt : qMin < qOf I hne := lt_of_le_of_ne (hqMin_le I hI hne) hqne.symm
          exact (hspec I hne).2.2.1 μ qMin hqgt
    -- Apply Lemma 9 to `minClasses` to force every `fOf I hne = 0`, contradicting `minClasses.Nonempty`!
    let eM : Fin minClasses.card ≃ ↥minClasses := (Finset.equivFin minClasses).symm
    have hmin_cls : ∀ t : Fin minClasses.card, (eM t).1 ∈ classes := fun t =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (eM t).2).1).1
    have hmin_nz : ∀ t : Fin minClasses.card, S (eM t).1 ≠ 0 := fun t =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (eM t).2).1).2
    let vM : Fin minClasses.card → Fin n → K := fun t =>
      (hlocal_and_factor (eM t).1 (hmin_cls t) (hmin_nz t)).choose
    let gM : Fin minClasses.card → MvPolynomial (Fin n) K := fun t =>
      (hlocal_and_factor (eM t).1 (hmin_cls t) (hmin_nz t)).choose_spec.choose
    have hM_spec : ∀ t : Fin minClasses.card,
        (∀ i ∈ (eM t).1, LinearProportional (limitVec (D.ℓ i)) (vM t)) ∧
        vM t ≠ 0 ∧ (gM t).IsHomogeneous ((eM t).1.card - 1) ∧
        fOf (eM t).1 (hmin_nz t) = (linForm (vM t)) ^ (d - ((eM t).1.card - 1)) * gM t := by
      intro t
      have hs := (hlocal_and_factor (eM t).1 (hmin_cls t) (hmin_nz t)).choose_spec.choose_spec.choose_spec
      exact ⟨hs.1, hs.2.1.1, hs.2.2.1, hs.2.2.2⟩
    have hM_nonprop : ∀ t₁ t₂ : Fin minClasses.card, t₁ ≠ t₂ → ¬ LinearProportional (vM t₁) (vM t₂) := by
      intro t₁ t₂ hne hp
      have hne_set : (eM t₁).1 ≠ (eM t₂).1 := fun h => hne (eM.injective (Subtype.ext h))
      obtain ⟨i₁, hi₁⟩ := hnonempty _ (hmin_cls t₁)
      obtain ⟨i₂, hi₂⟩ := hnonempty _ (hmin_cls t₂)
      have hp12 : LinearProportional (limitVec (D.ℓ i₁)) (limitVec (D.ℓ i₂)) :=
        linearProportional_trans ((hM_spec t₁).1 i₁ hi₁)
          (linearProportional_trans hp (linearProportional_symm ((hM_spec t₂).1 i₂ hi₂)))
      rcases Finset.mem_image.mp (hmin_cls t₁) with ⟨a₁, _, ha₁⟩
      rcases Finset.mem_image.mp (hmin_cls t₂) with ⟨a₂, _, ha₂⟩
      have h1 : cls i₁ = (eM t₁).1 := by rw [← ha₁]; exact hcls_eq_of_mem (ha₁.symm ▸ hi₁)
      have h2 : cls i₂ = (eM t₂).1 := by rw [← ha₂]; exact hcls_eq_of_mem (ha₂.symm ▸ hi₂)
      have hi1_in : i₁ ∈ cls i₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp12⟩
      exact hne_set (by rw [← h1, ← h2]; exact hcls_eq_of_mem hi1_in)
    have hM_sum_r : ∑ t : Fin minClasses.card, (eM t).1.card ≤ d + 1 := by
      have hsub : minClasses ⊆ classes :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h1 : ∑ t : Fin minClasses.card, (eM t).1.card = ∑ I ∈ minClasses, I.card := by
        refine Finset.sum_bij (fun t _ => (eM t).1) (fun t _ => (eM t).2)
          (fun _ _ _ _ h => eM.injective (Subtype.ext h))
          (fun I hI => ⟨eM.symm ⟨I, hI⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      have h2 : ∑ I ∈ minClasses, I.card ≤ ∑ I ∈ classes, I.card :=
        Finset.sum_le_sum_of_subset hsub
      omega
    have hM_sum_zero : ∑ t : Fin minClasses.card,
        (linForm (vM t)) ^ (d - ((eM t).1.card - 1)) * gM t = 0 := by
      rw [← hsum_qMin]
      refine Finset.sum_bij (fun t _ => (eM t).1) (fun t _ => (eM t).2)
        (fun _ _ _ _ h => eM.injective (Subtype.ext h))
        (fun I hI => ⟨eM.symm ⟨I, hI⟩, Finset.mem_univ _, by simp⟩) ?_
      intro t _
      split_ifs with h'
      · exact (hM_spec t).2.2.2.symm
      · exact absurd (hmin_nz t) h'
    have hgM_zero := dgijl_lemma9_gad_linear_indep
      (fun t => Finset.card_pos.mpr (hnonempty _ (hmin_cls t)))
      hM_sum_r (fun t => (hM_spec t).2.1) hM_nonprop (fun t => (hM_spec t).2.2.1) hM_sum_zero
    have hcard_pos : 0 < minClasses.card := Finset.card_pos.mpr hmin_ne
    let t₀ : Fin minClasses.card := ⟨0, hcard_pos⟩
    have hf0 : fOf (eM t₀).1 (hmin_nz t₀) = 0 := by
      rw [(hM_spec t₀).2.2.2, hgM_zero t₀, mul_zero]
    exact (hspec _ (hmin_nz t₀)).1 hf0
  -- Now keep the `q = 0` classes (`active`), whose limits sum directly to `f`!
  let active : Finset (Finset (Fin r)) :=
    nzClasses.filter (fun I => (if h : S I ≠ 0 then qOf I h else 0) = 0)
  have hact_sub : active ⊆ classes :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let eA : Fin active.card ≃ ↥active := (Finset.equivFin active).symm
  have hact_cls : ∀ t : Fin active.card, (eA t).1 ∈ classes := fun t => hact_sub (eA t).2
  have hact_nz : ∀ t : Fin active.card, S (eA t).1 ≠ 0 := fun t =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (eA t).2).1).2
  have hact_q0 : ∀ t : Fin active.card, qOf (eA t).1 (hact_nz t) = 0 := by
    intro t
    have h := (Finset.mem_filter.mp (eA t).2).2
    simpa [hact_nz t] using h
  let vA : Fin active.card → Fin n → K := fun t =>
    (hlocal_and_factor (eA t).1 (hact_cls t) (hact_nz t)).choose
  let gA : Fin active.card → MvPolynomial (Fin n) K := fun t =>
    (hlocal_and_factor (eA t).1 (hact_cls t) (hact_nz t)).choose_spec.choose
  let DA : ∀ t : Fin active.card, WeightedBorderDecomp K n d (fOf (eA t).1 (hact_nz t)) (eA t).1.card :=
    fun t => (hlocal_and_factor (eA t).1 (hact_cls t) (hact_nz t)).choose_spec.choose_spec.choose
  have hA_spec : ∀ t : Fin active.card,
      (∀ i ∈ (eA t).1, LinearProportional (limitVec (D.ℓ i)) (vA t)) ∧
      IsLocalBorderDecomp (DA t) (vA t) ∧
      (gA t).IsHomogeneous ((eA t).1.card - 1) ∧
      fOf (eA t).1 (hact_nz t) = (linForm (vA t)) ^ (d - ((eA t).1.card - 1)) * gA t := fun t =>
    (hlocal_and_factor (eA t).1 (hact_cls t) (hact_nz t)).choose_spec.choose_spec.choose_spec
  have hA_nonprop : ∀ t₁ t₂ : Fin active.card, t₁ ≠ t₂ → ¬ LinearProportional (vA t₁) (vA t₂) := by
    intro t₁ t₂ hne hp
    have hne_set : (eA t₁).1 ≠ (eA t₂).1 := fun h => hne (eA.injective (Subtype.ext h))
    obtain ⟨i₁, hi₁⟩ := hnonempty _ (hact_cls t₁)
    obtain ⟨i₂, hi₂⟩ := hnonempty _ (hact_cls t₂)
    have hp12 : LinearProportional (limitVec (D.ℓ i₁)) (limitVec (D.ℓ i₂)) :=
      linearProportional_trans ((hA_spec t₁).1 i₁ hi₁)
        (linearProportional_trans hp (linearProportional_symm ((hA_spec t₂).1 i₂ hi₂)))
    rcases Finset.mem_image.mp (hact_cls t₁) with ⟨a₁, _, ha₁⟩
    rcases Finset.mem_image.mp (hact_cls t₂) with ⟨a₂, _, ha₂⟩
    have h1 : cls i₁ = (eA t₁).1 := by rw [← ha₁]; exact hcls_eq_of_mem (ha₁.symm ▸ hi₁)
    have h2 : cls i₂ = (eA t₂).1 := by rw [← ha₂]; exact hcls_eq_of_mem (ha₂.symm ▸ hi₂)
    have hi1_in : i₁ ∈ cls i₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp12⟩
    exact hne_set (by rw [← h1, ← h2]; exact hcls_eq_of_mem hi1_in)
  have hA_sum_le : ∑ t : Fin active.card, (eA t).1.card ≤ r := by
    have h1 : ∑ t : Fin active.card, (eA t).1.card = ∑ I ∈ active, I.card := by
      refine Finset.sum_bij (fun t _ => (eA t).1) (fun t _ => (eA t).2)
        (fun _ _ _ _ h => eA.injective (Subtype.ext h))
        (fun I hI => ⟨eA.symm ⟨I, hI⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    have h2 : ∑ I ∈ active, I.card ≤ ∑ I ∈ classes, I.card := Finset.sum_le_sum_of_subset hact_sub
    omega
  have hf_eq_sum : f = ∑ t : Fin active.card,
      (linForm (vA t)) ^ (d - ((eA t).1.card - 1)) * gA t := by
    ext μ
    rw [MvPolynomial.coeff_sum]
    have h0 := (D.hlimit μ).2
    rw [hF_split, MvPolynomial.coeff_sum, HahnSeries.coeff_sum] at h0
    rw [← h0, ← Finset.sum_subset hact_sub]
    · symm
      refine Finset.sum_bij (fun t _ => (eA t).1) (fun t _ => (eA t).2)
        (fun _ _ _ _ h => eA.injective (Subtype.ext h))
        (fun I hI => ⟨eA.symm ⟨I, hI⟩, Finset.mem_univ _, by simp⟩) ?_
      intro t _
      rw [← (hA_spec t).2.2.2, ← (hspec _ (hact_nz t)).2.2.2.1 μ, hact_q0 t]
    · intro I hI hnot
      by_cases hne : S I = 0
      · rw [hne]; simp
      · have hnzI : I ∈ nzClasses := Finset.mem_filter.mpr ⟨hI, hne⟩
        have hqne0 : qOf I hne ≠ 0 := by
          intro heq
          apply hnot
          exact Finset.mem_filter.mpr ⟨hnzI, by simp [hne, heq]⟩
        have hqpos : 0 < qOf I hne := lt_of_le_of_ne (hq_nonneg I hI hne) hqne0.symm
        exact (hspec I hne).2.2.1 μ 0 hqpos
  let G : GeneralizedAdditiveDecomp K n d f :=
    ⟨active.card, fun t => (eA t).1.card, vA, gA,
      fun t => Finset.card_pos.mpr (hnonempty _ (hact_cls t)),
      fun t => by
        have hle : (eA t).1.card ≤ ∑ s : Fin active.card, (eA s).1.card :=
          Finset.single_le_sum (f := fun s : Fin active.card => (eA s).1.card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        omega,
      fun t => (hA_spec t).2.1.1,
      hA_nonprop,
      fun t => (hA_spec t).2.2.1,
      hf_eq_sum⟩
  refine ⟨G, hA_sum_le, ?_, ?_⟩
  · intro t
    change (linForm (vA t)) ^ (d - ((eA t).1.card - 1)) * gA t ≠ 0
    rw [← (hA_spec t).2.2.2]
    exact (hspec _ (hact_nz t)).1
  · intro t
    have heq := (hA_spec t).2.2.2
    let Dt : WeightedBorderDecomp K n d ((linForm (vA t)) ^ (d - ((eA t).1.card - 1)) * gA t)
        (eA t).1.card :=
      ⟨(DA t).c, (DA t).ℓ, (DA t).hnonzero,
        Eq.mp (congrArg (HasLaurentLimit _) heq) (DA t).hlimit⟩
    exact ⟨Dt, (hA_spec t).2.1⟩

/-- Combining `m` weighted border decompositions of `f_k` yields a single weighted border
decomposition of `∑ k, f_k` with `∑ k, r_k` summands. -/
theorem hasWeightedBorderRankLe_sum {K : Type} [Field K] {n d m : Nat}
    {r : Fin m → Nat} {f : Fin m → MvPolynomial (Fin n) K}
    (h : ∀ k : Fin m, HasWeightedBorderRankLe K n d (f k) (r k)) :
    HasWeightedBorderRankLe K n d (∑ k : Fin m, f k) (∑ k : Fin m, r k) := by
  classical
  induction m with
  | zero =>
      refine ⟨⟨Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, by simpa using hasLaurentLimit_zero⟩⟩
  | succ m' ih =>
      obtain ⟨D0⟩ := h 0
      obtain ⟨Dtail⟩ := ih (fun j => h j.succ)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      refine ⟨⟨Fin.append D0.c Dtail.c, Fin.append D0.ℓ Dtail.ℓ, ?_, ?_⟩⟩
      · intro k
        refine Fin.addCases (fun a => ?_) (fun b => ?_) k
        · simpa [Fin.append_left] using D0.hnonzero a
        · simpa [Fin.append_right] using Dtail.hnonzero b
      · have hsum : (∑ k : Fin (r 0 + ∑ j : Fin m', r j.succ),
            MvPolynomial.C (Fin.append D0.c Dtail.c k) *
              (psLinForm (Fin.append D0.ℓ Dtail.ℓ k)) ^ d) =
            (∑ a : Fin (r 0), MvPolynomial.C (D0.c a) * (psLinForm (D0.ℓ a)) ^ d) +
            (∑ b : Fin (∑ j : Fin m', r j.succ),
              MvPolynomial.C (Dtail.c b) * (psLinForm (Dtail.ℓ b)) ^ d) := by
          rw [Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
        rw [hsum]
        exact hasLaurentLimit_add D0.hlimit Dtail.hlimit

/-- **DGIJL Lemma 10 — Minimal-Border-Rank Form (`dgijl_lemma10_gad_split_minimal`):**
When `r` is minimal (i.e. `¬ HasWeightedBorderRankLe K n d f (r - 1)`), the partition sum is exact:
`∑ k : Fin G.m, G.r k = r`. -/
theorem dgijl_lemma10_gad_split_minimal {K : Type} [Field K] [CharZero K]
    {n d r : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (hd : r - 1 ≤ d)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (D : WeightedBorderDecomp K n d f r)
    (hmin : ¬ HasWeightedBorderRankLe K n d f (r - 1)) :
    ∃ G : GeneralizedAdditiveDecomp K n d f,
      (∑ k : Fin G.m, G.r k) = r ∧
      (∀ k : Fin G.m, ∃ Dk : WeightedBorderDecomp K n d
          ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k) (G.r k),
        IsLocalBorderDecomp Dk (G.ℓ k)) := by
  obtain ⟨G, hsum_le, _, hloc⟩ := dgijl_lemma10_gad_split_of_le hr hd hf D
  refine ⟨G, ?_, hloc⟩
  apply le_antisymm hsum_le
  by_contra hlt
  have hle : ∑ k : Fin G.m, G.r k ≤ r - 1 := by omega
  have hcomb : HasWeightedBorderRankLe K n d f (∑ k : Fin G.m, G.r k) :=
    Eq.mp (congrArg (fun p => HasWeightedBorderRankLe K n d p (∑ k : Fin G.m, G.r k)) G.heq.symm)
      (hasWeightedBorderRankLe_sum (fun k => ⟨(hloc k).choose⟩))
  exact hmin (hasWeightedBorderRankLe_mono hn hcomb hle)

/-! ## Section 3: Differential Apolarity (`Proposition 19`, `Lemma 20`, `Corollary 21`, `Lemma 30`) -/

/-- Action of a monomial differential operator `∂^β` on a polynomial `f`:
`(monomialDiffAct β f).coeff γ = (∏ i, (γ i + β i).descFactorial (β i)) * f.coeff (γ + β)`. -/
noncomputable def monomialDiffAct {K : Type} [CommSemiring K] {n : Nat}
    (β : Fin n →₀ Nat) (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ μ ∈ f.support,
    if β ≤ μ then
      MvPolynomial.monomial (μ - β)
        (((∏ i : Fin n, (μ i).descFactorial (β i) : ℕ) : K) * f.coeff μ)
    else 0

/-- Exact coefficient formula for `monomialDiffAct β f`. -/
theorem coeff_monomialDiffAct {K : Type} [CommSemiring K] {n : Nat}
    (β : Fin n →₀ Nat) (f : MvPolynomial (Fin n) K) (γ : Fin n →₀ Nat) :
    (monomialDiffAct β f).coeff γ =
      (((∏ i : Fin n, (γ i + β i).descFactorial (β i) : ℕ) : K)) * f.coeff (γ + β) := by
  classical
  unfold monomialDiffAct
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : γ + β ∈ f.support
  · rw [Finset.sum_eq_single (γ + β)]
    · have hle : β ≤ γ + β := fun i => by simp
      have hsub : γ + β - β = γ := add_tsub_cancel_right γ β
      simp [hle, hsub]
    · intro μ _ hne
      split_ifs with hle
      · have hne' : μ - β ≠ γ := by
          intro heq
          apply hne
          rw [← heq, tsub_add_cancel_of_le hle]
        simp [MvPolynomial.coeff_monomial, hne']
      · simp
    · intro hnot; exact absurd hmem hnot
  · have h0 : f.coeff (γ + β) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    split_ifs with hle
    · have hne' : μ - β ≠ γ := by
        intro heq
        have : μ = γ + β := by rw [← heq, tsub_add_cancel_of_le hle]
        exact hmem (this ▸ hμ)
      simp [MvPolynomial.coeff_monomial, hne']
    · simp

/-- Polynomial differential operator action `diffAct α f` (`α · f` in `S = K[x_1, ..., x_n]`),
bilinear in `α ∈ T` and `f ∈ S`. -/
noncomputable def diffAct {K : Type} [CommSemiring K] {n : Nat}
    (α f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ β ∈ α.support, MvPolynomial.C (α.coeff β) * monomialDiffAct β f

/-- Exact coefficient formula for `diffAct α f`. -/
theorem coeff_diffAct {K : Type} [CommSemiring K] {n : Nat}
    (α f : MvPolynomial (Fin n) K) (γ : Fin n →₀ Nat) :
    (diffAct α f).coeff γ =
      ∑ β ∈ α.support,
        α.coeff β * (((∏ i : Fin n, (γ i + β i).descFactorial (β i) : ℕ) : K)) * f.coeff (γ + β) := by
  unfold diffAct
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.coeff_C_mul, coeff_monomialDiffAct, mul_assoc]

/-- `diffAct` with a monomial `monomial β c` equals `C c * monomialDiffAct β f`. -/
theorem diffAct_monomial {K : Type} [CommSemiring K] {n : Nat}
    (β : Fin n →₀ Nat) (c : K) (f : MvPolynomial (Fin n) K) :
    diffAct (MvPolynomial.monomial β c) f = MvPolynomial.C c * monomialDiffAct β f := by
  classical
  ext γ
  rw [coeff_diffAct, MvPolynomial.coeff_C_mul, coeff_monomialDiffAct]
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial β c).support = {β} := by
      rw [MvPolynomial.support_monomial]; simp [hc]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial]; simp; ring

/-- `diffAct 1 f = f`. -/
@[simp] theorem diffAct_one {K : Type} [CommSemiring K] {n : Nat} (f : MvPolynomial (Fin n) K) :
    diffAct 1 f = f := by
  ext γ
  have h1 : (1 : MvPolynomial (Fin n) K) = MvPolynomial.monomial 0 (1 : K) := rfl
  rw [h1, diffAct_monomial, map_one, one_mul, coeff_monomialDiffAct]
  simp

/-- `diffAct (X i) f = pderiv i f`. -/
@[simp] theorem diffAct_X {K : Type} [CommSemiring K] {n : Nat} (i : Fin n)
    (f : MvPolynomial (Fin n) K) :
    diffAct (MvPolynomial.X i) f = MvPolynomial.pderiv i f := by
  classical
  ext γ
  rw [MvPolynomial.X, diffAct_monomial, map_one, one_mul, coeff_monomialDiffAct,
    MvPolynomial.coeff_pderiv]
  have hprod : (∏ j : Fin n, (γ j + Finsupp.single i 1 j).descFactorial (Finsupp.single i 1 j)) =
      γ i + 1 := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod]
  push_cast
  ring

/-- `diffAct` is additive in `α`. -/
theorem diffAct_add_left {K : Type} [CommSemiring K] {n : Nat}
    (α β f : MvPolynomial (Fin n) K) :
    diffAct (α + β) f = diffAct α f + diffAct β f := by
  classical
  ext γ
  have hfg : (diffAct α f + diffAct β f).coeff γ =
      (diffAct α f).coeff γ + (diffAct β f).coeff γ := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [hfg, coeff_diffAct, coeff_diffAct, coeff_diffAct]
  let S : Finset (Fin n →₀ Nat) := α.support ∪ β.support
  have hsub1 : (α + β).support ⊆ S := MvPolynomial.support_add
  have hsub2 : α.support ⊆ S := Finset.subset_union_left
  have hsub3 : β.support ⊆ S := Finset.subset_union_right
  have h1 : (∑ x ∈ (α + β).support, (α + β).coeff x *
        (((∏ i : Fin n, (γ i + x i).descFactorial (x i) : ℕ) : K)) * f.coeff (γ + x)) =
      ∑ x ∈ S, (α + β).coeff x *
        (((∏ i : Fin n, (γ i + x i).descFactorial (x i) : ℕ) : K)) * f.coeff (γ + x) :=
    Finset.sum_subset hsub1 (fun x _ hx => by
      have h0 : (α + β).coeff x = 0 := MvPolynomial.notMem_support_iff.mp hx
      rw [h0, zero_mul, zero_mul])
  have h2 : (∑ x ∈ α.support, α.coeff x *
        (((∏ i : Fin n, (γ i + x i).descFactorial (x i) : ℕ) : K)) * f.coeff (γ + x)) =
      ∑ x ∈ S, α.coeff x *
        (((∏ i : Fin n, (γ i + x i).descFactorial (x i) : ℕ) : K)) * f.coeff (γ + x) :=
    Finset.sum_subset hsub2 (fun x _ hx => by simp [MvPolynomial.notMem_support_iff.mp hx])
  have h3 : (∑ x ∈ β.support, β.coeff x *
        (((∏ i : Fin n, (γ i + x i).descFactorial (x i) : ℕ) : K)) * f.coeff (γ + x)) =
      ∑ x ∈ S, β.coeff x *
        (((∏ i : Fin n, (γ i + x i).descFactorial (x i) : ℕ) : K)) * f.coeff (γ + x) :=
    Finset.sum_subset hsub3 (fun x _ hx => by simp [MvPolynomial.notMem_support_iff.mp hx])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have ha : (α + β).coeff x = α.coeff x + β.coeff x := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [ha]; ring

/-- `diffAct` is additive in `f`. -/
theorem diffAct_add_right {K : Type} [CommSemiring K] {n : Nat}
    (α f g : MvPolynomial (Fin n) K) :
    diffAct α (f + g) = diffAct α f + diffAct α g := by
  ext γ
  have hfg : (diffAct α f + diffAct α g).coeff γ =
      (diffAct α f).coeff γ + (diffAct α g).coeff γ := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [hfg, coeff_diffAct, coeff_diffAct, coeff_diffAct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 : (f + g).coeff (γ + β) = f.coeff (γ + β) + g.coeff (γ + β) := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [h1]; ring

/-- `diffAct (C c * α) f = C c * diffAct α f`. -/
theorem diffAct_C_mul_left {K : Type} [CommSemiring K] {n : Nat}
    (c : K) (α f : MvPolynomial (Fin n) K) :
    diffAct (MvPolynomial.C c * α) f = MvPolynomial.C c * diffAct α f := by
  classical
  ext γ
  rw [coeff_diffAct, MvPolynomial.coeff_C_mul, coeff_diffAct, Finset.mul_sum]
  have hsub : (MvPolynomial.C c * α).support ⊆ α.support := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hβ
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hβ)
  rw [← Finset.sum_subset hsub (fun β _ hβ => by
    have h0 : c * α.coeff β = 0 := by
      rw [← MvPolynomial.coeff_C_mul]; exact MvPolynomial.notMem_support_iff.mp hβ
    have hrearr : c * (α.coeff β * ((∏ i : Fin n, (γ i + β i).descFactorial (β i) : ℕ) : K) * f.coeff (γ + β)) =
        (c * α.coeff β) * (((∏ i : Fin n, (γ i + β i).descFactorial (β i) : ℕ) : K) * f.coeff (γ + β)) := by
      ring
    rw [hrearr, h0, zero_mul])]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.coeff_C_mul]; ring

/-- `diffAct α (C c * f) = C c * diffAct α f`. -/
theorem diffAct_C_mul_right {K : Type} [CommSemiring K] {n : Nat}
    (c : K) (α f : MvPolynomial (Fin n) K) :
    diffAct α (MvPolynomial.C c * f) = MvPolynomial.C c * diffAct α f := by
  ext γ
  rw [coeff_diffAct, MvPolynomial.coeff_C_mul, coeff_diffAct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.coeff_C_mul]; ring

/-- `diffAct 0 f = 0`. -/
@[simp] theorem diffAct_zero_left {K : Type} [CommSemiring K] {n : Nat}
    (f : MvPolynomial (Fin n) K) :
    diffAct 0 f = 0 := by
  simp [diffAct]

/-- `diffAct α 0 = 0`. -/
@[simp] theorem diffAct_zero_right {K : Type} [CommSemiring K] {n : Nat}
    (α : MvPolynomial (Fin n) K) :
    diffAct α 0 = 0 := by
  ext γ
  rw [coeff_diffAct]
  simp

/-- Monomial composition law: `monomialDiffAct α (monomialDiffAct β f) = monomialDiffAct (α + β) f`. -/
theorem monomialDiffAct_comp {K : Type} [CommSemiring K] {n : Nat}
    (α β : Fin n →₀ Nat) (f : MvPolynomial (Fin n) K) :
    monomialDiffAct α (monomialDiffAct β f) = monomialDiffAct (α + β) f := by
  ext γ
  rw [coeff_monomialDiffAct, coeff_monomialDiffAct, coeff_monomialDiffAct, ← mul_assoc, ← Nat.cast_mul,
    add_assoc, ← Finset.prod_mul_distrib]
  congr 2
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hmul : (γ i + α i).descFactorial (α i) * (γ i + α i + β i).descFactorial (β i) =
        (γ i + (α i + β i)).descFactorial (α i + β i) := by
      have h1 := Nat.descFactorial_mul_descFactorial (k := β i) (m := α i + β i) (n := γ i + α i + β i)
        (Nat.le_add_left _ _)
      have hsub : α i + β i - β i = α i := Nat.add_sub_cancel _ _
      have hsub2 : γ i + α i + β i - β i = γ i + α i := Nat.add_sub_cancel _ _
      rw [hsub, hsub2, add_assoc] at h1
      rw [add_assoc (γ i) (α i) (β i)]
      exact h1
    simpa [Finsupp.add_apply] using hmul

/-- **Multiplicative Action Law (`diffAct_mul`):** `diffAct (α * β) f = diffAct α (diffAct β f)`. -/
theorem diffAct_mul {K : Type} [CommSemiring K] {n : Nat}
    (α β f : MvPolynomial (Fin n) K) :
    diffAct (α * β) f = diffAct α (diffAct β f) := by
  induction α using MvPolynomial.induction_on' with
  | monomial μ a =>
      induction β using MvPolynomial.induction_on' with
      | monomial ν b =>
          have hCmono : monomialDiffAct μ (MvPolynomial.C b * monomialDiffAct ν f) =
              MvPolynomial.C b * monomialDiffAct μ (monomialDiffAct ν f) := by
            have h1 := diffAct_C_mul_right b (MvPolynomial.monomial μ (1 : K)) (monomialDiffAct ν f)
            simpa [diffAct_monomial] using h1
          rw [MvPolynomial.monomial_mul_monomial, diffAct_monomial, diffAct_monomial, diffAct_monomial,
            hCmono, map_mul, ← mul_assoc, monomialDiffAct_comp]
      | add p q hp hq =>
          rw [mul_add, diffAct_add_left, diffAct_add_left, diffAct_add_right, hp, hq]
  | add p q hp hq =>
      rw [add_mul, diffAct_add_left, diffAct_add_left, hp, hq]

/-- `diffAct` shifts homogeneity degrees: if `α.IsHomogeneous p` and `f.IsHomogeneous d`, then
`(diffAct α f).IsHomogeneous (d - p)` (and `diffAct α f = 0` when `p > d`). -/
theorem diffAct_isHomogeneous {K : Type} [Field K] {n p d : Nat}
    {α f : MvPolynomial (Fin n) K} (hα : α.IsHomogeneous p) (hf : f.IsHomogeneous d) :
    (diffAct α f).IsHomogeneous (d - p) ∧ (d < p → diffAct α f = 0) := by
  have hdeg_of : ∀ {q : Nat} {g : MvPolynomial (Fin n) K}, g.IsHomogeneous q →
      ∀ μ, g.coeff μ ≠ 0 → μ.degree = q := by
    intro q g hg μ hμ
    have hw := hg hμ
    have hsum : Finsupp.weight (1 : Fin n → Nat) μ = μ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) μ = ∑ i ∈ μ.support, μ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hsum.symm.trans hw
  constructor
  · intro γ hγ
    rw [coeff_diffAct] at hγ
    obtain ⟨β, hβS, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have hβ_deg : β.degree = p := hdeg_of hα β (MvPolynomial.mem_support_iff.mp hβS)
    have hf_ne : f.coeff (γ + β) ≠ 0 := right_ne_zero_of_mul hterm
    have hγβ_deg : (γ + β).degree = d := hdeg_of hf (γ + β) hf_ne
    have hadd_deg : (γ + β).degree = γ.degree + β.degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.degree_apply]
      have h1 : (∑ i ∈ (γ + β).support, (γ + β) i) = ∑ i : Fin n, (γ i + β i) := by
        simpa [Finsupp.add_apply] using
          Finset.sum_subset (Finset.subset_univ (γ + β).support)
            (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      have h2 : (∑ i ∈ γ.support, γ i) = ∑ i : Fin n, γ i :=
        Finset.sum_subset (Finset.subset_univ γ.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      have h3 : (∑ i ∈ β.support, β i) = ∑ i : Fin n, β i :=
        Finset.sum_subset (Finset.subset_univ β.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      rw [h1, h2, h3, Finset.sum_add_distrib]
    have hsum : Finsupp.weight (1 : Fin n → Nat) γ = γ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) γ = ∑ i ∈ γ.support, γ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    rw [hsum]; omega
  · intro hlt
    ext γ
    rw [coeff_diffAct]
    have hz : (0 : MvPolynomial (Fin n) K).coeff γ = 0 := by simp
    rw [hz]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβ_deg : β.degree = p := hdeg_of hα β (MvPolynomial.mem_support_iff.mp hβ)
    have hf0 : f.coeff (γ + β) = 0 := by
      by_contra hne
      have hγβ := hdeg_of hf (γ + β) hne
      have hadd_deg : (γ + β).degree = γ.degree + β.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.degree_apply]
        have h1 : (∑ i ∈ (γ + β).support, (γ + β) i) = ∑ i : Fin n, (γ i + β i) := by
          simpa [Finsupp.add_apply] using
            Finset.sum_subset (Finset.subset_univ (γ + β).support)
              (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        have h2 : (∑ i ∈ γ.support, γ i) = ∑ i : Fin n, γ i :=
          Finset.sum_subset (Finset.subset_univ γ.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        have h3 : (∑ i ∈ β.support, β i) = ∑ i : Fin n, β i :=
          Finset.sum_subset (Finset.subset_univ β.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [h1, h2, h3, Finset.sum_add_distrib]
      omega
    rw [hf0, mul_zero]

/-- Exact action of homogeneous `α` of degree `p ≤ d` on `(linForm v)^d`:
`diffAct α ((linForm v)^d) = C ((d.descFactorial p : K) * eval v α) * (linForm v)^(d - p)`. -/
theorem diffAct_linForm_pow {K : Type} [Field K] {n p d : Nat}
    {α : MvPolynomial (Fin n) K} (hα : α.IsHomogeneous p) (hpd : p ≤ d) (v : Fin n → K) :
    diffAct α ((linForm v) ^ d) =
      MvPolynomial.C ((d.descFactorial p : K) * MvPolynomial.eval v α) * (linForm v) ^ (d - p) := by
  classical
  -- First prove for monomials `monomial β 1` by induction on `β.degree`.
  have hmono : ∀ (q : Nat) (β : Fin n →₀ Nat), β.degree = q → q ≤ d →
      diffAct (MvPolynomial.monomial β (1 : K)) ((linForm v) ^ d) =
        MvPolynomial.C ((d.descFactorial q : K) * MvPolynomial.eval v (MvPolynomial.monomial β 1)) *
          (linForm v) ^ (d - q) := by
    intro q
    induction q with
    | zero =>
        intro β hβ _
        have hβ0 : β = 0 := by
          ext i
          by_contra hne
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
          have hpos_i : 1 ≤ β i := Nat.pos_of_ne_zero hne
          have h1 : 1 ≤ β.degree := by
            rw [Finsupp.degree_apply]
            have hmem : i ∈ β.support := Finsupp.mem_support_iff.mpr hne
            have hle : β i ≤ ∑ j ∈ β.support, β j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
            omega
          omega
        subst hβ0
        have h1 : MvPolynomial.monomial (0 : Fin n →₀ Nat) (1 : K) = 1 := rfl
        rw [h1, diffAct_one]
        simp
    | succ q' ih =>
        intro β hβ hqd
        have hne0 : β ≠ 0 := by intro h; subst h; simp at hβ
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
        have hβi : 1 ≤ β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        let β' : Fin n →₀ Nat := β - Finsupp.single i 1
        have hβ_eq : β = Finsupp.single i 1 + β' := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [β']; omega
          · simp [β', hj]
        have hβ'_deg : β'.degree = q' := by
          have h1 : β.degree = 1 + β'.degree := by
            conv_lhs => rw [hβ_eq]
            rw [Finsupp.degree_apply, Finsupp.degree_apply]
            have ha : (∑ j ∈ (Finsupp.single i 1 + β' : Fin n →₀ Nat).support,
                  (Finsupp.single i 1 + β' : Fin n →₀ Nat) j) =
                ∑ j : Fin n, (Finsupp.single i 1 j + β' j) := by
              calc (∑ j ∈ (Finsupp.single i 1 + β' : Fin n →₀ Nat).support,
                      (Finsupp.single i 1 + β' : Fin n →₀ Nat) j)
                  = ∑ j : Fin n, (Finsupp.single i 1 + β' : Fin n →₀ Nat) j :=
                      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
                _ = ∑ j : Fin n, (Finsupp.single i 1 j + β' j) :=
                      Finset.sum_congr rfl fun j _ => Finsupp.add_apply _ _ j
            have hb : (∑ j ∈ β'.support, β' j) = ∑ j : Fin n, β' j :=
              Finset.sum_subset (Finset.subset_univ β'.support)
                (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
            rw [ha, hb, Finset.sum_add_distrib]
            simp
          omega
        have hmon_mul : MvPolynomial.monomial β (1 : K) =
            MvPolynomial.X i * MvPolynomial.monomial β' (1 : K) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hβ_eq]
        rw [hmon_mul, diffAct_mul, ih β' hβ'_deg (by omega), diffAct_X,
          Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
          pderiv_linForm_pow, ← mul_assoc, ← map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X]
        have hsub : d - q' - 1 = d - (q' + 1) := by omega
        rw [hsub]
        congr 2
        rw [Nat.descFactorial_succ]
        push_cast
        ring
  have hdiff_sum : ∀ (s : Finset (Fin n →₀ Nat)) (g : (Fin n →₀ Nat) → MvPolynomial (Fin n) K),
      diffAct (∑ β ∈ s, g β) ((linForm v) ^ d) = ∑ β ∈ s, diffAct (g β) ((linForm v) ^ d) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add_left, ihs]
  conv_lhs => rw [MvPolynomial.as_sum α]
  rw [hdiff_sum]
  conv_rhs => rw [MvPolynomial.as_sum α, map_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβ_deg : β.degree = p := by
    have hw := hα (MvPolynomial.mem_support_iff.mp hβ)
    have hsum : Finsupp.weight (1 : Fin n → Nat) β = β.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) β = ∑ i ∈ β.support, β i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hsum.symm.trans hw
  have hmon_c : MvPolynomial.monomial β (α.coeff β) =
      MvPolynomial.C (α.coeff β) * MvPolynomial.monomial β (1 : K) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon_c, diffAct_C_mul_left, hmono p β hβ_deg hpd, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- Symmetric nondegenerate apolar bilinear pairing on `HomogPolySpace K n d`:
`⟨α, f⟩_d = ∑_{μ ∈ homogMonoSet n d} (∏ i, (μ i)!) · α.coeff μ · f.coeff μ`. -/
noncomputable def apolarBilinForm (K : Type) [Field K] (n d : Nat) :
    LinearMap.BilinForm K (HomogPolySpace K n d) :=
  LinearMap.mk₂ K
    (fun α f => ∑ μ ∈ homogMonoSet n d,
      (((∏ i : Fin n, (μ i).factorial : ℕ) : K)) * α.1.coeff μ * f.1.coeff μ)
    (fun α₁ α₂ f => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h : (α₁.1 + α₂.1).coeff μ = α₁.1.coeff μ + α₂.1.coeff μ := by
        rw [AddMonoidAlgebra.coeff_add]; rfl
      change _ * (α₁.1 + α₂.1).coeff μ * _ = _
      rw [h]; ring)
    (fun c α f => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change _ * (c • α.1).coeff μ * _ = _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)
    (fun α f₁ f₂ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h : (f₁.1 + f₂.1).coeff μ = f₁.1.coeff μ + f₂.1.coeff μ := by
        rw [AddMonoidAlgebra.coeff_add]; rfl
      change _ * _ * (f₁.1 + f₂.1).coeff μ = _
      rw [h]; ring)
    (fun c α f => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change _ * _ * (c • f.1).coeff μ = _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)

/-- `apolarBilinForm` agrees with the constant polynomial `diffAct α.1 f.1`. -/
theorem diffAct_eq_C_apolarBilinForm {K : Type} [Field K] {n d : Nat}
    (α f : HomogPolySpace K n d) :
    diffAct α.1 f.1 = MvPolynomial.C (apolarBilinForm K n d α f) := by
  classical
  have hhom_deg := (diffAct_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)).1
  rw [Nat.sub_self] at hhom_deg
  ext γ
  by_cases hγ : γ = 0
  · subst hγ
    rw [coeff_diffAct, MvPolynomial.coeff_C]; simp only [↓reduceIte]
    change ∑ β ∈ α.1.support, α.1.coeff β * ((∏ i : Fin n, (0 + β i).descFactorial (β i) : ℕ) : K) *
        f.1.coeff (0 + β) =
      ∑ μ ∈ homogMonoSet n d, ((∏ i : Fin n, (μ i).factorial : ℕ) : K) * α.1.coeff μ * f.1.coeff μ
    have hsub : α.1.support ⊆ homogMonoSet n d := fun μ hμ => mem_homogPolySpace_iff.mp α.2 μ hμ
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [zero_add, Nat.descFactorial_self]
      ring
    · intro μ _ hnot
      have h0 : α.1.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hnot
      simp [h0]
  · rw [MvPolynomial.coeff_C]; simp only [Ne.symm hγ, ↓reduceIte]
    by_contra hne
    have hw := hhom_deg hne
    have hsum : Finsupp.weight (1 : Fin n → Nat) γ = γ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) γ = ∑ i ∈ γ.support, γ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    have hdeg0 : γ.degree = 0 := hsum.symm.trans hw
    apply hγ
    ext i
    by_contra hi
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    have hpos_i : 1 ≤ γ i := Nat.pos_of_ne_zero hi
    have h1 : 1 ≤ γ.degree := by
      rw [Finsupp.degree_apply]
      have hle : γ i ≤ ∑ j ∈ γ.support, γ j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      omega
    omega

/-- `apolarBilinForm` is symmetric (hence reflexive). -/
theorem apolarBilinForm_isSymm {K : Type} [Field K] (n d : Nat) :
    (apolarBilinForm K n d).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro α f
  change ∑ μ ∈ homogMonoSet n d, _ = ∑ μ ∈ homogMonoSet n d, _
  refine Finset.sum_congr rfl fun μ _ => by ring

/-- `apolarBilinForm` is nondegenerate over `[CharZero K]`. -/
theorem apolarBilinForm_nondegenerate {K : Type} [Field K] [CharZero K] (n d : Nat) :
    (apolarBilinForm K n d).Nondegenerate := by
  have hleft : ∀ α : HomogPolySpace K n d, (∀ f, apolarBilinForm K n d α f = 0) → α = 0 := by
    intro α hα
    apply Subtype.ext
    ext μ
    have hz : (0 : MvPolynomial (Fin n) K).coeff μ = 0 := by simp
    show α.1.coeff μ = (0 : MvPolynomial (Fin n) K).coeff μ
    rw [hz]
    by_cases hμ : μ ∈ homogMonoSet n d
    · let eμ : HomogPolySpace K n d := ⟨MvPolynomial.monomial μ (1 : K), by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        apply MvPolynomial.isHomogeneous_monomial
        exact mem_homogMonoSet.mp hμ⟩
      have h0 := hα eμ
      change ∑ ν ∈ homogMonoSet n d,
        ((∏ i : Fin n, (ν i).factorial : ℕ) : K) * α.1.coeff ν * (MvPolynomial.monomial μ 1).coeff ν = 0 at h0
      rw [Finset.sum_eq_single μ] at h0
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, mul_one] at h0
        have hfac_ne : ((∏ i : Fin n, (μ i).factorial : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (μ i))
        exact (mul_eq_zero.mp h0).resolve_left hfac_ne
      · intro ν _ hνμ; simp [MvPolynomial.coeff_monomial, hνμ.symm]
      · intro hnot; exact absurd hμ hnot
    · by_contra hne
      exact hμ (mem_homogPolySpace_iff.mp α.2 μ (MvPolynomial.mem_support_iff.mpr hne))
  refine ⟨hleft, fun f hf => hleft f fun α => ?_⟩
  rw [(apolarBilinForm_isSymm n d).eq f α]
  exact hf α

/-- Evaluation formula for `apolarBilinForm` on a `d`-th power `(linForm v)^d`:
`⟨α, (linForm v)^d⟩_d = (d! : K) · eval v α`. -/
theorem apolarBilinForm_linForm_pow {K : Type} [Field K] {n d : Nat}
    (α : HomogPolySpace K n d) (v : Fin n → K) :
    apolarBilinForm K n d α ⟨(linForm v) ^ d, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa using (linForm_isHomogeneous v).pow d⟩ =
    ((d.factorial : ℕ) : K) * MvPolynomial.eval v α.1 := by
  have h1 := diffAct_eq_C_apolarBilinForm α ⟨(linForm v) ^ d, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (linForm_isHomogeneous v).pow d⟩
  have h2 := diffAct_linForm_pow ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2) (le_refl d) v
  rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self] at h2
  have hC := h1.symm.trans h2
  exact MvPolynomial.C_injective (Fin n) K hC

/-- **Universal Spanning by `d`-th Powers (`span_linForm_pow_eq_top`):** Over any `[Field K]
[CharZero K]`, `{ (linForm v)^d | v ∈ K^n }` spans all of `HomogPolySpace K n d`. -/
theorem span_linForm_pow_eq_top {K : Type} [Field K] [CharZero K] (n d : Nat) :
    Submodule.span K (Set.range fun v : Fin n → K =>
      (⟨(linForm v) ^ d, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa using (linForm_isHomogeneous v).pow d⟩ : HomogPolySpace K n d)) = ⊤ := by
  set W : Submodule K (HomogPolySpace K n d) := Submodule.span K _
  have hB := apolarBilinForm_nondegenerate (K := K) n d
  have hsymm := (apolarBilinForm_isSymm (K := K) n d).isRefl
  have horth_bot : (apolarBilinForm K n d).orthogonal W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro α hα
    apply Subtype.ext
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    apply MvPolynomial.funext
    intro v
    show MvPolynomial.eval v α.1 = MvPolynomial.eval v (0 : MvPolynomial (Fin n) K)
    rw [map_zero]
    let lv : HomogPolySpace K n d := ⟨(linForm v) ^ d, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa using (linForm_isHomogeneous v).pow d⟩
    have hmem : lv ∈ W := Submodule.subset_span ⟨v, rfl⟩
    have hzero : apolarBilinForm K n d lv α = 0 := hα lv hmem
    have hcomm : apolarBilinForm K n d α lv = 0 := by
      have hs := apolarBilinForm_isSymm (K := K) n d
      exact (hs.eq α lv).trans hzero
    rw [apolarBilinForm_linForm_pow] at hcomm
    exact (mul_eq_zero.mp hcomm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hfin : Module.Finite K (HomogPolySpace K n d) := by
    have he := PNP.EGOWSimplePolyRankCeilingCore.homogCoeffEquiv K n d
    exact Module.Finite.equiv he.symm
  have hdd := (apolarBilinForm K n d).orthogonal_orthogonal hB hsymm W
  rw [horth_bot] at hdd
  have hbot_top : (apolarBilinForm K n d).orthogonal ⊥ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x y hy
    simp only [Submodule.mem_bot] at hy
    rw [hy, map_zero, LinearMap.zero_apply]
  rw [hbot_top] at hdd
  exact hdd.symm

/-- **Universal Weighted Waring Rank Upper Bound (`hasWeightedWaringRankLe_choose`):** Over every
`[Field K] [CharZero K]`, every homogeneous polynomial `f ∈ HomogPolySpace K n d` has weighted
Waring rank at most `dim HomogPolySpace K n d = Nat.choose (n + d - 1) d`. -/
theorem hasWeightedWaringRankLe_choose {K : Type} [Field K] [CharZero K] {n d : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    HasWeightedWaringRankLe n d f (Nat.choose (n + d - 1) d) := by
  classical
  let S : Set (HomogPolySpace K n d) := Set.range fun v : Fin n → K =>
    ⟨(linForm v) ^ d, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa using (linForm_isHomogeneous v).pow d⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K S
  have hfin : Module.Finite K (HomogPolySpace K n d) :=
    Module.Finite.equiv (PNP.EGOWSimplePolyRankCeilingCore.homogCoeffEquiv K n d).symm
  have hspan_top : Submodule.span K s = ⊤ := hs_span.trans (span_linForm_pow_eq_top n d)
  let b : Module.Basis s K (HomogPolySpace K n d) :=
    Module.Basis.mk hs_li (le_of_eq (by simpa [Subtype.range_coe_subtype] using hspan_top.symm))
  have : Finite s := Module.Finite.finite_basis b
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Nat.choose (n + d - 1) d := by
    rw [← Module.finrank_eq_card_basis b, finrank_homogPolySpace]
  let e : Fin (Nat.choose (n + d - 1) d) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpick : ∀ k : Fin (Nat.choose (n + d - 1) d), ∃ v : Fin n → K,
      (e k).1.1 = (linForm v) ^ d := by
    intro k
    obtain ⟨v, hv⟩ := hs_sub (e k).2
    exact ⟨v, congrArg Subtype.val hv.symm⟩
  choose L hL using hpick
  let fH : HomogPolySpace K n d := ⟨f, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hf⟩
  refine ⟨fun k => b.repr fH (e k), L, ?_⟩
  have hlin := (b.sum_repr fH).symm
  have hval := congrArg Subtype.val hlin
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] at hval
  change fH.1 = _
  rw [hval]
  symm
  refine Finset.sum_bij (fun k _ => e k) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e.injective h) (fun x _ => ⟨e.symm x, Finset.mem_univ _, by simp⟩) ?_
  intro k _
  change MvPolynomial.C (b.repr fH (e k)) * (linForm (L k)) ^ d =
    MvPolynomial.C (b.repr fH (e k)) * (b (e k)).1
  rw [Module.Basis.mk_apply, ← hL k]

/-- The apolar ideal `Ann(f) = {α ∈ K[∂_1, ..., ∂_n] | diffAct α f = 0}` (`Definition 18`). -/
noncomputable def apolarIdeal {K : Type} [Field K] {n : Nat} (f : MvPolynomial (Fin n) K) :
    Ideal (MvPolynomial (Fin n) K) where
  carrier := {α | diffAct α f = 0}
  add_mem' {α β} hα hβ := by
    change diffAct (α + β) f = 0
    rw [diffAct_add_left, hα, hβ, add_zero]
  zero_mem' := diffAct_zero_left f
  smul_mem' c α hα := by
    change diffAct (c * α) f = 0
    rw [diffAct_mul, hα, diffAct_zero_right]

/-- Graded subspace orthogonality set `I(E) = {α | ∀ p, α_p ∈ (E p)⊥}` associated with a sequence
of homogeneous subspaces `E p ≤ HomogPolySpace K n p`. -/
def gradedOrthSet {K : Type} [Field K] {n : Nat}
    (E : (p : Nat) → Submodule K (HomogPolySpace K n p)) : Set (MvPolynomial (Fin n) K) :=
  {α | ∀ p : Nat,
    (⟨MvPolynomial.homogeneousComponent p α,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.homogeneousComponent_isHomogeneous p α)⟩ :
      HomogPolySpace K n p) ∈ (apolarBilinForm K n p).orthogonal (E p)}

/-- Helper: `apolarBilinForm` adjunction `⟨X i * α, f⟩_{p+1} = ⟨α, pderiv i f⟩_p`. -/
theorem apolarBilinForm_X_mul_eq_pderiv {K : Type} [Field K] {n p : Nat} (i : Fin n)
    (α : HomogPolySpace K n p) (f : HomogPolySpace K n (p + 1)) :
    apolarBilinForm K n (p + 1)
      ⟨MvPolynomial.X i * α.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hm := (MvPolynomial.isHomogeneous_X K i).mul ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2)
        simpa [add_comm] using hm⟩ f =
    apolarBilinForm K n p α
      ⟨MvPolynomial.pderiv i f.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa using ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).pderiv (i := i)⟩ := by
  apply MvPolynomial.C_injective (Fin n) K
  rw [← diffAct_eq_C_apolarBilinForm, ← diffAct_eq_C_apolarBilinForm]
  change diffAct (MvPolynomial.X i * α.1) f.1 = diffAct α.1 (MvPolynomial.pderiv i f.1)
  rw [mul_comm (MvPolynomial.X i), diffAct_mul, diffAct_X]

/-- **DGIJL Proposition 19 (`dgijl_prop19_homogeneous_ideal_iff_diff_closed`):**
A sequence of homogeneous subspaces `E_p ≤ S_p` satisfies `T_1 · E_{p+1} ⊆ E_p` iff the graded
orthogonal complement `I = ⨁ E_p⊥` is a homogeneous ideal (closed under multiplication by every
`X i`), and in every degree `p` its Hilbert function equals `finrank (T_p / I_p) = finrank (E_p)`. -/
theorem dgijl_prop19_homogeneous_ideal_iff_diff_closed {K : Type} [Field K] [CharZero K] {n : Nat}
    (E : (p : Nat) → Submodule K (HomogPolySpace K n p)) :
    ((∀ p : Nat, ∀ i : Fin n, ∀ f ∈ E (p + 1),
        (⟨MvPolynomial.pderiv i f.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          simpa using ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).pderiv (i := i)⟩ :
          HomogPolySpace K n p) ∈ E p) ↔
      (∀ p : Nat, ∀ i : Fin n, ∀ α ∈ (apolarBilinForm K n p).orthogonal (E p),
        (⟨MvPolynomial.X i * α.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have hm := (MvPolynomial.isHomogeneous_X K i).mul ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2)
          simpa [add_comm] using hm⟩ : HomogPolySpace K n (p + 1)) ∈
          (apolarBilinForm K n (p + 1)).orthogonal (E (p + 1)))) ∧
    (∀ p : Nat,
      Module.finrank K (HomogPolySpace K n p ⧸ (apolarBilinForm K n p).orthogonal (E p)) =
        Module.finrank K (E p)) := by
  constructor
  · constructor
    · intro hE p i α hα f hf
      have hsymm := apolarBilinForm_isSymm (K := K) n (p + 1)
      have hsymm' := apolarBilinForm_isSymm (K := K) n p
      rw [hsymm.eq, apolarBilinForm_X_mul_eq_pderiv, hsymm'.eq]
      exact hα _ (hE p i f hf)
    · intro hI p i f hf
      have hfin : Module.Finite K (HomogPolySpace K n p) :=
        Module.Finite.equiv (PNP.EGOWSimplePolyRankCeilingCore.homogCoeffEquiv K n p).symm
      have hdd := (apolarBilinForm K n p).orthogonal_orthogonal
        (apolarBilinForm_nondegenerate n p) (apolarBilinForm_isSymm n p).isRefl (E p)
      rw [← hdd]
      intro α hα
      have hsymm := apolarBilinForm_isSymm (K := K) n (p + 1)
      have hsymm' := apolarBilinForm_isSymm (K := K) n p
      rw [← apolarBilinForm_X_mul_eq_pderiv, hsymm.eq]
      exact hI p i α hα f hf
  · intro p
    have hfin : Module.Finite K (HomogPolySpace K n p) :=
      Module.Finite.equiv (PNP.EGOWSimplePolyRankCeilingCore.homogCoeffEquiv K n p).symm
    have hq := Submodule.finrank_quotient_add_finrank ((apolarBilinForm K n p).orthogonal (E p))
    have ho := (apolarBilinForm K n p).finrank_add_finrank_orthogonal
      (apolarBilinForm_isSymm n p).isRefl (E p)
    have hker : LinearMap.ker (apolarBilinForm K n p) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact (apolarBilinForm_nondegenerate n p).1 x (fun y => by
        have := congrArg (fun f => f y) (LinearMap.mem_ker.mp hx)
        exact this)
    have horth_dim : Module.finrank K (E p) +
        Module.finrank K ((apolarBilinForm K n p).orthogonal (E p)) =
        Module.finrank K (HomogPolySpace K n p) := by
      have := (apolarBilinForm K n p).finrank_orthogonal (apolarBilinForm_nondegenerate n p) (E p)
      have hle := Submodule.finrank_le (E p)
      omega
    omega

/-- **DGIJL Lemma 20 (Apolarity Lemma, `dgijl_lemma20_apolarity_lemma`):**
For a `T_1`-closed sequence of subspaces `E_p ≤ S_p` and `f ∈ S_d`, the homogeneous ideal
`I = ⨁ E_p⊥` is apolar to `f` (`gradedOrthSet E ⊆ apolarIdeal f`) if and only if `f ∈ E_d`. -/
theorem dgijl_lemma20_apolarity_lemma {K : Type} [Field K] [CharZero K] {n d : Nat}
    (E : (p : Nat) → Submodule K (HomogPolySpace K n p))
    (hE : ∀ p : Nat, ∀ i : Fin n, ∀ g ∈ E (p + 1),
      (⟨MvPolynomial.pderiv i g.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa using ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2).pderiv (i := i)⟩ :
        HomogPolySpace K n p) ∈ E p)
    (f : HomogPolySpace K n d) :
    gradedOrthSet E ⊆ (apolarIdeal f.1 : Set (MvPolynomial (Fin n) K)) ↔ f ∈ E d := by
  have hI_closed := (dgijl_prop19_homogeneous_ideal_iff_diff_closed E).1.mp hE
  have hfin : Module.Finite K (HomogPolySpace K n d) :=
    Module.Finite.equiv (PNP.EGOWSimplePolyRankCeilingCore.homogCoeffEquiv K n d).symm
  constructor
  · intro hap
    have hdd := (apolarBilinForm K n d).orthogonal_orthogonal
      (apolarBilinForm_nondegenerate n d) (apolarBilinForm_isSymm n d).isRefl (E d)
    rw [← hdd]
    intro α hα
    have hα_in : α.1 ∈ gradedOrthSet E := by
      intro p
      by_cases hpd : p = d
      · subst hpd
        have heq : MvPolynomial.homogeneousComponent p α.1 = α.1 :=
          MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2)
        have hsub : (⟨MvPolynomial.homogeneousComponent p α.1,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.homogeneousComponent_isHomogeneous p α.1)⟩ : HomogPolySpace K n p) = α :=
          Subtype.ext heq
        rw [hsub]; exact hα
      · have h0 : MvPolynomial.homogeneousComponent p α.1 = 0 := by
          rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2)]
          simp [hpd]
        have hsub : (⟨MvPolynomial.homogeneousComponent p α.1,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.homogeneousComponent_isHomogeneous p α.1)⟩ : HomogPolySpace K n p) = 0 :=
          Subtype.ext h0
        rw [hsub]; exact Submodule.zero_mem _
    have hzero : diffAct α.1 f.1 = 0 := hap hα_in
    rw [diffAct_eq_C_apolarBilinForm] at hzero
    exact MvPolynomial.C_injective (Fin n) K (by simpa using hzero)
  · intro hf α hα
    -- Decompose `α = ∑ p ≤ α.totalDegree, α_p` and show `diffAct α_p f.1 = 0` for each `p`.
    change diffAct α f.1 = 0
    rw [← MvPolynomial.sum_homogeneousComponent α]
    have hsum : ∀ (s : Finset Nat) (g : Nat → MvPolynomial (Fin n) K),
        diffAct (∑ p ∈ s, g p) f.1 = ∑ p ∈ s, diffAct (g p) f.1 := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add_left, ih]
    rw [hsum]
    refine Finset.sum_eq_zero fun p _ => ?_
    let αp : HomogPolySpace K n p :=
      ⟨MvPolynomial.homogeneousComponent p α,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.homogeneousComponent_isHomogeneous p α)⟩
    have hαp : αp ∈ (apolarBilinForm K n p).orthogonal (E p) := hα p
    by_cases hpd : d < p
    · exact (diffAct_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule _ _).mp αp.2)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)).2 hpd
    · have hle : p ≤ d := not_lt.mp hpd
      -- Induct downward on `k = d - p`: if `h ∈ S_k` (`k ≥ 1`) has all `pderiv i h = 0`, then `h = 0` by Euler!
      have hstep : ∀ (k : Nat) (q : Nat), q + k = d →
          ∀ (β : HomogPolySpace K n q), β ∈ (apolarBilinForm K n q).orthogonal (E q) →
          diffAct β.1 f.1 = 0 := by
        intro k
        induction k with
        | zero =>
            intro q hq β hβ
            subst hq
            rw [diffAct_eq_C_apolarBilinForm]
            have hsymm := apolarBilinForm_isSymm (K := K) n q
            rw [hsymm.eq, hβ f hf, map_zero]
        | succ k' ih =>
            intro q hq β hβ
            have hhom := (diffAct_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule _ _).mp β.2)
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)).1
            have hsub : d - q = k' + 1 := by omega
            rw [hsub] at hhom
            have heuler := hhom.sum_X_mul_pderiv
            have hall0 : ∀ i : Fin n, MvPolynomial.pderiv i (diffAct β.1 f.1) = 0 := by
              intro i
              rw [← diffAct_X, ← diffAct_mul]
              let β' : HomogPolySpace K n (q + 1) := ⟨MvPolynomial.X i * β.1, by
                rw [MvPolynomial.mem_homogeneousSubmodule]
                have hm := (MvPolynomial.isHomogeneous_X K i).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp β.2)
                simpa [add_comm] using hm⟩
              exact ih (q + 1) (by omega) β' (hI_closed q i β hβ)
            simp_rw [hall0, mul_zero, Finset.sum_const_zero] at heuler
            have hne : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
            have hC : MvPolynomial.C ((k' + 1 : ℕ) : K) * diffAct β.1 f.1 = 0 := by
              rw [map_natCast, ← nsmul_eq_mul]
              exact heuler.symm
            exact (mul_eq_zero.mp hC).resolve_left (MvPolynomial.C_ne_zero.mpr hne)
      exact hstep (d - p) p (Nat.add_sub_of_le hle) αp hαp

/-- Homogeneous vanishing ideal of `r` points `L : Fin r → Fin n → K` in projective space:
`I(L) = {α | ∀ p, ∀ k, eval (L k) (α.homogeneousComponent p) = 0}`. -/
def pointsVanishingSet {K : Type} [Field K] {n r : Nat} (L : Fin r → Fin n → K) :
    Set (MvPolynomial (Fin n) K) :=
  {α | ∀ p : Nat, ∀ k : Fin r, MvPolynomial.eval (L k) (MvPolynomial.homogeneousComponent p α) = 0}

/-- **DGIJL Corollary 21 (Apolarity for Waring Rank, `dgijl_cor21_apolarity_waring_rank`):**
Over `[Field K] [CharZero K]`, a homogeneous degree-`d` polynomial `f` has weighted Waring rank
`≤ r` if and only if there exist `r` linear forms `L_1, ..., L_r` whose homogeneous vanishing ideal
is apolar to `f`. -/
theorem dgijl_cor21_apolarity_waring_rank {K : Type} [Field K] [CharZero K] {n d r : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    HasWeightedWaringRankLe n d f r ↔
      ∃ L : Fin r → Fin n → K,
        pointsVanishingSet L ⊆ (apolarIdeal f : Set (MvPolynomial (Fin n) K)) := by
  let fH : HomogPolySpace K n d := ⟨f, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hf⟩
  have hpow_mem : ∀ (p : Nat) (v : Fin n → K), (linForm v) ^ p ∈ HomogPolySpace K n p := by
    intro p v
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (linForm_isHomogeneous v).pow p
  have hE_eq : ∀ (L : Fin r → Fin n → K),
      let E : (p : Nat) → Submodule K (HomogPolySpace K n p) := fun p =>
        Submodule.span K (Set.range fun k : Fin r => (⟨(linForm (L k)) ^ p, hpow_mem p (L k)⟩ :
          HomogPolySpace K n p))
      (∀ p i, ∀ g ∈ E (p + 1),
        (⟨MvPolynomial.pderiv i g.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          simpa using ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2).pderiv (i := i)⟩ :
          HomogPolySpace K n p) ∈ E p) ∧
      gradedOrthSet E = pointsVanishingSet L := by
    intro L E
    constructor
    · intro p i g hg
      refine Submodule.span_induction (fun y hy => ?_)
        (by convert Submodule.zero_mem (E p); exact map_zero _)
        (fun x y _ _ hx hy => by convert Submodule.add_mem (E p) hx hy; exact map_add _ _ _)
        (fun c x _ hx => by convert Submodule.smul_mem (E p) c hx; exact Derivation.map_smul _ _ _) hg
      rcases hy with ⟨k, rfl⟩
      have hderiv : (⟨MvPolynomial.pderiv i ((linForm (L k)) ^ (p + 1)), by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            simpa using ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
              (hpow_mem (p + 1) (L k))).pderiv (i := i)⟩ : HomogPolySpace K n p) =
          (((p + 1 : ℕ) : K) * L k i) • ⟨(linForm (L k)) ^ p, hpow_mem p (L k)⟩ := by
        apply Subtype.ext
        change MvPolynomial.pderiv i ((linForm (L k)) ^ (p + 1)) =
          (((p + 1 : ℕ) : K) * L k i) • (linForm (L k)) ^ p
        rw [pderiv_linForm_pow, Nat.add_sub_cancel, MvPolynomial.smul_eq_C_mul]
      rw [hderiv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · ext α
      simp only [gradedOrthSet, pointsVanishingSet, Set.mem_ofPred_eq]
      constructor
      · intro hα p k
        have hmem : (⟨(linForm (L k)) ^ p, hpow_mem p (L k)⟩ : HomogPolySpace K n p) ∈ E p :=
          Submodule.subset_span ⟨k, rfl⟩
        have h0 := hα p _ hmem
        have hsymm := apolarBilinForm_isSymm (K := K) n p
        rw [hsymm.eq, apolarBilinForm_linForm_pow] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
      · intro hα p g hg
        refine Submodule.span_induction (fun y hy => ?_) (by simp)
          (fun x y _ _ hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
          (fun c x _ hx => by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hg
        rcases hy with ⟨k, rfl⟩
        have hsymm := apolarBilinForm_isSymm (K := K) n p
        rw [hsymm.eq, apolarBilinForm_linForm_pow, hα p k, mul_zero]
  constructor
  · rintro ⟨c, L, hf_eq⟩
    refine ⟨L, ?_⟩
    let E : (p : Nat) → Submodule K (HomogPolySpace K n p) := fun p =>
      Submodule.span K (Set.range fun k : Fin r => ⟨(linForm (L k)) ^ p, hpow_mem p (L k)⟩)
    rw [← (hE_eq L).2]
    refine (dgijl_lemma20_apolarity_lemma E (hE_eq L).1 fH).mpr ?_
    have hsum : fH = ∑ k : Fin r, c k • (⟨(linForm (L k)) ^ d, hpow_mem d (L k)⟩ : HomogPolySpace K n d) := by
      apply Subtype.ext
      simp only [fH, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
      exact hf_eq
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro ⟨L, hsub⟩
    let E : (p : Nat) → Submodule K (HomogPolySpace K n p) := fun p =>
      Submodule.span K (Set.range fun k : Fin r => ⟨(linForm (L k)) ^ p, hpow_mem p (L k)⟩)
    rw [← (hE_eq L).2] at hsub
    have hf_in : fH ∈ E d := (dgijl_lemma20_apolarity_lemma E (hE_eq L).1 fH).mp hsub
    rw [Submodule.mem_span_range_iff_exists_fun] at hf_in
    rcases hf_in with ⟨c, hc⟩
    refine ⟨c, L, ?_⟩
    have hval := congrArg Subtype.val hc.symm
    simpa [fH, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] using hval

/-- Compression `f_(∂_0, X_0)` (`Definition 28`) in adapted coordinates `(X_0, ∂_0)` for `n + 1`
variables: writing `f = ∑_{i=0}^d (X_0^i / i!) · f_{d-i}` with `f_j` in `Fin n` variables,
`compressPolyX0 f = ∑_{i=0}^d f_i` maps each monomial `μ` to `(μ 0)! · f.coeff μ · x_1^{μ 1} ... x_n^{μ n}`. -/
noncomputable def compressPolyX0 {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  ∑ μ ∈ f.support,
    MvPolynomial.monomial (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn)
      (((μ 0).factorial : K) * f.coeff μ)

/-- Exact monomial coefficient formula for `compressPolyX0 f` when `f` is homogeneous of degree `d`. -/
theorem coeff_compressPolyX0_of_isHomogeneous {K : Type} [Field K] {n d : Nat}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) (ν : Fin n →₀ Nat) :
    (compressPolyX0 f).coeff ν =
      if ν.degree ≤ d then
        (((d - ν.degree).factorial : ℕ) : K) *
          f.coeff (Finsupp.single (0 : Fin (n + 1)) (d - ν.degree) + Finsupp.mapDomain Fin.succ ν)
      else 0 := by
  classical
  unfold compressPolyX0
  rw [MvPolynomial.coeff_sum]
  have hdeg_split : ∀ μ : Fin (n + 1) →₀ Nat,
      μ.degree = μ 0 + (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).degree := by
    intro μ
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    have h1 : (∑ i ∈ μ.support, μ i) = ∑ i : Fin (n + 1), μ i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    have h2 : (∑ j ∈ (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).support,
        (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) j) = ∑ j : Fin n, μ j.succ :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    rw [h1, h2, Fin.sum_univ_succ]
  have hdeg_of_mem : ∀ μ ∈ f.support, μ.degree = d := by
    intro μ hμ
    have hw := hf (MvPolynomial.mem_support_iff.mp hμ)
    have hsum : Finsupp.weight (1 : Fin (n + 1) → Nat) μ = μ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ) μ = ∑ i ∈ μ.support, μ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hsum.symm.trans hw
  let μ₀ : Fin (n + 1) →₀ Nat :=
    Finsupp.single (0 : Fin (n + 1)) (d - ν.degree) + Finsupp.mapDomain Fin.succ ν
  have hcomap_eq : ∀ μ ∈ f.support,
      Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn = ν ↔ ν.degree ≤ d ∧ μ = μ₀ := by
    intro μ hμ
    have hd := hdeg_of_mem μ hμ
    have hs := hdeg_split μ
    constructor
    · intro hEq
      have hle : ν.degree ≤ d := by rw [← hEq]; omega
      refine ⟨hle, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [μ₀, Finsupp.add_apply, Finsupp.single_eq_same]
        have h0 : Finsupp.mapDomain Fin.succ ν 0 = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
        rw [h0, add_zero, ← hEq]; omega
      · simp only [μ₀, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add,
          Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n)]
        rw [← hEq]; rfl
    · rintro ⟨_, rfl⟩
      ext j
      simp [μ₀, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
  split_ifs with hle
  · by_cases hmem : μ₀ ∈ f.support
    · rw [Finset.sum_eq_single μ₀]
      · have h0 : μ₀ 0 = d - ν.degree := by
          simp only [μ₀, Finsupp.add_apply, Finsupp.single_eq_same]
          have : Finsupp.mapDomain Fin.succ ν 0 = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
          rw [this, add_zero]
        have hc : Finsupp.comapDomain Fin.succ μ₀ (Fin.succ_injective n).injOn = ν :=
          (hcomap_eq μ₀ hmem).mpr ⟨hle, rfl⟩
        simp only [MvPolynomial.coeff_monomial, hc, h0, ↓reduceIte]
        rfl
      · intro μ hμ hne
        have hc : Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn ≠ ν :=
          fun h => hne ((hcomap_eq μ hμ).mp h).2
        simp [MvPolynomial.coeff_monomial, hc]
      · intro hnot; exact absurd hmem hnot
    · have h0 : f.coeff μ₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hc : Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn ≠ ν :=
        fun h => hmem (((hcomap_eq μ hμ).mp h).2 ▸ hμ)
      simp [MvPolynomial.coeff_monomial, hc]
  · refine Finset.sum_eq_zero fun μ hμ => ?_
    have hc : Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn ≠ ν :=
      fun h => hle ((hcomap_eq μ hμ).mp h).1
    simp [MvPolynomial.coeff_monomial, hc]

/-- Total degree of `compressPolyX0 f` is at most `d` when `f.IsHomogeneous d`. -/
theorem totalDegree_compressPolyX0_le {K : Type} [Field K] {n d : Nat}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) :
    (compressPolyX0 f).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun ν hν => ?_
  have hne : (compressPolyX0 f).coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
  rw [coeff_compressPolyX0_of_isHomogeneous hf] at hne
  by_contra hgt
  have hnot : ¬ ν.degree ≤ d := by
    have hsum : ν.sum (fun _ k => k) = ν.degree := rfl
    omega
  simp [hnot] at hne

/-- Homogenization map `homogX0Map p` from `K[x_1, ..., x_n]` into `HomogPolySpace K (n + 1) p`
sending `∑ α_j ↦ ∑ X_0^{p - j} α_j` on terms of degree `≤ p`. -/
noncomputable def homogX0Map {K : Type} [Field K] {n : Nat} (p : Nat)
    (α' : MvPolynomial (Fin n) K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ β ∈ α'.support,
    if β.degree ≤ p then
      MvPolynomial.monomial (Finsupp.single (0 : Fin (n + 1)) (p - β.degree) +
        Finsupp.mapDomain Fin.succ β) (α'.coeff β)
    else 0

/-- Exact monomial coefficient formula for `homogX0Map p α'`. -/
theorem coeff_homogX0Map {K : Type} [Field K] {n : Nat} (p : Nat)
    (α' : MvPolynomial (Fin n) K) (μ : Fin (n + 1) →₀ Nat) :
    (homogX0Map p α').coeff μ =
      if μ.degree = p then α'.coeff (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn)
      else 0 := by
  classical
  unfold homogX0Map
  rw [MvPolynomial.coeff_sum]
  let β₀ : Fin n →₀ Nat := Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn
  have hdeg_split : μ.degree = μ 0 + β₀.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    have h1 : (∑ i ∈ μ.support, μ i) = ∑ i : Fin (n + 1), μ i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    have h2 : (∑ j ∈ β₀.support, β₀ j) = ∑ j : Fin n, μ j.succ :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    rw [h1, h2, Fin.sum_univ_succ]
  have hmatch : ∀ β : Fin n →₀ Nat, β.degree ≤ p →
      (Finsupp.single (0 : Fin (n + 1)) (p - β.degree) + Finsupp.mapDomain Fin.succ β = μ ↔
        μ.degree = p ∧ β = β₀) := by
    intro β hβp
    constructor
    · intro heq
      have hβeq : β = β₀ := by
        ext j
        have := congrArg (fun f => f j.succ) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add,
          Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n)] at this
        exact this
      have h0 := congrArg (fun f => f 0) heq
      have hmap0 : Finsupp.mapDomain Fin.succ β 0 = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hmap0, add_zero] at h0
      rw [hβeq] at h0 hβp
      exact ⟨by omega, hβeq⟩
    · rintro ⟨hdeg, rfl⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hmap0 : Finsupp.mapDomain Fin.succ β₀ 0 = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hmap0, add_zero]
        omega
      · simp [β₀, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
  split_ifs with hdeg
  · have hβ₀_le : β₀.degree ≤ p := by omega
    by_cases hmem : β₀ ∈ α'.support
    · rw [Finset.sum_eq_single β₀]
      · simp only [hβ₀_le, ↓reduceIte, MvPolynomial.coeff_monomial]
        simp only [((hmatch β₀ hβ₀_le).mpr ⟨hdeg, rfl⟩), ↓reduceIte]
        rfl
      · intro β _ hne
        split_ifs with hβp
        · have hne' : Finsupp.single (0 : Fin (n + 1)) (p - β.degree) +
              Finsupp.mapDomain Fin.succ β ≠ μ := fun h => hne ((hmatch β hβp).mp h).2
          rw [MvPolynomial.coeff_monomial]; simp only [hne', ↓reduceIte]
        · simp
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun β hβ => ?_
      split_ifs with hβp
      · have hne' : Finsupp.single (0 : Fin (n + 1)) (p - β.degree) +
            Finsupp.mapDomain Fin.succ β ≠ μ :=
          fun h => hmem (((hmatch β hβp).mp h).2 ▸ hβ)
        rw [MvPolynomial.coeff_monomial]; simp only [hne', ↓reduceIte]
      · simp
  · refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with hβp
    · have hne' : Finsupp.single (0 : Fin (n + 1)) (p - β.degree) +
          Finsupp.mapDomain Fin.succ β ≠ μ := fun h => hdeg ((hmatch β hβp).mp h).1
      rw [MvPolynomial.coeff_monomial]; simp only [hne', ↓reduceIte]
    · simp

/-- `homogX0Map p α'` is homogeneous of degree `p`. -/
theorem homogX0Map_isHomogeneous {K : Type} [Field K] {n : Nat} (p : Nat)
    (α' : MvPolynomial (Fin n) K) :
    (homogX0Map p α').IsHomogeneous p := by
  intro μ hμ
  rw [coeff_homogX0Map] at hμ
  have hdeg : μ.degree = p := by
    by_contra hne; simp [hne] at hμ
  have hsum : Finsupp.weight (1 : Fin (n + 1) → Nat) μ = μ.degree := by
    change Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ) μ = ∑ i ∈ μ.support, μ i
    rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  exact hsum.trans hdeg

/-- `homogX0Map (p + 1) α' = X 0 * homogX0Map p α'` for `α'.totalDegree ≤ p`. -/
theorem homogX0Map_succ_eq_X0_mul {K : Type} [Field K] {n : Nat} (p : Nat)
    {α' : MvPolynomial (Fin n) K} (hdeg : α'.totalDegree ≤ p) :
    homogX0Map (p + 1) α' = MvPolynomial.X (0 : Fin (n + 1)) * homogX0Map p α' := by
  classical
  ext μ
  rw [coeff_homogX0Map]
  have hX0 : (MvPolynomial.X (0 : Fin (n + 1)) * homogX0Map p α').coeff μ =
      if 1 ≤ μ 0 then (homogX0Map p α').coeff (μ - Finsupp.single (0 : Fin (n + 1)) 1) else 0 := by
    have hX : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin (n + 1)) 1) 1 := rfl
    conv_lhs => rw [hX, MvPolynomial.as_sum (homogX0Map p α'), Finset.mul_sum, MvPolynomial.coeff_sum]
    split_ifs with h1
    · let ν₀ := μ - Finsupp.single (0 : Fin (n + 1)) 1
      have hν₀ : Finsupp.single (0 : Fin (n + 1)) 1 + ν₀ = μ := by
        ext i; by_cases hi : i = 0
        · subst hi; simp [ν₀]; omega
        · simp [ν₀, hi]
      by_cases hmem : ν₀ ∈ (homogX0Map p α').support
      · rw [Finset.sum_eq_single ν₀]
        · rw [MvPolynomial.monomial_mul_monomial, one_mul, hν₀, MvPolynomial.coeff_monomial]; simp; rfl
        · intro ν _ hne
          rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
          have hne' : Finsupp.single (0 : Fin (n + 1)) 1 + ν ≠ μ := by
            intro heq; apply hne
            have := congrArg (fun x => x - Finsupp.single (0 : Fin (n + 1)) 1) heq
            simpa [ν₀] using this
          simp [hne']
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun ν hν => ?_
        rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        have hne' : Finsupp.single (0 : Fin (n + 1)) 1 + ν ≠ μ := by
          intro heq
          have : ν = ν₀ := by
            have := congrArg (fun x => x - Finsupp.single (0 : Fin (n + 1)) 1) heq
            simpa [ν₀] using this
          exact hmem (this ▸ hν)
        simp [hne']
    · refine Finset.sum_eq_zero fun ν _ => ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.single (0 : Fin (n + 1)) 1 + ν ≠ μ := by
        intro heq; have h0 := congrArg (fun f => f 0) heq; simp at h0; omega
      simp [hne']
  rw [hX0]
  split_ifs with hμ h1 h1'
  · rw [coeff_homogX0Map]
    have hdeg_sub : (μ - Finsupp.single (0 : Fin (n + 1)) 1).degree = p := by
      have hsum : (μ - Finsupp.single (0 : Fin (n + 1)) 1).degree + 1 = μ.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        have hA : (∑ i ∈ (μ - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ Nat).support,
            (μ - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ Nat) i) =
            ∑ i : Fin (n + 1), (μ - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ Nat) i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        have hB : (∑ i ∈ μ.support, μ i) = ∑ i : Fin (n + 1), μ i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [hA, hB, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), tsub_zero]
        omega
      omega
    have hcom : Finsupp.comapDomain Fin.succ (μ - Finsupp.single (0 : Fin (n + 1)) 1)
        (Fin.succ_injective n).injOn =
        Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn := by
      ext j; simp [Fin.succ_ne_zero j]
    simp [hdeg_sub, hcom]
  · -- `μ.degree = p + 1` and `μ 0 = 0`, so `(comapDomain Fin.succ μ).degree = p + 1 > p ≥ α'.totalDegree`!
    have hβ_deg : (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).degree = p + 1 := by
      rw [Finsupp.degree_apply]
      have h2 : (∑ j ∈ (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).support,
          (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) j) = ∑ j : Fin n, μ j.succ :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
      have h1' : μ.degree = μ 0 + ∑ j : Fin n, μ j.succ := by
        rw [Finsupp.degree_apply]
        have := Finset.sum_subset (Finset.subset_univ μ.support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [this, Fin.sum_univ_succ]
      omega
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    change (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).degree ≤ α'.totalDegree at hle
    omega
  · rw [coeff_homogX0Map]
    have hne_deg : (μ - Finsupp.single (0 : Fin (n + 1)) 1).degree ≠ p := by
      intro heq
      apply hμ
      rw [Finsupp.degree_apply] at heq ⊢
      have hA : (∑ i ∈ (μ - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ Nat).support,
          (μ - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ Nat) i) =
          ∑ i : Fin (n + 1), (μ - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ Nat) i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      have hB : (∑ i ∈ μ.support, μ i) = ∑ i : Fin (n + 1), μ i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      rw [hA, Fin.sum_univ_succ] at heq
      rw [hB, Fin.sum_univ_succ]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), tsub_zero] at heq
      omega
    simp [hne_deg]
  · rfl

/-- `homogX0Map (p + 1) (X j * α') = X j.succ * homogX0Map p α'` for `α'.totalDegree ≤ p`. -/
theorem homogX0Map_succ_X_mul {K : Type} [Field K] {n : Nat} (p : Nat) (j : Fin n)
    {α' : MvPolynomial (Fin n) K} :
    homogX0Map (p + 1) (MvPolynomial.X j * α') =
      MvPolynomial.X j.succ * homogX0Map p α' := by
  classical
  ext μ
  rw [coeff_homogX0Map]
  have hXmul : ∀ (m : Nat) (i : Fin m) (q : MvPolynomial (Fin m) K) (ν : Fin m →₀ Nat),
      (MvPolynomial.X i * q).coeff ν =
        if 1 ≤ ν i then q.coeff (ν - Finsupp.single i 1) else 0 := by
    intro m i q ν
    have hX : (MvPolynomial.X i : MvPolynomial (Fin m) K) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
    conv_lhs => rw [hX, MvPolynomial.as_sum q, Finset.mul_sum, MvPolynomial.coeff_sum]
    split_ifs with h1
    · let ν₀ := ν - Finsupp.single i 1
      have hν₀ : Finsupp.single i 1 + ν₀ = ν := by
        ext t; by_cases ht : t = i
        · subst ht; simp [ν₀]; omega
        · simp [ν₀, ht]
      by_cases hmem : ν₀ ∈ q.support
      · rw [Finset.sum_eq_single ν₀]
        · rw [MvPolynomial.monomial_mul_monomial, one_mul, hν₀, MvPolynomial.coeff_monomial]; simp; rfl
        · intro τ _ hne
          rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
          have hne' : Finsupp.single i 1 + τ ≠ ν := by
            intro heq; apply hne
            have := congrArg (fun x => x - Finsupp.single i 1) heq
            simpa [ν₀] using this
          simp [hne']
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        have hne' : Finsupp.single i 1 + τ ≠ ν := by
          intro heq
          have : τ = ν₀ := by
            have := congrArg (fun x => x - Finsupp.single i 1) heq
            simpa [ν₀] using this
          exact hmem (this ▸ hτ)
        simp [hne']
    · refine Finset.sum_eq_zero fun τ _ => ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.single i 1 + τ ≠ ν := by
        intro heq; have h0 := congrArg (fun f => f i) heq; simp at h0; omega
      simp [hne']
  rw [hXmul, hXmul]
  have h1iff : (1 ≤ (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) j) ↔ (1 ≤ μ j.succ) :=
    Iff.rfl
  simp_rw [h1iff]
  split_ifs with hdeg h1
  · rw [coeff_homogX0Map]
    have hdeg_sub : (μ - Finsupp.single j.succ 1).degree = p := by
      have hA : (μ - Finsupp.single j.succ 1).degree + 1 = μ.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        have h1s : (∑ i ∈ (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat).support,
            (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat) i) =
            ∑ i : Fin (n + 1), (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat) i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        have h2s : (∑ i ∈ μ.support, μ i) = ∑ i : Fin (n + 1), μ i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [h1s, h2s, ← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ)]
        have her : ∑ i ∈ Finset.univ.erase j.succ,
              (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat) i =
            ∑ i ∈ Finset.univ.erase j.succ, μ i :=
          Finset.sum_congr rfl fun i hi => by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), tsub_zero]
        rw [her]; simp; omega
      omega
    have hcom : Finsupp.comapDomain Fin.succ (μ - Finsupp.single j.succ 1) (Fin.succ_injective n).injOn =
        Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn - Finsupp.single j 1 := by
      ext t
      by_cases ht : t = j
      · subst ht; simp
      · simp [ht, (Fin.succ_injective n).ne ht]
    simp [hdeg_sub, hcom]
  · rfl
  · rw [coeff_homogX0Map]
    have hne_deg : (μ - Finsupp.single j.succ 1).degree ≠ p := by
      intro heq
      apply hdeg
      have hA : (μ - Finsupp.single j.succ 1).degree + 1 = μ.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        have h1s : (∑ i ∈ (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat).support,
            (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat) i) =
            ∑ i : Fin (n + 1), (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat) i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        have h2s : (∑ i ∈ μ.support, μ i) = ∑ i : Fin (n + 1), μ i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [h1s, h2s, ← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ)]
        have her : ∑ i ∈ Finset.univ.erase j.succ,
              (μ - Finsupp.single j.succ 1 : Fin (n + 1) →₀ Nat) i =
            ∑ i ∈ Finset.univ.erase j.succ, μ i :=
          Finset.sum_congr rfl fun i hi => by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), tsub_zero]
        rw [her]; simp; omega
      omega
    simp [hne_deg]
  · rfl

/-- Dehomogenization at `X_0 = 1`: evaluates `X 0 ↦ 1, X j.succ ↦ X j`. -/
noncomputable def dehomogX0 {K : Type} [Field K] {n : Nat} :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin n) K) (fun j => MvPolynomial.X j))

/-- The subspace `T'_{≤ p}` of polynomials in `Fin n` of total degree `≤ p`. -/
noncomputable def degLePolySubspace (K : Type) [Field K] (n p : Nat) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := {α' | α'.totalDegree ≤ p}
  add_mem' {a b} ha hb := le_trans (MvPolynomial.totalDegree_add a b) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := le_trans (MvPolynomial.totalDegree_smul_le c a) ha

/-- Linear equivalence `homogX0Equiv K n p : degLePolySubspace K n p ≃ₗ[K] HomogPolySpace K (n + 1) p`. -/
noncomputable def homogX0Equiv (K : Type) [Field K] (n p : Nat) :
    degLePolySubspace K n p ≃ₗ[K] HomogPolySpace K (n + 1) p := by
  classical
  have hdehom_mono : ∀ (μ : Fin (n + 1) →₀ Nat) (c : K),
      dehomogX0 (MvPolynomial.monomial μ c) =
        MvPolynomial.monomial (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) c := by
    intro μ c
    rw [MvPolynomial.monomial_eq, map_mul]
    simp only [dehomogX0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    let val : Fin (n + 1) → MvPolynomial (Fin n) K :=
      Fin.cases (1 : MvPolynomial (Fin n) K) (fun j => MvPolynomial.X j)
    have hprod : MvPolynomial.aeval val
        (Finsupp.prod μ fun i k => (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ k) =
        MvPolynomial.monomial (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) 1 := by
      rw [Finsupp.prod, map_prod]
      have hterm : ∀ i : Fin (n + 1), MvPolynomial.aeval val
          ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ μ i) = val i ^ μ i := fun i => by
        rw [map_pow, MvPolynomial.aeval_X]
      simp_rw [hterm]
      have hfull : (∏ i ∈ μ.support, val i ^ μ i) = ∏ i : Fin (n + 1), val i ^ μ i :=
        Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
      rw [hfull, Fin.prod_univ_succ]
      simp only [val, Fin.cases_zero, one_pow, one_mul, Fin.cases_succ]
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      exact (Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => by
        have h0 : (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) j = 0 :=
          Finsupp.notMem_support_iff.mp hj
        change μ j.succ = 0 at h0
        rw [h0, pow_zero])).symm
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  have hdehom_deg : ∀ α : HomogPolySpace K (n + 1) p, (dehomogX0 α.1).totalDegree ≤ p := by
    intro α
    rw [MvPolynomial.as_sum α.1, map_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun μ hμ => ?_)
    rw [hdehom_mono]
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    have hμdeg : μ.degree = p := by
      have hw := (MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2 (MvPolynomial.mem_support_iff.mp hμ)
      have hsum : Finsupp.weight (1 : Fin (n + 1) → Nat) μ = μ.degree := by
        change Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ) μ = ∑ i ∈ μ.support, μ i
        rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
      exact hsum.symm.trans hw
    have hle : (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).sum (fun _ k => k) ≤ μ.degree := by
      have h1 : (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).sum (fun _ k => k) =
          ∑ j : Fin n, μ j.succ := by
        let νc := Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn
        change (∑ j ∈ νc.support, νc j) = ∑ j : Fin n, μ j.succ
        exact Finset.sum_subset (Finset.subset_univ νc.support) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
      have h2 : μ.degree = μ 0 + ∑ j : Fin n, μ j.succ := by
        rw [Finsupp.degree_apply]
        have := Finset.sum_subset (Finset.subset_univ μ.support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [this, Fin.sum_univ_succ]
      omega
    change (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).sum (fun _ k => k) ≤ p
    omega
  refine
    { toFun := fun α' => ⟨homogX0Map p α'.1,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (homogX0Map_isHomogeneous p α'.1)⟩
      invFun := fun α => ⟨dehomogX0 α.1, hdehom_deg α⟩
      map_add' := fun a b => by
        apply Subtype.ext
        ext μ
        have hadd : (homogX0Map p a.1 + homogX0Map p b.1).coeff μ =
            (homogX0Map p a.1).coeff μ + (homogX0Map p b.1).coeff μ := by
          rw [AddMonoidAlgebra.coeff_add]; rfl
        have hadd2 : (a.1 + b.1).coeff (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) =
            a.1.coeff (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) +
            b.1.coeff (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) := by
          rw [AddMonoidAlgebra.coeff_add]; rfl
        change (homogX0Map p (a.1 + b.1)).coeff μ = (homogX0Map p a.1 + homogX0Map p b.1).coeff μ
        rw [hadd, coeff_homogX0Map, coeff_homogX0Map, coeff_homogX0Map, hadd2]
        split_ifs <;> simp
      map_smul' := fun c a => by
        apply Subtype.ext
        ext μ
        change (homogX0Map p (c • a.1)).coeff μ = (c • homogX0Map p a.1).coeff μ
        rw [MvPolynomial.coeff_smul, coeff_homogX0Map, coeff_homogX0Map, MvPolynomial.coeff_smul]
        split_ifs <;> simp
      left_inv := fun a => by
        apply Subtype.ext
        change dehomogX0 (homogX0Map p a.1) = a.1
        unfold homogX0Map
        conv_lhs => rw [map_sum]
        conv_rhs => rw [MvPolynomial.as_sum a.1]
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hβp : β.degree ≤ p := le_trans (MvPolynomial.le_totalDegree hβ) a.2
        simp only [hβp, ↓reduceIte]
        rw [hdehom_mono]
        refine congrArg (fun e => MvPolynomial.monomial e (a.1.coeff β)) ?_
        ext j
        simp [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
      right_inv := fun α => by
        apply Subtype.ext
        change homogX0Map p (dehomogX0 α.1) = α.1
        ext μ
        rw [coeff_homogX0Map]
        by_cases hdeg : μ.degree = p
        · simp only [hdeg, ↓reduceIte]
          conv_lhs => rw [MvPolynomial.as_sum α.1, map_sum, MvPolynomial.coeff_sum]
          have hdeg_mem : ∀ ν ∈ α.1.support, ν.degree = p := by
            intro ν hν
            have hw := (MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2 (MvPolynomial.mem_support_iff.mp hν)
            have hsum : Finsupp.weight (1 : Fin (n + 1) → Nat) ν = ν.degree := by
              change Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ) ν = ∑ i ∈ ν.support, ν i
              rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
            exact hsum.symm.trans hw
          have heq_iff : ∀ ν ∈ α.1.support,
              Finsupp.comapDomain Fin.succ ν (Fin.succ_injective n).injOn =
                Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn ↔ ν = μ := by
            intro ν hν
            constructor
            · intro hc
              have hνd := hdeg_mem ν hν
              ext i
              refine Fin.cases ?_ (fun j => congrArg (fun f => f j) hc) i
              have h1 : ν.degree = ν 0 + ∑ j : Fin n, ν j.succ := by
                rw [Finsupp.degree_apply]
                have := Finset.sum_subset (Finset.subset_univ ν.support)
                  (fun t _ ht => Finsupp.notMem_support_iff.mp ht)
                rw [this, Fin.sum_univ_succ]
              have h2 : μ.degree = μ 0 + ∑ j : Fin n, μ j.succ := by
                rw [Finsupp.degree_apply]
                have := Finset.sum_subset (Finset.subset_univ μ.support)
                  (fun t _ ht => Finsupp.notMem_support_iff.mp ht)
                rw [this, Fin.sum_univ_succ]
              have hjs : ∑ j : Fin n, ν j.succ = ∑ j : Fin n, μ j.succ :=
                Finset.sum_congr rfl fun j _ => congrArg (fun f => f j) hc
              omega
            · rintro rfl; rfl
          by_cases hμ : μ ∈ α.1.support
          · rw [Finset.sum_eq_single μ]
            · rw [hdehom_mono, MvPolynomial.coeff_monomial]; simp
            · intro ν hν hne
              rw [hdehom_mono, MvPolynomial.coeff_monomial]
              have hne' := mt (heq_iff ν hν).mp hne
              simp [hne']
            · intro hnot; exact absurd hμ hnot
          · rw [MvPolynomial.notMem_support_iff.mp hμ]
            refine Finset.sum_eq_zero fun ν hν => ?_
            rw [hdehom_mono, MvPolynomial.coeff_monomial]
            have hne' : Finsupp.comapDomain Fin.succ ν (Fin.succ_injective n).injOn ≠
                Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn :=
              fun h => hμ (((heq_iff ν hν).mp h) ▸ hν)
            simp [hne']
        · simp only [hdeg, ↓reduceIte]
          symm
          by_contra hne
          have hw := (MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2 hne
          have hsum : Finsupp.weight (1 : Fin (n + 1) → Nat) μ = μ.degree := by
            change Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ) μ = ∑ i ∈ μ.support, μ i
            rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
          exact hdeg (hsum.symm.trans hw) }

/-- Linear map `α' ↦ diffAct α' f_comp` whose range is the compressed partial-derivative space
`T' · f_(∂_0, X_0)` (`Definition 28`). -/
noncomputable def diffActRightLin {K : Type} [Field K] {n : Nat}
    (g : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K where
  toFun α := diffAct α g
  map_add' α β := diffAct_add_left α β g
  map_smul' c α := by
    change diffAct (c • α) g = c • diffAct α g
    rw [MvPolynomial.smul_eq_C_mul, diffAct_C_mul_left, MvPolynomial.smul_eq_C_mul]

/-- Compressed partial derivative space `T' · f_(∂_0, X_0)` (`Definition 28`). -/
noncomputable def compressedDerivSpace {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin (n + 1)) K) : Submodule K (MvPolynomial (Fin n) K) :=
  LinearMap.range (diffActRightLin (compressPolyX0 f))

/-- Key identity connecting homogenized operators `homogX0Map p α'` acting on homogeneous `f` with
`α'` acting on the compression `compressPolyX0 f`. -/
theorem factorial_mul_coeff_diffAct_homogX0 {K : Type} [Field K] {n d p : Nat}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d)
    {α' : MvPolynomial (Fin n) K} (hα' : α'.totalDegree ≤ p)
    (γ : Fin (n + 1) →₀ Nat) (hγdeg : γ.degree + p = d) :
    (((γ 0).factorial : ℕ) : K) * (diffAct (homogX0Map p α') f).coeff γ =
      (diffAct α' (compressPolyX0 f)).coeff
        (Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn) := by
  classical
  let γ' : Fin n →₀ Nat := Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn
  have hγ_split : γ.degree = γ 0 + γ'.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    have h1 : (∑ i ∈ γ.support, γ i) = ∑ i : Fin (n + 1), γ i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    have h2 : (∑ j ∈ γ'.support, γ' j) = ∑ j : Fin n, γ j.succ :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    rw [h1, h2, Fin.sum_univ_succ]
  rw [coeff_diffAct, coeff_diffAct, Finset.mul_sum]
  let emb : (Fin n →₀ Nat) → (Fin (n + 1) →₀ Nat) := fun β =>
    Finsupp.single (0 : Fin (n + 1)) (p - β.degree) + Finsupp.mapDomain Fin.succ β
  have hemb_inj : Function.Injective emb := by
    intro β₁ β₂ heq
    ext j
    have := congrArg (fun x => x j.succ) heq
    simpa [emb, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j] using this
  have hsupp : (homogX0Map p α').support = α'.support.image emb := by
    ext μ
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image, coeff_homogX0Map]
    constructor
    · intro hne
      have hdeg : μ.degree = p := by by_contra h; simp [h] at hne
      simp only [hdeg, ↓reduceIte] at hne
      refine ⟨Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn, hne, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0 : Finsupp.mapDomain Fin.succ
            (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) 0 = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
        have hsp : μ.degree = μ 0 + (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).degree := by
          rw [Finsupp.degree_apply, Finsupp.degree_apply]
          have h1 : (∑ t ∈ μ.support, μ t) = ∑ t : Fin (n + 1), μ t :=
            Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => Finsupp.notMem_support_iff.mp ht)
          have h2 : (∑ j ∈ (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn).support,
              (Finsupp.comapDomain Fin.succ μ (Fin.succ_injective n).injOn) j) = ∑ j : Fin n, μ j.succ :=
            Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
          rw [h1, h2, Fin.sum_univ_succ]
        simp only [emb, Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero]
        omega
      · simp [emb, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
    · rintro ⟨β, hβ, rfl⟩
      have hβp : β.degree ≤ p := le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hβ)) hα'
      have hdeg : (emb β).degree = p := by
        rw [Finsupp.degree_apply]
        have h1 : (∑ t ∈ (emb β).support, (emb β) t) = ∑ t : Fin (n + 1), (emb β) t :=
          Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => Finsupp.notMem_support_iff.mp ht)
        rw [h1, Fin.sum_univ_succ]
        have h0 : Finsupp.mapDomain Fin.succ β 0 = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
        have hsucc : ∑ j : Fin n, (emb β) j.succ = β.degree := by
          have h2 : ∀ j : Fin n, (emb β) j.succ = β j := fun j => by
            simp [emb, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
          simp_rw [h2]
          rw [Finsupp.degree_apply]
          exact (Finset.sum_subset (Finset.subset_univ β.support)
            (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
        simp only [emb, Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero] at hsucc ⊢
        rw [hsucc]; omega
      have hcom : Finsupp.comapDomain Fin.succ (emb β) (Fin.succ_injective n).injOn = β := by
        ext j; simp [emb, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
      simp [hdeg, hcom, hβ]
  rw [hsupp, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβp : β.degree ≤ p := le_trans (MvPolynomial.le_totalDegree hβ) hα'
  have hdeg_emb : (emb β).degree = p := by
    rw [Finsupp.degree_apply]
    have h1 : (∑ t ∈ (emb β).support, (emb β) t) = ∑ t : Fin (n + 1), (emb β) t :=
      Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => Finsupp.notMem_support_iff.mp ht)
    rw [h1, Fin.sum_univ_succ]
    have h0 : Finsupp.mapDomain Fin.succ β 0 = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
    have hsucc : ∑ j : Fin n, (emb β) j.succ = β.degree := by
      have h2 : ∀ j : Fin n, (emb β) j.succ = β j := fun j => by
        simp [emb, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
      simp_rw [h2]
      rw [Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ β.support)
        (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
    simp only [emb, Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero] at hsucc ⊢
    rw [hsucc]; omega
  have hcom_emb : Finsupp.comapDomain Fin.succ (emb β) (Fin.succ_injective n).injOn = β := by
    ext j; simp [emb, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
  rw [coeff_homogX0Map]
  simp only [hdeg_emb, ↓reduceIte]
  rw [hcom_emb, coeff_compressPolyX0_of_isHomogeneous hf]
  have hsum_deg : (γ' + β).degree = γ'.degree + β.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.degree_apply]
    have h1 : (∑ j ∈ (γ' + β).support, (γ' + β) j) = ∑ j : Fin n, (γ' j + β j) := by
      calc (∑ j ∈ (γ' + β).support, (γ' + β) j)
          = ∑ j : Fin n, (γ' + β) j :=
              Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
        _ = ∑ j : Fin n, (γ' j + β j) :=
              Finset.sum_congr rfl fun j _ => Finsupp.add_apply _ _ j
    have h2 : (∑ j ∈ γ'.support, γ' j) = ∑ j : Fin n, γ' j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    have h3 : (∑ j ∈ β.support, β j) = ∑ j : Fin n, β j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    rw [h1, h2, h3, Finset.sum_add_distrib]
  have hle_d : (Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn + β).degree ≤ d := by
    change (γ' + β).degree ≤ d; omega
  simp only [hle_d, ↓reduceIte]
  have hexp_eq : γ + emb β =
      Finsupp.single (0 : Fin (n + 1)) (d - (γ' + β).degree) + Finsupp.mapDomain Fin.succ (γ' + β) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0a : Finsupp.mapDomain Fin.succ β 0 = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
      have h0b : Finsupp.mapDomain Fin.succ (γ' + β) 0 = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
      simp only [emb, Finsupp.add_apply, Finsupp.single_eq_same, h0a, h0b, add_zero]
      omega
    · simp [emb, γ', Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
  rw [hexp_eq, Fin.prod_univ_succ]
  have h0emb : emb β 0 = p - β.degree := by
    have h0a : Finsupp.mapDomain Fin.succ β 0 = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj
    simp [emb, h0a]
  have hprod_succ : (∏ j : Fin n, (γ j.succ + emb β j.succ).descFactorial (emb β j.succ)) =
      ∏ j : Fin n, (γ' j + β j).descFactorial (β j) :=
    Finset.prod_congr rfl fun j _ => by
      simp [emb, γ', Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n), Fin.succ_ne_zero j]
  rw [h0emb, hprod_succ]
  have hfac_eq : (γ 0).factorial * (γ 0 + (p - β.degree)).descFactorial (p - β.degree) =
      (d - (γ' + β).degree).factorial := by
    have h1 := Nat.factorial_mul_descFactorial (n := γ 0 + (p - β.degree)) (k := p - β.degree)
      (Nat.le_add_left _ _)
    have hsub : γ 0 + (p - β.degree) - (p - β.degree) = γ 0 := Nat.add_sub_cancel _ _
    have htot : γ 0 + (p - β.degree) = d - (γ' + β).degree := by omega
    rw [hsub] at h1
    exact h1.trans (congrArg Nat.factorial htot)
  have hfacK : (((γ 0).factorial : ℕ) : K) * (((γ 0 + (p - β.degree)).descFactorial (p - β.degree) : ℕ) : K) =
      (((d - (γ' + β).degree).factorial : ℕ) : K) := by
    rw [← Nat.cast_mul, hfac_eq]
  rw [Nat.cast_mul]
  change (((γ 0).factorial : ℕ) : K) *
      (α'.coeff β * ((((γ 0 + (p - β.degree)).descFactorial (p - β.degree) : ℕ) : K) *
        ((∏ j : Fin n, (γ' j + β j).descFactorial (β j) : ℕ) : K)) *
        f.coeff (Finsupp.single 0 (d - (γ' + β).degree) + Finsupp.mapDomain Fin.succ (γ' + β))) =
    α'.coeff β * ((∏ j : Fin n, (γ' j + β j).descFactorial (β j) : ℕ) : K) *
      ((((d - (γ' + β).degree).factorial : ℕ) : K) *
        f.coeff (Finsupp.single 0 (d - (γ' + β).degree) + Finsupp.mapDomain Fin.succ (γ' + β)))
  calc (((γ 0).factorial : ℕ) : K) *
        (α'.coeff β * ((((γ 0 + (p - β.degree)).descFactorial (p - β.degree) : ℕ) : K) *
          ((∏ j : Fin n, (γ' j + β j).descFactorial (β j) : ℕ) : K)) *
          f.coeff (Finsupp.single 0 (d - (γ' + β).degree) + Finsupp.mapDomain Fin.succ (γ' + β)))
      = α'.coeff β * ((∏ j : Fin n, (γ' j + β j).descFactorial (β j) : ℕ) : K) *
        ((((γ 0).factorial : ℕ) : K) *
          (((γ 0 + (p - β.degree)).descFactorial (p - β.degree) : ℕ) : K) *
          f.coeff (Finsupp.single 0 (d - (γ' + β).degree) + Finsupp.mapDomain Fin.succ (γ' + β))) := by ring
    _ = α'.coeff β * ((∏ j : Fin n, (γ' j + β j).descFactorial (β j) : ℕ) : K) *
        ((((d - (γ' + β).degree).factorial : ℕ) : K) *
          f.coeff (Finsupp.single 0 (d - (γ' + β).degree) + Finsupp.mapDomain Fin.succ (γ' + β))) := by
        rw [hfacK]

/-- **DGIJL Lemma 30 (`dgijl_lemma30_compressed_apolar_ideal`):**
For any homogeneous degree-`d` polynomial `f ∈ HomogPolySpace K (n + 1) d` over `[Field K]
[CharZero K]`, homogenizing `Ann(compressPolyX0 f)` yields a graded homogeneous ideal
`I_p ≤ HomogPolySpace K (n + 1) p` that is apolar to `f` (`∀ p, ∀ α ∈ I_p, diffAct α f = 0`)
and has constant Hilbert function `finrank (T_p / I_p) = finrank (compressedDerivSpace f)` for
every `p ≥ d`. -/
theorem dgijl_lemma30_compressed_apolar_ideal {K : Type} [Field K] [CharZero K] {n d : Nat}
    (f : HomogPolySpace K (n + 1) d) :
    ∃ I : (p : Nat) → Submodule K (HomogPolySpace K (n + 1) p),
      -- (1) Closed under multiplication by all variables `X 0, ..., X n` (homogeneous ideal)
      (∀ p : Nat, ∀ i : Fin (n + 1), ∀ α ∈ I p,
        (⟨MvPolynomial.X i * α.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have hm := (MvPolynomial.isHomogeneous_X K i).mul ((MvPolynomial.mem_homogeneousSubmodule _ _).mp α.2)
          simpa [add_comm] using hm⟩ : HomogPolySpace K (n + 1) (p + 1)) ∈ I (p + 1)) ∧
      -- (2) Apolar to `f` in every degree `p`
      (∀ p : Nat, ∀ α ∈ I p, diffAct α.1 f.1 = 0) ∧
      -- (3) Constant Hilbert polynomial equal to the compressed size `dim (T' · f_(∂_0, X_0))` for `p ≥ d`
      (∀ p : Nat, d ≤ p →
        Module.finrank K (HomogPolySpace K (n + 1) p ⧸ I p) =
          Module.finrank K (compressedDerivSpace f.1)) := by
  classical
  let fComp : MvPolynomial (Fin n) K := compressPolyX0 f.1
  let J : Submodule K (MvPolynomial (Fin n) K) := LinearMap.ker (diffActRightLin fComp)
  let I : (p : Nat) → Submodule K (HomogPolySpace K (n + 1) p) := fun p =>
    (J.comap (degLePolySubspace K n p).subtype).map (homogX0Equiv K n p).toLinearMap
  refine ⟨I, ?_, ?_, ?_⟩
  · -- (1) Homogeneous ideal closure
    intro p i α hα
    rcases Submodule.mem_map.mp hα with ⟨α', hα'J, rfl⟩
    have hα'_ann : diffAct α'.1 fComp = 0 := hα'J
    refine Fin.cases ?_ (fun j => ?_) i
    · have hmem_deg : α'.1 ∈ degLePolySubspace K n (p + 1) := le_trans α'.2 (Nat.le_succ p)
      refine Submodule.mem_map.mpr ⟨⟨α'.1, hmem_deg⟩, hα'_ann, ?_⟩
      apply Subtype.ext
      change homogX0Map (p + 1) α'.1 = MvPolynomial.X (0 : Fin (n + 1)) * homogX0Map p α'.1
      exact homogX0Map_succ_eq_X0_mul p α'.2
    · have hmem_deg : MvPolynomial.X j * α'.1 ∈ degLePolySubspace K n (p + 1) := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hX : (MvPolynomial.X j : MvPolynomial (Fin n) K).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_X (R := K) j).le
        have hαle : α'.1.totalDegree ≤ p := α'.2
        omega
      have hmem_J : diffAct (MvPolynomial.X j * α'.1) fComp = 0 := by
        rw [diffAct_mul, hα'_ann, diffAct_zero_right]
      refine Submodule.mem_map.mpr ⟨⟨MvPolynomial.X j * α'.1, hmem_deg⟩, hmem_J, ?_⟩
      apply Subtype.ext
      change homogX0Map (p + 1) (MvPolynomial.X j * α'.1) = MvPolynomial.X j.succ * homogX0Map p α'.1
      exact homogX0Map_succ_X_mul p j
  · -- (2) Apolarity to `f`
    intro p α hα
    rcases Submodule.mem_map.mp hα with ⟨α', hα'J, rfl⟩
    have hα'_ann : diffAct α'.1 fComp = 0 := hα'J
    have hf_hom : f.1.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2
    have hα_hom : (homogX0Map p α'.1).IsHomogeneous p := homogX0Map_isHomogeneous p α'.1
    by_cases hpd : d < p
    · exact (diffAct_isHomogeneous hα_hom hf_hom).2 hpd
    · have hle : p ≤ d := not_lt.mp hpd
      have hres_hom := (diffAct_isHomogeneous hα_hom hf_hom).1
      ext γ
      have hz : (0 : MvPolynomial (Fin (n + 1)) K).coeff γ = 0 := by simp
      rw [hz]
      by_cases hγdeg : γ.degree + p = d
      · have hid := factorial_mul_coeff_diffAct_homogX0 hf_hom α'.2 γ hγdeg
        rw [hα'_ann] at hid
        have hz2 : (0 : MvPolynomial (Fin n) K).coeff
            (Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn) = 0 := by simp
        rw [hz2] at hid
        have hfac_ne : (((γ 0).factorial : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (γ 0))
        exact (mul_eq_zero.mp hid).resolve_left hfac_ne
      · by_contra hne
        have hw := hres_hom hne
        have hsum : Finsupp.weight (1 : Fin (n + 1) → Nat) γ = γ.degree := by
          change Finsupp.linearCombination ℕ (1 : Fin (n + 1) → ℕ) γ = ∑ i ∈ γ.support, γ i
          rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
        have hgd : γ.degree = d - p := hsum.symm.trans hw
        omega
  · -- (3) Constant Hilbert function for all `p ≥ d`
    intro p hdp
    let Jp : Submodule K (degLePolySubspace K n p) := J.comap (degLePolySubspace K n p).subtype
    have hquot_eq : Module.finrank K (HomogPolySpace K (n + 1) p ⧸ I p) =
        Module.finrank K (degLePolySubspace K n p ⧸ Jp) := by
      have hfinH : Module.Finite K (HomogPolySpace K (n + 1) p) :=
        Module.Finite.equiv (PNP.EGOWSimplePolyRankCeilingCore.homogCoeffEquiv K (n + 1) p).symm
      have hfinD : Module.Finite K (degLePolySubspace K n p) :=
        Module.Finite.equiv (homogX0Equiv K n p).symm
      have h1 := Submodule.finrank_quotient_add_finrank (I p)
      have h2 := Submodule.finrank_quotient_add_finrank Jp
      have h3 : Module.finrank K (degLePolySubspace K n p) =
          Module.finrank K (HomogPolySpace K (n + 1) p) :=
        (homogX0Equiv K n p).finrank_eq
      have h4 : Module.finrank K Jp = Module.finrank K (I p) :=
        (Submodule.equivMapOfInjective (homogX0Equiv K n p).toLinearMap
          (homogX0Equiv K n p).injective Jp).finrank_eq
      omega
    rw [hquot_eq]
    let T : degLePolySubspace K n p →ₗ[K] MvPolynomial (Fin n) K :=
      (diffActRightLin fComp).comp (degLePolySubspace K n p).subtype
    have hker : LinearMap.ker T = Jp := by
      ext x; rfl
    have hrange : LinearMap.range T = compressedDerivSpace f.1 := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
      · rintro _ ⟨α', rfl⟩
        -- Truncate `α'` to degree `≤ d` (`≤ p`): higher components kill `fComp` since `deg(fComp) ≤ d`!
        let αTrunc : MvPolynomial (Fin n) K :=
          ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k α'
        have htrunc_deg : αTrunc.totalDegree ≤ p := by
          refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k hk => ?_)
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkhom := MvPolynomial.homogeneousComponent_isHomogeneous k α'
          by_cases h0 : MvPolynomial.homogeneousComponent k α' = 0
          · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le p
          · rw [hkhom.totalDegree h0]; omega
        refine ⟨⟨αTrunc, htrunc_deg⟩, ?_⟩
        change diffAct αTrunc fComp = diffAct α' fComp
        have hcomp_deg : fComp.totalDegree ≤ d :=
          totalDegree_compressPolyX0_le ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)
        have hdiff_eq : diffAct α' fComp =
            ∑ k ∈ Finset.range (α'.totalDegree + 1),
              diffAct (MvPolynomial.homogeneousComponent k α') fComp := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent α']
          have hsum : ∀ (s : Finset Nat) (g : Nat → MvPolynomial (Fin n) K),
              diffAct (∑ k ∈ s, g k) fComp = ∑ k ∈ s, diffAct (g k) fComp := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add_left, ih]
          exact hsum _ _
        have htrunc_eq : diffAct αTrunc fComp =
            ∑ k ∈ Finset.range (d + 1),
              diffAct (MvPolynomial.homogeneousComponent k α') fComp := by
          have hsum : ∀ (s : Finset Nat) (g : Nat → MvPolynomial (Fin n) K),
              diffAct (∑ k ∈ s, g k) fComp = ∑ k ∈ s, diffAct (g k) fComp := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add_left, ih]
          exact hsum _ _
        rw [hdiff_eq, htrunc_eq]
        -- Both ranges agree on `k ≤ min d α'.totalDegree`, and terms with `k > d` or `k > α'.totalDegree` vanish!
        let M : Nat := max d α'.totalDegree + 1
        have hsub1 : Finset.range (d + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
        have hsub2 : Finset.range (α'.totalDegree + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
        rw [Finset.sum_subset hsub1, Finset.sum_subset hsub2]
        · intro k _ hnot
          have hgt : α'.totalDegree < k := by
            simp only [Finset.mem_range, not_lt] at hnot; omega
          rw [MvPolynomial.homogeneousComponent_eq_zero k α' hgt, diffAct_zero_left]
        · intro k _ hnot
          have hgt : d < k := by
            simp only [Finset.mem_range, not_lt] at hnot; omega
          ext γ
          rw [coeff_diffAct]
          have hz : (0 : MvPolynomial (Fin n) K).coeff γ = 0 := by simp
          rw [hz]
          refine Finset.sum_eq_zero fun β hβ => ?_
          have hβ_deg : β.degree = k := by
            have hw := MvPolynomial.homogeneousComponent_isHomogeneous k α'
              (MvPolynomial.mem_support_iff.mp hβ)
            have hsum : Finsupp.weight (1 : Fin n → Nat) β = β.degree := by
              change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) β = ∑ i ∈ β.support, β i
              rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
            exact hsum.symm.trans hw
          have hf0 : fComp.coeff (γ + β) = 0 := by
            by_contra hne
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            have hadd : (γ + β).degree = γ.degree + β.degree := by
              rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.degree_apply]
              have h1 : (∑ i ∈ (γ + β).support, (γ + β) i) = ∑ i : Fin n, (γ i + β i) := by
                calc (∑ i ∈ (γ + β).support, (γ + β) i)
                    = ∑ i : Fin n, (γ + β) i :=
                        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
                  _ = ∑ i : Fin n, (γ i + β i) :=
                        Finset.sum_congr rfl fun i _ => Finsupp.add_apply _ _ i
              have h2 : (∑ i ∈ γ.support, γ i) = ∑ i : Fin n, γ i :=
                Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
              have h3 : (∑ i ∈ β.support, β i) = ∑ i : Fin n, β i :=
                Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
              rw [h1, h2, h3, Finset.sum_add_distrib]
            change (γ + β).degree ≤ fComp.totalDegree at hle
            omega
          rw [hf0, mul_zero]
    rw [← hker, ← hrange]
    exact T.quotKerEquivRange.finrank_eq

end PNP.DGIJL24GADLinearIndepAndSplitCore
