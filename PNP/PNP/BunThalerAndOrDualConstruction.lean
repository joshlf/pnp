/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BunThalerDualCompositionCore
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Explicit Lagrange Dual Witnesses for `OR_n`/`AND_n`, Chebyshev Upper Bounds, & Markov Inequalities

This module constructs explicit, closed-form dual polynomials for `OR_n` and `AND_n`,
establishes tight `Θ(√n)` approximate-degree bounds, and derives the associated
Markov–Bernstein derivative inequalities:

1. **Divided-Difference Orthogonality & Symmetric Dual Lifting (`dividedDiff_ortho_lt_deg`, `symmDual`):**
   - Proves `dividedDiff_ortho_lt_deg` via `Lagrange.coeff_eq_sum`: for any `k + 1` distinct
     nodes `s₀, ..., s_k`, the inverse-product weights `∏_{j ≠ i} (s_i - s_j)⁻¹` annihilate
     every polynomial of degree `< k`.
   - Defines Hamming weight `hammingWeight`, proves the slice decomposition
     `sum_assign_by_weight`, and proves `symmDual_pureHighDeg`: lifting a univariate weight
     function `ω` annihilating polynomials of degree `< D` via
     `ψ(x) = ω(|x|) / Nat.choose n |x|` produces a `PureHighDeg` witness on `Assignment n`.
2. **Explicit Closed-Form `OR_n` and `AND_n` Dual Witnesses (`explicitORDual`, `explicitANDDual`):**
   - Places `d + 1` quadratic nodes `1 + 32 * i^2` (`d = Nat.sqrt ((n - 1) / 32)`) in
     `{1, ..., n}` and proves the exact factorial `L₁` bound
     `sum_abs_quadLagrangeWeight_le`: `∑_i |L_i(0)| ≤ 153 / 128`, together with explicit
     `O(1 / i^2)` tail decay (`quadLagrangeWeight_tail_decay`).
   - Normalizes `ω(0) = -1`, `ω(1 + 32 * i^2) = L_i(0)` to build `explicitORDual n` and
     its De Morgan dual `explicitANDDual m`, proving:
     * `explicitORDual_pureHighDeg`: `PureHighDeg ℚ (explicitORDual n) (d_OR n)` where
       `n ≤ 32 * (d_OR n) ^ 2` for all `n ≥ 1`,
     * `explicitORDual_l1Norm`: `l1Norm (explicitORDual n) = 1`,
     * `explicitORDual_zero_fp`: `explicitORDual n (fun _ => false) ≤ -(128 / 281)`, giving
       **zero false positives** for `orBool n`,
     * `explicitORDual_corr`: `(256 / 281 : ℚ) ≤ dotPM (explicitORDual n) (orBool n)` and
       `explicitORDual_l1Err_le`: `l1Err (explicitORDual n) (orBool n) ≤ 25 / 562`,
     * Matching guarantees for `explicitANDDual m` against `andBool m`.
3. **Nisan–Szegedy Chebyshev Upper Bounds (`Θ(√n)`) & Markov's Inequality:**
   - Proves `(Polynomial.Chebyshev.T ℝ d).eval (1 + δ) ≥ 1 + d^2 * δ` (`chebyshevT_eval_one_add_ge`)
     and `|T_d(u)| ≤ 1` on `[-1, 1]`, yielding `orBool_approxDeg_le_chebyshev` and
     `andBool_approxDeg_le_chebyshev` (`deg_{1/3} ≤ 2 * Nat.sqrt n + 2`), hence tight
     `Θ(√n)` approximate degree (`orBool_tight_theta_sqrt`).
   - Derives Markov's endpoint inequality `markov_endpoint_ineq` (`|(derivative P).eval (±1)| ≤ d^2`)
     directly from `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`.

## References

- Mark Bun and Justin Thaler (2015), *Dual lower bounds for approximate degree and
  Markov–Bernstein inequalities*, *Information and Computation* 243:2–25.
- Noam Nisan and Mario Szegedy (1994), *On the degree of Boolean functions as real
  polynomials*, *Computational Complexity* 4:301–313.
- Robert Špalek (2008), *A note on polynomials representing Boolean functions*, *ICALP 2008*.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BunThalerAndOrDualConstruction

open scoped BigOperators
open Polynomial
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore

/-! ## Section 1: Divided-Difference Orthogonality & Symmetric Dual Lifting -/

/-- **Divided-Difference Orthogonality (`dividedDiff_ortho_lt_deg`):**
for any injective family of `k + 1` distinct nodes `s : Fin (k + 1) → F` in a field `F`,
the divided-difference weights `∏_{j ≠ i} (s i - s j)⁻¹` annihilate every polynomial
`P : Polynomial F` of degree strictly less than `k`. -/
theorem dividedDiff_ortho_lt_deg {F : Type*} [Field F] {k : Nat}
    {s : Fin (k + 1) → F} (hs : Function.Injective s)
    {P : Polynomial F} (hP : P.degree < (k : WithBot ℕ)) :
    ∑ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (s i - s j))⁻¹ * P.eval (s i) = 0 := by
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
  have hlt : P.degree < ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) := by
    rw [hcard]
    exact lt_trans hP (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  have hcoeff := Lagrange.coeff_eq_sum hs.injOn hlt
  rw [hcard, Nat.add_sub_cancel] at hcoeff
  have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt hP
  rw [h0] at hcoeff
  have hdiv : (∑ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (s i - s j))⁻¹ * P.eval (s i)) =
      ∑ i : Fin (k + 1), P.eval (s i) / ∏ j ∈ Finset.univ.erase i, (s i - s j) :=
    Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul, mul_comm]
  rw [hdiv, ← hcoeff]

/-- Hamming weight `|x|` of an `n`-bit assignment `x : Assignment n`. -/
def hammingWeight {n : Nat} (x : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Every `n`-bit assignment has Hamming weight at most `n`. -/
theorem hammingWeight_le {n : Nat} (x : Assignment n) : hammingWeight x ≤ n := by
  dsimp only [hammingWeight]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- `hammingWeight x = 0` if and only if `x` is the all-`false` assignment. -/
theorem hammingWeight_eq_zero_iff {n : Nat} (x : Assignment n) :
    hammingWeight x = 0 ↔ x = fun _ => false := by
  dsimp only [hammingWeight]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i
    have hnot := h (Finset.mem_univ i)
    exact Bool.eq_false_iff.mpr hnot
  · rintro rfl i _
    simp

/-- Equivalence between `Assignment n` and `Finset (Fin n)` sending `x` to its true support. -/
def assignSupportEquiv (n : Nat) : Assignment n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i : Fin n => x i = true
  invFun U i := decide (i ∈ U)
  left_inv x := by ext i; simp
  right_inv U := by ext i; simp

/-- Evaluating `(assignSupportEquiv n).symm U` has Hamming weight `U.card`. -/
@[simp] theorem hammingWeight_of_finset {n : Nat} (U : Finset (Fin n)) :
    hammingWeight (fun i => decide (i ∈ U)) = U.card := by
  dsimp only [hammingWeight]
  have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ U) = true) = U := by
    ext i; simp
  rw [hfilt]

/-- Partitions any sum over `Assignment n` by Hamming weight `w ∈ {0, ..., n}`. -/
theorem sum_assign_by_weight {n : Nat} {F : Type} [AddCommMonoid F]
    (g : Assignment n → F) :
    (∑ x : Assignment n, g x) =
      ∑ w ∈ Finset.range (n + 1),
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w, g (fun i => decide (i ∈ U)) := by
  rw [← (assignSupportEquiv n).symm.sum_comp]
  have huniv : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion
        (fun w => (Finset.univ : Finset (Fin n)).powersetCard w) := by
    ext U
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    refine ⟨U.card, Nat.lt_succ_of_le ?_, rfl⟩
    exact le_trans (Finset.card_le_univ U) (by simp)
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1))
      (fun w => (Finset.univ : Finset (Fin n)).powersetCard w) := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun U hU₁ hU₂ => ?_
    have hc₁ := (Finset.mem_powersetCard.mp hU₁).2
    have hc₂ := (Finset.mem_powersetCard.mp hU₂).2
    exact hne (hc₁.symm.trans hc₂)
  change (∑ U ∈ Finset.univ, g (fun i => decide (i ∈ U))) = _
  rw [huniv, Finset.sum_biUnion hdisj]

/-- Symmetric dual witness lifted from univariate weights `ω : Nat → ℚ`:
`symmDual n ω x = ω (hammingWeight x) / Nat.choose n (hammingWeight x)`. -/
def symmDual (n : Nat) (ω : Nat → ℚ) : Assignment n → ℚ :=
  fun x => ω (hammingWeight x) / ((Nat.choose n (hammingWeight x) : Nat) : ℚ)

/-- Total sum of `symmDual n ω` equals `∑ w ∈ range (n + 1), ω w`. -/
theorem symmDual_sum (n : Nat) (ω : Nat → ℚ) :
    (∑ x : Assignment n, symmDual n ω x) = ∑ w ∈ Finset.range (n + 1), ω w := by
  rw [sum_assign_by_weight]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hcongr : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
      symmDual n ω (fun i => decide (i ∈ U)) = ω w / ((Nat.choose n w : Nat) : ℚ) := by
    intro U hU
    have hc := (Finset.mem_powersetCard.mp hU).2
    dsimp only [symmDual]
    rw [hammingWeight_of_finset, hc]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((Nat.choose n w : Nat) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hwn)
  field_simp [hpos]

/-- `L₁` norm of `symmDual n ω` equals `∑ w ∈ range (n + 1), |ω w|`. -/
theorem symmDual_l1Norm (n : Nat) (ω : Nat → ℚ) :
    l1Norm (symmDual n ω) = ∑ w ∈ Finset.range (n + 1), |ω w| := by
  dsimp only [l1Norm]
  rw [sum_assign_by_weight]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hpos : (0 : ℚ) < ((Nat.choose n w : Nat) : ℚ) := by
    exact_mod_cast Nat.choose_pos hwn
  have hne : ((Nat.choose n w : Nat) : ℚ) ≠ 0 := ne_of_gt hpos
  have hcongr : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
      |symmDual n ω (fun i => decide (i ∈ U))| = |ω w| / ((Nat.choose n w : Nat) : ℚ) := by
    intro U hU
    have hc := (Finset.mem_powersetCard.mp hU).2
    dsimp only [symmDual]
    rw [hammingWeight_of_finset, hc, abs_div, abs_of_pos hpos]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hne]

/-- Exact correlation of `symmDual n ω` with `orBool n`:
equals `-ω 0 + ∑ w ∈ Icc 1 n, ω w`. -/
theorem symmDual_dot_orBool (n : Nat) (ω : Nat → ℚ) :
    dotPM (symmDual n ω) (orBool n) = -ω 0 + ∑ w ∈ Finset.Icc 1 n, ω w := by
  dsimp only [dotPM, dotFun]
  rw [sum_assign_by_weight]
  have hr0 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr0, Finset.sum_insert (by simp)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun w hw => ?_)
  · have hpow0 : (Finset.univ : Finset (Fin n)).powersetCard 0 = {∅} := by
      ext U; simp
    rw [hpow0, Finset.sum_singleton]
    have hor0 : orBool n (fun i => decide (i ∈ (∅ : Finset (Fin n)))) = false := by
      rw [orBool_eq_false_iff]
      ext i; simp
    dsimp only [symmDual]
    rw [hammingWeight_of_finset, Finset.card_empty, Nat.choose_zero_right, Nat.cast_one,
      div_one, hor0, boolPM_false]
    ring
  · obtain ⟨hw1, hwn⟩ := Finset.mem_Icc.mp hw
    have hcongr : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        symmDual n ω (fun i => decide (i ∈ U)) * boolPM ℚ (orBool n (fun i => decide (i ∈ U))) =
          ω w / ((Nat.choose n w : Nat) : ℚ) := fun U hU => by
      have hc := (Finset.mem_powersetCard.mp hU).2
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne
      have hor1 : orBool n (fun i => decide (i ∈ U)) = true :=
        (orBool_eq_true_iff n _).mpr ⟨i₀, decide_eq_true hi₀⟩
      dsimp only [symmDual]
      rw [hammingWeight_of_finset, hc, hor1, boolPM_true, mul_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((Nat.choose n w : Nat) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hwn)
    field_simp [hpos]

private theorem card_powersetCard_superset {n w : Nat} (T : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n)).powersetCard w |>.filter (fun U => T ⊆ U)).card =
      if T.card ≤ w then Nat.choose (n - T.card) (w - T.card) else 0 := by
  by_cases htw : T.card ≤ w
  · simp only [htw, ↓reduceIte]
    have hbij : ((Finset.univ : Finset (Fin n)).powersetCard w |>.filter (fun U => T ⊆ U)).card =
        ((Finset.univ \ T).powersetCard (w - T.card)).card := by
      refine Finset.card_bij (fun U _ => U \ T) ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU
        obtain ⟨⟨_, hUcard⟩, hTU⟩ := hU
        refine Finset.mem_powersetCard.mpr ⟨fun i hi => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact (Finset.mem_sdiff.mp hi).2, ?_⟩
        have hsum : (U \ T).card + T.card = U.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset hTU]
        omega
      · intro U₁ hU₁ U₂ hU₂ heq
        have hT₁ := (Finset.mem_filter.mp hU₁).2
        have hT₂ := (Finset.mem_filter.mp hU₂).2
        rw [← Finset.sdiff_union_of_subset hT₁, heq, Finset.sdiff_union_of_subset hT₂]
      · intro V hV
        obtain ⟨hVsub, hVcard⟩ := Finset.mem_powersetCard.mp hV
        have hdisj : Disjoint V T := Finset.disjoint_left.mpr fun i hiV hiT =>
          (Finset.mem_sdiff.mp (hVsub hiV)).2 hiT
        refine ⟨V ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj]; omega
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hiV | hiT, hniT⟩
            · exact hiV
            · exact absurd hiT hniT
          · intro hiV
            exact ⟨Or.inl hiV, fun hiT => Finset.disjoint_left.mp hdisj hiV hiT⟩
    rw [hbij, Finset.card_powersetCard]
    have hcomp : (Finset.univ \ T).card = n - T.card := by
      have hsum : (Finset.univ \ T).card + T.card = (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset (Finset.subset_univ T)]
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hcomp]
  · simp only [htw, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro U hU hTU
    have hUc := (Finset.mem_powersetCard.mp hU).2
    have hle := Finset.card_le_card hTU
    omega

private noncomputable def fallingPolyQ (n k : Nat) : Polynomial ℚ :=
  ((Nat.descFactorial n k : Nat) : ℚ)⁻¹ • ∏ j ∈ Finset.range k, (X - C (j : ℚ))

private theorem fallingPolyQ_natDegree_le (n k : Nat) :
    (fallingPolyQ n k).natDegree ≤ k := by
  dsimp only [fallingPolyQ]
  refine le_trans (natDegree_smul_le _ _) ?_
  have hprod : ∀ s : Finset ℕ,
      (∏ j ∈ s, (X - C (j : ℚ))).natDegree ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hlin : (X - C (a : ℚ)).natDegree ≤ 1 :=
          le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
        exact le_trans (natDegree_mul_le) (by omega)
  simpa using hprod (Finset.range k)

private theorem prod_sub_range_eq_descFactorial (w k : Nat) :
    (∏ j ∈ Finset.range k, ((w : ℚ) - (j : ℚ))) = ((Nat.descFactorial w k : Nat) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hkw : k ≤ w
      · have hsub : (w : ℚ) - (k : ℚ) = ((w - k : Nat) : ℚ) := by rw [Nat.cast_sub hkw]
        rw [hsub]
        push_cast
        ring
      · have hzero : w - k = 0 := by omega
        have hwlt : w < k := by omega
        have hdesc0 : Nat.descFactorial w k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hwlt
        simp [hzero, hdesc0]

private theorem fallingPolyQ_eval_mul_choose {n k w : Nat} (hk : k ≤ n) :
    (fallingPolyQ n k).eval (w : ℚ) * ((Nat.choose n w : Nat) : ℚ) =
      ((if k ≤ w then Nat.choose (n - k) (w - k) else 0 : Nat) : ℚ) := by
  dsimp only [fallingPolyQ]
  rw [eval_smul, smul_eq_mul, eval_prod]
  have hprod : (∏ j ∈ Finset.range k, (X - C (j : ℚ)).eval (w : ℚ)) =
      ((Nat.descFactorial w k : Nat) : ℚ) := by
    have hcon : ∀ j ∈ Finset.range k, (X - C (j : ℚ)).eval (w : ℚ) = (w : ℚ) - (j : ℚ) :=
      fun j _ => by simp
    rw [Finset.prod_congr rfl hcon, prod_sub_range_eq_descFactorial]
  rw [hprod]
  have hdesc_pos : 0 < Nat.descFactorial n k := Nat.descFactorial_pos.mpr hk
  have hdesc_ne : ((Nat.descFactorial n k : Nat) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdesc_pos
  have hnat : Nat.choose n w * Nat.descFactorial w k =
      (if k ≤ w then Nat.choose (n - k) (w - k) else 0) * Nat.descFactorial n k := by
    by_cases hkw : k ≤ w
    · simp only [hkw, ↓reduceIte]
      rw [Nat.descFactorial_eq_factorial_mul_choose w k,
        Nat.descFactorial_eq_factorial_mul_choose n k]
      have hcm := Nat.choose_mul hkw (n := n)
      calc Nat.choose n w * (Nat.factorial k * Nat.choose w k)
          = Nat.factorial k * (Nat.choose n w * Nat.choose w k) := by ring
        _ = Nat.factorial k * (Nat.choose n k * Nat.choose (n - k) (w - k)) := by rw [hcm]
        _ = Nat.choose (n - k) (w - k) * (Nat.factorial k * Nat.choose n k) := by ring
    · simp only [hkw, ↓reduceIte]
      have hwlt : w < k := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hwlt, Nat.mul_zero, Nat.zero_mul]
  have hq : ((Nat.choose n w : Nat) : ℚ) * ((Nat.descFactorial w k : Nat) : ℚ) =
      ((if k ≤ w then Nat.choose (n - k) (w - k) else 0 : Nat) : ℚ) *
        ((Nat.descFactorial n k : Nat) : ℚ) := by
    exact_mod_cast hnat
  calc (((Nat.descFactorial n k : Nat) : ℚ)⁻¹ * ((Nat.descFactorial w k : Nat) : ℚ)) *
        ((Nat.choose n w : Nat) : ℚ)
      = ((Nat.descFactorial n k : Nat) : ℚ)⁻¹ *
          (((Nat.choose n w : Nat) : ℚ) * ((Nat.descFactorial w k : Nat) : ℚ)) := by ring
    _ = ((Nat.descFactorial n k : Nat) : ℚ)⁻¹ *
          (((if k ≤ w then Nat.choose (n - k) (w - k) else 0 : Nat) : ℚ) *
            ((Nat.descFactorial n k : Nat) : ℚ)) := by rw [hq]
    _ = ((if k ≤ w then Nat.choose (n - k) (w - k) else 0 : Nat) : ℚ) := by
        field_simp [hdesc_ne]

private theorem fourierChar_expand_powerset {n : Nat} (S : Finset (Fin n)) (U : Finset (Fin n)) :
    fourierChar ℚ S (fun i => decide (i ∈ U)) =
      (-1 : ℚ) ^ S.card * ∑ T ∈ S.powerset, (-2 : ℚ) ^ T.card * (if T ⊆ U then (1 : ℚ) else 0) := by
  dsimp only [fourierChar]
  have hfac : ∀ i ∈ S, boolPM ℚ (decide (i ∈ U)) =
      (-1 : ℚ) * (1 + (-2 : ℚ) * if i ∈ U then (1 : ℚ) else 0) := fun i _ => by
    by_cases hi : i ∈ U
    · simp [hi]; ring
    · simp [hi]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hTU : T ⊆ U
  · simp only [hTU, ↓reduceIte]
    have hprod : (∏ i ∈ T, (-2 : ℚ) * if i ∈ U then (1 : ℚ) else 0) = (-2 : ℚ) ^ T.card := by
      have hcon : ∀ i ∈ T, ((-2 : ℚ) * if i ∈ U then (1 : ℚ) else 0) = -2 := fun i hi => by
        simp [hTU hi]
      rw [Finset.prod_congr rfl hcon, Finset.prod_const]
    rw [hprod, mul_one]
  · simp only [hTU, ↓reduceIte, mul_zero]
    have hex : ∃ i ∈ T, i ∉ U := by
      by_contra h
      push Not at h
      exact hTU fun i hi => h i hi
    obtain ⟨i₀, hi₀, hni₀⟩ := hex
    exact Finset.prod_eq_zero hi₀ (by simp [hni₀])

/-- **Symmetric Dual Lifting (`symmDual_pureHighDeg`):**
if `D ≤ n + 1` and univariate weights `ω : Nat → ℚ` satisfy
`∑ w ∈ range (n + 1), ω w * q.eval (w : ℚ) = 0` for every univariate rational polynomial
`q : Polynomial ℚ` of degree strictly less than `D`, then `symmDual n ω` has
`PureHighDeg ℚ (symmDual n ω) D`. -/
theorem symmDual_pureHighDeg {n D : Nat} (hDn : D ≤ n + 1) (ω : Nat → ℚ)
    (hortho : ∀ q : Polynomial ℚ, q.degree < (D : WithBot ℕ) →
      ∑ w ∈ Finset.range (n + 1), ω w * q.eval (w : ℚ) = 0) :
    PureHighDeg ℚ (symmDual n ω) D := by
  intro S hS
  have hSn : S.card ≤ n := by omega
  let q : Polynomial ℚ :=
    (-1 : ℚ) ^ S.card • ∑ T ∈ S.powerset, (-2 : ℚ) ^ T.card • fallingPolyQ n T.card
  have hq_natDeg : q.natDegree ≤ S.card := by
    dsimp only [q]
    refine le_trans (natDegree_smul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun T hT => ?_)
    have hTS : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    exact le_trans (natDegree_smul_le _ _) (le_trans (fallingPolyQ_natDegree_le n T.card) hTS)
  have hq_deg : q.degree < (D : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hq_natDeg hS))
  dsimp only [dotFun]
  rw [sum_assign_by_weight]
  have hstep : ∀ w ∈ Finset.range (n + 1),
      (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        symmDual n ω (fun i => decide (i ∈ U)) * fourierChar ℚ S (fun i => decide (i ∈ U))) =
      ω w * q.eval (w : ℚ) := by
    intro w hw
    have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hcongr : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        symmDual n ω (fun i => decide (i ∈ U)) * fourierChar ℚ S (fun i => decide (i ∈ U)) =
        (ω w / ((Nat.choose n w : Nat) : ℚ)) *
          ((-1 : ℚ) ^ S.card * ∑ T ∈ S.powerset,
            (-2 : ℚ) ^ T.card * (if T ⊆ U then (1 : ℚ) else 0)) := fun U hU => by
      have hc := (Finset.mem_powersetCard.mp hU).2
      dsimp only [symmDual]
      rw [hammingWeight_of_finset, hc, fourierChar_expand_powerset]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hTsum : ∀ T ∈ S.powerset,
        (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
          (-2 : ℚ) ^ T.card * (if T ⊆ U then (1 : ℚ) else 0)) =
        ((Nat.choose n w : Nat) : ℚ) *
          ((-2 : ℚ) ^ T.card * (fallingPolyQ n T.card).eval (w : ℚ)) := fun T hT => by
      have hTn : T.card ≤ n := le_trans (Finset.card_le_card (Finset.mem_powerset.mp hT)) hSn
      rw [← Finset.mul_sum]
      have hcard_eq : (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            if T ⊆ U then (1 : ℚ) else 0) =
          (((Finset.univ : Finset (Fin n)).powersetCard w |>.filter (fun U => T ⊆ U)).card : ℚ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
      rw [hcard_eq, card_powersetCard_superset, ← fallingPolyQ_eval_mul_choose hTn]
      ring
    rw [Finset.sum_congr rfl hTsum, ← Finset.mul_sum]
    have hpos : ((Nat.choose n w : Nat) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hwn)
    have hqeval : q.eval (w : ℚ) = (-1 : ℚ) ^ S.card *
        ∑ T ∈ S.powerset, (-2 : ℚ) ^ T.card * (fallingPolyQ n T.card).eval (w : ℚ) := by
      dsimp only [q]
      rw [eval_smul, smul_eq_mul, eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun T _ => by simp [eval_smul, smul_eq_mul]
    rw [hqeval]
    field_simp [hpos]
  rw [Finset.sum_congr rfl hstep]
  exact hortho q hq_deg

/-! ## Section 2: Explicit Closed-Form `OR_n` and `AND_n` Dual Witnesses -/

/-- Quadratic grid node `1 + 32 * i^2` in `ℚ`. -/
def quadNodeQ (i : Nat) : ℚ :=
  1 + 32 * (i : ℚ) ^ 2

/-- Quadratic grid node `1 + 32 * i^2` in `Nat`. -/
def quadNodeNat (i : Nat) : Nat :=
  1 + 32 * i ^ 2

/-- Injectivity of `i ↦ quadNodeQ i.val` on `Fin (d + 1)`. -/
theorem quadNodeQ_inj {d : Nat} : Function.Injective (fun i : Fin (d + 1) => quadNodeQ i.val) := by
  intro a b h
  dsimp only [quadNodeQ] at h
  have hsq : (a.val : ℚ) ^ 2 = (b.val : ℚ) ^ 2 := by linarith
  have hnat : a.val ^ 2 = b.val ^ 2 := by exact_mod_cast hsq
  exact Fin.ext (by nlinarith)

/-- Explicit computable Lagrange-at-zero weight
`L_i(0) = ∏_{j ≠ i} (-quadNodeQ j) / (quadNodeQ i - quadNodeQ j)` for `i : Fin (d + 1)`. -/
def quadLagrangeWeight (d : Nat) (i : Fin (d + 1)) : ℚ :=
  ∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i,
    (-quadNodeQ j.val) / (quadNodeQ i.val - quadNodeQ j.val)

private theorem quadLagrangeWeight_eq_basis_eval (d : Nat) (i : Fin (d + 1)) :
    quadLagrangeWeight d i =
      (Lagrange.basis Finset.univ (fun k : Fin (d + 1) => quadNodeQ k.val) i).eval 0 := by
  dsimp only [quadLagrangeWeight, Lagrange.basis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  ring

/-- Exact Lagrange interpolation identity at `0` for any rational polynomial `P : Polynomial ℚ`
of degree strictly less than `d + 1`. -/
theorem poly_lagrange_quad_eval_zero (d : Nat) (P : Polynomial ℚ)
    (hPdeg : P.degree < ((d + 1 : Nat) : WithBot ℕ)) :
    P.eval 0 =
      ∑ i : Fin (d + 1), P.eval (quadNodeQ i.val) * quadLagrangeWeight d i := by
  have hcard : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := by simp
  have hdeg' : P.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    rwa [hcard]
  have hinterp := Lagrange.eq_interpolate quadNodeQ_inj.injOn hdeg'
  have hev0 := congrArg (fun Q : Polynomial ℚ => Q.eval 0) hinterp
  rw [Lagrange.interpolate_apply, eval_finsetSum] at hev0
  conv_lhs => rw [hev0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, quadLagrangeWeight_eq_basis_eval]

private def prodOneAdd32 : Nat → ℚ
  | 0 => 1
  | k + 1 => prodOneAdd32 k * (1 + 1 / (32 * ((k + 1 : Nat) : ℚ) ^ 2))

private theorem prodOneAdd32_eq_finset (d : Nat) :
    prodOneAdd32 d = ∏ k ∈ Finset.Icc 1 d, (1 + 1 / (32 * (k : ℚ) ^ 2)) := by
  induction d with
  | zero => simp [prodOneAdd32]
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [prodOneAdd32, ih, hIcc, Finset.prod_insert hnot, mul_comm]

private theorem prodOneAdd32_le (d : Nat) :
    prodOneAdd32 d ≤ (17 / 16 : ℚ) - 1 / (16 * ((d + 1 : Nat) : ℚ)) := by
  induction d with
  | zero => norm_num [prodOneAdd32]
  | succ k ih =>
      dsimp only [prodOneAdd32]
      let u : ℚ := ((k + 1 : Nat) : ℚ)
      have hu1 : (1 : ℚ) ≤ u := by dsimp only [u]; exact_mod_cast (by omega : 1 ≤ k + 1)
      have hu_pos : 0 < u := by linarith
      have hfac_nonneg : 0 ≤ 1 + 1 / (32 * u ^ 2) := by positivity
      have hmul : prodOneAdd32 k * (1 + 1 / (32 * u ^ 2)) ≤
          ((17 / 16 : ℚ) - 1 / (16 * u)) * (1 + 1 / (32 * u ^ 2)) :=
        mul_le_mul_of_nonneg_right ih hfac_nonneg
      have hstep : ((17 / 16 : ℚ) - 1 / (16 * u)) * (1 + 1 / (32 * u ^ 2)) ≤
          (17 / 16 : ℚ) - 1 / (16 * (u + 1)) := by
        have hden : 0 < 512 * u ^ 3 * (u + 1) := by positivity
        have hid : ((17 / 16 : ℚ) - 1 / (16 * (u + 1)) -
            ((17 / 16 : ℚ) - 1 / (16 * u)) * (1 + 1 / (32 * u ^ 2))) *
            (512 * u ^ 3 * (u + 1)) = (15 * u - 1) * (u - 1) := by
          field_simp; ring
        have hnum : 0 ≤ (15 * u - 1) * (u - 1) := mul_nonneg (by linarith) (by linarith)
        rw [← hid] at hnum
        linarith [nonneg_of_mul_nonneg_left hnum hden]
      have hu_cast : ((k + 1 + 1 : Nat) : ℚ) = u + 1 := by dsimp only [u]; push_cast; ring
      change prodOneAdd32 k * (1 + 1 / (32 * u ^ 2)) ≤
        (17 / 16 : ℚ) - 1 / (16 * ((k + 1 + 1 : Nat) : ℚ))
      rw [hu_cast]
      exact le_trans hmul hstep

private theorem prodOneAdd32_le_17_16 (d : Nat) : prodOneAdd32 d ≤ (17 / 16 : ℚ) := by
  have h1 := prodOneAdd32_le d
  have h2 : (0 : ℚ) ≤ 1 / (16 * ((d + 1 : Nat) : ℚ)) := by positivity
  linarith

private theorem sum_inv_sq_Icc_le (d : Nat) :
    (∑ i ∈ Finset.Icc 1 d, 1 / (i : ℚ) ^ 2) ≤ 2 := by
  have haux : ∀ m : Nat, 1 ≤ m →
      (∑ i ∈ Finset.Icc 1 m, 1 / (i : ℚ) ^ 2) ≤ 2 - 1 / (m : ℚ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k' =>
            have ih' := ih (by omega)
            have hIcc : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            let u : ℚ := ((k' + 1 : Nat) : ℚ)
            have hu1 : (1 : ℚ) ≤ u := by dsimp only [u]; exact_mod_cast (by omega : 1 ≤ k' + 1)
            have hden : 0 < u * (u + 1) ^ 2 := by positivity
            have hid : ((2 - 1 / (u + 1)) - (2 - 1 / u + 1 / (u + 1) ^ 2)) * (u * (u + 1) ^ 2) =
                1 := by field_simp; ring
            have hnum : (0 : ℚ) ≤ 1 := by norm_num
            rw [← hid] at hnum
            have hstep := nonneg_of_mul_nonneg_left hnum hden
            have hu_eq : ((k' + 2 : Nat) : ℚ) = u + 1 := by dsimp only [u]; push_cast; ring
            rw [hu_eq]
            linarith
  cases d with
  | zero => norm_num
  | succ k =>
      have h1 := haux (k + 1) (by omega)
      have h2 : (0 : ℚ) ≤ 1 / ((k + 1 : Nat) : ℚ) := by positivity
      linarith

private theorem prod_Ico_one_cast (i : Nat) (hi : 1 ≤ i) :
    (∏ j ∈ Finset.Ico 1 i, (j : ℚ)) = ((Nat.factorial (i - 1) : Nat) : ℚ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1 + r - 1 = r by omega]
  induction r with
  | zero => simp
  | succ r ih =>
      have hIco : Finset.Ico 1 (1 + (r + 1)) = insert (r + 1) (Finset.Ico 1 (1 + r)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega), ih (by omega),
        Nat.factorial_succ]
      push_cast; ring

private theorem prod_Ico_sub_cast (i : Nat) (hi : 1 ≤ i) :
    (∏ j ∈ Finset.Ico 1 i, ((i : ℚ) - j)) = ((Nat.factorial (i - 1) : Nat) : ℚ) := by
  have hcongr : (∏ j ∈ Finset.Ico 1 i, ((i : ℚ) - j)) =
      ∏ j ∈ Finset.Ico 1 i, ((i - j : Nat) : ℚ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≤ i := le_of_lt (Finset.mem_Ico.mp hj).2
    rw [Nat.cast_sub hji]
  rw [hcongr]
  have hbij : (∏ j ∈ Finset.Ico 1 i, ((i - j : Nat) : ℚ)) =
      ∏ t ∈ Finset.Ico 1 i, (t : ℚ) := by
    refine Finset.prod_bij (fun j _ => i - j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      simp only [Finset.mem_Ico]
      omega
    · intro a ha b hb hab
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      omega
    · intro t ht
      have ht' := Finset.mem_Ico.mp ht
      refine ⟨i - t, Finset.mem_Ico.mpr (by omega), by omega⟩
  rw [hbij, prod_Ico_one_cast i hi]

private theorem prod_Ico_add_cast (i : Nat) (hi : 1 ≤ i) :
    (∏ j ∈ Finset.Ico 1 i, ((i : ℚ) + j)) * ((2 * (i : ℚ)) * ((Nat.factorial i : Nat) : ℚ)) =
      ((Nat.factorial (2 * i) : Nat) : ℚ) := by
  have h1 : (∏ j ∈ Finset.Ico 1 i, ((i : ℚ) + j)) =
      ∏ k ∈ Finset.Ico (i + 1) (2 * i), (k : ℚ) := by
    refine Finset.prod_bij (fun j _ => i + j) ?_ ?_ ?_ (fun j _ => by push_cast; ring)
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; refine ⟨k - i, Finset.mem_Ico.mpr (by omega), by omega⟩
  have h2 : ((Nat.factorial i : Nat) : ℚ) = ∏ k ∈ Finset.Ico 1 (i + 1), (k : ℚ) := by
    rw [prod_Ico_one_cast (i + 1) (by omega)]
    simp
  have h3 : ((Nat.factorial (2 * i) : Nat) : ℚ) = ∏ k ∈ Finset.Ico 1 (2 * i + 1), (k : ℚ) := by
    rw [prod_Ico_one_cast (2 * i + 1) (by omega)]
    simp
  have hunion : Finset.Ico 1 (i + 1) ∪ Finset.Ico (i + 1) (2 * i) = Finset.Ico 1 (2 * i) :=
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
  have hdisj : Disjoint (Finset.Ico 1 (i + 1)) (Finset.Ico (i + 1) (2 * i)) := by
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    simp only [Finset.mem_Ico] at hk₁ hk₂; omega
  have hlast : Finset.Ico 1 (2 * i + 1) = insert (2 * i) (Finset.Ico 1 (2 * i)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h1, h2, h3, hlast, Finset.prod_insert (by simp)]
  have hmul : (∏ k ∈ Finset.Ico 1 (i + 1), (k : ℚ)) *
      (∏ k ∈ Finset.Ico (i + 1) (2 * i), (k : ℚ)) = ∏ k ∈ Finset.Ico 1 (2 * i), (k : ℚ) := by
    rw [← Finset.prod_union hdisj, hunion]
  calc (∏ k ∈ Finset.Ico (i + 1) (2 * i), (k : ℚ)) *
        (2 * (i : ℚ) * ∏ k ∈ Finset.Ico 1 (i + 1), (k : ℚ))
      = 2 * (i : ℚ) * ((∏ k ∈ Finset.Ico 1 (i + 1), (k : ℚ)) *
          ∏ k ∈ Finset.Ico (i + 1) (2 * i), (k : ℚ)) := by ring
    _ = ((2 * i : Nat) : ℚ) * ∏ k ∈ Finset.Ico 1 (2 * i), (k : ℚ) := by
        rw [hmul]; push_cast; ring

private theorem factorial_sq_le_mul (i k : Nat) :
    Nat.factorial (i + k) * Nat.factorial (i + k) ≤ Nat.factorial k * Nat.factorial (2 * i + k) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [show (i + 1) + k = (i + k) + 1 by omega, Nat.factorial_succ,
        show 2 * (i + 1) + k = (2 * i + k + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      have hquad : (i + k + 1) * (i + k + 1) ≤ (2 * i + k + 2) * (2 * i + k + 1) := by nlinarith
      calc ((i + k + 1) * Nat.factorial (i + k)) * ((i + k + 1) * Nat.factorial (i + k))
          = ((i + k + 1) * (i + k + 1)) * (Nat.factorial (i + k) * Nat.factorial (i + k)) := by ring
        _ ≤ ((2 * i + k + 2) * (2 * i + k + 1)) * (Nat.factorial k * Nat.factorial (2 * i + k)) :=
            Nat.mul_le_mul hquad ih
        _ = Nat.factorial k * ((2 * i + k + 1 + 1) * ((2 * i + k + 1) * Nat.factorial (2 * i + k))) := by
            ring

private theorem prod_sq_gap_eq (i k : Nat) (hi : 1 ≤ i) :
    (∏ j ∈ (Finset.Icc 1 (i + k)).erase i, (j : ℚ) ^ 2 / |(j : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
      2 * ((Nat.factorial (i + k) : Nat) : ℚ) ^ 2 /
        (((Nat.factorial k : Nat) : ℚ) * ((Nat.factorial (2 * i + k) : Nat) : ℚ)) := by
  induction k with
  | zero =>
      rw [Nat.add_zero, Nat.add_zero]
      have hIcc : (Finset.Icc 1 i).erase i = Finset.Ico 1 i := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc]
      have hcongr : ∀ j ∈ Finset.Ico 1 i,
          (j : ℚ) ^ 2 / |(j : ℚ) ^ 2 - (i : ℚ) ^ 2| =
            ((j : ℚ) * (j : ℚ)) / (((i : ℚ) - j) * ((i : ℚ) + j)) := fun j hj => by
        have hji : (j : ℚ) < (i : ℚ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
        have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
        have hneg : (j : ℚ) ^ 2 - (i : ℚ) ^ 2 < 0 := by nlinarith
        rw [abs_of_neg hneg]
        ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, prod_Ico_one_cast i hi, prod_Ico_sub_cast i hi]
      have hadd := prod_Ico_add_cast i hi
      have hifac : ((Nat.factorial i : Nat) : ℚ) = (i : ℚ) * ((Nat.factorial (i - 1) : Nat) : ℚ) := by
        have h1 : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ]
        push_cast
        have h2 : ((i - 1 : Nat) : ℚ) + 1 = (i : ℚ) := by
          have : (i - 1) + 1 = i := by omega
          exact_mod_cast this
        rw [h2]
      have hine : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      have hm1ne : ((Nat.factorial (i - 1) : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (i - 1))
      have h2ine : ((Nat.factorial (2 * i) : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (2 * i))
      have hfac_ne : ((Nat.factorial i : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos i)
      have hprod_ne : (∏ j ∈ Finset.Ico 1 i, ((i : ℚ) + j)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
      have hadd' : (∏ j ∈ Finset.Ico 1 i, ((i : ℚ) + j)) =
          ((Nat.factorial (2 * i) : Nat) : ℚ) / (2 * (i : ℚ) * ((Nat.factorial i : Nat) : ℚ)) :=
        eq_div_of_mul_eq (by positivity) hadd
      rw [hadd', hifac]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      field_simp [hine, hm1ne, h2ine]
  | succ k ih =>
      have hIcc : (Finset.Icc 1 (i + (k + 1))).erase i =
          insert (i + k + 1) ((Finset.Icc 1 (i + k)).erase i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : i + k + 1 ∉ (Finset.Icc 1 (i + k)).erase i := by
        simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot, ih]
      have hpos : 0 < ((i + k + 1 : Nat) : ℚ) ^ 2 - (i : ℚ) ^ 2 := by
        have hlt : (i : ℚ) < ((i + k + 1 : Nat) : ℚ) := by exact_mod_cast (by omega : i < i + k + 1)
        have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
        nlinarith
      rw [abs_of_pos hpos]
      have hstep1 : i + (k + 1) = (i + k) + 1 := by omega
      have hstep2 : 2 * i + (k + 1) = (2 * i + k) + 1 := by omega
      rw [hstep1, hstep2, Nat.factorial_succ (i + k), Nat.factorial_succ k,
        Nat.factorial_succ (2 * i + k)]
      push_cast
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      have h2k1 : (2 * (i : ℚ) + (k : ℚ) + 1) ≠ 0 := by positivity
      have hfk : ((Nat.factorial k : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos k)
      have hf2 : ((Nat.factorial (2 * i + k) : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (2 * i + k))
      have hdiff : ((i : ℚ) + (k : ℚ) + 1) ^ 2 - (i : ℚ) ^ 2 =
          ((k : ℚ) + 1) * (2 * (i : ℚ) + (k : ℚ) + 1) := by ring
      rw [hdiff]
      field_simp [hk1, h2k1, hfk, hf2]

private theorem prod_sq_gap_le_two (d i : Nat) (hi : 1 ≤ i) (hid : i ≤ d) :
    (∏ j ∈ (Finset.Icc 1 d).erase i, (j : ℚ) ^ 2 / |(j : ℚ) ^ 2 - (i : ℚ) ^ 2|) ≤ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hid
  rw [prod_sq_gap_eq i k hi]
  have hden : 0 < ((Nat.factorial k : Nat) : ℚ) * ((Nat.factorial (2 * i + k) : Nat) : ℚ) := by
    positivity
  rw [div_le_iff₀ hden]
  have hle : ((Nat.factorial (i + k) : Nat) : ℚ) ^ 2 ≤
      ((Nat.factorial k : Nat) : ℚ) * ((Nat.factorial (2 * i + k) : Nat) : ℚ) := by
    have hnat := factorial_sq_le_mul i k
    have hq : ((Nat.factorial (i + k) * Nat.factorial (i + k) : Nat) : ℚ) ≤
        ((Nat.factorial k * Nat.factorial (2 * i + k) : Nat) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    nlinarith
  linarith

/-- Explicit tail decay bound for the quadratic-node Lagrange weights:
`|quadLagrangeWeight d 0| ≤ 17 / 16` and for `1 ≤ i.val`,
`|quadLagrangeWeight d i| ≤ (17 / 256) * (1 / (i.val : ℚ) ^ 2)`. -/
theorem quadLagrangeWeight_tail_decay (d : Nat) (i : Fin (d + 1)) :
    |quadLagrangeWeight d i| ≤
      if i.val = 0 then (17 / 16 : ℚ) else (17 / 256 : ℚ) * (1 / (i.val : ℚ) ^ 2) := by
  dsimp only [quadLagrangeWeight]
  rw [Finset.abs_prod]
  have hcongr_abs : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i,
      |(-quadNodeQ j.val) / (quadNodeQ i.val - quadNodeQ j.val)| =
        quadNodeQ j.val / |quadNodeQ j.val - quadNodeQ i.val| := fun j _ => by
    have hqpos : 0 ≤ quadNodeQ j.val := by dsimp only [quadNodeQ]; positivity
    rw [abs_div, abs_neg, abs_of_nonneg hqpos, abs_sub_comm]
  rw [Finset.prod_congr rfl hcongr_abs]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have h0eq : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0
    subst h0eq
    have hbij : (∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase ⟨0, Nat.zero_lt_succ d⟩,
          quadNodeQ j.val / |quadNodeQ j.val - quadNodeQ 0|) =
        ∏ k ∈ Finset.Icc 1 d, (1 + 1 / (32 * (k : ℚ) ^ 2)) := by
      refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hj0 : j ≠ ⟨0, Nat.zero_lt_succ d⟩ := (Finset.mem_erase.mp hj).1
        have hjval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        simp only [Finset.mem_Icc]; omega
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
        refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega, Finset.mem_univ _⟩, rfl⟩
      · intro j hj
        have hj0 : j ≠ ⟨0, Nat.zero_lt_succ d⟩ := (Finset.mem_erase.mp hj).1
        have hjpos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (fun h => hj0 (Fin.ext h))
        dsimp only [quadNodeQ]
        have hpos : 0 < 32 * (j.val : ℚ) ^ 2 := by
          have : (0 : ℚ) < (j.val : ℚ) := by exact_mod_cast hjpos
          positivity
        have hsub : 1 + 32 * (j.val : ℚ) ^ 2 - (1 + 32 * ((0 : Nat) : ℚ) ^ 2) =
            32 * (j.val : ℚ) ^ 2 := by simp
        rw [hsub, abs_of_pos hpos]
        field_simp
        ring
    rw [hbij, ← prodOneAdd32_eq_finset]
    exact prodOneAdd32_le_17_16 d
  · simp only [hi0, ↓reduceIte]
    have hi_pos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
    have hi_le : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
    let z0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    have hz0_mem : z0 ∈ (Finset.univ : Finset (Fin (d + 1))).erase i :=
      Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Fin.val h).symm, Finset.mem_univ z0⟩
    rw [← Finset.mul_prod_erase _ _ hz0_mem]
    have hfirst : quadNodeQ z0.val / |quadNodeQ z0.val - quadNodeQ i.val| =
        1 / (32 * (i.val : ℚ) ^ 2) := by
      dsimp only [quadNodeQ, z0]
      have hsub : 1 + 32 * ((0 : Nat) : ℚ) ^ 2 - (1 + 32 * (i.val : ℚ) ^ 2) =
          -(32 * (i.val : ℚ) ^ 2) := by simp
      have hpos : 0 ≤ 32 * (i.val : ℚ) ^ 2 := by positivity
      simp [hsub, abs_of_nonneg hpos]
    rw [hfirst]
    have hbij : (∏ j ∈ ((Finset.univ : Finset (Fin (d + 1))).erase i).erase z0,
          quadNodeQ j.val / |quadNodeQ j.val - quadNodeQ i.val|) =
        ∏ k ∈ (Finset.Icc 1 d).erase i.val,
          (1 + 1 / (32 * (k : ℚ) ^ 2)) * ((k : ℚ) ^ 2 / |(k : ℚ) ^ 2 - (i.val : ℚ) ^ 2|) := by
      refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hjz : j ≠ z0 := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [Finset.mem_erase, Finset.mem_Icc]
        exact ⟨fun h => hji (Fin.ext h),
          Nat.one_le_iff_ne_zero.mpr (fun h => hjz (Fin.ext h)), Nat.lt_succ_iff.mp j.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_Icc] at hk
        obtain ⟨hki, hk1, hkd⟩ := hk
        refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h
          dsimp only [z0] at hv
          omega,
          Finset.mem_erase.mpr ⟨fun h => hki (congrArg Fin.val h), Finset.mem_univ _⟩⟩, rfl⟩
      · intro j hj
        have hjz : j ≠ z0 := (Finset.mem_erase.mp hj).1
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjpos : 1 ≤ j.val :=
          Nat.one_le_iff_ne_zero.mpr (fun h => hjz (Fin.ext h))
        dsimp only [quadNodeQ]
        have hjq : (0 : ℚ) < (j.val : ℚ) := by exact_mod_cast hjpos
        have hsub : 1 + 32 * (j.val : ℚ) ^ 2 - (1 + 32 * (i.val : ℚ) ^ 2) =
            32 * ((j.val : ℚ) ^ 2 - (i.val : ℚ) ^ 2) := by ring
        have hj2ne : (j.val : ℚ) ^ 2 - (i.val : ℚ) ^ 2 ≠ 0 := by
          intro h
          have hnat : j.val ^ 2 = i.val ^ 2 := by exact_mod_cast sub_eq_zero.mp h
          exact hji (Fin.ext (by nlinarith))
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 32)]
        field_simp [ne_of_gt hjq, abs_ne_zero.mpr hj2ne]
        ring
    rw [hbij, Finset.prod_mul_distrib]
    have hq_le : (∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2))) ≤
        17 / 16 := by
      have hsub : (Finset.Icc 1 d).erase i.val ⊆ Finset.Icc 1 d := Finset.erase_subset _ _
      have hprod_le : (∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2))) ≤
          ∏ k ∈ Finset.Icc 1 d, (1 + 1 / (32 * (k : ℚ) ^ 2)) := by
        rw [← Finset.prod_sdiff hsub]
        have hnn : 0 ≤ ∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2)) :=
          Finset.prod_nonneg fun k _ => by positivity
        have hone : 1 ≤ ∏ k ∈ Finset.Icc 1 d \ (Finset.Icc 1 d).erase i.val,
            (1 + 1 / (32 * (k : ℚ) ^ 2)) := by
          have hgen : ∀ s : Finset ℕ, 1 ≤ ∏ k ∈ s, (1 + 1 / (32 * (k : ℚ) ^ 2)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
                rw [Finset.prod_insert ha]
                have ha1 : (1 : ℚ) ≤ 1 + 1 / (32 * (a : ℚ) ^ 2) :=
                  le_add_of_nonneg_right (by positivity)
                nlinarith
          exact hgen _
        calc (∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2)))
            = 1 * ∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2)) :=
                (one_mul _).symm
          _ ≤ (∏ k ∈ Finset.Icc 1 d \ (Finset.Icc 1 d).erase i.val,
                (1 + 1 / (32 * (k : ℚ) ^ 2))) *
              ∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hone hnn
      rw [← prodOneAdd32_eq_finset] at hprod_le
      exact le_trans hprod_le (prodOneAdd32_le_17_16 d)
    have hgap_le := prod_sq_gap_le_two d i.val hi_pos hi_le
    have hq_nn : 0 ≤ ∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2)) :=
      Finset.prod_nonneg fun k _ => by positivity
    have hgap_nn : 0 ≤ ∏ k ∈ (Finset.Icc 1 d).erase i.val,
        (k : ℚ) ^ 2 / |(k : ℚ) ^ 2 - (i.val : ℚ) ^ 2| :=
      Finset.prod_nonneg fun k _ => by positivity
    have hmul_le : (∏ k ∈ (Finset.Icc 1 d).erase i.val, (1 + 1 / (32 * (k : ℚ) ^ 2))) *
          (∏ k ∈ (Finset.Icc 1 d).erase i.val, (k : ℚ) ^ 2 / |(k : ℚ) ^ 2 - (i.val : ℚ) ^ 2|) ≤
        (17 / 16 : ℚ) * 2 :=
      mul_le_mul hq_le hgap_le hgap_nn (by norm_num)
    have hinv_nn : (0 : ℚ) ≤ 1 / (32 * (i.val : ℚ) ^ 2) := by positivity
    calc (1 / (32 * (i.val : ℚ) ^ 2)) * (_ * _)
        ≤ (1 / (32 * (i.val : ℚ) ^ 2)) * ((17 / 16 : ℚ) * 2) :=
          mul_le_mul_of_nonneg_left hmul_le hinv_nn
      _ = (17 / 256 : ℚ) * (1 / (i.val : ℚ) ^ 2) := by ring

/-- Exact `L₁` bound for quadratic-node Lagrange weights: `∑ i, |L_i(0)| ≤ 153 / 128`. -/
theorem sum_abs_quadLagrangeWeight_le (d : Nat) :
    (∑ i : Fin (d + 1), |quadLagrangeWeight d i|) ≤ (153 / 128 : ℚ) := by
  have h1 : (∑ i : Fin (d + 1), |quadLagrangeWeight d i|) ≤
      ∑ i : Fin (d + 1),
        (if i.val = 0 then (17 / 16 : ℚ) else (17 / 256 : ℚ) * (1 / (i.val : ℚ) ^ 2)) :=
    Finset.sum_le_sum fun i _ => quadLagrangeWeight_tail_decay d i
  let z0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  have hz0 : (if z0.val = 0 then (17 / 16 : ℚ) else (17 / 256 : ℚ) * (1 / (z0.val : ℚ) ^ 2)) =
      17 / 16 := by simp [z0]
  have htail : (∑ i ∈ (Finset.univ : Finset (Fin (d + 1))).erase z0,
        if i.val = 0 then (17 / 16 : ℚ) else (17 / 256 : ℚ) * (1 / (i.val : ℚ) ^ 2)) =
      (17 / 256 : ℚ) * ∑ k ∈ Finset.Icc 1 d, 1 / (k : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp only [Finset.mem_Icc]; omega
    · intro a _ b _ hab; exact Fin.ext hab
    · intro k hk
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have hv := congrArg Fin.val h
        dsimp only [z0] at hv
        omega, Finset.mem_univ _⟩, rfl⟩
    · intro i hi
      have hne : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
  have hrhs : (∑ i : Fin (d + 1),
        if i.val = 0 then (17 / 16 : ℚ) else (17 / 256 : ℚ) * (1 / (i.val : ℚ) ^ 2)) =
      (17 / 16 : ℚ) + (17 / 256 : ℚ) * ∑ k ∈ Finset.Icc 1 d, 1 / (k : ℚ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hz0, htail]
  have hsum_le := sum_inv_sq_Icc_le d
  linarith

/-- Explicit pure-high-degree parameter for `OR_n`: `d_OR n = Nat.sqrt ((n - 1) / 32) + 1`. -/
def orDualDeg (n : Nat) : Nat :=
  Nat.sqrt ((n - 1) / 32) + 1

/-- For every `n ≥ 1`, `n ≤ 32 * (orDualDeg n) ^ 2`. -/
theorem le_32_mul_orDualDeg_sq {n : Nat} (hn : 1 ≤ n) : n ≤ 32 * (orDualDeg n) ^ 2 := by
  dsimp only [orDualDeg]
  have hlt := Nat.lt_succ_sqrt ((n - 1) / 32)
  have hdiv : (n - 1) / 32 + 1 ≤ (Nat.sqrt ((n - 1) / 32) + 1) ^ 2 := by
    simpa [Nat.pow_two] using hlt
  have hmul : 32 * ((n - 1) / 32 + 1) ≤ 32 * (Nat.sqrt ((n - 1) / 32) + 1) ^ 2 :=
    Nat.mul_le_mul_left 32 hdiv
  omega

/-- For every `n ≥ 1`, `quadNodeNat (Nat.sqrt ((n - 1) / 32)) ≤ n`. -/
theorem quadNodeNat_sqrt_le {n : Nat} (hn : 1 ≤ n) :
    quadNodeNat (Nat.sqrt ((n - 1) / 32)) ≤ n := by
  dsimp only [quadNodeNat]
  have hsq : (Nat.sqrt ((n - 1) / 32)) ^ 2 ≤ (n - 1) / 32 := by
    simpa [Nat.pow_two] using Nat.sqrt_le ((n - 1) / 32)
  have hmul : 32 * (Nat.sqrt ((n - 1) / 32)) ^ 2 ≤ 32 * ((n - 1) / 32) :=
    Nat.mul_le_mul_left 32 hsq
  omega

/-- Unnormalized univariate Lagrange weight at `w : Nat` for degree parameter `d`. -/
def rawORDualWeight (d w : Nat) : ℚ :=
  if w = 0 then -1
  else ∑ i : Fin (d + 1), if quadNodeNat i.val = w then quadLagrangeWeight d i else 0

/-- Total `L₁` normalization factor `1 + ∑ i, |quadLagrangeWeight d i|`. -/
def rawORL1Norm (d : Nat) : ℚ :=
  1 + ∑ i : Fin (d + 1), |quadLagrangeWeight d i|

/-- `rawORL1Norm d` lies in `[1, 281 / 128]`. -/
theorem rawORL1Norm_bounds (d : Nat) :
    (1 : ℚ) ≤ rawORL1Norm d ∧ rawORL1Norm d ≤ (281 / 128 : ℚ) := by
  dsimp only [rawORL1Norm]
  have hnn : 0 ≤ ∑ i : Fin (d + 1), |quadLagrangeWeight d i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle := sum_abs_quadLagrangeWeight_le d
  exact ⟨by linarith, by linarith⟩

/-- Normalized explicit univariate dual weight for `OR_n`. -/
def orDualUnivar (n w : Nat) : ℚ :=
  rawORDualWeight (Nat.sqrt ((n - 1) / 32)) w / rawORL1Norm (Nat.sqrt ((n - 1) / 32))

/-- **Explicit Closed-Form Dual Witness for `OR_n` (`explicitORDual n`):**
choice-free rational dual polynomial lifted via `symmDual`. -/
def explicitORDual (n : Nat) : Assignment n → ℚ :=
  symmDual n (orDualUnivar n)

/-- **Explicit Closed-Form Dual Witness for `AND_m` (`explicitANDDual m`):**
obtained by negating `explicitORDual m` and flipping input bits. -/
def explicitANDDual (m : Nat) : Assignment m → ℚ :=
  fun z => -(explicitORDual m (fun i => !z i))

private theorem quadNodeNat_inj {d : Nat} :
    Function.Injective (fun i : Fin (d + 1) => quadNodeNat i.val) := by
  intro a b h
  dsimp only [quadNodeNat] at h
  exact Fin.ext (by nlinarith)

private theorem quadNodeNat_pos (i : Nat) : 1 ≤ quadNodeNat i := by
  dsimp only [quadNodeNat]; omega

private theorem quadNodeNat_le_n {n : Nat} (hn : 1 ≤ n)
    (i : Fin (Nat.sqrt ((n - 1) / 32) + 1)) : quadNodeNat i.val ≤ n := by
  have hle : i.val ≤ Nat.sqrt ((n - 1) / 32) := Nat.lt_succ_iff.mp i.isLt
  have hsq : quadNodeNat i.val ≤ quadNodeNat (Nat.sqrt ((n - 1) / 32)) := by
    dsimp only [quadNodeNat]
    have : i.val ^ 2 ≤ (Nat.sqrt ((n - 1) / 32)) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  exact le_trans hsq (quadNodeNat_sqrt_le hn)

private theorem sum_rawORDualWeight_eval {n : Nat} (hn : 1 ≤ n) (p : Polynomial ℚ)
    (hp : p.degree < ((orDualDeg n : Nat) : WithBot ℕ)) :
    (∑ w ∈ Finset.range (n + 1), rawORDualWeight (Nat.sqrt ((n - 1) / 32)) w *
      p.eval (w : ℚ)) = 0 := by
  let d := Nat.sqrt ((n - 1) / 32)
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : rawORDualWeight d 0 * p.eval (0 : ℚ) = -p.eval 0 := by
    simp [rawORDualWeight]
  have htail : (∑ w ∈ Finset.Icc 1 n, rawORDualWeight d w * p.eval (w : ℚ)) =
      ∑ i : Fin (d + 1), p.eval (quadNodeQ i.val) * quadLagrangeWeight d i := by
    have hcongr : ∀ w ∈ Finset.Icc 1 n,
        rawORDualWeight d w * p.eval (w : ℚ) =
          ∑ i : Fin (d + 1),
            (if quadNodeNat i.val = w then quadLagrangeWeight d i * p.eval (w : ℚ)
            else 0) := fun w hw => by
      have hw0 : w ≠ 0 := by have := (Finset.mem_Icc.mp hw).1; omega
      dsimp only [rawORDualWeight]
      simp only [hw0, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : quadNodeNat i.val ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨quadNodeNat_pos i.val, quadNodeNat_le_n hn i⟩
    have hcongr_w : ∀ w ∈ Finset.Icc 1 n,
        (if quadNodeNat i.val = w then quadLagrangeWeight d i * p.eval (w : ℚ) else 0) =
          if w = quadNodeNat i.val then
            p.eval (quadNodeQ i.val) * quadLagrangeWeight d i
          else 0 := fun w _ => by
      by_cases hw : w = quadNodeNat i.val
      · subst hw
        have hcast : ((quadNodeNat i.val : Nat) : ℚ) = quadNodeQ i.val := by
          dsimp only [quadNodeNat, quadNodeQ]; push_cast; ring
        simp [hcast, mul_comm]
      · have hw' : ¬ (quadNodeNat i.val = w) := fun h => hw h.symm
        simp [hw, hw']
    rw [Finset.sum_congr rfl hcongr_w, Finset.sum_ite_eq']
    simp [hmem]
  have hp' : p.degree < ((d + 1 : Nat) : WithBot ℕ) := hp
  change rawORDualWeight d 0 * p.eval (0 : ℚ) +
      ∑ w ∈ Finset.Icc 1 n, rawORDualWeight d w * p.eval (w : ℚ) = 0
  rw [h0, htail, ← poly_lagrange_quad_eval_zero d p hp']
  ring

/-- `explicitORDual n` has pure high degree at least `orDualDeg n = Nat.sqrt ((n - 1) / 32) + 1`. -/
theorem explicitORDual_pureHighDeg {n : Nat} (hn : 1 ≤ n) :
    PureHighDeg ℚ (explicitORDual n) (orDualDeg n) := by
  have hDn : orDualDeg n ≤ n + 1 := by
    have h1 := quadNodeNat_sqrt_le hn
    dsimp only [orDualDeg, quadNodeNat] at h1 ⊢
    have hle : Nat.sqrt ((n - 1) / 32) ≤ (Nat.sqrt ((n - 1) / 32)) ^ 2 := by nlinarith
    omega
  refine symmDual_pureHighDeg hDn (orDualUnivar n) fun q hq => ?_
  dsimp only [orDualUnivar]
  have hrew : ∀ w ∈ Finset.range (n + 1),
      (rawORDualWeight (Nat.sqrt ((n - 1) / 32)) w /
        rawORL1Norm (Nat.sqrt ((n - 1) / 32))) * q.eval (w : ℚ) =
      (rawORL1Norm (Nat.sqrt ((n - 1) / 32)))⁻¹ *
        (rawORDualWeight (Nat.sqrt ((n - 1) / 32)) w * q.eval (w : ℚ)) := fun w _ => by ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_rawORDualWeight_eval hn q hq, mul_zero]

/-- `explicitORDual n` has unit `L₁` norm (`l1Norm (explicitORDual n) = 1`) for all `n ≥ 1`. -/
theorem explicitORDual_l1Norm {n : Nat} (hn : 1 ≤ n) :
    l1Norm (explicitORDual n) = 1 := by
  let d := Nat.sqrt ((n - 1) / 32)
  have hnorm_pos : 0 < rawORL1Norm d := by linarith [(rawORL1Norm_bounds d).1]
  have hnorm_ne : rawORL1Norm d ≠ 0 := ne_of_gt hnorm_pos
  dsimp only [explicitORDual]
  rw [symmDual_l1Norm]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : |orDualUnivar n 0| = 1 / rawORL1Norm d := by
    dsimp only [orDualUnivar, rawORDualWeight]
    change |-1 / rawORL1Norm d| = 1 / rawORL1Norm d
    rw [abs_div, abs_neg, abs_one, abs_of_pos hnorm_pos]
  have htail : (∑ w ∈ Finset.Icc 1 n, |orDualUnivar n w|) =
      (∑ i : Fin (d + 1), |quadLagrangeWeight d i|) / rawORL1Norm d := by
    have hcongr1 : ∀ w ∈ Finset.Icc 1 n,
        |orDualUnivar n w| = |rawORDualWeight d w| * (rawORL1Norm d)⁻¹ := fun w _ => by
      dsimp only [orDualUnivar]
      change |rawORDualWeight d w / rawORL1Norm d| = _
      rw [abs_div, abs_of_pos hnorm_pos, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hcongr1, ← Finset.sum_mul, ← div_eq_mul_inv]
    congr 1
    have hcongr2 : ∀ w ∈ Finset.Icc 1 n,
        |rawORDualWeight d w| =
          ∑ i : Fin (d + 1), if quadNodeNat i.val = w then |quadLagrangeWeight d i| else 0 := by
      intro w hw
      have hw0 : w ≠ 0 := by have := (Finset.mem_Icc.mp hw).1; omega
      dsimp only [rawORDualWeight]
      simp only [hw0, ↓reduceIte]
      by_cases hex : ∃ i : Fin (d + 1), quadNodeNat i.val = w
      · obtain ⟨i₀, hi₀⟩ := hex
        have huniq1 : (∑ i : Fin (d + 1), if quadNodeNat i.val = w then quadLagrangeWeight d i
            else 0) = quadLagrangeWeight d i₀ := by
          have hcon : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
              (if quadNodeNat i.val = w then quadLagrangeWeight d i else 0) =
                if i = i₀ then quadLagrangeWeight d i₀ else 0 := fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · have hne : quadNodeNat i.val ≠ w := fun h =>
                hi (quadNodeNat_inj (h.trans hi₀.symm))
              simp [hi, hne]
          rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
          simp
        have huniq2 : (∑ i : Fin (d + 1), if quadNodeNat i.val = w then |quadLagrangeWeight d i|
            else 0) = |quadLagrangeWeight d i₀| := by
          have hcon : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
              (if quadNodeNat i.val = w then |quadLagrangeWeight d i| else 0) =
                if i = i₀ then |quadLagrangeWeight d i₀| else 0 := fun i _ => by
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · have hne : quadNodeNat i.val ≠ w := fun h =>
                hi (quadNodeNat_inj (h.trans hi₀.symm))
              simp [hi, hne]
          rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
          simp
        rw [huniq1, huniq2]
      · have hzero1 : (∑ i : Fin (d + 1), if quadNodeNat i.val = w then quadLagrangeWeight d i
            else 0) = 0 := Finset.sum_eq_zero fun i _ => by
          have hne : quadNodeNat i.val ≠ w := fun h => hex ⟨i, h⟩
          simp [hne]
        have hzero2 : (∑ i : Fin (d + 1), if quadNodeNat i.val = w then |quadLagrangeWeight d i|
            else 0) = 0 := Finset.sum_eq_zero fun i _ => by
          have hne : quadNodeNat i.val ≠ w := fun h => hex ⟨i, h⟩
          simp [hne]
        rw [hzero1, hzero2, abs_zero]
    rw [Finset.sum_congr rfl hcongr2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : quadNodeNat i.val ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨quadNodeNat_pos i.val, quadNodeNat_le_n hn i⟩
    have hcon : ∀ w ∈ Finset.Icc 1 n,
        (if quadNodeNat i.val = w then |quadLagrangeWeight d i| else 0) =
          if w = quadNodeNat i.val then |quadLagrangeWeight d i| else 0 := fun w _ => by
      by_cases hw : w = quadNodeNat i.val
      · subst hw; simp
      · simp [hw, Ne.symm hw]
    rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
    simp [hmem]
  rw [h0, htail]
  dsimp only [rawORL1Norm]
  field_simp [hnorm_ne]

/-- Value of `explicitORDual n` at `0^n` is strictly negative (`≤ -128 / 281`), guaranteeing
**zero false positives** for `orBool n`. -/
theorem explicitORDual_at_zero_le {n : Nat} :
    explicitORDual n (fun _ => false) ≤ -(128 / 281 : ℚ) := by
  let d := Nat.sqrt ((n - 1) / 32)
  have hw0 : hammingWeight (fun _ : Fin n => false) = 0 :=
    (hammingWeight_eq_zero_iff _).mpr rfl
  dsimp only [explicitORDual, symmDual]
  rw [hw0, Nat.choose_zero_right, Nat.cast_one, div_one]
  dsimp only [orDualUnivar, rawORDualWeight]
  change -1 / rawORL1Norm d ≤ -(128 / 281 : ℚ)
  obtain ⟨hlo, hhi⟩ := rawORL1Norm_bounds d
  have hpos : 0 < rawORL1Norm d := by linarith
  have h1 : (128 / 281 : ℚ) ≤ 1 / rawORL1Norm d := by
    calc (128 / 281 : ℚ) = 1 / (281 / 128 : ℚ) := by norm_num
      _ ≤ 1 / rawORL1Norm d := one_div_le_one_div_of_le hpos hhi
  rw [neg_div]
  linarith

/-- Zero false-positive property of `explicitORDual n` for `orBool n`:
`sgnBool (explicitORDual n x) = true → orBool n x = true`. -/
theorem explicitORDual_zero_fp {n : Nat} :
    ∀ x : Assignment n, sgnBool (explicitORDual n x) = true → orBool n x = true := by
  intro x hsgn
  by_contra hnot
  have hfalse : orBool n x = false := Bool.eq_false_iff.mpr hnot
  have hx0 : x = fun _ => false := (orBool_eq_false_iff n x).mp hfalse
  rw [hx0] at hsgn
  have h0_nn : (0 : ℚ) ≤ explicitORDual n (fun _ => false) := decide_eq_true_eq.mp hsgn
  linarith [explicitORDual_at_zero_le (n := n)]

/-- Exact correlation lower bound `(256 / 281 : ℚ) ≤ dotPM (explicitORDual n) (orBool n)`
for all `n ≥ 1`. -/
theorem explicitORDual_corr {n : Nat} (hn : 1 ≤ n) :
    (256 / 281 : ℚ) ≤ dotPM (explicitORDual n) (orBool n) := by
  have hdeg : PureHighDeg ℚ (explicitORDual n) (orDualDeg n) := explicitORDual_pureHighDeg hn
  have hD : 1 ≤ orDualDeg n := by dsimp only [orDualDeg]; omega
  have hsum0 : (∑ x : Assignment n, explicitORDual n x) = 0 :=
    pureHighDeg_sum_eq_zero hD hdeg
  dsimp only [explicitORDual] at hsum0 ⊢
  rw [symmDual_sum] at hsum0
  rw [symmDual_dot_orBool]
  have htail : ∑ w ∈ Finset.Icc 1 n, orDualUnivar n w = -orDualUnivar n 0 := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hsum0
    linarith
  rw [htail]
  have hneg : -orDualUnivar n 0 + -orDualUnivar n 0 = -2 * orDualUnivar n 0 := by ring
  rw [hneg]
  have h0 : orDualUnivar n 0 = explicitORDual n (fun _ => false) := by
    have hw0 : hammingWeight (fun _ : Fin n => false) = 0 :=
      (hammingWeight_eq_zero_iff _).mpr rfl
    dsimp only [explicitORDual, symmDual]
    rw [hw0, Nat.choose_zero_right, Nat.cast_one, div_one]
  rw [h0]
  linarith [explicitORDual_at_zero_le (n := n)]

/-- `L₁` error bound for `explicitORDual n` against `orBool n`:
`l1Err (explicitORDual n) (orBool n) ≤ 25 / 562`. -/
theorem explicitORDual_l1Err_le {n : Nat} (hn : 1 ≤ n) :
    l1Err (explicitORDual n) (orBool n) ≤ (25 / 562 : ℚ) := by
  have hid := dotPM_eq_l1Norm_sub_two_l1Err (explicitORDual n) (orBool n)
  rw [explicitORDual_l1Norm hn] at hid
  linarith [explicitORDual_corr hn]

/-- `explicitORDual n` is a dual witness certifying `approxDeg ℚ (orBool n) ε ≥ orDualDeg n`
for all `n ≥ 1` and `ε < 256 / 281`. -/
theorem explicitORDual_isDualWitness {n : Nat} (hn : 1 ≤ n) {ε : ℚ} (hε : ε < 256 / 281) :
    IsDualWitness ℚ (explicitORDual n) (orBool n) (orDualDeg n) ε :=
  ⟨explicitORDual_pureHighDeg hn, explicitORDual_l1Norm hn, lt_of_lt_of_le hε (explicitORDual_corr hn)⟩

private theorem pureHighDeg_flip_and_neg {F : Type} [CommRing F] {n D : Nat}
    {ψ : Assignment n → F} (hψ : PureHighDeg F ψ D) :
    PureHighDeg F (fun x => -(ψ (fun i => !x i))) D := by
  intro S hS
  let flip : Assignment n ≃ Assignment n :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  dsimp only [dotFun]
  have hrew : (∑ x : Assignment n, -ψ (fun i => !x i) * fourierChar F S x) =
      -((-1 : F) ^ S.card) * ∑ x : Assignment n, ψ (flip x) * fourierChar F S (flip x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hchar : fourierChar F S (flip x) = (-1 : F) ^ S.card * fourierChar F S x := by
      dsimp only [fourierChar, flip]
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hx : x i <;> simp [hx]
    rw [hchar]
    have hsq : (-1 : F) ^ S.card * (-1 : F) ^ S.card = 1 := by
      rw [← mul_pow]; simp
    have hfx : flip x = fun i => !x i := rfl
    rw [hfx]
    calc -ψ (fun i => !x i) * fourierChar F S x
        = -((-1 : F) ^ S.card * (-1 : F) ^ S.card) *
            (ψ (fun i => !x i) * fourierChar F S x) := by rw [hsq]; ring
      _ = -(-1 : F) ^ S.card * (ψ (fun i => !x i) * ((-1 : F) ^ S.card * fourierChar F S x)) := by
            ring
  rw [hrew]
  rw [Fintype.sum_equiv flip _ (fun y => ψ y * fourierChar F S y) (fun _ => rfl)]
  have h0 : (∑ y : Assignment n, ψ y * fourierChar F S y) = 0 := hψ S hS
  rw [h0, mul_zero]

/-- Pure high degree of `explicitANDDual m`: `PureHighDeg ℚ (explicitANDDual m) (orDualDeg m)`. -/
theorem explicitANDDual_pureHighDeg {m : Nat} (hm : 1 ≤ m) :
    PureHighDeg ℚ (explicitANDDual m) (orDualDeg m) :=
  pureHighDeg_flip_and_neg (explicitORDual_pureHighDeg hm)

/-- Unit `L₁` norm of `explicitANDDual m`. -/
theorem explicitANDDual_l1Norm {m : Nat} (hm : 1 ≤ m) :
    l1Norm (explicitANDDual m) = 1 := by
  let flip : Assignment m ≃ Assignment m :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  dsimp only [l1Norm, explicitANDDual]
  have hrew : (∑ x : Assignment m, |-explicitORDual m (fun i => !x i)|) =
      ∑ x : Assignment m, |explicitORDual m (flip x)| :=
    Finset.sum_congr rfl fun x _ => by simp [flip, abs_neg]
  rw [hrew]
  rw [Fintype.sum_equiv flip _ (fun y => |explicitORDual m y|) (fun _ => rfl)]
  exact explicitORDual_l1Norm hm

/-- Correlation lower bound `(256 / 281 : ℚ) ≤ dotPM (explicitANDDual m) (andBool m)`
for all `m ≥ 1`. -/
theorem explicitANDDual_corr {m : Nat} (hm : 1 ≤ m) :
    (256 / 281 : ℚ) ≤ dotPM (explicitANDDual m) (andBool m) := by
  let flip : Assignment m ≃ Assignment m :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  have hdem : ∀ x : Assignment m, andBool m x = !(orBool m (flip x)) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [andBool_eq_true_iff]
    constructor
    · intro hx
      simp only [Bool.not_eq_true']
      by_contra hnt
      obtain ⟨i, hi⟩ := (orBool_eq_true_iff m (flip x)).mp (Bool.eq_true_of_not_eq_false hnt)
      change (!x i) = true at hi
      rw [hx i] at hi
      cases hi
    · intro hnot i
      have hfalse : orBool m (flip x) = false := by
        cases h : orBool m (flip x) with
        | false => rfl
        | true => rw [h] at hnot; cases hnot
      have hfl := congrFun ((orBool_eq_false_iff m (flip x)).mp hfalse) i
      change (!x i) = false at hfl
      simpa using hfl
  have heq : dotPM (explicitANDDual m) (andBool m) = dotPM (explicitORDual m) (orBool m) := by
    dsimp only [dotPM, dotFun, explicitANDDual]
    have hcon : ∀ x ∈ (Finset.univ : Finset (Assignment m)),
        -explicitORDual m (fun i => !x i) * boolPM ℚ (andBool m x) =
          explicitORDual m (flip x) * boolPM ℚ (orBool m (flip x)) := fun x _ => by
      rw [hdem x, boolPM_not]
      change -explicitORDual m (flip x) * -boolPM ℚ (orBool m (flip x)) =
        explicitORDual m (flip x) * boolPM ℚ (orBool m (flip x))
      ring
    rw [Finset.sum_congr rfl hcon]
    rw [Fintype.sum_equiv flip _ (fun y => explicitORDual m y * boolPM ℚ (orBool m y)) (fun _ => rfl)]
  rw [heq]
  exact explicitORDual_corr hm

/-- `explicitANDDual m` is a dual witness certifying `approxDeg ℚ (andBool m) ε ≥ orDualDeg m`
for all `m ≥ 1` and `ε < 256 / 281`. -/
theorem explicitANDDual_isDualWitness {m : Nat} (hm : 1 ≤ m) {ε : ℚ} (hε : ε < 256 / 281) :
    IsDualWitness ℚ (explicitANDDual m) (andBool m) (orDualDeg m) ε :=
  ⟨explicitANDDual_pureHighDeg hm, explicitANDDual_l1Norm hm,
    lt_of_lt_of_le hε (explicitANDDual_corr hm)⟩

/-! ## Section 3: Nisan–Szegedy Chebyshev `O(√n)` Upper Bounds & Markov's Inequality -/

private theorem fourierChar_mul_boolPM {F : Type} [CommRing F] {n : Nat}
    (S : Finset (Fin n)) (i : Fin n) (x : Assignment n) :
    fourierChar F S x * boolPM F (x i) =
      if i ∈ S then fourierChar F (S.erase i) x else fourierChar F (insert i S) x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    dsimp only [fourierChar]
    rw [← Finset.prod_erase_mul S (fun j => boolPM F (x j)) hi, mul_assoc, boolPM_sq, mul_one]
  · simp only [hi, ↓reduceIte]
    dsimp only [fourierChar]
    rw [Finset.prod_insert hi, mul_comm]

private theorem hasDegreeLe_mul_boolPM {F : Type} [CommRing F] {n d : Nat} (i : Fin n)
    {p : Assignment n → F} (hp : HasDegreeLe F d p) :
    HasDegreeLe F (d + 1) (fun x => p x * boolPM F (x i)) := by
  obtain ⟨c, hc⟩ := hp
  let filt := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
  let c' : Finset (Fin n) → F := fun T =>
    ∑ S ∈ filt,
      (if (if i ∈ S then S.erase i else insert i S) = T then c S else 0)
  refine ⟨c', fun x => ?_⟩
  dsimp only
  rw [hc x, Finset.sum_mul]
  let filt1 := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d + 1)
  have hmap_in : ∀ S ∈ filt, (if i ∈ S then S.erase i else insert i S) ∈ filt1 := by
    intro S hS
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact le_trans Finset.card_erase_le (Nat.le_succ_of_le hSd)
    · simp only [hi, ↓reduceIte, Finset.card_insert_of_notMem hi]
      omega
  have hRHS : (∑ T ∈ filt1, c' T * fourierChar F T x) =
      ∑ S ∈ filt, c S * fourierChar F (if i ∈ S then S.erase i else insert i S) x := by
    dsimp only [c']
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    let T₀ := if i ∈ S then S.erase i else insert i S
    have hT₀ : T₀ ∈ filt1 := hmap_in S hS
    have hcon : ∀ T ∈ filt1,
        (if T₀ = T then c S else 0) * fourierChar F T x =
          if T = T₀ then c S * fourierChar F T₀ x else 0 := fun T _ => by
      by_cases h : T = T₀
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
    simp [hT₀, T₀]
  rw [hRHS]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_assoc, fourierChar_mul_boolPM]
  by_cases hi : i ∈ S <;> simp [hi]

private theorem hasDegreeLe_const {F : Type} [CommRing F] {n : Nat} (a : F) :
    HasDegreeLe F 0 (fun _ : Assignment n => a) := by
  refine ⟨fun S => if S = ∅ then a else 0, fun x => ?_⟩
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 0) = {∅} := by
    ext S; simp
  rw [hfilt, Finset.sum_singleton]
  simp

private theorem hasDegreeLe_hammingWeight {n : Nat} :
    HasDegreeLe ℝ 1 (fun x : Assignment n => (hammingWeight x : ℝ)) := by
  have heq : (fun x : Assignment n => (hammingWeight x : ℝ)) =
      fun x => ∑ i : Fin n, ((1 : ℝ) / 2) * (1 + boolPM ℝ (x i)) := by
    ext x
    dsimp only [hammingWeight]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hx : x i
    · simp [hx, boolPM_false]
    · simp [hx, boolPM_true]; norm_num
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      HasDegreeLe ℝ 1 (fun x => ∑ i ∈ s, ((1 : ℝ) / 2) * (1 + boolPM ℝ (x i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact hasDegreeLe_zero ℝ 1
    | @insert i s hi ih =>
        have heq_ins :
            (fun x : Assignment n => ∑ j ∈ insert i s, ((1 : ℝ) / 2) * (1 + boolPM ℝ (x j))) =
              (fun x : Assignment n => ((1 : ℝ) / 2) * (1 + boolPM ℝ (x i))) +
                (fun x : Assignment n => ∑ j ∈ s, ((1 : ℝ) / 2) * (1 + boolPM ℝ (x j))) := by
          ext x
          simp [Finset.sum_insert hi]
        rw [heq_ins]
        refine hasDegreeLe_add ?_ ih
        have hlin : (fun x : Assignment n => ((1 : ℝ) / 2) * (1 + boolPM ℝ (x i))) =
            ((1 : ℝ) / 2) • ((fun _ => (1 : ℝ)) + fun x => boolPM ℝ (x i)) := by
          ext x; simp
        have hfc : (fun x : Assignment n => boolPM ℝ (x i)) =
            fourierChar ℝ ({i} : Finset (Fin n)) := by
          ext x; simp [fourierChar]
        rw [hlin, hfc]
        exact hasDegreeLe_smul _ (hasDegreeLe_add (hasDegreeLe_mono (Nat.zero_le 1) (hasDegreeLe_const 1))
          (hasDegreeLe_fourierChar (by simp)))
  exact hsum Finset.univ

private theorem hasDegreeLe_mul_hammingWeight {n d : Nat} {p : Assignment n → ℝ}
    (hp : HasDegreeLe ℝ d p) :
    HasDegreeLe ℝ (d + 1) (fun x => p x * (hammingWeight x : ℝ)) := by
  have heq : (fun x : Assignment n => p x * (hammingWeight x : ℝ)) =
      fun x => ∑ i : Fin n, ((1 : ℝ) / 2) * (p x + p x * boolPM ℝ (x i)) := by
    ext x
    have hhw : (hammingWeight x : ℝ) = ∑ i : Fin n, ((1 : ℝ) / 2) * (1 + boolPM ℝ (x i)) := by
      dsimp only [hammingWeight]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hx : x i
      · simp [hx, boolPM_false]
      · simp [hx, boolPM_true]; norm_num
    rw [hhw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      HasDegreeLe ℝ (d + 1) (fun x => ∑ i ∈ s, ((1 : ℝ) / 2) * (p x + p x * boolPM ℝ (x i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact hasDegreeLe_zero ℝ (d + 1)
    | @insert i s hi ih =>
        have heq_ins :
            (fun x : Assignment n => ∑ j ∈ insert i s, ((1 : ℝ) / 2) * (p x + p x * boolPM ℝ (x j))) =
              (fun x : Assignment n => ((1 : ℝ) / 2) * (p x + p x * boolPM ℝ (x i))) +
                (fun x : Assignment n => ∑ j ∈ s, ((1 : ℝ) / 2) * (p x + p x * boolPM ℝ (x j))) := by
          ext x; simp [Finset.sum_insert hi]
        rw [heq_ins]
        refine hasDegreeLe_add ?_ ih
        have hlin : (fun x : Assignment n => ((1 : ℝ) / 2) * (p x + p x * boolPM ℝ (x i))) =
            ((1 : ℝ) / 2) • (p + fun x => p x * boolPM ℝ (x i)) := by
          ext x; simp
        rw [hlin]
        exact hasDegreeLe_smul _ (hasDegreeLe_add (hasDegreeLe_mono (Nat.le_succ d) hp)
          (hasDegreeLe_mul_boolPM i hp))
  exact hsum Finset.univ

private theorem hasDegreeLe_pow_hammingWeight (n k : Nat) :
    HasDegreeLe ℝ k (fun x : Assignment n => (hammingWeight x : ℝ) ^ k) := by
  induction k with
  | zero =>
      simp only [pow_zero]
      exact hasDegreeLe_const 1
  | succ k ih =>
      simp only [pow_succ]
      exact hasDegreeLe_mul_hammingWeight ih

/-- Any univariate real polynomial `P : Polynomial ℝ` evaluated on `hammingWeight x` has
multilinear Fourier degree at most `P.natDegree`. -/
theorem hasDegreeLe_eval_hammingWeight (n : Nat) (P : Polynomial ℝ) :
    HasDegreeLe ℝ P.natDegree (fun x : Assignment n => P.eval (hammingWeight x : ℝ)) := by
  have heq : (fun x : Assignment n => P.eval (hammingWeight x : ℝ)) =
      fun x => ∑ k ∈ P.support, P.coeff k * (hammingWeight x : ℝ) ^ k := by
    ext x
    conv_lhs => rw [P.as_sum_support, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [heq]
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ P.natDegree) →
      HasDegreeLe ℝ P.natDegree (fun x : Assignment n => ∑ k ∈ s, P.coeff k * (hammingWeight x : ℝ) ^ k) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact hasDegreeLe_zero ℝ P.natDegree
    | @insert k s hk ih =>
        have hk_le : k ≤ P.natDegree := hs k (Finset.mem_insert_self k s)
        have hs_le : ∀ j ∈ s, j ≤ P.natDegree := fun j hj => hs j (Finset.mem_insert_of_mem hj)
        have heq_ins : (fun x : Assignment n => ∑ j ∈ insert k s, P.coeff j * (hammingWeight x : ℝ) ^ j) =
            (fun x => P.coeff k * (hammingWeight x : ℝ) ^ k) +
              (fun x => ∑ j ∈ s, P.coeff j * (hammingWeight x : ℝ) ^ j) := by
          ext x; simp [Finset.sum_insert hk]
        rw [heq_ins]
        refine hasDegreeLe_add ?_ (ih hs_le)
        exact hasDegreeLe_mono hk_le (hasDegreeLe_smul (P.coeff k) (hasDegreeLe_pow_hammingWeight n k))
  exact hsum P.support fun k hk => Polynomial.le_natDegree_of_mem_supp k hk

/-- Chebyshev bound on `[-1, 1]`: `|(Polynomial.Chebyshev.T ℝ d).eval u| ≤ 1` for `u ∈ [-1, 1]`. -/
theorem abs_chebyshevT_le_one (d : Nat) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ d).eval u| ≤ 1 := by
  rw [← Real.cos_arccos hu.1 hu.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Elementary quadratic growth of Chebyshev polynomials beyond `1`:
for every `d : Nat` and `δ ≥ 0`, `(Polynomial.Chebyshev.T ℝ d).eval (1 + δ) ≥ 1 + d^2 * δ`. -/
theorem chebyshevT_eval_one_add_ge (d : Nat) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 + (d : ℝ) ^ 2 * δ ≤ (Polynomial.Chebyshev.T ℝ d).eval (1 + δ) := by
  have haux : ∀ k : Nat,
      1 + (k : ℝ) ^ 2 * δ ≤ (Polynomial.Chebyshev.T ℝ k).eval (1 + δ) ∧
      (2 * (k : ℝ) + 1) * δ ≤
        (Polynomial.Chebyshev.T ℝ (k + 1 : ℤ)).eval (1 + δ) -
          (Polynomial.Chebyshev.T ℝ k).eval (1 + δ) := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, add_zero, Polynomial.Chebyshev.T_zero, eval_one, le_refl, mul_zero,
          zero_add, one_mul, Int.cast_zero, Polynomial.Chebyshev.T_one, eval_X, true_and]
        linarith
    | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have hstep1 : 1 + ((k + 1 : Nat) : ℝ) ^ 2 * δ ≤
            (Polynomial.Chebyshev.T ℝ (k + 1 : ℤ)).eval (1 + δ) := by
          have hexp : 1 + ((k + 1 : Nat) : ℝ) ^ 2 * δ =
              (1 + (k : ℝ) ^ 2 * δ) + (2 * (k : ℝ) + 1) * δ := by
            push_cast; ring
          rw [hexp]
          linarith
        have hrec := congrArg (fun Q : Polynomial ℝ => Q.eval (1 + δ))
          (Polynomial.Chebyshev.T_add_two ℝ (k : ℤ))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
        have hcast : ((k + 1 : Nat) : ℤ) + 1 = (k : ℤ) + 2 := by omega
        have hcast1 : ((k + 1 : Nat) : ℤ) = (k : ℤ) + 1 := by omega
        rw [hcast, hcast1, hrec]
        have hdiff_id : (2 * (1 + δ) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (1 + δ) -
              (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 + δ)) -
              (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (1 + δ) =
            ((Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (1 + δ) -
              (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 + δ)) +
              2 * δ * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (1 + δ) := by ring
        rw [hdiff_id]
        have htk : 1 ≤ (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (1 + δ) := by
          have hnn : 0 ≤ ((k + 1 : Nat) : ℝ) ^ 2 * δ := by positivity
          linarith
        have h2d : 2 * δ ≤ 2 * δ * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (1 + δ) := by
          nlinarith
        have h2k : (2 * ((k + 1 : Nat) : ℝ) + 1) * δ = (2 * (k : ℝ) + 1) * δ + 2 * δ := by
          push_cast; ring
        refine ⟨by simpa [hcast1] using hstep1, ?_⟩
        rw [h2k]
        linarith
  exact (haux d).1

/-- **Nisan–Szegedy Chebyshev Upper Bound for `OR_n` (`orBool_approxDeg_le_chebyshev`):**
for every `n ≥ 1`, `ApproxDegLe ℝ (orBool n) (1 / 3) (2 * Nat.sqrt n + 2)`. -/
theorem orBool_approxDeg_le_chebyshev {n : Nat} (hn : 1 ≤ n) :
    ApproxDegLe ℝ (orBool n) (1 / 3 : ℝ) (2 * Nat.sqrt n + 2) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hdeg1 : HasDegreeLe ℝ 1 (fun x : Assignment 1 => boolPM ℝ (orBool 1 x)) := by
      have heq : (fun x : Assignment 1 => boolPM ℝ (orBool 1 x)) =
          fun x => boolPM ℝ (x 0) := by
        ext x
        have hor : orBool 1 x = x 0 := by
          apply Bool.eq_iff_iff.mpr
          rw [orBool_eq_true_iff]
          constructor
          · rintro ⟨i, hi⟩
            rw [Fin.eq_zero i] at hi
            exact hi
          · intro h
            exact ⟨0, h⟩
        rw [hor]
      have hfc : (fun x : Assignment 1 => boolPM ℝ (x 0)) =
          fourierChar ℝ ({0} : Finset (Fin 1)) := by
        ext x; simp [fourierChar]
      rw [heq, hfc]
      exact hasDegreeLe_fourierChar (by simp)
    refine ⟨fun x => boolPM ℝ (orBool 1 x), hasDegreeLe_mono (by norm_num) hdeg1, fun x => ?_⟩
    norm_num
  · have hn2 : 2 ≤ n := by omega
    let d := 2 * Nat.sqrt n + 2
    let u : Polynomial ℝ := C ((n + 1 : ℝ) / (n - 1 : ℝ)) - C ((2 : ℝ) / (n - 1 : ℝ)) * X
    let Td := Polynomial.Chebyshev.T ℝ (d : ℤ)
    let Q := Td.comp u
    let c0 := Q.eval 0
    have hu_eval : ∀ t : ℝ, u.eval t = ((n : ℝ) + 1 - 2 * t) / ((n : ℝ) - 1) := fun t => by
      dsimp only [u]
      simp only [eval_sub, eval_C, eval_mul, eval_X]
      ring
    have hu0 : u.eval 0 = 1 + (2 : ℝ) / ((n : ℝ) - 1) := by
      rw [hu_eval]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      field_simp [hn1_ne]
      ring
    have hc0_ge : 9 ≤ c0 := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hδ_nn : (0 : ℝ) ≤ (2 : ℝ) / ((n : ℝ) - 1) := div_nonneg (by norm_num) (le_of_lt hn1_pos)
      have hT := chebyshevT_eval_one_add_ge d hδ_nn
      have hd_sq : (n : ℝ) ≤ ((Nat.sqrt n + 1 : Nat) : ℝ) ^ 2 := by
        have := Nat.lt_succ_sqrt n
        have h1 : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := by simpa [Nat.pow_two] using this
        exact_mod_cast (by omega : n ≤ (Nat.sqrt n + 1) ^ 2)
      have hd_eq : (d : ℝ) = 2 * ((Nat.sqrt n + 1 : Nat) : ℝ) := by
        dsimp only [d]; push_cast; ring
      have hgrowth : (8 : ℝ) ≤ (d : ℝ) ^ 2 * ((2 : ℝ) / ((n : ℝ) - 1)) := by
        have hn1_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
        rw [hd_eq]
        have h1 : 8 * ((n : ℝ) - 1) ≤ (2 * ((Nat.sqrt n + 1 : Nat) : ℝ)) ^ 2 * 2 := by nlinarith
        calc (8 : ℝ) = (8 * ((n : ℝ) - 1)) / ((n : ℝ) - 1) := by
              field_simp [ne_of_gt hn1_pos]
          _ ≤ ((2 * ((Nat.sqrt n + 1 : Nat) : ℝ)) ^ 2 * 2) / ((n : ℝ) - 1) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hn1_pos)
          _ = (2 * ((Nat.sqrt n + 1 : Nat) : ℝ)) ^ 2 * (2 / ((n : ℝ) - 1)) := by ring
      have hc0_eq : c0 = Td.eval (1 + (2 : ℝ) / ((n : ℝ) - 1)) := by
        dsimp only [c0, Q]
        rw [eval_comp, hu0]
      rw [hc0_eq]
      linarith
    have hc0_ne : c0 ≠ 0 := by linarith
    let P : Polynomial ℝ := C 1 - C (2 / c0) * Q
    have hP_deg : P.natDegree ≤ d := by
      have hQ_deg : Q.natDegree ≤ d := by
        dsimp only [Q, Td]
        have hTdeg : (Polynomial.Chebyshev.T ℝ (d : ℤ)).natDegree = d := by
          simp
        have hudeg : u.natDegree ≤ 1 := by
          dsimp only [u]
          exact le_trans (natDegree_sub_le _ _) (max_le (by simp)
            (le_trans (natDegree_C_mul_le _ _) (by simp)))
        exact le_trans natDegree_comp_le (by
          rw [hTdeg]
          exact (Nat.mul_le_mul_left d hudeg).trans_eq (Nat.mul_one d))
      dsimp only [P]
      exact le_trans (natDegree_sub_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) hQ_deg))
    refine ⟨fun x => P.eval (hammingWeight x : ℝ),
      hasDegreeLe_mono hP_deg (hasDegreeLe_eval_hammingWeight n P), fun x => ?_⟩
    by_cases hx : orBool n x = true
    · rw [hx, boolPM_true]
      have hw_pos : 1 ≤ hammingWeight x := by
        obtain ⟨i, hi⟩ := (orBool_eq_true_iff n x).mp hx
        dsimp only [hammingWeight]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hw_le : hammingWeight x ≤ n := hammingWeight_le x
      have hu_mem : u.eval (hammingWeight x : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [hu_eval]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hw1' : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast hw_pos
        have hwn' : (hammingWeight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le
        constructor
        · rw [le_div_iff₀ hn1_pos]; linarith
        · rw [div_le_one hn1_pos]; linarith
      have hQ_abs : |Q.eval (hammingWeight x : ℝ)| ≤ 1 := by
        dsimp only [Q, Td]
        rw [eval_comp]
        exact abs_chebyshevT_le_one d hu_mem
      have hP_diff : P.eval (hammingWeight x : ℝ) - 1 = -(2 / c0 * Q.eval (hammingWeight x : ℝ)) := by
        dsimp only [P]
        simp only [eval_sub, eval_C, eval_mul]
        ring
      rw [hP_diff, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / c0)]
      have h2c0 : 2 / c0 ≤ (2 / 9 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      calc (2 / c0) * |Q.eval (hammingWeight x : ℝ)|
          ≤ (2 / c0) * 1 := mul_le_mul_of_nonneg_left hQ_abs (by positivity)
        _ = 2 / c0 := mul_one _
        _ ≤ 2 / 9 := h2c0
        _ ≤ 1 / 3 := by norm_num
    · have hxf : orBool n x = false := Bool.eq_false_iff.mpr hx
      have hx0 : x = fun _ => false := (orBool_eq_false_iff n x).mp hxf
      have hw0 : hammingWeight x = 0 := (hammingWeight_eq_zero_iff x).mpr hx0
      rw [hxf, boolPM_false]
      dsimp only
      rw [hw0, Nat.cast_zero]
      have hP0 : P.eval 0 = -1 := by
        dsimp only [P]
        simp only [eval_sub, eval_C, eval_mul]
        change 1 - 2 / c0 * c0 = -1
        field_simp [hc0_ne]
        ring
      rw [hP0]
      norm_num

/-- **Nisan–Szegedy Chebyshev Upper Bound for `AND_m` (`andBool_approxDeg_le_chebyshev`):**
for every `m ≥ 1`, `ApproxDegLe ℝ (andBool m) (1 / 3) (2 * Nat.sqrt m + 2)`. -/
theorem andBool_approxDeg_le_chebyshev {m : Nat} (hm : 1 ≤ m) :
    ApproxDegLe ℝ (andBool m) (1 / 3 : ℝ) (2 * Nat.sqrt m + 2) := by
  obtain ⟨p, ⟨c, hc⟩, hbound⟩ := orBool_approxDeg_le_chebyshev hm
  refine ⟨fun x => -(p (fun i => !x i)), ⟨fun S => -((-1 : ℝ) ^ S.card * c S), fun x => ?_⟩,
    fun x => ?_⟩
  · dsimp only
    rw [hc (fun i => !x i), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hchar : fourierChar ℝ S (fun i => !x i) = (-1 : ℝ) ^ S.card * fourierChar ℝ S x := by
      dsimp only [fourierChar]
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hx : x i <;> simp [hx]
    rw [hchar]
    ring
  · have hdem : andBool m x = !(orBool m (fun i => !x i)) := by
      apply Bool.eq_iff_iff.mpr
      rw [andBool_eq_true_iff]
      constructor
      · intro hx
        simp only [Bool.not_eq_true']
        by_contra hnt
        obtain ⟨i, hi⟩ := (orBool_eq_true_iff m (fun i => !x i)).mp
          (Bool.eq_true_of_not_eq_false hnt)
        rw [hx i] at hi
        cases hi
      · intro hnot i
        have hfalse : orBool m (fun i => !x i) = false := by
          cases h : orBool m (fun i => !x i) with
          | false => rfl
          | true => rw [h] at hnot; cases hnot
        have hfl := congrFun ((orBool_eq_false_iff m (fun i => !x i)).mp hfalse) i
        simpa using hfl
    rw [hdem, boolPM_not, show -p (fun i => !x i) - -boolPM ℝ (orBool m (fun i => !x i)) =
      -(p (fun i => !x i) - boolPM ℝ (orBool m (fun i => !x i))) by ring, abs_neg]
    exact hbound (fun i => !x i)

/-- **Tight `Θ(√n)` Approximate Degree of `OR_n` (`orBool_tight_theta_sqrt`):**
combines our explicit dual lower bound with the Chebyshev upper bound. -/
theorem orBool_tight_theta_sqrt {n : Nat} (hn : 1 ≤ n) :
    n ≤ 32 * (approxDeg ℝ (orBool n) (1 / 3 : ℝ)) ^ 2 ∧
      approxDeg ℝ (orBool n) (1 / 3 : ℝ) ≤ 2 * Nat.sqrt n + 2 := by
  have hdualQ := explicitORDual_isDualWitness hn (by norm_num : (1 / 3 : ℚ) < 256 / 281)
  have hdualR := isDualWitness_rat_cast_real hdualQ
  rw [show ((1 / 3 : ℚ) : ℝ) = (1 / 3 : ℝ) by norm_num] at hdualR
  have hle_deg := le_approxDeg_of_dual (by norm_num : (0 : ℝ) ≤ 1 / 3) hdualR
  have h32 := le_32_mul_orDualDeg_sq hn
  have hsq : (orDualDeg n) ^ 2 ≤ (approxDeg ℝ (orBool n) (1 / 3 : ℝ)) ^ 2 :=
    Nat.pow_le_pow_left hle_deg 2
  refine ⟨le_trans h32 (Nat.mul_le_mul_left 32 hsq), approxDeg_le (orBool_approxDeg_le_chebyshev hn)⟩

/-- **Markov Endpoint Inequality (`markov_endpoint_ineq`):**
any real polynomial `P : Polynomial ℝ` of degree `≤ d` bounded by `|P.eval x| ≤ 1` on `[-1, 1]`
satisfies `|(derivative P).eval 1| ≤ d^2` and `|(derivative P).eval (-1)| ≤ d^2`. -/
theorem markov_endpoint_ineq {d : Nat} {P : Polynomial ℝ}
    (hPdeg : P.degree ≤ (d : WithBot ℕ)) (hPbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    |(derivative P).eval 1| ≤ (d : ℝ) ^ 2 ∧ |(derivative P).eval (-1)| ≤ (d : ℝ) ^ 2 := by
  have hpos1 : (derivative P).eval 1 ≤ (d : ℝ) ^ 2 := by
    have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) le_rfl hPdeg hPbnd
    simpa [Polynomial.Chebyshev.derivative_T_eval_one] using h
  have hneg1 : -(derivative P).eval 1 ≤ (d : ℝ) ^ 2 := by
    have hmdeg : (-P).degree ≤ (d : WithBot ℕ) := by simpa using hPdeg
    have hmbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval x| ≤ 1 := fun x hx => by
      simpa [abs_neg] using hPbnd x hx
    have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) le_rfl hmdeg hmbnd
    simpa [Polynomial.Chebyshev.derivative_T_eval_one] using h
  let Q := P.comp (-X)
  have hQdeg : Q.degree ≤ (d : WithBot ℕ) := by
    dsimp only [Q]
    have hPnat : P.natDegree ≤ d := by
      rcases eq_or_ne P 0 with rfl | hP0
      · simp
      · exact WithBot.coe_le_coe.mp (le_trans (le_of_eq (degree_eq_natDegree hP0).symm) hPdeg)
    have hQnat : (P.comp (-X)).natDegree ≤ d := by
      have hmx : (-X : Polynomial ℝ).natDegree ≤ 1 := by simp
      exact le_trans natDegree_comp_le (le_trans (Nat.mul_le_mul hPnat hmx) (by omega))
    exact le_trans degree_le_natDegree (WithBot.coe_le_coe.mpr hQnat)
  have hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := fun x hx => by
    dsimp only [Q]
    rw [eval_comp, eval_neg, eval_X]
    exact hPbnd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hQpos : (derivative Q).eval 1 ≤ (d : ℝ) ^ 2 := by
    have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) le_rfl hQdeg hQbnd
    simpa [Polynomial.Chebyshev.derivative_T_eval_one] using h
  have hQneg : -(derivative Q).eval 1 ≤ (d : ℝ) ^ 2 := by
    have hmdeg : (-Q).degree ≤ (d : WithBot ℕ) := by simpa using hQdeg
    have hmbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(-Q).eval x| ≤ 1 := fun x hx => by
      simpa [abs_neg] using hQbnd x hx
    have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) le_rfl hmdeg hmbnd
    simpa [Polynomial.Chebyshev.derivative_T_eval_one] using h
  have hQ_deriv : (derivative Q).eval 1 = -(derivative P).eval (-1) := by
    dsimp only [Q]
    rw [derivative_comp, eval_mul, eval_comp, eval_neg, eval_X, derivative_neg, derivative_X]
    simp
  rw [hQ_deriv] at hQpos hQneg
  exact ⟨abs_le.mpr ⟨by linarith, hpos1⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end PNP.BunThalerAndOrDualConstruction
