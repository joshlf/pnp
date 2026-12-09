/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import PNP.KLMY21MonomialHittingSetLPAndMBS
import PNP.BBCMWBlockSensitivityDegreeCore

/-!
# Sparsity-to-MBS Bound, Monomial Hitting Sets, and Non-Boolean Extensions (KLMY '21)

This module proves the sparsity-to-monotone-block-sensitivity bound (`Lemma 3.1`), the Monomial
Hitting-Set Theorem (`Theorem 1.1`), the real-valued and finite-range generalizations
(`Theorem 1.4`, `Lemma 5.1`, `Theorem 1.5`, `Example 5.2`), the standalone set-system dichotomy
(`Theorem 1.6`), and the remaining foundational examples (`Examples 2.18–2.19`) from
Knop, Lovett, McGuire, and Yuan (*STOC 2021*, `doi:10.1145/3406325.3450999`).

## Main results

* `klmy21_e4_k3_floor_counterexample`: verifies that for `k = 3`, `d = 1`, the half-step decay
  `(1 - d / k) ^ (k / 2) = 2 / 3` strictly exceeds `exp (-1 / 2)` (showing why `⌊k / 2⌋ ≥ k / 3`
  with threshold `d = ⌊3 ln r⌋ + 1` is needed).
* `klmy21_lemma_3_1_mbs_le_log_spar_sq`: **KLMY '21 Lemma 3.1** (using live
  `BBCMWBlockSensitivityDegreeCore.bs_le_exactDeg_sq`), proving
  `MBS(f) ≤ 2 · (⌊3 ln(max 1 r)⌋ + 1)²` for every Boolean `f` of sparsity `r`.
* `klmy21_theorem_1_4_real_poly_hsc`: **KLMY '21 Theorem 1.4**, proving
  `HSC(f) ≤ ⌊6 · MBS(f)² · ln(spar(f))⌋ + 1` (and `0` if `|M(f)| = 0`) for every real-valued
  function `f : {0, 1}^n → ℝ`.
* `klmy21_theorem_1_1_monomial_hitting_set`: **KLMY '21 Theorem 1.1**, proving
  `HSC(f) ≤ 8 · (⌊3 ln(max 1 r)⌋ + 1)⁵ + 1` and exhibiting a monomial hitting set of that size for
  every Boolean `f`.
* `spar_poly_comp_le`, `klmy21_lemma_5_1_counterexample`, `klmy21_lemma_5_1_finite_range_mbs`,
  `klmy21_theorem_1_5_finite_range_hsc`, `klmy21_example_5_2_linear_sum`: sparsity under polynomial
  composition `spar(p ∘ f) ≤ ∑_{j=0}^d r^j ≤ (r + 1)^d`, counterexample `f(x_0, x_1) = x_0 - x_0 x_1`
  refuting the naïve `r^{s-1}` bound (`spar(1 - f) = 3 > 2 = 2^1`), repaired **Lemma 5.1**
  (`MBS(f) = O(s² log²(r + 1))`), repaired **Theorem 1.5** (`HSC(f) = O(s⁴ log⁵(r + 1))`), and
  **Example 5.2** (`x_0 + ⋯ + x_{s-1}`).
* `klmy21_theorem_1_6_set_system_dichotomy` and `klmy21_theorem_1_6_empty_set_counterexample`:
  **KLMY '21 Theorem 1.6** with the required `∅ ∉ F` hypothesis and explicit `F = {∅}, m = 2`
  counterexample without it.
* `example_2_18_and_or` and `example_2_19_redundant_indexing`: exact verifications of **Example 2.18**
  (`MBS = HSC = 2`, `spar = 3^n`) and **Example 2.19** (`spar = 2k`, `HSC ≤ 2`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.KLMY21SparsityMBSAndNonBoolExtensions

open Finset Polynomial
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal bitVal_true bitVal_false mono mono_eq_ite mono_empty
  mono_mul ExactDegLe exactDeg exactDeg_le)
open PNP.CriticalBlockSensitivityCore (flipBlock HasSensitiveBlocks blocksDisjoint_singleton)
open PNP.BBCMWBlockSensitivityDegreeCore (unitVec bs le_bs bs_le_exactDeg_sq)
open PNP.KLMY21MonomialHittingSetLPAndMBS

/-! ## Section 1: Block Identification, Greedy Zero-Restriction, and Lemma 3.1 -/

section Lemma31

variable {n k : ℕ}

/-- **Floor boundary witness for Lemma 3.1 (`k = 3`, `d = 1`):**
For `k = 3` and `d = 1`, `(1 - d / k) ^ ⌊k / 2⌋ = 2 / 3`, whose square `4 / 9` strictly exceeds
`exp (-1)`, hence `exp (-1 / 2) < (1 - 1 / 3) ^ (3 / 2)`. -/
theorem klmy21_e4_k3_floor_counterexample :
    Real.exp (-1 : ℝ) < ((1 - (1 : ℝ) / 3) ^ (3 / 2 : ℕ)) ^ 2 ∧
    Real.exp (-(1 : ℝ) / 2) < (1 - (1 : ℝ) / 3) ^ (3 / 2 : ℕ) := by
  have he : (9 / 4 : ℝ) < Real.exp 1 := by
    have hgt := Real.exp_one_gt_d9
    linarith
  have h1 : Real.exp (-1 : ℝ) < (2 / 3 : ℝ) ^ 2 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < (2 / 3 : ℝ) ^ 2)]
    norm_num
    linarith
  have hpow : (1 - (1 : ℝ) / 3) ^ (3 / 2 : ℕ) = 2 / 3 := by norm_num
  constructor
  · rw [hpow]; exact h1
  · rw [hpow]
    have hsq : (Real.exp (-(1 : ℝ) / 2)) ^ 2 < (2 / 3 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have hmul : (2 : ℕ) * (-(1 : ℝ) / 2) = -1 := by norm_num
      rw [hmul]
      exact h1
    nlinarith [Real.exp_pos (-(1 : ℝ) / 2)]

/-- A function of sparsity `0` has `MBS = 0`, and a function of sparsity `≤ 1` has `MBS ≤ 1`. -/
theorem mbs_le_one_of_spar_le_one (f : Assignment n → ℝ) :
    (spar f = 0 → mbs f = 0) ∧ (spar f ≤ 1 → mbs f ≤ 1) := by
  classical
  constructor
  · intro h0
    have hsupp : mlSupport f = ∅ := Finset.card_eq_zero.mp h0
    have hM0 : nonconstMonos f = ∅ := by
      ext S; simp [nonconstMonos, hsupp]
    have hconst := (nonconstMonos_empty_iff_const f).mp hM0
    refine Nat.eq_zero_of_le_zero ?_
    unfold mbs
    refine Finset.sup_le fun z _ => ?_
    rw [Nat.le_zero, mbsAt_eq_zero_iff]
    ext w
    simp only [mem_sensBlocks, Finset.notMem_empty, iff_false, not_and, not_not]
    intro _
    rw [hconst (assignOr z (setToAssign w)), hconst z]
  · intro hle1
    unfold mbs
    refine Finset.sup_le fun z _ => ?_
    by_contra hgt
    have hge2 : 2 ≤ mbsAt f z := by omega
    obtain ⟨B, hBW, hBdisj⟩ := indexed_of_le_mbsAt hge2
    have hne0 := ((mem_sensBlocks f z (B 0)).mp (hBW 0)).2
    have hne1 := ((mem_sensBlocks f z (B 1)).mp (hBW 1)).2
    have hsupp_ne : (mlSupport f).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hconst := (nonconstMonos_empty_iff_const f).mp (by ext S; simp [nonconstMonos, hempty])
      exact hne0 (by rw [hconst (assignOr z (setToAssign (B 0))), hconst z])
    obtain ⟨S, hS⟩ := hsupp_ne
    have hsupp_eq : mlSupport f = {S} := by
      have hcard1 : (mlSupport f).card = 1 := le_antisymm hle1 (Finset.card_pos.mpr ⟨S, hS⟩)
      obtain ⟨T, hT⟩ := Finset.card_eq_one.mp hcard1
      have hST : S = T := Finset.mem_singleton.mp (hT ▸ hS)
      exact hST ▸ hT
    have hfeval : ∀ x : Assignment n, f x = mlCoeff f S * mono ℝ S x := by
      intro x
      rw [mlCoeff_eval f x]
      refine (Finset.sum_eq_single S ?_ (fun h => absurd (Finset.mem_univ S) h))
      intro T _ hTS
      have hTnot : T ∉ mlSupport f := by rw [hsupp_eq, Finset.mem_singleton]; exact hTS
      rw [mem_mlSupport, not_not] at hTnot
      simp [hTnot]
    have hsub_of_sens : ∀ t : Fin 2, S \ assignToSet z ⊆ B t := by
      intro t
      have hne := ((mem_sensBlocks f z (B t)).mp (hBW t)).2
      rw [hfeval, hfeval] at hne
      have hm_ne : mono ℝ S (assignOr z (setToAssign (B t))) ≠ mono ℝ S z := fun h =>
        hne (by rw [h])
      have hz_zero : ¬ ∀ i ∈ S, z i = true := by
        intro hall
        apply hm_ne
        rw [mono_eq_ite, mono_eq_ite, ite_eq_left hall, ite_eq_left]
        intro i hi; simp [assignOr, hall i hi]
      have hor_one : ∀ i ∈ S, assignOr z (setToAssign (B t)) i = true := by
        by_contra hnot
        apply hm_ne
        rw [mono_eq_ite, mono_eq_ite, ite_eq_right hz_zero, ite_eq_right hnot]
      intro i hi
      obtain ⟨hiS, hiz⟩ := Finset.mem_sdiff.mp hi
      have hzf : z i = false := by
        simp only [mem_assignToSet] at hiz
        exact Bool.eq_false_iff.mpr hiz
      have hbt := hor_one i hiS
      simpa [assignOr, setToAssign, hzf] using hbt
    have hdiff_ne : (S \ assignToSet z).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hall : ∀ i ∈ S, z i = true := fun i hi => (mem_assignToSet z i).mp (hempty hi)
      have hm_eq : mono ℝ S (assignOr z (setToAssign (B 0))) = mono ℝ S z := by
        rw [mono_eq_ite, mono_eq_ite, ite_eq_left hall, ite_eq_left]
        intro i hi; simp [assignOr, hall i hi]
      exact hne0 (by rw [hfeval, hfeval, hm_eq])
    obtain ⟨i, hi⟩ := hdiff_ne
    exact Finset.disjoint_left.mp (hBdisj 0 1 (by decide)) (hsub_of_sens 0 hi) (hsub_of_sens 1 hi)

/-- Block-identification embedding `y ↦ z ∨ ⋃_{y_t = 1} B_t` sending `{0, 1}^k → {0, 1}^n`. -/
def blockEmbed (z : Assignment n) (B : Fin k → Finset (Fin n)) (y : Assignment k) :
    Assignment n :=
  assignOr z (setToAssign ((Finset.univ.filter fun t => y t = true).biUnion B))

/-- `blockEmbed` maps the all-zero input to `z`. -/
theorem blockEmbed_zero (z : Assignment n) (B : Fin k → Finset (Fin n)) :
    blockEmbed z B (assignZero k) = z := by
  funext i
  simp [blockEmbed, assignZero, assignOr, setToAssign]

/-- `blockEmbed` maps the `t`-th unit vector to `z ∨ B_t`. -/
theorem blockEmbed_unitVec (z : Assignment n) (B : Fin k → Finset (Fin n)) (t : Fin k) :
    blockEmbed z B (unitVec t) = assignOr z (setToAssign (B t)) := by
  classical
  have hfilt : (Finset.univ.filter fun j : Fin k => unitVec t j = true) = {t} := by
    ext j; simp [unitVec]
  simp [blockEmbed, hfilt]

/-- Block identification with pairwise disjoint blocks disjoint from `z` never increases monomial
sparsity: `spar(f ∘ blockEmbed z B) ≤ spar(f)`. -/
theorem spar_comp_blockEmbed_le (f : Assignment n → ℝ) (z : Assignment n)
    (B : Fin k → Finset (Fin n))
    (hdisjZ : ∀ t : Fin k, Disjoint (B t) (assignToSet z))
    (hdisjB : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂)) :
    spar (fun y => f (blockEmbed z B y)) ≤ spar f := by
  classical
  let valid : Finset (Fin n) → Prop := fun S => ∀ i ∈ S, z i = true ∨ ∃ t : Fin k, i ∈ B t
  let phi : Finset (Fin n) → Finset (Fin k) := fun S =>
    Finset.univ.filter fun t : Fin k => (S ∩ B t).Nonempty
  have hmono_invalid : ∀ S : Finset (Fin n), ¬ valid S →
      ∀ y : Assignment k, mono ℝ S (blockEmbed z B y) = 0 := by
    intro S hnot y
    dsimp only [valid] at hnot
    push Not at hnot
    obtain ⟨i, hiS, hiz, hnotB⟩ := hnot
    have hzf : z i = false := Bool.eq_false_iff.mpr hiz
    have hemb : blockEmbed z B y i = false := by
      simp only [blockEmbed, assignOr, setToAssign, hzf, Bool.false_or, decide_eq_false_iff_not,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro t _; exact hnotB t
    rw [mono_eq_ite, ite_eq_right]
    intro hall; have := hall i hiS; rw [hemb] at this; cases this
  have hmono_valid : ∀ S : Finset (Fin n), valid S →
      ∀ y : Assignment k, mono ℝ S (blockEmbed z B y) = mono ℝ (phi S) y := by
    intro S hval y
    rw [mono_eq_ite, mono_eq_ite]
    have hiff : (∀ i ∈ S, blockEmbed z B y i = true) ↔ ∀ t ∈ phi S, y t = true := by
      constructor
      · intro hall t ht
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨hiS, hiBt⟩ := Finset.mem_inter.mp hi
        have hzf : z i = false := by
          have hnotz : i ∉ assignToSet z := Finset.disjoint_left.mp (hdisjZ t) hiBt
          simp only [mem_assignToSet] at hnotz
          exact Bool.eq_false_iff.mpr hnotz
        have hbi := hall i hiS
        simp only [blockEmbed, assignOr, setToAssign, hzf, Bool.false_or, decide_eq_true_eq,
          Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hbi
        obtain ⟨t', hyt', hiBt'⟩ := hbi
        have htt' : t' = t := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjB t' t hne) hiBt' hiBt
        exact htt' ▸ hyt'
      · intro hall i hiS
        rcases hval i hiS with hzi | ⟨t, hiBt⟩
        · simp [blockEmbed, assignOr, hzi]
        · have ht : t ∈ phi S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Finset.mem_inter.mpr ⟨hiS, hiBt⟩⟩⟩
          have hyt := hall t ht
          simp only [blockEmbed, assignOr, setToAssign, Bool.or_eq_true, decide_eq_true_eq,
            Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨t, hyt, hiBt⟩
    by_cases h : ∀ i ∈ S, blockEmbed z B y i = true
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  let c : Finset (Fin k) → ℝ := fun T =>
    ∑ S ∈ (mlSupport f).filter (fun S => valid S ∧ phi S = T), mlCoeff f S
  have hrep : ∀ y : Assignment k,
      f (blockEmbed z B y) = ∑ T : Finset (Fin k), c T * mono ℝ T y := by
    intro y
    rw [mlCoeff_eval f (blockEmbed z B y)]
    have hsupp_sum : ∑ S : Finset (Fin n), mlCoeff f S * mono ℝ S (blockEmbed z B y) =
        ∑ S ∈ (mlSupport f).filter valid, mlCoeff f S * mono ℝ (phi S) y := by
      have h1 : ∑ S : Finset (Fin n), mlCoeff f S * mono ℝ S (blockEmbed z B y) =
          ∑ S ∈ (mlSupport f).filter valid, mlCoeff f S * mono ℝ S (blockEmbed z B y) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [Finset.mem_filter, mem_mlSupport, not_and] at hnot
        by_cases hc0 : mlCoeff f S = 0
        · simp [hc0]
        · rw [hmono_invalid S (hnot hc0) y, mul_zero]
      rw [h1]
      exact Finset.sum_congr rfl fun S hS => by
        rw [hmono_valid S (Finset.mem_filter.mp hS).2 y]
    rw [hsupp_sum]
    have hgroup : ∑ T : Finset (Fin k), c T * mono ℝ T y =
        ∑ T : Finset (Fin k),
          ∑ S ∈ ((mlSupport f).filter valid).filter (fun S => phi S = T),
            mlCoeff f S * mono ℝ (phi S) y := by
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [c]
      rw [Finset.sum_mul, Finset.filter_filter]
      exact Finset.sum_congr rfl fun S hS => by
        rw [(Finset.mem_filter.mp hS).2.2]
    rw [hgroup, ← Finset.sum_fiberwise_of_maps_to (g := phi) (fun _ _ => Finset.mem_univ _)]
  have hcoeff : mlCoeff (fun y => f (blockEmbed z B y)) = c := (mlCoeff_unique hrep).symm
  have hsub : mlSupport (fun y => f (blockEmbed z B y)) ⊆ (mlSupport f).image phi := by
    intro T hT
    rw [mem_mlSupport, hcoeff] at hT
    have hne : ((mlSupport f).filter (fun S => valid S ∧ phi S = T)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hT (by simp [c, hempty])
    obtain ⟨S, hS⟩ := hne
    obtain ⟨hSsupp, _, hphi⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_image.mpr ⟨S, hSsupp, hphi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Greedy zero-restriction shrinkage lemma: given a family `A0` of subsets of `Fin k` each of
cardinality at least `d` (`1 ≤ d ≤ k`), after `m ≤ k` greedy removals of coordinates we retain a
subset `R ⊆ Fin k` of size `k - m` containing at most `(1 - d / k)^m · |A0|` sets from `A0`. -/
theorem exists_subset_greedy_decay {d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (A0 : Finset (Finset (Fin k))) (hA0 : ∀ S ∈ A0, d ≤ S.card) :
    ∀ m : ℕ, m ≤ k →
      ∃ R : Finset (Fin k), R.card = k - m ∧
        ((A0.filter fun S => S ⊆ R).card : ℝ) ≤ (1 - (d : ℝ) / (k : ℝ)) ^ m * (A0.card : ℝ) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hdk))
  have hbase_nn : 0 ≤ 1 - (d : ℝ) / (k : ℝ) := by
    have : (d : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hdk)
    linarith
  intro m hm
  induction m with
  | zero =>
    refine ⟨Finset.univ, by simp, ?_⟩
    have hfilt : A0.filter (fun S => S ⊆ Finset.univ) = A0 := by
      ext S; simp
    rw [hfilt, pow_zero, one_mul]
  | succ m ih =>
    obtain ⟨R, hRcard, hRdec⟩ := ih (by omega)
    set A := A0.filter fun S => S ⊆ R
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hA0' : A = ∅
    · obtain ⟨i, hiR⟩ := hRne
      refine ⟨R.erase i, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hiR, hRcard]; omega
      · have hfilt_empty : A0.filter (fun S => S ⊆ R.erase i) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hSA0 hSub
          have hmemA : S ∈ A :=
            Finset.mem_filter.mpr ⟨hSA0, hSub.trans (Finset.erase_subset i R)⟩
          rw [hA0'] at hmemA; cases hmemA
        rw [hfilt_empty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg hbase_nn _) (Nat.cast_nonneg _)
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0'
      -- Double count incidences `(i, S)` with `i ∈ S` and `S ∈ A` (`S ⊆ R`).
      have hdouble : d * A.card ≤ ∑ i ∈ R, (A.filter fun S => i ∈ S).card := by
        have hswap : ∑ i ∈ R, (A.filter fun S => i ∈ S).card =
            ∑ S ∈ A, (R.filter fun i => i ∈ S).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap]
        calc d * A.card = ∑ _S ∈ A, d := by simp [mul_comm]
          _ ≤ ∑ S ∈ A, S.card :=
              Finset.sum_le_sum fun S hS => hA0 S (Finset.mem_filter.mp hS).1
          _ = ∑ S ∈ A, (R.filter fun i => i ∈ S).card :=
              Finset.sum_congr rfl fun S hS => by
                have hSub : S ⊆ R := (Finset.mem_filter.mp hS).2
                have heq : R.filter (fun i => i ∈ S) = S := by
                  ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSub h, h⟩⟩
                rw [heq]
      -- Pick a coordinate `i ∈ R` hitting at least `(d / |R|) * |A| ≥ (d / k) * |A|` sets in `A`.
      have hex_i : ∃ i ∈ R, d * A.card ≤ R.card * (A.filter fun S => i ∈ S).card := by
        by_contra hall
        push Not at hall
        have hlt : ∑ i ∈ R, R.card * (A.filter fun S => i ∈ S).card <
            ∑ _i ∈ R, d * A.card := by
          refine Finset.sum_lt_sum_of_nonempty hRne fun i hi => hall i hi
        rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
        have hle : R.card * (d * A.card) ≤ R.card * ∑ i ∈ R, (A.filter fun S => i ∈ S).card :=
          Nat.mul_le_mul_left R.card hdouble
        omega
      obtain ⟨i, hiR, hi_hit⟩ := hex_i
      have hRle : R.card ≤ k := by omega
      have hik : d * A.card ≤ k * (A.filter fun S => i ∈ S).card :=
        hi_hit.trans (Nat.mul_le_mul_right _ hRle)
      refine ⟨R.erase i, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hiR, hRcard]; omega
      · have hfilt_eq : A0.filter (fun S => S ⊆ R.erase i) = A.filter (fun S => i ∉ S) := by
          ext S
          simp only [A, Finset.mem_filter, Finset.subset_erase]
          tauto
        rw [hfilt_eq]
        have hsplit : (A.filter fun S => i ∉ S).card + (A.filter fun S => i ∈ S).card = A.card := by
          have hdisj : Disjoint (A.filter fun S => i ∉ S) (A.filter fun S => i ∈ S) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hikR : (d : ℝ) * (A.card : ℝ) ≤ (k : ℝ) * ((A.filter fun S => i ∈ S).card : ℝ) := by
          exact_mod_cast hik
        have hsplitR : ((A.filter fun S => i ∉ S).card : ℝ) +
            ((A.filter fun S => i ∈ S).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hdrop : ((A.filter fun S => i ∉ S).card : ℝ) ≤
            (1 - (d : ℝ) / (k : ℝ)) * (A.card : ℝ) := by
          have hdiv : (d : ℝ) / (k : ℝ) * (A.card : ℝ) ≤ ((A.filter fun S => i ∈ S).card : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
            linarith
          linarith
        calc ((A.filter fun S => i ∉ S).card : ℝ)
            ≤ (1 - (d : ℝ) / (k : ℝ)) * (A.card : ℝ) := hdrop
          _ ≤ (1 - (d : ℝ) / (k : ℝ)) * ((1 - (d : ℝ) / (k : ℝ)) ^ m * (A0.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hRdec hbase_nn
          _ = (1 - (d : ℝ) / (k : ℝ)) ^ (m + 1) * (A0.card : ℝ) := by rw [pow_succ]; ring

/-- **KLMY '21 Lemma 3.1 (Repaired with `⌊k / 2⌋ ≥ k / 3` and threshold `d = ⌊3 ln r⌋ + 1`):**
For every Boolean function `f : {0, 1}^n → Bool` with sparsity `r = spar(f)`,
`MBS(f) ≤ 2 · (⌊3 ln(max 1 r)⌋ + 1)²`. -/
theorem klmy21_lemma_3_1_mbs_le_log_spar_sq (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    let L : ℕ := Nat.floor (3 * Real.log (max 1 (spar fR))) + 1
    mbs fR ≤ 2 * L ^ 2 := by
  classical
  intro fR L
  set k := mbs fR
  by_cases hk2 : k < 2
  · have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hLsq : 1 ≤ L ^ 2 := by nlinarith
    omega
  · push Not at hk2
    have hr1 : 1 ≤ spar fR := by
      by_contra h0
      have hspar0 : spar fR = 0 := by omega
      have hk0 : k = 0 := (mbs_le_one_of_spar_le_one fR).1 hspar0
      omega
    have hmax_r : max (1 : ℝ) (spar fR : ℝ) = (spar fR : ℝ) :=
      max_eq_right (by exact_mod_cast hr1)
    have hL_ge1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨z, hz⟩ := exists_mbs_attained fR
    have hk_at : k ≤ mbsAt fR z := by omega
    obtain ⟨B, hBW, hBdisj⟩ := indexed_of_le_mbsAt hk_at
    have hdisjZ : ∀ t : Fin k, Disjoint (B t) (assignToSet z) := fun t =>
      ((mem_sensBlocks fR z (B t)).mp (hBW t)).1
    let g : Assignment k → Bool := fun y => f (blockEmbed z B y)
    let gR : Assignment k → ℝ := fun y => bitVal ℝ (g y)
    have hspar_g : spar gR ≤ spar fR := spar_comp_blockEmbed_le fR z B hdisjZ hBdisj
    have hg_sens : ∀ t : Fin k, g (unitVec t) ≠ g (assignZero k) := by
      intro t hEq
      have hne := ((mem_sensBlocks fR z (B t)).mp (hBW t)).2
      have hval : fR (assignOr z (setToAssign (B t))) = fR z := by
        calc fR (assignOr z (setToAssign (B t)))
            = bitVal ℝ (g (unitVec t)) := by simp [fR, g, blockEmbed_unitVec]
          _ = bitVal ℝ (g (assignZero k)) := congrArg (bitVal ℝ) hEq
          _ = fR z := by simp [fR, g, blockEmbed_zero]
      exact hne hval
    -- Helper: restricting `g` to coordinates `R` where every surviving monomial has size `≤ L`
    -- forces `R.card ≤ bs h ≤ exactDeg h ^ 2 ≤ L ^ 2`.
    have hbound_of_lowdeg : ∀ R : Finset (Fin k),
        (∀ S ∈ mlSupport gR, S ⊆ R → S.card ≤ L) → R.card ≤ L ^ 2 := by
      intro R hlow
      let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
      let lift : Assignment R.card → Assignment k := fun u j =>
        if hj : j ∈ R then u (e.symm ⟨j, hj⟩) else false
      let h : Assignment R.card → Bool := fun u => g (lift u)
      let img : Finset (Fin R.card) → Finset (Fin k) := fun T => T.image fun a => (e a).1
      have himg_inj : Function.Injective img := by
        intro T₁ T₂ hEq
        ext a
        have hmem : (e a).1 ∈ img T₁ ↔ (e a).1 ∈ img T₂ := by rw [hEq]
        simp only [img, Finset.mem_image] at hmem
        constructor
        · intro ha
          obtain ⟨b, hb, hba⟩ := hmem.mp ⟨a, ha, rfl⟩
          exact (e.injective (Subtype.ext hba)) ▸ hb
        · intro ha
          obtain ⟨b, hb, hba⟩ := hmem.mpr ⟨a, ha, rfl⟩
          exact (e.injective (Subtype.ext hba)) ▸ hb
      have himg_sub : ∀ T : Finset (Fin R.card), img T ⊆ R := by
        intro T j hj
        rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
        exact (e a).2
      have himg_card : ∀ T : Finset (Fin R.card), (img T).card = T.card := fun T =>
        Finset.card_image_of_injective T fun a b hab => e.injective (Subtype.ext hab)
      have himg_surj : ∀ S : Finset (Fin k), S ⊆ R → ∃ T : Finset (Fin R.card), img T = S := by
        intro S hSR
        let T : Finset (Fin R.card) := Finset.univ.filter fun a => (e a).1 ∈ S
        refine ⟨T, ?_⟩
        ext j
        simp only [img, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, haS, rfl⟩; exact haS
        · intro hjS
          have hjR := hSR hjS
          refine ⟨e.symm ⟨j, hjR⟩, ?_, ?_⟩
          · simpa using hjS
          · simp
      have hmono_lift : ∀ S : Finset (Fin k), ∀ u : Assignment R.card,
          (¬ S ⊆ R → mono ℝ S (lift u) = 0) := by
        intro S u hnot
        rw [Finset.not_subset] at hnot
        obtain ⟨j, hjS, hjnotR⟩ := hnot
        rw [mono_eq_ite, ite_eq_right]
        intro hall
        have := hall j hjS
        simp [lift, hjnotR] at this
      have hmono_img : ∀ T : Finset (Fin R.card), ∀ u : Assignment R.card,
          mono ℝ (img T) (lift u) = mono ℝ T u := by
        intro T u
        rw [mono_eq_ite, mono_eq_ite]
        have hiff : (∀ j ∈ img T, lift u j = true) ↔ ∀ a ∈ T, u a = true := by
          constructor
          · intro hall a ha
            have hj := hall (e a).1 (Finset.mem_image_of_mem _ ha)
            simpa [lift, (e a).2] using hj
          · intro hall j hj
            rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
            simpa [lift, (e a).2] using hall a ha
        by_cases h1 : ∀ j ∈ img T, lift u j = true
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
      have hdeg : ExactDegLe h L := by
        refine ⟨fun T => mlCoeff gR (img T), ?_, ?_⟩
        · intro T hTL
          by_contra hc0
          have hsupp : img T ∈ mlSupport gR := (mem_mlSupport gR _).mpr hc0
          have hle := hlow (img T) hsupp (himg_sub T)
          rw [himg_card T] at hle
          omega
        · intro u
          change gR (lift u) = _
          rw [mlCoeff_eval gR (lift u)]
          have hrestrict : ∑ S : Finset (Fin k), mlCoeff gR S * mono ℝ S (lift u) =
              ∑ S ∈ Finset.univ.filter (fun S => S ⊆ R), mlCoeff gR S * mono ℝ S (lift u) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            rw [hmono_lift S u hnot, mul_zero]
          rw [hrestrict]
          symm
          refine Finset.sum_bij (fun T _ => img T) ?_ ?_ ?_ ?_
          · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg_sub T⟩
          · intro T₁ _ T₂ _ hEq; exact himg_inj hEq
          · intro S hS
            obtain ⟨T, hT⟩ := himg_surj S (Finset.mem_filter.mp hS).2
            exact ⟨T, Finset.mem_univ _, hT⟩
          · intro T _; rw [hmono_img T u]
      have hsens_h : HasSensitiveBlocks h (assignZero R.card) R.card := by
        refine ⟨fun a => {a}, blocksDisjoint_singleton id Function.injective_id, fun a => ?_⟩
        have h0 : lift (assignZero R.card) = assignZero k := by
          funext j; dsimp only [lift, assignZero]; split_ifs <;> rfl
        have h1 : lift (flipBlock (assignZero R.card) {a}) = unitVec (e a).1 := by
          funext j
          dsimp only [lift, flipBlock, assignZero, unitVec]
          by_cases hj : j ∈ R
          · rw [dite_eq_left hj]
            by_cases hje : j = (e a).1
            · subst hje
              have heq : e.symm ⟨(e a).1, hj⟩ = a := by
                have hsub : (⟨(e a).1, hj⟩ : R) = e a := Subtype.ext rfl
                rw [hsub, Equiv.symm_apply_apply]
              simp [heq]
            · have hne : e.symm ⟨j, hj⟩ ≠ a := fun h => by
                have h2 := congrArg e h
                rw [Equiv.apply_symm_apply] at h2
                exact hje (congrArg Subtype.val h2)
              simp [hne, hje]
          · rw [dite_eq_right hj]
            have hne : j ≠ (e a).1 := fun h => hj (h ▸ (e a).2)
            simp [hne]
        change g (lift (flipBlock (assignZero R.card) {a})) ≠ g (lift (assignZero R.card))
        rw [h1, h0]
        exact hg_sens (e a).1
      calc R.card ≤ bs h := le_bs hsens_h
        _ ≤ exactDeg h ^ 2 := bs_le_exactDeg_sq h
        _ ≤ L ^ 2 := Nat.pow_le_pow_left (exactDeg_le hdeg) 2
    -- Split on whether `L ≤ k` or `k < L`.
    by_cases hLk : L ≤ k
    · set A0 := (mlSupport gR).filter fun S => L ≤ S.card
      set m := k / 2
      have hm_le : m ≤ k := Nat.div_le_self k 2
      have h3m : k ≤ 3 * m := by omega
      obtain ⟨R, hRcard, hRdec⟩ :=
        exists_subset_greedy_decay hL_ge1 hLk A0 (fun S hS => (Finset.mem_filter.mp hS).2) m hm_le
      have hA0_le : A0.card ≤ spar fR := (Finset.card_filter_le _ _).trans hspar_g
      -- Show `(1 - L / k)^m * r < 1` so `A0.filter (· ⊆ R) = ∅`.
      have hlt1 : ((A0.filter fun S => S ⊆ R).card : ℝ) < 1 := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hrpos : (0 : ℝ) < (spar fR : ℝ) := by exact_mod_cast hr1
        have hbase_nn : 0 ≤ 1 - (L : ℝ) / (k : ℝ) := by
          have : (L : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hLk)
          linarith
        have hstep : 1 - (L : ℝ) / (k : ℝ) ≤ Real.exp (-((L : ℝ) / (k : ℝ))) := by
          have := Real.add_one_le_exp (-((L : ℝ) / (k : ℝ)))
          linarith
        have hpow : (1 - (L : ℝ) / (k : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * ((L : ℝ) / (k : ℝ))) := by
          calc (1 - (L : ℝ) / (k : ℝ)) ^ m
              ≤ (Real.exp (-((L : ℝ) / (k : ℝ)))) ^ m := pow_le_pow_left₀ hbase_nn hstep m
            _ = Real.exp ((m : ℝ) * -((L : ℝ) / (k : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (-(m : ℝ) * ((L : ℝ) / (k : ℝ))) := by ring_nf
        have hL_gt : 3 * Real.log (spar fR : ℝ) < (L : ℝ) := by
          dsimp only [L]
          rw [hmax_r, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (3 * Real.log (spar fR : ℝ))
        have h3mR : (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h3m
        have hmk : (1 / 3 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hkpos]
          linarith
        have hprod_gt : Real.log (spar fR : ℝ) < (m : ℝ) * ((L : ℝ) / (k : ℝ)) := by
          have h1 : (L : ℝ) / 3 ≤ (m : ℝ) * ((L : ℝ) / (k : ℝ)) := by
            have heq : (m : ℝ) * ((L : ℝ) / (k : ℝ)) = ((m : ℝ) / (k : ℝ)) * (L : ℝ) := by ring
            rw [heq]
            have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
            nlinarith
          linarith
        have hexp_lt : Real.exp (-(m : ℝ) * ((L : ℝ) / (k : ℝ))) <
            Real.exp (-Real.log (spar fR : ℝ)) :=
          Real.exp_lt_exp.mpr (by linarith)
        calc ((A0.filter fun S => S ⊆ R).card : ℝ)
            ≤ (1 - (L : ℝ) / (k : ℝ)) ^ m * (A0.card : ℝ) := hRdec
          _ ≤ (1 - (L : ℝ) / (k : ℝ)) ^ m * (spar fR : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hA0_le) (pow_nonneg hbase_nn m)
          _ ≤ Real.exp (-(m : ℝ) * ((L : ℝ) / (k : ℝ))) * (spar fR : ℝ) :=
              mul_le_mul_of_nonneg_right hpow hrpos.le
          _ < Real.exp (-Real.log (spar fR : ℝ)) * (spar fR : ℝ) :=
              mul_lt_mul_of_pos_right hexp_lt hrpos
          _ = 1 := by rw [Real.exp_neg, Real.exp_log hrpos, inv_mul_cancel₀ hrpos.ne']
      have hcard0 : (A0.filter fun S => S ⊆ R).card = 0 := by
        have hlt1N : (A0.filter fun S => S ⊆ R).card < 1 := by exact_mod_cast hlt1
        omega
      have hlow : ∀ S ∈ mlSupport gR, S ⊆ R → S.card ≤ L := by
        intro S hS hSR
        by_contra hgt
        have hmem : S ∈ A0.filter fun S => S ⊆ R :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS, by omega⟩, hSR⟩
        have hpos : 0 < (A0.filter fun S => S ⊆ R).card := Finset.card_pos.mpr ⟨S, hmem⟩
        omega
      have hR_le : R.card ≤ L ^ 2 := hbound_of_lowdeg R hlow
      rw [hRcard] at hR_le
      omega
    · -- `k < L`: trivially `k < L ≤ 2 * L^2`.
      have hLsq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
      omega

end Lemma31

/-! ## Section 2: Theorem 1.4 (Real Polynomials) and Theorem 1.1 (Monomial Hitting Set) -/

section Theorems14And11

variable {n : ℕ}

/-- **KLMY '21 Theorem 1.4 (Real-Valued Multilinear Polynomials):**
For every real-valued function `f : {0, 1}^n → ℝ`:
- if `|M(f)| = 0`, then `HSC(f) = 0`;
- if `|M(f)| ≥ 1`, then `HSC(f) ≤ ⌊6 · MBS(f)² · ln(spar(f))⌋ + 1` and `M(f)` has a hitting set
  of size at most `⌊6 · MBS(f)² · ln(spar(f))⌋ + 1`. -/
theorem klmy21_theorem_1_4_real_poly_hsc (f : Assignment n → ℝ) :
    ((nonconstMonos f).card = 0 → hsc f = 0) ∧
    (1 ≤ (nonconstMonos f).card →
      hsc f ≤ Nat.floor (6 * (mbs f : ℝ) ^ 2 * Real.log (spar f)) + 1 ∧
      ∃ H : Finset (Fin n), IsHittingSet (nonconstMonos f) H ∧
        H.card ≤ Nat.floor (6 * (mbs f : ℝ) ^ 2 * Real.log (spar f)) + 1) := by
  constructor
  · exact (lemma_3_3_hsc_le_fmbs_mul_log f).1
  · intro hge1
    have h1 := lemma_3_3_hsc_le_fmbs_mul_log_spar f hge1
    have h2 := lemma_3_2_fmbs_le_six_mbs_sq f
    have hspar1 : 1 ≤ spar f := hge1.trans (nonconstMonos_card_le_spar f)
    have hlog_nn : 0 ≤ Real.log (spar f : ℝ) := Real.log_nonneg (by exact_mod_cast hspar1)
    have hmul : fmbs f * Real.log (spar f : ℝ) ≤
        6 * (mbs f : ℝ) ^ 2 * Real.log (spar f : ℝ) :=
      mul_le_mul_of_nonneg_right h2 hlog_nn
    have hhsc : hsc f ≤ Nat.floor (6 * (mbs f : ℝ) ^ 2 * Real.log (spar f)) + 1 :=
      h1.trans (Nat.add_le_add_right (Nat.floor_mono hmul) 1)
    refine ⟨hhsc, ?_⟩
    have h0 : hscSetSystem (nonconstMonos f) ≤ hsc f := by
      have h1' : hscAt f (assignZero n) ≤ hsc f := hscAt_le_hsc f (assignZero n)
      rw [hscAt_eq_hsc_nonconstMonos] at h1'
      have hrestrict0 : restrictAtOne f (assignZero n) = f := by
        funext x; simp [restrictAtOne, assignOr_zero_left]
      rwa [hrestrict0] at h1'
    exact (hscSetSystem_le_iff (empty_notMem_nonconstMonos f) _).mp (h0.trans hhsc)

/-- **KLMY '21 Theorem 1.1 (Monomial Hitting-Set Complexity for Boolean Functions):**
For every Boolean function `f : {0, 1}^n → Bool` with sparsity `r = spar(f)` and
`L = ⌊3 ln(max 1 r)⌋ + 1`:
1. `FMBS(f) ≤ 24 · L⁴`;
2. `HSC(f) ≤ 8 · L⁵ + 1`;
3. there exists a hitting set `H` for all nonconstant monomials `M(f)` of size at most
   `8 · L⁵ + 1`. -/
theorem klmy21_theorem_1_1_monomial_hitting_set (f : Assignment n → Bool) :
    let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
    let L : ℕ := Nat.floor (3 * Real.log (max 1 (spar fR))) + 1
    fmbs fR ≤ 24 * (L : ℝ) ^ 4 ∧
    hsc fR ≤ 8 * L ^ 5 + 1 ∧
    ∃ H : Finset (Fin n), IsHittingSet (nonconstMonos fR) H ∧ H.card ≤ 8 * L ^ 5 + 1 := by
  intro fR L
  have hmbs : mbs fR ≤ 2 * L ^ 2 := klmy21_lemma_3_1_mbs_le_log_spar_sq f
  have hfmbs : fmbs fR ≤ 24 * (L : ℝ) ^ 4 := by
    have h1 := lemma_3_2_fmbs_le_six_mbs_sq fR
    have hmbsR : (mbs fR : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by exact_mod_cast hmbs
    have hsq : (mbs fR : ℝ) ^ 2 ≤ (2 * (L : ℝ) ^ 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (mbs fR)]
    linarith
  have hhsc : hsc fR ≤ 8 * L ^ 5 + 1 := by
    by_cases hM0 : (nonconstMonos fR).card = 0
    · rw [(lemma_3_3_hsc_le_fmbs_mul_log fR).1 hM0]; omega
    · have hM1 : 1 ≤ (nonconstMonos fR).card := by omega
      have hspar1 : 1 ≤ spar fR := hM1.trans (nonconstMonos_card_le_spar fR)
      have hmax_r : max (1 : ℝ) (spar fR : ℝ) = (spar fR : ℝ) :=
        max_eq_right (by exact_mod_cast hspar1)
      have hlog_lt : Real.log (spar fR : ℝ) < (L : ℝ) / 3 := by
        have hlt : 3 * Real.log (spar fR : ℝ) < (L : ℝ) := by
          dsimp only [L]; rw [hmax_r, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (3 * Real.log (spar fR : ℝ))
        linarith
      have hlog_nn : 0 ≤ Real.log (spar fR : ℝ) := Real.log_nonneg (by exact_mod_cast hspar1)
      have hprod_le : fmbs fR * Real.log (spar fR : ℝ) ≤ (8 * L ^ 5 : ℕ) := by
        have h1 : fmbs fR * Real.log (spar fR : ℝ) ≤ 24 * (L : ℝ) ^ 4 * ((L : ℝ) / 3) :=
          mul_le_mul hfmbs hlog_lt.le hlog_nn (by positivity)
        have h2 : 24 * (L : ℝ) ^ 4 * ((L : ℝ) / 3) = ((8 * L ^ 5 : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      have h3 := lemma_3_3_hsc_le_fmbs_mul_log_spar fR hM1
      have hfloor : Nat.floor (fmbs fR * Real.log (spar fR : ℝ)) ≤ 8 * L ^ 5 :=
        Nat.floor_le_of_le hprod_le
      omega
  refine ⟨hfmbs, hhsc, ?_⟩
  have h0 : hscSetSystem (nonconstMonos fR) ≤ hsc fR := by
    have h1' : hscAt fR (assignZero n) ≤ hsc fR := hscAt_le_hsc fR (assignZero n)
    rw [hscAt_eq_hsc_nonconstMonos] at h1'
    have hrestrict0 : restrictAtOne fR (assignZero n) = fR := by
      funext x; simp [restrictAtOne, assignOr_zero_left]
    rwa [hrestrict0] at h1'
  exact (hscSetSystem_le_iff (empty_notMem_nonconstMonos fR) _).mp (h0.trans hhsc)

end Theorems14And11

/-! ## Section 3: Polynomial Composition Sparsity, Repaired Lemma 5.1, Theorem 1.5, & Example 5.2 -/

section FiniteRange

variable {n : ℕ}

/-- Adding two functions at most adds their monomial sparsities. -/
theorem spar_add_le (f g : Assignment n → ℝ) :
    spar (fun x => f x + g x) ≤ spar f + spar g := by
  classical
  have hsub : mlSupport (fun x => f x + g x) ⊆ mlSupport f ∪ mlSupport g := by
    intro S hS
    rw [mem_mlSupport, mlCoeff_add] at hS
    rw [Finset.mem_union, mem_mlSupport, mem_mlSupport]
    by_contra hnot
    push Not at hnot
    exact hS (by rw [hnot.1, hnot.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Scaling a function by a constant never increases monomial sparsity. -/
theorem spar_const_mul_le (a : ℝ) (f : Assignment n → ℝ) :
    spar (fun x => a * f x) ≤ spar f := by
  classical
  have hsub : mlSupport (fun x => a * f x) ⊆ mlSupport f := by
    intro S hS
    rw [mem_mlSupport, mlCoeff_const_mul] at hS
    rw [mem_mlSupport]
    exact fun h0 => hS (by rw [h0, mul_zero])
  exact Finset.card_le_card hsub

/-- Every constant function has sparsity at most `1`. -/
theorem spar_const_le (a : ℝ) : spar (fun _ : Assignment n => a) ≤ 1 := by
  classical
  have hrep : ∀ x : Assignment n, a =
      ∑ S : Finset (Fin n), (if S = ∅ then a else 0) * mono ℝ S x := by
    intro x
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoeff : mlCoeff (fun _ : Assignment n => a) = fun S => if S = ∅ then a else 0 :=
    (mlCoeff_unique hrep).symm
  have hsub : mlSupport (fun _ : Assignment n => a) ⊆ {∅} := by
    intro S hS
    rw [mem_mlSupport, hcoeff] at hS
    rw [Finset.mem_singleton]
    by_contra hne; exact hS (by simp [hne])
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Pointwise multiplication at most multiplies monomial sparsities: `spar(f · g) ≤ spar(f) · spar(g)`. -/
theorem spar_mul_le (f g : Assignment n → ℝ) :
    spar (fun x => f x * g x) ≤ spar f * spar g := by
  classical
  let P := mlSupport f ×ˢ mlSupport g
  let c : Finset (Fin n) → ℝ := fun U =>
    ∑ p ∈ P.filter (fun p => p.1 ∪ p.2 = U), mlCoeff f p.1 * mlCoeff g p.2
  have hrep : ∀ x : Assignment n, f x * g x = ∑ U : Finset (Fin n), c U * mono ℝ U x := by
    intro x
    have hf : f x = ∑ S ∈ mlSupport f, mlCoeff f S * mono ℝ S x := by
      rw [mlCoeff_eval f x]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      rw [mem_mlSupport, not_not] at hnot; simp [hnot]
    have hg : g x = ∑ T ∈ mlSupport g, mlCoeff g T * mono ℝ T x := by
      rw [mlCoeff_eval g x]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      rw [mem_mlSupport, not_not] at hnot; simp [hnot]
    rw [hf, hg, Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_eq : ∑ p ∈ P, (mlCoeff f p.1 * mono ℝ p.1 x) * (mlCoeff g p.2 * mono ℝ p.2 x) =
        ∑ p ∈ P, (mlCoeff f p.1 * mlCoeff g p.2) * mono ℝ (p.1 ∪ p.2) x :=
      Finset.sum_congr rfl fun p _ => by
        rw [← mono_mul ℝ p.1 p.2 x]; ring
    rw [hprod_eq]
    have hgroup : ∑ U : Finset (Fin n), c U * mono ℝ U x =
        ∑ U : Finset (Fin n),
          ∑ p ∈ P.filter (fun p => p.1 ∪ p.2 = U),
            (mlCoeff f p.1 * mlCoeff g p.2) * mono ℝ (p.1 ∪ p.2) x := by
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [c]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hgroup, ← Finset.sum_fiberwise_of_maps_to (g := fun p : Finset (Fin n) × Finset (Fin n) =>
      p.1 ∪ p.2) (fun _ _ => Finset.mem_univ _)]
  have hcoeff : mlCoeff (fun x => f x * g x) = c := (mlCoeff_unique hrep).symm
  have hsub : mlSupport (fun x => f x * g x) ⊆ P.image (fun p => p.1 ∪ p.2) := by
    intro U hU
    rw [mem_mlSupport, hcoeff] at hU
    have hne : (P.filter (fun p => p.1 ∪ p.2 = U)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hU (by simp [c, hempty])
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpP, hpU⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨p, hpP, hpU⟩
  calc spar (fun x => f x * g x)
      ≤ (P.image (fun p => p.1 ∪ p.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = spar f * spar g := Finset.card_product (mlSupport f) (mlSupport g)

/-- Raising `f` to the `j`-th power satisfies `spar(f^j) ≤ spar(f)^j`. -/
theorem spar_pow_le (f : Assignment n → ℝ) (j : ℕ) :
    spar (fun x => (f x) ^ j) ≤ (spar f) ^ j := by
  induction j with
  | zero =>
    simpa [pow_zero] using spar_const_le (n := n) (1 : ℝ)
  | succ j ih =>
    have hmul : spar (fun x => (f x) ^ j * f x) ≤ spar (fun x => (f x) ^ j) * spar f :=
      spar_mul_le (fun x => (f x) ^ j) f
    calc spar (fun x => (f x) ^ (j + 1))
        = spar (fun x => (f x) ^ j * f x) := by simp_rw [pow_succ]
      _ ≤ spar (fun x => (f x) ^ j) * spar f := hmul
      _ ≤ (spar f) ^ j * spar f := Nat.mul_le_mul_right _ ih
      _ = (spar f) ^ (j + 1) := by rw [pow_succ]

/-- Geometric-sum inequality `∑_{j=0}^d r^j ≤ (r + 1)^d` for all natural numbers `r, d`. -/
theorem sum_pow_range_le_succ_pow (r d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), r ^ j ≤ (r + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : 1 ≤ (r + 1) ^ d := Nat.one_le_pow d (r + 1) (Nat.succ_pos r)
    have hsplit : ∑ j ∈ Finset.range (d + 2), r ^ j =
        1 + r * ∑ j ∈ Finset.range (d + 1), r ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    calc ∑ j ∈ Finset.range (d + 2), r ^ j
        = 1 + r * ∑ j ∈ Finset.range (d + 1), r ^ j := hsplit
      _ ≤ (r + 1) ^ d + r * (r + 1) ^ d :=
          Nat.add_le_add hpos (Nat.mul_le_mul_left r ih)
      _ = (r + 1) ^ (d + 1) := by rw [pow_succ']; ring

/-- **Repaired polynomial-composition sparsity bound:**
If `p ∈ ℝ[X]` has degree at most `d`, then
`spar(p ∘ f) ≤ ∑_{j=0}^d spar(f)^j ≤ (spar(f) + 1)^d`. -/
theorem spar_poly_comp_le (p : ℝ[X]) {d : ℕ} (hdeg : p.natDegree ≤ d) (f : Assignment n → ℝ) :
    spar (fun x => p.eval (f x)) ≤ ∑ j ∈ Finset.range (d + 1), (spar f) ^ j ∧
    spar (fun x => p.eval (f x)) ≤ (spar f + 1) ^ d := by
  have heval : ∀ x : Assignment n,
      p.eval (f x) = ∑ j ∈ Finset.range (d + 1), p.coeff j * (f x) ^ j := fun x =>
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (f x)
  have hsum_le : ∀ m : ℕ,
      spar (fun x => ∑ j ∈ Finset.range m, p.coeff j * (f x) ^ j) ≤
        ∑ j ∈ Finset.range m, (spar f) ^ j := by
    intro m
    induction m with
    | zero =>
      have h0 : spar (fun _ : Assignment n => (0 : ℝ)) = 0 := by
        have hrep : ∀ x : Assignment n, (0 : ℝ) = ∑ S : Finset (Fin n), (0 : ℝ) * mono ℝ S x :=
          fun _ => by simp
        have hcoeff : mlCoeff (fun _ : Assignment n => (0 : ℝ)) = fun _ => 0 :=
          (mlCoeff_unique hrep).symm
        have hsupp : mlSupport (fun _ : Assignment n => (0 : ℝ)) = ∅ := by
          ext S; simp [mem_mlSupport, hcoeff]
        simp [spar, hsupp]
      simpa using h0.le
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      calc spar (fun x => (∑ j ∈ Finset.range m, p.coeff j * (f x) ^ j) +
              p.coeff m * (f x) ^ m)
          ≤ spar (fun x => ∑ j ∈ Finset.range m, p.coeff j * (f x) ^ j) +
              spar (fun x => p.coeff m * (f x) ^ m) := spar_add_le _ _
        _ ≤ (∑ j ∈ Finset.range m, (spar f) ^ j) + (spar f) ^ m :=
            Nat.add_le_add ih ((spar_const_mul_le _ _).trans (spar_pow_le f m))
  have h1 : spar (fun x => p.eval (f x)) ≤ ∑ j ∈ Finset.range (d + 1), (spar f) ^ j := by
    have hfun : (fun x => p.eval (f x)) =
        (fun x => ∑ j ∈ Finset.range (d + 1), p.coeff j * (f x) ^ j) := funext heval
    rw [hfun]
    exact hsum_le (d + 1)
  exact ⟨h1, h1.trans (sum_pow_range_le_succ_pow (spar f) d)⟩

/-- **Exact Counterexample to Unrepaired Lemma 5.1 (`spar(p ∘ f) ≤ r^{s-1}`):**
For `n = 2`, `f(x_0, x_1) = x_0 - x_0 x_1` takes values in `S = {0, 1}` (`s = 2`) and has
`spar(f) = 2`, yet `g = (1 - X) ∘ f = 1 - x_0 + x_0 x_1` has `spar(g) = 3 > 2 = spar(f)^{s-1}`
(while respecting the repaired bound `3 ≤ (spar(f) + 1)^{s-1}`). -/
theorem klmy21_lemma_5_1_counterexample :
    let f : Assignment 2 → ℝ := fun x => bitVal ℝ (x 0) - bitVal ℝ (x 0) * bitVal ℝ (x 1)
    let p : ℝ[X] := 1 - Polynomial.X
    let g : Assignment 2 → ℝ := fun x => p.eval (f x)
    (∀ x, f x ∈ ({0, 1} : Finset ℝ)) ∧
    p.natDegree = 1 ∧
    spar f = 2 ∧
    spar g = 3 ∧
    (spar f) ^ (2 - 1) < spar g ∧
    spar g ≤ (spar f + 1) ^ (2 - 1) := by
  intro f p g
  have hrange : ∀ x : Assignment 2, f x ∈ ({0, 1} : Finset ℝ) := by
    intro x
    dsimp only [f]
    cases x 0 <;> cases x 1 <;> simp [bitVal]
  have hpdeg : p.natDegree = 1 := by
    dsimp only [p]
    rw [show (1 - Polynomial.X : ℝ[X]) = -(Polynomial.X - Polynomial.C 1) by simp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hrep_f : ∀ x : Assignment 2, f x =
      ∑ S : Finset (Fin 2),
        (if S = {0} then (1 : ℝ) else if S = {0, 1} then -1 else 0) * mono ℝ S x := by
    intro x
    have h01 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
    have hsplit : ∑ S : Finset (Fin 2),
        (if S = {0} then (1 : ℝ) else if S = {0, 1} then -1 else 0) * mono ℝ S x =
        ∑ S ∈ ({{0}, {0, 1}} : Finset (Finset (Fin 2))),
          (if S = {0} then (1 : ℝ) else if S = {0, 1} then -1 else 0) * mono ℝ S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hnot.1, hnot.2]
    rw [hsplit, Finset.sum_pair h01]
    simp [f, h01.symm, mono, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    ring
  have hcoeff_f : mlCoeff f = fun S => if S = {0} then 1 else if S = {0, 1} then -1 else 0 :=
    (mlCoeff_unique hrep_f).symm
  have hsupp_f : mlSupport f = {{0}, {0, 1}} := by
    ext S
    simp only [mem_mlSupport, hcoeff_f, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : S = {0}
    · rw [ite_eq_left h1]; simp [h1]
    · by_cases h2 : S = {0, 1}
      · rw [ite_eq_right h1, ite_eq_left h2]; simp [h2]
      · rw [ite_eq_right h1, ite_eq_right h2]; simp [h1, h2]
  have hspar_f : spar f = 2 := by
    rw [spar, hsupp_f, Finset.card_pair (by decide)]
  have hrep_g : ∀ x : Assignment 2, g x =
      ∑ S : Finset (Fin 2),
        (if S = ∅ then (1 : ℝ) else if S = {0} then -1 else if S = {0, 1} then 1 else 0) *
          mono ℝ S x := by
    intro x
    have h0a : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    have h0b : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
    have hab : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
    have hsplit : ∑ S : Finset (Fin 2),
        (if S = ∅ then (1 : ℝ) else if S = {0} then -1 else if S = {0, 1} then 1 else 0) *
          mono ℝ S x =
        ∑ S ∈ ({∅, {0}, {0, 1}} : Finset (Finset (Fin 2))),
          (if S = ∅ then (1 : ℝ) else if S = {0} then -1 else if S = {0, 1} then 1 else 0) *
            mono ℝ S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hnot.1, hnot.2.1, hnot.2.2]
    rw [hsplit, Finset.sum_insert (by simp [h0a, h0b]), Finset.sum_pair hab]
    simp [g, p, f, h0a.symm, h0b.symm, hab.symm, mono,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    ring
  have hcoeff_g : mlCoeff g = fun S =>
      if S = ∅ then 1 else if S = {0} then -1 else if S = {0, 1} then 1 else 0 :=
    (mlCoeff_unique hrep_g).symm
  have hsupp_g : mlSupport g = {∅, {0}, {0, 1}} := by
    ext S
    simp only [mem_mlSupport, hcoeff_g, Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : S = ∅
    · rw [ite_eq_left h0]; simp [h0]
    · by_cases h1 : S = {0}
      · rw [ite_eq_right h0, ite_eq_left h1]; simp [h1]
      · by_cases h2 : S = {0, 1}
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; simp [h2]
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; simp [h0, h1, h2]
  have hspar_g : spar g = 3 := by
    rw [spar, hsupp_g, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  refine ⟨hrange, hpdeg, hspar_f, hspar_g, ?_, ?_⟩
  · rw [hspar_f, hspar_g]; decide
  · rw [hspar_f, hspar_g]; decide

/-- **KLMY '21 Lemma 5.1 (Repaired for Finite-Range Polynomials):**
If `f : {0, 1}^n → ℝ` takes values in a finite set `S` of size `s = S.card` and has sparsity
`r = spar(f)`, then
`MBS(f) ≤ 2 · (⌊3 · (s - 1) · ln(r + 1)⌋ + 1)²`. -/
theorem klmy21_lemma_5_1_finite_range_mbs (f : Assignment n → ℝ) (S : Finset ℝ)
    (hS : ∀ x : Assignment n, f x ∈ S) :
    let L : ℕ := Nat.floor (3 * ((S.card - 1 : ℕ) : ℝ) * Real.log ((spar f + 1 : ℕ) : ℝ)) + 1
    mbs f ≤ 2 * L ^ 2 := by
  classical
  intro L
  obtain ⟨z, hz⟩ := exists_mbs_attained f
  set a := f z
  have haS : a ∈ S := hS z
  -- Construct the Lagrange indicator polynomial for `a` on `S`.
  let p : ℝ[X] := ∏ b ∈ S.erase a, Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b)
  have hpdeg : p.natDegree ≤ S.card - 1 := by
    let fac : ℝ → ℝ[X] := fun b => Polynomial.C ((a - b)⁻¹) * (Polynomial.X - Polynomial.C b)
    have h1 : p.natDegree ≤ ∑ b ∈ S.erase a, (fac b).natDegree :=
      Polynomial.natDegree_prod_le (S.erase a) fac
    have h2 : ∀ b ∈ S.erase a, (fac b).natDegree ≤ 1 := fun b _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
    calc p.natDegree
        ≤ ∑ b ∈ S.erase a, (fac b).natDegree := h1
      _ ≤ ∑ _b ∈ S.erase a, 1 := Finset.sum_le_sum fun b hb => h2 b hb
      _ = (S.erase a).card := by simp
      _ = S.card - 1 := Finset.card_erase_of_mem haS
  have hp_a : p.eval a = 1 := by
    dsimp only [p]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun b hb => ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      inv_mul_cancel₀ hne]
  have hp_ne : ∀ c ∈ S, c ≠ a → p.eval c = 0 := by
    intro c hcS hca
    dsimp only [p]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hca, hcS⟩) ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  let g : Assignment n → Bool := fun x => decide (f x = a)
  let gR : Assignment n → ℝ := fun x => bitVal ℝ (g x)
  have hg_eq : gR = fun x => p.eval (f x) := by
    funext x
    by_cases hfx : f x = a
    · simp [gR, g, hfx, hp_a]
    · simp [gR, g, hfx, hp_ne (f x) (hS x) hfx]
  have hsens_eq : sensBlocks f z = sensBlocks gR z := by
    ext w
    simp only [mem_sensBlocks]
    refine and_congr_right fun _ => ?_
    have hgz : gR z = 1 := by simp [gR, g, a]
    constructor
    · intro hne
      have hgw : gR (assignOr z (setToAssign w)) = 0 := by simp [gR, g, a, hne]
      rw [hgw, hgz]; norm_num
    · intro hne heq
      have hgw : gR (assignOr z (setToAssign w)) = 1 := by simp [gR, g, a, heq]
      rw [hgw, hgz] at hne; exact hne rfl
  have hmbs_le : mbs f ≤ mbs gR := by
    rw [hz]
    have heq_at : mbsAt f z = mbsAt gR z := by simp [mbsAt, hsens_eq]
    rw [heq_at]
    exact mbsAt_le_mbs gR z
  have hspar_g : spar gR ≤ (spar f + 1) ^ (S.card - 1) := by
    rw [hg_eq]
    exact (spar_poly_comp_le p hpdeg f).2
  have hpow_ge1 : 1 ≤ (spar f + 1) ^ (S.card - 1) :=
    Nat.one_le_pow (S.card - 1) (spar f + 1) (Nat.succ_pos _)
  have hmax_le : max 1 (spar gR) ≤ (spar f + 1) ^ (S.card - 1) := max_le hpow_ge1 hspar_g
  have hmax_cast : max (1 : ℝ) (spar gR : ℝ) = ((max 1 (spar gR) : ℕ) : ℝ) := by
    rw [Nat.cast_max, Nat.cast_one]
  have hlog_le : Real.log (max (1 : ℝ) (spar gR : ℝ)) ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.log ((spar f + 1 : ℕ) : ℝ) := by
    rw [hmax_cast]
    have hpos : (0 : ℝ) < ((max 1 (spar gR) : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (spar gR)))
    have hleR : ((max 1 (spar gR) : ℕ) : ℝ) ≤ (((spar f + 1) ^ (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmax_le
    calc Real.log ((max 1 (spar gR) : ℕ) : ℝ)
        ≤ Real.log (((spar f + 1) ^ (S.card - 1) : ℕ) : ℝ) := Real.log_le_log hpos hleR
      _ = Real.log (((spar f + 1 : ℕ) : ℝ) ^ (S.card - 1)) := by push_cast; rfl
      _ = ((S.card - 1 : ℕ) : ℝ) * Real.log ((spar f + 1 : ℕ) : ℝ) := Real.log_pow _ _
  have hLg_le : Nat.floor (3 * Real.log (max (1 : ℝ) (spar gR : ℝ))) + 1 ≤ L := by
    refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
    linarith
  have hg_mbs := klmy21_lemma_3_1_mbs_le_log_spar_sq g
  calc mbs f ≤ mbs gR := hmbs_le
    _ ≤ 2 * (Nat.floor (3 * Real.log (max 1 (spar gR))) + 1) ^ 2 := hg_mbs
    _ ≤ 2 * L ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hLg_le 2)

/-- **KLMY '21 Theorem 1.5 (Repaired Hitting-Set Complexity for Finite-Range Polynomials):**
If `f : {0, 1}^n → ℝ` takes values in a finite set `S` of size `s = S.card` and has sparsity
`r = spar(f)`, then with `L_s = ⌊3 (s - 1) ln(r + 1)⌋ + 1` and `L_1 = ⌊3 ln(r + 1)⌋ + 1`,
`HSC(f) ≤ 8 · L_s⁴ · L_1 + 1 = O(s⁴ · (log(r + 1))⁵)` and `M(f)` admits a hitting set of that
size. -/
theorem klmy21_theorem_1_5_finite_range_hsc (f : Assignment n → ℝ) (S : Finset ℝ)
    (hS : ∀ x : Assignment n, f x ∈ S) :
    let L_s : ℕ := Nat.floor (3 * ((S.card - 1 : ℕ) : ℝ) * Real.log ((spar f + 1 : ℕ) : ℝ)) + 1
    let L_1 : ℕ := Nat.floor (3 * Real.log ((spar f + 1 : ℕ) : ℝ)) + 1
    hsc f ≤ 8 * L_s ^ 4 * L_1 + 1 ∧
    ∃ H : Finset (Fin n), IsHittingSet (nonconstMonos f) H ∧ H.card ≤ 8 * L_s ^ 4 * L_1 + 1 := by
  intro L_s L_1
  have hmbs : mbs f ≤ 2 * L_s ^ 2 := klmy21_lemma_5_1_finite_range_mbs f S hS
  have hfmbs : fmbs f ≤ 24 * (L_s : ℝ) ^ 4 := by
    have h1 := lemma_3_2_fmbs_le_six_mbs_sq f
    have hmbsR : (mbs f : ℝ) ≤ 2 * (L_s : ℝ) ^ 2 := by exact_mod_cast hmbs
    have hsq : (mbs f : ℝ) ^ 2 ≤ (2 * (L_s : ℝ) ^ 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (mbs f)]
    linarith
  have hhsc : hsc f ≤ 8 * L_s ^ 4 * L_1 + 1 := by
    by_cases hM0 : (nonconstMonos f).card = 0
    · rw [(lemma_3_3_hsc_le_fmbs_mul_log f).1 hM0]; omega
    · have hM1 : 1 ≤ (nonconstMonos f).card := by omega
      have hspar1 : 1 ≤ spar f := hM1.trans (nonconstMonos_card_le_spar f)
      have hlog_le : Real.log (spar f : ℝ) ≤ Real.log ((spar f + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hspar1) (by exact_mod_cast Nat.le_succ (spar f))
      have hlog_lt : Real.log (spar f : ℝ) < (L_1 : ℝ) / 3 := by
        have hlt : 3 * Real.log ((spar f + 1 : ℕ) : ℝ) < (L_1 : ℝ) := by
          dsimp only [L_1]
          simpa only [Nat.cast_add, Nat.cast_one] using
            Nat.lt_floor_add_one (3 * Real.log ((spar f + 1 : ℕ) : ℝ))
        linarith
      have hlog_nn : 0 ≤ Real.log (spar f : ℝ) := Real.log_nonneg (by exact_mod_cast hspar1)
      have hprod_le : fmbs f * Real.log (spar f : ℝ) ≤ (8 * L_s ^ 4 * L_1 : ℕ) := by
        have h1 : fmbs f * Real.log (spar f : ℝ) ≤ 24 * (L_s : ℝ) ^ 4 * ((L_1 : ℝ) / 3) :=
          mul_le_mul hfmbs hlog_lt.le hlog_nn (by positivity)
        have h2 : 24 * (L_s : ℝ) ^ 4 * ((L_1 : ℝ) / 3) = ((8 * L_s ^ 4 * L_1 : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      have h3 := lemma_3_3_hsc_le_fmbs_mul_log_spar f hM1
      have hfloor : Nat.floor (fmbs f * Real.log (spar f : ℝ)) ≤ 8 * L_s ^ 4 * L_1 :=
        Nat.floor_le_of_le hprod_le
      omega
  refine ⟨hhsc, ?_⟩
  have h0 : hscSetSystem (nonconstMonos f) ≤ hsc f := by
    have h1' : hscAt f (assignZero n) ≤ hsc f := hscAt_le_hsc f (assignZero n)
    rw [hscAt_eq_hsc_nonconstMonos] at h1'
    have hrestrict0 : restrictAtOne f (assignZero n) = f := by
      funext x; simp [restrictAtOne, assignOr_zero_left]
    rwa [hrestrict0] at h1'
  exact (hscSetSystem_le_iff (empty_notMem_nonconstMonos f) _).mp (h0.trans hhsc)

/-- **Example 5.2 (`linearSumFn s`):** `f(x) = ∑_{i ∈ Fin s} x_i`. -/
def linearSumFn (s : ℕ) : Assignment s → ℝ := fun x => ∑ i : Fin s, bitVal ℝ (x i)

/-- Exact proof of **KLMY '21 Example 5.2**: `linearSumFn s` has sparsity `s`, takes values in a
set of size `s + 1` (namely `{0, 1, …, s}`), and satisfies `MBS = HSC = s`. -/
theorem klmy21_example_5_2_linear_sum (s : ℕ) :
    let S : Finset ℝ := (Finset.range (s + 1)).image (fun k : ℕ => (k : ℝ))
    S.card = s + 1 ∧
    (∀ x : Assignment s, linearSumFn s x ∈ S) ∧
    spar (linearSumFn s) = s ∧
    mbs (linearSumFn s) = s ∧
    hsc (linearSumFn s) = s := by
  classical
  intro S
  have hScard : S.card = s + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSmem : ∀ x : Assignment s, linearSumFn s x ∈ S := by
    intro x
    let cnt := (Finset.univ.filter fun i : Fin s => x i = true).card
    have hle : cnt ≤ s :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hval : linearSumFn s x = (cnt : ℝ) := by
      dsimp only [linearSumFn, cnt, bitVal]
      rw [Finset.sum_boole]
    rw [hval]
    exact Finset.mem_image.mpr ⟨cnt, Finset.mem_range.mpr (by omega), rfl⟩
  let singImg : Finset (Finset (Fin s)) := Finset.univ.image fun i : Fin s => ({i} : Finset (Fin s))
  have hrep : ∀ x : Assignment s, linearSumFn s x =
      ∑ T : Finset (Fin s), (if T ∈ singImg then (1 : ℝ) else 0) * mono ℝ T x := by
    intro x
    have hsplit : ∑ T : Finset (Fin s), (if T ∈ singImg then (1 : ℝ) else 0) * mono ℝ T x =
        ∑ T ∈ singImg, mono ℝ T x := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter (fun T => T ∈ singImg) = singImg := by ext T; simp
      rw [hfilt]
    rw [hsplit, Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
    exact Finset.sum_congr rfl fun i _ => by simp [mono]
  have hcoeff : mlCoeff (linearSumFn s) = fun T => if T ∈ singImg then 1 else 0 :=
    (mlCoeff_unique hrep).symm
  have hsupp : mlSupport (linearSumFn s) = singImg := by
    ext T; simp [mem_mlSupport, hcoeff]
  have hspar : spar (linearSumFn s) = s := by
    rw [spar, hsupp, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ, Fintype.card_fin]
  have hM : nonconstMonos (linearSumFn s) = singImg := by
    ext T
    simp only [nonconstMonos, hsupp, Finset.mem_erase]
    constructor
    · exact fun h => h.2
    · intro hT
      rcases Finset.mem_image.mp hT with ⟨i, _, rfl⟩
      exact ⟨Finset.singleton_ne_empty i, hT⟩
  have hmbs_ge : s ≤ mbs (linearSumFn s) := by
    have h0 : s ≤ mbsAt (linearSumFn s) (assignZero s) := by
      refine le_mbsAt_of_indexed (fun i : Fin s => ({i} : Finset (Fin s))) ?_ ?_
      · intro i
        refine (mem_sensBlocks _ _ _).mpr ⟨by simp [assignToSet_zero], ?_⟩
        have hfz : linearSumFn s (assignZero s) = 0 := by simp [linearSumFn, assignZero]
        have hfw : linearSumFn s (assignOr (assignZero s) (setToAssign {i})) = 1 := by
          rw [assignOr_zero_left]
          dsimp only [linearSumFn]
          rw [Finset.sum_eq_single i]
          · simp [setToAssign]
          · intro j _ hne; simp [setToAssign, hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hfw, hfz]; norm_num
      · intro i j hne; exact Finset.disjoint_singleton.mpr hne
    exact h0.trans (mbsAt_le_mbs _ _)
  have hhsc_le : hsc (linearSumFn s) ≤ s := by
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_le_iff]
    exact ⟨Finset.univ, isHittingSet_univ (empty_notMem_sensBlocks _ z), by simp⟩
  have hchain : mbs (linearSumFn s) ≤ hsc (linearSumFn s) := by
    have h := (claim_2_15_global (linearSumFn s)).1.trans
      ((claim_2_15_global (linearSumFn s)).2.1.le.trans (claim_2_15_global (linearSumFn s)).2.2)
    exact_mod_cast h
  exact ⟨hScard, hSmem, hspar, by omega, by omega⟩

end FiniteRange

/-! ## Section 4: Standalone Set-System Dichotomy (Theorem 1.6) -/

section Theorem16

variable {n : ℕ}

/-- **KLMY '21 Theorem 1.6 (Set-System Hitting-Set vs. Disjoint-Projection Dichotomy, with
required `∅ ∉ F` guard):**
For every family `F` of nonempty subsets of `Fin n` (`∅ ∉ F`) and every `m ≥ 1`, at least one of
the following holds:
1. `F` has a hitting set `H` of size at most `⌊6 · m² · ln(max 1 |F|)⌋ + 1`;
2. there exists a subset `T ⊆ Fin n` such that `F_T = {S \ T | S ∈ F}` contains `m` pairwise
   disjoint nonempty sets. -/
theorem klmy21_theorem_1_6_set_system_dichotomy (F : Finset (Finset (Fin n)))
    (hnoEmpty : (∅ : Finset (Fin n)) ∉ F) {m : ℕ} (_hm : 1 ≤ m) :
    (∃ H : Finset (Fin n), IsHittingSet F H ∧
      H.card ≤ Nat.floor (6 * (m : ℝ) ^ 2 * Real.log (max 1 F.card)) + 1) ∨
    (∃ T : Finset (Fin n), ∃ P : Finset (Finset (Fin n)),
      P ⊆ F.image (fun S => S \ T) ∧
      (∀ U ∈ P, U.Nonempty) ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      m ≤ P.card) := by
  classical
  let f : Assignment n → ℝ := fun x => ∑ S ∈ F, mono ℝ S x
  have hrep : ∀ x : Assignment n, f x =
      ∑ S : Finset (Fin n), (if S ∈ F then (1 : ℝ) else 0) * mono ℝ S x := by
    intro x
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun S => S ∈ F) = F := by ext S; simp
    rw [hfilt]
  have hcoeff : mlCoeff f = fun S => if S ∈ F then 1 else 0 := (mlCoeff_unique hrep).symm
  have hsupp : mlSupport f = F := by ext S; simp [mem_mlSupport, hcoeff]
  have hM : nonconstMonos f = F := by
    ext S
    simp only [nonconstMonos, hsupp, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hS => ⟨fun h0 => hnoEmpty (h0 ▸ hS), hS⟩⟩
  have hspar : spar f = F.card := by rw [spar, hsupp]
  by_cases hlt : mbs f < m
  · left
    by_cases hF0 : F = ∅
    · refine ⟨∅, fun w hw => (by rw [hF0] at hw; cases hw), by simp⟩
    · have hM1 : 1 ≤ (nonconstMonos f).card := by
        rw [hM]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF0)
      obtain ⟨_, H, hHhit, hHcard⟩ := (klmy21_theorem_1_4_real_poly_hsc f).2 hM1
      rw [hM] at hHhit
      rw [hspar] at hHcard
      have hF1 : 1 ≤ F.card := by rwa [hM] at hM1
      have hmaxF : max (1 : ℝ) (F.card : ℝ) = (F.card : ℝ) :=
        max_eq_right (by exact_mod_cast hF1)
      have hlog_nn : 0 ≤ Real.log (F.card : ℝ) := Real.log_nonneg (by exact_mod_cast hF1)
      have hmbs_le : (mbs f : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hle : (mbs f : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt.le
        nlinarith [Nat.cast_nonneg (α := ℝ) (mbs f)]
      have hprod : 6 * (mbs f : ℝ) ^ 2 * Real.log (F.card : ℝ) ≤
          6 * (m : ℝ) ^ 2 * Real.log (max (1 : ℝ) (F.card : ℝ)) := by
        rw [hmaxF]
        nlinarith
      exact ⟨H, hHhit, hHcard.trans (Nat.add_le_add_right (Nat.floor_mono hprod) 1)⟩
  · right
    have hm_le : m ≤ mbs f := by omega
    obtain ⟨z, hz⟩ := exists_mbs_attained f
    have hm_at : m ≤ mbsAt f z := by omega
    obtain ⟨B, hBW, hBdisj⟩ := indexed_of_le_mbsAt hm_at
    -- Shrink each sensitive block `B t` to a minimal element `B' t ∈ sensBlocks f z`.
    have hmin_ex : ∀ t : Fin m, ∃ w : Finset (Fin n),
        w ⊆ B t ∧ IsMinimalIn (sensBlocks f z) w := fun t =>
      exists_minimal_subset (hBW t)
    choose B' hB'sub hB'min using hmin_ex
    -- Compute `mlCoeff (restrictAtOne f z)` explicitly in terms of `F.image (· \ T)`.
    let T := assignToSet z
    let cT : Finset (Fin n) → ℝ := fun U =>
      ((F.filter fun S => S \ T = U).card : ℝ)
    have hrep_z : ∀ y : Assignment n,
        restrictAtOne f z y = ∑ U : Finset (Fin n), cT U * mono ℝ U y := by
      intro y
      have hmono_or : ∀ S : Finset (Fin n), mono ℝ S (assignOr z y) = mono ℝ (S \ T) y := by
        intro S
        rw [mono_eq_ite, mono_eq_ite]
        have hiff : (∀ i ∈ S, assignOr z y i = true) ↔ ∀ i ∈ S \ T, y i = true := by
          constructor
          · intro hall i hi
            obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp hi
            have hzf : z i = false := by
              simp only [T, mem_assignToSet] at hiT
              exact Bool.eq_false_iff.mpr hiT
            simpa [assignOr, hzf] using hall i hiS
          · intro hall i hiS
            by_cases hzi : z i = true
            · simp [assignOr, hzi]
            · have hiT : i ∉ T := by simp [T, mem_assignToSet, hzi]
              simp [assignOr, hall i (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)]
        by_cases h1 : ∀ i ∈ S, assignOr z y i = true
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
      change ∑ S ∈ F, mono ℝ S (assignOr z y) = _
      simp_rw [hmono_or]
      have hgroup : ∑ U : Finset (Fin n), cT U * mono ℝ U y =
          ∑ U : Finset (Fin n), ∑ S ∈ F.filter (fun S => S \ T = U), mono ℝ (S \ T) y := by
        refine Finset.sum_congr rfl fun U _ => ?_
        dsimp only [cT]
        have heq : ∑ S ∈ F.filter (fun S => S \ T = U), mono ℝ (S \ T) y =
            ∑ _S ∈ F.filter (fun S => S \ T = U), mono ℝ U y :=
          Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
        rw [heq, Finset.sum_const, nsmul_eq_mul]
      rw [hgroup, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S \ T)
        (fun _ _ => Finset.mem_univ _)]
    have hcoeff_z : mlCoeff (restrictAtOne f z) = cT := (mlCoeff_unique hrep_z).symm
    have hB'inM : ∀ t : Fin m, B' t ∈ nonconstMonos (restrictAtOne f z) := fun t =>
      ((claim_2_1_minimal_W_iff_minimal_M f z (B' t)).mp (hB'min t)).1
    have hB'inImg : ∀ t : Fin m, B' t ∈ F.image (fun S => S \ T) := by
      intro t
      have hMmem := hB'inM t
      have hsupp_mem : B' t ∈ mlSupport (restrictAtOne f z) := (Finset.mem_erase.mp hMmem).2
      rw [mem_mlSupport, hcoeff_z] at hsupp_mem
      have hne : (F.filter fun S => S \ T = B' t).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hsupp_mem (by simp [cT, hempty])
      obtain ⟨S, hS⟩ := hne
      obtain ⟨hSF, hST⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_image.mpr ⟨S, hSF, hST⟩
    have hB'ne : ∀ t : Fin m, (B' t).Nonempty := fun t =>
      nonempty_of_mem_sensBlocks (hB'min t).1
    have hB'disj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B' t₁) (B' t₂) := fun t₁ t₂ hne =>
      Disjoint.mono (hB'sub t₁) (hB'sub t₂) (hBdisj t₁ t₂ hne)
    have hB'inj : Function.Injective B' := by
      intro t₁ t₂ hEq
      by_contra hne
      have hd := hB'disj t₁ t₂ hne
      rw [hEq, Finset.disjoint_iff_inter_eq_empty, Finset.inter_self] at hd
      exact (hB'ne t₂).ne_empty hd
    let P : Finset (Finset (Fin n)) := Finset.univ.image B'
    refine ⟨T, P, ?_, ?_, ?_, ?_⟩
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨t, _, rfl⟩
      exact hB'inImg t
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨t, _, rfl⟩
      exact hB'ne t
    · intro U₁ hU₁ U₂ hU₂ hne
      rcases Finset.mem_image.mp hU₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hU₂ with ⟨t₂, _, rfl⟩
      exact hB'disj t₁ t₂ fun h => hne (h ▸ rfl)
    · rw [Finset.card_image_of_injective _ hB'inj, Finset.card_univ, Fintype.card_fin]

/-- **Counterexample to Theorem 1.6 without the `∅ ∉ F` guard:**
For `F = {∅}` and `m = 2`, neither disjunct of Theorem 1.6 holds: `F` has no hitting set of any
size, and for every `T ⊆ Fin n`, `F_T = {∅}` contains no nonempty sets and has size `1 < 2`. -/
theorem klmy21_theorem_1_6_empty_set_counterexample (n : ℕ) :
    let F : Finset (Finset (Fin n)) := {∅}
    (¬ ∃ H : Finset (Fin n), IsHittingSet F H) ∧
    (¬ ∃ T : Finset (Fin n), ∃ P : Finset (Finset (Fin n)),
      P ⊆ F.image (fun S => S \ T) ∧
      (∀ U ∈ P, U.Nonempty) ∧
      2 ≤ P.card) := by
  intro F
  constructor
  · rintro ⟨H, hH⟩
    have hne := hH ∅ (Finset.mem_singleton_self ∅)
    simp at hne
  · rintro ⟨T, P, hPsub, hPne, hP2⟩
    have hP_nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨U, hUP⟩ := hP_nonempty
    have hUimg := hPsub hUP
    rcases Finset.mem_image.mp hUimg with ⟨S, hSF, rfl⟩
    rw [Finset.mem_singleton.mp hSF, Finset.empty_sdiff] at hUP
    exact (hPne ∅ hUP).ne_empty rfl

end Theorem16

/-! ## Section 5: Examples 2.18 (AND-OR) and 2.19 (Redundant Indexing) -/

section Examples218And219

/-- **Example 2.18 (AND-OR, with corrected `(x_j + y_j - x_j y_j)` expansion):**
For `f(x, y) = ⋀_{j ∈ Fin n} (x_j ∨ y_j)` on `2n` variables (`n ≥ 1`), `MBS(f) = 2`, `HSC(f) = 2`,
and `spar(f) = 3 ^ n`. -/
def andOrFn (n : ℕ) : Assignment (2 * n) → Bool :=
  fun z => decide (∀ j : Fin n,
    z ⟨2 * j.val, by omega⟩ = true ∨ z ⟨2 * j.val + 1, by omega⟩ = true)

/-- Exact proof of Example 2.18 (`MBS = HSC = 2`, `spar = 3^n`). -/
theorem example_2_18_and_or {n : ℕ} (hn : 1 ≤ n) :
    let fR : Assignment (2 * n) → ℝ := fun z => bitVal ℝ (andOrFn n z)
    mbs fR = 2 ∧ hsc fR = 2 ∧ spar fR = 3 ^ n := by
  classical
  intro fR
  let xIdx : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val, by omega⟩
  let yIdx : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val + 1, by omega⟩
  let c : Finset (Fin (2 * n)) → ℝ := fun S =>
    if ∀ j : Fin n, xIdx j ∈ S ∨ yIdx j ∈ S then
      (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin n => xIdx j ∈ S ∧ yIdx j ∈ S).card
    else 0
  have hrep : ∀ z : Assignment (2 * n), fR z = ∑ S : Finset (Fin (2 * n)), c S * mono ℝ S z := by
    intro z
    have hprod : fR z = ∏ j : Fin n,
        (bitVal ℝ (z (xIdx j)) + bitVal ℝ (z (yIdx j)) -
          bitVal ℝ (z (xIdx j)) * bitVal ℝ (z (yIdx j))) := by
      have hfac : ∀ j : Fin n,
          bitVal ℝ (z (xIdx j)) + bitVal ℝ (z (yIdx j)) -
            bitVal ℝ (z (xIdx j)) * bitVal ℝ (z (yIdx j)) =
          if z (xIdx j) = true ∨ z (yIdx j) = true then 1 else 0 := by
        intro j
        cases z (xIdx j) <;> cases z (yIdx j) <;> simp [bitVal]
      simp_rw [hfac, Finset.prod_boole]
      simp only [Finset.mem_univ, forall_true_left]
      by_cases h : ∀ j : Fin n, z (xIdx j) = true ∨ z (yIdx j) = true
      · have htrue : andOrFn n z = true := decide_eq_true (by simpa [xIdx, yIdx] using h)
        rw [ite_eq_left h]
        simp [fR, htrue, bitVal]
      · have hfalse : andOrFn n z = false := decide_eq_false (by simpa [xIdx, yIdx] using h)
        rw [ite_eq_right h]
        simp [fR, hfalse, bitVal]
    rw [hprod]
    let term : Fin n → Fin 3 → ℝ := fun j t =>
      match t.val with
      | 0 => bitVal ℝ (z (xIdx j))
      | 1 => bitVal ℝ (z (yIdx j))
      | _ => -(bitVal ℝ (z (xIdx j)) * bitVal ℝ (z (yIdx j)))
    have hsum3 : ∀ j : Fin n,
        bitVal ℝ (z (xIdx j)) + bitVal ℝ (z (yIdx j)) -
          bitVal ℝ (z (xIdx j)) * bitVal ℝ (z (yIdx j)) = ∑ t : Fin 3, term j t := by
      intro j
      simp [Fin.sum_univ_three, term]; ring
    simp_rw [hsum3]
    rw [Fintype.prod_sum term]
    let toSet : (Fin n → Fin 3) → Finset (Fin (2 * n)) := fun σ =>
      Finset.univ.filter fun i =>
        let j : Fin n := ⟨i.val / 2, by omega⟩
        if i.val % 2 = 0 then (σ j).val = 0 ∨ (σ j).val = 2
        else (σ j).val = 1 ∨ (σ j).val = 2
    have hmemX : ∀ σ j, xIdx j ∈ toSet σ ↔ (σ j).val = 0 ∨ (σ j).val = 2 := by
      intro σ j
      have hdiv : 2 * j.val / 2 = j.val := by omega
      have hmod : 2 * j.val % 2 = 0 := by omega
      simp [toSet, xIdx, hdiv, hmod]
    have hmemY : ∀ σ j, yIdx j ∈ toSet σ ↔ (σ j).val = 1 ∨ (σ j).val = 2 := by
      intro σ j
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      have hmod : (2 * j.val + 1) % 2 = 1 := by omega
      simp [toSet, yIdx, hdiv, hmod]
    have hvalid : ∀ σ, ∀ j, xIdx j ∈ toSet σ ∨ yIdx j ∈ toSet σ := by
      intro σ j
      rw [hmemX, hmemY]
      have := (σ j).isLt; omega
    have hterm_eq : ∀ σ : Fin n → Fin 3,
        ∏ j : Fin n, term j (σ j) = c (toSet σ) * mono ℝ (toSet σ) z := by
      intro σ
      have hboth : (Finset.univ.filter fun j : Fin n => xIdx j ∈ toSet σ ∧ yIdx j ∈ toSet σ) =
          Finset.univ.filter fun j : Fin n => (σ j).val = 2 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemX, hmemY]
        have := (σ j).isLt; omega
      have hcσ : c (toSet σ) =
          ∏ j : Fin n, if (σ j).val = 2 then (-1 : ℝ) else 1 := by
        dsimp only [c]
        rw [ite_eq_left (hvalid σ), hboth, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one]
      have hmσ : mono ℝ (toSet σ) z =
          ∏ j : Fin n, (if (σ j).val = 0 ∨ (σ j).val = 2 then bitVal ℝ (z (xIdx j)) else 1) *
            (if (σ j).val = 1 ∨ (σ j).val = 2 then bitVal ℝ (z (yIdx j)) else 1) := by
        unfold mono
        have heq_univ : ∏ i : Fin (2 * n), (if i ∈ toSet σ then bitVal ℝ (z i) else 1) =
            ∏ j : Fin n, (if xIdx j ∈ toSet σ then bitVal ℝ (z (xIdx j)) else 1) *
              (if yIdx j ∈ toSet σ then bitVal ℝ (z (yIdx j)) else 1) := by
          let e2 : Fin n × Fin 2 ≃ Fin (2 * n) :=
            { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
              invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
              left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega))
                (Fin.ext (by dsimp; omega))
              right_inv := fun i => Fin.ext (by dsimp; omega) }
          rw [← Equiv.prod_comp e2, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fin.prod_univ_two]
          rfl
        have h1 : ∏ i ∈ toSet σ, bitVal ℝ (z i) =
            ∏ i : Fin (2 * n), if i ∈ toSet σ then bitVal ℝ (z i) else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 1; ext i; simp
        rw [h1, heq_univ]
        refine Finset.prod_congr rfl fun j _ => by simp [hmemX, hmemY]
      rw [hcσ, hmσ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hlt := (σ j).isLt
      rcases (show (σ j).val = 0 ∨ (σ j).val = 1 ∨ (σ j).val = 2 by omega) with h0 | h1 | h2
      · simp [term, h0]
      · simp [term, h1]
      · simp [term, h2]
    have hRHS : ∑ S : Finset (Fin (2 * n)), c S * mono ℝ S z =
        ∑ S ∈ Finset.univ.filter (fun S => ∀ j : Fin n, xIdx j ∈ S ∨ yIdx j ∈ S),
          c S * mono ℝ S z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by dsimp only [c]; split_ifs <;> ring
    rw [hRHS]
    refine Finset.sum_bij (fun σ _ => toSet σ) ?_ ?_ ?_ ?_
    · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid σ⟩
    · intro σ₁ _ σ₂ _ hEq
      funext j
      have hx : ((σ₁ j).val = 0 ∨ (σ₁ j).val = 2) ↔ ((σ₂ j).val = 0 ∨ (σ₂ j).val = 2) := by
        rw [← hmemX, ← hmemX, hEq]
      have hy : ((σ₁ j).val = 1 ∨ (σ₁ j).val = 2) ↔ ((σ₂ j).val = 1 ∨ (σ₂ j).val = 2) := by
        rw [← hmemY, ← hmemY, hEq]
      have h1 := (σ₁ j).isLt; have h2 := (σ₂ j).isLt
      exact Fin.ext (by omega)
    · intro S hS
      have hval := (Finset.mem_filter.mp hS).2
      let σ : Fin n → Fin 3 := fun j =>
        if xIdx j ∈ S then (if yIdx j ∈ S then 2 else 0) else 1
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      ext i
      let j : Fin n := ⟨i.val / 2, by omega⟩
      have hvalj := hval j
      by_cases hmod : i.val % 2 = 0
      · have hi : i = xIdx j := Fin.ext (by dsimp [xIdx, j]; omega)
        rw [hi, hmemX]
        dsimp only [σ]
        by_cases hx : xIdx j ∈ S <;> by_cases hy : yIdx j ∈ S <;> simp_all
      · have hi : i = yIdx j := Fin.ext (by dsimp [yIdx, j]; omega)
        rw [hi, hmemY]
        dsimp only [σ]
        by_cases hx : xIdx j ∈ S <;> by_cases hy : yIdx j ∈ S <;> simp_all
    · intro σ _; exact hterm_eq σ
  have hcoeff : mlCoeff fR = c := (mlCoeff_unique hrep).symm
  have hspar : spar fR = 3 ^ n := by
    have hsupp : mlSupport fR =
        Finset.univ.filter (fun S : Finset (Fin (2 * n)) =>
          ∀ j : Fin n, xIdx j ∈ S ∨ yIdx j ∈ S) := by
      ext S
      simp only [mem_mlSupport, hcoeff, Finset.mem_filter, Finset.mem_univ, true_and, c]
      by_cases h : ∀ j : Fin n, xIdx j ∈ S ∨ yIdx j ∈ S
      · simp [h, pow_ne_zero]
      · simp [h]
    rw [spar, hsupp]
    have hcard : (Finset.univ.filter fun S : Finset (Fin (2 * n)) =>
        ∀ j : Fin n, xIdx j ∈ S ∨ yIdx j ∈ S).card = Fintype.card (Fin n → Fin 3) := by
      refine Finset.card_bij (fun S _ => fun j : Fin n =>
          if xIdx j ∈ S then (if yIdx j ∈ S then (2 : Fin 3) else 0) else 1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hv1 := (Finset.mem_filter.mp hS₁).2
        have hv2 := (Finset.mem_filter.mp hS₂).2
        ext i
        let j : Fin n := ⟨i.val / 2, by omega⟩
        have hj := congrFun hEq j
        have hv1j := hv1 j; have hv2j := hv2 j
        by_cases hmod : i.val % 2 = 0
        · have hi : i = xIdx j := Fin.ext (by dsimp [xIdx, j]; omega)
          rw [hi]
          by_cases hx1 : xIdx j ∈ S₁ <;> by_cases hy1 : yIdx j ∈ S₁ <;>
            by_cases hx2 : xIdx j ∈ S₂ <;> by_cases hy2 : yIdx j ∈ S₂ <;> simp_all
        · have hi : i = yIdx j := Fin.ext (by dsimp [yIdx, j]; omega)
          rw [hi]
          by_cases hx1 : xIdx j ∈ S₁ <;> by_cases hy1 : yIdx j ∈ S₁ <;>
            by_cases hx2 : xIdx j ∈ S₂ <;> by_cases hy2 : yIdx j ∈ S₂ <;> simp_all
      · intro σ _
        let S : Finset (Fin (2 * n)) := Finset.univ.filter fun i =>
          let j : Fin n := ⟨i.val / 2, by omega⟩
          if i.val % 2 = 0 then (σ j).val = 0 ∨ (σ j).val = 2
          else (σ j).val = 1 ∨ (σ j).val = 2
        have hxS : ∀ j, xIdx j ∈ S ↔ (σ j).val = 0 ∨ (σ j).val = 2 := fun j => by
          simp [S, xIdx, show 2 * j.val / 2 = j.val by omega, show 2 * j.val % 2 = 0 by omega]
        have hyS : ∀ j, yIdx j ∈ S ↔ (σ j).val = 1 ∨ (σ j).val = 2 := fun j => by
          simp [S, yIdx, show (2 * j.val + 1) / 2 = j.val by omega,
            show (2 * j.val + 1) % 2 = 1 by omega]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
          rw [hxS, hyS]; have := (σ j).isLt; omega⟩, funext fun j => ?_⟩
        have hlt := (σ j).isLt
        rcases (show (σ j).val = 0 ∨ (σ j).val = 1 ∨ (σ j).val = 2 by omega) with h0 | h1 | h2
        · have hx : xIdx j ∈ S := (hxS j).mpr (Or.inl h0)
          have hy : yIdx j ∉ S := fun h => by rcases (hyS j).mp h with h' | h' <;> omega
          simp [hx, hy, Fin.ext_iff, h0]
        · have hx : xIdx j ∉ S := fun h => by rcases (hxS j).mp h with h' | h' <;> omega
          simp [hx, Fin.ext_iff, h1]
        · have hx : xIdx j ∈ S := (hxS j).mpr (Or.inr h2)
          have hy : yIdx j ∈ S := (hyS j).mpr (Or.inr h2)
          simp [hx, hy, Fin.ext_iff, h2]
    rw [hcard]; simp
  have hhsc_le : hsc fR ≤ 2 := by
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_le_iff]
    by_cases hz : ∀ j : Fin n, z (xIdx j) = true ∨ z (yIdx j) = true
    · refine ⟨∅, fun w hw => ?_, by simp⟩
      exfalso
      have hne := ((mem_sensBlocks fR z w).mp hw).2
      have h1 : andOrFn n z = true := decide_eq_true hz
      have h2 : andOrFn n (assignOr z (setToAssign w)) = true :=
        decide_eq_true fun j => by
          rcases hz j with hx | hy
          · exact Or.inl (by simp [assignOr, xIdx] at hx ⊢; exact Or.inl hx)
          · exact Or.inr (by simp [assignOr, yIdx] at hy ⊢; exact Or.inl hy)
      simp [fR, h1, h2] at hne
    · push Not at hz
      obtain ⟨j₀, hx0, hy0⟩ := hz
      have hxf : z (xIdx j₀) = false := Bool.eq_false_iff.mpr hx0
      have hyf : z (yIdx j₀) = false := Bool.eq_false_iff.mpr hy0
      refine ⟨{xIdx j₀, yIdx j₀}, fun w hw => ?_,
        (Finset.card_insert_le _ _).trans (by simp)⟩
      have hne := ((mem_sensBlocks fR z w).mp hw).2
      have hfz : andOrFn n z = false :=
        decide_eq_false fun h => by
          rcases h j₀ with hx | hy
          · exact hx0 hx
          · exact hy0 hy
      have hfw : andOrFn n (assignOr z (setToAssign w)) = true := by
        cases h : andOrFn n (assignOr z (setToAssign w))
        · exfalso; simp [fR, h, hfz] at hne
        · rfl
      rcases (of_decide_eq_true hfw) j₀ with hx | hy
      · have hmem : xIdx j₀ ∈ w := by
          change assignOr z (setToAssign w) (xIdx j₀) = true at hx
          simpa [assignOr, setToAssign, hxf] using hx
        exact ⟨xIdx j₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hmem⟩⟩
      · have hmem : yIdx j₀ ∈ w := by
          change assignOr z (setToAssign w) (yIdx j₀) = true at hy
          simpa [assignOr, setToAssign, hyf] using hy
        exact ⟨yIdx j₀, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hmem⟩⟩
  have hmbs_ge : 2 ≤ mbs fR := by
    let j0 : Fin n := ⟨0, hn⟩
    let z0 : Assignment (2 * n) := fun i =>
      decide (i ≠ xIdx j0 ∧ i ≠ yIdx j0)
    have h2 : 2 ≤ mbsAt fR z0 := by
      refine le_mbsAt_of_indexed (fun t : Fin 2 => if t = 0 then {xIdx j0} else {yIdx j0}) ?_ ?_
      · intro t; fin_cases t
        · refine (mem_sensBlocks fR z0 {xIdx j0}).mpr ⟨by simp [z0, assignToSet], ?_⟩
          have hfz : andOrFn n z0 = false :=
            decide_eq_false fun h => by
              rcases h j0 with hx | hy
              · change z0 (xIdx j0) = true at hx; simp [z0] at hx
              · change z0 (yIdx j0) = true at hy; simp [z0] at hy
          have hfw : andOrFn n (assignOr z0 (setToAssign {xIdx j0})) = true :=
            decide_eq_true fun j => by
              by_cases hj : j = j0
              · subst hj; left; change assignOr z0 (setToAssign {xIdx j0}) (xIdx j0) = true
                simp [assignOr, setToAssign]
              · left
                have hne1 : xIdx j ≠ xIdx j0 := fun h =>
                  hj (Fin.ext (by have := congrArg Fin.val h; dsimp [xIdx] at this; omega))
                have hne2 : xIdx j ≠ yIdx j0 := fun h => by
                  have := congrArg Fin.val h; dsimp [xIdx, yIdx] at this; omega
                change assignOr z0 (setToAssign {xIdx j0}) (xIdx j) = true
                simp [assignOr, z0, hne1, hne2]
          simp [fR, hfz, hfw, bitVal]
        · refine (mem_sensBlocks fR z0 {yIdx j0}).mpr ⟨by simp [z0, assignToSet], ?_⟩
          have hfz : andOrFn n z0 = false :=
            decide_eq_false fun h => by
              rcases h j0 with hx | hy
              · change z0 (xIdx j0) = true at hx; simp [z0] at hx
              · change z0 (yIdx j0) = true at hy; simp [z0] at hy
          have hfw : andOrFn n (assignOr z0 (setToAssign {yIdx j0})) = true :=
            decide_eq_true fun j => by
              by_cases hj : j = j0
              · subst hj; right; change assignOr z0 (setToAssign {yIdx j0}) (yIdx j0) = true
                simp [assignOr, setToAssign]
              · left
                have hne1 : xIdx j ≠ xIdx j0 := fun h =>
                  hj (Fin.ext (by have := congrArg Fin.val h; dsimp [xIdx] at this; omega))
                have hne2 : xIdx j ≠ yIdx j0 := fun h => by
                  have := congrArg Fin.val h; dsimp [xIdx, yIdx] at this; omega
                change assignOr z0 (setToAssign {yIdx j0}) (xIdx j) = true
                simp [assignOr, z0, hne1, hne2]
          simp [fR, hfz, hfw, bitVal]
      · intro t₁ t₂ hne
        have hxy : xIdx j0 ≠ yIdx j0 := fun h => by
          have := congrArg Fin.val h; dsimp [xIdx, yIdx] at this; omega
        fin_cases t₁ <;> fin_cases t₂
        · exact absurd rfl hne
        · simpa using Finset.disjoint_singleton.mpr hxy
        · simpa using Finset.disjoint_singleton.mpr hxy.symm
        · exact absurd rfl hne
    exact h2.trans (mbsAt_le_mbs fR z0)
  have hchain : mbs fR ≤ hsc fR := by
    have h := (claim_2_15_global fR).1.trans
      ((claim_2_15_global fR).2.1.le.trans (claim_2_15_global fR).2.2)
    exact_mod_cast h
  change mbs fR = 2 ∧ hsc fR = 2 ∧ spar fR = 3 ^ n
  exact ⟨by omega, by omega, hspar⟩

/-- **Example 2.19 (Redundant Indexing):**
On `n = 2^k + k` variables (`k ≥ 1`), with `x_S` indexed by `Fin (2^k)` (corresponding to subsets
`S ⊆ Fin k` via binary encoding `Nat.testBit`) and `y_i` indexed by `Fin k`, `redundantIndexFn k`
outputs `true` iff `y` has Hamming weight `k - 1` with unique zero `i` and `x_S = 1` for every `S`
containing `i`. It satisfies `spar = 2 * k` and `HSC ≤ 2`. -/
def redundantIndexFn (k : ℕ) : Assignment (2 ^ k + k) → Bool := fun z =>
  decide (∃ i : Fin k,
    z ⟨2 ^ k + i.val, by omega⟩ = false ∧
    (∀ j : Fin k, j ≠ i → z ⟨2 ^ k + j.val, by omega⟩ = true) ∧
    (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z ⟨s.val, by omega⟩ = true))

/-- Exact proof of Example 2.19 (`spar = 2 * k` and `HSC ≤ 2` for every `k ≥ 1`). -/
theorem example_2_19_redundant_indexing {k : ℕ} (hk : 1 ≤ k) :
    let fR : Assignment (2 ^ k + k) → ℝ := fun z => bitVal ℝ (redundantIndexFn k z)
    spar fR = 2 * k ∧ hsc fR ≤ 2 := by
  classical
  intro fR
  let xVar : Fin (2 ^ k) → Fin (2 ^ k + k) := fun s => ⟨s.val, by omega⟩
  let yVar : Fin k → Fin (2 ^ k + k) := fun i => ⟨2 ^ k + i.val, by omega⟩
  let Xset : Fin k → Finset (Fin (2 ^ k + k)) := fun i =>
    Finset.univ.filter fun u =>
      ∃ h : u.val < 2 ^ k, Nat.testBit u.val i.val = true
  let Yall : Finset (Fin (2 ^ k + k)) := Finset.univ.image yVar
  let Pset : Fin k → Finset (Fin (2 ^ k + k)) := fun i => Xset i ∪ (Yall.erase (yVar i))
  let Nset : Fin k → Finset (Fin (2 ^ k + k)) := fun i => Xset i ∪ Yall
  have hXset_inj : Function.Injective Xset := by
    intro i₁ i₂ hEq
    by_contra hne
    have hlt : 2 ^ i₁.val < 2 ^ k := Nat.pow_lt_pow_right (by decide) i₁.isLt
    let u : Fin (2 ^ k + k) := ⟨2 ^ i₁.val, by omega⟩
    have hu1 : u ∈ Xset i₁ := by
      simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and, u]
      exact ⟨hlt, by simp [Nat.testBit_two_pow]⟩
    have hu2 : u ∈ Xset i₂ := hEq ▸ hu1
    simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and, u] at hu2
    rcases hu2 with ⟨_, hbit⟩
    rw [Nat.testBit_two_pow] at hbit
    exact hne (Fin.ext (of_decide_eq_true hbit))
  have hdisjXY : ∀ i : Fin k, Disjoint (Xset i) Yall := by
    intro i
    rw [Finset.disjoint_left]
    intro u huX huY
    simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and] at huX
    rcases Finset.mem_image.mp huY with ⟨j, _, rfl⟩
    rcases huX with ⟨hlt, _⟩
    dsimp [yVar] at hlt; omega
  have hPN_ne : ∀ i j : Fin k, Pset i ≠ Nset j := by
    intro i j hEq
    have hmem : yVar i ∈ Nset j :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem yVar (Finset.mem_univ i))
    rw [← hEq] at hmem
    rcases Finset.mem_union.mp hmem with hX | hY
    · exact Finset.disjoint_left.mp (hdisjXY i) hX
        (Finset.mem_image_of_mem yVar (Finset.mem_univ i))
    · exact (Finset.mem_erase.mp hY).1 rfl
  have hP_inj : Function.Injective Pset := by
    intro i₁ i₂ hEq
    have hX : Xset i₁ = Xset i₂ := by
      have h1 : Pset i₁ \ Yall = Xset i₁ := by
        ext u; simp only [Pset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨hX | ⟨_, hY⟩, hnotY⟩
          · exact hX
          · exact absurd hY hnotY
        · intro hX
          exact ⟨Or.inl hX, fun hY => Finset.disjoint_left.mp (hdisjXY i₁) hX hY⟩
      have h2 : Pset i₂ \ Yall = Xset i₂ := by
        ext u; simp only [Pset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨hX | ⟨_, hY⟩, hnotY⟩
          · exact hX
          · exact absurd hY hnotY
        · intro hX
          exact ⟨Or.inl hX, fun hY => Finset.disjoint_left.mp (hdisjXY i₂) hX hY⟩
      rw [← h1, ← h2, hEq]
    exact hXset_inj hX
  have hN_inj : Function.Injective Nset := by
    intro i₁ i₂ hEq
    have hX : Xset i₁ = Xset i₂ := by
      have h1 : Nset i₁ \ Yall = Xset i₁ := Finset.union_sdiff_cancel_right (hdisjXY i₁)
      have h2 : Nset i₂ \ Yall = Xset i₂ := Finset.union_sdiff_cancel_right (hdisjXY i₂)
      rw [← h1, ← h2, hEq]
    exact hXset_inj hX
  let c : Finset (Fin (2 ^ k + k)) → ℝ := fun S =>
    if S ∈ Finset.univ.image Pset then 1 else if S ∈ Finset.univ.image Nset then -1 else 0
  have hrep : ∀ z : Assignment (2 ^ k + k),
      fR z = ∑ S : Finset (Fin (2 ^ k + k)), c S * mono ℝ S z := by
    intro z
    have hsum_i : ∑ S : Finset (Fin (2 ^ k + k)), c S * mono ℝ S z =
        ∑ i : Fin k, (mono ℝ (Pset i) z - mono ℝ (Nset i) z) := by
      have hdisjImg : Disjoint (Finset.univ.image Pset) (Finset.univ.image Nset) := by
        rw [Finset.disjoint_left]
        intro S hP hN
        rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hN with ⟨j, _, hEq⟩
        exact hPN_ne i j hEq.symm
      have hsplit : ∑ S : Finset (Fin (2 ^ k + k)), c S * mono ℝ S z =
          ∑ S ∈ Finset.univ.image Pset ∪ Finset.univ.image Nset, c S * mono ℝ S z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [Finset.mem_union, not_or] at hnot
        dsimp only [c]
        rw [ite_eq_right hnot.1, ite_eq_right hnot.2, zero_mul]
      rw [hsplit, Finset.sum_union hdisjImg, Finset.sum_image (fun _ _ _ _ h => hP_inj h),
        Finset.sum_image (fun _ _ _ _ h => hN_inj h)]
      have h1 : ∑ i : Fin k, c (Pset i) * mono ℝ (Pset i) z = ∑ i : Fin k, mono ℝ (Pset i) z :=
        Finset.sum_congr rfl fun i _ => by
          have hmem : Pset i ∈ Finset.univ.image Pset :=
            Finset.mem_image_of_mem Pset (Finset.mem_univ i)
          dsimp only [c]; rw [ite_eq_left hmem, one_mul]
      have h2 : ∑ i : Fin k, c (Nset i) * mono ℝ (Nset i) z = ∑ i : Fin k, -mono ℝ (Nset i) z :=
        Finset.sum_congr rfl fun i _ => by
          have hnotP : Nset i ∉ Finset.univ.image Pset := by
            intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact hPN_ne j i hj
          have hmemN : Nset i ∈ Finset.univ.image Nset :=
            Finset.mem_image_of_mem Nset (Finset.mem_univ i)
          dsimp only [c]; rw [ite_eq_right hnotP, ite_eq_left hmemN]; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_i]
    have hterm : ∀ i : Fin k, mono ℝ (Pset i) z - mono ℝ (Nset i) z =
        if z (yVar i) = false ∧ (∀ j : Fin k, j ≠ i → z (yVar j) = true) ∧
           (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z (xVar s) = true)
        then 1 else 0 := by
      intro i
      have hN_eq : Nset i = insert (yVar i) (Pset i) := by
        ext u
        simp only [Nset, Pset, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (hX | hY)
          · exact Or.inr (Or.inl hX)
          · by_cases hu : u = yVar i
            · exact Or.inl hu
            · exact Or.inr (Or.inr ⟨hu, hY⟩)
        · rintro (rfl | hX | ⟨_, hY⟩)
          · exact Or.inr (Finset.mem_image_of_mem yVar (Finset.mem_univ i))
          · exact Or.inl hX
          · exact Or.inr hY
      have hnot_mem : yVar i ∉ Pset i := by
        intro h
        rcases Finset.mem_union.mp h with hX | hY
        · exact Finset.disjoint_left.mp (hdisjXY i) hX
            (Finset.mem_image_of_mem yVar (Finset.mem_univ i))
        · exact (Finset.mem_erase.mp hY).1 rfl
      have hmN : mono ℝ (Nset i) z = bitVal ℝ (z (yVar i)) * mono ℝ (Pset i) z := by
        rw [hN_eq]; unfold mono; exact Finset.prod_insert hnot_mem
      rw [hmN, mono_eq_ite]
      have hP_iff : (∀ u ∈ Pset i, z u = true) ↔
          (∀ j : Fin k, j ≠ i → z (yVar j) = true) ∧
          (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z (xVar s) = true) := by
        constructor
        · intro hall
          refine ⟨fun j hji => hall (yVar j) (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun h => hji (Fin.ext (by
              have := congrArg Fin.val h; dsimp [yVar] at this; omega)),
              Finset.mem_image_of_mem yVar (Finset.mem_univ j)⟩)),
            fun s hs => hall (xVar s) (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt, hs⟩))⟩
        · rintro ⟨hY, hX⟩ u hu
          rcases Finset.mem_union.mp hu with huX | huY
          · obtain ⟨hlt, hbit⟩ := (Finset.mem_filter.mp huX).2
            exact hX ⟨u.val, hlt⟩ hbit
          · obtain ⟨hne, hmemY⟩ := Finset.mem_erase.mp huY
            rcases Finset.mem_image.mp hmemY with ⟨j, _, rfl⟩
            exact hY j fun h => hne (h ▸ rfl)
      cases hyi : z (yVar i)
      · simp only [bitVal_false, zero_mul, sub_zero, true_and]
        by_cases hP : ∀ u ∈ Pset i, z u = true
        · rw [ite_eq_left hP, ite_eq_left (hP_iff.mp hP)]
        · rw [ite_eq_right hP, ite_eq_right (fun h => hP (hP_iff.mpr h))]
      · simp [bitVal_true]
    simp_rw [hterm]
    by_cases hex : ∃ i : Fin k,
        z (yVar i) = false ∧ (∀ j : Fin k, j ≠ i → z (yVar j) = true) ∧
        (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z (xVar s) = true)
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq : ∀ i : Fin k, i ≠ i₀ → ¬ (z (yVar i) = false ∧
          (∀ j : Fin k, j ≠ i → z (yVar j) = true) ∧
          (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z (xVar s) = true)) := by
        intro i hne h
        have h1 := hi₀.2.1 i hne
        rw [h.1] at h1; cases h1
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left hi₀]
        have ht : redundantIndexFn k z = true := decide_eq_true ⟨i₀, hi₀⟩
        simp [fR, ht, bitVal]
      · intro i _ hne; simp [huniq i hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have hsum0 : ∑ i : Fin k,
          (if z (yVar i) = false ∧ (∀ j : Fin k, j ≠ i → z (yVar j) = true) ∧
            (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z (xVar s) = true)
          then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hnot : ¬ (z (yVar i) = false ∧ (∀ j : Fin k, j ≠ i → z (yVar j) = true) ∧
            (∀ s : Fin (2 ^ k), Nat.testBit s.val i.val = true → z (xVar s) = true)) :=
            fun h => hex ⟨i, h⟩
          simp [hnot]
      rw [hsum0]
      have hf : redundantIndexFn k z = false := decide_eq_false hex
      simp [fR, hf, bitVal]
  have hcoeff : mlCoeff fR = c := (mlCoeff_unique hrep).symm
  have hspar : spar fR = 2 * k := by
    have hdisjImg : Disjoint (Finset.univ.image Pset) (Finset.univ.image Nset) := by
      rw [Finset.disjoint_left]
      intro S hP hN
      rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hN with ⟨j, _, hEq⟩
      exact hPN_ne i j hEq.symm
    have hsupp : mlSupport fR = Finset.univ.image Pset ∪ Finset.univ.image Nset := by
      ext S
      simp only [mem_mlSupport, hcoeff, Finset.mem_union, c]
      by_cases hP : S ∈ Finset.univ.image Pset
      · simp [hP]
      · by_cases hN : S ∈ Finset.univ.image Nset
        · simp [hP, hN]
        · simp [hP, hN]
    rw [spar, hsupp, Finset.card_union_of_disjoint hdisjImg,
      Finset.card_image_of_injective _ hP_inj, Finset.card_image_of_injective _ hN_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hhsc : hsc fR ≤ 2 := by
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_le_iff]
    let B : Finset (Fin k) := Finset.univ.filter fun i => z (yVar i) = false
    by_cases hBcard : B.card ≤ 1
    · by_cases hB0 : B = ∅
      · refine ⟨∅, fun w hw => ?_, by simp⟩
        exfalso
        have hne := ((mem_sensBlocks fR z w).mp hw).2
        have hallY : ∀ i : Fin k, z (yVar i) = true := fun i => by
          by_contra hnot
          have hmem : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnot⟩
          rw [hB0] at hmem; cases hmem
        have hf0 : redundantIndexFn k z = false :=
          decide_eq_false fun ⟨i, hi, _, _⟩ => by rw [hallY i] at hi; cases hi
        have hfw : redundantIndexFn k (assignOr z (setToAssign w)) = false :=
          decide_eq_false fun ⟨i, hi, _, _⟩ => by
            change assignOr z (setToAssign w) (yVar i) = false at hi
            simp [assignOr, hallY i] at hi
        simp [fR, hf0, hfw] at hne
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
        have hi₀f : z (yVar i₀) = false := (Finset.mem_filter.mp hi₀).2
        have hallY_other : ∀ j : Fin k, j ≠ i₀ → z (yVar j) = true := by
          intro j hji
          by_contra hnot
          have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnot⟩
          have h2 : 2 ≤ B.card := by
            have hsub : ({i₀, j} : Finset (Fin k)) ⊆ B := by
              intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hi₀
              · rw [Finset.mem_singleton.mp ht']; exact hjB
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hji.symm] at hc; exact hc
          omega
        by_cases hallX : ∀ s : Fin (2 ^ k), Nat.testBit s.val i₀.val = true → z (xVar s) = true
        · refine ⟨{yVar i₀}, fun w hw => ?_, by simp⟩
          have hne := ((mem_sensBlocks fR z w).mp hw).2
          have hfz : redundantIndexFn k z = true :=
            decide_eq_true ⟨i₀, hi₀f, hallY_other, hallX⟩
          by_contra hnot
          have hy_not : yVar i₀ ∉ w := fun hmem =>
            hnot ⟨yVar i₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hmem⟩⟩
          have hfw : redundantIndexFn k (assignOr z (setToAssign w)) = true :=
            decide_eq_true ⟨i₀, by
              change assignOr z (setToAssign w) (yVar i₀) = false
              simp [assignOr, setToAssign, hi₀f, hy_not],
              fun j hji => by
                change assignOr z (setToAssign w) (yVar j) = true
                simp [assignOr, hallY_other j hji],
              fun s hs => by
                change assignOr z (setToAssign w) (xVar s) = true
                simp [assignOr, hallX s hs]⟩
          simp [fR, hfz, hfw] at hne
        · push Not at hallX
          obtain ⟨s₀, hs₀_bit, hs₀_not⟩ := hallX
          have hs₀f : z (xVar s₀) = false := Bool.eq_false_iff.mpr hs₀_not
          refine ⟨{xVar s₀}, fun w hw => ?_, by simp⟩
          have hne := ((mem_sensBlocks fR z w).mp hw).2
          have hfz : redundantIndexFn k z = false :=
            decide_eq_false fun ⟨i, hif, _, hX⟩ => by
              have hi_eq : i = i₀ := by
                by_contra hne_i
                have := hallY_other i hne_i
                rw [hif] at this; cases this
              subst hi_eq
              exact hs₀_not (hX s₀ hs₀_bit)
          have hfw : redundantIndexFn k (assignOr z (setToAssign w)) = true := by
            cases h : redundantIndexFn k (assignOr z (setToAssign w))
            · exfalso; simp [fR, h, hfz] at hne
            · rfl
          obtain ⟨i, hif, _, hX⟩ := of_decide_eq_true hfw
          have hi_eq : i = i₀ := by
            by_contra hne_i
            have := hallY_other i hne_i
            change assignOr z (setToAssign w) (yVar i) = false at hif
            simp [assignOr, this] at hif
          subst hi_eq
          have hx1 := hX s₀ hs₀_bit
          have hxmem : xVar s₀ ∈ w := by
            change assignOr z (setToAssign w) (xVar s₀) = true at hx1
            simpa [assignOr, setToAssign, hs₀f] using hx1
          exact ⟨xVar s₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hxmem⟩⟩
    · have hB2 : 2 ≤ B.card := by omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
      have hi₁f : z (yVar i₁) = false := (Finset.mem_filter.mp hi₁).2
      have hi₂f : z (yVar i₂) = false := (Finset.mem_filter.mp hi₂).2
      refine ⟨{yVar i₁, yVar i₂}, fun w hw => ?_,
        (Finset.card_insert_le _ _).trans (by simp)⟩
      have hne := ((mem_sensBlocks fR z w).mp hw).2
      have hfz : redundantIndexFn k z = false :=
        decide_eq_false fun ⟨i, _, hallO, _⟩ => by
          by_cases h1 : i = i₁
          · subst h1; have := hallO i₂ hne12.symm; rw [hi₂f] at this; cases this
          · have := hallO i₁ (Ne.symm h1); rw [hi₁f] at this; cases this
      have hfw : redundantIndexFn k (assignOr z (setToAssign w)) = true := by
        cases h : redundantIndexFn k (assignOr z (setToAssign w))
        · exfalso; simp [fR, h, hfz] at hne
        · rfl
      obtain ⟨i, _, hallO, _⟩ := of_decide_eq_true hfw
      by_cases h1 : i = i₁
      · subst h1
        have ht := hallO i₂ hne12.symm
        have hmem : yVar i₂ ∈ w := by
          change assignOr z (setToAssign w) (yVar i₂) = true at ht
          simpa [assignOr, setToAssign, hi₂f] using ht
        exact ⟨yVar i₂, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hmem⟩⟩
      · have ht := hallO i₁ (Ne.symm h1)
        have hmem : yVar i₁ ∈ w := by
          change assignOr z (setToAssign w) (yVar i₁) = true at ht
          simpa [assignOr, setToAssign, hi₁f] using ht
        exact ⟨yVar i₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hmem⟩⟩
  exact ⟨hspar, hhsc⟩

end Examples218And219

end PNP.KLMY21SparsityMBSAndNonBoolExtensions
