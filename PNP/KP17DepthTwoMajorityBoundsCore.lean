/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17MajorityFormulaPrelimsCore
import PNP.KP17HypergeometricBoundsCore

/-!
# KP17 Depth-2 Majority Formulas: Correlated and Randomized Bounds

This module formalizes **Section 3** (`Theorems 6–7`) and **Section 4** (`Lemma 8`, `Theorem 9`)
of Alexander S. Kulikov and Vladimir V. Podolskii, *"Computing Majority by Constant Depth Majority
Circuits with Low Fan-in Gates"* (*34th STACS*, 2017, LIPIcs Vol. 66, pp. 49:1–49:14,
`doi:10.4230/LIPIcs.STACS.2017.49`; full proofs in ECCC `TR16-158`; *TOCS* 2019,
`doi:10.1007/s00224-018-9900-3`):

1. **Deterministic Correlated Depth-2 Circuits (`Theorem 6`, `Theorem 7`):**
   - `theorem6_majDepth2_corr_ub`: For every `0 < ε`, there exists `C > 0` such that for all `1 ≤ n`,
     there exists a `MajDepth2 n k` circuit with `k ≤ C * √n` erring on at most an `ε`-fraction
     of `{0, 1}^n`, discharging the hypergeometric median bias inline via an involution +
     `hypergeom_half_window_ge` + multiplicative Chernoff (`ik10_chernoff_kl_lower`).
   - `theorem7_majDepth2_corr_lb` & `theorem7_majDepth2_corr_lb_pos`: For `0 < ε ≤ 1 / 3`, matching
     `k ≥ Ω_ε(√n)` lower bound using two-sided Hoeffding and the repaired `(1 / 2) * (1 - ε / 10)^2`
     pairing bound (`[KP17-E4]`).
2. **Randomized Equivalence & `O(n^{2/3} log^{1/2} n)` Construction (`Lemma 8`, `Theorem 9`):**
   - `lemma8_rand_to_det_min_max`, `lemma8_det_sep_to_rand`, `lemma8_det_to_rand_odd`: Exact
     equivalence between worst-case randomized `MajDepth2` error and minterm/maxterm error fraction.
   - `blockMajDepth2` & `theorem9_majDepth2_rand_ub`: Blockwise sorted threshold-window circuit over
     `[q - h + 1 .. q + h]` (`[KP17-E5]`) achieving `1 / n^d` per-input error for any `d` with
     fan-in `O_d(n^{2/3} log^{1/2} n)` via coordinate-permutation hypergeometric Hoeffding (`[KP17-E6]`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17DepthTwoMajorityBoundsCore

open PNP.IK10MomentMethodChernoffCore
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore

section ProbAndCombHelpers

/-- Every probability distribution attains at least one point value at most its expectation. -/
theorem exists_le_expect {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (f : Ω → ℝ) :
    ∃ ω : Ω, f ω ≤ expect D f := by
  by_contra hall
  push Not at hall
  have hsum : ∑ ω : Ω, D.p ω = 1 := D.sum_one
  have hpos_ex : ∃ ω : Ω, 0 < D.p ω := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ ω : Ω, D.p ω ≤ 0 := Finset.sum_nonpos fun ω _ => hnone ω
    linarith only [hsum, hz]
  obtain ⟨ω₀, hω₀⟩ := hpos_ex
  have hlt : expect D (fun _ => expect D f) < expect D f := by
    unfold expect
    refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hall ω).le (D.nonneg ω))
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
  rw [expect_const] at hlt
  linarith only [hlt]

/-- Exact formula for `probEvent (unifAssignDist n) P` as filtered cardinality divided by `2^n`. -/
theorem probEvent_unifAssign_eq_card_div {n : Nat} (P : Assign n → Prop) [DecidablePred P] :
    probEvent (unifAssignDist n) P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  unfold probEvent unifAssignDist unifProbDist
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

/-- Upper bound on the number of `Assign n` inputs whose Hamming weight lies within distance `L`
of `n / 2`. -/
theorem card_filter_hammingWeight_close_le (n : Nat) {L : ℝ} (hL : 0 ≤ L) :
    ((Finset.univ.filter fun A : Assign n =>
        |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ L).card : ℝ) ≤
      (2 * L + 1) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
  let W : Finset Nat :=
    (Finset.range (n + 1)).filter fun w => |(w : ℝ) - (n : ℝ) / 2| ≤ L
  have hpart :
      (Finset.univ.filter fun A : Assign n =>
          |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ L).card =
        ∑ w ∈ W, (Finset.univ.filter fun A : Assign n => hammingWeight A = w).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun A : Assign n => hammingWeight A)
      (s := Finset.univ.filter fun A : Assign n => |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ L)
      (t := W)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      dsimp only [W] at hw
      congr 1; ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hw.2, h⟩⟩
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le A)),
        (Finset.mem_filter.mp hA).2⟩
  have hW_card : (W.card : ℝ) ≤ 2 * L + 1 := by
    by_cases hne : W.Nonempty
    · let wmin : Nat := W.min' hne
      have hwmin : wmin ∈ W := Finset.min'_mem W hne
      have hsub : W ⊆ Finset.Icc wmin (wmin + Nat.floor (2 * L)) := by
        intro w hw
        have h1 : wmin ≤ w := Finset.min'_le W w hw
        dsimp only [W] at hwmin hw
        have hw1 := abs_le.mp (Finset.mem_filter.mp hwmin).2
        have hw2 := abs_le.mp (Finset.mem_filter.mp hw).2
        have hdiff : (w : ℝ) - (wmin : ℝ) ≤ 2 * L := by linarith only [hw1.1, hw2.2]
        have hdiff_nat : w - wmin ≤ Nat.floor (2 * L) := by
          refine Nat.le_floor ?_
          rw [Nat.cast_sub h1]
          exact hdiff
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      have hcard_nat : W.card ≤ Nat.floor (2 * L) + 1 := by
        calc W.card ≤ (Finset.Icc wmin (wmin + Nat.floor (2 * L))).card := Finset.card_le_card hsub
          _ = Nat.floor (2 * L) + 1 := by rw [Nat.card_Icc]; omega
      have hfl := Nat.floor_le (by linarith only [hL] : 0 ≤ 2 * L)
      have hcr : (W.card : ℝ) ≤ (Nat.floor (2 * L) : ℝ) + 1 := by exact_mod_cast hcard_nat
      linarith only [hcr, hfl]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      linarith only [hL]
  have hfiber_le : ∀ w ∈ W,
      ((Finset.univ.filter fun A : Assign n => hammingWeight A = w).card : ℝ) ≤
        (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) := by
    intro w _
    rw [card_filter_hammingWeight]
    exact le_trans (by exact_mod_cast Nat.choose_le_middle w n) (lemma2_central_binom_le n)
  calc ((Finset.univ.filter fun A : Assign n =>
          |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ L).card : ℝ)
      = ∑ w ∈ W, ((Finset.univ.filter fun A : Assign n => hammingWeight A = w).card : ℝ) := by
          rw [hpart, Nat.cast_sum]
    _ ≤ ∑ _w ∈ W, ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := Finset.sum_le_sum hfiber_le
    _ = (W.card : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * L + 1) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hW_card (by positivity)

/-- Uniform hypercube probability that `|hammingWeight A - n / 2| ≤ α * √n` for `1 ≤ n`. -/
theorem probEvent_middle_layers_le {n : Nat} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    probEvent (unifAssignDist n)
        (fun A => |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)) ≤
      2 * α + 1 / Real.sqrt (n : ℝ) := by
  rw [probEvent_unifAssign_eq_card_div]
  have hcard := card_filter_hammingWeight_close_le n (by positivity : 0 ≤ α * Real.sqrt (n : ℝ))
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  calc ((Finset.univ.filter fun A : Assign n =>
          |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)).card : ℝ) / (2 : ℝ) ^ n
      ≤ ((2 * (α * Real.sqrt (n : ℝ)) + 1) * ((2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1))) /
          (2 : ℝ) ^ n := div_le_div_of_nonneg_right hcard h2n_pos.le
    _ = (2 * (α * Real.sqrt (n : ℝ)) + 1) / Real.sqrt ((n : ℝ) + 1) := by
          field_simp [h2n_pos.ne']
    _ ≤ (2 * (α * Real.sqrt (n : ℝ)) + 1) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le
    _ = 2 * α + 1 / Real.sqrt (n : ℝ) := by
          field_simp [hsq_pos.ne']

/-- Lower bound on `klDiv (δ / 2) δ` (`δ / 8 ≤ klDiv (δ / 2) δ`) for all `0 < δ < 1`. -/
theorem klDiv_half_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / 8 ≤ klDiv (δ / 2) δ := by
  have h1d : 0 < 1 - δ := by linarith only [hδ1]
  have h1d2 : 0 < 1 - δ / 2 := by linarith only [hδ1]
  have hu_pos : 0 < (1 - δ) / (1 - δ / 2) := div_pos h1d h1d2
  have hlog_u := Real.log_le_sub_one_of_pos hu_pos
  have hlog_ratio : (δ / 2) / (1 - δ / 2) ≤ Real.log ((1 - δ / 2) / (1 - δ)) := by
    have hinv : Real.log ((1 - δ / 2) / (1 - δ)) = -Real.log ((1 - δ) / (1 - δ / 2)) := by
      rw [Real.log_div h1d2.ne' h1d.ne', Real.log_div h1d.ne' h1d2.ne']; ring
    have hdiff : 1 - (1 - δ) / (1 - δ / 2) = (δ / 2) / (1 - δ / 2) := by
      have h2d : 2 - δ ≠ 0 := by linarith only [hδ1]
      field_simp [h1d2.ne', h2d]; ring
    rw [hinv, ← hdiff]
    linarith only [hlog_u]
  have hterm2 : δ / 2 ≤ (1 - δ / 2) * Real.log ((1 - δ / 2) / (1 - δ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio h1d2.le
    rw [mul_div_cancel₀ _ h1d2.ne'] at hmul
    exact hmul
  have hlog2 : Real.log 2 < 3 / 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h34 : (2 : ℝ) < Real.exp (3 / 4) := by
      have h4 : (2 : ℝ) ^ 4 < (Real.exp (3 / 4)) ^ 4 := by
        have hid : (Real.exp (3 / 4)) ^ 4 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        have h21 : (2.52 : ℝ) < Real.exp 1 := by
          have h56 : Real.exp (1 : ℝ) = Real.exp (1 / 6) ^ 6 := by
            rw [← Real.exp_nat_mul]; norm_num
          have ha := Real.add_one_le_exp (1 / 6 : ℝ)
          calc (2.52 : ℝ) < (1 + (1 / 6 : ℝ)) ^ 6 := by norm_num
            _ ≤ Real.exp (1 / 6) ^ 6 := by
                exact pow_le_pow_left₀ (by norm_num) (by linarith only [ha]) 6
            _ = Real.exp 1 := by rw [← h56]
        rw [hid]
        have h252 : (16 : ℝ) < (2.52 : ℝ) ^ 3 := by norm_num
        have hp3 : (2.52 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) h21.le 3
        linarith only [h252, hp3]
      by_contra hle
      push Not at hle
      have h4' : (Real.exp (3 / 4)) ^ 4 ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 4
      linarith only [h4, h4']
    exact h34
  have hterm1 : -(δ / 2) * Real.log 2 = (δ / 2) * Real.log ((δ / 2) / δ) := by
    rw [show (δ / 2) / δ = (2 : ℝ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]; ring
  unfold klDiv
  rw [← hterm1]
  have h1l : (δ / 2) * (1 - Real.log 2) ≥ δ / 8 := by nlinarith only [hlog2, hδ0]
  linarith only [hterm2, h1l]

/-- Upper-monotone relaxation of `HasAllSubsetProdBound`: if `0 ≤ δ₁ ≤ δ₂`, then
`HasAllSubsetProdBound D X δ₁` implies `HasAllSubsetProdBound D X δ₂`. -/
theorem hasAllSubsetProdBound_mono {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂)
    (h : HasAllSubsetProdBound D X δ₁) : HasAllSubsetProdBound D X δ₂ := by
  intro S
  exact le_trans (h S) (pow_le_pow_left₀ h0 hle S.card)

/-- Exact equality between permutation-based block Hamming weight probability and hypergeometric
subset-intersection probability. -/
theorem probEvent_perm_weightOn_eq_hypergeom {n : Nat} (S₀ : Finset (Fin n)) (A : Assign n)
    (P : Nat → Prop) [DecidablePred P] :
    probEvent (unifProbDist (Equiv.Perm (Fin n))) (fun σ => P (weightOn S₀ (fun i => A (σ i)))) =
      probEvent (subsetCardDist (show S₀.card ≤ n from by
          simpa using Finset.card_le_univ S₀))
        (fun T => P (T.1 ∩ (Finset.univ.filter fun i : Fin n => A i = true)).card) := by
  let s : Nat := S₀.card
  have hsn : s ≤ n := by simpa [s] using Finset.card_le_univ S₀
  let pref : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < s
  have hpref_card : pref.card = s := by
    have hbij : pref = (Finset.univ : Finset (Fin s)).image
        fun j : Fin s => ⟨j.val, lt_of_lt_of_le j.isLt hsn⟩ := by
      ext x
      simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    have hinj : Function.Injective (fun j : Fin s => (⟨j.val, lt_of_lt_of_le j.isLt hsn⟩ : Fin n)) :=
      fun a b h => Fin.ext (congrArg (Fin.val (n := n)) h)
    rw [hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  have e_on : pref ≃ S₀ := Fintype.equivOfCardEq (by simp [hpref_card, s])
  have e_off : (Finset.univ \ pref : Finset (Fin n)) ≃ (Finset.univ \ S₀ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin, hpref_card, s])
  let τ₀ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ pref then (e_on ⟨i, hi⟩).1
        else (e_off ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
      invFun := fun y => if hy : y ∈ S₀ then (e_on.symm ⟨y, hy⟩).1
        else (e_off.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ pref
        · have hy : (e_on ⟨i, hi⟩).1 ∈ S₀ := (e_on ⟨i, hi⟩).2
          simp only [hi, ↓reduceDIte, hy, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hy : (e_off ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ S₀ :=
            (Finset.mem_sdiff.mp (e_off ⟨i, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ i, hi⟩⟩).2).2
          simp only [hi, ↓reduceDIte, hy, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ S₀
        · have hi : (e_on.symm ⟨y, hy⟩).1 ∈ pref := (e_on.symm ⟨y, hy⟩).2
          simp only [hy, ↓reduceDIte, hi, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hi : (e_off.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ pref :=
            (Finset.mem_sdiff.mp (e_off.symm ⟨y, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ y, hy⟩⟩).2).2
          simp only [hy, ↓reduceDIte, hi, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hS₀_img : pref.image τ₀ = S₀ := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      change (if hi' : i ∈ pref then (e_on ⟨i, hi'⟩).1
        else (e_off ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi'⟩⟩).1) ∈ S₀
      simp only [hi, ↓reduceDIte]
      exact (e_on ⟨i, hi⟩).2
    · intro hy
      refine ⟨(e_on.symm ⟨y, hy⟩).1, (e_on.symm ⟨y, hy⟩).2, ?_⟩
      change (if hi' : (e_on.symm ⟨y, hy⟩).1 ∈ pref then (e_on ⟨_, hi'⟩).1
        else (e_off ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩⟩).1) = y
      simp only [(e_on.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  let A_set : Finset (Fin n) := Finset.univ.filter fun i : Fin n => A i = true
  have hwt_eq : ∀ σ : Equiv.Perm (Fin n),
      weightOn S₀ (fun i => A (σ i)) =
        ((permPrefixSubset hsn (σ * τ₀)).1 ∩ A_set).card := by
    intro σ
    unfold weightOn
    have himg : (permPrefixSubset hsn (σ * τ₀)).1 = S₀.image σ := by
      ext y
      simp only [permPrefixSubset, Finset.mem_image, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, ← hS₀_img]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨τ₀ ⟨j.val, lt_of_lt_of_le j.isLt hsn⟩,
          ⟨⟨j.val, lt_of_lt_of_le j.isLt hsn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩,
          rfl⟩
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        have hws : w.val < s := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w.val, hws⟩, rfl⟩
    rw [himg]
    refine Finset.card_bij (fun x _ => σ x) ?_ (fun a _ b _ h => σ.injective h) ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.2⟩⟩
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_image.mp hy1 with ⟨x, hxS, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp hy2).2⟩, rfl⟩
  have hshift :
      probEvent (unifProbDist (Equiv.Perm (Fin n)))
          (fun σ => P (weightOn S₀ (fun i => A (σ i)))) =
        probEvent (unifProbDist (Equiv.Perm (Fin n)))
          (fun σ => P ((permPrefixSubset hsn σ).1 ∩ A_set).card) := by
    unfold probEvent unifProbDist
    refine Fintype.sum_equiv (Equiv.mulRight τ₀) _ _ fun σ => ?_
    have hp_eq : P (weightOn S₀ fun i => A (σ i)) ↔
        P ((permPrefixSubset hsn ((Equiv.mulRight τ₀) σ)).1 ∩ A_set).card := by
      change P (weightOn S₀ fun i => A (σ i)) ↔
        P ((permPrefixSubset hsn (σ * τ₀)).1 ∩ A_set).card
      rw [hwt_eq σ]
    simp only [hp_eq]
  rw [hshift]
  exact probEvent_perm_eq_sub hsn (fun T => P (T.1 ∩ A_set).card)

/-- Bridge relating `hitCount` on `permPrefixSubset` indicators and `(permPrefixSubset.1 ∩ A_set).card`. -/
theorem hitCount_perm_eq_inter_card {n s : Nat} (hsn : s ≤ n) (A_set : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    hitCount (fun (i : Fin s) (σ : Equiv.Perm (Fin n)) =>
        decide (σ ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩ ∈ A_set)) σ =
      ((permPrefixSubset hsn σ).1 ∩ A_set).card := by
  unfold hitCount
  refine Finset.card_bij (fun i _ => σ ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩) ?_ ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [decide_eq_true_eq] at hi'
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi'⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (Fin.val (n := n)) (σ.injective hab))
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
    rcases Finset.mem_image.mp hy1 with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hy2]⟩, rfl⟩

/-- Two-sided Hoeffding bound for the weight on a fixed block `S₀` under a random permutation of `A`. -/
theorem probEvent_perm_weightOn_two_sided {n : Nat} (hn : 1 ≤ n) (S₀ : Finset (Fin n))
    (A : Assign n) {η : ℝ} (hη0 : 0 ≤ η)
    (hlo : η ≤ (hammingWeight A : ℝ) / (n : ℝ))
    (hhi : (hammingWeight A : ℝ) / (n : ℝ) + η ≤ 1) :
    probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => η * (S₀.card : ℝ) ≤
          |(weightOn S₀ (fun i => A (σ i)) : ℝ) -
            ((hammingWeight A : ℝ) / (n : ℝ)) * (S₀.card : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (S₀.card : ℝ)) := by
  let A_set : Finset (Fin n) := Finset.univ.filter fun i : Fin n => A i = true
  have hA_card : A_set.card = hammingWeight A := rfl
  have hsn : S₀.card ≤ n := by simpa using Finset.card_le_univ S₀
  rw [probEvent_perm_weightOn_eq_hypergeom S₀ A
    (fun w => η * (S₀.card : ℝ) ≤ |(w : ℝ) - ((hammingWeight A : ℝ) / (n : ℝ)) * (S₀.card : ℝ)|)]
  rw [← probEvent_perm_eq_sub hsn]
  have hbd := lemma1_hypergeom_two_sided hn hsn A_set hη0 (by rwa [hA_card]) (by rwa [hA_card])
  refine le_trans (le_of_eq ?_) hbd
  congr 1; funext σ
  rw [show (Finset.univ.filter fun i : Fin n => A i = true) = A_set from rfl]
  simp only [← hitCount_perm_eq_inter_card hsn A_set σ, hA_card]

/-- Symmetry of hypergeometric point-mass probability:
`hypergeomProb m a b l = hypergeomProb m b a l` whenever `a ≤ m` and `b ≤ m`. -/
theorem hypergeomProb_comm {m a b l : Nat} (ham : a ≤ m) (hbm : b ≤ m) :
    hypergeomProb m a b l = hypergeomProb m b a l := by
  unfold hypergeomProb
  by_cases hla : l ≤ a
  · by_cases hlb : l ≤ b
    · simp only [hla, hlb, ↓reduceIte]
      by_cases hba : b - l ≤ m - a
      · have hab : a - l ≤ m - b := by omega
        have hch_a_pos : (0 : ℝ) < (Nat.choose m a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ham)
        have hch_b_pos : (0 : ℝ) < (Nat.choose m b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbm)
        rw [div_eq_div_iff hch_b_pos.ne' hch_a_pos.ne']
        have hfac_pos : 0 < Nat.factorial l * Nat.factorial (a - l) * Nat.factorial (b - l) *
            Nat.factorial (m - a - (b - l)) := by positivity
        have hnat : (Nat.choose a l * Nat.choose (m - a) (b - l)) * Nat.choose m a =
            (Nat.choose b l * Nat.choose (m - b) (a - l)) * Nat.choose m b := by
          refine Nat.mul_right_cancel hfac_pos ?_
          have hm1 : m - a - (b - l) = m - b - (a - l) := by omega
          have hA : Nat.choose a l * Nat.factorial l * Nat.factorial (a - l) = Nat.factorial a :=
            Nat.choose_mul_factorial_mul_factorial hla
          have hMA : Nat.choose (m - a) (b - l) * Nat.factorial (b - l) *
              Nat.factorial (m - a - (b - l)) = Nat.factorial (m - a) :=
            Nat.choose_mul_factorial_mul_factorial hba
          have hB : Nat.choose b l * Nat.factorial l * Nat.factorial (b - l) = Nat.factorial b :=
            Nat.choose_mul_factorial_mul_factorial hlb
          have hMB : Nat.choose (m - b) (a - l) * Nat.factorial (a - l) *
              Nat.factorial (m - a - (b - l)) = Nat.factorial (m - b) := by
            rw [hm1]; exact Nat.choose_mul_factorial_mul_factorial hab
          calc (Nat.choose a l * Nat.choose (m - a) (b - l)) * Nat.choose m a *
                (Nat.factorial l * Nat.factorial (a - l) * Nat.factorial (b - l) *
                  Nat.factorial (m - a - (b - l)))
              = (Nat.choose a l * Nat.factorial l * Nat.factorial (a - l)) *
                  (Nat.choose (m - a) (b - l) * Nat.factorial (b - l) *
                    Nat.factorial (m - a - (b - l))) * Nat.choose m a := by ring
            _ = Nat.factorial a * Nat.factorial (m - a) * Nat.choose m a := by rw [hA, hMA]
            _ = Nat.factorial m := by
                rw [Nat.mul_comm _ (Nat.choose m a), ← Nat.mul_assoc,
                  Nat.choose_mul_factorial_mul_factorial ham]
            _ = Nat.factorial b * Nat.factorial (m - b) * Nat.choose m b := by
                rw [Nat.mul_comm _ (Nat.choose m b), ← Nat.mul_assoc,
                  Nat.choose_mul_factorial_mul_factorial hbm]
            _ = (Nat.choose b l * Nat.factorial l * Nat.factorial (b - l)) *
                  (Nat.choose (m - b) (a - l) * Nat.factorial (a - l) *
                    Nat.factorial (m - a - (b - l))) * Nat.choose m b := by rw [hB, hMB]
            _ = (Nat.choose b l * Nat.choose (m - b) (a - l)) * Nat.choose m b *
                  (Nat.factorial l * Nat.factorial (a - l) * Nat.factorial (b - l) *
                    Nat.factorial (m - a - (b - l))) := by ring
        exact_mod_cast hnat
      · have hab : m - b < a - l := by omega
        rw [Nat.choose_eq_zero_of_lt (by omega : m - a < b - l),
          Nat.choose_eq_zero_of_lt hab]
        simp
    · simp only [hla, hlb, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega : b < l)]
      simp
  · by_cases hlb : l ≤ b
    · simp only [hla, hlb, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega : a < l)]
      simp
    · simp [hla, hlb]

/-- Uniform subset-intersection probability equals hypergeometric distribution over `subsetCardDist`. -/
theorem probEvent_subset_inter_lower_chernoff {n k : Nat} (hn : 1 ≤ n) (hkn : k ≤ n)
    (B : Finset (Fin n)) (hB_pos : 1 ≤ B.card) (hB_lt : B.card < n) :
    let δ : ℝ := (B.card : ℝ) / (n : ℝ)
    probEvent (subsetCardDist hkn) (fun T => (T.1 ∩ B).card ≤ (δ / 2) * (k : ℝ)) ≤
      Real.exp (-(k : ℝ) * (δ / 8)) := by
  intro δ
  have hδ0 : 0 < δ := div_pos (Nat.cast_pos.mpr hB_pos) (Nat.cast_pos.mpr hn)
  have hδ1 : δ < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hB_lt)
  have hkl := klDiv_half_ge hδ0 hδ1
  have hcomp := perm_hypergeom_not_subsetProdBound hn hkn B
  have hl := ik10_chernoff_kl_lower (unifProbDist (Equiv.Perm (Fin n)))
    (fun (i : Fin k) (σ : Equiv.Perm (Fin n)) =>
      decide (σ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ ∈ B))
    (γ := δ / 2) (δ := δ) (by linarith only [hδ0]) (by linarith only [hδ0]) hδ1 hcomp
  rw [← probEvent_perm_eq_sub hkn]
  have heq : probEvent (unifProbDist (Equiv.Perm (Fin n)))
      (fun σ => ((permPrefixSubset hkn σ).1 ∩ B).card ≤ (δ / 2) * (k : ℝ)) =
      probEvent (unifProbDist (Equiv.Perm (Fin n)))
      (fun σ => (hitCount (fun (i : Fin k) (σ : Equiv.Perm (Fin n)) =>
        decide (σ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ ∈ B)) σ : ℝ) ≤ (δ / 2) * (k : ℝ)) := by
    congr 1; funext σ; simp only [hitCount_perm_eq_inter_card hkn B σ]
  rw [heq]
  refine le_trans hl (Real.exp_le_exp.mpr ?_)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith only [hkl, hk_nn]

/-- Upper Hoeffding bound for subset intersection `(T.1 ∩ B).card` with relaxed mean `δ₀`. -/
theorem probEvent_subset_inter_upper_hoeffding {n k : Nat} (hn : 1 ≤ n) (hkn : k ≤ n)
    (B : Finset (Fin n)) {δ₀ γ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀_ge : (B.card : ℝ) / (n : ℝ) ≤ δ₀)
    (hγ0 : δ₀ ≤ γ) (hγ1 : γ ≤ 1) :
    probEvent (subsetCardDist hkn) (fun T => γ * (k : ℝ) ≤ ((T.1 ∩ B).card : ℝ)) ≤
      Real.exp (-2 * (γ - δ₀) ^ 2 * (k : ℝ)) := by
  have hsub := hasAllSubsetProdBound_mono (by positivity) hδ₀_ge (perm_hypergeom_subsetProdBound hn hkn B)
  have hu := ik10_hoeffding_upper (unifProbDist (Equiv.Perm (Fin n)))
    (fun (i : Fin k) (σ : Equiv.Perm (Fin n)) =>
      decide (σ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ ∈ B))
    hδ₀0 hγ0 hγ1 hsub
  rw [← probEvent_perm_eq_sub hkn]
  have heq : probEvent (unifProbDist (Equiv.Perm (Fin n)))
      (fun σ => γ * (k : ℝ) ≤ (((permPrefixSubset hkn σ).1 ∩ B).card : ℝ)) =
      probEvent (unifProbDist (Equiv.Perm (Fin n)))
      (fun σ => γ * (k : ℝ) ≤ (hitCount (fun (i : Fin k) (σ : Equiv.Perm (Fin n)) =>
        decide (σ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ ∈ B)) σ : ℝ)) := by
    congr 1; funext σ; simp only [hitCount_perm_eq_inter_card hkn B σ]
  rw [heq]
  exact hu

end ProbAndCombHelpers

section Theorem6

/-- Exact 1-gate `MajDepth2 n n` computing `majN n` with `0` errors for `1 ≤ n`. -/
def exactSingleGateMaj2 (n : Nat) (hn : 1 ≤ n) : MajDepth2 n n where
  bottom := [PosThrGate.majOfSub (Finset.univ : Finset (Fin n))]
  top := PosThrGate.ofVars [⟨0, by simp⟩] 1
  bottom_len := by simpa using hn
  bottom_fanIn := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    unfold PosThrGate.majOfSub
    rw [PosThrGate.totalWeight_ofSubVars, Finset.card_univ, Fintype.card_fin]
  top_fanIn := by
    rw [PosThrGate.totalWeight_ofVars]
    simpa using hn

/-- Evaluation correctness of `exactSingleGateMaj2`: `(exactSingleGateMaj2 n hn).eval A = majN n A`. -/
theorem exactSingleGateMaj2_eval {n : Nat} (hn : 1 ≤ n) (A : Assign n) :
    (exactSingleGateMaj2 n hn).eval A = majN n A := by
  unfold exactSingleGateMaj2 MajDepth2.eval
  dsimp only
  have h0 : (([PosThrGate.majOfSub (Finset.univ : Finset (Fin n))] : List (PosThrGate n))[0]) =
      PosThrGate.majOfSub (Finset.univ : Finset (Fin n)) := rfl
  change PosThrGate.eval (PosThrGate.ofVars [⟨0, by simp⟩] 1)
    (fun j : Fin 1 => ([PosThrGate.majOfSub (Finset.univ : Finset (Fin n))] : List (PosThrGate n))[j.val].eval A) =
    majN n A
  have hzero : (fun j : Fin 1 =>
      ([PosThrGate.majOfSub (Finset.univ : Finset (Fin n))] : List (PosThrGate n))[j.val].eval A) =
      fun _ => (PosThrGate.majOfSub (Finset.univ : Finset (Fin n))).eval A := by
    funext j; fin_cases j; exact congrArg (fun g => PosThrGate.eval g A) h0
  rw [hzero, PosThrGate.eval_ofVars]
  have hmaj : majOn (Finset.univ : Finset (Fin n)) A = majN n A := by
    unfold majOn majN weightOn hammingWeight
    simp only [Finset.card_univ, Fintype.card_fin]
  simp only [List.countP_cons, List.countP_nil, PosThrGate.eval_majOfSub, hmaj]
  cases majN n A <;> simp

/-- Depth-2 majority circuit built from `k` subsets `S : Fin k → SubsetCard n k`. -/
def subsetTupleMaj2 {n k : Nat} (S : Fin k → SubsetCard n k) : MajDepth2 n k where
  bottom := (List.finRange k).map fun i => PosThrGate.majOfSub (S i).1
  top := PosThrGate.majOfList
    (List.finRange ((List.finRange k).map fun i => PosThrGate.majOfSub (S i).1).length)
  bottom_len := by simp [List.length_map, List.length_finRange]
  bottom_fanIn := by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩
    unfold PosThrGate.majOfSub
    rw [PosThrGate.totalWeight_ofSubVars, (S i).2]
  top_fanIn := by
    unfold PosThrGate.majOfList
    rw [PosThrGate.totalWeight_ofVars, List.length_finRange, List.length_map, List.length_finRange]

/-- Evaluation characterization for `subsetTupleMaj2`. -/
theorem subsetTupleMaj2_eval_iff {n k : Nat} (S : Fin k → SubsetCard n k) (A : Assign n) :
    (subsetTupleMaj2 S).eval A = true ↔
      k ≤ 2 * (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true).card := by
  unfold subsetTupleMaj2 MajDepth2.eval
  dsimp only
  rw [PosThrGate.eval_majOfList, decide_eq_true_eq]
  have hlen : ((List.finRange k).map fun i => PosThrGate.majOfSub (S i).1).length = k := by
    simp
  have hlen_fr : (List.finRange ((List.finRange k).map fun i =>
      PosThrGate.majOfSub (S i).1).length).length = k := by simp
  have hcnt :
      (List.finRange ((List.finRange k).map fun i => PosThrGate.majOfSub (S i).1).length).countP
          (fun j => ((List.finRange k).map fun i => PosThrGate.majOfSub (S i).1)[j].eval A) =
        (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true).card := by
    rw [List.countP_eq_length_filter]
    have hnodup :
        ((List.finRange ((List.finRange k).map fun i => PosThrGate.majOfSub (S i).1).length).filter
          fun j => ((List.finRange k).map fun i =>
            PosThrGate.majOfSub (S i).1)[j].eval A).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_
    · intro j hj
      rw [List.mem_toFinset, List.mem_filter] at hj
      have hj2 := hj.2
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange] at hj2
      rw [PosThrGate.eval_majOfSub] at hj2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩
    · intro a _ b _ h
      exact Fin.ext (congrArg (Fin.val (n := k)) h)
    · intro i hi
      have hi2 := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
      rw [PosThrGate.eval_majOfSub]
      exact hi2
  rw [hlen_fr, hcnt]

/-- Complementing an input assignment flips `subsetTupleMaj2` whenever `k` is odd. -/
theorem subsetTupleMaj2_eval_compAssign {n k : Nat} (hodd : k % 2 = 1)
    (S : Fin k → SubsetCard n k) (A : Assign n) :
    (subsetTupleMaj2 S).eval (compAssign A) = !((subsetTupleMaj2 S).eval A) := by
  obtain ⟨m, hkm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have heach : ∀ i : Fin k, majOn (S i).1 (compAssign A) = !(majOn (S i).1 A) := by
    intro i
    have hcard_i : (S i).1.card = k := (S i).2
    have hsum : weightOn (S i).1 (compAssign A) + weightOn (S i).1 A = (S i).1.card := by
      unfold weightOn compAssign
      have hdisj : Disjoint ((S i).1.filter fun x => A x = false)
          ((S i).1.filter fun x => A x = true) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        rw [h1] at h2; cases h2
      have hun : ((S i).1.filter fun x => A x = false) ∪
          ((S i).1.filter fun x => A x = true) = (S i).1 := by
        ext x; cases hAx : A x <;> simp [hAx]
      have hc : (S i).1.filter (fun x => A x = false) =
          (S i).1.filter (fun x => (!A x) = true) := by
        ext x; cases hAx : A x <;> simp [hAx]
      rw [← hc, ← Finset.card_union_of_disjoint hdisj, hun]
    unfold majOn
    rw [hcard_i] at hsum ⊢
    apply Bool.eq_iff_iff.mpr
    cases h : decide (k ≤ 2 * weightOn (S i).1 A) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, eq_self_iff_true, iff_true, iff_false] at h ⊢ <;>
      omega
  have hcomp :
      (Finset.univ.filter fun i : Fin k => majOn (S i).1 (compAssign A) = true).card +
        (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true).card = k := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin k => majOn (S i).1 (compAssign A) = true)
        (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter, heach] at hi1
      rw [Finset.mem_filter] at hi2
      rw [hi2.2] at hi1
      cases hi1.2
    have hun :
        (Finset.univ.filter fun i : Fin k => majOn (S i).1 (compAssign A) = true) ∪
          (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, heach]
      cases majOn (S i).1 A <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  apply Bool.eq_iff_iff.mpr
  rw [subsetTupleMaj2_eval_iff]
  cases h : (subsetTupleMaj2 S).eval A
  · simp only [Bool.not_false, eq_self_iff_true, iff_true]
    have hlt : ¬(k ≤ 2 * (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true).card) := by
      intro hl
      have ht := (subsetTupleMaj2_eval_iff S A).mpr hl
      rw [ht] at h; cases h
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, iff_false, not_le]
    have ht := (subsetTupleMaj2_eval_iff S A).mp h
    omega

/-- **Core Single-Subset Involution + Central Hypergeometric Window Bias Lemma (`[KP17-E7]`):**
Replaces KP17's external `[17, Cor 2.3]` median citation cleanly. Given a partition
`Fin n = S₁' ⊔ S₀' ⊔ B` with `|S₁'| = |S₀'| = m_half`, an assignment `A` true exactly on `S₁' ∪ B`,
and an odd subset size `k = 2 * r + 1 ≤ m_half`, conditioning on `2 * M + 1 ≤ |T ∩ B| ≤ r`
and counting symmetric pairs `(T, τ(T))` inside the `2 * M`-element central hypergeometric window
around `(k - |T ∩ B|) / 2` yields:
`Pr[majOn T.1 A = true] ≥ 1 / 2 + (M / (5 * √k)) * Pr[2 * M + 1 ≤ |T ∩ B| ≤ r]`. -/
theorem singleSubset_majOn_prob_ge {n r M : Nat} {S₁' S₀' B : Finset (Fin n)}
    (hd10 : Disjoint S₁' S₀') (hd1B : Disjoint S₁' B) (hd0B : Disjoint S₀' B)
    (huniv : S₁' ∪ S₀' ∪ B = Finset.univ)
    (hcard_eq : S₁'.card = S₀'.card)
    (hM1 : 1 ≤ M) (hk16_rem : 16 ≤ r + 1) (h2kr : 2 * (2 * r + 1) ≤ 2 * S₁'.card)
    (hM_win : (M : ℝ) ≤ Real.sqrt ((r + 1 : Nat) : ℝ) / 4) (_hMr : 2 * M + 1 ≤ r)
    (A : Assign n) (hA_supp : ∀ i : Fin n, A i = true ↔ i ∈ S₁' ∪ B) :
    let k : Nat := 2 * r + 1
    let hkn : k ≤ n := by
      have hu : (S₁' ∪ S₀' ∪ B).card = S₁'.card + S₀'.card + B.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hd10]
        exact Finset.disjoint_union_left.mpr ⟨hd1B, hd0B⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hu
      omega
    (1 / 2 : ℝ) + ((M : ℝ) / (5 * Real.sqrt (k : ℝ))) *
        probEvent (subsetCardDist hkn) (fun T => 2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r) ≤
      probEvent (subsetCardDist hkn) (fun T => majOn T.1 A = true) := by
  intro k hkn
  have hkn' : k ≤ n := hkn
  let e : S₁' ≃ S₀' := Fintype.equivOfCardEq (by simp [hcard_eq])
  let τ_fun : Fin n → Fin n := fun i =>
    if hi1 : i ∈ S₁' then (e ⟨i, hi1⟩).1
    else if hi0 : i ∈ S₀' then (e.symm ⟨i, hi0⟩).1
    else i
  have hτ_inv : Function.Involutive τ_fun := by
    intro i
    by_cases hi1 : i ∈ S₁'
    · have hy : (e ⟨i, hi1⟩).1 ∈ S₀' := (e ⟨i, hi1⟩).2
      have hny1 : (e ⟨i, hi1⟩).1 ∉ S₁' := Finset.disjoint_right.mp hd10 hy
      simp only [τ_fun, hi1, ↓reduceDIte, hny1, hy, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hi0 : i ∈ S₀'
      · have hy : (e.symm ⟨i, hi0⟩).1 ∈ S₁' := (e.symm ⟨i, hi0⟩).2
        simp only [τ_fun, hi1, hi0, ↓reduceDIte, hy, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [τ_fun, hi1, hi0, ↓reduceDIte]
  let τ : Equiv.Perm (Fin n) := hτ_inv.toPerm τ_fun
  have hτ_S₁' : ∀ i ∈ S₁', τ i ∈ S₀' := fun i hi => by
    change τ_fun i ∈ S₀'
    simp only [τ_fun, hi, ↓reduceDIte]; exact (e ⟨i, hi⟩).2
  have hτ_S₀' : ∀ i ∈ S₀', τ i ∈ S₁' := fun i hi => by
    change τ_fun i ∈ S₁'
    have hn1 : i ∉ S₁' := Finset.disjoint_right.mp hd10 hi
    simp only [τ_fun, hn1, hi, ↓reduceDIte]; exact (e.symm ⟨i, hi⟩).2
  have hτ_B : ∀ i ∈ B, τ i = i := fun i hi => by
    change τ_fun i = i
    have hn1 : i ∉ S₁' := Finset.disjoint_right.mp hd1B hi
    have hn0 : i ∉ S₀' := Finset.disjoint_right.mp hd0B hi
    simp only [τ_fun, hn1, hn0, ↓reduceDIte]
  have hτ_inv2 : ∀ i, τ (τ i) = i := hτ_inv
  let mapT : SubsetCard n k → SubsetCard n k := fun T =>
    ⟨T.1.image τ, by rw [Finset.card_image_of_injective T.1 τ.injective, T.2]⟩
  have hmapT_inv : Function.Involutive mapT := by
    intro T
    apply Subtype.ext
    ext y
    simp only [mapT, Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      rwa [hτ_inv2]
    · intro hy
      exact ⟨τ y, ⟨y, hy, rfl⟩, hτ_inv2 y⟩
  let eT : Equiv.Perm (SubsetCard n k) := hmapT_inv.toPerm mapT
  have heT_apply : ∀ T, eT T = mapT T := fun _ => rfl
  have hpart_T : ∀ T : SubsetCard n k,
      (T.1 ∩ S₁').card + (T.1 ∩ S₀').card + (T.1 ∩ B).card = k := by
    intro T
    have hdisj1 : Disjoint (T.1 ∩ S₁') (T.1 ∩ S₀') := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact Finset.disjoint_left.mp hd10 (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hdisj2 : Disjoint ((T.1 ∩ S₁') ∪ (T.1 ∩ S₀')) (T.1 ∩ B) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with hx1' | hx1'
      · exact Finset.disjoint_left.mp hd1B (Finset.mem_inter.mp hx1').2 (Finset.mem_inter.mp hx2).2
      · exact Finset.disjoint_left.mp hd0B (Finset.mem_inter.mp hx1').2 (Finset.mem_inter.mp hx2).2
    have hun : (T.1 ∩ S₁') ∪ (T.1 ∩ S₀') ∪ (T.1 ∩ B) = T.1 := by
      ext x
      have hxu : x ∈ S₁' ∪ S₀' ∪ B := by rw [huniv]; exact Finset.mem_univ x
      simp only [Finset.mem_union, Finset.mem_inter] at hxu ⊢
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases hxu with (h | h) | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hun, T.2]
  have hwt_T : ∀ T : SubsetCard n k,
      weightOn T.1 A = (T.1 ∩ S₁').card + (T.1 ∩ B).card := by
    intro T
    unfold weightOn
    have hdisj : Disjoint (T.1 ∩ S₁') (T.1 ∩ B) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact Finset.disjoint_left.mp hd1B (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have heq : (T.1.filter fun i => A i = true) = (T.1 ∩ S₁') ∪ (T.1 ∩ B) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hA_supp, Finset.mem_union]
      tauto
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hmap_S₁' : ∀ T : SubsetCard n k, ((mapT T).1 ∩ S₁').card = (T.1 ∩ S₀').card := by
    intro T
    refine Finset.card_bij (fun y _ => τ y) ?_ (fun a _ b _ h => τ.injective h) ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_image.mp hy1 with ⟨z, hzT, rfl⟩
      rw [hτ_inv2]
      refine Finset.mem_inter.mpr ⟨hzT, ?_⟩
      by_cases hz1 : z ∈ S₁'
      · exact False.elim (Finset.disjoint_left.mp hd10 hy2 (hτ_S₁' z hz1))
      · by_cases hz0 : z ∈ S₀'
        · exact hz0
        · have hzB : z ∈ B := by
            have hxu : z ∈ S₁' ∪ S₀' ∪ B := by rw [huniv]; exact Finset.mem_univ z
            simp only [Finset.mem_union, hz1, hz0, false_or] at hxu
            exact hxu
          rw [hτ_B z hzB] at hy2
          exact False.elim (Finset.disjoint_left.mp hd1B hy2 hzB)
    · intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzT, hz0⟩
      exact ⟨τ z, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨z, hzT, rfl⟩, hτ_S₀' z hz0⟩,
        hτ_inv2 z⟩
  have hmap_B : ∀ T : SubsetCard n k, ((mapT T).1 ∩ B).card = (T.1 ∩ B).card := by
    intro T
    refine Finset.card_bij (fun y _ => τ y) ?_ (fun a _ b _ h => τ.injective h) ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_image.mp hy1 with ⟨z, hzT, rfl⟩
      rw [hτ_inv2]
      refine Finset.mem_inter.mpr ⟨hzT, ?_⟩
      by_cases hz1 : z ∈ S₁'
      · exact False.elim (Finset.disjoint_left.mp hd0B (hτ_S₁' z hz1) hy2)
      · by_cases hz0 : z ∈ S₀'
        · exact False.elim (Finset.disjoint_left.mp hd1B (hτ_S₀' z hz0) hy2)
        · have hzB : z ∈ B := by
            have hxu : z ∈ S₁' ∪ S₀' ∪ B := by rw [huniv]; exact Finset.mem_univ z
            simp only [Finset.mem_union, hz1, hz0, false_or] at hxu
            exact hxu
          exact hzB
    · intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzT, hzB⟩
      exact ⟨τ z, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨z, hzT, rfl⟩,
        by rw [hτ_B z hzB]; exact hzB⟩, hτ_inv2 z⟩
  have hmaj_iff : ∀ T : SubsetCard n k, majOn T.1 A = true ↔ r + 1 ≤ weightOn T.1 A := by
    intro T
    unfold majOn
    rw [T.2, decide_eq_true_eq]
    dsimp [k]; omega
  let Good : Finset (SubsetCard n k) := Finset.univ.filter fun T => majOn T.1 A = true
  let BothGood : Finset (SubsetCard n k) :=
    Finset.univ.filter fun T => majOn T.1 A = true ∧ majOn (mapT T).1 A = true
  have hsymm_eq : 2 * Good.card = Fintype.card (SubsetCard n k) + BothGood.card := by
    let GoodMap : Finset (SubsetCard n k) := Finset.univ.filter fun T => majOn (mapT T).1 A = true
    have hGM : GoodMap.card = Good.card := by
      refine Finset.card_bij (fun T _ => mapT T) ?_ (fun a _ b _ h => eT.injective h) ?_
      · intro T hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩
      · intro T hT
        refine ⟨mapT T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmapT_inv T⟩
        rw [hmapT_inv T]
        exact (Finset.mem_filter.mp hT).2
    have hunion : Good ∪ GoodMap = Finset.univ := by
      ext T
      simp only [Good, GoodMap, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_contra hnone
      have hnone' := not_or.mp hnone
      have h1 : weightOn T.1 A ≤ r := by
        have hm1 := (hmaj_iff T).not.mp hnone'.1
        omega
      have h2 : weightOn (mapT T).1 A ≤ r := by
        have hm2 := (hmaj_iff (mapT T)).not.mp hnone'.2
        omega
      have hsum : weightOn T.1 A + weightOn (mapT T).1 A = k + (T.1 ∩ B).card := by
        rw [hwt_T T, hwt_T (mapT T), hmap_S₁' T, hmap_B T]
        have hp := hpart_T T
        omega
      omega
    have hinter : Good ∩ GoodMap = BothGood := by
      ext T; simp only [Good, GoodMap, BothGood, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
    have hcu := Finset.card_union_add_card_inter Good GoodMap
    rw [hGM, hunion, hinter, Finset.card_univ] at hcu
    omega
  -- Now lower bound `BothGood.card` by conditioning on `B_T = T ∩ B` (`2 * M + 1 ≤ |B_T| ≤ r`).
  let B_good : Finset (Finset (Fin n)) :=
    B.powerset.filter fun B_T => 2 * M + 1 ≤ B_T.card ∧ B_T.card ≤ r
  let m' : Nat := (S₁' ∪ S₀').card
  have hm'_eq : m' = 2 * S₁'.card := by
    dsimp [m']; rw [Finset.card_union_of_disjoint hd10, ← hcard_eq]; omega
  have hm'_even : m' % 2 = 0 := by rw [hm'_eq]; omega
  have hm'_half : m' / 2 = S₁'.card := by rw [hm'_eq]; omega
  let e_rest : Fin m' ≃ (S₁' ∪ S₀' : Finset (Fin n)) :=
    (finCongr (show m' = Fintype.card ↥(S₁' ∪ S₀') from (Fintype.card_coe _).symm)).trans
      (Fintype.equivFin ↥(S₁' ∪ S₀')).symm
  let S₁_sub : Finset (Fin m') := Finset.univ.filter fun j : Fin m' => (e_rest j).1 ∈ S₁'
  have hS₁_sub_card : S₁_sub.card = m' / 2 := by
    rw [hm'_half]
    refine Finset.card_bij (fun j _ => (e_rest j).1) ?_
      (fun a _ b _ h => e_rest.injective (Subtype.ext h)) ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro x hx
      have hxu : x ∈ S₁' ∪ S₀' := Finset.mem_union_left S₀' hx
      exact ⟨e_rest.symm ⟨x, hxu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩,
        by simp⟩
  let goodB : Finset (SubsetCard n k) :=
    Finset.univ.filter fun T : SubsetCard n k => 2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r
  have hgoodB_part : goodB.card = ∑ B_T ∈ B_good,
      (Finset.univ.filter fun T : SubsetCard n k => T.1 ∩ B = B_T).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun T : SubsetCard n k => T.1 ∩ B) (s := goodB) (t := B_good)]
    · refine Finset.sum_congr rfl fun B_T hBT => ?_
      congr 1; ext T
      have hBT' := (Finset.mem_filter.mp hBT).2
      simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hBT'.1, h ▸ hBT'.2⟩, h⟩⟩
    · intro T hT
      have hT' := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hT'.1, hT'.2⟩
  have hfiber_choose : ∀ B_T ∈ B_good,
      (Finset.univ.filter fun T : SubsetCard n k => T.1 ∩ B = B_T).card =
        Nat.choose m' (k - B_T.card) := by
    intro B_T hBT
    have hBT_mem := Finset.mem_filter.mp hBT
    have hBT_sub : B_T ⊆ B := Finset.mem_powerset.mp hBT_mem.1
    have hBT_le_r : B_T.card ≤ r := hBT_mem.2.2
    have hkb_le : k - B_T.card ≤ m' := by omega
    rw [← card_subsetCard m' (k - B_T.card),
      ← Fintype.card_coe (Finset.univ.filter fun T : SubsetCard n k => T.1 ∩ B = B_T)]
    symm
    refine Fintype.card_of_bijective
      (f := fun U : SubsetCard m' (k - B_T.card) =>
        (⟨⟨B_T ∪ U.1.image (fun j => (e_rest j).1), by
          have hdisj : Disjoint B_T (U.1.image fun j => (e_rest j).1) := by
            rw [Finset.disjoint_left]
            intro x hxB hxU
            rcases Finset.mem_image.mp hxU with ⟨j, _, rfl⟩
            rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
            · exact Finset.disjoint_left.mp hd1B hj1 (hBT_sub hxB)
            · exact Finset.disjoint_left.mp hd0B hj0 (hBT_sub hxB)
          have hinj : Function.Injective (fun j : Fin m' => (e_rest j).1) :=
            fun a b h => e_rest.injective (Subtype.ext h)
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective U.1 hinj, U.2]
          omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hx1 | ⟨j, _, rfl⟩, hxB⟩
              · exact hx1
              · rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
                · exact False.elim (Finset.disjoint_left.mp hd1B hj1 hxB)
                · exact False.elim (Finset.disjoint_left.mp hd0B hj0 hxB)
            · intro hx; exact ⟨Or.inl hx, hBT_sub hx⟩⟩⟩ :
          ↥(Finset.univ.filter fun T : SubsetCard n k => T.1 ∩ B = B_T))) ⟨?_, ?_⟩
    · intro U₁ U₂ h
      have hset : B_T ∪ U₁.1.image (fun j => (e_rest j).1) =
          B_T ∪ U₂.1.image (fun j => (e_rest j).1) := congrArg (fun x => x.1.1) h
      apply Subtype.ext
      ext j
      have hin₁ : (e_rest j).1 ∈ B_T ∪ U₁.1.image (fun j => (e_rest j).1) ↔ j ∈ U₁.1 := by
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (hjB | ⟨j', hj', heq⟩)
          · rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
            · exact False.elim (Finset.disjoint_left.mp hd1B hj1 (hBT_sub hjB))
            · exact False.elim (Finset.disjoint_left.mp hd0B hj0 (hBT_sub hjB))
          · have : j' = j := e_rest.injective (Subtype.ext heq)
            subst this; exact hj'
        · intro hj; exact Or.inr ⟨j, hj, rfl⟩
      have hin₂ : (e_rest j).1 ∈ B_T ∪ U₂.1.image (fun j => (e_rest j).1) ↔ j ∈ U₂.1 := by
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (hjB | ⟨j', hj', heq⟩)
          · rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
            · exact False.elim (Finset.disjoint_left.mp hd1B hj1 (hBT_sub hjB))
            · exact False.elim (Finset.disjoint_left.mp hd0B hj0 (hBT_sub hjB))
          · have : j' = j := e_rest.injective (Subtype.ext heq)
            subst this; exact hj'
        · intro hj; exact Or.inr ⟨j, hj, rfl⟩
      rw [← hin₁, hset, hin₂]
    · intro T
      have hTB := (Finset.mem_filter.mp T.2).2
      let U_set : Finset (Fin m') := Finset.univ.filter fun j => (e_rest j).1 ∈ T.1.1
      have hU_eq : B_T ∪ U_set.image (fun j => (e_rest j).1) = T.1.1 := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, U_set, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hxB | ⟨j, hj, rfl⟩)
          · rw [← hTB] at hxB; exact (Finset.mem_inter.mp hxB).1
          · exact hj
        · intro hxT
          by_cases hxB : x ∈ B
          · left; rw [← hTB]; exact Finset.mem_inter.mpr ⟨hxT, hxB⟩
          · right
            have hxu : x ∈ S₁' ∪ S₀' := by
              have ha : x ∈ (S₁' ∪ S₀') ∪ B := by rw [huniv]; exact Finset.mem_univ x
              rcases Finset.mem_union.mp ha with h10 | hB
              · exact h10
              · exact False.elim (hxB hB)
            exact ⟨e_rest.symm ⟨x, hxu⟩, by simpa using hxT, by simp⟩
      have hdisj : Disjoint B_T (U_set.image fun j => (e_rest j).1) := by
        rw [Finset.disjoint_left]
        intro x hxB hxU
        rcases Finset.mem_image.mp hxU with ⟨j, _, rfl⟩
        rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
        · exact Finset.disjoint_left.mp hd1B hj1 (hBT_sub hxB)
        · exact Finset.disjoint_left.mp hd0B hj0 (hBT_sub hxB)
      have hinj : Function.Injective (fun j : Fin m' => (e_rest j).1) :=
        fun a b h => e_rest.injective (Subtype.ext h)
      have hU_card : U_set.card = k - B_T.card := by
        have hc := congrArg Finset.card hU_eq
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective U_set hinj, T.1.2] at hc
        omega
      refine ⟨⟨U_set, hU_card⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hU_eq
  have hBoth_lower :
      ((2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ))) * (goodB.card : ℝ) ≤ (BothGood.card : ℝ) := by
    have hsub_both : ∀ B_T ∈ B_good,
        ((2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ))) *
            ((Finset.univ.filter fun T : SubsetCard n k => T.1 ∩ B = B_T).card : ℝ) ≤
          ((BothGood.filter fun T => T.1 ∩ B = B_T).card : ℝ) := by
      intro B_T hBT
      have hBT_mem := Finset.mem_filter.mp hBT
      have hBT_sub : B_T ⊆ B := Finset.mem_powerset.mp hBT_mem.1
      have hBT_lo : 2 * M + 1 ≤ B_T.card := hBT_mem.2.1
      have hBT_hi : B_T.card ≤ r := hBT_mem.2.2
      let b : Nat := B_T.card
      let kb : Nat := k - b
      have hkb_eq : kb = k - b := rfl
      have hkb_ge : r + 1 ≤ kb := by omega
      have hkb_16 : 16 ≤ kb := by omega
      have h2kb_m' : 2 * kb ≤ m' := by omega
      have hM_kb : (M : ℝ) ≤ Real.sqrt (kb : ℝ) / 4 := by
        refine le_trans hM_win (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
        exact_mod_cast hkb_ge
      let lo : Nat := kb / 2 - (M - 1)
      let hi : Nat := kb / 2 + M
      let winSet : Finset Nat := Finset.Icc lo hi
      have hM_le_kb2 : M ≤ kb / 2 := by
        have hsqrt_le : Real.sqrt (kb : ℝ) ≤ (kb : ℝ) / 4 := by
          have h16 : (16 : ℝ) ≤ (kb : ℝ) := by exact_mod_cast hkb_16
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h16]⟩
        have hM_r : (M : ℝ) ≤ (kb : ℝ) / 16 := le_trans hM_kb (by linarith only [hsqrt_le])
        have hM_nat : 16 * M ≤ kb := by exact_mod_cast (by linarith only [hM_r] : (16 : ℝ) * M ≤ kb)
        omega
      have hwin_card : winSet.card = 2 * M := by
        dsimp [winSet, lo, hi]; rw [Nat.card_Icc]; omega
      have hkb_le_m' : kb ≤ m' := by omega
      have hsum_win_le :
          ∑ l ∈ winSet, (Finset.univ.filter fun U : SubsetCard m' kb => (U.1 ∩ S₁_sub).card = l).card ≤
            (BothGood.filter fun T => T.1 ∩ B = B_T).card := by
        have hdisj_fib :
            (Finset.univ.filter fun U : SubsetCard m' kb => (U.1 ∩ S₁_sub).card ∈ winSet).card =
              ∑ l ∈ winSet, (Finset.univ.filter fun U : SubsetCard m' kb =>
                (U.1 ∩ S₁_sub).card = l).card := by
          rw [Finset.card_eq_sum_card_fiberwise
            (f := fun U : SubsetCard m' kb => (U.1 ∩ S₁_sub).card)
            (s := Finset.univ.filter fun U : SubsetCard m' kb => (U.1 ∩ S₁_sub).card ∈ winSet)
            (t := winSet)]
          · refine Finset.sum_congr rfl fun l hl => ?_
            congr 1; ext U
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hl, h⟩⟩
          · intro U hU; exact (Finset.mem_filter.mp hU).2
        rw [← hdisj_fib]
        refine Finset.card_le_card_of_injOn
          (fun U : SubsetCard m' kb =>
            (⟨B_T ∪ U.1.image (fun j => (e_rest j).1), by
              have hdisj : Disjoint B_T (U.1.image fun j => (e_rest j).1) := by
                rw [Finset.disjoint_left]; intro x hxB hxU
                rcases Finset.mem_image.mp hxU with ⟨j, _, rfl⟩
                rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
                · exact Finset.disjoint_left.mp hd1B hj1 (hBT_sub hxB)
                · exact Finset.disjoint_left.mp hd0B hj0 (hBT_sub hxB)
              have hinj : Function.Injective (fun j : Fin m' => (e_rest j).1) :=
                fun a b h => e_rest.injective (Subtype.ext h)
              rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective U.1 hinj, U.2]
              omega⟩ : SubsetCard n k)) ?_ ?_
        · intro U hU
          have hU' := (Finset.mem_filter.mp hU).2
          have hl_mem := Finset.mem_Icc.mp hU'
          let T_out : SubsetCard n k :=
            ⟨B_T ∪ U.1.image (fun j => (e_rest j).1), by
              have hdisj : Disjoint B_T (U.1.image fun j => (e_rest j).1) := by
                rw [Finset.disjoint_left]; intro x hxB hxU
                rcases Finset.mem_image.mp hxU with ⟨j, _, rfl⟩
                rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
                · exact Finset.disjoint_left.mp hd1B hj1 (hBT_sub hxB)
                · exact Finset.disjoint_left.mp hd0B hj0 (hBT_sub hxB)
              have hinj : Function.Injective (fun j : Fin m' => (e_rest j).1) :=
                fun a b h => e_rest.injective (Subtype.ext h)
              rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective U.1 hinj, U.2]
              omega⟩
          have hTB : T_out.1 ∩ B = B_T := by
            ext x
            simp only [T_out, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hx1 | ⟨j, _, rfl⟩, hxB⟩
              · exact hx1
              · rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
                · exact False.elim (Finset.disjoint_left.mp hd1B hj1 hxB)
                · exact False.elim (Finset.disjoint_left.mp hd0B hj0 hxB)
            · intro hx; exact ⟨Or.inl hx, hBT_sub hx⟩
          have hTS₁ : (T_out.1 ∩ S₁').card = (U.1 ∩ S₁_sub).card := by
            refine Finset.card_bij (fun x hx => e_rest.symm
                ⟨x, Finset.mem_union_left S₀' (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
            · intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxT, hxS1⟩
              simp only [T_out, Finset.mem_union, Finset.mem_image] at hxT
              rcases hxT with hxBT | ⟨j, hjU, heq⟩
              · exact False.elim (Finset.disjoint_left.mp hd1B hxS1 (hBT_sub hxBT))
              · have heq' : e_rest.symm ⟨x, Finset.mem_union_left S₀' hxS1⟩ = j :=
                  e_rest.symm_apply_eq.mpr (Subtype.ext heq.symm)
                rw [heq']
                exact Finset.mem_inter.mpr ⟨hjU, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by rw [heq]; exact hxS1⟩⟩
            · intro a ha b hb hab
              have hc := congrArg (fun j => (e_rest j).1) hab
              simpa using hc
            · intro j hj
              rcases Finset.mem_inter.mp hj with ⟨hjU, hjS1⟩
              have hjS1' := (Finset.mem_filter.mp hjS1).2
              refine ⟨(e_rest j).1, Finset.mem_inter.mpr
                ⟨Finset.mem_union_right B_T (Finset.mem_image.mpr ⟨j, hjU, rfl⟩), hjS1'⟩,
                by simp⟩
          have hB_eq : (T_out.1 ∩ B).card = b := by rw [hTB]
          have h_bounds : r + 1 ≤ (T_out.1 ∩ S₁').card + b ∧ (T_out.1 ∩ S₁').card ≤ r := by
            rw [hTS₁]; dsimp only [lo, hi] at hl_mem; omega
          have hT_maj : majOn T_out.1 A = true := by
            rw [hmaj_iff, hwt_T, hB_eq]; exact h_bounds.1
          have hTm_maj : majOn (mapT T_out).1 A = true := by
            rw [hmaj_iff, hwt_T, hmap_S₁', hmap_B, hB_eq]
            have hp := hpart_T T_out
            rw [hB_eq] at hp
            omega
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_maj, hTm_maj⟩, hTB⟩
        · intro U₁ _ U₂ _ h
          have hset : B_T ∪ U₁.1.image (fun j => (e_rest j).1) =
              B_T ∪ U₂.1.image (fun j => (e_rest j).1) := congrArg (fun x => x.1) h
          apply Subtype.ext; ext j
          have hin : ∀ U : SubsetCard m' kb,
              ((e_rest j).1 ∈ B_T ∪ U.1.image (fun j => (e_rest j).1) ↔ j ∈ U.1) := by
            intro U
            simp only [Finset.mem_union, Finset.mem_image]
            constructor
            · rintro (hjB | ⟨j', hj', heq⟩)
              · rcases Finset.mem_union.mp (e_rest j).2 with hj1 | hj0
                · exact False.elim (Finset.disjoint_left.mp hd1B hj1 (hBT_sub hjB))
                · exact False.elim (Finset.disjoint_left.mp hd0B hj0 (hBT_sub hjB))
              · have : j' = j := e_rest.injective (Subtype.ext heq); subst this; exact hj'
            · intro hj; exact Or.inr ⟨j, hj, rfl⟩
          rw [← hin U₁, hset, hin U₂]
      have hwin_each : ∀ l ∈ winSet,
          ((1 / 5 : ℝ) / Real.sqrt (k : ℝ)) * (Nat.choose m' kb : ℝ) ≤
            ((Finset.univ.filter fun U : SubsetCard m' kb => (U.1 ∩ S₁_sub).card = l).card : ℝ) := by
        intro l hl
        have hl' := Finset.mem_Icc.mp hl
        have hwin : |(l : ℝ) - (kb : ℝ) / 2| ≤ Real.sqrt (kb : ℝ) / 4 := by
          have hl_abs : -(M : ℝ) ≤ (l : ℝ) - (kb : ℝ) / 2 ∧ (l : ℝ) - (kb : ℝ) / 2 ≤ (M : ℝ) := by
            have h1 : (kb / 2 : Nat) * 2 ≤ kb := Nat.div_mul_le_self kb 2
            have h2 : kb ≤ (kb / 2 : Nat) * 2 + 1 := by omega
            have h1r : ((kb / 2 : Nat) : ℝ) * 2 ≤ (kb : ℝ) := by exact_mod_cast h1
            have h2r : (kb : ℝ) ≤ ((kb / 2 : Nat) : ℝ) * 2 + 1 := by exact_mod_cast h2
            have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
            have hlo_r : ((kb / 2 : Nat) : ℝ) - ((M : ℝ) - 1) ≤ (l : ℝ) := by
              have hle : kb / 2 ≤ l + (M - 1) := by dsimp [lo] at hl'; omega
              have hler : ((kb / 2 : Nat) : ℝ) ≤ (l : ℝ) + ((M : ℝ) - 1) := by
                have := (Nat.cast_le (α := ℝ)).mpr hle
                rw [Nat.cast_add, Nat.cast_sub hM1, Nat.cast_one] at this
                exact this
              linarith only [hler]
            have hhi_r : (l : ℝ) ≤ ((kb / 2 : Nat) : ℝ) + (M : ℝ) := by
              exact_mod_cast hl'.2
            exact ⟨by linarith only [hlo_r, h2r], by linarith only [hhi_r, h1r]⟩
          exact le_trans (abs_le.mpr hl_abs) hM_kb
        have hhw := hypergeom_half_window_ge hkb_16 h2kb_m' hm'_even hwin
        rw [hypergeomProb_comm hkb_le_m' (by omega : m' / 2 ≤ m'), ← hS₁_sub_card,
          ← probEvent_sub_hypergeom_eq hkb_le_m' S₁_sub] at hhw
        unfold probEvent subsetCardDist unifProbDist at hhw
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subsetCard,
          ← div_eq_mul_inv] at hhw
        have hch_pos : (0 : ℝ) < (Nat.choose m' kb : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hkb_le_m')
        rw [le_div_iff₀ hch_pos] at hhw
        have hsq_le : Real.sqrt (kb : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : kb ≤ k))
        have hdiv_le : (1 / 5 : ℝ) / Real.sqrt (k : ℝ) ≤ (1 / 5 : ℝ) / Real.sqrt (kb : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < kb)))
            hsq_le
        exact le_trans (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)) hhw
      have hfib_eq := hfiber_choose B_T hBT
      rw [hfib_eq]
      calc ((2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ))) * (Nat.choose m' kb : ℝ)
          = (winSet.card : ℝ) * (((1 / 5 : ℝ) / Real.sqrt (k : ℝ)) * (Nat.choose m' kb : ℝ)) := by
              rw [hwin_card]; push_cast; ring
        _ = ∑ _l ∈ winSet, (((1 / 5 : ℝ) / Real.sqrt (k : ℝ)) * (Nat.choose m' kb : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ l ∈ winSet,
              ((Finset.univ.filter fun U : SubsetCard m' kb => (U.1 ∩ S₁_sub).card = l).card : ℝ) :=
              Finset.sum_le_sum hwin_each
        _ ≤ ((BothGood.filter fun T => T.1 ∩ B = B_T).card : ℝ) := by exact_mod_cast hsum_win_le
    have hBoth_part :
        ∑ B_T ∈ B_good, (BothGood.filter fun T => T.1 ∩ B = B_T).card ≤ BothGood.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro T hT
        rcases Finset.mem_biUnion.mp hT with ⟨B_T, _, hTB⟩
        exact (Finset.mem_filter.mp hTB).1
      · intro B₁ _ B₂ _ hne
        change Disjoint (BothGood.filter fun T => T.1 ∩ B = B₁)
          (BothGood.filter fun T => T.1 ∩ B = B₂)
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        have h1 := (Finset.mem_filter.mp hT1).2
        have h2 := (Finset.mem_filter.mp hT2).2
        exact hne (h1.symm.trans h2)
    calc ((2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ))) * (goodB.card : ℝ)
        = ∑ B_T ∈ B_good, ((2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ))) *
            ((Finset.univ.filter fun T : SubsetCard n k => T.1 ∩ B = B_T).card : ℝ) := by
            rw [hgoodB_part, Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ B_T ∈ B_good, ((BothGood.filter fun T => T.1 ∩ B = B_T).card : ℝ) :=
            Finset.sum_le_sum hsub_both
      _ ≤ (BothGood.card : ℝ) := by exact_mod_cast hBoth_part
  have hsymm_r : 2 * (Good.card : ℝ) =
      (Fintype.card (SubsetCard n k) : ℝ) + (BothGood.card : ℝ) := by exact_mod_cast hsymm_eq
  have hcard_pos : (0 : ℝ) < (Fintype.card (SubsetCard n k) : ℝ) :=
    Nat.cast_pos.mpr (by rw [card_subsetCard]; exact Nat.choose_pos hkn')
  have hGood_prob : probEvent (subsetCardDist hkn') (fun T => majOn T.1 A = true) =
      (Good.card : ℝ) / (Fintype.card (SubsetCard n k) : ℝ) := by
    unfold probEvent subsetCardDist unifProbDist Good
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hB_prob : probEvent (subsetCardDist hkn') (fun T => 2 * M + 1 ≤ (T.1 ∩ B).card ∧
      (T.1 ∩ B).card ≤ r) = (goodB.card : ℝ) / (Fintype.card (SubsetCard n k) : ℝ) := by
    unfold probEvent subsetCardDist unifProbDist goodB
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hGood_prob, hB_prob]
  have hdiv2 : (1 / 2 : ℝ) + ((M : ℝ) / (5 * Real.sqrt (k : ℝ))) *
        ((goodB.card : ℝ) / (Fintype.card (SubsetCard n k) : ℝ)) ≤
      (Good.card : ℝ) / (Fintype.card (SubsetCard n k) : ℝ) := by
    have hmul : (Fintype.card (SubsetCard n k) : ℝ) +
          ((2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ))) * (goodB.card : ℝ) ≤
        2 * (Good.card : ℝ) := by linarith only [hsymm_r, hBoth_lower]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 *
      (Fintype.card (SubsetCard n k) : ℝ))
    linarith only [hdiv, show ((Fintype.card (SubsetCard n k) : ℝ) +
        (2 * (M : ℝ)) / (5 * Real.sqrt (k : ℝ)) * (goodB.card : ℝ)) /
        (2 * (Fintype.card (SubsetCard n k) : ℝ)) =
      1 / 2 + (M : ℝ) / (5 * Real.sqrt (k : ℝ)) *
        ((goodB.card : ℝ) / (Fintype.card (SubsetCard n k) : ℝ)) by
      field_simp [hcard_pos.ne'],
      show 2 * (Good.card : ℝ) / (2 * (Fintype.card (SubsetCard n k) : ℝ)) =
        (Good.card : ℝ) / (Fintype.card (SubsetCard n k) : ℝ) by
      field_simp [hcard_pos.ne']]
  exact hdiv2

/-- **Theorem 6 (Correlated `MAJ_k ∘ MAJ_k` Upper Bound with `k = O_ε(n^{1/2})`):**
For any `ε > 0`, there exists `C > 0` such that for every `1 ≤ n`, there is `k ≤ C * √n`
(`1 ≤ k`) and a deterministic circuit `circ : MajDepth2 n k` erring on at most an `ε` fraction of
`{0, 1}^n`. -/
theorem theorem6_majDepth2_corr_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : Nat}, 1 ≤ n →
      ∃ k : Nat, 1 ≤ k ∧ (k : ℝ) ≤ C * Real.sqrt (n : ℝ) ∧
        ∃ circ : MajDepth2 n k,
          probEvent (unifAssignDist n) (fun A => circ.eval A ≠ majN n A) ≤ ε := by
  let ε₁ : ℝ := min ε (1 / 2)
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  let α : ℝ := ε₁ / 8
  have hα0 : 0 < α := by positivity
  let M : Nat := Nat.ceil (Real.sqrt (50 * Real.log (2 / ε₁))) + 1
  have hM1 : 1 ≤ M := by omega
  have hexp_M : Real.exp (-((M : ℝ) ^ 2) / 50) ≤ ε₁ / 2 := by
    have hlog_ge : Real.sqrt (50 * Real.log (2 / ε₁)) ≤ (M : ℝ) := by
      have hceil := Nat.le_ceil (Real.sqrt (50 * Real.log (2 / ε₁)))
      have : (Nat.ceil (Real.sqrt (50 * Real.log (2 / ε₁))) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ ≤ M)
      exact le_trans hceil this
    have hlog_nn : 0 ≤ 50 * Real.log (2 / ε₁) := by
      have hge1 : (1 : ℝ) ≤ 2 / ε₁ := (one_le_div hε₁0).mpr (by linarith only [hε₁_half])
      exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
    have hM2 : 50 * Real.log (2 / ε₁) ≤ (M : ℝ) ^ 2 := by
      calc 50 * Real.log (2 / ε₁)
          = (Real.sqrt (50 * Real.log (2 / ε₁))) ^ 2 := (Real.sq_sqrt hlog_nn).symm
        _ ≤ (M : ℝ) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            exact hlog_ge)
    have hexp_arg : -((M : ℝ) ^ 2) / 50 ≤ Real.log (ε₁ / 2) := by
      rw [show Real.log (ε₁ / 2) = -Real.log (2 / ε₁) by
        rw [show ε₁ / 2 = (2 / ε₁)⁻¹ by field_simp [hε₁0.ne'], Real.log_inv]]
      linarith only [hM2]
    calc Real.exp (-((M : ℝ) ^ 2) / 50) ≤ Real.exp (Real.log (ε₁ / 2)) :=
          Real.exp_le_exp.mpr hexp_arg
      _ = ε₁ / 2 := Real.exp_log (by positivity)
  let β : ℝ := max (8 / α) (4 * ((M : ℝ) + 1) / α)
  have hβ0 : 0 < β := by positivity
  let N_raw : Nat := Nat.ceil (max (16 / ε₁ ^ 2 + 1) (max (400 * (α + 1) ^ 2)
    (max (400 * (β + 40) ^ 2) (16 * (16 * (M : ℝ) ^ 2 + 1) ^ 2 / β ^ 2))))
  let N₀ : Nat := N_raw + 100
  let C : ℝ := max (Real.sqrt (N₀ : ℝ)) (β + 40)
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC0, ?_⟩
  intro n hn
  by_cases hn_small : n < N₀
  · refine ⟨n, hn, ?_, exactSingleGateMaj2 n hn, ?_⟩
    · calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (N₀ : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hn_small.le))
              (Real.sqrt_nonneg _)
        _ ≤ C * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    · have hz : probEvent (unifAssignDist n) (fun A => (exactSingleGateMaj2 n hn).eval A ≠ majN n A) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun A _ => ?_
        simp [exactSingleGateMaj2_eval]
      rw [hz]; exact hε.le
  · have hn_ge : N₀ ≤ n := le_of_not_gt hn_small
    have hn_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h100_n : 100 ≤ n := by omega
    have h10_sq : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h100_n
      exact Real.le_sqrt_of_sq_le (by linarith only [h100])
    have hN_raw_le : (N_raw : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : N_raw ≤ N₀)
    have h16_eps : 16 / ε₁ ^ 2 + 1 ≤ (n : ℝ) := by
      have hceil : 16 / ε₁ ^ 2 + 1 ≤ (N_raw : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
      linarith only [hceil, hN_raw_le, hn_r]
    have h400_a : 400 * (α + 1) ^ 2 ≤ (n : ℝ) := by
      have hceil : 400 * (α + 1) ^ 2 ≤ (N_raw : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (Nat.le_ceil _))
      linarith only [hceil, hN_raw_le, hn_r]
    have h400_b : 400 * (β + 40) ^ 2 ≤ (n : ℝ) := by
      have hceil : 400 * (β + 40) ^ 2 ≤ (N_raw : ℝ) :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_ceil _)))
      linarith only [hceil, hN_raw_le, hn_r]
    have hM_bound : 16 * (16 * (M : ℝ) ^ 2 + 1) ^ 2 / β ^ 2 ≤ (n : ℝ) := by
      have hceil : 16 * (16 * (M : ℝ) ^ 2 + 1) ^ 2 / β ^ 2 ≤ (N_raw : ℝ) :=
        le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (Nat.le_ceil _)))
      linarith only [hceil, hN_raw_le, hn_r]
    have hinv_sqrt : 1 / Real.sqrt (n : ℝ) ≤ ε₁ / 4 := by
      have h16_n : (4 / ε₁) ^ 2 ≤ (n : ℝ) := by
        calc (4 / ε₁) ^ 2 = 16 / ε₁ ^ 2 := by ring
          _ ≤ (n : ℝ) := by linarith only [h16_eps]
      have h4_sq : 4 / ε₁ ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le h16_n
      rw [div_le_iff₀ hsq_pos]
      have hmul := mul_le_mul_of_nonneg_left h4_sq (by positivity : 0 ≤ ε₁ / 4)
      have hid : (ε₁ / 4) * (4 / ε₁) = 1 := by field_simp [hε₁0.ne']
      linarith only [hmul, hid]
    let r : Nat := Nat.ceil (β * Real.sqrt (n : ℝ) / 2) + 16
    let k : Nat := 2 * r + 1
    have hk1 : 1 ≤ k := by omega
    have hk_odd : k % 2 = 1 := by omega
    have hk16_rem : 16 ≤ r + 1 := by omega
    have h20b_sq : 20 * (β + 40) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith only [h400_b])
    have hk_le_k_ub : (k : ℝ) ≤ (β + 40) * Real.sqrt (n : ℝ) := by
      have hr_ceil : (Nat.ceil (β * Real.sqrt (n : ℝ) / 2) : ℝ) < β * Real.sqrt (n : ℝ) / 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hkr : (k : ℝ) ≤ β * Real.sqrt (n : ℝ) + 35 := by
        have hk_eq : (k : ℝ) = 2 * (Nat.ceil (β * Real.sqrt (n : ℝ) / 2) : ℝ) + 33 := by
          dsimp [k, r]; push_cast; ring
        linarith only [hk_eq, hr_ceil]
      nlinarith only [hkr, h10_sq, hβ0]
    have hk_le_C : (k : ℝ) ≤ C * Real.sqrt (n : ℝ) :=
      le_trans hk_le_k_ub (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hk_ge_beta : β * Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
      have hceil := Nat.le_ceil (β * Real.sqrt (n : ℝ) / 2)
      have hkr : (k : ℝ) = 2 * (Nat.ceil (β * Real.sqrt (n : ℝ) / 2) : ℝ) + 33 := by
        dsimp [k, r]; push_cast; ring
      linarith only [hceil, hkr]
    have h4M_bsq : 4 * (16 * (M : ℝ) ^ 2 + 1) ≤ β * Real.sqrt (n : ℝ) := by
      have hsq : (4 * (16 * (M : ℝ) ^ 2 + 1) / β) ^ 2 ≤ (n : ℝ) := by
        calc (4 * (16 * (M : ℝ) ^ 2 + 1) / β) ^ 2
            = 16 * (16 * (M : ℝ) ^ 2 + 1) ^ 2 / β ^ 2 := by ring
          _ ≤ (n : ℝ) := hM_bound
      have hdiv_le := Real.le_sqrt_of_sq_le hsq
      rw [div_le_iff₀ hβ0] at hdiv_le
      linarith only [hdiv_le]
    have hr_ge_M : 16 * (M : ℝ) ^ 2 ≤ (r + 1 : Nat) := by
      have hceil := Nat.le_ceil (β * Real.sqrt (n : ℝ) / 2)
      have hr_eq : ((r + 1 : Nat) : ℝ) = (Nat.ceil (β * Real.sqrt (n : ℝ) / 2) : ℝ) + 17 := by
        dsimp [r]; push_cast; ring
      linarith only [hceil, hr_eq, h4M_bsq]
    have hM_win : (M : ℝ) ≤ Real.sqrt ((r + 1 : Nat) : ℝ) / 4 := by
      have hsq : (4 * (M : ℝ)) ^ 2 ≤ ((r + 1 : Nat) : ℝ) := by
        have heq : (4 * (M : ℝ)) ^ 2 = 16 * (M : ℝ) ^ 2 := by ring
        linarith only [heq, hr_ge_M]
      have hs := Real.le_sqrt_of_sq_le hsq
      linarith only [hs]
    have hMr : 2 * M + 1 ≤ r := by
      have hM_r : 2 * (M : ℝ) + 1 ≤ 2 * (16 * (M : ℝ) ^ 2 + 1) - 1 := by
        have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        nlinarith only [hM1r]
      have hceil := Nat.le_ceil (β * Real.sqrt (n : ℝ) / 2)
      have hr_eq : (r : ℝ) = (Nat.ceil (β * Real.sqrt (n : ℝ) / 2) : ℝ) + 16 := by
        dsimp [r]; push_cast; ring
      have hr_gt : (2 * (M : ℝ) + 1 : ℝ) ≤ (r : ℝ) := by
        linarith only [hM_r, h4M_bsq, hceil, hr_eq]
      exact_mod_cast hr_gt
    have hk_le_n20 : (k : ℝ) ≤ (n : ℝ) / 20 := by
      have hmul := mul_le_mul_of_nonneg_right h20b_sq hsq_pos.le
      rw [Real.mul_self_sqrt hn_pos.le] at hmul
      linarith only [hk_le_k_ub, hmul]
    have h20a_sq : 20 * (α + 1) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith only [h400_a])
    have ha_n20 : α * Real.sqrt (n : ℝ) + 1 ≤ (n : ℝ) / 20 := by
      have hmul := mul_le_mul_of_nonneg_right h20a_sq hsq_pos.le
      rw [Real.mul_self_sqrt hn_pos.le] at hmul
      nlinarith only [hmul, h10_sq]
    let t₀ : Nat := Nat.ceil ((n : ℝ) / 2 + α * Real.sqrt (n : ℝ))
    have ht₀_lo : (n : ℝ) / 2 + α * Real.sqrt (n : ℝ) ≤ (t₀ : ℝ) := Nat.le_ceil _
    have ht₀_hi : (t₀ : ℝ) < (n : ℝ) / 2 + α * Real.sqrt (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ht₀_le_1120 : (t₀ : ℝ) ≤ (11 / 20 : ℝ) * (n : ℝ) := by
      linarith only [ht₀_hi, ha_n20]
    have ht₀_lt_n : t₀ < n := by
      have : (t₀ : ℝ) < (n : ℝ) := by linarith only [ht₀_le_1120, hn_pos]
      exact_mod_cast this
    have hn2_lt_t₀ : n / 2 < t₀ := by
      have hdiv : ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
        have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h2r : (2 : ℝ) * ((n / 2 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith only [h2r]
      have ha_pos : 0 < α * Real.sqrt (n : ℝ) := mul_pos hα0 hsq_pos
      have : ((n / 2 : Nat) : ℝ) < (t₀ : ℝ) := by linarith only [hdiv, ht₀_lo, ha_pos]
      exact_mod_cast this
    have hkn : k ≤ n := by
      have : (k : ℝ) ≤ (n : ℝ) := by linarith only [hk_le_n20, hn_pos]
      exact_mod_cast this
    have h2kr_n : 2 * k ≤ 2 * (n - t₀) := by
      have hnt : (n : ℝ) - (t₀ : ℝ) ≥ (9 / 20 : ℝ) * (n : ℝ) := by linarith only [ht₀_le_1120]
      have hkr : (k : ℝ) ≤ ((n - t₀ : Nat) : ℝ) := by
        rw [Nat.cast_sub ht₀_lt_n.le]
        linarith only [hk_le_n20, hnt, hn_pos]
      have hkn_t : k ≤ n - t₀ := by exact_mod_cast hkr
      omega
    have h_above_tail : ∀ A : Assign n, (n : ℝ) / 2 + α * Real.sqrt (n : ℝ) < (hammingWeight A : ℝ) →
        (1 / 2 : ℝ) + (M : ℝ) / (10 * Real.sqrt (k : ℝ)) ≤
          probEvent (subsetCardDist hkn) (fun T => majOn T.1 A = true) := by
      intro A hAw
      have ht₀_le_A : t₀ ≤ hammingWeight A := Nat.ceil_le.mpr hAw.le
      let A_set : Finset (Fin n) := Finset.univ.filter fun i : Fin n => A i = true
      have hA_set : A_set.card = hammingWeight A := rfl
      obtain ⟨S_sub, hS_sub_A, hS_sub_card⟩ := Finset.exists_subset_card_eq (by omega : t₀ ≤ A_set.card)
      obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ :=
        Finset.exists_subset_card_eq (by omega : n - t₀ ≤ S_sub.card)
      let B : Finset (Fin n) := S_sub \ S₁'
      let S₀' : Finset (Fin n) := Finset.univ \ S_sub
      have hd10 : Disjoint S₁' S₀' := by
        rw [Finset.disjoint_left]; intro x hx1 hx0
        exact (Finset.mem_sdiff.mp hx0).2 (hS₁'_sub hx1)
      have hd1B : Disjoint S₁' B := Finset.disjoint_sdiff
      have hd0B : Disjoint S₀' B := by
        rw [Finset.disjoint_left]; intro x hx0 hxB
        exact (Finset.mem_sdiff.mp hx0).2 (Finset.mem_sdiff.mp hxB).1
      have huniv : S₁' ∪ S₀' ∪ B = Finset.univ := by
        ext x
        simp only [S₀', B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          iff_true]
        by_cases hxS : x ∈ S_sub
        · by_cases hx1 : x ∈ S₁'
          · exact Or.inl (Or.inl hx1)
          · exact Or.inr ⟨hxS, hx1⟩
        · exact Or.inl (Or.inr hxS)
      have hS₀'_card : S₀'.card = n - t₀ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS_sub_card]
      have hcard_eq : S₁'.card = S₀'.card := by rw [hS₁'_card, hS₀'_card]
      have hB_card : B.card = 2 * t₀ - n := by
        rw [Finset.card_sdiff_of_subset hS₁'_sub, hS_sub_card, hS₁'_card]; omega
      let A_sub : Assign n := fun i => decide (i ∈ S_sub)
      have hA_sub_supp : ∀ i : Fin n, A_sub i = true ↔ i ∈ S₁' ∪ B := by
        intro i
        simp only [A_sub, decide_eq_true_eq, B, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun hi => if h1 : i ∈ S₁' then Or.inl h1 else Or.inr ⟨hi, h1⟩,
          fun hi => hi.elim (fun h1 => hS₁'_sub h1) (fun hB => hB.1)⟩
      have hbias := singleSubset_majOn_prob_ge hd10 hd1B hd0B huniv hcard_eq hM1 hk16_rem
        (by rw [hS₁'_card]; exact h2kr_n) hM_win hMr A_sub hA_sub_supp
      have hgood_mono : probEvent (subsetCardDist hkn) (fun T => majOn T.1 A_sub = true) ≤
          probEvent (subsetCardDist hkn) (fun T => majOn T.1 A = true) := by
        refine probEvent_mono (subsetCardDist hkn) fun T hT => ?_
        unfold majOn at hT ⊢
        rw [decide_eq_true_eq] at hT ⊢
        refine le_trans hT (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_))
        rw [Finset.mem_filter] at hi ⊢
        have hiS : i ∈ S_sub := by simpa [A_sub] using hi.2
        exact ⟨hi.1, (Finset.mem_filter.mp (hS_sub_A hiS)).2⟩
      have hB_pos : 1 ≤ B.card := by rw [hB_card]; omega
      have hB_lt : B.card < n := by rw [hB_card]; omega
      have hB_lo_r : 2 * α * Real.sqrt (n : ℝ) ≤ (B.card : ℝ) := by
        have : (B.card : ℝ) = 2 * (t₀ : ℝ) - (n : ℝ) := by
          rw [hB_card, Nat.cast_sub (by omega : n ≤ 2 * t₀)]; push_cast; ring
        linarith only [this, ht₀_lo]
      have hB_hi_r : (B.card : ℝ) / (n : ℝ) ≤ 1 / 10 := by
        have hBn : (B.card : ℝ) ≤ (n : ℝ) / 10 := by
          have : (B.card : ℝ) = 2 * (t₀ : ℝ) - (n : ℝ) := by
            rw [hB_card, Nat.cast_sub (by omega : n ≤ 2 * t₀)]; push_cast; ring
          linarith only [this, ht₀_le_1120]
        rw [div_le_iff₀ hn_pos]; linarith only [hBn]
      have hchern_B : probEvent (subsetCardDist hkn) (fun T => (T.1 ∩ B).card ≤ 2 * M) ≤
          (1 / 4 : ℝ) := by
        let δB : ℝ := (B.card : ℝ) / (n : ℝ)
        have hδ_pos : 0 < δB := div_pos (Nat.cast_pos.mpr hB_pos) hn_pos
        have hkd_ge : α * β ≤ (k : ℝ) * δB / 2 := by
          have h1 : (2 * α * Real.sqrt (n : ℝ)) * (β * Real.sqrt (n : ℝ)) / (2 * (n : ℝ)) = α * β := by
            calc (2 * α * Real.sqrt (n : ℝ)) * (β * Real.sqrt (n : ℝ)) / (2 * (n : ℝ))
                = α * β * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ)) := by ring
              _ = α * β * ((n : ℝ) / (n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
              _ = α * β := by field_simp [hn_pos.ne']
          have h2 : (2 * α * Real.sqrt (n : ℝ)) * (β * Real.sqrt (n : ℝ)) ≤
              (B.card : ℝ) * (k : ℝ) :=
            mul_le_mul hB_lo_r hk_ge_beta (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 2 * (n : ℝ))
          rw [h1] at hdiv
          linarith only [hdiv, show (B.card : ℝ) * (k : ℝ) / (2 * (n : ℝ)) =
            (k : ℝ) * δB / 2 by dsimp [δB]; ring]
        have h2M_le : (2 * M : ℝ) ≤ (δB / 2) * (k : ℝ) := by
          have hab : 4 * ((M : ℝ) + 1) ≤ α * β := by
            have hle := le_max_right (8 / α) (4 * ((M : ℝ) + 1) / α)
            have : (4 * ((M : ℝ) + 1) / α) ≤ β := hle
            rw [div_le_iff₀ hα0] at this
            linarith only [this]
          linarith only [hab, hkd_ge]
        have hmono := probEvent_mono (subsetCardDist hkn) (fun T : SubsetCard n k =>
          fun hT : (T.1 ∩ B).card ≤ 2 * M =>
            le_trans (by exact_mod_cast hT : ((T.1 ∩ B).card : ℝ) ≤ (2 * M : ℝ)) h2M_le)
        have hc := probEvent_subset_inter_lower_chernoff hn hkn B hB_pos hB_lt
        have hexp2 : -(k : ℝ) * (δB / 8) ≤ -2 := by
          have hab8 : 8 ≤ α * β := by
            have hle := le_max_left (8 / α) (4 * ((M : ℝ) + 1) / α)
            have : 8 / α ≤ β := hle
            rw [div_le_iff₀ hα0] at this
            linarith only [this]
          linarith only [hkd_ge, hab8]
        have hexp_le_14 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.exp_neg, inv_eq_one_div,
            div_le_iff₀ (Real.exp_pos _)]
          have h12 : (4 : ℝ) ≤ Real.exp 2 := by
            have ha := Real.add_one_le_exp (1 : ℝ)
            have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            rw [hsq]; nlinarith only [ha]
          linarith only [h12]
        exact le_trans (le_trans hmono hc) (le_trans (Real.exp_le_exp.mpr hexp2) hexp_le_14)
      have hhoeff_B : probEvent (subsetCardDist hkn) (fun T => r + 1 ≤ (T.1 ∩ B).card) ≤
          (1 / 4 : ℝ) := by
        have hmono := probEvent_mono (subsetCardDist hkn)
          (E₁ := fun T : SubsetCard n k => r + 1 ≤ (T.1 ∩ B).card)
          (E₂ := fun T : SubsetCard n k => (1 / 2 : ℝ) * (k : ℝ) ≤ ((T.1 ∩ B).card : ℝ))
          fun T hT => by
            have hr_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ ((r + 1 : Nat) : ℝ) := by
              have : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp [k]; push_cast; ring
              push_cast; linarith only [this]
            exact le_trans hr_ge (by exact_mod_cast hT)
        have hu := probEvent_subset_inter_upper_hoeffding hn hkn B (δ₀ := 1 / 10) (γ := 1 / 2)
          (by norm_num) hB_hi_r (by norm_num) (by norm_num)
        have hexp_le : -2 * (1 / 2 - 1 / 10 : ℝ) ^ 2 * (k : ℝ) ≤ -2 := by
          have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 7 ≤ k)
          nlinarith only [hk7]
        have hexp_le_14 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.exp_neg, inv_eq_one_div,
            div_le_iff₀ (Real.exp_pos _)]
          have h12 : (4 : ℝ) ≤ Real.exp 2 := by
            have ha := Real.add_one_le_exp (1 : ℝ)
            have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            rw [hsq]; nlinarith only [ha]
          linarith only [h12]
        exact le_trans (le_trans hmono hu) (le_trans (Real.exp_le_exp.mpr hexp_le) hexp_le_14)
      have hgoodB_half : (1 / 2 : ℝ) ≤
          probEvent (subsetCardDist hkn)
            (fun T => 2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r) := by
        have hnot := probEvent_not (subsetCardDist hkn)
          (fun T : SubsetCard n k => 2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r)
        have hor : probEvent (subsetCardDist hkn)
            (fun T : SubsetCard n k => ¬(2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r)) ≤
            probEvent (subsetCardDist hkn) (fun T : SubsetCard n k => (T.1 ∩ B).card ≤ 2 * M) +
            probEvent (subsetCardDist hkn) (fun T : SubsetCard n k => r + 1 ≤ (T.1 ∩ B).card) := by
          refine le_trans (probEvent_mono (subsetCardDist hkn) (fun T hT => by omega))
            (probEvent_or_le (subsetCardDist hkn) _ _)
        linarith only [hnot, hor, hchern_B, hhoeff_B]
      have hmul_b : (M : ℝ) / (10 * Real.sqrt (k : ℝ)) ≤
          ((M : ℝ) / (5 * Real.sqrt (k : ℝ))) *
            probEvent (subsetCardDist hkn)
              (fun T => 2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r) := by
        calc (M : ℝ) / (10 * Real.sqrt (k : ℝ))
            = ((M : ℝ) / (5 * Real.sqrt (k : ℝ))) * (1 / 2) := by ring
          _ ≤ ((M : ℝ) / (5 * Real.sqrt (k : ℝ))) *
                probEvent (subsetCardDist hkn)
                  (fun T => 2 * M + 1 ≤ (T.1 ∩ B).card ∧ (T.1 ∩ B).card ≤ r) :=
              mul_le_mul_of_nonneg_left hgoodB_half (by positivity)
      exact le_trans (le_trans (add_le_add_right hmul_b (1 / 2)) hbias) hgood_mono
    have _ := subsetCard_nonempty hkn
    let ΩS := Fin k → SubsetCard n k
    let DS : ProbDist ΩS := unifProbDist ΩS
    have hfail_above : ∀ A : Assign n, (n : ℝ) / 2 + α * Real.sqrt (n : ℝ) < (hammingWeight A : ℝ) →
        probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A) ≤ ε₁ / 2 := by
      intro A hAw
      have ha_pos : 0 < α * Real.sqrt (n : ℝ) := mul_pos hα0 hsq_pos
      have hmajA : majN n A = true := by
        rw [majN_eq_true_iff]
        have hgt : (n : ℝ) / 2 < (hammingWeight A : ℝ) := by linarith only [hAw, ha_pos]
        have hnat : n < 2 * hammingWeight A := by
          exact_mod_cast (by linarith only [hgt] : (n : ℝ) < 2 * (hammingWeight A : ℝ))
        omega
      let f_A : SubsetCard n k → Bool := fun T => !(majOn T.1 A)
      let p_f : ℝ := probEvent (subsetCardDist hkn) (fun T => f_A T = true)
      have hp_eq : p_f = 1 - probEvent (subsetCardDist hkn) (fun T => majOn T.1 A = true) := by
        dsimp [p_f, f_A]
        rw [← probEvent_not (subsetCardDist hkn) (fun T => majOn T.1 A = true)]
        congr 1; funext T; cases majOn T.1 A <;> simp
      have hp_ub : p_f ≤ 1 / 2 - (M : ℝ) / (10 * Real.sqrt (k : ℝ)) := by
        linarith only [hp_eq, h_above_tail A hAw]
      have hp_nn : 0 ≤ p_f := probEvent_nonneg _ _
      have hprod := unifTuple_subsetProdBound (k := k) f_A
      have hhoeff := ik10_hoeffding_upper DS (fun i S => f_A (S i))
        (δ := p_f) (γ := 1 / 2) hp_nn
        (by linarith only [hp_ub, show (0 : ℝ) ≤ (M : ℝ) / (10 * Real.sqrt (k : ℝ)) by positivity])
        (by norm_num) hprod
      have hev : probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A) ≤
          probEvent DS (fun S => (1 / 2 : ℝ) * (k : ℝ) ≤ (hitCount (fun i S => f_A (S i)) S : ℝ)) := by
        refine probEvent_mono DS fun S hS => ?_
        have hS_false : (subsetTupleMaj2 S).eval A = false := by
          cases hc : (subsetTupleMaj2 S).eval A
          · rfl
          · exfalso; exact hS (by rw [hc, hmajA])
        have hlt_maj : (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true).card < r + 1 := by
          by_contra hge
          push Not at hge
          have htrue : (subsetTupleMaj2 S).eval A = true := by
            rw [subsetTupleMaj2_eval_iff]; omega
          rw [htrue] at hS_false; cases hS_false
        have hcomp : hitCount (fun i S => f_A (S i)) S +
            (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true).card = k := by
          have hdisj : Disjoint
              (Finset.univ.filter fun i : Fin k => !(majOn (S i).1 A) = true)
              (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            rw [Finset.mem_filter] at h1 h2
            cases h : majOn (S i).1 A <;> simp [h] at h1 h2
          have hun : (Finset.univ.filter fun i : Fin k => !(majOn (S i).1 A) = true) ∪
              (Finset.univ.filter fun i : Fin k => majOn (S i).1 A = true) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases majOn (S i).1 A <;> simp
          have heq_f : hitSet (fun i S => f_A (S i)) S =
              Finset.univ.filter fun i : Fin k => !(majOn (S i).1 A) = true := by
            ext i; simp [hitSet, f_A]
          unfold hitCount
          rw [heq_f, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        have hge_nat : r + 1 ≤ hitCount (fun i S => f_A (S i)) S := by omega
        have hkr_2 : (1 / 2 : ℝ) * (k : ℝ) ≤ ((r + 1 : Nat) : ℝ) := by
          have : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp [k]; push_cast; ring
          push_cast; linarith only [this]
        exact le_trans hkr_2 (by exact_mod_cast hge_nat)
      have hexp_gap : -2 * (1 / 2 - p_f) ^ 2 * (k : ℝ) ≤ -((M : ℝ) ^ 2) / 50 := by
        have hgap : (M : ℝ) / (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2 - p_f := by linarith only [hp_ub]
        have hsq : ((M : ℝ) / (10 * Real.sqrt (k : ℝ))) ^ 2 ≤ (1 / 2 - p_f) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by
              linarith only [hgap, show (0 : ℝ) ≤ (M : ℝ) / (10 * Real.sqrt (k : ℝ)) by positivity])]
            exact hgap)
        have hid : 2 * ((M : ℝ) / (10 * Real.sqrt (k : ℝ))) ^ 2 * (k : ℝ) = (M : ℝ) ^ 2 / 50 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
          field_simp [hk_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
          (Nat.cast_nonneg k)
        linarith only [hmul, hid]
      exact le_trans (le_trans hev hhoeff) (le_trans (Real.exp_le_exp.mpr hexp_gap) hexp_M)
    have hfail_tail : ∀ A : Assign n,
        α * Real.sqrt (n : ℝ) < |(hammingWeight A : ℝ) - (n : ℝ) / 2| →
        probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A) ≤ ε₁ / 2 := by
      intro A hAw
      rcases le_or_gt ((n : ℝ) / 2) (hammingWeight A : ℝ) with hge | hlt
      · rw [abs_of_nonneg (by linarith only [hge])] at hAw
        exact hfail_above A (by linarith only [hAw])
      · rw [abs_of_neg (by linarith only [hlt])] at hAw
        have hcomp_gt : (n : ℝ) / 2 + α * Real.sqrt (n : ℝ) < (hammingWeight (compAssign A) : ℝ) := by
          have hsum := hammingWeight_compAssign A
          have hsum_r : (hammingWeight (compAssign A) : ℝ) + (hammingWeight A : ℝ) = (n : ℝ) := by
            exact_mod_cast hsum
          linarith only [hsum_r, hAw]
        have hmaj_false : majN n A = false := by
          unfold majN; rw [decide_eq_false_iff_not, not_le]
          have hnat : 2 * hammingWeight A < n := by
            exact_mod_cast (by linarith only [hlt] : 2 * (hammingWeight A : ℝ) < (n : ℝ))
          omega
        have hmaj_comp : majN n (compAssign A) = true := by
          rw [majN_eq_true_iff]
          have hsum := hammingWeight_compAssign A
          have hnat : 2 * hammingWeight A < n := by
            exact_mod_cast (by linarith only [hlt] : 2 * (hammingWeight A : ℝ) < (n : ℝ))
          omega
        have hcongr : probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A) =
            probEvent DS (fun S => (subsetTupleMaj2 S).eval (compAssign A) ≠ majN n (compAssign A)) := by
          congr 1; funext S
          rw [subsetTupleMaj2_eval_compAssign hk_odd S A, hmaj_false, hmaj_comp]
          cases (subsetTupleMaj2 S).eval A <;> simp
        rw [hcongr]
        exact hfail_above (compAssign A) hcomp_gt
    -- Swap expectation over `(S, A)` by Fubini to extract a deterministic circuit `S`.
    let errInd : ΩS → Assign n → ℝ := fun S A =>
      if (subsetTupleMaj2 S).eval A ≠ majN n A then 1 else 0
    have hfubini :
        expect DS (fun S => probEvent (unifAssignDist n)
            (fun A => (subsetTupleMaj2 S).eval A ≠ majN n A)) =
          expect (unifAssignDist n) (fun A => probEvent DS
            (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A)) := by
      unfold expect probEvent
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    let Mid : Finset (Assign n) := Finset.univ.filter fun A : Assign n =>
      |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)
    have hMid_prob : probEvent (unifAssignDist n)
        (fun A => |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)) ≤ ε₁ / 2 := by
      have hm := probEvent_middle_layers_le hn hα0.le
      have h2a : 2 * α = ε₁ / 4 := by dsimp [α]; ring
      linarith only [hm, h2a, hinv_sqrt]
    have hsum_le : expect (unifAssignDist n) (fun A => probEvent DS
        (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A)) ≤ ε₁ := by
      unfold expect
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Assign n))
        (fun A : Assign n => |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ))
        (fun A => (unifAssignDist n).p A *
          probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A))
      have h1 : ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
            |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)),
            (unifAssignDist n).p A *
              probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A) ≤
          ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
            |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)),
            (unifAssignDist n).p A := by
        refine Finset.sum_le_sum fun A _ => ?_
        exact mul_le_of_le_one_right ((unifAssignDist n).nonneg A) (probEvent_le_one DS _)
      have h1' : (∑ A ∈ Finset.univ.filter (fun A : Assign n =>
            |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)),
            (unifAssignDist n).p A) ≤ ε₁ / 2 := by
        have hp : probEvent (unifAssignDist n)
            (fun A => |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)) =
            ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
              |(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ)),
              (unifAssignDist n).p A := by
          unfold probEvent; rw [← Finset.sum_filter]
        linarith only [hp, hMid_prob]
      have h2 : ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
            ¬(|(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ))),
            (unifAssignDist n).p A *
              probEvent DS (fun S => (subsetTupleMaj2 S).eval A ≠ majN n A) ≤
          ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
            ¬(|(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ))),
            (unifAssignDist n).p A * (ε₁ / 2) := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hgt : α * Real.sqrt (n : ℝ) < |(hammingWeight A : ℝ) - (n : ℝ) / 2| :=
          lt_of_not_ge (Finset.mem_filter.mp hA).2
        exact mul_le_mul_of_nonneg_left (hfail_tail A hgt) ((unifAssignDist n).nonneg A)
      have h2' : ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
            ¬(|(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ))),
            (unifAssignDist n).p A * (ε₁ / 2) ≤ ε₁ / 2 := by
        rw [← Finset.sum_mul]
        have hs : ∑ A ∈ Finset.univ.filter (fun A : Assign n =>
              ¬(|(hammingWeight A : ℝ) - (n : ℝ) / 2| ≤ α * Real.sqrt (n : ℝ))),
              (unifAssignDist n).p A ≤ ∑ A : Assign n, (unifAssignDist n).p A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun A _ _ => (unifAssignDist n).nonneg A
        rw [(unifAssignDist n).sum_one] at hs
        exact mul_le_of_le_one_left (by positivity) hs
      linarith only [hsplit, h1, h1', h2, h2']
    obtain ⟨S, hS_le⟩ := exists_le_expect DS (fun S =>
      probEvent (unifAssignDist n) (fun A => (subsetTupleMaj2 S).eval A ≠ majN n A))
    rw [hfubini] at hS_le
    exact ⟨k, hk1, hk_le_C, subsetTupleMaj2 S, le_trans (le_trans hS_le hsum_le) hε₁_le⟩

end Theorem6

/-!
## 3. Theorem 7: `Ω_ε(n^{1/2})` Lower Bound on `MAJ_k ∘ MAJ_k` (`[KP17-E4]`)

If `C : MajDepth2 n k` computes `MAJ_n` with uniform hypercube error at most `ε ≤ 1/3`, then `C`
must read at least `Ω_ε(n)` variables, hence `k ≥ Ω_ε(n^{1/2})` (`theorem7_majDepth2_corr_lb` and
`theorem7_majDepth2_corr_lb_pos`). Note `[KP17-E4]`: retaining factor `2` in the two-sided
Hoeffding bound (Lemma 1) and noting that `C.eval (A ⊔ B) = C.eval (¬A ⊔ B)` fixes the error
lower bound to `(1/2) * (1 - ε / 10)^2 > ε` for all `0 < ε ≤ 1/3` (since `C` errs on at least
one of `(A, B)` and `(¬A, B)` rather than both).
-/

section Theorem7

private theorem hammingWeight_split_combine {n r u : Nat} (R : Finset (Fin n))
    (eR : Fin r ≃ R) (eU : Fin u ≃ (Finset.univ \ R : Finset (Fin n)))
    (AU : Assign u) (B : Assign r) :
    let combine : Assign n := fun i =>
      if hi : i ∈ R then B (eR.symm ⟨i, hi⟩)
      else AU (eU.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    hammingWeight combine = hammingWeight AU + hammingWeight B := by
  intro combine
  unfold hammingWeight
  have hpart :
      (Finset.univ.filter fun i : Fin n => combine i = true) =
        (Finset.univ.filter fun j : Fin u => AU j = true).image (fun j => (eU j).1) ∪
          (Finset.univ.filter fun j : Fin r => B j = true).image (fun j => (eR j).1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hi
      by_cases hR : i ∈ R
      · right
        have hB : B (eR.symm ⟨i, hR⟩) = true := by simpa [combine, hR] using hi
        exact ⟨eR.symm ⟨i, hR⟩, hB, by simp⟩
      · left
        have hA : AU (eU.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hR⟩⟩) = true := by
          simpa [combine, hR] using hi
        exact ⟨eU.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hR⟩⟩, hA, by simp⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · have hnot : (eU j).1 ∉ R := (Finset.mem_sdiff.mp (eU j).2).2
        simp only [combine, hnot, ↓reduceDIte]
        have hsub : (⟨(eU j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ :
            (Finset.univ \ R : Finset (Fin n))) = eU j := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
        exact hj
      · have hmem : (eR j).1 ∈ R := (eR j).2
        simp only [combine, hmem, ↓reduceDIte]
        have hsub : (⟨(eR j).1, hmem⟩ : R) = eR j := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
        exact hj
  have hdisj : Disjoint
      ((Finset.univ.filter fun j : Fin u => AU j = true).image (fun j => (eU j).1))
      ((Finset.univ.filter fun j : Fin r => B j = true).image (fun j => (eR j).1)) := by
    rw [Finset.disjoint_left]
    intro x hxU hxR
    rcases Finset.mem_image.mp hxU with ⟨ju, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨jr, _, heq⟩
    have hnot : (eU ju).1 ∉ R := (Finset.mem_sdiff.mp (eU ju).2).2
    have hmem : (eU ju).1 ∈ R := by rw [← heq]; exact (eR jr).2
    exact hnot hmem
  have hinjU : Function.Injective (fun j : Fin u => (eU j).1) :=
    fun a b h => eU.injective (Subtype.ext h)
  have hinjR : Function.Injective (fun j : Fin r => (eR j).1) :=
    fun a b h => eR.injective (Subtype.ext h)
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinjU, Finset.card_image_of_injective _ hinjR]

/-- **KP17 Theorem 7 (Explicit Constant Lower Bound for Large `n`):**
For every `0 < ε ≤ 1 / 3`, there exist `α > 0` and `N₀ : Nat` such that every depth-2 majority
circuit `C : MajDepth2 n k` (`n ≥ N₀`) approximating `MAJ_n` on at least a `1 - ε` fraction of
`{0,1}^n` satisfies `α * √n ≤ k` (covering all `k ≥ 0`, bypassing the finite constant-circuit
anomaly at `n = 2, 4, k = 0` where `1/4 ≤ 1/3` and `5/16 ≤ 1/3`). -/
theorem theorem7_majDepth2_corr_lb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : Nat, ∀ {n k : Nat}, N₀ ≤ n →
      ∀ (C : MajDepth2 n k),
        probEvent (unifAssignDist n) (fun A => C.eval A ≠ majN n A) ≤ ε →
        α * Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
  have hE4_lb : ε < (1 / 2 : ℝ) * (1 - ε / 10) ^ 2 := by nlinarith only [hε0, hε1]
  let t : ℝ := Real.sqrt (Real.log (20 / ε) / 2 + 1)
  have h20_gt1 : (1 : ℝ) < 20 / ε := by
    rw [one_lt_div hε0]; linarith only [hε1]
  have hlog_pos : 0 < Real.log (20 / ε) := Real.log_pos h20_gt1
  have ht_sq : t ^ 2 = Real.log (20 / ε) / 2 + 1 :=
    Real.sq_sqrt (by linarith only [hlog_pos])
  have ht1 : 1 ≤ t := by
    have ht1_sq : (1 : ℝ) ^ 2 ≤ t ^ 2 := by linarith only [ht_sq, hlog_pos]
    exact le_of_sq_le_sq ht1_sq (Real.sqrt_nonneg _)
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hexp_t : 2 * Real.exp (-2 * t ^ 2) ≤ ε / 10 := by
    have hpow : -2 * t ^ 2 = -Real.log (20 / ε) - 2 := by linarith only [ht_sq]
    have hlog_eq : Real.exp (-Real.log (20 / ε)) = ε / 20 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hexp_m2 : Real.exp (-2 : ℝ) ≤ 1 := by
      rw [Real.exp_neg, inv_le_one_iff₀]
      right
      have ha := Real.add_one_le_exp (2 : ℝ)
      linarith only [ha]
    rw [hpow, show -Real.log (20 / ε) - 2 = -Real.log (20 / ε) + (-2 : ℝ) by ring,
      Real.exp_add, hlog_eq]
    nlinarith only [hexp_m2, hε0]
  let α : ℝ := min (1 / 4 : ℝ) (ε / (100 * t))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_quarter : α ≤ 1 / 4 := min_le_left _ _
  have hα_t : α ≤ ε / (100 * t) := min_le_right _ _
  have h4αt : (8 / 3 : ℝ) * α * t ≤ ε / 20 := by
    have hmul : 100 * (α * t) ≤ ε := by
      calc 100 * (α * t) = α * (100 * t) := by ring
        _ ≤ ε := (le_div_iff₀ (by positivity)).mp hα_t
    calc (8 / 3 : ℝ) * α * t
        = (8 / 300 : ℝ) * (100 * (α * t)) := by ring
      _ ≤ (8 / 300 : ℝ) * ε := by nlinarith only [hmul]
      _ ≤ ε / 20 := by linarith only [hε0]
  let N₀ : Nat := Nat.ceil ((80 / (3 * ε)) ^ 2) + 16
  refine ⟨α, hα_pos, N₀, fun {n k} hnN₀ C herr => ?_⟩
  by_contra hlt_k
  push Not at hlt_k
  have hn16 : 16 ≤ n := le_trans (by omega : 16 ≤ N₀) hnN₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hN₀_bd : (80 / (3 * ε)) ^ 2 ≤ (n : ℝ) := by
    have hc := Nat.le_ceil ((80 / (3 * ε)) ^ 2)
    have hle : (Nat.ceil ((80 / (3 * ε)) ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((80 / (3 * ε)) ^ 2) ≤ n)
    linarith only [hc, hle]
  have hinv_n : (4 / 3 : ℝ) / Real.sqrt (n : ℝ) ≤ ε / 20 := by
    have h80_le : 80 / (3 * ε) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 80 / (3 * ε))]
      exact Real.sqrt_le_sqrt hN₀_bd
    have hdiv : (4 / 3 : ℝ) / Real.sqrt (n : ℝ) ≤ (4 / 3 : ℝ) / (80 / (3 * ε)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h80_le
    have hid : (4 / 3 : ℝ) / (80 / (3 * ε)) = ε / 20 := by
      field_simp [hε0.ne']; ring
    linarith only [hdiv, hid]
  -- Partition `Fin n` into `R = C.readVars` (`r = |R|`) and `U = Finset.univ \ R` (`u = |U|`).
  let R : Finset (Fin n) := C.readVars
  let U : Finset (Fin n) := Finset.univ \ R
  let r : Nat := R.card
  let u : Nat := U.card
  have hru : r + u = n := by
    dsimp [r, u, U]
    have hle : R.card ≤ n := by
      calc R.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ R
        _ = n := Finset.card_fin n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  have hr_le_k2 : (r : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hc : r ≤ k * k := C.readVars_card_le
    have hc' : (r : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hc
    linarith only [hc', show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
  have hk2_lt : (k : ℝ) ^ 2 < α ^ 2 * (n : ℝ) := by
    have hk_sq : (k : ℝ) ^ 2 < (α * Real.sqrt (n : ℝ)) ^ 2 := by
      exact sq_lt_sq' (by nlinarith only [hα_pos, hsqn_pos]) hlt_k
    have hid : (α * Real.sqrt (n : ℝ)) ^ 2 = α ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    linarith only [hk_sq, hid]
  have hr_lt_α2n : (r : ℝ) < α ^ 2 * (n : ℝ) := lt_of_le_of_lt hr_le_k2 hk2_lt
  have hα2_le : α ^ 2 ≤ 1 / 16 := by nlinarith only [hα_pos, hα_quarter]
  have hu_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (u : ℝ) := by
    have hr_le_n16 : (r : ℝ) ≤ (n : ℝ) / 16 := by nlinarith only [hr_lt_α2n, hα2_le, hn_pos]
    have hru_r : (r : ℝ) + (u : ℝ) = (n : ℝ) := by exact_mod_cast hru
    linarith only [hr_le_n16, hru_r]
  let eR : Fin r ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe]; rfl)
  let eU : Fin u ≃ (Finset.univ \ R : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe]; rfl)
  let combine : Assign u → Assign r → Assign n := fun AU B i =>
    if hi : i ∈ R then B (eR.symm ⟨i, hi⟩)
    else AU (eU.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  let splitEquiv : Assign u × Assign r ≃ Assign n :=
    { toFun := fun p => combine p.1 p.2
      invFun := fun A => (fun j => A (eU j).1, fun j => A (eR j).1)
      left_inv := fun p => by
        rcases p with ⟨AU, B⟩
        apply Prod.ext
        · funext j
          have hnot : (eU j).1 ∉ R := (Finset.mem_sdiff.mp (eU j).2).2
          simp only [combine, hnot, ↓reduceDIte]
          have hsub : (⟨(eU j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ :
              (Finset.univ \ R : Finset (Fin n))) = eU j := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
        · funext j
          have hmem : (eR j).1 ∈ R := (eR j).2
          simp only [combine, hmem, ↓reduceDIte]
          have hsub : (⟨(eR j).1, hmem⟩ : R) = eR j := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun A => by
        funext i
        by_cases hi : i ∈ R
        · simp only [combine, hi, ↓reduceDIte, Equiv.apply_symm_apply]
        · simp only [combine, hi, ↓reduceDIte, Equiv.apply_symm_apply] }
  let β : ℝ := α * t
  let L : ℝ := β * Real.sqrt (n : ℝ)
  have hL_pos : 0 < L := by dsimp [L, β]; positivity
  -- Good sets `CR` (balanced on `R`) and `FU` (unbalanced on `U`).
  let CR : Finset (Assign r) := Finset.univ.filter fun B : Assign r =>
    |(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L
  let FU : Finset (Assign u) := Finset.univ.filter fun AU : Assign u =>
    L < |(hammingWeight AU : ℝ) - (u : ℝ) / 2|
  -- Upper bound `Pr[B ∉ CR] ≤ ε / 10` via two-sided Hoeffding (`Lemma 1`).
  have hFR_le : probEvent (unifAssignDist r)
      (fun B => ¬(|(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L)) ≤ ε / 10 := by
    by_cases hrL : (r : ℝ) / 2 < L
    · have hempty : (Finset.univ.filter fun B : Assign r =>
          ¬(|(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B _ hB
        have hle : hammingWeight B ≤ r := hammingWeight_le B
        have hle_r : (hammingWeight B : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
        have hw0 : (0 : ℝ) ≤ (hammingWeight B : ℝ) := Nat.cast_nonneg _
        have habs : |(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ (r : ℝ) / 2 :=
          abs_sub_le_iff.mpr ⟨by linarith only [hle_r], by linarith only [hw0]⟩
        exact hB (le_trans habs hrL.le)
      unfold probEvent
      simp only [← Finset.sum_filter, hempty, Finset.sum_empty]
      positivity
    · push Not at hrL
      have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hL_pos, hrL]
      let η : ℝ := L / (r : ℝ)
      have hη0 : 0 ≤ η := div_nonneg hL_pos.le hr_pos.le
      have hη1 : η ≤ 1 / 2 := (div_le_iff₀ hr_pos).mpr (by linarith only [hrL])
      have hsub_ev : ∀ B : Assign r,
          ¬(|(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L) →
          η * (r : ℝ) ≤ |(hammingWeight B : ℝ) - ((1 : ℝ) / 2) * (r : ℝ)| := by
        intro B hB
        have hlt : L < |(hammingWeight B : ℝ) - (r : ℝ) / 2| := lt_of_not_ge hB
        have hEq1 : η * (r : ℝ) = L := div_mul_cancel₀ L hr_pos.ne'
        have hEq2 : ((1 : ℝ) / 2) * (r : ℝ) = (r : ℝ) / 2 := by ring
        rw [hEq1, hEq2]
        exact hlt.le
      have hprob := le_trans (probEvent_mono (unifAssignDist r) hsub_ev)
        (lemma1_unifAssign_two_sided r hη0 hη1)
      have hexp_le : 2 * Real.exp (-2 * η ^ 2 * (r : ℝ)) ≤ 2 * Real.exp (-2 * t ^ 2) := by
        have hsq_id : η ^ 2 * (r : ℝ) = β ^ 2 * (n : ℝ) / (r : ℝ) := by
          dsimp [η, L]
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hr_pos.ne']
        have ht_id : β ^ 2 * (n : ℝ) / (α ^ 2 * (n : ℝ)) = t ^ 2 := by
          dsimp [β]
          field_simp [hα_pos.ne', hn_pos.ne']
        have hcmp : t ^ 2 ≤ η ^ 2 * (r : ℝ) := by
          rw [hsq_id, ← ht_id]
          exact div_le_div_of_nonneg_left (by positivity) hr_pos hr_lt_α2n.le
        have hmul := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hcmp] : -2 * η ^ 2 * (r : ℝ) ≤ -2 * t ^ 2))
          (by norm_num : (0 : ℝ) ≤ 2)
        exact hmul
      exact le_trans hprob (le_trans hexp_le hexp_t)
  have hCR_card : (1 - ε / 10) * (2 : ℝ) ^ r ≤ (CR.card : ℝ) := by
    have hnot : probEvent (unifAssignDist r)
        (fun B => ¬(|(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L)) =
        1 - probEvent (unifAssignDist r)
          (fun B => |(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L) :=
      probEvent_not (unifAssignDist r) _
    have hprob_CR : 1 - ε / 10 ≤
        probEvent (unifAssignDist r) (fun B => |(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L) := by
      linarith only [hnot, hFR_le]
    rw [probEvent_unifAssign_eq_card_div] at hprob_CR
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)).mp hprob_CR
  -- Upper bound `CU` (`= Assign u \ FU`) using `card_filter_hammingWeight_close_le`.
  have hCU_le : probEvent (unifAssignDist u)
      (fun AU => |(hammingWeight AU : ℝ) - (u : ℝ) / 2| ≤ L) ≤ ε / 10 := by
    rw [probEvent_unifAssign_eq_card_div]
    have hcard := card_filter_hammingWeight_close_le u hL_pos.le
    have hsq_u : (3 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt ((u : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) * Real.sqrt (n : ℝ))]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      linarith only [hu_ge]
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    have hsq_u_pos : 0 < Real.sqrt ((u : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiv1 : ((Finset.univ.filter fun AU : Assign u =>
          |(hammingWeight AU : ℝ) - (u : ℝ) / 2| ≤ L).card : ℝ) / (2 : ℝ) ^ u ≤
        (2 * L + 1) / Real.sqrt ((u : ℝ) + 1) := by
      have hc' := div_le_div_of_nonneg_right hcard h2u_pos.le
      have hid : (2 * L + 1) * ((2 : ℝ) ^ u / Real.sqrt ((u : ℝ) + 1)) / (2 : ℝ) ^ u =
          (2 * L + 1) / Real.sqrt ((u : ℝ) + 1) := by field_simp [h2u_pos.ne']
      linarith only [hc', hid]
    have hdiv2 : (2 * L + 1) / Real.sqrt ((u : ℝ) + 1) ≤
        (2 * L + 1) / ((3 / 4 : ℝ) * Real.sqrt (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_u
    have hid2 : (2 * L + 1) / ((3 / 4 : ℝ) * Real.sqrt (n : ℝ)) =
        (8 / 3 : ℝ) * α * t + (4 / 3 : ℝ) / Real.sqrt (n : ℝ) := by
      dsimp [L, β]
      field_simp [hsqn_pos.ne']; ring
    linarith only [hdiv1, hdiv2, hid2, h4αt, hinv_n]
  have hFU_card : (1 - ε / 10) * (2 : ℝ) ^ u ≤ (FU.card : ℝ) := by
    have hnot : probEvent (unifAssignDist u)
        (fun AU => L < |(hammingWeight AU : ℝ) - (u : ℝ) / 2|) =
        1 - probEvent (unifAssignDist u)
          (fun AU => |(hammingWeight AU : ℝ) - (u : ℝ) / 2| ≤ L) := by
      rw [← probEvent_not (unifAssignDist u) (fun AU => |(hammingWeight AU : ℝ) - (u : ℝ) / 2| ≤ L)]
      unfold probEvent; congr 1; funext AU
      have hp : (L < |(hammingWeight AU : ℝ) - (u : ℝ) / 2|) ↔
          ¬(|(hammingWeight AU : ℝ) - (u : ℝ) / 2| ≤ L) := not_le.symm
      simp only [hp]
    have hprob_FU : 1 - ε / 10 ≤
        probEvent (unifAssignDist u)
          (fun AU => L < |(hammingWeight AU : ℝ) - (u : ℝ) / 2|) := by
      linarith only [hnot, hCU_le]
    rw [probEvent_unifAssign_eq_card_div] at hprob_FU
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ u)).mp hprob_FU
  -- Pair `(AU, B)` with `(compAssign AU, B)` for `AU ∈ FU`, `B ∈ CR`.
  have hpair_err : ∀ AU ∈ FU, ∀ B ∈ CR,
      (1 : ℝ) ≤
        (if C.eval (combine AU B) ≠ majN n (combine AU B) then (1 : ℝ) else 0) +
        (if C.eval (combine (compAssign AU) B) ≠ majN n (combine (compAssign AU) B) then 1 else 0) := by
    intro AU hAU B hB
    have hAU' : L < |(hammingWeight AU : ℝ) - (u : ℝ) / 2| := (Finset.mem_filter.mp hAU).2
    have hB' : |(hammingWeight B : ℝ) - (r : ℝ) / 2| ≤ L := (Finset.mem_filter.mp hB).2
    have hB_bounds := abs_le.mp hB'
    have hC_eq : C.eval (combine AU B) = C.eval (combine (compAssign AU) B) := by
      refine C.eval_congr_readVars fun i hi => ?_
      have hiR : i ∈ R := hi
      simp only [combine, hiR, ↓reduceDIte]
    have hw1 : hammingWeight (combine AU B) = hammingWeight AU + hammingWeight B :=
      hammingWeight_split_combine R eR eU AU B
    have hw2 : hammingWeight (combine (compAssign AU) B) =
        hammingWeight (compAssign AU) + hammingWeight B :=
      hammingWeight_split_combine R eR eU (compAssign AU) B
    have hcomp_sum := hammingWeight_compAssign AU
    have hmaj_ne : majN n (combine AU B) ≠ majN n (combine (compAssign AU) B) := by
      have hw1_r : (hammingWeight (combine AU B) : ℝ) =
          (hammingWeight AU : ℝ) + (hammingWeight B : ℝ) := by exact_mod_cast hw1
      have hw2_r : (hammingWeight (combine (compAssign AU) B) : ℝ) =
          (u : ℝ) - (hammingWeight AU : ℝ) + (hammingWeight B : ℝ) := by
        have hcomp_r : (hammingWeight (compAssign AU) : ℝ) + (hammingWeight AU : ℝ) = (u : ℝ) := by
          exact_mod_cast hcomp_sum
        have hw2' : (hammingWeight (combine (compAssign AU) B) : ℝ) =
            (hammingWeight (compAssign AU) : ℝ) + (hammingWeight B : ℝ) := by exact_mod_cast hw2
        linarith only [hw2', hcomp_r]
      have hru_r : (r : ℝ) + (u : ℝ) = (n : ℝ) := by exact_mod_cast hru
      rcases lt_abs.mp hAU' with hhi | hlo
      · have h1_gt : (n : ℝ) < 2 * (hammingWeight (combine AU B) : ℝ) := by
          linarith only [hw1_r, hB_bounds.1, hhi, hru_r]
        have h2_lt : 2 * (hammingWeight (combine (compAssign AU) B) : ℝ) < (n : ℝ) := by
          linarith only [hw2_r, hB_bounds.2, hhi, hru_r]
        have hn1 : n < 2 * hammingWeight (combine AU B) := by exact_mod_cast h1_gt
        have hn2 : 2 * hammingWeight (combine (compAssign AU) B) < n := by exact_mod_cast h2_lt
        have hm1 : majN n (combine AU B) = true := by
          unfold majN; rw [decide_eq_true_eq]; omega
        have hm2 : majN n (combine (compAssign AU) B) = false := by
          unfold majN; rw [decide_eq_false_iff_not]; omega
        rw [hm1, hm2]; decide
      · have h1_lt : 2 * (hammingWeight (combine AU B) : ℝ) < (n : ℝ) := by
          linarith only [hw1_r, hB_bounds.2, hlo, hru_r]
        have h2_gt : (n : ℝ) < 2 * (hammingWeight (combine (compAssign AU) B) : ℝ) := by
          linarith only [hw2_r, hB_bounds.1, hlo, hru_r]
        have hn1 : 2 * hammingWeight (combine AU B) < n := by exact_mod_cast h1_lt
        have hn2 : n < 2 * hammingWeight (combine (compAssign AU) B) := by exact_mod_cast h2_gt
        have hm1 : majN n (combine AU B) = false := by
          unfold majN; rw [decide_eq_false_iff_not]; omega
        have hm2 : majN n (combine (compAssign AU) B) = true := by
          unfold majN; rw [decide_eq_true_eq]; omega
        rw [hm1, hm2]; decide
    by_cases h1 : C.eval (combine AU B) = majN n (combine AU B)
    · by_cases h2 : C.eval (combine (compAssign AU) B) = majN n (combine (compAssign AU) B)
      · exact False.elim (hmaj_ne (h1.symm.trans (hC_eq.trans h2)))
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  -- Sum the error indicator over `FU` and `CR` and compare with `2 * ∑ A, err A`.
  let errI : Assign n → ℝ := fun A => if C.eval A ≠ majN n A then (1 : ℝ) else 0
  have herrI_nonneg : ∀ A, 0 ≤ errI A := fun A => by dsimp [errI]; split_ifs <;> norm_num
  have hsum_lower : (FU.card : ℝ) * (CR.card : ℝ) ≤
      (∑ AU ∈ FU, ∑ B ∈ CR, errI (combine AU B)) +
        (∑ AU ∈ FU, ∑ B ∈ CR, errI (combine (compAssign AU) B)) := by
    have hpt : (FU.card : ℝ) * (CR.card : ℝ) ≤
        ∑ AU ∈ FU, ∑ B ∈ CR, (errI (combine AU B) + errI (combine (compAssign AU) B)) := by
      calc (FU.card : ℝ) * (CR.card : ℝ)
          = ∑ _AU ∈ FU, ∑ _B ∈ CR, (1 : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ ∑ AU ∈ FU, ∑ B ∈ CR, (errI (combine AU B) + errI (combine (compAssign AU) B)) := by
              refine Finset.sum_le_sum fun AU hAU => Finset.sum_le_sum fun B hB => ?_
              exact hpair_err AU hAU B hB
    have hsplit :
        (∑ AU ∈ FU, ∑ B ∈ CR, (errI (combine AU B) + errI (combine (compAssign AU) B))) =
          (∑ AU ∈ FU, ∑ B ∈ CR, errI (combine AU B)) +
            (∑ AU ∈ FU, ∑ B ∈ CR, errI (combine (compAssign AU) B)) := by
      simp_rw [Finset.sum_add_distrib]
    linarith only [hpt, hsplit]
  have hsum_all : ∑ AU : Assign u, ∑ B : Assign r, errI (combine AU B) =
      ∑ A : Assign n, errI A := by
    calc (∑ AU : Assign u, ∑ B : Assign r, errI (combine AU B))
        = ∑ p : Assign u × Assign r, errI (combine p.1 p.2) :=
            (Fintype.sum_prod_type (fun p : Assign u × Assign r => errI (combine p.1 p.2))).symm
      _ = ∑ p : Assign u × Assign r, errI (splitEquiv p) := rfl
      _ = ∑ A : Assign n, errI A := Equiv.sum_comp splitEquiv errI
  let compEquiv : Equiv.Perm (Assign u) :=
    { toFun := compAssign
      invFun := compAssign
      left_inv := fun A => by funext i; simp [compAssign]
      right_inv := fun A => by funext i; simp [compAssign] }
  have hsum_comp : ∑ AU : Assign u, ∑ B : Assign r, errI (combine (compAssign AU) B) =
      ∑ A : Assign n, errI A := by
    calc (∑ AU : Assign u, ∑ B : Assign r, errI (combine (compAssign AU) B))
        = ∑ AU : Assign u, ∑ B : Assign r, errI (combine (compEquiv AU) B) := by
            refine Finset.sum_congr rfl fun AU _ => Finset.sum_congr rfl fun B _ => ?_
            rfl
      _ = ∑ AU : Assign u, ∑ B : Assign r, errI (combine AU B) :=
            Equiv.sum_comp compEquiv (fun AU => ∑ B : Assign r, errI (combine AU B))
      _ = ∑ A : Assign n, errI A := hsum_all
  have hsub1 : ∑ AU ∈ FU, ∑ B ∈ CR, errI (combine AU B) ≤ ∑ A : Assign n, errI A := by
    rw [← hsum_all]
    refine le_trans (Finset.sum_le_sum fun AU _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ => herrI_nonneg _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun AU _ _ =>
      Finset.sum_nonneg fun B _ => herrI_nonneg _
  have hsub2 : ∑ AU ∈ FU, ∑ B ∈ CR, errI (combine (compAssign AU) B) ≤ ∑ A : Assign n, errI A := by
    rw [← hsum_comp]
    refine le_trans (Finset.sum_le_sum fun AU _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ => herrI_nonneg _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun AU _ _ =>
      Finset.sum_nonneg fun B _ => herrI_nonneg _
  have hsum_A : ∑ A : Assign n, errI A =
      (2 : ℝ) ^ n * probEvent (unifAssignDist n) (fun A => C.eval A ≠ majN n A) := by
    rw [probEvent_unifAssign_eq_card_div]
    have hcard_eq : (∑ A : Assign n, errI A) =
        ((Finset.univ.filter fun A : Assign n => C.eval A ≠ majN n A).card : ℝ) := by
      dsimp [errI]
      simp only [Finset.sum_ite_mem, Finset.sum_boole, Finset.univ_inter]
    rw [hcard_eq]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [h2n_pos.ne']
  have hprod_lb : (1 - ε / 10) ^ 2 * (2 : ℝ) ^ n ≤ (FU.card : ℝ) * (CR.card : ℝ) := by
    have h2n_eq : (2 : ℝ) ^ u * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
      rw [← pow_add, show u + r = n by omega]
    have h1e : 0 ≤ 1 - ε / 10 := by linarith only [hε1]
    have hmul := mul_le_mul hFU_card hCR_card (mul_nonneg h1e (by positivity)) (by positivity)
    rw [show ((1 - ε / 10) * (2 : ℝ) ^ u) * ((1 - ε / 10) * (2 : ℝ) ^ r) =
      (1 - ε / 10) ^ 2 * (2 : ℝ) ^ n by rw [← h2n_eq]; ring] at hmul
    exact hmul
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfinal_le : (1 - ε / 10) ^ 2 * (2 : ℝ) ^ n ≤ 2 * ((2 : ℝ) ^ n * ε) := by
    have herr_mul := mul_le_mul_of_nonneg_left herr h2n_pos.le
    linarith only [hprod_lb, hsum_lower, hsub1, hsub2, hsum_A, herr_mul]
  have hfinal : (1 / 2 : ℝ) * (1 - ε / 10) ^ 2 ≤ ε := by
    have hc := div_le_div_of_nonneg_right hfinal_le (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ n by positivity)
    have hL : (1 - ε / 10) ^ 2 * (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n) = (1 / 2 : ℝ) * (1 - ε / 10) ^ 2 := by
      field_simp [h2n_pos.ne']
    have hR : 2 * ((2 : ℝ) ^ n * ε) / (2 * (2 : ℝ) ^ n) = ε := by
      field_simp [h2n_pos.ne']
    linarith only [hc, hL, hR]
  exact not_lt_of_ge hfinal hE4_lb

/-- **KP17 Theorem 7 (Positive `k ≥ 1` All-`n` Form):**
For every `0 < ε ≤ 1 / 3`, there exists `α > 0` such that for ALL `1 ≤ n` and `1 ≤ k`, every
depth-2 majority circuit `C : MajDepth2 n k` with error at most `ε` satisfies `α * √n ≤ k`. -/
theorem theorem7_majDepth2_corr_lb_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    ∃ α : ℝ, 0 < α ∧ ∀ {n k : Nat}, 1 ≤ n → 1 ≤ k →
      ∀ (C : MajDepth2 n k),
        probEvent (unifAssignDist n) (fun A => C.eval A ≠ majN n A) ≤ ε →
        α * Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
  obtain ⟨α₀, hα₀, N₀, hN₀⟩ := theorem7_majDepth2_corr_lb hε0 hε1
  let M₀ : Nat := max 1 N₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hsqM₀_pos : 0 < Real.sqrt (M₀ : ℝ) := Real.sqrt_pos.mpr hM₀_pos
  let α : ℝ := min α₀ (1 / Real.sqrt (M₀ : ℝ))
  refine ⟨α, lt_min hα₀ (by positivity), fun {n k} _ hk1 C herr => ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
      (hN₀ hn_ge C herr)
  · have hn_le_M : (n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : n ≤ M₀)
    have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (M₀ : ℝ) := Real.sqrt_le_sqrt hn_le_M
    have hα_le : α ≤ 1 / Real.sqrt (M₀ : ℝ) := min_le_right _ _
    have hmul : α * Real.sqrt (n : ℝ) ≤ 1 := by
      calc α * Real.sqrt (n : ℝ)
          ≤ (1 / Real.sqrt (M₀ : ℝ)) * Real.sqrt (M₀ : ℝ) :=
              mul_le_mul hα_le hsq_le (Real.sqrt_nonneg _) (by positivity)
        _ = 1 := by field_simp [hsqM₀_pos.ne']
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith only [hmul, hk_r]

end Theorem7

end PNP.KP17DepthTwoMajorityBoundsCore
