/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW19LocalSmoothnessWeightTransferCore
import PNP.SW19AC0ThresholdDegAmplificationTheorem
import PNP.SherstovDiscrepancyAndCommLB
import PNP.SherstovDirectionalDerivNOFDisjCore
import PNP.BPSNOFDiscrepancyAndGIPBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov–Wu Smooth Threshold-Degree Amplification and Near-Linear `AC⁰` Sign-Rank

This module completes the formalization of Section 5 (Theorems 5.1, 5.18–5.25) and the main
sign-rank, communication complexity, and discrepancy theorems (Theorems 1.2–1.5, 4.10) of
Alexander A. Sherstov and Pei Wu, *Near-Optimal Lower Bounds on the Threshold Degree and
Sign-Rank of `AC⁰`* (*STOC 2019*, `doi:10.1145/3313276.3316408`; *SIAM J. Comput.*
52(2):367–436, 2023, `doi:10.1137/20M1312459`), unconditionally using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Smooth Threshold Degree of Minsky–Papert (`Theorem 5.1`):** proves
   `deg_±(MP_{m,r}, 12^{-(m+1)}) ≥ Ω(min(m, √r))`.
2. **Smooth Threshold-Degree Amplification (`Theorems 5.18–5.19`):** combines the locally smooth
   `MP*` dual (`Theorem 5.13`), product tail bounds (`Lemma 3.6`), weight-tail zeroing
   (`Corollary 5.11`), global min-smoothing (`Lemma 5.12`), and the Boolean compressor
   (`Theorem 3.9`) to amplify smooth threshold degree while preserving smoothness.
3. **Recursive `AC⁰` Smooth Threshold Degree (`Lemma 5.20`, `Corollary 5.21`, `Theorems 5.22–5.23`):**
   proves near-linear smooth threshold degree for monotone constant-depth `AC⁰` circuits of depths
   `3k` and `3k + 1`.
4. **Near-Linear `AC⁰` Sign-Rank, `UPP`, `PP`, and Discrepancy (`Theorems 1.2–1.5, 4.10, 5.24–5.25`):**
   lifts smooth threshold degree via pattern matrices and `OR_m ∘ AND_2` depth-preserving
   composition to `exp(Ω(n^{1 - 1/(k+1)} / polylog n))` sign-rank, `UPP`/`PP` communication lower
   bounds, and multiparty NOF discrepancy bounds.
-/

set_option autoImplicit false

namespace PNP.SW19LocalSmoothnessAndSignRankCore

open scoped BigOperators
open Finset
open PNP.AC0ParityLowerBound
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SW19SmoothORDualCore
open PNP.SW19MassShiftingAndBoundedMPDualCore
open PNP.SW19CompressorAndEncodingCore
open PNP.SW19AC0ThresholdDegAmplificationTheorem
open PNP.SW19LocalSmoothnessWeightTransferCore

/-! ## Section 1: Smooth Threshold Degree of Minsky–Papert (`Theorem 5.1`) -/

/-- Boolean Hamming weight `|{i : x i = true}|` on `Fin r → Bool`. -/
def boolHammingWt {r : ℕ} (x : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin r => x i = true).card

/-- Number of Boolean strings in `Fin r → Bool` of Hamming weight `t` that are `true` on every
coordinate of `T : Finset (Fin r)` equals `(r - T.card).choose (t - T.card)` when `T.card ≤ t`
and `0` otherwise. -/
private theorem card_bool_wt_and_superset {r t : ℕ} (T : Finset (Fin r)) :
    ((Finset.univ : Finset (Fin r → Bool)).filter
      fun x => boolHammingWt x = t ∧ ∀ i ∈ T, x i = true).card =
      if T.card ≤ t then (r - T.card).choose (t - T.card) else 0 := by
  classical
  by_cases hTt : T.card ≤ t
  · simp only [hTt, ↓reduceIte]
    let C : Finset (Fin r) := Finset.univ \ T
    have hC_card : C.card = r - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [← hC_card, ← Finset.card_powersetCard (t - T.card) C]
    refine Finset.card_bij
      (fun x _ => (Finset.univ.filter fun i : Fin r => x i = true) \ T)
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun U hU => ?_)
    · obtain ⟨hwt, hall⟩ := (Finset.mem_filter.mp hx).2
      have hTsub : T ⊆ Finset.univ.filter fun i : Fin r => x i = true := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => by
        obtain ⟨_, hni⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
      dsimp only [boolHammingWt] at hwt; omega
    · obtain ⟨_, hall1⟩ := (Finset.mem_filter.mp hx₁).2
      obtain ⟨_, hall2⟩ := (Finset.mem_filter.mp hx₂).2
      funext i
      by_cases hiT : i ∈ T
      · rw [hall1 i hiT, hall2 i hiT]
      · have hiff : (i ∈ (Finset.univ.filter fun j => x₁ j = true) \ T) ↔
            (i ∈ (Finset.univ.filter fun j => x₂ j = true) \ T) := by rw [h]
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hiT,
          not_false_eq_true, and_true] at hiff
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · obtain ⟨hUC, hUcard⟩ := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint U T := Finset.disjoint_left.mpr fun i hiU hiT =>
        (Finset.mem_sdiff.mp (hUC hiU)).2 hiT
      let x : Fin r → Bool := fun i => decide (i ∈ U ∪ T)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i hi => by
        simp [x, Finset.mem_union, hi]⟩, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin r => x i = true) = U ∪ T := by
          ext i; simp [x]
        dsimp only [boolHammingWt]; rw [hfilt, Finset.card_union_of_disjoint hdisj, hUcard]; omega
      · ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          x, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact False.elim (h2 h1)
        · intro hiU; exact ⟨Or.inl hiU, fun hiT => Finset.disjoint_left.mp hdisj hiU hiT⟩
  · simp only [hTt, ↓reduceIte]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
    obtain ⟨hwt, hall⟩ := (Finset.mem_filter.mp hx).2
    have hsub : T ⊆ Finset.univ.filter fun i : Fin r => x i = true := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
    have hle : T.card ≤ boolHammingWt x := Finset.card_le_card hsub
    omega

/-- Symmetric lift of a univariate orthogonal dual `ψ : ℕ → ℝ` on `{0, ..., r}` to `{0, 1}^r`:
`ψB x = ψ (boolHammingWt x) / r.choose (boolHammingWt x)` is orthogonal to every Walsh character
`walshChi S` with `S.card < D`. -/
private theorem symmLift_walsh_orth {r D : ℕ} (ψ : ℕ → ℝ)
    (horth : HasOrthGeOn (boxSet (fun _ : Fin 1 => r)) D (fun v : Fin 1 → ℕ => ψ (v 0)))
    (S : Finset (Fin r)) (hS : S.card < D) :
    (∑ x : Fin r → Bool,
      (ψ (boolHammingWt x) / (r.choose (boolHammingWt x) : ℝ)) * walshChi S x) = 0 := by
  classical
  have hpoly : ∀ Q : Polynomial ℝ, Q.natDegree < D →
      (∑ t ∈ Finset.range (r + 1), ψ t * Q.eval (t : ℝ)) = 0 := poly1D_orth_of_fin1 horth
  have hchi_exp : ∀ x : Fin r → Bool, walshChi S x =
      ∑ T ∈ S.powerset, (-2 : ℝ) ^ T.card * ∏ i ∈ T, (if x i = true then (1 : ℝ) else 0) := fun x => by
    have h1 : walshChi S x = ∏ i ∈ S, ((-2 : ℝ) * (if x i = true then (1 : ℝ) else 0) + (1 : ℝ)) := by
      dsimp only [walshChi]
      refine Finset.prod_congr rfl fun i _ => by cases x i <;> norm_num [sgn]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hchi_exp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hT_le_S : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
  have hT_le_r : T.card ≤ r := (Finset.card_le_univ T).trans (by simp)
  have hfib : (∑ x : Fin r → Bool,
      (ψ (boolHammingWt x) / (r.choose (boolHammingWt x) : ℝ)) *
        ((-2 : ℝ) ^ T.card * ∏ i ∈ T, (if x i = true then (1 : ℝ) else 0))) =
      (-2 : ℝ) ^ T.card * ∑ t ∈ Finset.range (r + 1),
        (ψ t / (r.choose t : ℝ)) *
          ((Finset.univ.filter fun x : Fin r → Bool =>
            boolHammingWt x = t ∧ ∀ i ∈ T, x i = true).card : ℝ) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := boolHammingWt) (t := Finset.range (r + 1))
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))))]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpt : ∀ x ∈ Finset.univ.filter (fun x : Fin r → Bool => boolHammingWt x = t),
        (ψ (boolHammingWt x) / (r.choose (boolHammingWt x) : ℝ)) *
          ((-2 : ℝ) ^ T.card * ∏ i ∈ T, (if x i = true then (1 : ℝ) else 0)) =
        if (∀ i ∈ T, x i = true) then (-2 : ℝ) ^ T.card * (ψ t / (r.choose t : ℝ)) else 0 := fun x hx => by
      have hwt : boolHammingWt x = t := (Finset.mem_filter.mp hx).2
      rw [hwt]
      by_cases hall : ∀ i ∈ T, x i = true
      · have hp1 : (∏ i ∈ T, (if x i = true then (1 : ℝ) else 0)) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [hall i hi]
        rw [hp1, mul_one]; split_ifs; ring
      · simp only [hall, ↓reduceIte]
        push Not at hall; obtain ⟨i₀, hi₀, hne⟩ := hall
        have hp0 : (∏ i ∈ T, (if x i = true then (1 : ℝ) else 0)) = 0 :=
          Finset.prod_eq_zero hi₀ (by simp [hne])
        rw [hp0, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : (Finset.univ.filter fun x : Fin r → Bool => boolHammingWt x = t).filter
        (fun x => ∀ i ∈ T, x i = true) =
        Finset.univ.filter (fun x : Fin r → Bool => boolHammingWt x = t ∧ ∀ i ∈ T, x i = true) := by
      ext x; simp
    rw [hfilt_eq]; ring
  rw [hfib]
  -- Rising/falling factorial polynomial `Q(y) = (∏_{j < |T|} (y - j)) / r.descFactorial |T|`:
  have hdesc_r_pos : (0 : ℝ) < (r.descFactorial T.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hT_le_r)
  let Q : Polynomial ℝ :=
    Polynomial.C ((r.descFactorial T.card : ℝ)⁻¹) *
      ∏ j ∈ Finset.range T.card, (Polynomial.X - Polynomial.C (j : ℝ))
  have hQ_deg : Q.natDegree < D := by
    have h1 : (∏ j ∈ Finset.range T.card, (Polynomial.X - Polynomial.C (j : ℝ))).natDegree ≤ T.card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hlin : ∀ j ∈ Finset.range T.card, (Polynomial.X - Polynomial.C (j : ℝ)).natDegree ≤ 1 :=
        fun j _ => by rw [Polynomial.natDegree_X_sub_C]
      exact (Finset.sum_le_sum hlin).trans (by simp)
    have h2 : Q.natDegree ≤ T.card := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]; exact h1
    omega
  have hQ_eval : ∀ t ∈ Finset.range (r + 1),
      (ψ t / (r.choose t : ℝ)) *
        ((Finset.univ.filter fun x : Fin r → Bool =>
          boolHammingWt x = t ∧ ∀ i ∈ T, x i = true).card : ℝ) =
      ψ t * Q.eval (t : ℝ) := fun t ht => by
    have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [card_bool_wt_and_superset]
    have hprod_eval : (∏ j ∈ Finset.range T.card, ((t : ℝ) - (j : ℝ))) = (t.descFactorial T.card : ℝ) := by
      induction T.card with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
          by_cases hkt : k ≤ t
          · rw [Nat.cast_mul, Nat.cast_sub hkt]; ring
          · have h0 : t.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            rw [h0]; simp
    have hQe : Q.eval (t : ℝ) = (t.descFactorial T.card : ℝ) / (r.descFactorial T.card : ℝ) := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hprod_eval, div_eq_inv_mul]
    rw [hQe]
    by_cases hTt : T.card ≤ t
    · simp only [hTt, ↓reduceIte]
      have hch_pos : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htr)
      have hnat : (r - T.card).choose (t - T.card) * r.descFactorial T.card =
          r.choose t * t.descFactorial T.card := by
        have hfac_pos : 0 < (t - T.card).factorial * (r - t).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have h1 : (r - T.card).choose (t - T.card) * (t - T.card).factorial * (r - t).factorial =
            (r - T.card).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show t - T.card ≤ r - T.card by omega)
          rwa [show r - T.card - (t - T.card) = r - t by omega] at this
        have h2 : r.choose t * t.factorial * (r - t).factorial = r.factorial :=
          Nat.choose_mul_factorial_mul_factorial htr
        have h3 : (r - T.card).factorial * r.descFactorial T.card = r.factorial :=
          Nat.factorial_mul_descFactorial hT_le_r
        have h4 : (t - T.card).factorial * t.descFactorial T.card = t.factorial :=
          Nat.factorial_mul_descFactorial hTt
        have hmul : (r - T.card).choose (t - T.card) * r.descFactorial T.card *
            ((t - T.card).factorial * (r - t).factorial) =
            r.choose t * t.descFactorial T.card *
              ((t - T.card).factorial * (r - t).factorial) := by
          calc (r - T.card).choose (t - T.card) * r.descFactorial T.card *
                ((t - T.card).factorial * (r - t).factorial)
              = ((r - T.card).choose (t - T.card) * (t - T.card).factorial * (r - t).factorial) *
                  r.descFactorial T.card := by ring
            _ = (r - T.card).factorial * r.descFactorial T.card := by rw [h1]
            _ = r.factorial := h3
            _ = r.choose t * t.factorial * (r - t).factorial := h2.symm
            _ = r.choose t * ((t - T.card).factorial * t.descFactorial T.card) * (r - t).factorial := by rw [h4]
            _ = r.choose t * t.descFactorial T.card * ((t - T.card).factorial * (r - t).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
      have hreal : (((r - T.card).choose (t - T.card) : ℕ) : ℝ) * (r.descFactorial T.card : ℝ) =
          (r.choose t : ℝ) * (t.descFactorial T.card : ℝ) := by exact_mod_cast hnat
      field_simp [hch_pos.ne', hdesc_r_pos.ne']
      rw [mul_assoc, hreal, ← mul_assoc]
    · simp only [hTt, ↓reduceIte, Nat.cast_zero, mul_zero]
      have h0 : t.descFactorial T.card = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0]; simp
  rw [Finset.sum_congr rfl hQ_eval, hpoly Q hQ_deg, mul_zero]

/-- **Theorem 5.1 of Sherstov–Wu (Smooth Threshold Degree of Minsky–Papert `MP_{m,r}`):**
There is an absolute constant `c ∈ (0, 1)` such that for all positive integers `m, r ≥ 1`, the
`12^{-m-1}`-smooth threshold degree of `MP_{m,r}(x) = ⋀_{i < m} ⋁_{j < r} x_{i,j}` is at least
`min(m, ⌊c · √r⌋)` (stated cleanly as `∀ D : ℕ, D ≤ m → (D : ℝ) ≤ c * √r →
HasSmoothThresholdDegGe mp_{m,r} (12^{-m-1}) D`). -/
theorem sw19_theorem_5_1_mp_smooth_threshold_deg :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (m r D : ℕ), 1 ≤ m → 1 ≤ r → D ≤ m → (D : ℝ) ≤ c * Real.sqrt (r : ℝ) →
        HasSmoothThresholdDegGe
          (fun x : Fin (m * r) → Bool =>
            decide (∀ i : Fin m, ∃ j : Fin r, x (finProdFinEquiv (i, j)) = true))
          ((12 : ℝ) ^ (-(m + 1 : ℤ))) D := by
  classical
  obtain ⟨c', c'', hc'0, hc'1, _, _, hOR⟩ := sw19ORDual (ε := 1 / 50) (by norm_num) (by norm_num)
  refine ⟨c', hc'0, hc'1, fun m r D hm hr hDm hDr => ?_⟩
  by_cases hD0 : D = 0
  · subst hD0
    let μ : (Fin (m * r) → Bool) → ℝ := fun _ => ((2 ^ (m * r) : ℕ) : ℝ)⁻¹
    refine ⟨μ, fun _ => by positivity, ?_, fun _ => ?_, fun _ hS => (Nat.not_lt_zero _ hS).elim⟩
    · simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    · dsimp only [μ]; rw [div_eq_mul_inv]
      have hle1 : (12 : ℝ) ^ (-(m + 1 : ℤ)) ≤ 1 := by
        rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      exact mul_le_of_le_one_left (by positivity) hle1
  · obtain ⟨ψ, _, hψ_l1, hψ0, _, _, ⟨D₀, hD₀_gt, hD₀_orth⟩⟩ := hOR r r hr le_rfl
    have hD_le_D0 : D ≤ D₀ := by
      have : (D : ℝ) < (D₀ : ℝ) := lt_of_le_of_lt hDr hD₀_gt
      exact_mod_cast this.le
    have hD0_ge1 : 1 ≤ D₀ := by omega
    -- Symmetric Boolean lift `ψB` on `Fin r → Bool`:
    let ψB (x : Fin r → Bool) : ℝ := ψ (boolHammingWt x) / (r.choose (boolHammingWt x) : ℝ)
    have hψB_l1 : (∑ x : Fin r → Bool, |ψB x|) = 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := boolHammingWt) (t := Finset.range (r + 1))
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))))]
      have hfib : ∀ t ∈ Finset.range (r + 1),
          (∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool => boolHammingWt x = t), |ψB x|) = |ψ t| := fun t ht => by
        have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hch_pos : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htr)
        have hcard : (Finset.univ.filter fun x : Fin r → Bool => boolHammingWt x = t).card = r.choose t := by
          have := card_bool_wt_and_superset (r := r) (t := t) (∅ : Finset (Fin r))
          simpa using this
        have hcon : (∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool => boolHammingWt x = t), |ψB x|) =
            ∑ _x ∈ Finset.univ.filter (fun x : Fin r → Bool => boolHammingWt x = t),
              |ψ t| / (r.choose t : ℝ) :=
          Finset.sum_congr rfl fun x hx => by
            dsimp only [ψB]; rw [(Finset.mem_filter.mp hx).2, abs_div, abs_of_pos hch_pos]
        rw [hcon, Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hch_pos.ne']
      rw [Finset.sum_congr rfl hfib]; exact hψ_l1
    have hψB_orth : ∀ S : Finset (Fin r), S.card < D₀ → (∑ x : Fin r → Bool, ψB x * walshChi S x) = 0 :=
      fun S hS => symmLift_walsh_orth ψ hD₀_orth S hS
    have hψB_sum0 : (∑ x : Fin r → Bool, ψB x) = 0 := by
      have := hψB_orth ∅ (by simpa using (by omega : 0 < D₀))
      simpa [walshChi] using this
    let zeroVec : Fin r → Bool := fun _ => false
    have hψB0 : 49 / 100 < ψB zeroVec := by
      have hw0 : boolHammingWt zeroVec = 0 := by simp [boolHammingWt, zeroVec]
      dsimp only [ψB]; rw [hw0, Nat.choose_zero_right, Nat.cast_one, div_one]; linarith
    -- Decompose `ψB = ((1 - δ)/2) μ₀ - (1/2) μ₁ + (δ/2) μ₂` (equations (5.5)–(5.6)):
    let P_neg : Finset (Fin r → Bool) := Finset.univ.filter fun x => ψB x < 0
    let P_pos : Finset (Fin r → Bool) := (Finset.univ.erase zeroVec).filter fun x => 0 < ψB x
    have h0_not_neg : zeroVec ∉ P_neg := by simp [P_neg]; linarith
    have hpos_sum_eq_half : ψB zeroVec + (∑ x ∈ P_pos, ψB x) = 1 / 2 := by
      have h1 : (∑ x : Fin r → Bool, |ψB x|) = (∑ x ∈ Finset.univ.filter (fun x => 0 ≤ ψB x), ψB x) -
          (∑ x ∈ P_neg, ψB x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 ≤ ψB x)]
        have hneg_eq : Finset.univ.filter (fun x => ¬ 0 ≤ ψB x) = P_neg := by
          ext x; simp [P_neg]
        rw [hneg_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2
        · exact Finset.sum_congr rfl fun x hx => abs_of_neg (Finset.mem_filter.mp hx).2
      have h2 : (∑ x : Fin r → Bool, ψB x) = (∑ x ∈ Finset.univ.filter (fun x => 0 ≤ ψB x), ψB x) +
          (∑ x ∈ P_neg, ψB x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 ≤ ψB x)]
        congr 1; exact Finset.sum_congr (by ext x; simp [P_neg]) fun _ _ => rfl
      have hge0 : (∑ x ∈ Finset.univ.filter (fun x => 0 ≤ ψB x), ψB x) = 1 / 2 := by linarith
      have hsplit : (∑ x ∈ Finset.univ.filter (fun x => 0 ≤ ψB x), ψB x) =
          ψB zeroVec + ∑ x ∈ P_pos, ψB x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)]
        congr 1
        symm
        refine Finset.sum_subset (fun x hx => by
          obtain ⟨hxe, hxp⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp.le⟩⟩) (fun x hx hnx => by
          obtain ⟨hne, hx0⟩ := Finset.mem_erase.mp hx
          have hle : 0 ≤ ψB x := (Finset.mem_filter.mp hx0).2
          have hnotgt : ¬ 0 < ψB x := fun hgt =>
            hnx (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hgt⟩)
          linarith)
      linarith
    have hneg_sum_eq_half : (∑ x ∈ P_neg, -ψB x) = 1 / 2 := by
      have h2 : (∑ x : Fin r → Bool, ψB x) = (ψB zeroVec + ∑ x ∈ P_pos, ψB x) + ∑ x ∈ P_neg, ψB x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 ≤ ψB x)]
        have hneg_eq : Finset.univ.filter (fun x => ¬ 0 ≤ ψB x) = P_neg := by ext x; simp [P_neg]
        rw [hneg_eq]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)]
        congr 1; symm
        refine Finset.sum_subset (fun x hx => by
          obtain ⟨hxe, hxp⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp.le⟩⟩) (fun x hx hnx => by
          obtain ⟨hne, hx0⟩ := Finset.mem_erase.mp hx
          have hle : 0 ≤ ψB x := (Finset.mem_filter.mp hx0).2
          have hnotgt : ¬ 0 < ψB x := fun hgt =>
            hnx (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hgt⟩)
          linarith)
      rw [Finset.sum_neg_distrib]; linarith
    -- Define `δ := 1 - 2 ψB 0 ∈ [0, 1/50)`, uniform `υ` on `{0,1}^r \ {0}`, and `λ₀, λ₁, λ₂`:
    let δ : ℝ := 1 - 2 * ψB zeroVec
    have hδ_nn : 0 ≤ δ := by
      have hPpos_nn : 0 ≤ ∑ x ∈ P_pos, ψB x := Finset.sum_nonneg fun x hx => (Finset.mem_filter.mp hx).2.le
      dsimp only [δ]; linarith
    have hδ_lt : δ < 1 / 50 := by dsimp only [δ]; linarith
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have hcard_nz_pos : 0 < (Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card := by
      have hcard : (Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card = 2 ^ r - 1 := by
        simp [Finset.card_erase_of_mem, Fintype.card_pi, Fintype.card_bool]
      have h2r : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      omega
    let υ (x : Fin r → Bool) : ℝ :=
      if x = zeroVec then 0 else ((Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card : ℝ)⁻¹
    have hυ_nn : ∀ x, 0 ≤ υ x := fun x => by dsimp only [υ]; split_ifs <;> positivity
    have hυ_sum : (∑ x : Fin r → Bool, υ x) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroVec)]
      simp only [υ, ↓reduceIte, zero_add]
      have hcon : (∑ x ∈ Finset.univ.erase zeroVec,
          if x = zeroVec then (0 : ℝ) else ((Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card : ℝ)⁻¹) =
          ∑ _x ∈ Finset.univ.erase zeroVec, ((Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by simp only [(Finset.mem_erase.mp hx).1, ↓reduceIte]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_pos.mpr hcard_nz_pos).ne'
    let lam₀ (x : Fin r → Bool) : ℝ := if x = zeroVec then 1 else 0
    let μ₁ (x : Fin r → Bool) : ℝ := if ψB x < 0 then -2 * ψB x else 0
    let lam₁ (x : Fin r → Bool) : ℝ :=
      (2 / (3 * (1 - δ))) * μ₁ x + (1 - 2 / (3 * (1 - δ))) * υ x
    let lam₂ (x : Fin r → Bool) : ℝ :=
      (4 / (1 - δ)) * (if x ≠ zeroVec ∧ 0 < ψB x then ψB x else 0) + (1 - 2 * δ / (1 - δ)) * υ x
    have hμ₁_sum : (∑ x : Fin r → Bool, μ₁ x) = 1 := by
      dsimp only [μ₁]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hcon : (∑ x ∈ P_neg, -2 * ψB x) = 2 * ∑ x ∈ P_neg, -ψB x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      change (∑ x ∈ P_neg, -2 * ψB x) = 1; rw [hcon, hneg_sum_eq_half]; ring
    have hpos_sum : (∑ x : Fin r → Bool, if x ≠ zeroVec ∧ 0 < ψB x then ψB x else 0) = δ / 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun x : Fin r → Bool => x ≠ zeroVec ∧ 0 < ψB x) = P_pos := by
        ext x; simp [P_pos, Finset.mem_erase]
      rw [hfilt]; dsimp only [δ]; linarith
    have hlam₀_sum : (∑ x : Fin r → Bool, lam₀ x) = 1 := by simp [lam₀]
    have hlam₁_sum : (∑ x : Fin r → Bool, lam₁ x) = 1 := by
      dsimp only [lam₁]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ₁_sum, hυ_sum]; ring
    have hlam₂_sum : (∑ x : Fin r → Bool, lam₂ x) = 1 := by
      dsimp only [lam₂]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpos_sum, hυ_sum]
      field_simp [h1mδ_pos.ne']; ring
    have hlam₁_ge : ∀ x, (1 / 4 : ℝ) * υ x ≤ lam₁ x := fun x => by
      dsimp only [lam₁]
      have hμ₁_nn : 0 ≤ μ₁ x := by dsimp only [μ₁]; split_ifs with h <;> linarith
      have hc1 : 0 ≤ 2 / (3 * (1 - δ)) := by positivity
      have hc2 : 1 / 4 ≤ 1 - 2 / (3 * (1 - δ)) := by
        have : 2 / (3 * (1 - δ)) ≤ 3 / 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      nlinarith [mul_nonneg hc1 hμ₁_nn, hυ_nn x]
    have hlam₂_ge : ∀ x, (1 / 4 : ℝ) * υ x ≤ lam₂ x := fun x => by
      dsimp only [lam₂]
      have hpos_nn : 0 ≤ if x ≠ zeroVec ∧ 0 < ψB x then ψB x else 0 := by
        split_ifs with h; exact h.2.le; rfl
      have hc1 : 0 ≤ 4 / (1 - δ) := by positivity
      have hc2 : 1 / 4 ≤ 1 - 2 * δ / (1 - δ) := by
        have : 2 * δ / (1 - δ) ≤ 3 / 4 := by
          rw [div_le_iff₀ h1mδ_pos]; linarith
        linarith
      nlinarith [mul_nonneg hc1 hpos_nn, hυ_nn x]
    have hlam₁_0 : lam₁ zeroVec = 0 := by
      have hnot : ¬ ψB zeroVec < 0 := by linarith
      simp [lam₁, μ₁, υ, hnot]
    have hlam₂_0 : lam₂ zeroVec = 0 := by simp [lam₂, υ]
    -- Key linear identity (5.12+): `(2/3) lam₀ + (1/3) lam₂ - lam₁ = (4 / (3 (1 - δ))) ψB`:
    have hcomb_eq : ∀ x : Fin r → Bool,
        (2 / 3 : ℝ) * lam₀ x + (1 / 3 : ℝ) * lam₂ x - lam₁ x = (4 / (3 * (1 - δ))) * ψB x := fun x => by
      by_cases hx0 : x = zeroVec
      · subst hx0; rw [hlam₁_0, hlam₂_0]; simp only [lam₀, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero]
        have hψ0_eq : 2 * ψB zeroVec = 1 - δ := by dsimp only [δ]; ring
        field_simp [h1mδ_pos.ne']; linarith
      · have hlam0_z : lam₀ x = 0 := by simp [lam₀, hx0]
        dsimp only [lam₁, lam₂, μ₁]
        rw [hlam0_z, mul_zero, zero_add]
        have hυ_coeff : (1 / 3 : ℝ) * (1 - 2 * δ / (1 - δ)) - (1 - 2 / (3 * (1 - δ))) = 0 := by
          field_simp [h1mδ_pos.ne']; ring
        by_cases hneg : ψB x < 0
        · have hnotpos : ¬ (x ≠ zeroVec ∧ 0 < ψB x) := fun h => by linarith [h.2]
          simp only [hneg, hnotpos, ↓reduceIte]
          calc (1 / 3 : ℝ) * (4 / (1 - δ) * 0 + (1 - 2 * δ / (1 - δ)) * υ x) -
                  (2 / (3 * (1 - δ)) * (-2 * ψB x) + (1 - 2 / (3 * (1 - δ))) * υ x)
              = ((1 / 3 : ℝ) * (1 - 2 * δ / (1 - δ)) - (1 - 2 / (3 * (1 - δ)))) * υ x +
                  (4 / (3 * (1 - δ))) * ψB x := by ring
            _ = (4 / (3 * (1 - δ))) * ψB x := by rw [hυ_coeff, zero_mul, zero_add]
        · by_cases hpos : 0 < ψB x
          · simp only [hneg, hx0, hpos, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
            calc (1 / 3 : ℝ) * (4 / (1 - δ) * ψB x + (1 - 2 * δ / (1 - δ)) * υ x) -
                    (2 / (3 * (1 - δ)) * 0 + (1 - 2 / (3 * (1 - δ))) * υ x)
                = ((1 / 3 : ℝ) * (1 - 2 * δ / (1 - δ)) - (1 - 2 / (3 * (1 - δ)))) * υ x +
                    (4 / (3 * (1 - δ))) * ψB x := by ring
              _ = (4 / (3 * (1 - δ))) * ψB x := by rw [hυ_coeff, zero_mul, zero_add]
          · have hz : ψB x = 0 := by linarith
            simp only [hz, lt_irrefl, and_false, ↓reduceIte]
            calc (1 / 3 : ℝ) * (4 / (1 - δ) * 0 + (1 - 2 * δ / (1 - δ)) * υ x) -
                    (2 / (3 * (1 - δ)) * 0 + (1 - 2 / (3 * (1 - δ))) * υ x)
                = ((1 / 3 : ℝ) * (1 - 2 * δ / (1 - δ)) - (1 - 2 / (3 * (1 - δ)))) * υ x := by ring
              _ = 0 := by rw [hυ_coeff, zero_mul]
              _ = 4 / (3 * (1 - δ)) * 0 := by ring
    -- Define the `m`-block distribution `Λ` (equation (5.13)):
    let block (x : Fin (m * r) → Bool) (i : Fin m) : Fin r → Bool :=
      fun j => x (finProdFinEquiv (i, j))
    let pA (y : Fin r → Bool) : ℝ := (2 / 3 : ℝ) * lam₀ y + (1 / 3 : ℝ) * lam₂ y
    let pB (y : Fin r → Bool) : ℝ := -(1 / 3 : ℝ) * lam₀ y + (1 / 3 : ℝ) * lam₂ y
    let Λ (x : Fin (m * r) → Bool) : ℝ :=
      (1 / 2 : ℝ) * (∏ i : Fin m, pA (block x i)) -
      (1 / 2 : ℝ) * (∏ i : Fin m, pB (block x i)) +
      (1 / 2 : ℝ) * (∏ i : Fin m, lam₁ (block x i))
    let mpF (x : Fin (m * r) → Bool) : Bool :=
      decide (∀ i : Fin m, ∃ j : Fin r, x (finProdFinEquiv (i, j)) = true)
    -- Pointwise lower bound `Λ x ≥ (1 / 4) * (1 / (12 * 2^r))^m ≥ 12^{-(m+1)} / 2^{m*r}` (eq. 5.14–5.15):
    have hΛ_low : ∀ x : Fin (m * r) → Bool,
        ((12 : ℝ) ^ (-(m + 1 : ℤ))) / ((2 ^ (m * r) : ℕ) : ℝ) ≤ Λ x := fun x => by
      have h12_prod : ∀ y : Fin r → Bool,
          (1 / (12 * (2 ^ r : ℝ))) ≤ (2 / 3 : ℝ) * lam₀ y + (1 / 12 : ℝ) * υ y := fun y => by
        by_cases hy0 : y = zeroVec
        · subst hy0; simp only [lam₀, υ, ↓reduceIte, mul_one, mul_zero, add_zero]
          have h2r1 : (1 : ℝ) ≤ (2 ^ r : ℝ) := one_le_pow₀ (by norm_num)
          rw [div_le_iff₀ (by positivity)]; linarith
        · simp only [lam₀, hy0, ↓reduceIte, mul_zero, zero_add]
          have hcard_le : ((Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card : ℝ) ≤ (2 ^ r : ℝ) := by
            have h1 : (Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card ≤
                (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_le_card (Finset.erase_subset _ _)
            have h2 : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by
              simp [Fintype.card_pi, Fintype.card_bool]
            exact_mod_cast (h1.trans_eq h2)
          dsimp only [υ]; simp only [hy0, ↓reduceIte]
          have hinv : (2 ^ r : ℝ)⁻¹ ≤ ((Finset.univ.erase zeroVec : Finset (Fin r → Bool)).card : ℝ)⁻¹ :=
            inv_anti₀ (Nat.cast_pos.mpr hcard_nz_pos) hcard_le
          have h12 : (1 : ℝ) / (12 * (2 ^ r : ℝ)) = (1 / 12 : ℝ) * (2 ^ r : ℝ)⁻¹ := by ring
          rw [h12]; exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      have hbase_le : (1 / 4 : ℝ) * ∏ i : Fin m, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i)) ≤
          Λ x := by
        by_cases hall_nz : ∀ i : Fin m, block x i ≠ zeroVec
        · have hpA : (∏ i : Fin m, pA (block x i)) = ∏ i : Fin m, ((1 / 3 : ℝ) * lam₂ (block x i)) :=
            Finset.prod_congr rfl fun i _ => by simp [pA, lam₀, hall_nz i]
          have hpB : (∏ i : Fin m, pB (block x i)) = ∏ i : Fin m, ((1 / 3 : ℝ) * lam₂ (block x i)) :=
            Finset.prod_congr rfl fun i _ => by simp [pB, lam₀, hall_nz i]
          have hΛ_eq : Λ x = (1 / 2 : ℝ) * ∏ i : Fin m, lam₁ (block x i) := by
            dsimp only [Λ]; rw [hpA, hpB]; ring
          have hprod_le : (∏ i : Fin m, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i))) ≤
              ∏ i : Fin m, lam₁ (block x i) :=
            prod_le_prod_nn Finset.univ _ _ (fun i _ => by
              simp only [lam₀, hall_nz i, ↓reduceIte, mul_zero, zero_add]; exact mul_nonneg (by norm_num) (hυ_nn _))
              (fun i _ => by
                simp only [lam₀, hall_nz i, ↓reduceIte, mul_zero, zero_add]
                exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4) (hυ_nn _)).trans
                  (hlam₁_ge _))
          rw [hΛ_eq]
          have hnn : 0 ≤ ∏ i : Fin m, lam₁ (block x i) :=
            Finset.prod_nonneg fun i _ => le_trans (mul_nonneg (by norm_num) (hυ_nn _)) (hlam₁_ge _)
          linarith
        · push Not at hall_nz; obtain ⟨i₀, hi₀⟩ := hall_nz
          have hlam1_prod : (∏ i : Fin m, lam₁ (block x i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, hlam₁_0])
          -- Compare `pA` vs `pB` via `S = {i : block x i = zeroVec}` (`S.Nonempty`):
          let S0 : Finset (Fin m) := Finset.univ.filter fun i => block x i = zeroVec
          have hS0_ne : S0.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
          have hcard_add : S0.card + (Finset.univ \ S0).card = m := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have : S0.card ≤ m := (Finset.card_le_univ S0).trans (by simp)
            omega
          have h2 : Finset.univ.filter (fun i => ¬ block x i = zeroVec) = Finset.univ \ S0 := by
            ext i; simp [S0]
          have hpA_val : (∏ i : Fin m, pA (block x i)) =
              ((2 : ℝ) ^ S0.card / (3 : ℝ) ^ m) * ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => block x i = zeroVec)]
            have h1 : (∏ i ∈ S0, pA (block x i)) = (2 / 3 : ℝ) ^ S0.card := by
              have h1' : (∏ i ∈ S0, pA (block x i)) = ∏ _i ∈ S0, (2 / 3 : ℝ) :=
                Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; simp [pA, lam₀, hlam₂_0]
              rw [h1', Finset.prod_const]
            have h3 : (∏ i ∈ Finset.univ \ S0, pA (block x i)) =
                (1 / 3 : ℝ) ^ (Finset.univ \ S0).card * ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) := by
              have h3' : (∏ i ∈ Finset.univ \ S0, pA (block x i)) =
                  ∏ i ∈ Finset.univ \ S0, ((1 / 3 : ℝ) * lam₂ (block x i)) :=
                Finset.prod_congr rfl fun i hi => by
                  have hni : block x i ≠ zeroVec := by simpa [S0] using (Finset.mem_sdiff.mp hi).2
                  simp [pA, lam₀, hni]
              rw [h3', Finset.prod_mul_distrib, Finset.prod_const]
            change (∏ i ∈ S0, pA (block x i)) * _ = _
            rw [h1, h2, h3, ← mul_assoc]
            congr 1
            rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, hcard_add]
          have hpB_val : (∏ i : Fin m, pB (block x i)) =
              ((-1 : ℝ) ^ S0.card / (3 : ℝ) ^ m) * ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => block x i = zeroVec)]
            have h1 : (∏ i ∈ S0, pB (block x i)) = (-(1 / 3 : ℝ)) ^ S0.card := by
              have h1' : (∏ i ∈ S0, pB (block x i)) = ∏ _i ∈ S0, (-(1 / 3 : ℝ)) :=
                Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; simp [pB, lam₀, hlam₂_0]
              rw [h1', Finset.prod_const]
            have h3 : (∏ i ∈ Finset.univ \ S0, pB (block x i)) =
                (1 / 3 : ℝ) ^ (Finset.univ \ S0).card * ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) := by
              have h3' : (∏ i ∈ Finset.univ \ S0, pB (block x i)) =
                  ∏ i ∈ Finset.univ \ S0, ((1 / 3 : ℝ) * lam₂ (block x i)) :=
                Finset.prod_congr rfl fun i hi => by
                  have hni : block x i ≠ zeroVec := by simpa [S0] using (Finset.mem_sdiff.mp hi).2
                  simp [pB, lam₀, hni]
              rw [h3', Finset.prod_mul_distrib, Finset.prod_const]
            change (∏ i ∈ S0, pB (block x i)) * _ = _
            rw [h1, h2, h3, ← mul_assoc]
            congr 1
            rw [show -(1 / 3 : ℝ) = (-1 : ℝ) / 3 by ring, div_pow, div_pow, one_pow,
              div_mul_div_comm, mul_one, ← pow_add, hcard_add]
          have hbase_val : (∏ i : Fin m, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i))) =
              ((2 : ℝ) ^ S0.card / (3 : ℝ) ^ m) * ∏ i ∈ Finset.univ \ S0, ((1 / 4 : ℝ) * υ (block x i)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => block x i = zeroVec)]
            have h1 : (∏ i ∈ S0, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i))) =
                (2 / 3 : ℝ) ^ S0.card := by
              have h1' : (∏ i ∈ S0, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i))) =
                  ∏ _i ∈ S0, (2 / 3 : ℝ) :=
                Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; simp [lam₀, υ]
              rw [h1', Finset.prod_const]
            have h3 : (∏ i ∈ Finset.univ \ S0, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i))) =
                (1 / 3 : ℝ) ^ (Finset.univ \ S0).card * ∏ i ∈ Finset.univ \ S0, ((1 / 4 : ℝ) * υ (block x i)) := by
              have h3' : (∏ i ∈ Finset.univ \ S0, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i))) =
                  ∏ i ∈ Finset.univ \ S0, ((1 / 3 : ℝ) * ((1 / 4 : ℝ) * υ (block x i))) :=
                Finset.prod_congr rfl fun i hi => by
                  have hni : block x i ≠ zeroVec := by simpa [S0] using (Finset.mem_sdiff.mp hi).2
                  simp only [lam₀, hni, ↓reduceIte, mul_zero, zero_add]; ring
              rw [h3', Finset.prod_mul_distrib, Finset.prod_const]
            change (∏ i ∈ S0, _) * _ = _
            rw [h1, h2, h3, ← mul_assoc]
            congr 1
            rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, hcard_add]
          have hcoef_le : (1 / 2 : ℝ) * (2 : ℝ) ^ S0.card ≤ (2 : ℝ) ^ S0.card - (-1 : ℝ) ^ S0.card := by
            have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ S0.card := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ S0.card := pow_le_pow_right₀ (by norm_num) hS0_ne.card_pos
            have h2 : (-1 : ℝ) ^ S0.card ≤ 1 := by
              rcases neg_one_pow_eq_or ℝ S0.card with h | h
              · rw [h]
              · rw [h]; norm_num
            linarith
          have hprod_ge : (∏ i ∈ Finset.univ \ S0, ((1 / 4 : ℝ) * υ (block x i))) ≤
              ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) :=
            prod_le_prod_nn _ _ _ (fun i _ => mul_nonneg (by norm_num) (hυ_nn _)) (fun i _ => hlam₂_ge _)
          have hΛ_eq : Λ x = ((1 / 2 : ℝ) * (((2 : ℝ) ^ S0.card - (-1 : ℝ) ^ S0.card) / (3 : ℝ) ^ m)) *
              ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) := by
            dsimp only [Λ]; rw [hlam1_prod, mul_zero, add_zero, hpA_val, hpB_val]; ring
          rw [hΛ_eq, hbase_val]
          have hnn1 : 0 ≤ ∏ i ∈ Finset.univ \ S0, ((1 / 4 : ℝ) * υ (block x i)) :=
            Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (hυ_nn _)
          have hnn2 : 0 ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ S0.card / (3 : ℝ) ^ m) := by positivity
          have hfac_le : (1 / 4 : ℝ) * ((2 : ℝ) ^ S0.card / (3 : ℝ) ^ m) ≤
              (1 / 2 : ℝ) * (((2 : ℝ) ^ S0.card - (-1 : ℝ) ^ S0.card) / (3 : ℝ) ^ m) := by
            have hdiv := div_le_div_of_nonneg_right hcoef_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ m)
            rw [mul_div_assoc] at hdiv; linarith
          calc (1 / 4 : ℝ) * (((2 : ℝ) ^ S0.card / (3 : ℝ) ^ m) *
                ∏ i ∈ Finset.univ \ S0, ((1 / 4 : ℝ) * υ (block x i)))
              = ((1 / 4 : ℝ) * ((2 : ℝ) ^ S0.card / (3 : ℝ) ^ m)) *
                  ∏ i ∈ Finset.univ \ S0, ((1 / 4 : ℝ) * υ (block x i)) := by ring
            _ ≤ ((1 / 2 : ℝ) * (((2 : ℝ) ^ S0.card - (-1 : ℝ) ^ S0.card) / (3 : ℝ) ^ m)) *
                  ∏ i ∈ Finset.univ \ S0, lam₂ (block x i) :=
                mul_le_mul hfac_le hprod_ge hnn1 (le_trans hnn2 hfac_le)
      have hprod_lb : (1 / (12 * (2 ^ r : ℝ))) ^ m ≤
          ∏ i : Fin m, ((2 / 3 : ℝ) * lam₀ (block x i) + (1 / 12 : ℝ) * υ (block x i)) := by
        rw [show (1 / (12 * (2 ^ r : ℝ))) ^ m = ∏ _i : Fin m, (1 / (12 * (2 ^ r : ℝ))) by simp]
        exact prod_le_prod_nn Finset.univ _ _ (fun _ _ => by positivity) (fun i _ => h12_prod _)
      have hlow_eq : (12 : ℝ) ^ (-(m + 1 : ℤ)) / ((2 ^ (m * r) : ℕ) : ℝ) ≤
          (1 / 4 : ℝ) * (1 / (12 * (2 ^ r : ℝ))) ^ m := by
        rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast, div_pow, one_pow, mul_pow, ← pow_mul, mul_comm r m,
          Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        rw [div_eq_mul_inv, mul_inv, mul_comm ((12 : ℝ) ^ m)⁻¹, mul_assoc]
        have : (1 / 12 : ℝ) ≤ 1 / 4 := by norm_num
        have h1 : (12 : ℝ)⁻¹ * (((12 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ (m * r))⁻¹) =
            (1 / 12 : ℝ) * (((12 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ (m * r))⁻¹) := by ring
        have h2 : (1 / 4 : ℝ) * (1 / ((12 : ℝ) ^ m * (2 : ℝ) ^ (m * r))) =
            (1 / 4 : ℝ) * (((12 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ (m * r))⁻¹) := by
          congr 1; rw [one_div, mul_inv]
        rw [h1, h2]; exact mul_le_mul_of_nonneg_right this (by positivity)
      exact hlow_eq.trans ((mul_le_mul_of_nonneg_left hprod_lb (by norm_num)).trans hbase_le)
    -- Product-of-sums factorization over `Fin (m * r) → Bool ≃ Fin m → Fin r → Bool`:
    let eBlock : (Fin (m * r) → Bool) ≃ (Fin m → Fin r → Bool) :=
      { toFun := block
        invFun := fun X k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        left_inv := fun x => funext fun k => by dsimp only [block]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun X => funext fun i => funext fun j => by dsimp only [block]; simp }
    have hprod_sum : ∀ g : Fin m → (Fin r → Bool) → ℝ,
        (∑ x : Fin (m * r) → Bool, ∏ i : Fin m, g i (block x i)) =
          ∏ i : Fin m, ∑ y : Fin r → Bool, g i y := fun g =>
      (Fintype.sum_equiv eBlock (fun x => ∏ i : Fin m, g i (block x i))
        (fun X : Fin m → Fin r → Bool => ∏ i : Fin m, g i (X i)) (fun _ => rfl)).trans
        (Fintype.prod_sum g).symm
    -- Normalization `∑ Λ = 1` (equation (5.16)):
    have hΛ_sum : (∑ x : Fin (m * r) → Bool, Λ x) = 1 := by
      dsimp only [Λ]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hprod_sum (fun _ => pA), hprod_sum (fun _ => pB), hprod_sum (fun _ => lam₁)]
      have hpA_sum : (∑ y : Fin r → Bool, pA y) = 1 := by
        dsimp only [pA]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hlam₀_sum, hlam₂_sum]; ring
      have hpB_sum : (∑ y : Fin r → Bool, pB y) = 0 := by
        dsimp only [pB]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hlam₀_sum, hlam₂_sum]; ring
      rw [Finset.prod_eq_one fun _ _ => hpA_sum, Finset.prod_eq_one fun _ _ => hlam₁_sum,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpB_sum, zero_pow (by omega : m ≠ 0)]
      ring
    -- Orthogonality of `Λ * sgn (mpF)` for `S.card < D` (end of Theorem 5.1 proof):
    have hΛ_sgn : ∀ x : Fin (m * r) → Bool,
        Λ x * sgn (mpF x) =
          (1 / 2 : ℝ) * (∏ i : Fin m, pA (block x i)) -
          (1 / 2 : ℝ) * (∏ i : Fin m, pB (block x i)) -
          (1 / 2 : ℝ) * (∏ i : Fin m, lam₁ (block x i)) := fun x => by
      by_cases hall_nz : ∀ i : Fin m, block x i ≠ zeroVec
      · have hmp : mpF x = true := decide_eq_true fun i => by
          by_contra hnone; push Not at hnone
          exact hall_nz i (funext fun j => by
            cases h : x (finProdFinEquiv (i, j))
            · dsimp only [block, zeroVec]; exact h
            · exact False.elim (hnone j h))
        have hpA : (∏ i : Fin m, pA (block x i)) = ∏ i : Fin m, ((1 / 3 : ℝ) * lam₂ (block x i)) :=
          Finset.prod_congr rfl fun i _ => by simp [pA, lam₀, hall_nz i]
        have hpB : (∏ i : Fin m, pB (block x i)) = ∏ i : Fin m, ((1 / 3 : ℝ) * lam₂ (block x i)) :=
          Finset.prod_congr rfl fun i _ => by simp [pB, lam₀, hall_nz i]
        rw [hmp]; simp only [sgn, ↓reduceIte, Λ, hpA, hpB]; ring
      · push Not at hall_nz; obtain ⟨i₀, hi₀⟩ := hall_nz
        have hmp : mpF x = false := decide_eq_false fun hall => by
          obtain ⟨j₀, hj₀⟩ := hall i₀
          have : block x i₀ j₀ = false := congrFun hi₀ j₀
          dsimp only [block] at this; rw [hj₀] at this; exact Bool.noConfusion this
        have hlam1_prod : (∏ i : Fin m, lam₁ (block x i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, hlam₁_0])
        rw [hmp]; simp only [sgn, Bool.false_eq_true, ↓reduceIte, Λ, hlam1_prod]; ring
    refine ⟨Λ, fun x => le_trans (by positivity) (hΛ_low x), hΛ_sum, hΛ_low, fun S hS => ?_⟩
    change (∑ x : Fin (m * r) → Bool, Λ x * sgn (mpF x) * walshChi S x) = 0
    simp_rw [hΛ_sgn]
    -- Split `Λ * sgn(mpF)` into `(1/2)(pA^⊗m - lam₁^⊗m) - (1/2) pB^⊗m`:
    have hsplit_eq : ∀ x : Fin (m * r) → Bool,
        ((1 / 2 : ℝ) * (∏ i : Fin m, pA (block x i)) -
          (1 / 2 : ℝ) * (∏ i : Fin m, pB (block x i)) -
          (1 / 2 : ℝ) * (∏ i : Fin m, lam₁ (block x i))) * walshChi S x =
        (1 / 2 : ℝ) * ((∏ i : Fin m, pA (block x i)) - ∏ i : Fin m, lam₁ (block x i)) * walshChi S x -
        (1 / 2 : ℝ) * (∏ i : Fin m, pB (block x i)) * walshChi S x := fun _ => by ring
    simp_rw [hsplit_eq, Finset.sum_sub_distrib]
    -- Slice `S : Finset (Fin (m * r))` by block `i : Fin m`:
    let slice (i : Fin m) : Finset (Fin r) := Finset.univ.filter fun j : Fin r => finProdFinEquiv (i, j) ∈ S
    have hchi_prod : ∀ x : Fin (m * r) → Bool, walshChi S x = ∏ i : Fin m, walshChi (slice i) (block x i) := fun x => by
      dsimp only [walshChi, block]
      symm
      rw [← Finset.prod_sigma (f := fun p : Σ _ : Fin m, Fin r => sgn (x (finProdFinEquiv (p.1, p.2))))]
      refine Finset.prod_bij (fun p _ => finProdFinEquiv (p.1, p.2))
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
        (fun p₁ _ p₂ _ h => by
          have h' := finProdFinEquiv.injective h
          exact Sigma.ext (congrArg Prod.fst h') (heq_of_eq (congrArg Prod.snd h')))
        (fun k hk => ⟨⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Prod.mk.eta, Equiv.apply_symm_apply]; exact hk⟩⟩,
          by rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩)
        (fun _ _ => rfl)
    have hslice_sum : (∑ i : Fin m, (slice i).card) = S.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => finProdFinEquiv (p.1, p.2))
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
        (fun p₁ _ p₂ _ h => by
          have h' := finProdFinEquiv.injective h
          exact Sigma.ext (congrArg Prod.fst h') (heq_of_eq (congrArg Prod.snd h')))
        (fun k hk => ⟨⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Prod.mk.eta, Equiv.apply_symm_apply]; exact hk⟩⟩,
          by rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩)
    -- Term 1: `∑ ((pA^⊗m - lam₁^⊗m) * walshChi S) = 0` because `∀ i, (slice i).card < D ≤ D₀`:
    have hterm1 : (∑ x : Fin (m * r) → Bool,
        (1 / 2 : ℝ) * ((∏ i : Fin m, pA (block x i)) - ∏ i : Fin m, lam₁ (block x i)) * walshChi S x) = 0 := by
      have hrew : (∑ x : Fin (m * r) → Bool,
          (1 / 2 : ℝ) * ((∏ i : Fin m, pA (block x i)) - ∏ i : Fin m, lam₁ (block x i)) * walshChi S x) =
          (1 / 2 : ℝ) * ((∑ x : Fin (m * r) → Bool, ∏ i : Fin m, (pA (block x i) * walshChi (slice i) (block x i))) -
            ∑ x : Fin (m * r) → Bool, ∏ i : Fin m, (lam₁ (block x i) * walshChi (slice i) (block x i))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hchi_prod x]; ring
      rw [hrew, hprod_sum (fun i y => pA y * walshChi (slice i) y),
        hprod_sum (fun i y => lam₁ y * walshChi (slice i) y)]
      have hfactor_eq : ∀ i : Fin m,
          (∑ y : Fin r → Bool, pA y * walshChi (slice i) y) =
          ∑ y : Fin r → Bool, lam₁ y * walshChi (slice i) y := fun i => by
        have hsi_lt : (slice i).card < D₀ := by
          have hle : (slice i).card ≤ S.card := by
            rw [← hslice_sum]
            exact Finset.single_le_sum (f := fun i => (slice i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hdiff0 : (∑ y : Fin r → Bool, (pA y - lam₁ y) * walshChi (slice i) y) = 0 := by
          have hrw : ∀ y : Fin r → Bool, (pA y - lam₁ y) * walshChi (slice i) y =
              (4 / (3 * (1 - δ))) * (ψB y * walshChi (slice i) y) := fun y => by
            dsimp only [pA]; rw [hcomb_eq y]; ring
          simp_rw [hrw, ← Finset.mul_sum, hψB_orth (slice i) hsi_lt, mul_zero]
        have hsub : (∑ y : Fin r → Bool, pA y * walshChi (slice i) y) -
            (∑ y : Fin r → Bool, lam₁ y * walshChi (slice i) y) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simpa only [sub_mul] using hdiff0
        linarith
      rw [Finset.prod_congr rfl fun i _ => hfactor_eq i, sub_self, mul_zero]
    -- Term 2: `∑ (pB^⊗m * walshChi S) = 0` because `S.card < D ≤ m` forces some `slice i₀ = ∅`:
    have hterm2 : (∑ x : Fin (m * r) → Bool,
        (1 / 2 : ℝ) * (∏ i : Fin m, pB (block x i)) * walshChi S x) = 0 := by
      have hrew : (∑ x : Fin (m * r) → Bool, (1 / 2 : ℝ) * (∏ i : Fin m, pB (block x i)) * walshChi S x) =
          (1 / 2 : ℝ) * ∑ x : Fin (m * r) → Bool, ∏ i : Fin m, (pB (block x i) * walshChi (slice i) (block x i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.prod_mul_distrib, ← hchi_prod x]; ring
      rw [hrew, hprod_sum (fun i y => pB y * walshChi (slice i) y)]
      have hex_empty : ∃ i₀ : Fin m, slice i₀ = ∅ := by
        by_contra hall; push Not at hall
        have hge : m ≤ ∑ i : Fin m, (slice i).card := by
          calc m = ∑ _i : Fin m, 1 := by simp
            _ ≤ ∑ i : Fin m, (slice i).card := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex_empty
      have hpB_sum : (∑ y : Fin r → Bool, pB y * walshChi (slice i₀) y) = 0 := by
        rw [hi₀]; simp only [walshChi, Finset.prod_empty, mul_one]
        dsimp only [pB]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hlam₀_sum, hlam₂_sum]; ring
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hpB_sum, mul_zero]
    rw [hterm1, hterm2, sub_self]


/-! ## Section 2: Smooth Threshold-Degree Amplification (`Theorems 5.18` and `5.19`) -/

/-- Any Boolean function `f : (Fin n → Bool) → Bool` satisfies `D ≤ n` whenever
`HasSmoothThresholdDegGe f γ D` (since every Walsh character has degree at most `n`). -/
theorem hasSmoothThresholdDegGe_le_varCount {n D : ℕ} {γ : ℝ} {f : (Fin n → Bool) → Bool}
    (hf : HasSmoothThresholdDegGe f γ D) : D ≤ n := by
  by_contra hgt
  obtain ⟨μ, _, hsum, _, horth⟩ := hf
  have hzero : (∑ z : Fin n → Bool, μ z * (sgn (f z) * sgn (f z))) = 0 := by
    have hexp : ∀ z : Fin n → Bool,
        sgn (f z) = ∑ S : Finset (Fin n), fourierCoeff (fun w => sgn (f w)) S * walshChi S z :=
      fun z => fourier_expansion (fun w => sgn (f w)) z
    have hrw : (∑ z : Fin n → Bool, μ z * (sgn (f z) * sgn (f z))) =
        ∑ S : Finset (Fin n), fourierCoeff (fun w => sgn (f w)) S *
          ∑ z : Fin n → Bool, μ z * sgn (f z) * walshChi S z := by
      calc (∑ z : Fin n → Bool, μ z * (sgn (f z) * sgn (f z)))
          = ∑ z : Fin n → Bool, ∑ S : Finset (Fin n),
              fourierCoeff (fun w => sgn (f w)) S * (μ z * sgn (f z) * walshChi S z) :=
            Finset.sum_congr rfl fun z _ => by
              have h1 := hexp z
              calc μ z * (sgn (f z) * sgn (f z))
                  = μ z * (sgn (f z) * ∑ S : Finset (Fin n),
                      fourierCoeff (fun w => sgn (f w)) S * walshChi S z) := by rw [← h1]
                _ = ∑ S : Finset (Fin n),
                      fourierCoeff (fun w => sgn (f w)) S * (μ z * sgn (f z) * walshChi S z) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ S : Finset (Fin n), fourierCoeff (fun w => sgn (f w)) S *
              ∑ z : Fin n → Bool, μ z * sgn (f z) * walshChi S z := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    rw [hrw]
    exact Finset.sum_eq_zero fun S _ => by
      have hSc : S.card < D := lt_of_le_of_lt ((Finset.card_le_univ S).trans (by simp)) (Nat.lt_of_not_ge hgt)
      rw [horth S hSc, mul_zero]
  have hone : (∑ z : Fin n → Bool, μ z * (sgn (f z) * sgn (f z))) = 1 := by
    have hsq : ∀ z, μ z * (sgn (f z) * sgn (f z)) = μ z := fun z => by rw [← sq, sgn_sq, mul_one]
    simp_rw [hsq]; exact hsum
  linarith

/-- Negating the input bits of `f : (Fin n → Bool) → Bool` preserves `HasSmoothThresholdDegGe`. -/
theorem hasSmoothThresholdDegGe_neg_inputs {n D : ℕ} {γ : ℝ} {f : (Fin n → Bool) → Bool}
    (hf : HasSmoothThresholdDegGe f γ D) :
    HasSmoothThresholdDegGe (fun z => f (fun i => !z i)) γ D := by
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := hf
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z i => !z i
      invFun := fun z i => !z i
      left_inv := fun z => funext fun i => Bool.not_not (z i)
      right_inv := fun z => funext fun i => Bool.not_not (z i) }
  refine ⟨fun z => μ (e z), fun z => hnn (e z), ?_, fun z => hlow (e z), fun S hS => ?_⟩
  · exact Fintype.sum_equiv e (fun z => μ (e z)) μ (fun _ => rfl) |>.trans hsum
  · have hchi : ∀ z : Fin n → Bool, walshChi S z = (-1 : ℝ) ^ S.card * walshChi S (e z) := fun z => by
      dsimp only [walshChi, e]
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by
        cases hzi : z i <;> simp [hzi, sgn]
    have hrew : (∑ z : Fin n → Bool, μ (e z) * sgn (f (e z)) * walshChi S z) =
        (-1 : ℝ) ^ S.card * ∑ z : Fin n → Bool, μ (e z) * sgn (f (e z)) * walshChi S (e z) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [hchi z]; ring
    change (∑ z : Fin n → Bool, μ (e z) * sgn (f (e z)) * walshChi S z) = 0
    rw [hrew, Fintype.sum_equiv e (fun z => μ (e z) * sgn (f (e z)) * walshChi S (e z))
      (fun w => μ w * sgn (f w) * walshChi S w) (fun _ => rfl), horth S hS, mul_zero]

/-- Negating the output bit of `f : (Fin n → Bool) → Bool` preserves `HasSmoothThresholdDegGe`. -/
theorem hasSmoothThresholdDegGe_not {n D : ℕ} {γ : ℝ} {f : (Fin n → Bool) → Bool}
    (hf : HasSmoothThresholdDegGe f γ D) :
    HasSmoothThresholdDegGe (fun z => !f z) γ D := by
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := hf
  refine ⟨μ, hnn, hsum, hlow, fun S hS => ?_⟩
  have hneg : ∀ z, μ z * sgn (!f z) * walshChi S z = -(μ z * sgn (f z) * walshChi S z) := fun z => by
    cases f z <;> norm_num [sgn]
  simp_rw [hneg, Finset.sum_neg_distrib, horth S hS, neg_zero]

/-- Padding a Boolean function with unused trailing variables preserves `HasSmoothThresholdDegGe`. -/
theorem hasSmoothThresholdDegGe_pad {n N D : ℕ} {γ : ℝ} (hnN : n ≤ N)
    {f : (Fin n → Bool) → Bool} (hf : HasSmoothThresholdDegGe f γ D) :
    HasSmoothThresholdDegGe (fun x : Fin N → Bool => f (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩)) γ D := by
  classical
  obtain ⟨μ, hnn, hsum, hlow, horth⟩ := hf
  let e : (Fin N → Bool) ≃ (Fin n → Bool) × (Fin (N - n) → Bool) :=
    { toFun := fun x =>
        (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩,
         fun j => x ⟨n + j.val, by omega⟩)
      invFun := fun p k =>
        if hk : k.val < n then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - n, by omega⟩
      left_inv := fun x => funext fun k => by
        by_cases hk : k.val < n
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      right_inv := fun p => Prod.ext (funext fun i => by simp [i.isLt])
        (funext fun j => by simp [show ¬ n + j.val < n by omega]) }
  let μN (x : Fin N → Bool) : ℝ := μ (e x).1 / ((2 ^ (N - n) : ℕ) : ℝ)
  have hcard_tail : Fintype.card (Fin (N - n) → Bool) = 2 ^ (N - n) := by simp
  have h2pow_eq : ((2 ^ N : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * ((2 ^ (N - n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hnN]
  refine ⟨μN, fun x => div_nonneg (hnn _) (by positivity), ?_, fun x => ?_, fun S hS => ?_⟩
  · have hrew := Fintype.sum_equiv e μN (fun p => μ p.1 / ((2 ^ (N - n) : ℕ) : ℝ)) (fun _ => rfl)
    rw [hrew, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, hcard_tail, nsmul_eq_mul]
    have hcan : ∀ z : Fin n → Bool,
        ((2 ^ (N - n) : ℕ) : ℝ) * (μ z / ((2 ^ (N - n) : ℕ) : ℝ)) = μ z := fun z =>
      mul_div_cancel₀ _ (by positivity)
    simp_rw [hcan]; exact hsum
  · dsimp only [μN]
    rw [h2pow_eq, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (hlow (e x).1) (by positivity)
  · by_cases hsub : ∀ k ∈ S, k.val < n
    · let S' : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ ∈ S
      have hS'_card : S'.card = S.card := by
        refine Finset.card_bij (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ : Fin N))
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
          (fun k hk => ⟨⟨k.val, hsub k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
      have hchi : ∀ x : Fin N → Bool, walshChi S x = walshChi S' (e x).1 := fun x => by
        dsimp only [walshChi, e]
        symm
        refine Finset.prod_bij (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ : Fin N))
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
          (fun k hk => ⟨⟨k.val, hsub k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
          (fun _ _ => rfl)
      have hrew := Fintype.sum_equiv e
        (fun x => μN x * sgn (f (e x).1) * walshChi S x)
        (fun p => (μ p.1 / ((2 ^ (N - n) : ℕ) : ℝ)) * sgn (f p.1) * walshChi S' p.1)
        (fun x => by dsimp only [μN]; rw [hchi x])
      change (∑ x : Fin N → Bool, μN x * sgn (f (e x).1) * walshChi S x) = 0
      rw [hrew, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, hcard_tail, nsmul_eq_mul]
      have hcan : ∀ z : Fin n → Bool,
          ((2 ^ (N - n) : ℕ) : ℝ) * (μ z / ((2 ^ (N - n) : ℕ) : ℝ) * sgn (f z) * walshChi S' z) =
            μ z * sgn (f z) * walshChi S' z := fun z => by
        have hpos : ((2 ^ (N - n) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      simp_rw [hcan]; exact horth S' (by omega)
    · push Not at hsub
      obtain ⟨k₀, hk₀S, hk₀_ge⟩ := hsub
      let flip (x : Fin N → Bool) : Fin N → Bool := Function.update x k₀ (!x k₀)
      have hflip_inv : Function.Involutive flip := fun x => funext fun k => by
        by_cases hk : k = k₀
        · subst hk; simp [flip]
        · simp [flip, hk]
      let ef : (Fin N → Bool) ≃ (Fin N → Bool) := hflip_inv.toPerm
      have hterm_neg : ∀ x : Fin N → Bool,
          μN (ef x) * sgn (f (e (ef x)).1) * walshChi S (ef x) =
            -(μN x * sgn (f (e x).1) * walshChi S x) := fun x => by
        have he1 : (e (ef x)).1 = (e x).1 := funext fun i => by
          dsimp only [e, ef, Function.Involutive.toPerm, Equiv.coe_fn_mk, flip]
          exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) _ _
        have hchi_neg : walshChi S (ef x) = -walshChi S x := by
          dsimp only [walshChi]
          rw [← Finset.mul_prod_erase S _ hk₀S, ← Finset.mul_prod_erase S _ hk₀S]
          have hrest : (∏ i ∈ S.erase k₀, sgn (ef x i)) = ∏ i ∈ S.erase k₀, sgn (x i) :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
              dsimp only [ef, Function.Involutive.toPerm, Equiv.coe_fn_mk, flip]
              rw [Function.update_of_ne hne]
          have hk0 : sgn (ef x k₀) = -sgn (x k₀) := by
            dsimp only [ef, Function.Involutive.toPerm, Equiv.coe_fn_mk, flip]
            rw [Function.update_self]; cases x k₀ <;> norm_num [sgn]
          rw [hrest, hk0]; ring
        dsimp only [μN]; rw [he1, hchi_neg]; ring
      have hsum_eq := Fintype.sum_equiv ef
        (fun x => μN (ef x) * sgn (f (e (ef x)).1) * walshChi S (ef x))
        (fun x => μN x * sgn (f (e x).1) * walshChi S x) (fun _ => rfl)
      simp_rw [hterm_neg, Finset.sum_neg_distrib] at hsum_eq
      change (∑ x : Fin N → Bool, μN x * sgn (f (e x).1) * walshChi S x) = 0
      linarith

/-- Proposition 5.4 (product closure of `InSmoothDistDelta` specialized to 1-D factors):
the tensor product of `k` distributions in `InSmoothDistDelta 1 K 1` lies in
`InSmoothDistDelta k K k`. -/
private theorem inSmoothDistDelta_vecTensor {k : ℕ} {K : ℝ} (lam : Fin k → ℕ → ℝ)
    (hlam : ∀ i : Fin k, InSmoothDistDelta 1 K 1 (fun u : Fin 1 → ℕ => lam i (u 0))) :
    InSmoothDistDelta k K k (fun v : Fin k → ℕ => ∏ i : Fin k, lam i (v i)) := by
  classical
  choose a1 r1 hwt1 hsupp1 hnn1 hsum1 hsm1 using hlam
  let a : Fin k → ℕ := fun i => a1 i 0
  let r : Fin k → ℕ := fun i => r1 i 0
  have hwt : vecWeight a ≤ k := by
    calc vecWeight a = ∑ i : Fin k, a1 i 0 := rfl
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by simpa [vecWeight] using hwt1 i
      _ = k := by simp
  refine ⟨a, r, hwt, fun v hv i => ?_, fun v => Finset.prod_nonneg fun i _ => hnn1 i (fun _ => v i), ?_, ?_⟩
  · have hne : lam i (v i) ≠ 0 := fun h0 => hv (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    exact hsupp1 i (fun _ => v i) hne 0
  · rw [piFinset_prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    have hbij : (∑ t ∈ Finset.Icc (a i) (a i + r i), lam i t) =
        ∑ u ∈ Fintype.piFinset (fun j : Fin 1 => Finset.Icc (a1 i j) (a1 i j + r1 i j)), lam i (u 0) :=
      Finset.sum_bij (fun t _ _ => t)
        (fun t ht => Fintype.mem_piFinset.mpr fun j => by rw [Fin.eq_zero j]; exact ht)
        (fun _ _ _ _ h => congrFun h 0)
        (fun u hu => ⟨u 0, Fintype.mem_piFinset.mp hu 0, funext fun j => by rw [Fin.eq_zero j]⟩)
        (fun _ _ => rfl)
    rw [hbij]; exact hsum1 i
  · intro v hv v' hv'
    rw [Finset.abs_prod, Finset.abs_prod]
    dsimp only [vecDist]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nn Finset.univ _ _ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have hv1 : (fun _ : Fin 1 => v i) ∈ shiftedBox (a1 i) (r1 i) :=
      Fintype.mem_piFinset.mpr fun j => by rw [Fin.eq_zero j]; exact Fintype.mem_piFinset.mp hv i
    have hv1' : (fun _ : Fin 1 => v' i) ∈ shiftedBox (a1 i) (r1 i) :=
      Fintype.mem_piFinset.mpr fun j => by rw [Fin.eq_zero j]; exact Fintype.mem_piFinset.mp hv' i
    simpa [vecDist] using hsm1 i (fun _ => v i) hv1 (fun _ => v' i) hv1'

/-- Helper for Theorem 5.18 (Part 4): bounds the global min-smoothness normalization factor by
`(C * n * m * R) ^ (9 * d) / 4` for `C = 2 ^ 24 / c ^ 12`. -/
private theorem thm518_param_norm {n m r R d : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r) (hrR : r ≤ R) (hd1 : 1 ≤ d)
    (hd_nm : 4 * d ≤ n * m) :
    (2 : ℝ) ^ (3 * d + 1) * (3 * (m : ℝ) / c) ^ (4 * d + 1) *
      (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) ≤
      ((2 ^ 24 / c ^ 12) * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) / 4 := by
  have hR1 : 1 ≤ R := le_trans hr hrR
  have hchoose_pow : ∀ a : ℕ, ((a.choose d : ℕ) : ℝ) ≤ (a : ℝ) ^ d := fun a => by
    have hnat : a.choose d ≤ a ^ d := by
      have h1 := Nat.descFactorial_le_pow a d
      have h2 := Nat.descFactorial_eq_factorial_mul_choose a d
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)).trans (h2.symm.le.trans h1)
    exact_mod_cast hnat
  have hbin_bd : (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) ≤
      (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) := by
    have h1 : (((n * m + d).choose d : ℕ) : ℝ) ≤ (((2 * n * m * R : ℕ) : ℝ)) ^ d := by
      refine (hchoose_pow (n * m + d)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d)
      have hnat : n * m + d ≤ 2 * n * m * R := by
        have : n * m ≤ n * m * R := Nat.le_mul_of_pos_right _ hR1
        have : 2 * n * m * R = 2 * (n * m * R) := by ring
        omega
      exact_mod_cast hnat
    have h2 : (((n * m * R).choose d : ℕ) : ℝ) ≤ (((2 * n * m * R : ℕ) : ℝ)) ^ d := by
      refine (hchoose_pow (n * m * R)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d)
      have hnat : n * m * R ≤ 2 * n * m * R := by
        rw [show 2 * n * m * R = 2 * (n * m * R) by ring]; exact Nat.le_mul_of_pos_left _ (by decide)
      exact_mod_cast hnat
    have h3 : (((n * m + d).choose d : ℕ) : ℝ) ^ 3 ≤ ((((2 * n * m * R : ℕ) : ℝ)) ^ d) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    calc (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ)
        ≤ ((((2 * n * m * R : ℕ) : ℝ)) ^ d) ^ 3 * (((2 * n * m * R : ℕ) : ℝ)) ^ d :=
          mul_le_mul h3 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h2pow_3d : (2 : ℝ) ^ (3 * d + 1) ≤ (16 : ℝ) ^ d := by
    calc (2 : ℝ) ^ (3 * d + 1) ≤ (2 : ℝ) ^ (4 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (16 : ℝ) ^ d := by rw [pow_mul]; norm_num
  have h3mc : (3 * (m : ℝ) / c) ^ (4 * d + 1) ≤ ((3 / c) ^ 5 * (m : ℝ) ^ 5) ^ d := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbase_ge1 : (1 : ℝ) ≤ 3 * (m : ℝ) / c := (one_le_div hc0).mpr (by linarith)
    calc (3 * (m : ℝ) / c) ^ (4 * d + 1) ≤ (3 * (m : ℝ) / c) ^ (5 * d) :=
          pow_le_pow_right₀ hbase_ge1 (by omega)
      _ = ((3 * (m : ℝ) / c) ^ 5) ^ d := by rw [pow_mul]
      _ = ((3 / c) ^ 5 * (m : ℝ) ^ 5) ^ d := by congr 1; ring
  have hC_ge1 : (1 : ℝ) ≤ 2 ^ 24 / c ^ 12 := by
    rw [one_le_div (pow_pos hc0 12)]
    exact (pow_le_one₀ hc0.le hc1.le).trans (by norm_num)
  have hcoef_le : (4 : ℝ) * (16 * (3 / c) ^ 5 * 16) ≤ (2 ^ 24 / c ^ 12) ^ 9 := by
    have h1 : (4 : ℝ) * (16 * (3 / c) ^ 5 * 16) = 248832 / c ^ 5 := by ring
    rw [h1]
    have h2 : 248832 / c ^ 5 ≤ 2 ^ 24 / c ^ 12 := by
      rw [div_le_div_iff₀ (pow_pos hc0 5) (pow_pos hc0 12)]
      have hc7 : c ^ 7 ≤ 1 := pow_le_one₀ hc0.le hc1.le
      calc 248832 * c ^ 12 = (248832 * c ^ 7) * c ^ 5 := by ring
        _ ≤ (248832 * 1) * c ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hc0.le 5)
        _ ≤ 2 ^ 24 * c ^ 5 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hc0.le 5)
    exact h2.trans (le_self_pow₀ hC_ge1 (by decide))
  have h4_le : (4 : ℝ) * (16 * (3 / c) ^ 5 * 16) ^ d ≤ (2 ^ 24 / c ^ 12) ^ (9 * d) := by
    calc (4 : ℝ) * (16 * (3 / c) ^ 5 * 16) ^ d
        ≤ (4 : ℝ) ^ d * (16 * (3 / c) ^ 5 * 16) ^ d :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ = (4 * (16 * (3 / c) ^ 5 * 16)) ^ d := (mul_pow _ _ _).symm
      _ ≤ ((2 ^ 24 / c ^ 12) ^ 9) ^ d := pow_le_pow_left₀ (by positivity) hcoef_le d
      _ = (2 ^ 24 / c ^ 12) ^ (9 * d) := by rw [← pow_mul]
  have hm5_le : ((m : ℝ) ^ 5) ^ d * ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (4 * d) ≤
      ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have hm_le : (m : ℝ) ≤ (n : ℝ) * (m : ℝ) * (R : ℝ) := by
      have h1 : (m : ℝ) ≤ (n : ℝ) * (m : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg m) hn1R
      exact h1.trans (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hR1R)
    calc ((m : ℝ) ^ 5) ^ d * ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (4 * d)
        ≤ (((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ 5) ^ d * ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (4 * d) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 5) d) (by positivity)
      _ = ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [le_div_iff₀ (by norm_num)]
  calc (2 : ℝ) ^ (3 * d + 1) * (3 * (m : ℝ) / c) ^ (4 * d + 1) *
          (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) * 4
      = 4 * ((2 : ℝ) ^ (3 * d + 1) * (3 * (m : ℝ) / c) ^ (4 * d + 1)) *
          ((((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((16 : ℝ) ^ d * ((3 / c) ^ 5 * (m : ℝ) ^ 5) ^ d) *
          (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul h2pow_3d h3mc (by positivity) (by positivity)) (by norm_num))
          hbin_bd (by positivity) (by positivity)
    _ = (4 * (16 * (3 / c) ^ 5 * 16) ^ d) *
          (((m : ℝ) ^ 5) ^ d * ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (4 * d)) := by
        have h2nmR : (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) =
            (16 : ℝ) ^ d * ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (4 * d) := by
          push_cast; rw [show (2 : ℝ) * (n : ℝ) * (m : ℝ) * (R : ℝ) = 2 * ((n : ℝ) * (m : ℝ) * (R : ℝ)) by ring,
            mul_pow, pow_mul]; norm_num
        have h16 : ((16 : ℝ) * (3 / c) ^ 5 * 16) ^ d =
            (16 : ℝ) ^ d * ((3 / c) ^ 5) ^ d * (16 : ℝ) ^ d := by
          rw [mul_pow, mul_pow]
        rw [h2nmR, h16, mul_pow]; ring
    _ ≤ (2 ^ 24 / c ^ 12) ^ (9 * d) * ((n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) :=
        mul_le_mul h4_le hm5_le (by positivity) (by positivity)
    _ = ((2 ^ 24 / c ^ 12) * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) := by
        rw [← mul_pow]; congr 1; ring

/-- Helper for Theorem 5.18: verifies the parameter inequalities (5.118)–(5.121) for
`C = 2 ^ 24 / c ^ 12`. -/
private theorem thm518_param_ineqs {n m r R θ d : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r) (hrR : r ≤ R) (hd1 : 1 ≤ d)
    (hθ : (2 ^ 24 / c ^ 12) * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) ≤ (θ : ℝ))
    (hd_nm : (d : ℝ) ≤ (1 / (2 ^ 24 / c ^ 12)) * ((n * m : ℕ) : ℝ))
    (hd_θ : (d : ℝ) ≤ (1 / (2 ^ 24 / c ^ 12)) * (θ : ℝ) /
      (Real.sqrt (r : ℝ) * (1 + Real.log ((2 * n * m * R : ℕ) : ℝ)))) :
    let C : ℝ := 2 ^ 24 / c ^ 12
    let δ : ℝ := (2 : ℝ) ^ (-(c * (θ : ℝ) / (2 * Real.sqrt (r : ℝ))))
    (n * m ≤ θ ∧ 3 * d < θ - n * m ∧ 3 * d < n * m * R ∧ d ≤ n * m * R) ∧
    (8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 / c) * (1 + Real.log ((n * m : ℕ) : ℝ)) ≤ (θ : ℝ)) ∧
    (δ < 1 ∧ (2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1) *
      (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) * (δ / (1 - δ)) ≤ 1 / 2) ∧
    ((2 : ℝ) ^ (3 * d + 1) * (3 * (m : ℝ) / c) ^ (4 * d + 1) *
      (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) ≤
      (C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) / 4) := by
  intro C δ
  have hC_ge : (2 ^ 24 : ℝ) ≤ C := by
    have hc12 : c ^ 12 ≤ 1 := pow_le_one₀ hc0.le hc1.le
    dsimp only [C]; rw [le_div_iff₀ (pow_pos hc0 12)]; linarith
  have hC_pos : 0 < C := by linarith
  have hnm_pos : 1 ≤ n * m := Nat.mul_pos hn hm
  have hR1 : 1 ≤ R := le_trans hr hrR
  have hL2nm_ge1 : 1 ≤ 1 + Real.log ((2 * n * m : ℕ) : ℝ) := by
    have h2nm : 1 ≤ 2 * n * m := by rw [mul_assoc]; exact Nat.mul_pos (by decide) hnm_pos
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((2 * n * m : ℕ) : ℝ) by exact_mod_cast h2nm)]
  have hL2nmR_ge1 : 1 ≤ 1 + Real.log ((2 * n * m * R : ℕ) : ℝ) := by
    have h2nmR : 1 ≤ 2 * n * m * R := by
      rw [mul_assoc 2 n m]; exact Nat.mul_pos (Nat.mul_pos (by decide) hnm_pos) hR1
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((2 * n * m * R : ℕ) : ℝ) by exact_mod_cast h2nmR)]
  have hθ_ge_nm : 100 * ((n * m : ℕ) : ℝ) ≤ (θ : ℝ) := by
    have h1 : (100 : ℝ) * ((n * m : ℕ) : ℝ) ≤ C * ((n * m : ℕ) : ℝ) * 1 := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact h1.trans ((mul_le_mul_of_nonneg_left hL2nm_ge1 (mul_nonneg hC_pos.le (Nat.cast_nonneg _))).trans hθ)
  have hd_le_small : 4 * (d : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
    have h1 : (1 / C : ℝ) ≤ 1 / 4 := by rw [one_div_le_one_div hC_pos (by norm_num)]; linarith
    have h2 : (d : ℝ) ≤ (1 / 4 : ℝ) * ((n * m : ℕ) : ℝ) :=
      hd_nm.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
    linarith
  have hd_nat : 4 * d ≤ n * m := by exact_mod_cast hd_le_small
  have hpart1 : n * m ≤ θ ∧ 3 * d < θ - n * m ∧ 3 * d < n * m * R ∧ d ≤ n * m * R := by
    have h1 : 100 * (n * m) ≤ θ := by exact_mod_cast hθ_ge_nm
    have h3 : n * m ≤ n * m * R := Nat.le_mul_of_pos_right _ hR1
    omega
  have hpart2 : 8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 / c) * (1 + Real.log ((n * m : ℕ) : ℝ)) ≤ (θ : ℝ) := by
    have hlog_le : 1 + Real.log ((n * m : ℕ) : ℝ) ≤ 1 + Real.log ((2 * n * m : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast hnm_pos
      have hle : ((n * m : ℕ) : ℝ) ≤ ((2 * n * m : ℕ) : ℝ) := by
        have hnat : n * m ≤ 2 * n * m := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
        exact_mod_cast hnat
      linarith [Real.log_le_log hpos hle]
    have hcoef : 8 * Real.exp 1 * (1 / c) ≤ C := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h1 : 8 * Real.exp 1 * (1 / c) ≤ 24 / c := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hc0.le
      have h2 : 24 / c ≤ C := by
        dsimp only [C]
        rw [div_le_div_iff₀ hc0 (pow_pos hc0 12)]
        have hc11 : c ^ 11 ≤ 1 := pow_le_one₀ hc0.le hc1.le
        calc 24 * c ^ 12 = (24 * c ^ 11) * c := by ring
          _ ≤ (24 * 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc0.le
          _ ≤ 2 ^ 24 * c := mul_le_mul_of_nonneg_right (by norm_num) hc0.le
      exact h1.trans h2
    calc 8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 / c) * (1 + Real.log ((n * m : ℕ) : ℝ))
        = (8 * Real.exp 1 * (1 / c)) * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) := by ring
      _ ≤ C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) hlog_le
            (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) by exact_mod_cast hnm_pos)])
            (mul_nonneg hC_pos.le (Nat.cast_nonneg _))
      _ ≤ (θ : ℝ) := hθ
  have hchoose_pow : ∀ a : ℕ, ((a.choose d : ℕ) : ℝ) ≤ (a : ℝ) ^ d := fun a => by
    have hnat : a.choose d ≤ a ^ d := by
      have h1 := Nat.descFactorial_le_pow a d
      have h2 := Nat.descFactorial_eq_factorial_mul_choose a d
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)).trans (h2.symm.le.trans h1)
    exact_mod_cast hnat
  have hbin_bd : (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) ≤
      (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) := by
    have h1 : (((n * m + d).choose d : ℕ) : ℝ) ≤ (((2 * n * m * R : ℕ) : ℝ)) ^ d := by
      refine (hchoose_pow (n * m + d)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d)
      have hnat : n * m + d ≤ 2 * n * m * R := by
        have : n * m ≤ n * m * R := Nat.le_mul_of_pos_right _ hR1
        have : 2 * n * m * R = 2 * (n * m * R) := by ring
        omega
      exact_mod_cast hnat
    have h2 : (((n * m * R).choose d : ℕ) : ℝ) ≤ (((2 * n * m * R : ℕ) : ℝ)) ^ d := by
      refine (hchoose_pow (n * m * R)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d)
      have hnat : n * m * R ≤ 2 * n * m * R := by
        rw [show 2 * n * m * R = 2 * (n * m * R) by ring]; exact Nat.le_mul_of_pos_left _ (by decide)
      exact_mod_cast hnat
    have h3 : (((n * m + d).choose d : ℕ) : ℝ) ^ 3 ≤ ((((2 * n * m * R : ℕ) : ℝ)) ^ d) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    calc (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ)
        ≤ ((((2 * n * m * R : ℕ) : ℝ)) ^ d) ^ 3 * (((2 * n * m * R : ℕ) : ℝ)) ^ d :=
          mul_le_mul h3 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h2pow_3d : (2 : ℝ) ^ (3 * d + 1) ≤ (16 : ℝ) ^ d := by
    calc (2 : ℝ) ^ (3 * d + 1) ≤ (2 : ℝ) ^ (4 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (16 : ℝ) ^ d := by rw [pow_mul]; norm_num
  have hinv_c_pow : (1 / c) ^ (4 * d + 1) ≤ (1 / c ^ 5) ^ d := by
    have hge1 : (1 : ℝ) ≤ 1 / c := (one_le_div hc0).mpr hc1.le
    calc (1 / c) ^ (4 * d + 1) ≤ (1 / c) ^ (5 * d) := pow_le_pow_right₀ hge1 (by omega)
      _ = ((1 / c) ^ 5) ^ d := by rw [pow_mul]
      _ = (1 / c ^ 5) ^ d := by rw [one_div_pow]
  have hpart3 : δ < 1 ∧ (2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1) *
      (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) * (δ / (1 - δ)) ≤ 1 / 2 := by
    let L := 1 + Real.log ((2 * n * m * R : ℕ) : ℝ)
    have hL_ge1 : 1 ≤ L := hL2nmR_ge1
    have hθ_lb : C * (d : ℝ) * (Real.sqrt (r : ℝ) * L) ≤ (θ : ℝ) := by
      have h1 := hd_θ
      have hden_pos : 0 < C * (Real.sqrt (r : ℝ) * L) :=
        mul_pos hC_pos (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr)) (by linarith))
      rw [one_div_mul_eq_div, div_div, le_div_iff₀ hden_pos] at h1
      calc C * (d : ℝ) * (Real.sqrt (r : ℝ) * L)
          = (d : ℝ) * (C * (Real.sqrt (r : ℝ) * L)) := by ring
        _ ≤ (θ : ℝ) := h1
    have hexp_lb : (c * C / 2) * (d : ℝ) * L ≤ c * (θ : ℝ) / (2 * Real.sqrt (r : ℝ)) := by
      have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
      rw [le_div_iff₀ (mul_pos (by norm_num) hsr_pos)]
      have hmul := mul_le_mul_of_nonneg_left hθ_lb hc0.le
      have : (c * C / 2) * (d : ℝ) * L * (2 * Real.sqrt (r : ℝ)) =
          c * (C * (d : ℝ) * (Real.sqrt (r : ℝ) * L)) := by ring
      linarith
    have hcc_lb : 20 + 10 / c ≤ c * C / 2 := by
      dsimp only [C]
      have hrew : c * (2 ^ 24 / c ^ 12) / 2 = 2 ^ 23 / c ^ 11 := by field_simp [hc0.ne']
      rw [hrew]
      have h1 : 20 + 10 / c ≤ 30 / c := by
        have h20 : (20 : ℝ) ≤ 20 / c := (le_div_iff₀ hc0).mpr (by linarith)
        have hsum : 20 / c + 10 / c = 30 / c := by ring
        linarith
      have h2 : 30 / c ≤ 2 ^ 23 / c ^ 11 := by
        rw [div_le_div_iff₀ hc0 (pow_pos hc0 11)]
        have hc10 : c ^ 10 ≤ 1 := pow_le_one₀ hc0.le hc1.le
        have hstep : 30 * c ^ 11 ≤ 30 * c := by
          calc 30 * c ^ 11 = (30 * c ^ 10) * c := by ring
            _ ≤ (30 * 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc0.le
            _ = 30 * c := by ring
        linarith
      exact h1.trans h2
    have h2_le_exp : ∀ x : ℝ, 0 ≤ x → Real.exp x ≤ (2 : ℝ) ^ (2 * x) := fun x hx => by
      have h1 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num; linarith [Real.exp_one_lt_d9]
      calc Real.exp x = (Real.exp 1) ^ x := by rw [← Real.exp_mul, one_mul]
        _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ x := Real.rpow_le_rpow (Real.exp_pos 1).le h1 hx
        _ = (2 : ℝ) ^ (2 * x) := by rw [← Real.rpow_mul (by norm_num)]
    have harg_le : (((2 * n * m * R : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 * L) := by
      have h2nmR : 1 ≤ 2 * n * m * R := by
        rw [mul_assoc 2 n m]; exact Nat.mul_pos (Nat.mul_pos (by decide) hnm_pos) hR1
      have hpos : (0 : ℝ) < ((2 * n * m * R : ℕ) : ℝ) := by exact_mod_cast h2nmR
      calc (((2 * n * m * R : ℕ) : ℝ)) = Real.exp (Real.log ((2 * n * m * R : ℕ) : ℝ)) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by dsimp only [L]; linarith)
        _ ≤ (2 : ℝ) ^ (2 * L) := h2_le_exp L (by linarith)
    have h16c_le : (16 : ℝ) / c ^ 5 ≤ (2 : ℝ) ^ (4 + 10 / c) := by
      have hinv : 1 / c ≤ (2 : ℝ) ^ (2 / c) := by
        have h1 : 1 / c ≤ Real.exp (1 / c) := by linarith [Real.add_one_le_exp (1 / c)]
        exact h1.trans ((h2_le_exp (1 / c) (div_nonneg zero_le_one hc0.le)).trans_eq (by congr 1; ring))
      calc (16 : ℝ) / c ^ 5 = (2 : ℝ) ^ (4 : ℝ) * (1 / c) ^ 5 := by norm_num [one_div_pow, div_eq_mul_inv]
        _ ≤ (2 : ℝ) ^ (4 : ℝ) * ((2 : ℝ) ^ (2 / c)) ^ 5 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg zero_le_one hc0.le) hinv 5)
              (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (4 + 10 / c) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / c)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
    have hpre_le : (2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1) *
        (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) := by
      calc (2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1) *
              (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ)
          = ((2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1)) *
              ((((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ)) := by ring
        _ ≤ ((16 : ℝ) ^ d * (1 / c ^ 5) ^ d) * (((2 * n * m * R : ℕ) : ℝ)) ^ (4 * d) :=
            mul_le_mul (mul_le_mul h2pow_3d hinv_c_pow (by positivity) (by positivity))
              hbin_bd (by positivity) (by positivity)
        _ = (16 / c ^ 5) ^ d * ((((2 * n * m * R : ℕ) : ℝ)) ^ 4) ^ d := by
            rw [← mul_pow, ← pow_mul]; ring_nf
        _ ≤ ((2 : ℝ) ^ (4 + 10 / c)) ^ d * (((2 : ℝ) ^ (2 * L)) ^ 4) ^ d :=
            mul_le_mul (pow_le_pow_left₀ (div_nonneg (by norm_num) (pow_nonneg hc0.le 5)) h16c_le d)
              (pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) 4)
                (pow_le_pow_left₀ (Nat.cast_nonneg _) harg_le 4) d)
              (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) d)
              (pow_nonneg (Real.rpow_nonneg (by norm_num) _) d)
        _ = (2 : ℝ) ^ ((4 + 10 / c) * (d : ℝ) + 8 * (d : ℝ) * L) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 + 10 / c)), ← Real.rpow_mul (by norm_num),
              ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (2 * L)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h1 : (4 + 10 / c) * (d : ℝ) ≤ (4 + 10 / c) * (d : ℝ) * L :=
              le_mul_of_one_le_right (mul_nonneg (add_nonneg (by norm_num) (div_nonneg (by norm_num) hc0.le))
                (Nat.cast_nonneg d)) hL_ge1
            linarith
    have hδ_le : δ ≤ (2 : ℝ) ^ (-((20 + 10 / c) * (d : ℝ) * L)) := by
      dsimp only [δ]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : (20 + 10 / c) * (d : ℝ) * L ≤ (c * C / 2) * (d : ℝ) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc_lb (Nat.cast_nonneg d)) (by linarith)
      linarith
    have hdL : (1 : ℝ) ≤ (d : ℝ) * L := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact one_le_mul_of_one_le_of_one_le hdR hL_ge1
    have hδ_half : δ ≤ 1 / 2 := by
      have hle1 : (2 : ℝ) ^ (-((20 + 10 / c) * (d : ℝ) * L)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h20 : (20 : ℝ) ≤ 20 + 10 / c := by linarith [div_pos (by norm_num : (0 : ℝ) < 10) hc0]
        have h20dL : (20 : ℝ) ≤ (20 + 10 / c) * ((d : ℝ) * L) :=
          le_trans (by norm_num) (mul_le_mul h20 hdL (by norm_num) (by linarith))
        have hrew : (20 + 10 / c) * (d : ℝ) * L = (20 + 10 / c) * ((d : ℝ) * L) := by ring
        linarith
      exact hδ_le.trans (hle1.trans (by norm_num [Real.rpow_neg]))
    have hδ_rat : δ / (1 - δ) ≤ 2 * δ := by
      rw [div_le_iff₀ (by linarith)]
      have hδ_nn : 0 ≤ δ := Real.rpow_nonneg (by norm_num) _
      have h1 : (1 : ℝ) ≤ 2 * (1 - δ) := by linarith
      calc δ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * (2 * (1 - δ)) := mul_le_mul_of_nonneg_left h1 hδ_nn
        _ = 2 * δ * (1 - δ) := by ring
    refine ⟨by linarith, ?_⟩
    have hprod_le : (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * (2 * δ) ≤ 1 / 2 := by
      have hmul : (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * δ ≤ (2 : ℝ) ^ (-(8 * (d : ℝ) * L)) := by
        calc (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * δ
            ≤ (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * (2 : ℝ) ^ (-((20 + 10 / c) * (d : ℝ) * L)) :=
              mul_le_mul_of_nonneg_left hδ_le (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-(8 * (d : ℝ) * L)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hneg8 : (2 : ℝ) ^ (-(8 * (d : ℝ) * L)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hrew : 8 * (d : ℝ) * L = 8 * ((d : ℝ) * L) := by ring
        linarith
      have h2m2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num [Real.rpow_neg]
      have hprod : (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * δ ≤ 1 / 4 :=
        hmul.trans (hneg8.trans_eq h2m2)
      have hrew2 : (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * (2 * δ) =
          2 * ((2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * δ) := by ring
      rw [hrew2]; linarith
    calc (2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1) *
            (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) * (δ / (1 - δ))
        ≤ (2 : ℝ) ^ ((12 + 10 / c) * (d : ℝ) * L) * (2 * δ) :=
          mul_le_mul hpre_le hδ_rat (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))
            (Real.rpow_nonneg (by norm_num) _)
      _ ≤ 1 / 2 := hprod_le
  exact ⟨hpart1, hpart2, hpart3, thm518_param_norm hc0 hc1 hn hm hr hrR hd1 hd_nat⟩

/-- Helper for Theorem 5.18 (Steps 1–2): for each `z : Fin n → Bool`, truncates the `n`-fold
product `Λ_z = ⨂_{i < n} Λ_{z i}` to `X_{≤θ}` via `sw19_lemma_3_6` and `cor511_zero_tail_conv`,
preserving `(d + 1)`-orthogonality, support inclusion, and `|Λ_z - Λ̃_z| ≤ (1/2) Λ_z` on `X_{≤θ}`. -/
private theorem thm518_step1_2_trunc {n m r R θ d : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r) (_hrR : r ≤ R)
    (hnm_θ : n * m ≤ θ) (hdθ : 3 * d < θ - n * m)
    (hL36_θ : 8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 / c) * (1 + Real.log ((n * m : ℕ) : ℝ)) ≤ (θ : ℝ))
    (hδ1 : (2 : ℝ) ^ (-(c * (θ : ℝ) / (2 * Real.sqrt (r : ℝ)))) < 1)
    (hpre_half : (2 : ℝ) ^ (3 * d + 1) * (1 / c) ^ (4 * d + 1) *
      (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) *
      ((2 : ℝ) ^ (-(c * (θ : ℝ) / (2 * Real.sqrt (r : ℝ)))) /
        (1 - (2 : ℝ) ^ (-(c * (θ : ℝ) / (2 * Real.sqrt (r : ℝ)))))) ≤ 1 / 2)
    (Λ₀ Λ₁ : (Fin m → ℕ) → ℝ)
    (w₀ w₁ : Fin 2 × Finset (Fin m) → ℝ) (fac : Fin 2 × Finset (Fin m) → Fin m → ℕ → ℝ)
    (hw₀_nn : ∀ idx, 0 ≤ w₀ idx) (hw₁_nn : ∀ idx, 0 ≤ w₁ idx)
    (hΛ₀_conv : ∀ v ∈ boxSet (fun _ : Fin m => R),
      Λ₀ v = ∑ idx : Fin 2 × Finset (Fin m), w₀ idx * ∏ j : Fin m, fac idx j (v j))
    (hΛ₁_conv : ∀ v ∈ boxSet (fun _ : Fin m => R),
      Λ₁ v = ∑ idx : Fin 2 × Finset (Fin m), w₁ idx * ∏ j : Fin m, fac idx j (v j))
    (hfac_props : ∀ idx j, (∀ t, 0 ≤ fac idx j t) ∧ (∑ t ∈ Finset.range (R + 1), fac idx j t) = 1 ∧
      (∀ t, fac idx j t ≠ 0 → t ≤ R) ∧
      InSmoothDistDelta 1 (1 / c) 1 (fun u : Fin 1 → ℕ => fac idx j (u 0)) ∧
      ∀ t ≤ R, fac idx j t ≤ (1 / c) * ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ t / ((t + 1 : ℕ) : ℝ) ^ 2)
    (hΛ₀_supp : ∀ v, Λ₀ v ≠ 0 ↔ v ∈ boxSet (fun _ : Fin m => R) ∧ ¬ mpStarFun v)
    (hΛ₁_supp : ∀ v, Λ₁ v ≠ 0 ↔ v ∈ boxSet (fun _ : Fin m => R) ∧ mpStarFun v)
    (z : Fin n → Bool) :
    let B := boxSet (fun _ : Fin (n * m) => R)
    let Xθ := B.filter fun v => vecWeight v ≤ θ
    let Λz (v : Fin (n * m) → ℕ) : ℝ :=
      ∏ i : Fin n, (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j)))
    ∃ Λtz : (Fin (n * m) → ℕ) → ℝ,
      (∀ v, Λtz v ≠ 0 → v ∈ Xθ) ∧
      (∀ v, Λtz v ≠ 0 → Λz v ≠ 0) ∧
      HasOrthGeOn B (d + 1) (fun v => Λz v - Λtz v) ∧
      (∀ v ∈ Xθ, |Λz v - Λtz v| ≤ (1 / 2 : ℝ) * Λz v) := by
  classical
  intro B Xθ Λz
  let δ : ℝ := (2 : ℝ) ^ (-(c * (θ : ℝ) / (2 * Real.sqrt (r : ℝ))))
  let Idx := Fin n → Fin 2 × Finset (Fin m)
  let wz (f : Idx) : ℝ := ∏ i : Fin n, if z i then w₁ (f i) else w₀ (f i)
  let comp (f : Idx) (v : Fin (n * m) → ℕ) : ℝ :=
    ∏ p : Fin (n * m), fac (f (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2 (v p)
  have hΛz_eq : ∀ v ∈ B, Λz v = ∑ f : Idx, wz f * comp f v := fun v hvB => by
    dsimp only [Λz]
    have hfac_i : ∀ i : Fin n,
        (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j))) =
        ∑ idx : Fin 2 × Finset (Fin m),
          (if z i then w₁ idx else w₀ idx) * ∏ j : Fin m, fac idx j (v (finProdFinEquiv (i, j))) := fun i => by
      have hv_i : (fun j : Fin m => v (finProdFinEquiv (i, j))) ∈ boxSet (fun _ : Fin m => R) :=
        (mem_boxSet _ _).mpr fun j => (mem_boxSet _ _).mp hvB _
      cases hz : z i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hΛ₀_conv _ hv_i
      · simp only [↓reduceIte]; exact hΛ₁_conv _ hv_i
    simp_rw [hfac_i]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    dsimp only [comp]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv finProdFinEquiv
      (fun p : Fin n × Fin m => fac (f p.1) p.2 (v (finProdFinEquiv p)))
      (fun q : Fin (n * m) => fac (f (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2 (v q))
      (fun p => by simp)
  have hΛz_suppB : ∀ v, Λz v ≠ 0 → v ∈ B := fun v hv => by
    refine (mem_boxSet _ _).mpr fun q => ?_
    let p := finProdFinEquiv.symm q
    have hne : (if z p.1 then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (p.1, j))) ≠ 0 :=
      fun h0 => hv (Finset.prod_eq_zero (Finset.mem_univ p.1) h0)
    have hmem : (fun j : Fin m => v (finProdFinEquiv (p.1, j))) ∈ boxSet (fun _ : Fin m => R) := by
      cases hz : z p.1
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne; exact ((hΛ₀_supp _).mp hne).1
      · simp only [hz, ↓reduceIte] at hne; exact ((hΛ₁_supp _).mp hne).1
    have hle := (mem_boxSet _ _).mp hmem p.2
    have heq : finProdFinEquiv (p.1, p.2) = q := by
      dsimp only [p]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rwa [heq] at hle
  have hcomp_box : ∀ f : Idx, ∀ v, comp f v ≠ 0 → v ∈ B := fun f v hv =>
    (mem_boxSet _ _).mpr fun q =>
      (hfac_props _ _).2.2.1 (v q) (fun h0 => hv (Finset.prod_eq_zero (Finset.mem_univ q) h0))
  have hcomp_sm : ∀ f : Idx, InSmoothDistDelta (n * m) (1 / c) (n * m) (comp f) := fun f =>
    inSmoothDistDelta_vecTensor
      (fun q => fac (f (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)
      (fun q => (hfac_props _ _).2.2.2.1)
  have hcomp_tail : ∀ f : Idx,
      (∑ v ∈ B.filter (fun v => θ < vecWeight v), comp f v) ≤ δ := fun f => by
    have hsub : (∑ v ∈ B.filter (fun v => θ < vecWeight v), comp f v) ≤
        ∑ v ∈ B.filter (fun v => θ ≤ vecWeight v), comp f v :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, le_of_lt (Finset.mem_filter.mp hv).2⟩)
        (fun v _ _ => Finset.prod_nonneg fun q _ => (hfac_props _ _).1 _)
    have hα0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ))) := by positivity
    have hα1 : (2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    have hL36_θ' : 8 * (1 / c) * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) ≤ (θ : ℝ) := by
      have hrew : 8 * (1 / c) * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) =
          8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 / c) * (1 + Real.log ((n * m : ℕ) : ℝ)) := by ring
      linarith
    have h36 := lemma36_product_tail_bound (n := n * m) (R := R) (θ := θ) (C := 1 / c)
      (α := (2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) (Nat.mul_pos hn hm) (by positivity) hα0 hα1
      (fun q => fac (f (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)
      (fun q => (hfac_props _ _).1) (fun q => (hfac_props _ _).2.1) (fun q => (hfac_props _ _).2.2.2.2) hL36_θ'
    have hpow_eq : ((2 : ℝ) ^ (-(c / Real.sqrt (r : ℝ)))) ^ ((θ : ℝ) / 2) = δ := by
      dsimp only [δ]; rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hpow_eq] at h36
    exact hsub.trans h36
  have h1c_ge1 : 1 ≤ 1 / c := (one_le_div hc0).mpr hc1.le
  obtain ⟨Λtz, hΛtz_supp, hΛtz_sub, hΛtz_orth, hΛtz_bd⟩ :=
    cor511_zero_tail_conv (R_max := fun _ : Fin (n * m) => R) (θ := θ) (d := d) (Δ_a := n * m)
      (K := 1 / c) (δ := δ) h1c_ge1 (by dsimp only [δ]; positivity) hδ1 hnm_θ hdθ
      Finset.univ wz (fun f _ => Finset.prod_nonneg fun i _ => by cases z i <;> simp [hw₀_nn, hw₁_nn])
      comp (fun f _ => hcomp_sm f) (fun f _ => hcomp_box f) (fun f _ => hcomp_tail f)
  have hΛ_eq_on_B : ∀ v, (∑ f : Idx, wz f * comp f v) = Λz v := fun v => by
    by_cases hvB : v ∈ B
    · exact (hΛz_eq v hvB).symm
    · have h1 : Λz v = 0 := by by_contra h; exact hvB (hΛz_suppB v h)
      have h2 : (∑ f : Idx, wz f * comp f v) = 0 := Finset.sum_eq_zero fun f _ => by
        have hc0' : comp f v = 0 := by by_contra h; exact hvB (hcomp_box f v h)
        rw [hc0', mul_zero]
      rw [h1, h2]
  have hvecWtR : vecWeight (fun _ : Fin (n * m) => R) = n * m * R := by
    simp [vecWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨Λtz, hΛtz_supp, fun v hv => by rw [← hΛ_eq_on_B v]; exact hΛtz_sub v hv, ?_, fun v hvX => ?_⟩
  · simpa only [hΛ_eq_on_B] using hΛtz_orth
  · have hbd := hΛtz_bd v hvX
    dsimp only at hbd
    rw [hΛ_eq_on_B v, hvecWtR] at hbd
    have hΛz_nn : 0 ≤ Λz v := Finset.prod_nonneg fun i _ => by
      cases z i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h : (fun j : Fin m => v (finProdFinEquiv (i, j))) ∈ boxSet (fun _ : Fin m => R)
        · rw [hΛ₀_conv _ h]
          exact Finset.sum_nonneg fun idx _ => mul_nonneg (hw₀_nn idx)
            (Finset.prod_nonneg fun j _ => (hfac_props idx j).1 _)
        · have h0 : Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) = 0 := by
            by_contra hne; exact h ((hΛ₀_supp _).mp hne).1
          rw [h0]
      · simp only [↓reduceIte]
        by_cases h : (fun j : Fin m => v (finProdFinEquiv (i, j))) ∈ boxSet (fun _ : Fin m => R)
        · rw [hΛ₁_conv _ h]
          exact Finset.sum_nonneg fun idx _ => mul_nonneg (hw₁_nn idx)
            (Finset.prod_nonneg fun j _ => (hfac_props idx j).1 _)
        · have h0 : Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j))) = 0 := by
            by_contra hne; exact h ((hΛ₁_supp _).mp hne).1
          rw [h0]
    exact hbd.trans (mul_le_mul_of_nonneg_right hpre_half hΛz_nn)

/-- Helper for Theorem 5.18 (Step 4a): dual-composition orthogonality of
`∑_z μ z * sgn(f z) * Λz z` up to degree `< d` on `boxSet (fun _ => R)`. -/
private theorem thm518_main_orth {n m r R D_f d : ℕ} {c C : ℝ}
    (hc0 : 0 < c) (hC_ge1 : 1 ≤ C) (hc2_const : (1 / C : ℝ) ≤ c / 2)
    (h1Cc_const : (1 / C : ℝ) * (1 / c) ≤ 1)
    (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd_m : (d : ℝ) ≤ (1 / C) * ((m * D_f : ℕ) : ℝ))
    (hd_r : (d : ℝ) ≤ (1 / C) * (Real.sqrt (r : ℝ) * (D_f : ℝ)))
    (Λ₀ Λ₁ : (Fin m → ℕ) → ℝ)
    (hΛ₀_supp : ∀ v, Λ₀ v ≠ 0 → v ∈ boxSet (fun _ : Fin m => R))
    (hΛ₁_supp : ∀ v, Λ₁ v ≠ 0 → v ∈ boxSet (fun _ : Fin m => R))
    (hΛ₀_sum : (∑ v ∈ boxSet (fun _ : Fin m => R), Λ₀ v) = 1)
    (hΛ₁_sum : (∑ v ∈ boxSet (fun _ : Fin m => R), Λ₁ v) = 1)
    (hΛ_orth : ∀ D : ℕ, D ≤ m → (D : ℝ) ≤ c * Real.sqrt (r : ℝ) →
      HasOrthGeOn (boxSet (fun _ : Fin m => R)) D (fun v => Λ₀ v - Λ₁ v))
    (f : (Fin n → Bool) → Bool) (μ : (Fin n → Bool) → ℝ)
    (hμ_orth : ∀ S : Finset (Fin n), S.card < D_f →
      (∑ z : Fin n → Bool, μ z * sgn (f z) * walshChi S z) = 0) :
    HasOrthGeOn (boxSet (fun _ : Fin (n * m) => R)) d
      (fun v => ∑ z : Fin n → Bool, μ z * sgn (f z) *
        ∏ i : Fin n, (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j)))) := by
  classical
  let B := boxSet (fun _ : Fin (n * m) => R)
  let Λz (z : Fin n → Bool) (v : Fin (n * m) → ℕ) : ℝ :=
    ∏ i : Fin n, (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j)))
  let D₁ : ℕ := max 1 (min m (Nat.floor (c * Real.sqrt (r : ℝ))))
  have hD₁_pos : 1 ≤ D₁ := le_max_left _ _
  have hDf_pos : 1 ≤ D_f := by
    by_contra h0; have hDf0 : D_f = 0 := by omega
    rw [hDf0, mul_zero, Nat.cast_zero, mul_zero] at hd_m
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    linarith
  have hd_le_prod : d ≤ D_f * D₁ := by
    by_cases hcr : (1 : ℝ) ≤ c * Real.sqrt (r : ℝ)
    · by_cases hmin : m ≤ Nat.floor (c * Real.sqrt (r : ℝ))
      · have hD1_ge : m ≤ D₁ := le_trans (by rw [min_eq_left hmin]) (le_max_right 1 _)
        have hle : (d : ℝ) ≤ ((m * D_f : ℕ) : ℝ) :=
          hd_m.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (by linarith)).mpr hC_ge1))
        have hnat : d ≤ m * D_f := by exact_mod_cast hle
        exact hnat.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left D_f hD1_ge)
      · have hD1_ge : Nat.floor (c * Real.sqrt (r : ℝ)) ≤ D₁ :=
          le_trans (by rw [min_eq_right (le_of_not_ge hmin)]) (le_max_right 1 _)
        have hfl : c * Real.sqrt (r : ℝ) / 2 ≤ (D₁ : ℝ) := by
          have hgt := Nat.lt_floor_add_one (c * Real.sqrt (r : ℝ))
          have hfl1 : (1 : ℝ) ≤ (Nat.floor (c * Real.sqrt (r : ℝ)) : ℝ) := by
            exact_mod_cast Nat.le_floor (by simpa using hcr)
          have hgeR : (Nat.floor (c * Real.sqrt (r : ℝ)) : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD1_ge
          linarith
        have hle : (d : ℝ) ≤ (D_f : ℝ) * (D₁ : ℝ) := by
          calc (d : ℝ) ≤ (c / 2) * (Real.sqrt (r : ℝ) * (D_f : ℝ)) :=
                hd_r.trans (mul_le_mul_of_nonneg_right hc2_const (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
            _ = (D_f : ℝ) * (c * Real.sqrt (r : ℝ) / 2) := by ring
            _ ≤ (D_f : ℝ) * (D₁ : ℝ) := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
        exact_mod_cast hle
    · have hsr_lt : Real.sqrt (r : ℝ) < 1 / c := by
        rw [lt_div_iff₀ hc0]; linarith
      have hle : (d : ℝ) ≤ (D_f : ℝ) := by
        calc (d : ℝ) ≤ (1 / C) * (Real.sqrt (r : ℝ) * (D_f : ℝ)) := hd_r
          _ ≤ (1 / C) * ((1 / c) * (D_f : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr_lt.le (Nat.cast_nonneg _))
                (div_nonneg (by norm_num) (le_trans (by norm_num) hC_ge1))
          _ = ((1 / C) * (1 / c)) * (D_f : ℝ) := by ring
          _ ≤ 1 * (D_f : ℝ) := mul_le_mul_of_nonneg_right h1Cc_const (Nat.cast_nonneg _)
          _ = (D_f : ℝ) := one_mul _
      have hnat : d ≤ D_f := by exact_mod_cast hle
      exact hnat.trans (Nat.le_mul_of_pos_right D_f hD₁_pos)
  have hdiff10 : HasOrthGeOn (boxSet (fun _ : Fin m => R)) D₁ (fun v => Λ₁ v - Λ₀ v) := by
    by_cases hcr : (1 : ℝ) ≤ c * Real.sqrt (r : ℝ)
    · have hD1_eq : D₁ = min m (Nat.floor (c * Real.sqrt (r : ℝ))) := by
        have h1 : 1 ≤ Nat.floor (c * Real.sqrt (r : ℝ)) := Nat.le_floor (by simpa using hcr)
        exact max_eq_right (le_min hm h1)
      have h01 := hΛ_orth D₁ (by rw [hD1_eq]; exact min_le_left _ _)
        (by rw [hD1_eq]; exact le_trans (by exact_mod_cast min_le_right m _) (Nat.floor_le (by positivity)))
      have hneg := hasOrthGeOn_neg h01
      convert hneg using 1; funext v; ring
    · have hfl0 : Nat.floor (c * Real.sqrt (r : ℝ)) = 0 := Nat.floor_eq_zero.mpr (not_le.mp hcr)
      have hD1_eq : D₁ = 1 := by simp [D₁, hfl0]
      rw [hD1_eq]
      refine ⟨fun v hv => by
        by_contra hnv
        have h0 : Λ₀ v = 0 := by by_contra h; exact hnv (hΛ₀_supp v h)
        have h1 : Λ₁ v = 0 := by by_contra h; exact hnv (hΛ₁_supp v h)
        exact hv (by dsimp only; rw [h1, h0, sub_self]), fun P hP => ?_⟩
      have hdeg0 : P.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0]
      dsimp only [innerPolyOn]
      simp only [MvPolynomial.eval_C]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hΛ₁_sum, hΛ₀_sum, sub_self, zero_mul]
  have hψ_orth : HasOrthGeOn (boolNatCube n) D_f (liftBoolFun (fun z => μ z * sgn (f z))) := by
    have hDf_eq : D_f = (D_f - 1) + 1 := by omega
    rw [hDf_eq]
    exact (hasOrthGeOn_liftBoolFun_iff _).mpr fun S hS => hμ_orth S (by omega)
  have hdc := hasOrthGe_dualComposition hD₁_pos hΛ₀_supp hΛ₁_supp hdiff10 (fun z => μ z * sgn (f z)) hψ_orth
  have hren := hasOrthGe_rename finProdFinEquiv ⟨_, hdc⟩
  have hmono := hasOrthGe_mono hd_le_prod hren
  obtain ⟨S_dc, hS_dc⟩ := hmono
  have hsupp_main : ∀ v, (∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) ≠ 0 → v ∈ B := fun v hv => by
    by_contra hnv
    have h0 : ∀ z, Λz z v = 0 := fun z => by
      by_contra hne
      have hmem : v ∈ B := (mem_boxSet _ _).mpr fun q => by
        let p := finProdFinEquiv.symm q
        have hne_i : (if z p.1 then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (p.1, j))) ≠ 0 :=
          fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ p.1) h0)
        have hm_i : (fun j : Fin m => v (finProdFinEquiv (p.1, j))) ∈ boxSet (fun _ : Fin m => R) := by
          cases hz : z p.1
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne_i; exact hΛ₀_supp _ hne_i
          · simp only [hz, ↓reduceIte] at hne_i; exact hΛ₁_supp _ hne_i
        have hle := (mem_boxSet _ _).mp hm_i p.2
        have heq : finProdFinEquiv (p.1, p.2) = q := by dsimp only [p]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
        rwa [heq] at hle
      exact hnv hmem
    exact hv (Finset.sum_eq_zero fun z _ => by rw [h0 z, mul_zero])
  refine ⟨hsupp_main, fun P hP => ?_⟩
  have hsup := (hasOrthGeOn_superset (S := S_dc) (T := S_dc ∪ B) Finset.subset_union_left hS_dc).2 P hP
  have hfeq : (fun v : Fin (n * m) → ℕ =>
      ∑ z : Fin n → Bool, μ z * sgn (f z) *
        ∏ i : Fin n, if z i then Λ₁ (fun j => v (finProdFinEquiv (i, j)))
          else Λ₀ (fun j => v (finProdFinEquiv (i, j)))) =
      (fun v => ∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) :=
    funext fun v => Finset.sum_congr rfl fun z _ => by
      congr 1; exact Finset.prod_congr rfl fun i _ => by cases z i <;> rfl
  rw [hfeq] at hsup
  have hsum_eq : innerPolyOn B (fun v => ∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) P =
      innerPolyOn (S_dc ∪ B) (fun v => ∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) P :=
    Finset.sum_subset Finset.subset_union_right fun v _ hnv => by
      have h0 : (∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) = 0 := by
        by_contra h; exact hnv (hsupp_main v h)
      dsimp only; rw [h0, zero_mul]
  rw [hsum_eq]; exact hsup

/-- **Theorem 5.18 of Sherstov–Wu (Smooth Threshold-Degree Amplification on `ℕ^{nm}|_{≤θ}`):**
There exists an absolute constant `C ≥ 1` such that for all positive integers `n, m, r, R, θ` with
`r ≤ R` and `θ ≥ C · n · m · (1 + log (2nm))`, any `γ ∈ [0, 1]`, any Boolean function
`f : (Fin n → Bool) → Bool` with `HasSmoothThresholdDegGe f γ D_f`, any probability distribution
`Λstar` on `X_{≤θ} = {0, ..., R}^{nm} ∩ {v : ‖v‖₁ ≤ θ}`, and any positive integer `d` with
`d ≤ (1 / C) · min(m · D_f, √r · D_f, θ / (√r · (1 + log (2nmR))))`, there exists a probability
distribution `Λ` on `X_{≤θ}` such that:
1. `HasOrthGeOn (boxSet (fun _ => R)) d (fun v => sgn (f (fun i => mpStarFun (fun j => v (finProdFinEquiv (i, j))))) *`
   `Λ v)`,
2. `γ * (C * n * m * R) ^ (-(9 * d)) * Λstar v ≤ Λ v` for all `v ∈ X_{≤θ}`. -/
theorem sw19_theorem_5_18_smooth_amplification :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n m r R θ D_f d : ℕ} {γ : ℝ},
        1 ≤ n → 1 ≤ m → 1 ≤ r → r ≤ R → 1 ≤ d → 0 ≤ γ → γ ≤ 1 →
        C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) ≤ (θ : ℝ) →
        (d : ℝ) ≤ (1 / C) * ((m * D_f : ℕ) : ℝ) →
        (d : ℝ) ≤ (1 / C) * (Real.sqrt (r : ℝ) * (D_f : ℝ)) →
        (d : ℝ) ≤ (1 / C) * (θ : ℝ) /
          (Real.sqrt (r : ℝ) * (1 + Real.log ((2 * n * m * R : ℕ) : ℝ))) →
        ∀ (f : (Fin n → Bool) → Bool), HasSmoothThresholdDegGe f γ D_f →
        ∀ (Λstar : (Fin (n * m) → ℕ) → ℝ),
          (∀ v ∈ (boxSet (fun _ : Fin (n * m) => R)).filter (fun v => vecWeight v ≤ θ), 0 ≤ Λstar v) →
          (∑ v ∈ (boxSet (fun _ : Fin (n * m) => R)).filter (fun v => vecWeight v ≤ θ), Λstar v) = 1 →
        let B := boxSet (fun _ : Fin (n * m) => R)
        let Xθ := B.filter fun v => vecWeight v ≤ θ
        let F (v : Fin (n * m) → ℕ) : Bool :=
          f (fun i : Fin n => mpStarFun (fun j : Fin m => v (finProdFinEquiv (i, j))))
        ∃ Λ : (Fin (n * m) → ℕ) → ℝ,
          (∀ v, 0 ≤ Λ v) ∧
          (∀ v, Λ v ≠ 0 → v ∈ Xθ) ∧
          (∑ v ∈ Xθ, Λ v) = 1 ∧
          HasOrthGeOn B d (fun v => sgn (F v) * Λ v) ∧
          ∀ v ∈ Xθ, γ * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ * Λstar v ≤ Λ v := by
  classical
  obtain ⟨c, hc0, hc1, hT513⟩ := sw19_theorem_5_13_locally_smooth_mp_dual
  let C : ℝ := 2 ^ 24 / c ^ 12
  have hC_ge1 : 1 ≤ C := by
    have hc12 : c ^ 12 ≤ 1 := pow_le_one₀ hc0.le hc1.le
    dsimp only [C]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc2_const : (1 / C : ℝ) ≤ c / 2 := by
    dsimp only [C]; rw [one_div, inv_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hc11 : c ^ 11 ≤ 1 := pow_le_one₀ hc0.le hc1.le
    have hstep : 2 * c ^ 12 ≤ 2 * c := by
      calc (2 : ℝ) * c ^ 12 = (2 * c ^ 11) * c := by ring
        _ ≤ (2 * 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc0.le
        _ = 2 * c := by ring
    linarith
  have h1Cc_const : (1 / C : ℝ) * (1 / c) ≤ 1 := by
    dsimp only [C]
    have hrew : (1 / (2 ^ 24 / c ^ 12)) * (1 / c) = c ^ 11 / 2 ^ 24 := by field_simp [hc0.ne']
    rw [hrew, div_le_one (by norm_num)]
    have hc11 : c ^ 11 ≤ 1 := pow_le_one₀ hc0.le hc1.le
    linarith
  refine ⟨C, hC_ge1, fun {n m r R θ D_f d γ} hn hm hr hrR hd1 hγ0 hγ1 hθ hd_m hd_r hd_θ
      f hf Λstar hΛs_nn hΛs_sum => ?_⟩
  intro B Xθ F
  have hDf_le_n : D_f ≤ n := hasSmoothThresholdDegGe_le_varCount hf
  have hd_nm : (d : ℝ) ≤ (1 / C) * ((n * m : ℕ) : ℝ) := by
    refine hd_m.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hnat : m * D_f ≤ n * m := by rw [mul_comm n m]; exact Nat.mul_le_mul_left m hDf_le_n
    exact_mod_cast hnat
  obtain ⟨⟨hnm_θ, hdθ_sub, hdr_lt, hd_le_nmR⟩, hL36_θ, ⟨hδ1, hpre_half⟩, hnorm_bd⟩ :=
    thm518_param_ineqs hc0 hc1 hn hm hr hrR hd1 hθ hd_nm hd_θ
  obtain ⟨Λ₀, Λ₁, hΛ₀_nn, hΛ₁_nn, hΛ₀_supp, hΛ₁_supp, hΛ₀_sum, hΛ₁_sum, hΛ_orth, hΛ_sm,
      ⟨w₀, w₁, fac, hw₀_nn, _, hw₁_nn, _, hΛ₀_conv, hΛ₁_conv, hfac_props⟩⟩ := hT513 m r R hm hr hrR
  -- Steps 1–2: construct truncated distributions `Λtz z` for every `z : Fin n → Bool`:
  let Λz (z : Fin n → Bool) (v : Fin (n * m) → ℕ) : ℝ :=
    ∏ i : Fin n, (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j)))
  have hex_trunc : ∀ z : Fin n → Bool,
      ∃ Λtz : (Fin (n * m) → ℕ) → ℝ,
        (∀ v, Λtz v ≠ 0 → v ∈ Xθ) ∧
        (∀ v, Λtz v ≠ 0 → Λz z v ≠ 0) ∧
        HasOrthGeOn B (d + 1) (fun v => Λz z v - Λtz v) ∧
        (∀ v ∈ Xθ, |Λz z v - Λtz v| ≤ (1 / 2 : ℝ) * Λz z v) := fun z =>
    thm518_step1_2_trunc hc0 hc1 hn hm hr hrR hnm_θ hdθ_sub hL36_θ hδ1 hpre_half
      Λ₀ Λ₁ w₀ w₁ fac hw₀_nn hw₁_nn hΛ₀_conv hΛ₁_conv hfac_props hΛ₀_supp hΛ₁_supp z
  choose Λtz hΛtz_supp hΛtz_sub hΛtz_orth hΛtz_bd using hex_trunc
  -- Properties of `Λz z` and `Λtz z`: nonnegativity, disjoint support on `mpStarFun = z`, sum = 1:
  have hΛz_nn : ∀ z v, 0 ≤ Λz z v := fun z v =>
    Finset.prod_nonneg fun i _ => by cases z i <;> simp [hΛ₀_nn, hΛ₁_nn]
  have hΛz_tag : ∀ z v, Λz z v ≠ 0 →
      (fun i : Fin n => mpStarFun (fun j : Fin m => v (finProdFinEquiv (i, j)))) = z := fun z v hv => by
    funext i
    have hne : (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j))) ≠ 0 :=
      fun h0 => hv (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    cases hz : z i
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne
      have hmp := ((hΛ₀_supp _).mp hne).2
      cases h : mpStarFun (fun j : Fin m => v (finProdFinEquiv (i, j))); rfl; exact False.elim (hmp h)
    · simp only [hz, ↓reduceIte] at hne
      exact ((hΛ₁_supp _).mp hne).2
  have hΛtz_nn : ∀ z v, 0 ≤ Λtz z v := fun z v => by
    by_cases hv : v ∈ Xθ
    · have := abs_le.mp (hΛtz_bd z v hv); linarith [hΛz_nn z v]
    · have h0 : Λtz z v = 0 := by by_contra h; exact hv (hΛtz_supp z v h)
      rw [h0]
  have hΛz_sum1 : ∀ z, (∑ v ∈ B, Λz z v) = 1 := fun z => by
    let eB : (Fin n → Fin m → ℕ) ≃ (Fin (n * m) → ℕ) :=
      { toFun := fun M p => M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
        invFun := fun v i j => v (finProdFinEquiv (i, j))
        left_inv := fun M => funext fun i => funext fun j => by simp
        right_inv := fun v => funext fun p => by dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply] }
    have hbij : (∑ v ∈ B, Λz z v) =
        ∑ M ∈ Fintype.piFinset (fun _ : Fin n => boxSet (fun _ : Fin m => R)),
          ∏ i : Fin n, (if z i then Λ₁ else Λ₀) (M i) :=
      Finset.sum_bij (fun v _ => eB.symm v)
        (fun v hv => Fintype.mem_piFinset.mpr fun i =>
          (mem_boxSet _ _).mpr fun j => (mem_boxSet _ _).mp hv _)
        (fun _ _ _ _ h => eB.symm.injective h)
        (fun M hM => ⟨eB M, (mem_boxSet _ _).mpr fun p =>
          (mem_boxSet _ _).mp (Fintype.mem_piFinset.mp hM _) _, eB.symm_apply_apply M⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun i _ => by cases z i <;> simp [hΛ₀_sum, hΛ₁_sum]
  have hΛtz_sum1 : ∀ z, (∑ v ∈ Xθ, Λtz z v) = 1 := fun z => by
    have h0 := (hΛtz_orth z).2 (1 : MvPolynomial (Fin (n * m)) ℝ) (by simp)
    dsimp only [innerPolyOn] at h0
    simp only [map_one, mul_one, Finset.sum_sub_distrib, hΛz_sum1 z] at h0
    have hsub : (∑ v ∈ Xθ, Λtz z v) = ∑ v ∈ B, Λtz z v :=
      Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnv => by
        by_contra h; exact hnv (hΛtz_supp z v h)
    linarith
  -- Step 3: construct `Φ = 2^{-n} ∑_z sgn(f z) Λtz z`, verify `(3m/c)`-smoothness, apply Lemma 5.12:
  let Φ (v : Fin (n * m) → ℕ) : ℝ := (((2 ^ n : ℕ) : ℝ))⁻¹ * ∑ z : Fin n → Bool, sgn (f z) * Λtz z v
  let Λavg (v : Fin (n * m) → ℕ) : ℝ := (((2 ^ n : ℕ) : ℝ))⁻¹ * ∑ z : Fin n → Bool, Λz z v
  have hΦ_supp : ∀ v, Φ v ≠ 0 → v ∈ Xθ := fun v hv => by
    by_contra hnv
    have h0 : ∀ z, Λtz z v = 0 := fun z => by by_contra h; exact hnv (hΛtz_supp z v h)
    exact hv (by dsimp only [Φ]; simp [h0])
  have hΛtz_sgn : ∀ z v, sgn (f z) * Λtz z v = sgn (F v) * Λtz z v := fun z v => by
    by_cases h0 : Λtz z v = 0
    · simp [h0]
    · have htag := hΛz_tag z v (hΛtz_sub z v h0)
      dsimp only [F]; rw [htag]
  have hΦ_abs : ∀ v, |Φ v| = (((2 ^ n : ℕ) : ℝ))⁻¹ * ∑ z : Fin n → Bool, Λtz z v := fun v => by
    have h1 : Φ v = sgn (F v) * ((((2 ^ n : ℕ) : ℝ))⁻¹ * ∑ z : Fin n → Bool, Λtz z v) := by
      dsimp only [Φ]; simp_rw [hΛtz_sgn, ← Finset.mul_sum]; ring
    rw [h1, abs_mul, abs_sgn_eq_one, one_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hΛtz_nn z v))]
  have hΦ_sign : ∀ v, 0 ≤ sgn (F v) * Φ v := fun v => by
    have h1 : sgn (F v) * Φ v = |Φ v| := by
      rw [hΦ_abs v]; dsimp only [Φ]; simp_rw [hΛtz_sgn, ← Finset.mul_sum]
      calc sgn (F v) * ((((2 ^ n : ℕ) : ℝ))⁻¹ * (sgn (F v) * ∑ z, Λtz z v))
          = (sgn (F v) ^ 2) * ((((2 ^ n : ℕ) : ℝ))⁻¹ * ∑ z, Λtz z v) := by ring
        _ = (((2 ^ n : ℕ) : ℝ))⁻¹ * ∑ z, Λtz z v := by rw [sgn_sq, one_mul]
    rw [h1]; exact abs_nonneg _
  have hΦ_l1 : (∑ v ∈ Xθ, |Φ v|) = 1 := by
    simp_rw [hΦ_abs, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hΛtz_sum1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  have hΦ_sand : ∀ v ∈ Xθ, (1 / 2 : ℝ) * Λavg v ≤ |Φ v| ∧ |Φ v| ≤ (3 / 2 : ℝ) * Λavg v := fun v hv => by
    rw [hΦ_abs v]; dsimp only [Λavg]
    have hlo : (1 / 2 : ℝ) * ∑ z, Λz z v ≤ ∑ z, Λtz z v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => by have := (abs_le.mp (hΛtz_bd z v hv)).2; linarith
    have hhi : (∑ z, Λtz z v) ≤ (3 / 2 : ℝ) * ∑ z, Λz z v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => by have := (abs_le.mp (hΛtz_bd z v hv)).1; linarith
    have hinv_nn : (0 : ℝ) ≤ (((2 ^ n : ℕ) : ℝ))⁻¹ := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hΛavg_prod : ∀ v, Λavg v = ∏ i : Fin n,
      (Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) +
        Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j)))) / 2 := fun v => by
    dsimp only [Λavg, Λz]
    have hsum : (∑ z : Fin n → Bool, ∏ i : Fin n,
        (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j)))) =
        ∏ i : Fin n, (Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) +
          Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j)))) := by
      have hrhs : (∏ i : Fin n, (Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) +
            Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j))))) =
          ∏ i : Fin n, ∑ b : Bool, (if b then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j))) :=
        Finset.prod_congr rfl fun i _ => by simp [add_comm]
      rw [hrhs, Fintype.prod_sum]
    have hprod_div : (∏ i : Fin n, (Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) +
          Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j)))) / 2) =
        (((2 ^ n : ℕ) : ℝ))⁻¹ * ∏ i : Fin n, (Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) +
          Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j)))) := by
      simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hprod_div, ← hsum]
  have hΦ_sm : IsLocallySmooth (3 * (m : ℝ) / c) Xθ Φ := fun v hv v' hv' => by
    by_cases hvv' : v = v'
    · subst hvv'; simp [vecDist, natDist]
    · have hdist1 : 1 ≤ vecDist v v' := by
        have hex : ∃ p, v p ≠ v' p := by by_contra h; push Not at h; exact hvv' (funext h)
        obtain ⟨p₀, hp₀⟩ := hex
        have h1 : 1 ≤ natDist (v p₀) (v' p₀) := by dsimp only [natDist]; omega
        exact h1.trans (Finset.single_le_sum (f := fun p => natDist (v p) (v' p))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀))
      have hΛ_sm_nm : Λavg v ≤ ((m : ℝ) / c) ^ vecDist v v' * Λavg v' := by
        rw [hΛavg_prod v, hΛavg_prod v']
        have hdist_eq : vecDist v v' = ∑ i : Fin n, vecDist
            (fun j : Fin m => v (finProdFinEquiv (i, j)))
            (fun j : Fin m => v' (finProdFinEquiv (i, j))) := by
          dsimp only [vecDist]
          rw [← Fintype.sum_prod_type']
          exact (Fintype.sum_equiv finProdFinEquiv
            (fun p : Fin n × Fin m => natDist (v (finProdFinEquiv p)) (v' (finProdFinEquiv p)))
            (fun q : Fin (n * m) => natDist (v q) (v' q)) (fun _ => rfl)).symm
        rw [hdist_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine prod_le_prod_nn Finset.univ _ _
          (fun i _ => div_nonneg (add_nonneg (hΛ₀_nn _) (hΛ₁_nn _)) (by norm_num)) fun i _ => ?_
        have hvi : (fun j : Fin m => v (finProdFinEquiv (i, j))) ∈ boxSet (fun _ : Fin m => R) :=
          (mem_boxSet _ _).mpr fun j => (mem_boxSet _ _).mp (Finset.mem_filter.mp hv).1 _
        have hvi' : (fun j : Fin m => v' (finProdFinEquiv (i, j))) ∈ boxSet (fun _ : Fin m => R) :=
          (mem_boxSet _ _).mpr fun j => (mem_boxSet _ _).mp (Finset.mem_filter.mp hv').1 _
        have h1 := hΛ_sm _ hvi _ hvi'
        rw [abs_of_nonneg (div_nonneg (add_nonneg (hΛ₀_nn _) (hΛ₁_nn _)) (by norm_num)),
          abs_of_nonneg (div_nonneg (add_nonneg (hΛ₀_nn _) (hΛ₁_nn _)) (by norm_num))] at h1
        exact h1
      have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ vecDist v v' := le_self_pow₀ (by norm_num) (by omega)
      calc |Φ v| ≤ (3 / 2 : ℝ) * Λavg v := (hΦ_sand v hv).2
        _ ≤ (3 / 2 : ℝ) * (((m : ℝ) / c) ^ vecDist v v' * Λavg v') :=
            mul_le_mul_of_nonneg_left hΛ_sm_nm (by norm_num)
        _ = 3 * (((m : ℝ) / c) ^ vecDist v v' * ((1 / 2 : ℝ) * Λavg v')) := by ring
        _ ≤ (3 : ℝ) ^ vecDist v v' * (((m : ℝ) / c) ^ vecDist v v' * |Φ v'|) :=
            mul_le_mul h3_le (mul_le_mul_of_nonneg_left (hΦ_sand v' hv').1 (by positivity))
              (mul_nonneg (by positivity) (mul_nonneg (by norm_num)
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hΛz_nn z v')))) (by positivity)
        _ = (3 * (m : ℝ) / c) ^ vecDist v v' * |Φ v'| := by
            rw [← mul_assoc, ← mul_pow, show (3 : ℝ) * ((m : ℝ) / c) = 3 * (m : ℝ) / c by ring]
  -- Apply Lemma 5.12 to `Φ` on `Xθ` with `Δ = n * m * R` and target `Λstar`:
  have h3mc_ge1 : 1 ≤ 3 * (m : ℝ) / c := (one_le_div hc0).mpr (by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith)
  have hvecWtR : vecWeight (fun _ : Fin (n * m) => R) = n * m * R := by
    simp [vecWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hdiam_Xθ : ∀ u ∈ Xθ, ∀ v ∈ Xθ, vecDist u v ≤ n * m * R := fun u hu v hv => by
    have h1 : ∀ p : Fin (n * m), natDist (u p) (v p) ≤ R := fun p => by
      have huR := (mem_boxSet _ _).mp (Finset.mem_filter.mp hu).1 p
      have hvR := (mem_boxSet _ _).mp (Finset.mem_filter.mp hv).1 p
      dsimp only [natDist]; omega
    calc vecDist u v = ∑ p : Fin (n * m), natDist (u p) (v p) := rfl
      _ ≤ ∑ _p : Fin (n * m), R := Finset.sum_le_sum fun p _ => h1 p
      _ = n * m * R := by simp
  obtain ⟨Φs, hΦs_supp, hΦs_orth, hΦs_l1, hΦs_sign_rel, hΦs_min⟩ :=
    lemma512_global_min_smooth (r := fun _ : Fin (n * m) => R) (θ := θ) (d := d) (Δ := n * m * R)
      (K := 3 * (m : ℝ) / c) h3mc_ge1 (by omega) (by rw [hvecWtR]; exact hdr_lt)
      Φ hΦ_supp hΦ_sm hdiam_Xθ hd_le_nmR Λstar hΛs_nn hΛs_sum
  have hΦs_l1_le2 : (∑ v ∈ Xθ, |Φs v|) ≤ 2 := by rw [hΦ_l1] at hΦs_l1; linarith
  have hΦs_sgn_nn : ∀ v ∈ Xθ, 0 ≤ sgn (F v) * Φs v := fun v hv => by
    have hΦ_ne : Φ v ≠ 0 := by
      have hΛpos : 0 < Λavg v := by
        rw [hΛavg_prod v]
        refine Finset.prod_pos fun i _ => ?_
        have hvi : (fun j : Fin m => v (finProdFinEquiv (i, j))) ∈ boxSet (fun _ : Fin m => R) :=
          (mem_boxSet _ _).mpr fun j => (mem_boxSet _ _).mp (Finset.mem_filter.mp hv).1 _
        cases hmp : mpStarFun (fun j : Fin m => v (finProdFinEquiv (i, j)))
        · have hne0 := (hΛ₀_supp _).mpr ⟨hvi, by rw [hmp]; simp⟩
          have hpos0 : 0 < Λ₀ (fun j : Fin m => v (finProdFinEquiv (i, j))) :=
            lt_of_le_of_ne (hΛ₀_nn _) (Ne.symm hne0)
          linarith [hΛ₁_nn (fun j : Fin m => v (finProdFinEquiv (i, j)))]
        · have hne1 := (hΛ₁_supp _).mpr ⟨hvi, hmp⟩
          have hpos1 : 0 < Λ₁ (fun j : Fin m => v (finProdFinEquiv (i, j))) :=
            lt_of_le_of_ne (hΛ₁_nn _) (Ne.symm hne1)
          linarith [hΛ₀_nn (fun j : Fin m => v (finProdFinEquiv (i, j)))]
      have hpos : 0 < |Φ v| := lt_of_lt_of_le (by positivity) (hΦ_sand v hv).1
      exact abs_pos.mp hpos
    have hmul := mul_nonneg (hΦ_sign v) (hΦs_sign_rel v hv)
    have hpos_sq : 0 < Φ v * Φ v := mul_self_pos.mpr hΦ_ne
    have hrw : sgn (F v) * Φ v * (Φ v * Φs v) = (Φ v * Φ v) * (sgn (F v) * Φs v) := by ring
    rw [hrw] at hmul
    exact nonneg_of_mul_nonneg_right hmul hpos_sq
  have hΦs_lb : ∀ v ∈ Xθ, 4 * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ * Λstar v ≤ |Φs v| :=
    fun v hv => by
      have h1 := hΦs_min v hv
      rw [hΦ_l1, mul_one] at h1
      have hN_pos : 0 < (2 : ℝ) ^ (3 * d + 1) * (3 * (m : ℝ) / c) ^ (4 * d + 1) *
          (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ) := by
        have hc1' : (1 : ℝ) ≤ (((n * m + d).choose d : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_left d (n * m))
        have hc2' : (1 : ℝ) ≤ (((n * m * R).choose d : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos hd_le_nmR
        positivity
      have hinv_le : 4 * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ ≤
          ((2 : ℝ) ^ (3 * d + 1) * (3 * (m : ℝ) / c) ^ (4 * d + 1) *
            (((n * m + d).choose d : ℕ) : ℝ) ^ 3 * (((n * m * R).choose d : ℕ) : ℝ))⁻¹ := by
        have hinv := inv_anti₀ hN_pos hnorm_bd
        rw [inv_div, div_eq_mul_inv] at hinv
        exact hinv
      exact (mul_le_mul_of_nonneg_right hinv_le (hΛs_nn v hv)).trans h1
  -- Step 4: assemble `Φfinal = ∑_z μ z * sgn (f z) * Λtz z - γ * Φ + γ * Φs` and normalize!
  obtain ⟨μ, hμ_nn, hμ_sum, hμ_low, hμ_orth⟩ := hf
  let Φfin (v : Fin (n * m) → ℕ) : ℝ :=
    (∑ z : Fin n → Bool, μ z * sgn (f z) * Λtz z v) - γ * Φ v + γ * Φs v
  have hΦfin_supp : ∀ v, Φfin v ≠ 0 → v ∈ Xθ := fun v hv => by
    by_contra hnv
    have h1 : ∀ z, Λtz z v = 0 := fun z => by by_contra h; exact hnv (hΛtz_supp z v h)
    have h2 : Φ v = 0 := by by_contra h; exact hnv (hΦ_supp v h)
    have h3 : Φs v = 0 := by by_contra h; exact hnv (hΦs_supp v h)
    exact hv (by dsimp only [Φfin]; simp [h1, h2, h3])
  have hΦfin_sgn_eq : ∀ v ∈ Xθ,
      sgn (F v) * Φfin v =
        (∑ z : Fin n → Bool, (μ z - γ / ((2 ^ n : ℕ) : ℝ)) * Λtz z v) + γ * |Φs v| := fun v hv => by
    have hΦs_abs_eq : sgn (F v) * Φs v = |Φs v| := by
      rw [← abs_of_nonneg (hΦs_sgn_nn v hv), abs_mul, abs_sgn_eq_one, one_mul]
    have hsum_rew : sgn (F v) * ((∑ z : Fin n → Bool, μ z * sgn (f z) * Λtz z v) - γ * Φ v) =
        ∑ z : Fin n → Bool, (μ z - γ / ((2 ^ n : ℕ) : ℝ)) * Λtz z v := by
      have hterm2 : sgn (F v) * (γ * Φ v) =
          ∑ z : Fin n → Bool, sgn (F v) * (γ * ((((2 ^ n : ℕ) : ℝ))⁻¹ * (sgn (f z) * Λtz z v))) := by
        dsimp only [Φ]
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [mul_sub, Finset.mul_sum, hterm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hs := hΛtz_sgn z v
      have hsq : sgn (F v) * (sgn (f z) * Λtz z v) = Λtz z v := by
        rw [hs, ← mul_assoc, ← sq, sgn_sq, one_mul]
      calc sgn (F v) * (μ z * sgn (f z) * Λtz z v) - sgn (F v) * (γ * ((((2 ^ n : ℕ) : ℝ))⁻¹ * (sgn (f z) * Λtz z v)))
          = (μ z - γ / ((2 ^ n : ℕ) : ℝ)) * (sgn (F v) * (sgn (f z) * Λtz z v)) := by
            rw [div_eq_mul_inv]; ring
        _ = (μ z - γ / ((2 ^ n : ℕ) : ℝ)) * Λtz z v := by rw [hsq]
    dsimp only [Φfin]
    rw [mul_add, hsum_rew, show sgn (F v) * (γ * Φs v) = γ * (sgn (F v) * Φs v) by ring, hΦs_abs_eq]
  have hΦfin_sgn_nn : ∀ v ∈ Xθ, 0 ≤ sgn (F v) * Φfin v := fun v hv => by
    rw [hΦfin_sgn_eq v hv]
    exact add_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (sub_nonneg.mpr (hμ_low z)) (hΛtz_nn z v))
      (mul_nonneg hγ0 (abs_nonneg _))
  have hΦfin_l1_le4 : (∑ v ∈ Xθ, |Φfin v|) ≤ 4 := by
    have htri : ∀ v ∈ Xθ, |Φfin v| ≤ (∑ z : Fin n → Bool, μ z * Λtz z v) + γ * |Φ v| + γ * |Φs v| :=
      fun v _ => by
        dsimp only [Φfin]
        have h1 : |(∑ z : Fin n → Bool, μ z * sgn (f z) * Λtz z v)| ≤ ∑ z : Fin n → Bool, μ z * Λtz z v :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
            rw [abs_mul, abs_mul, abs_of_nonneg (hμ_nn z), abs_sgn_eq_one, mul_one,
              abs_of_nonneg (hΛtz_nn z v)])
        have h2 := abs_add_le ((∑ z, μ z * sgn (f z) * Λtz z v) - γ * Φ v) (γ * Φs v)
        have h3 := abs_sub (∑ z, μ z * sgn (f z) * Λtz z v) (γ * Φ v)
        rw [abs_mul, abs_of_nonneg hγ0] at h2 h3
        linarith
    calc (∑ v ∈ Xθ, |Φfin v|)
        ≤ ∑ v ∈ Xθ, ((∑ z : Fin n → Bool, μ z * Λtz z v) + γ * |Φ v| + γ * |Φs v|) :=
          Finset.sum_le_sum htri
      _ = (∑ z : Fin n → Bool, μ z * ∑ v ∈ Xθ, Λtz z v) +
            γ * (∑ v ∈ Xθ, |Φ v|) + γ * (∑ v ∈ Xθ, |Φs v|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ 1 + γ * 1 + γ * 2 := by
          simp_rw [hΛtz_sum1, mul_one]; rw [hμ_sum, hΦ_l1]
          linarith [mul_le_mul_of_nonneg_left hΦs_l1_le2 hγ0]
      _ ≤ 4 := by linarith
  have hΦfin_l1_pos : 0 < ∑ v ∈ Xθ, |Φfin v| := by
    have hsum_eq : (∑ v ∈ Xθ, |Φfin v|) =
        (∑ v ∈ Xθ, ∑ z : Fin n → Bool, (μ z - γ / ((2 ^ n : ℕ) : ℝ)) * Λtz z v) +
          γ * ∑ v ∈ Xθ, |Φs v| := by
      have habs : ∀ v ∈ Xθ, |Φfin v| = sgn (F v) * Φfin v := fun v hv => by
        rw [← abs_of_nonneg (hΦfin_sgn_nn v hv), abs_mul, abs_sgn_eq_one, one_mul]
      rw [Finset.sum_congr rfl fun v hv => by rw [habs v hv, hΦfin_sgn_eq v hv],
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hΛtz_sum1, mul_one, Finset.sum_sub_distrib, hμ_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    have hcancel : ((2 ^ n : ℕ) : ℝ) * (γ / ((2 ^ n : ℕ) : ℝ)) = γ :=
      mul_div_cancel₀ γ (by positivity)
    rw [hcancel]
    by_cases hγz : γ = 0
    · rw [hγz]; norm_num
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
      have hΦs_sum_pos : 0 < ∑ v ∈ Xθ, |Φs v| := by
        have hlo := Finset.sum_le_sum fun v hv => hΦs_lb v hv
        rw [← Finset.mul_sum, hΛs_sum, mul_one] at hlo
        have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (le_trans hr hrR)
        have hprod_pos : 0 < 4 * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ :=
          mul_pos (by norm_num) (inv_pos.mpr (pow_pos (mul_pos (mul_pos (mul_pos hC_pos hn_pos) hm_pos) hR_pos) _))
        exact lt_of_lt_of_le hprod_pos hlo
      have h1mγ : 0 ≤ 1 - γ := by linarith
      linarith [mul_pos hγ_pos hΦs_sum_pos]
  -- Orthogonality of `Φfin`: `Φfin = (∑ μ z sgn(f z) Λz z) + ∑ μ z sgn(f z) (Λtz z - Λz z) + γ (Φs - Φ)`:
  have hΦfin_orth : HasOrthGeOn B d Φfin := by
    have hmain_orth : HasOrthGeOn B d (fun v => ∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) :=
      thm518_main_orth hc0 hC_ge1 hc2_const h1Cc_const hm hd1 hd_m hd_r Λ₀ Λ₁
        (fun v hv => ((hΛ₀_supp v).mp hv).1) (fun v hv => ((hΛ₁_supp v).mp hv).1)
        hΛ₀_sum hΛ₁_sum hΛ_orth f μ hμ_orth
    refine ⟨fun v hv => (Finset.mem_filter.mp (hΦfin_supp v hv)).1, fun P hP => ?_⟩
    have hsplit : ∀ v, Φfin v =
        (∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) -
        (∑ z : Fin n → Bool, μ z * sgn (f z) * (Λz z v - Λtz z v)) -
        γ * (Φ v - Φs v) := fun v => by
      dsimp only [Φfin]
      rw [← Finset.sum_sub_distrib]
      have hcon : (∑ z : Fin n → Bool, (μ z * sgn (f z) * Λz z v - μ z * sgn (f z) * (Λz z v - Λtz z v))) =
          ∑ z : Fin n → Bool, μ z * sgn (f z) * Λtz z v :=
        Finset.sum_congr rfl fun z _ => by ring
      rw [hcon]; ring
    dsimp only [innerPolyOn]
    simp_rw [hsplit, sub_mul, Finset.sum_sub_distrib]
    have ht1 : (∑ v ∈ B, (∑ z : Fin n → Bool, μ z * sgn (f z) * Λz z v) *
        MvPolynomial.eval (fun i => (v i : ℝ)) P) = 0 :=
      hmain_orth.2 P hP
    have ht2 : (∑ v ∈ B, (∑ z : Fin n → Bool, μ z * sgn (f z) * (Λz z v - Λtz z v)) *
        MvPolynomial.eval (fun i => (v i : ℝ)) P) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun z _ => by
        have hrw : (∑ v ∈ B, μ z * sgn (f z) * (Λz z v - Λtz z v) * MvPolynomial.eval (fun i => (v i : ℝ)) P) =
            (μ z * sgn (f z)) * innerPolyOn B (fun v => Λz z v - Λtz z v) P := by
          dsimp only [innerPolyOn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrw, (hΛtz_orth z).2 P (Nat.lt_succ_of_lt hP), mul_zero]
    have ht3 : (∑ v ∈ B, γ * (Φ v - Φs v) * MvPolynomial.eval (fun i => (v i : ℝ)) P) = 0 := by
      have hrw : (∑ v ∈ B, γ * (Φ v - Φs v) * MvPolynomial.eval (fun i => (v i : ℝ)) P) =
          γ * innerPolyOn B (fun v => Φ v - Φs v) P := by
        dsimp only [innerPolyOn]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrw, hΦs_orth.2 P (Nat.lt_succ_of_lt hP), mul_zero]
    rw [ht1, ht2, ht3, sub_self, sub_zero]
  -- Normalize `Λ v = (sgn (F v) * Φfin v) / ‖Φfin‖₁`:
  let Nfin : ℝ := ∑ v ∈ Xθ, |Φfin v|
  let Λ (v : Fin (n * m) → ℕ) : ℝ := sgn (F v) * Φfin v / Nfin
  refine ⟨Λ, fun v => ?_, fun v hv => ?_, ?_, ?_, fun v hv => ?_⟩
  · by_cases hv : v ∈ Xθ
    · exact div_nonneg (hΦfin_sgn_nn v hv) hΦfin_l1_pos.le
    · have h0 : Φfin v = 0 := by by_contra h; exact hv (hΦfin_supp v h)
      simp [Λ, h0]
  · refine hΦfin_supp v fun h0 => hv ?_; simp [Λ, h0]
  · dsimp only [Λ]
    rw [← Finset.sum_div]
    have heq : (∑ v ∈ Xθ, sgn (F v) * Φfin v) = Nfin :=
      Finset.sum_congr rfl fun v hv => by
        rw [← abs_of_nonneg (hΦfin_sgn_nn v hv), abs_mul, abs_sgn_eq_one, one_mul]
    rw [heq, div_self hΦfin_l1_pos.ne']
  · have heq : (fun v => sgn (F v) * Λ v) = fun v => Nfin⁻¹ * Φfin v := funext fun v => by
      dsimp only [Λ]
      calc sgn (F v) * (sgn (F v) * Φfin v / Nfin) = Nfin⁻¹ * (sgn (F v) ^ 2 * Φfin v) := by ring
        _ = Nfin⁻¹ * Φfin v := by rw [sgn_sq, one_mul]
    rw [heq]
    exact hasOrthGeOn_smul Nfin⁻¹ hΦfin_orth
  · dsimp only [Λ]
    have hnum : γ * (4 * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ * Λstar v) ≤ sgn (F v) * Φfin v := by
      rw [hΦfin_sgn_eq v hv]
      have h1 : 0 ≤ ∑ z : Fin n → Bool, (μ z - γ / ((2 ^ n : ℕ) : ℝ)) * Λtz z v :=
        Finset.sum_nonneg fun z _ => mul_nonneg (sub_nonneg.mpr (hμ_low z)) (hΛtz_nn z v)
      have h2 := mul_le_mul_of_nonneg_left (hΦs_lb v hv) hγ0
      linarith
    calc γ * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ * Λstar v
        = (γ * (4 * ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ * Λstar v)) / 4 := by ring
      _ ≤ (sgn (F v) * Φfin v) / 4 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ ≤ (sgn (F v) * Φfin v) / Nfin :=
          div_le_div_of_nonneg_left (hΦfin_sgn_nn v hv) hΦfin_l1_pos hΦfin_l1_le4

/-- Express any Walsh character `walshChi S` on `Fin θ × Fin L → Bool` as a multilinear
`MvPolynomial (Fin θ × Fin L) ℝ` of total degree at most `S.card` agreeing on every Boolean input
via `boolToReal`. -/
private theorem walshChi_eq_mvPoly {θ L : ℕ} (S : Finset (Fin θ × Fin L)) :
    ∃ P : MvPolynomial (Fin θ × Fin L) ℝ,
      P.totalDegree ≤ S.card ∧
      ∀ X : Fin θ → Fin L → Bool,
        MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P =
          ∏ p ∈ S, sgn (X p.1 p.2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨1, by simp, fun X => by simp⟩
  | @insert a S ha ih =>
      obtain ⟨P, hP_deg, hP_eval⟩ := ih
      let Q : MvPolynomial (Fin θ × Fin L) ℝ :=
        (MvPolynomial.C (1 : ℝ) - MvPolynomial.C (2 : ℝ) * MvPolynomial.X a) * P
      have hlin : (MvPolynomial.C (1 : ℝ) - MvPolynomial.C (2 : ℝ) * MvPolynomial.X a).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      refine ⟨Q, ?_, fun X => ?_⟩
      · rw [Finset.card_insert_of_notMem ha]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hlin hP_deg |>.trans_eq (Nat.add_comm 1 _))
      · dsimp only [Q]
        rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_X,
          hP_eval X, Finset.prod_insert ha]
        congr 1
        dsimp only [boolToReal]
        cases X a.1 a.2 <;> (simp only [sgn]; norm_num)

/-- **Theorem 5.19 of Sherstov–Wu (Boolean Smooth Threshold-Degree Amplification):**
There exists an absolute constant `C ≥ 1` such that for all positive integers `n, m, θ` with
`θ ≥ C · n · m · (1 + log (2nm))`, taking `ℓ = ceilLog2 (n * m + 1)`, `L = 6 * ℓ`, and the
explicit Sherstov compressor `G : (Fin θ → Fin L → Bool) → (Fin (n * m) → ℕ)` of `Theorem 3.9`
with `H(x)_i = MP*_{m,θ}(G(x)_{i,·})`, every Boolean function `f : (Fin n → Bool) → Bool` with
`HasSmoothThresholdDegGe f γ D_f` (`γ ∈ [0, 1]`) and every positive integer `d` with
`d ≤ (1 / C) · min(m · D_f, θ / (4 · m · (1 + log (2θ))))` satisfies both
`HasSmoothThresholdDegGe (f ∘ H) (γ · (θ ^ (30 * d))⁻¹) (d * (ℓ + 1))` and
`HasSmoothThresholdDegGe (f ∘ ¬H) (γ · (θ ^ (30 * d))⁻¹) (d * (ℓ + 1))`.
Moreover, `H` is explicitly realized by `sw19AndOrAndMap G` (computable by `composeMonotoneAndOrAnd`
with bottom fan-in `≤ L` and polynomial size). -/
theorem sw19_theorem_5_19_boolean_smooth_amplification :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n m θ : ℕ}, 1 ≤ n → 1 ≤ m →
        C * ((n * m : ℕ) : ℝ) * (1 + Real.log ((2 * n * m : ℕ) : ℝ)) ≤ (θ : ℝ) →
        let ℓ := ceilLog2 (n * m + 1)
        let L := 6 * ℓ
        ∃ G : (Fin θ → Fin L → Bool) → (Fin (n * m) → ℕ),
          (∀ X, vecWeight (G X) ≤ θ) ∧
          (∃ h : Fin n → Fin m → (Fin L → Bool) → Bool,
            ∀ (X : Fin θ → Fin L → Bool) (i : Fin n),
              mpStarFun (fun j : Fin m => G X (finProdFinEquiv (i, j))) =
                decide (∀ j : Fin m, ∃ t : Fin θ, h i j (X t) = true)) ∧
          ∀ {D_f d : ℕ} {γ : ℝ}, 1 ≤ d → 0 ≤ γ → γ ≤ 1 →
            (d : ℝ) ≤ (1 / C) * ((m * D_f : ℕ) : ℝ) →
            (d : ℝ) ≤ (1 / C) * (θ : ℝ) / (4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ))) →
            ∀ (f : (Fin n → Bool) → Bool), HasSmoothThresholdDegGe f γ D_f →
            let H (x : Fin (θ * L) → Bool) : Fin n → Bool :=
              fun i => mpStarFun (fun j => G (fun t k => x (finProdFinEquiv (t, k))) (finProdFinEquiv (i, j)))
            HasSmoothThresholdDegGe (fun x => f (H x)) (γ * ((θ : ℝ) ^ (30 * d))⁻¹) (d * (ℓ + 1)) ∧
            HasSmoothThresholdDegGe (fun x => f (fun i => !H x i)) (γ * ((θ : ℝ) ^ (30 * d))⁻¹) (d * (ℓ + 1)) := by
  classical
  obtain ⟨C, hC1, hT518⟩ := sw19_theorem_5_18_smooth_amplification
  refine ⟨C, hC1, fun {n m θ} hn hm hθ => ?_⟩
  intro ℓ L
  obtain ⟨G, hG_wt, hG_surj, hG_poly, hG_dnf⟩ := sherstov_compressor (n := n * m) (θ := θ) (Nat.mul_pos hn hm)
  refine ⟨G, hG_wt, ?_, fun {D_f d γ} hd1 hγ0 hγ1 hd_m hd_θ f hf => ?_⟩
  · -- Extract the per-coordinate `h i j : (Fin L → Bool) → Bool` from `hG_dnf`:
    choose h0 _C hh0 using fun p : Fin (n * m) => hG_dnf p
    refine ⟨fun i j => h0 (finProdFinEquiv (i, j)), fun X i => ?_⟩
    dsimp only [mpStarFun]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    constructor
    · intro hall j
      have hpos : 1 ≤ G X (finProdFinEquiv (i, j)) := hall j
      have h1 := (hh0 (finProdFinEquiv (i, j))).1 X
      rw [decide_eq_true_iff.mpr hpos] at h1
      exact decide_eq_true_iff.mp h1
    · intro hall j
      have h1 := (hh0 (finProdFinEquiv (i, j))).1 X
      rw [decide_eq_true_iff.mpr (hall j)] at h1
      exact decide_eq_true_iff.mp h1.symm
  · intro H
    -- Prove the general claim for any `f₀` with `HasSmoothThresholdDegGe f₀ γ D_f`, then apply to `f` and `f ∘ ¬`:
    have hcore : ∀ (f₀ : (Fin n → Bool) → Bool), HasSmoothThresholdDegGe f₀ γ D_f →
        HasSmoothThresholdDegGe (fun x => f₀ (H x)) (γ * ((θ : ℝ) ^ (30 * d))⁻¹) (d * (ℓ + 1)) := by
      intro f₀ hf₀
      let r : ℕ := m ^ 2
      let R : ℕ := max θ (m ^ 2)
      have hr1 : 1 ≤ r := by dsimp only [r]; nlinarith
      have hrR : r ≤ R := le_max_right _ _
      have hθR : θ ≤ R := le_max_left _ _
      have hL2nm : 1 ≤ 1 + Real.log ((2 * n * m : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((2 * n * m : ℕ) : ℝ) by
          exact_mod_cast (by nlinarith : 1 ≤ 2 * n * m))]
      have hCnm_le_θ : C * ((n * m : ℕ) : ℝ) ≤ (θ : ℝ) :=
        (le_mul_of_one_le_right (by positivity) hL2nm).trans hθ
      have hnm_le_θ : n * m ≤ θ := by
        have h1 : ((n * m : ℕ) : ℝ) ≤ (θ : ℝ) :=
          (le_mul_of_one_le_left (Nat.cast_nonneg _) hC1).trans hCnm_le_θ
        exact_mod_cast h1
      have hm_le_θ : m ≤ θ := (Nat.le_mul_of_pos_left m hn).trans hnm_le_θ
      have hθ1 : 1 ≤ θ := le_trans (Nat.mul_pos hn hm) hnm_le_θ
      have hR_le_θ2 : R ≤ θ ^ 2 := max_le (Nat.le_self_pow (by decide) θ) (Nat.pow_le_pow_left hm_le_θ 2)
      have hsr_eq : Real.sqrt (r : ℝ) = (m : ℝ) := by
        dsimp only [r]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg m)
      have hd_r : (d : ℝ) ≤ (1 / C) * (Real.sqrt (r : ℝ) * (D_f : ℝ)) := by
        rw [hsr_eq]; simpa [Nat.cast_mul] using hd_m
      have hd_θ' : (d : ℝ) ≤ (1 / C) * (θ : ℝ) /
          (Real.sqrt (r : ℝ) * (1 + Real.log ((2 * n * m * R : ℕ) : ℝ))) := by
        rw [hsr_eq]
        have hlog_bd : 1 + Real.log ((2 * n * m * R : ℕ) : ℝ) ≤ 4 * (1 + Real.log ((2 * θ : ℕ) : ℝ)) := by
          have harg : ((2 * n * m * R : ℕ) : ℝ) ≤ ((2 * θ : ℕ) : ℝ) ^ 3 := by
            have hnat : 2 * n * m * R ≤ (2 * θ) ^ 3 := by
              have h1 : 2 * n * m * R ≤ 2 * θ * θ ^ 2 := by
                rw [show 2 * n * m * R = 2 * (n * m) * R by ring]
                exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnm_le_θ) hR_le_θ2
              have h2 : 2 * θ * θ ^ 2 ≤ 8 * θ * θ ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
              have h3 : (2 * θ) ^ 3 = 8 * θ * θ ^ 2 := by ring
              omega
            exact_mod_cast hnat
          have h2nmR_pos : 1 ≤ 2 * n * m * R := by
            rw [show 2 * n * m * R = 2 * (n * m) * R by ring]
            exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hn hm)) (le_trans hr1 hrR)
          have hlog_le : Real.log ((2 * n * m * R : ℕ) : ℝ) ≤ 3 * Real.log ((2 * θ : ℕ) : ℝ) := by
            have hpos : (0 : ℝ) < ((2 * n * m * R : ℕ) : ℝ) := by exact_mod_cast h2nmR_pos
            calc Real.log ((2 * n * m * R : ℕ) : ℝ) ≤ Real.log (((2 * θ : ℕ) : ℝ) ^ 3) :=
                  Real.log_le_log hpos harg
              _ = 3 * Real.log ((2 * θ : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
          have hlog_nn : 0 ≤ Real.log ((2 * θ : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * θ))
          linarith
        refine hd_θ.trans ?_
        have hpos1 : 0 < (m : ℝ) * (1 + Real.log ((2 * n * m * R : ℕ) : ℝ)) := by
          have h2nmR_pos : 1 ≤ 2 * n * m * R := by
            rw [show 2 * n * m * R = 2 * (n * m) * R by ring]
            exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hn hm)) (le_trans hr1 hrR)
          have : 0 ≤ Real.log ((2 * n * m * R : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h2nmR_pos)
          positivity
        have hmul_le : (m : ℝ) * (1 + Real.log ((2 * n * m * R : ℕ) : ℝ)) ≤
            4 * (m : ℝ) * (1 + Real.log ((2 * θ : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg (α := ℝ) m)
          linarith
        exact div_le_div_of_nonneg_left (by positivity) hpos1 hmul_le
      let B := boxSet (fun _ : Fin (n * m) => R)
      let Xθ := B.filter fun v => vecWeight v ≤ θ
      have hG_mem : ∀ X : Fin θ → Fin L → Bool, G X ∈ Xθ := fun X =>
        Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun p => by
          have h1 : G X p ≤ vecWeight (G X) :=
            Finset.single_le_sum (f := fun q => G X q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
          exact le_trans (le_trans h1 (hG_wt X)) hθR, hG_wt X⟩
      let Λstar (v : Fin (n * m) → ℕ) : ℝ :=
        (((Finset.univ : Finset (Fin θ → Fin L → Bool)).filter fun X => G X = v).card : ℝ) /
          ((2 ^ (θ * L) : ℕ) : ℝ)
      have hcard_dom : Fintype.card (Fin θ → Fin L → Bool) = 2 ^ (θ * L) := by
        simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
      have hΛs_sum : (∑ v ∈ Xθ, Λstar v) = 1 := by
        dsimp only [Λstar]
        rw [← Finset.sum_div, ← Nat.cast_sum]
        have hfib : (∑ v ∈ Xθ, ((Finset.univ : Finset (Fin θ → Fin L → Bool)).filter fun X => G X = v).card) =
            (Finset.univ : Finset (Fin θ → Fin L → Bool)).card :=
          Finset.sum_card_fiberwise_eq_card_filter _ _ G |>.trans (by
            rw [Finset.filter_true_of_mem fun X _ => hG_mem X])
        rw [hfib, Finset.card_univ, hcard_dom, div_self (by positivity)]
      obtain ⟨Λ, hΛ_nn, hΛ_supp, hΛ_sum, hΛ_orth, hΛ_lb⟩ :=
        hT518 hn hm hr1 hrR hd1 hγ0 hγ1 hθ hd_m hd_r hd_θ' f₀ hf₀ Λstar
          (fun _ _ => by dsimp only [Λstar]; positivity) hΛs_sum
      -- Pull back `Λ` through `G` to a probability distribution `μ` on `Fin (θ * L) → Bool`:
      let toMat (x : Fin (θ * L) → Bool) : Fin θ → Fin L → Bool := fun t k => x (finProdFinEquiv (t, k))
      let eMat : (Fin (θ * L) → Bool) ≃ (Fin θ → Fin L → Bool) :=
        { toFun := toMat
          invFun := fun X p => X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
          left_inv := fun x => funext fun p => by dsimp only [toMat]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
          right_inv := fun X => funext fun t => funext fun k => by dsimp only [toMat]; rw [Equiv.symm_apply_apply] }
      let fibCard (v : Fin (n * m) → ℕ) : ℕ :=
        ((Finset.univ : Finset (Fin θ → Fin L → Bool)).filter fun X => G X = v).card
      have hfib_pos : ∀ v ∈ Xθ, 0 < fibCard v := fun v hv =>
        Finset.card_pos.mpr (hG_surj v (Finset.mem_filter.mp hv).2)
      let μ (x : Fin (θ * L) → Bool) : ℝ := Λ (G (eMat x)) / (fibCard (G (eMat x)) : ℝ)
      refine ⟨μ, fun x => div_nonneg (hΛ_nn _) (Nat.cast_nonneg _), ?_, fun x => ?_, fun S hS => ?_⟩
      · have hrew := Fintype.sum_equiv eMat μ (fun X => Λ (G X) / (fibCard (G X) : ℝ)) (fun _ => rfl)
        rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := G) (t := Xθ) (fun X _ => hG_mem X)]
        have hterm : ∀ v ∈ Xθ,
            (∑ X ∈ Finset.univ.filter (fun X : Fin θ → Fin L → Bool => G X = v),
              Λ (G X) / (fibCard (G X) : ℝ)) = Λ v := fun v hv => by
          have hcon : (∑ X ∈ Finset.univ.filter (fun X : Fin θ → Fin L → Bool => G X = v),
                Λ (G X) / (fibCard (G X) : ℝ)) =
              ∑ _X ∈ Finset.univ.filter (fun X : Fin θ → Fin L → Bool => G X = v),
                Λ v / (fibCard v : ℝ) :=
            Finset.sum_congr rfl fun X hX => by rw [(Finset.mem_filter.mp hX).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul]
          exact mul_div_cancel₀ (Λ v) (Nat.cast_pos.mpr (hfib_pos v hv)).ne'
        rw [Finset.sum_congr rfl hterm]; exact hΛ_sum
      · have hvX : G (eMat x) ∈ Xθ := hG_mem (eMat x)
        have hfc_pos : (0 : ℝ) < (fibCard (G (eMat x)) : ℝ) := Nat.cast_pos.mpr (hfib_pos _ hvX)
        have hlb := hΛ_lb (G (eMat x)) hvX
        have hCnmR_le : (C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d) ≤ (θ : ℝ) ^ (30 * d) := by
          have hbase : C * (n : ℝ) * (m : ℝ) * (R : ℝ) ≤ (θ : ℝ) ^ 3 := by
            have hR_R : (R : ℝ) ≤ (θ : ℝ) ^ 2 := by exact_mod_cast hR_le_θ2
            calc C * (n : ℝ) * (m : ℝ) * (R : ℝ)
                = (C * ((n * m : ℕ) : ℝ)) * (R : ℝ) := by push_cast; ring
              _ ≤ (θ : ℝ) * (θ : ℝ) ^ 2 := mul_le_mul hCnm_le_θ hR_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              _ = (θ : ℝ) ^ 3 := by ring
          calc (C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d)
              ≤ ((θ : ℝ) ^ 3) ^ (9 * d) := pow_le_pow_left₀ (by positivity) hbase _
            _ = (θ : ℝ) ^ (27 * d) := by rw [← pow_mul]; ring_nf
            _ ≤ (θ : ℝ) ^ (30 * d) := pow_le_pow_right₀ (by exact_mod_cast hθ1) (by omega)
        have hinv_le : ((θ : ℝ) ^ (30 * d))⁻¹ ≤ ((C * (n : ℝ) * (m : ℝ) * (R : ℝ)) ^ (9 * d))⁻¹ :=
          inv_anti₀ (by positivity) hCnmR_le
        have hstep : γ * ((θ : ℝ) ^ (30 * d))⁻¹ * Λstar (G (eMat x)) ≤ Λ (G (eMat x)) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hγ0)
            (by dsimp only [Λstar]; positivity)).trans hlb
        dsimp only [μ]
        rw [div_le_div_iff₀ (by positivity) hfc_pos]
        dsimp only [Λstar, fibCard] at hstep
        have hrew : γ * ((θ : ℝ) ^ (30 * d))⁻¹ * (fibCard (G (eMat x)) : ℝ) =
            (γ * ((θ : ℝ) ^ (30 * d))⁻¹ * ((fibCard (G (eMat x)) : ℝ) / ((2 ^ (θ * L) : ℕ) : ℝ))) *
              ((2 ^ (θ * L) : ℕ) : ℝ) := by
          field_simp [show ((2 ^ (θ * L) : ℕ) : ℝ) ≠ 0 by positivity]
        have hstep' : γ * ((θ : ℝ) ^ (30 * d))⁻¹ * ((fibCard (G (eMat x)) : ℝ) / ((2 ^ (θ * L) : ℕ) : ℝ)) ≤
            Λ (G (eMat x)) := hstep
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hstep' (by positivity)
      · -- Orthogonality: lift `walshChi S` to `P : MvPolynomial (Fin θ × Fin L) ℝ`, compress via `hG_poly`:
        let S' : Finset (Fin θ × Fin L) := S.map finProdFinEquiv.symm.toEmbedding
        have hS'_card : S'.card = S.card := Finset.card_map _
        obtain ⟨P, hP_deg, hP_eval⟩ := walshChi_eq_mvPoly S'
        obtain ⟨Q, hQ_deg, hQ_avg⟩ := hG_poly P
        have hQ_lt : Q.totalDegree < d := by
          have h1 : P.totalDegree < (ceilLog2 (n * m + 1) + 1) * d := by
            have : P.totalDegree < d * (ℓ + 1) := by omega
            dsimp only [ℓ] at this; linarith
          exact lt_of_le_of_lt hQ_deg (Nat.div_lt_of_lt_mul h1)
        have hchi_eq : ∀ x : Fin (θ * L) → Bool,
            walshChi S x = MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (eMat x p.1) p.2) P := fun x => by
          rw [hP_eval (eMat x)]
          dsimp only [walshChi, S']
          rw [Finset.prod_map]
          exact Finset.prod_congr rfl fun k _ => by
            change sgn (x k) = sgn (x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)))
            rw [Prod.mk.eta, Equiv.apply_symm_apply]
        let Fv (v : Fin (n * m) → ℕ) : Bool :=
          f₀ (fun i : Fin n => mpStarFun (fun j : Fin m => v (finProdFinEquiv (i, j))))
        have hrew := Fintype.sum_equiv eMat
          (fun x => μ x * sgn (f₀ (H x)) * walshChi S x)
          (fun X => (Λ (G X) / (fibCard (G X) : ℝ)) * sgn (Fv (G X)) *
            MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P)
          (fun x => by rw [hchi_eq x]; rfl)
        rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := G) (t := Xθ) (fun X _ => hG_mem X)]
        have hterm : ∀ v ∈ Xθ,
            (∑ X ∈ Finset.univ.filter (fun X : Fin θ → Fin L → Bool => G X = v),
              (Λ (G X) / (fibCard (G X) : ℝ)) * sgn (Fv (G X)) *
                MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P) =
            (sgn (Fv v) * Λ v) * MvPolynomial.eval (fun i => (v i : ℝ)) Q := fun v hv => by
          have hcon : (∑ X ∈ Finset.univ.filter (fun X : Fin θ → Fin L → Bool => G X = v),
                (Λ (G X) / (fibCard (G X) : ℝ)) * sgn (Fv (G X)) *
                  MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P) =
              (sgn (Fv v) * Λ v) * ((fibCard v : ℝ)⁻¹ *
                ∑ X ∈ Finset.univ.filter (fun X : Fin θ → Fin L → Bool => G X = v),
                  MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun X hX => by
              rw [(Finset.mem_filter.mp hX).2, div_eq_mul_inv]; ring
          rw [hcon, hQ_avg v (Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hterm]
        have hsub : (∑ v ∈ Xθ, (sgn (Fv v) * Λ v) * MvPolynomial.eval (fun i => (v i : ℝ)) Q) =
            innerPolyOn B (fun v => sgn (Fv v) * Λ v) Q :=
          Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnv => by
            have h0 : Λ v = 0 := by by_contra h; exact hnv (hΛ_supp v h)
            rw [h0, mul_zero, zero_mul]
        rw [hsub]
        exact hΛ_orth.2 Q hQ_lt
    exact ⟨hcore f hf, hcore (fun z => f (fun i => !z i)) (hasSmoothThresholdDegGe_neg_inputs hf)⟩


/-! ## Section 3: Two-Party and Multiparty NOF Discrepancy & `PP` (`Theorems 1.4` and `4.10`) -/

/-- **Theorem 1.4 of Sherstov–Wu (Two-Party `AC⁰` Discrepancy & Weakly Unbounded-Error `PP`):**
For every fixed depth `k ≥ 3`, there exists `c_k > 0` such that for every `n ≥ 2`, the pattern
matrix `F_n(x, (V, w)) = f_n(pmExtract x (V, w))` (`t = 2`, induced by the monotone depth-`k`
`AC⁰` function `f_n` of Theorem 4.9) admits a probability distribution `μ` on
`PMRow n 2 × PMCol n 2` whose discrepancy on every combinatorial rectangle `A × B` is at most
`2^{-D / 2}` with
`D = ⌊c_k · n^{(k - 1) / (k + 1)} / (1 + log n)^{sw19PolylogExp k}⌋`,
and consequently every public-coin protocol `P` computing `F_n` with error `≤ ε` satisfies
`1 - 2 * ε ≤ 2^{P.cost} · 2^{-D / 2}`. -/
theorem sw19_theorem_1_4_two_party_disc_pp (k : ℕ) (hk : 3 ≤ k) :
    ∃ (c_k : ℝ) (E_k B_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧ 1 ≤ B_k ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (C : AC0Circuit) (L_C : LayeredCircuit),
          C = L_C.toAC0Circuit ∧ C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          (∀ g ∈ C.gates, ∀ i : ℕ, g ≠ AC0GateOp.neg i) ∧
          C.depth ≤ k ∧ C.gates.length ≤ (n + 2) ^ E_k ∧
          L_C.bottomFanIn ≤ B_k * (Nat.log 2 n + 1) ∧
          let f_n : (Fin n → Bool) → Bool := fun z => C.eval (List.ofFn z)
          let F_n : PMRow n 2 → PMCol n 2 → Bool := fun x vw => f_n (pmExtract x vw)
          let D := Nat.floor (c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
            (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k))
          ∃ μ : PMRow n 2 → PMCol n 2 → ℝ,
            (∀ x vw, 0 ≤ μ x vw) ∧
            (∑ x : PMRow n 2, ∑ vw : PMCol n 2, μ x vw) = 1 ∧
            (∀ (A : Finset (PMRow n 2)) (B : Finset (PMCol n 2)),
              |∑ x ∈ A, ∑ vw ∈ B, μ x vw * sgn (F_n x vw)| ≤ Real.sqrt ((1 / 2 : ℝ) ^ D)) ∧
            (∀ (P : PNP.GoosPitassiCBSLiftingEngine.RandProtocol (PMRow n 2) (PMCol n 2) Bool)
                (ε : ℝ), 0 ≤ ε → P.ErrLe (fun x vw v => v = F_n x vw) ε →
              1 - 2 * ε ≤ (2 : ℝ) ^ P.cost * Real.sqrt ((1 / 2 : ℝ) ^ D)) := by
  obtain ⟨c_k, E_k, B_k, hck0, hEk1, hBk1, hfam⟩ := sw19_theorem_4_9_ac0_threshold_deg k (by omega)
  refine ⟨c_k, E_k, B_k, hck0, hEk1, hBk1, fun n hn => ?_⟩
  obtain ⟨C, L_C, hC_eq, hvar, hwf, hnomod, hmon, hdep, hsz, hbf, hdeg⟩ := hfam n hn
  refine ⟨C, L_C, hC_eq, hvar, hwf, hnomod, hmon, hdep, hsz, hbf (by omega), ?_⟩
  intro f_n F_n D
  by_cases hD0 : D = 0
  · let Ntot : ℝ := (Fintype.card (PMRow n 2) : ℝ) * (Fintype.card (PMCol n 2) : ℝ)
    have hNtot_pos : 0 < Ntot := by
      dsimp only [Ntot]; rw [card_pmRow, card_pmCol]; positivity
    let μ : PMRow n 2 → PMCol n 2 → ℝ := fun _ _ => Ntot⁻¹
    have hsum1 : (∑ x : PMRow n 2, ∑ vw : PMCol n 2, μ x vw) = 1 := by
      simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [Ntot]; field_simp [hNtot_pos.ne']
    have hdisc : ∀ (A : Finset (PMRow n 2)) (B : Finset (PMCol n 2)),
        |∑ x ∈ A, ∑ vw ∈ B, μ x vw * sgn (F_n x vw)| ≤ Real.sqrt ((1 / 2 : ℝ) ^ D) := fun A B => by
      rw [hD0, pow_zero, Real.sqrt_one]
      calc |∑ x ∈ A, ∑ vw ∈ B, μ x vw * sgn (F_n x vw)|
          ≤ ∑ x ∈ A, ∑ vw ∈ B, |μ x vw * sgn (F_n x vw)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ x ∈ A, ∑ vw ∈ B, μ x vw := Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by
              rw [abs_mul, abs_sgn_eq_one, mul_one, abs_of_nonneg (by positivity)]
        _ ≤ ∑ x : PMRow n 2, ∑ vw : PMCol n 2, μ x vw :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => by positivity) |>.trans'
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
        _ = 1 := hsum1
    refine ⟨μ, fun _ _ => by positivity, hsum1, hdisc, fun P ε hε hP => ?_⟩
    rw [hD0, pow_zero, Real.sqrt_one, mul_one]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P.cost := one_le_pow₀ (by norm_num)
    linarith
  · let d := D - 1
    have hd1 : d + 1 = D := by omega
    have hD_le : ((d + 1 : ℕ) : ℝ) ≤ c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
        (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k) := by
      rw [hd1]; refine Nat.floor_le ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
      positivity
    have hnot := hdeg d hD_le
    obtain ⟨ψ, hl1, horth_w, hsign⟩ :=
      (thresholdDeg_gt_iff_exists_dual (sgnFn f_n) (fun z => abs_sgn_eq_one (f_n z)) d).mp hnot
    have hspec := patternMatrix_dual_spectral_bound n (by decide : 0 < 2) hl1 horth_w
    let Ψ : PMRow n 2 → PMCol n 2 → ℝ := fun x vw => pmDualMatrix n 2 ψ x vw
    let μ : PMRow n 2 → PMCol n 2 → ℝ := fun x vw => |Ψ x vw|
    have hΨ_sign : ∀ x vw, Ψ x vw * sgn (F_n x vw) = μ x vw := fun x vw => by
      dsimp only [μ, Ψ, pmDualMatrix, Matrix.smul_apply, smul_eq_mul, patternMatrix, F_n]
      have hden_pos : (0 : ℝ) < (((Fintype.card (PMRow n 2) * 2 ^ n : ℕ) : ℝ)) := by
        rw [card_pmRow]; positivity
      have hs := hsign (pmExtract x vw)
      dsimp only [sgnFn] at hs
      have hmul_abs : ψ (pmExtract x vw) * sgn (f_n (pmExtract x vw)) = |ψ (pmExtract x vw)| := by
        rw [← abs_of_nonneg hs, abs_mul, abs_sgn_eq_one, mul_one]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hden_pos), mul_assoc, hmul_abs]
    have hμ_sgn : ∀ x vw, μ x vw * sgn (F_n x vw) = Ψ x vw := fun x vw => by
      rw [← hΨ_sign x vw, mul_assoc, ← sq, sgn_sq, mul_one]
    have hrect : ∀ (A : Finset (PMRow n 2)) (B : Finset (PMCol n 2)),
        |∑ x ∈ A, ∑ vw ∈ B, Ψ x vw| ≤ Real.sqrt ((1 / 2 : ℝ) ^ D) := fun A B => by
      rw [← hd1]
      simpa using pmDualMatrix_rect_bound (by decide : 0 < 2) ψ hl1 horth_w A B
    have hsum1 : (∑ x : PMRow n 2, ∑ vw : PMCol n 2, μ x vw) = 1 := hspec.1
    refine ⟨μ, fun _ _ => abs_nonneg _, hsum1, fun A B => ?_, fun P ε hε hP => ?_⟩
    · simp_rw [hμ_sgn]; exact hrect A B
    · have hcorr : (1 : ℝ) ≤ ∑ x : PMRow n 2, ∑ vw : PMCol n 2, Ψ x vw * sgn (F_n x vw) := by
        simp_rw [hΨ_sign]; exact le_of_eq hsum1.symm
      have hrb := randComm_generalized_discrepancy_lb F_n Ψ (Real.sqrt ((1 / 2 : ℝ) ^ D)) 1 1 ε
        hrect (le_of_eq hsum1) hcorr P hε hP
      linarith

/-- **Unconditional `ℓ`-Party NOF Discrepancy Lifting Helper:**
For any `(k' + 2)`-party block-disjointness composition `F x = f (fun i => blockDisj (x i))` on
`n` blocks of width `b` satisfying `16 * n ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 ≤ b` (`0 < b`), if `f`
has threshold degree `> d`, then `F` admits a probability distribution `ν` on
`MultiBlock k' (Fin n) (fun _ => Fin b)` whose correlation with every `(k' + 2)`-party cylinder
intersection `C` is at most `2 * (1 / 4) ^ (d + 1)`. -/
theorem sw19_nof_discrepancy_of_thresholdDeg {k' n b d : ℕ} (hn : 1 ≤ n) (hb : 0 < b)
    (hb_big : 16 * n ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 ≤ b)
    (f : (Fin n → Bool) → Bool) (hnot : ¬ HasThresholdDegLe (sgnFn f) d) :
    ∃ ν : PNP.SherstovDirectionalDerivNOFDisjCore.MultiBlock k' (Fin n) (fun _ => Fin b) → ℝ,
      (∀ x, 0 ≤ ν x) ∧
      (∑ x, ν x) = 1 ∧
      ∀ C : PNP.SherstovDirectionalDerivNOFDisjCore.BlockCyl k' (Fin n) (fun _ => Fin b),
        |∑ x, ν x * C.eval x * sgn (f (fun i => PNP.SherstovDirectionalDerivNOFDisjCore.blockDisj (x i)))| ≤
          2 * (1 / 4 : ℝ) ^ (d + 1) := by
  classical
  open PNP.SherstovDirectionalDerivNOFDisjCore in
  obtain ⟨ψ, hl1, horth_sub, hsign⟩ :=
    (thresholdDeg_gt_iff_exists_dual (sgnFn f) (fun z => abs_sgn_eq_one (f z)) d).mp hnot
  let ν : MultiBlock k' (Fin n) (fun _ => Fin b) → ℝ := fun x =>
    ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * |ψ (fun i => blockDisj (x i))|
  have hmu_nn : ∀ x : MultiBlock k' (Fin n) (fun _ => Fin b), 0 ≤ muProdProb k' (fun _ => Fin b) x := fun x =>
    Finset.prod_nonneg fun i _ => muProb_nonneg k' (Fin b) (x i)
  have hν_nn : ∀ x, 0 ≤ ν x := fun x => mul_nonneg (mul_nonneg (by positivity) (hmu_nn x)) (abs_nonneg _)
  have hν_sum : (∑ x, ν x) = 1 := by
    dsimp only [ν]
    have hmul : (∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
        ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * |ψ (fun i => blockDisj (x i))|) =
        ((2 ^ n : ℕ) : ℝ) * ∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
          muProdProb k' (fun _ => Fin b) x * |ψ (fun i => blockDisj (x i))| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, sum_muProdProb_mul_blockDisj_fn k' hb (fun z => |ψ z|), Fintype.card_fin, hl1]
    field_simp [show ((2 ^ n : ℕ) : ℝ) ≠ 0 by positivity]
  refine ⟨ν, hν_nn, hν_sum, fun C => ?_⟩
  have hν_sgn : ∀ x, ν x * C.eval x * sgn (f (fun i => blockDisj (x i))) =
      ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * C.eval x * ψ (fun i => blockDisj (x i)) := fun x => by
    dsimp only [ν]
    have hs := hsign (fun i => blockDisj (x i))
    dsimp only [sgnFn] at hs
    have habs : |ψ (fun i => blockDisj (x i))| * sgn (f (fun i => blockDisj (x i))) =
        ψ (fun i => blockDisj (x i)) := by
      have h1 : ψ (fun i => blockDisj (x i)) * sgn (f (fun i => blockDisj (x i))) =
          |ψ (fun i => blockDisj (x i))| := by rw [← abs_of_nonneg hs, abs_mul, abs_sgn_eq_one, mul_one]
      rw [← h1, mul_assoc, ← sq, sgn_sq, mul_one]
    calc ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * |ψ (fun i => blockDisj (x i))| *
            C.eval x * sgn (f (fun i => blockDisj (x i)))
        = ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * C.eval x *
            (|ψ (fun i => blockDisj (x i))| * sgn (f (fun i => blockDisj (x i)))) := by ring
      _ = ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * C.eval x * ψ (fun i => blockDisj (x i)) := by
            rw [habs]
  simp_rw [hν_sgn]
  let γ : ℝ := ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (b : ℝ)
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_le : γ ≤ 1 / (4 * (n : ℝ)) := by
    have hsq : (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) * (4 * (n : ℝ))) ^ 2 ≤ (Real.sqrt (b : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg b)]
      have hR : ((16 * n ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_big
      push_cast at hR; linarith
    have hle : ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) * (4 * (n : ℝ)) ≤ Real.sqrt (b : ℝ) :=
      le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 4 * n)
    have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)
    dsimp only [γ]; rw [div_le_div_iff₀ hsb_pos h4n_pos]; linarith
  have hS_disc : ∀ S : Finset (Fin n),
      |∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
        muProdProb k' (fun _ => Fin b) x * C.eval x * walshChi S (fun i => blockDisj (x i))| ≤
      γ ^ S.card := fun S => by
    let eS : MultiBlock k' (Fin n) (fun _ => Fin b) ≃
        MultiBlock k' {i : Fin n // i ∈ S} (fun _ => Fin b) ×
        MultiBlock k' {i : Fin n // i ∉ S} (fun _ => Fin b) :=
      { toFun := fun x => (fun i => x i.1, fun i => x i.1)
        invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun x => funext fun i => by by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun i => by simp [i.2]) (funext fun i => by simp [i.2]) }
    have hrew : (∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
        muProdProb k' (fun _ => Fin b) x * C.eval x * walshChi S (fun i => blockDisj (x i))) =
        ∑ y : MultiBlock k' {i : Fin n // i ∉ S} (fun _ => Fin b),
          muProdProb k' (fun _ => Fin b) y *
            ∑ u : MultiBlock k' {i : Fin n // i ∈ S} (fun _ => Fin b),
              muProdProb k' (fun _ => Fin b) u * C.eval (eS.symm (u, y)) * prodBlockSgn u := by
      rw [Fintype.sum_equiv eS _ (fun p => muProdProb k' (fun _ => Fin b) (eS.symm p) *
            C.eval (eS.symm p) * walshChi S (fun i => blockDisj (eS.symm p i)))
          (fun x => by rw [eS.symm_apply_apply]),
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hprod_mu : muProdProb k' (fun _ => Fin b) (eS.symm (u, y)) =
          muProdProb k' (fun _ => Fin b) y * muProdProb k' (fun _ => Fin b) u := by
        dsimp only [muProdProb]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S), mul_comm]
        congr 1
        · symm
          refine Finset.prod_bij (fun (i : {i : Fin n // i ∉ S}) _ => i.1)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by
              change muProb k' (Fin b) (y i) =
                muProb k' (Fin b) (if hi : i.1 ∈ S then u ⟨i.1, hi⟩ else y ⟨i.1, hi⟩)
              simp [i.2])
        · symm
          refine Finset.prod_bij (fun (i : {i : Fin n // i ∈ S}) _ => i.1)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by
              change muProb k' (Fin b) (u i) =
                muProb k' (Fin b) (if hi : i.1 ∈ S then u ⟨i.1, hi⟩ else y ⟨i.1, hi⟩)
              simp [i.2])
      have hchi : walshChi S (fun i => blockDisj (eS.symm (u, y) i)) = prodBlockSgn u := by
        dsimp only [walshChi, prodBlockSgn, blockSgn]
        symm
        refine Finset.prod_bij (fun (i : {i : Fin n // i ∈ S}) _ => i.1)
          (fun i _ => i.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by
            change sgn (blockDisj (u i)) =
              sgn (blockDisj (if hi : i.1 ∈ S then u ⟨i.1, hi⟩ else y ⟨i.1, hi⟩))
            simp [i.2])
      rw [hprod_mu, hchi]; ring
    rw [hrew]
    have hy_sum : (∑ y : MultiBlock k' {i : Fin n // i ∉ S} (fun _ => Fin b),
        muProdProb k' (fun _ => Fin b) y) = 1 := by
      dsimp only [muProdProb]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => sum_muProb_eq_one k' (by simpa using hb)
    calc |∑ y, muProdProb k' (fun _ => Fin b) y * ∑ u,
            muProdProb k' (fun _ => Fin b) u * C.eval (eS.symm (u, y)) * prodBlockSgn u|
        ≤ ∑ y, |muProdProb k' (fun _ => Fin b) y * ∑ u,
            muProdProb k' (fun _ => Fin b) u * C.eval (eS.symm (u, y)) * prodBlockSgn u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, muProdProb k' (fun _ => Fin b) y * γ ^ S.card := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hnn : 0 ≤ muProdProb k' (fun _ => Fin b) y :=
            Finset.prod_nonneg fun _ _ => muProb_nonneg k' (Fin b) _
          rw [abs_mul, abs_of_nonneg hnn]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          let Cy : BlockCyl k' {i : Fin n // i ∈ S} (fun _ => Fin b) :=
            { coord := fun p u => C.coord p (eS.symm (u, y))
              indep := fun p u₁ u₂ h => C.indep p _ _ fun i q hq => by
                change (if hi : i ∈ S then u₁ ⟨i, hi⟩ else y ⟨i, hi⟩) q =
                  (if hi : i ∈ S then u₂ ⟨i, hi⟩ else y ⟨i, hi⟩) q
                split_ifs with hi
                · exact h ⟨i, hi⟩ q hq
                · rfl }
          have hmd := mu_parity_discrepancy k' (fun _ : {i : Fin n // i ∈ S} => by simpa using hb) Cy
          simpa [Cy, BlockCyl.eval, γ, Finset.prod_const, Fintype.card_coe, div_pow] using hmd
      _ = γ ^ S.card := by rw [← Finset.sum_mul, hy_sum, one_mul]
  have hfourier_eq : (∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
      ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * C.eval x * ψ (fun i => blockDisj (x i))) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => d < S.card),
        (((2 ^ n : ℕ) : ℝ) * fourierCoeff ψ S) *
          ∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
            muProdProb k' (fun _ => Fin b) x * C.eval x * walshChi S (fun i => blockDisj (x i)) := by
    have hpt : ∀ x : MultiBlock k' (Fin n) (fun _ => Fin b),
        ((2 ^ n : ℕ) : ℝ) * muProdProb k' (fun _ => Fin b) x * C.eval x * ψ (fun i => blockDisj (x i)) =
        ∑ S : Finset (Fin n), (((2 ^ n : ℕ) : ℝ) * fourierCoeff ψ S) *
          (muProdProb k' (fun _ => Fin b) x * C.eval x * walshChi S (fun i => blockDisj (x i))) := fun x => by
      rw [fourier_expansion ψ (fun i => blockDisj (x i)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hpt]; rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => d < S.card)]
    have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ d < S.card),
        ∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
          (((2 ^ n : ℕ) : ℝ) * fourierCoeff ψ S) *
            (muProdProb k' (fun _ => Fin b) x * C.eval x * walshChi S (fun i => blockDisj (x i)))) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hle : S.card ≤ d := Nat.le_of_not_lt (Finset.mem_filter.mp hS).2
      have hf0 : fourierCoeff ψ S = 0 := by
        dsimp only [fourierCoeff]
        rw [horth_sub S hle, mul_zero]
      simp [hf0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]
  rw [hfourier_eq]
  have hsum_bd : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
      (((2 ^ n : ℕ) : ℝ) * fourierCoeff ψ S) *
        ∑ x : MultiBlock k' (Fin n) (fun _ => Fin b),
          muProdProb k' (fun _ => Fin b) x * C.eval x * walshChi S (fun i => blockDisj (x i))| ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card), (1 / (4 * (n : ℝ))) ^ S.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ))]
    have hfc : ((2 ^ n : ℕ) : ℝ) * |fourierCoeff ψ S| ≤ 1 := by
      have h := abs_fourierCoeff_le_l1 ψ S
      rw [hl1] at h
      calc ((2 ^ n : ℕ) : ℝ) * |fourierCoeff ψ S| ≤ ((2 ^ n : ℕ) : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹ * 1) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 1 := by field_simp [show ((2 ^ n : ℕ) : ℝ) ≠ 0 by positivity]
    exact (mul_le_mul hfc (hS_disc S) (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact pow_le_pow_left₀ hγ_nn hγ_le _)
  refine hsum_bd.trans ?_
  have hgroup : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
      (1 / (4 * (n : ℝ))) ^ S.card) ≤
      ∑ j ∈ Finset.Icc (d + 1) n, ((n.choose j : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ j := by
    have hfib : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => d < S.card),
        (1 / (4 * (n : ℝ))) ^ S.card) =
        ∑ j ∈ Finset.Icc (d + 1) n,
          ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => d < S.card)).filter (fun S => S.card = j),
            (1 / (4 * (n : ℝ))) ^ S.card := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun S hS => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2,
        (Finset.card_le_univ S).trans (by simp)⟩) _
    rw [hfib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hcard : ((Finset.univ.filter (fun S : Finset (Fin n) => d < S.card)).filter
        (fun S => S.card = j)).card ≤ n.choose j := by
      calc _ ≤ (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card :=
            Finset.card_le_card fun S hS => Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
        _ = n.choose j := by simp
    have hrew : (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => d < S.card)).filter (fun S => S.card = j),
        (1 / (4 * (n : ℝ))) ^ S.card) =
        ((((Finset.univ.filter (fun S : Finset (Fin n) => d < S.card)).filter (fun S => S.card = j)).card : ℕ) : ℝ) *
          (1 / (4 * (n : ℝ))) ^ j := by
      rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine hgroup.trans ?_
  have hterm : ∀ j ∈ Finset.Icc (d + 1) n,
      ((n.choose j : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ j ≤ (1 / 4 : ℝ) ^ j := fun j _ => by
    have hch : n.choose j ≤ n ^ j := by
      have h1 := Nat.descFactorial_le_pow n j
      have h2 := Nat.descFactorial_eq_factorial_mul_choose n j
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans (h2.symm.le.trans h1)
    have hchR : ((n.choose j : ℕ) : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast hch
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc ((n.choose j : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ^ j
        ≤ (n : ℝ) ^ j * (1 / (4 * (n : ℝ))) ^ j := mul_le_mul_of_nonneg_right hchR (by positivity)
      _ = ((n : ℝ) * (1 / (4 * (n : ℝ)))) ^ j := (mul_pow _ _ _).symm
      _ = (1 / 4 : ℝ) ^ j := by congr 1; field_simp [hn_pos.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  by_cases hdn : n < d + 1
  · have hemp : Finset.Icc (d + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · have hsum_geom : (∑ j ∈ Finset.Icc (d + 1) n, (1 / 4 : ℝ) ^ j) ≤ 2 * (1 / 4 : ℝ) ^ (d + 1) := by
      have hshift : (∑ j ∈ Finset.Icc (d + 1) n, (1 / 4 : ℝ) ^ j) =
          (1 / 4 : ℝ) ^ (d + 1) * ∑ t ∈ Finset.range (n - d), (1 / 4 : ℝ) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - (d + 1)) (fun j hj => Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
          (fun t ht => ⟨t + (d + 1), Finset.mem_Icc.mpr (by
            have := Finset.mem_range.mp ht; omega), by omega⟩)
          (fun j hj => by
            have := Finset.mem_Icc.mp hj
            rw [← pow_add, show d + 1 + (j - (d + 1)) = j by omega])
      rw [hshift, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hgeo : ((1 / 4 : ℝ) ^ (n - d) - 1) / (1 / 4 - 1) ≤ 2 := by
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ (n - d) := by positivity
        have hrew : ((1 / 4 : ℝ) ^ (n - d) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (n - d)) := by ring
        rw [hrew]; linarith
      have hmul := mul_le_mul_of_nonneg_left hgeo (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (d + 1))
      linarith
    exact hsum_geom

/-- **Theorem 4.10 of Sherstov–Wu (Multiparty NOF Discrepancy of Monotone `AC⁰`):**
For every fixed depth `k ≥ 3` and party parameter `k' ≥ 0` (`k' + 2` parties), there exist
constants `c_k > 0`, `E_k ≥ 1`, `B_k ≥ 1` such that for every `n ≥ 2` and block width
`b ≥ 16 · n² · (2^{k'+1} - 1)²` (`0 < b`), composing the monotone depth-`k` `AC⁰` circuit `f_n`
of Theorem 4.9 with `(k'+2)`-party block disjointness yields a `(k'+2)`-party function admitting
a probability distribution `ν` whose correlation with every cylinder intersection is at most
`2 · (1 / 4)^D`, where `D = ⌊c_k · n^{(k-1)/(k+1)} / (1 + log n)^{sw19PolylogExp k}⌋`. -/
theorem sw19_theorem_4_10_nof_ac0_discrepancy (k k' : ℕ) (hk : 3 ≤ k) :
    ∃ (c_k : ℝ) (E_k B_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧ 1 ≤ B_k ∧
      ∀ (n b : ℕ), 2 ≤ n → 0 < b → 16 * n ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 ≤ b →
        ∃ (C : AC0Circuit) (L_C : LayeredCircuit),
          C = L_C.toAC0Circuit ∧ C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          (∀ g ∈ C.gates, ∀ i : ℕ, g ≠ AC0GateOp.neg i) ∧
          C.depth ≤ k ∧ C.gates.length ≤ (n + 2) ^ E_k ∧
          L_C.bottomFanIn ≤ B_k * (Nat.log 2 n + 1) ∧
          let f_n : (Fin n → Bool) → Bool := fun z => C.eval (List.ofFn z)
          let D := Nat.floor (c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
            (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k))
          ∃ ν : PNP.SherstovDirectionalDerivNOFDisjCore.MultiBlock k' (Fin n) (fun _ => Fin b) → ℝ,
            (∀ x, 0 ≤ ν x) ∧
            (∑ x, ν x) = 1 ∧
            ∀ C_cyl : PNP.SherstovDirectionalDerivNOFDisjCore.BlockCyl k' (Fin n) (fun _ => Fin b),
              |∑ x, ν x * C_cyl.eval x *
                sgn (f_n (fun i => PNP.SherstovDirectionalDerivNOFDisjCore.blockDisj (x i)))| ≤
                2 * (1 / 4 : ℝ) ^ D := by
  obtain ⟨c_k, E_k, B_k, hck0, hEk1, hBk1, hfam⟩ := sw19_theorem_4_9_ac0_threshold_deg k (by omega)
  refine ⟨c_k, E_k, B_k, hck0, hEk1, hBk1, fun n b hn hb hb_big => ?_⟩
  obtain ⟨C, L_C, hC_eq, hvar, hwf, hnomod, hmon, hdep, hsz, hbf, hdeg⟩ := hfam n hn
  refine ⟨C, L_C, hC_eq, hvar, hwf, hnomod, hmon, hdep, hsz, hbf (by omega), ?_⟩
  intro f_n D
  by_cases hD0 : D = 0
  · let ν : PNP.SherstovDirectionalDerivNOFDisjCore.MultiBlock k' (Fin n) (fun _ => Fin b) → ℝ :=
      fun x => PNP.SherstovDirectionalDerivNOFDisjCore.muProdProb k' (fun _ => Fin b) x
    have hnn : ∀ x, 0 ≤ ν x := fun x =>
      Finset.prod_nonneg fun _ _ => PNP.SherstovDirectionalDerivNOFDisjCore.muProb_nonneg k' (Fin b) _
    have hsum : (∑ x, ν x) = 1 := by
      dsimp only [ν, PNP.SherstovDirectionalDerivNOFDisjCore.muProdProb]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ =>
        PNP.SherstovDirectionalDerivNOFDisjCore.sum_muProb_eq_one k' (by simpa using hb)
    refine ⟨ν, hnn, hsum, fun C_cyl => ?_⟩
    rw [hD0, pow_zero, mul_one]
    have hle1 : |∑ x, ν x * C_cyl.eval x *
        sgn (f_n (fun i => PNP.SherstovDirectionalDerivNOFDisjCore.blockDisj (x i)))| ≤ 1 := by
      calc |∑ x, ν x * C_cyl.eval x *
              sgn (f_n (fun i => PNP.SherstovDirectionalDerivNOFDisjCore.blockDisj (x i)))|
          ≤ ∑ x, |ν x * C_cyl.eval x *
              sgn (f_n (fun i => PNP.SherstovDirectionalDerivNOFDisjCore.blockDisj (x i)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, ν x := Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_mul, abs_of_nonneg (hnn x), abs_sgn_eq_one, mul_one]
            have hc : |C_cyl.eval x| ≤ 1 := by
              dsimp only [PNP.SherstovDirectionalDerivNOFDisjCore.BlockCyl.eval]
              rw [Finset.abs_prod]
              calc (∏ p, |if C_cyl.coord p x = true then (1 : ℝ) else 0|)
                  ≤ ∏ _p : Fin (k' + 2), (1 : ℝ) :=
                    prod_le_prod_nn Finset.univ _ _ (fun _ _ => abs_nonneg _) fun p _ => by
                      cases C_cyl.coord p x <;> norm_num
                _ = 1 := by simp
            exact mul_le_of_le_one_right (hnn x) hc
        _ = 1 := hsum
    linarith
  · let d := D - 1
    have hd1 : d + 1 = D := by omega
    have hD_le : ((d + 1 : ℕ) : ℝ) ≤ c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
        (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k) := by
      rw [hd1]; refine Nat.floor_le ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
      positivity
    obtain ⟨ν, hnn, hsum, hdisc⟩ :=
      sw19_nof_discrepancy_of_thresholdDeg (by omega : 1 ≤ n) hb hb_big f_n (hdeg d hD_le)
    refine ⟨ν, hnn, hsum, fun C_cyl => ?_⟩
    rw [← hd1]; exact hdisc C_cyl

end PNP.SW19LocalSmoothnessAndSignRankCore
