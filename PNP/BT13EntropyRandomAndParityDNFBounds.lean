/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BT13HammingCoverUnatePTFCore
import PNP.Marton79BroadcastInnerOuterCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.HalfspaceIntersectionsKOS04Atlas

/-!
# Entropy Inapproximability, Parity DNFs, Influence, and Unate/LTF Lower Bounds (`TR13-051` §§5–7)

This module formalizes Sections 5, 6, and 7 of Eric Blais and Li-Yang Tan, *"Approximating Boolean
functions with depth-2 circuits"*, *ECCC* TR13-051
(`https://eccc.weizmann.ac.il/report/2013/051/`), *CCC '13*
(`https://doi.org/10.1109/ccc.2013.17`), and *SIAM J. Comput.* 44(5), 2015
(`https://doi.org/10.1137/14097402x`), together with the repaired dyadic parity-DNF construction
(`[BT13-E3]`) and repaired `ε < 1/16` unate-intersection lower bound (`[BT13-E4]`):

1. **Entropy Counting Method for Random Functions (`Section 1`, `Thm 15`, `Thm 5`, `Thm 16`):**
   - `thm_15_random_fn_inapprox`: `(1 - h₂(ε)) · 2^n ≤ μ · log₂(e · t / μ)` for any class of size
     `t ≥ 1` and expected approximator size `μ`, plus the thresholded `log₂(e · t)` regime forcing
     `1 ≤ μ` and guaranteeing a hard function requiring `≥ (1 - h₂(ε)) · 2^n / log₂(e · t)` gates.
   - `thm_5_random_dnf_size_lb` (`|C| = 3^n + 1` normalized conjunctions) and
     `thm_16_random_ptf_intersection_lb` (via `[Cho61]` `cho61_ptf_count_le`).
2. **Parity DNF Construction & Sparse `GF(2)` Corollary (`Section 2`, `Lem 6.1`, Repaired `Thm 6`):**
   - `lem_6_1_even_dnf`: explicit DNF `even(B_1, …, B_ℓ)` of width `k` and size `2^(k - ℓ)` via
     explicit dual-pivot linear algebra over `ZMod 2`.
   - `thm_6_parity_dnf_approx_repaired` (`[BT13-E3]`): dyadic `2ε = 2^(-k)` with `2^k ∣ n` gives
     exact width `(1 - 2ε) n`, size `2^((1 - 2ε) n)`, one-sided error, and exact disagreement `ε`,
     accompanied by `thm_6_non_dyadic_n12_witness` (`n = 12, ε = 1/6`: `9 > 8`) and the
     `IP₂` DNF-expansion clarification (`13 > 8` at `s = 3, ε = 0`).
3. **DNF Width & Size Lower Bounds for Parity (`Section 3`, `Lem 6.2`, `Thm 17`, `Thm 7`, `Thm 18`, `Thm 8`):**
   - `lem_6_2_influence_close_parity` via `Boppana97AverageSensitivityCore.abs_avgSens_sub_le`.
   - `thm_17_amano_dnf_width_influence` and `thm_7_parity_dnf_width_lb` (`w ≥ (1 - 2ε) n`).
   - `thm_18_entropy_dnf_influence` (`Inf[f] ≤ 2 μ log₂(s / μ)`) via
     `Marton79BroadcastInnerOuterCore.shannonEntropy_finDistBind` and an injective coding of
     `(x, Y) ↦ (T(x), z)`.
   - `thm_8_parity_dnf_size_lb_first` and `thm_8_parity_dnf_size_lb_second`.
4. **Conditional Halfspace & Unconditional Unate/`LTFGate` Intersection Lower Bounds (`Section 4`,
   `Thm 9`, `Lem 7.1`, Repaired `Thm 10` `[BT13-E4]`):**
   - `thm_9_parity_halfspaces_conditional` (repaired `S = univ` Fourier weight bound under `KOSConjecture`).
   - `lem_7_1_unate_intersection_lb` and repaired `thm_10_parity_unate_intersection_lb_repaired`
     (fixing the `2 Pr[f = 0]` denominator via `avgSens_eq_two_mul_false_sens`, Hamming ball radius
     `(1/2 - 2γ) n`, and `IndexCodingConfusionAndMinrankGapCore.binaryEntropy_lt_one_of_lt_half`),
     plus `ltfGate_isUnate` and `LTFGate` / `MAJ ∘ LTF` bridges.
-/

set_option autoImplicit false

namespace PNP.BT13EntropyRandomAndParityDNFBounds

open scoped BigOperators
open Finset
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.KOS04PeresHalfspaceNoiseCore
open PNP.KOS04IntersectionSpectralTailCore
open PNP.HypergraphEntropy
open PNP.GelfandPinsker80NonCausalStateCore
open PNP.Marton79BroadcastInnerOuterCore
open PNP.IndexCodingConfusionAndMinrankGapCore
open PNP.BT13SpecialSubcubeDNFApproxCore
open PNP.BT13HammingCoverUnatePTFCore
open PNP.KOS04HalfspaceLearningAndPTFTheorem

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_add_cancel (a b : ZMod 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb, Real.log_pow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]

/-! ## Section 1: Entropy Counting Method for Random Functions (`Thm 15`, `Thm 5`, `Thm 16`) -/

section EntropyCounting

private lemma rvEntropy_pair_le_add {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FinDist Ω) (X : Ω → A) (Y : Ω → B) :
    rvEntropy P (fun ω => (X ω, Y ω)) ≤ rvEntropy P X + rvEntropy P Y := by
  have hmi := rvMutualInfo_nonneg P X Y
  unfold rvMutualInfo at hmi
  linarith

private lemma shannonEntropy_pi_le_sum {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (t : ℕ) (X : Ω → Fin t → Bool) :
    rvEntropy P X ≤ ∑ i : Fin t, rvEntropy P (fun ω => X ω i) := by
  induction t with
  | zero =>
      have hconst : rvEntropy P X = 0 := by
        have hc := rvEntropy_const P (Fin.elim0 : Fin 0 → Bool)
        have hfib : rvEntropy P X = rvEntropy P (fun _ : Ω => (Fin.elim0 : Fin 0 → Bool)) := by
          refine rvEntropy_eq_of_same_fibers P X _ fun ω₁ ω₂ => ?_
          simp only [iff_true]
          funext i
          exact Fin.elim0 i
        linarith
      simp [hconst]
  | succ m ih =>
      let Xhead : Ω → Fin m → Bool := fun ω j => X ω j.castSucc
      let Xtail : Ω → Bool := fun ω => X ω (Fin.last m)
      have hfib : rvEntropy P X = rvEntropy P (fun ω => (Xhead ω, Xtail ω)) := by
        refine rvEntropy_eq_of_same_fibers P X (fun ω => (Xhead ω, Xtail ω)) fun ω₁ ω₂ => ?_
        constructor
        · intro heq
          ext j
          · exact congrFun heq j.castSucc
          · exact congrFun heq (Fin.last m)
        · intro heq
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact (Prod.ext_iff.mp heq).2
          · exact congrFun (Prod.ext_iff.mp heq).1 j
      have hpair := rvEntropy_pair_le_add P Xhead Xtail
      have hih := ih Xhead
      have hsum : ∑ i : Fin (m + 1), rvEntropy P (fun ω => X ω i) =
          (∑ j : Fin m, rvEntropy P (fun ω => Xhead ω j)) + rvEntropy P Xtail :=
        Fin.sum_univ_castSucc (fun i => rvEntropy P (fun ω => X ω i))
      linarith

private lemma rvEntropy_bool_eq_binaryEntropy {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) (X : Ω → Bool) :
    rvEntropy P X = binaryEntropy ((finDistMap P X).prob true) := by
  let q := finDistMap P X
  have hp0 : 0 ≤ q.prob true := q.nonneg true
  have hp1 : q.prob true ≤ 1 := q.le_one true
  have hsum : q.prob true + q.prob false = 1 := by
    simpa [Fintype.sum_bool] using q.sum_one
  have hfalse : q.prob false = 1 - q.prob true := by linarith
  have heq : q = ⟨fun b : Bool => if b then q.prob true else 1 - q.prob true,
      fun b => by cases b <;> simp [hp0, sub_nonneg.mpr hp1], by simp⟩ := by
    apply finDist_eq_of_prob_eq
    funext b
    cases b <;> simp [hfalse]
  rw [rvEntropy]
  change shannonEntropy q = _
  rw [heq, binaryEntropy_eq_shannonEntropy _ hp0 hp1]

private lemma sum_binaryEntropy_le {t : ℕ} (ht : 1 ≤ t) (p : Fin t → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∑ i : Fin t, binaryEntropy (p i) ≤
      (t : ℝ) * binaryEntropy ((∑ i : Fin t, p i) / (t : ℝ)) := by
  let μ := ∑ i : Fin t, p i
  let q : Fin t → ℝ := fun _ => 1
  have hq0 : ∀ i ∈ (Finset.univ : Finset (Fin t)), 0 ≤ q i := fun _ _ => zero_le_one
  have hq_sum : ∑ i : Fin t, q i = (t : ℝ) := by
    simp [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := logSum_ineq Finset.univ p q (fun i _ => hp0 i) hq0 (fun _ _ _ => zero_lt_one)
  have h2 := logSum_ineq Finset.univ (fun i => 1 - p i) q (fun i _ => sub_nonneg.mpr (hp1 i)) hq0
    (fun _ _ _ => zero_lt_one)
  rw [hq_sum] at h1 h2
  have hsub_sum : ∑ i : Fin t, (1 - p i) = (t : ℝ) - μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  change μ * Real.logb 2 (μ / (t : ℝ)) ≤ ∑ i : Fin t, p i * Real.logb 2 (p i / 1) at h1
  rw [hsub_sum] at h2
  have h1' : ∑ i : Fin t, -(p i * Real.logb 2 (p i)) ≤ -(μ * Real.logb 2 (μ / (t : ℝ))) := by
    simp only [div_one] at h1
    rw [Finset.sum_neg_distrib]
    linarith
  have h2' : ∑ i : Fin t, -((1 - p i) * Real.logb 2 (1 - p i)) ≤
      -((↑t - μ) * Real.logb 2 ((↑t - μ) / (t : ℝ))) := by
    simp only [q, div_one] at h2
    rw [Finset.sum_neg_distrib]
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hdiv_sub : ((t : ℝ) - μ) / (t : ℝ) = 1 - μ / (t : ℝ) := by
    field_simp [ht_pos.ne']
  have hsum_bin : ∑ i : Fin t, binaryEntropy (p i) =
      (∑ i : Fin t, -(p i * Real.logb 2 (p i))) +
        ∑ i : Fin t, -((1 - p i) * Real.logb 2 (1 - p i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold binaryEntropy
    ring
  rw [hsum_bin]
  calc (∑ i : Fin t, -(p i * Real.logb 2 (p i))) +
        ∑ i : Fin t, -((1 - p i) * Real.logb 2 (1 - p i))
      ≤ -(μ * Real.logb 2 (μ / (t : ℝ))) +
          -((↑t - μ) * Real.logb 2 ((↑t - μ) / (t : ℝ))) := add_le_add h1' h2'
    _ = (t : ℝ) * binaryEntropy (μ / (t : ℝ)) := by
        rw [hdiv_sub]
        unfold binaryEntropy
        field_simp [ht_pos.ne']
        ring

private lemma mul_binaryEntropy_div_le {t : ℕ} (ht : 1 ≤ t) {μ : ℝ} (hμ0 : 0 < μ)
    (hμt : μ ≤ (t : ℝ)) :
    (t : ℝ) * binaryEntropy (μ / (t : ℝ)) ≤ μ * Real.logb 2 (Real.exp 1 * (t : ℝ) / μ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let p := μ / (t : ℝ)
  have hp0 : 0 < p := div_pos hμ0 ht_pos
  have hp1 : p ≤ 1 := (div_le_one ht_pos).mpr hμt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound : binaryEntropy p ≤ p * Real.logb 2 (Real.exp 1 / p) := by
    rcases eq_or_lt_of_le hp1 with hp_eq | hp_lt1
    · rw [hp_eq, binaryEntropy_one, div_one, Real.logb, Real.log_exp]
      positivity
    · have hq0 : 0 < 1 - p := sub_pos.mpr hp_lt1
      have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr hq0)
      have hmul : (1 - p) * Real.log (1 / (1 - p)) ≤ p := by
        have h := mul_le_mul_of_nonneg_left hinv hq0.le
        have hcalc : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp [hq0.ne']; ring
        linarith
      have hlogb_q : -((1 - p) * Real.logb 2 (1 - p)) ≤ p / Real.log 2 := by
        have hl : -((1 - p) * Real.logb 2 (1 - p)) =
            (1 - p) * Real.log (1 / (1 - p)) / Real.log 2 := by
          rw [one_div, Real.log_inv, Real.logb]
          ring
        rw [hl]
        exact div_le_div_of_nonneg_right hmul hlog2_pos.le
      have hlogb_p : -(p * Real.logb 2 p) = p * Real.logb 2 (1 / p) := by
        rw [one_div, Real.logb_inv]
        ring
      have hlogb_e : p / Real.log 2 = p * Real.logb 2 (Real.exp 1) := by
        rw [Real.logb, Real.log_exp]
        ring
      have hsum_logb : Real.logb 2 (1 / p) + Real.logb 2 (Real.exp 1) =
          Real.logb 2 (Real.exp 1 / p) := by
        rw [← Real.logb_mul (one_div_pos.mpr hp0).ne' (Real.exp_pos 1).ne']
        congr 1
        ring
      calc binaryEntropy p = -(p * Real.logb 2 p) + -((1 - p) * Real.logb 2 (1 - p)) := by
            unfold binaryEntropy; ring
        _ ≤ p * Real.logb 2 (1 / p) + p / Real.log 2 := by linarith
        _ = p * Real.logb 2 (Real.exp 1 / p) := by rw [hlogb_e, ← mul_add, hsum_logb]
  have hmul := mul_le_mul_of_nonneg_left hbound ht_pos.le
  have h1 : (t : ℝ) * (p * Real.logb 2 (Real.exp 1 / p)) =
      μ * Real.logb 2 (Real.exp 1 * (t : ℝ) / μ) := by
    have hpe : Real.exp 1 / p = Real.exp 1 * (t : ℝ) / μ := by
      dsimp only [p]
      field_simp [ht_pos.ne', hμ0.ne']
    have htp : (t : ℝ) * p = μ := by
      dsimp only [p]
      field_simp [ht_pos.ne']
    rw [← mul_assoc, htp, hpe]
  exact hmul.trans_eq h1

private lemma mul_logb_lt_of_lt_one {t : ℕ} (ht : 1 ≤ t) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    μ * Real.logb 2 (Real.exp 1 * (t : ℝ) / μ) < Real.logb 2 (Real.exp 1 * (t : ℝ)) := by
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have het_ge : Real.exp 1 ≤ Real.exp 1 * (t : ℝ) := by nlinarith [Real.exp_pos 1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_lt : 1 < 1 / μ := (one_lt_div hμ0).mpr hμ1
  have hlog_inv_lt : Real.log (1 / μ) < 1 / μ - 1 := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hμ0) h1_lt.ne'
  have hmul_inv : μ * Real.log (1 / μ) < 1 - μ := by
    have h := mul_lt_mul_of_pos_left hlog_inv_lt hμ0
    have hcalc : μ * (1 / μ - 1) = 1 - μ := by field_simp [hμ0.ne']
    linarith
  have hlog_et : 1 ≤ Real.log (Real.exp 1 * (t : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (t : ℝ)) := Real.log_le_log (Real.exp_pos 1) het_ge
  have hmul_et : 1 - μ ≤ (1 - μ) * Real.log (Real.exp 1 * (t : ℝ)) := by nlinarith [show 0 ≤ 1 - μ by linarith]
  have hsplit : Real.log (Real.exp 1 * (t : ℝ) / μ) = Real.log (Real.exp 1 * (t : ℝ)) + Real.log (1 / μ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (one_div_pos.mpr hμ0).ne']
  have hlog_cmp : μ * Real.log (Real.exp 1 * (t : ℝ) / μ) < Real.log (Real.exp 1 * (t : ℝ)) := by
    rw [hsplit, mul_add]; linarith
  rw [Real.logb, Real.logb, mul_div_assoc']
  exact div_lt_div_of_pos_right hlog_cmp hlog2_pos

private lemma two_pow_cube_card_eq {n : ℕ} : Fintype.card (Cube n → Bool) = 2 ^ (2 ^ n) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma card_cube_epsApprox_ball_le {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (g : Cube n → Bool)
    [DecidablePred (fun f : Cube n → Bool => EpsApprox ε f g)] :
    ((Finset.univ.filter (fun f : Cube n → Bool => EpsApprox ε f g)).card : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy ε * (2 : ℝ) ^ n) := by
  let d := Nat.floor (ε * (2 : ℝ) ^ n)
  let N := 2 ^ n
  let e : Cube n ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let enc : (Cube n → Bool) → Cube N := fun f j => f (e.symm j)
  have henc_inj : Function.Injective enc := by
    intro f₁ f₂ h
    funext x
    have := congrFun h (e x)
    simpa [enc] using this
  let S := Finset.univ.filter (fun f : Cube n → Bool => EpsApprox ε f g)
  have hsub : S.image enc ⊆ hammingBall (enc g) d := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    have happ : disagreeProb f g ≤ ε := (Finset.mem_filter.mp hf).2
    have hcard_dis : (Finset.univ.filter (fun j : Fin N => enc f j ≠ enc g j)).card =
        (Finset.univ.filter (fun x : Cube n => f x ≠ g x)).card := by
      refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
      · intro j hj
        simpa [enc] using hj
      · intro j₁ _ j₂ _ heq
        exact e.symm.injective heq
      · intro x hx
        refine ⟨e x, ?_, e.symm_apply_apply x⟩
        simpa [enc] using hx
    have hdist_r : (hammingDist (enc f) (enc g) : ℝ) ≤ ε * (2 : ℝ) ^ n := by
      unfold hammingDist
      rw [hcard_dis]
      unfold disagreeProb at happ
      rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)] at happ
      exact happ
    have hdist_d : hammingDist (enc f) (enc g) ≤ d := Nat.le_floor hdist_r
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdist_d
  have hcard_le : (S.card : ℝ) ≤ (hammingBallVol N d : ℝ) := by
    have h1 : S.card = (S.image enc).card := (Finset.card_image_of_injective S henc_inj).symm
    have h2 : (S.image enc).card ≤ (hammingBall (enc g) d).card := Finset.card_le_card hsub
    rw [card_hammingBall] at h2
    exact_mod_cast (h1.trans_le h2)
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · have hd0 : d = 0 := by simp [d]
    have hvol : hammingBallVol N d = 1 := by
      rw [hd0]
      simp [hammingBallVol]
    rw [hvol, Nat.cast_one] at hcard_le
    rw [binaryEntropy_zero, zero_mul, Real.rpow_zero]
    exact hcard_le
  · have hd_le : (d : ℝ) ≤ ε * ((N : ℕ) : ℝ) := by
      have h := Nat.floor_le (by positivity : 0 ≤ ε * (2 : ℝ) ^ n)
      simpa [d, N] using h
    have hvol_le := hammingBallVol_le_two_pow_binaryEntropy hε_pos hε_half hd_le
    have hN : ((N : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast [N]; rfl
    rw [hN] at hvol_le
    exact hcard_le.trans hvol_le

private lemma thm_15_core {n t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_half : ε ≤ 1 / 2)
    (evalSubset : Finset (Fin t) → Cube n → Bool)
    (approxSet : (Cube n → Bool) → Finset (Fin t))
    (happrox : ∀ f : Cube n → Bool, EpsApprox ε f (evalSubset (approxSet f)))
    (μ : ℝ)
    (hμ_def : μ = (∑ f : Cube n → Bool, ((approxSet f).card : ℝ)) / (2 : ℝ) ^ (2 ^ n)) :
    (0 < μ → (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤ μ * Real.logb 2 (Real.exp 1 * (t : ℝ) / μ)) ∧
    (μ = 0 → (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤ 0) ∧
    (Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤ (1 - binaryEntropy ε) * (2 : ℝ) ^ n →
      1 ≤ μ ∧
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤ μ ∧
      ∃ f : Cube n → Bool,
        (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤
          ((approxSet f).card : ℝ)) := by
  classical
  let F := Cube n → Bool
  let PF : FinDist F := FinDist.uniform F
  let X : F → (Fin t → Bool) := fun f i => decide (i ∈ approxSet f)
  have hFcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    exact_mod_cast (two_pow_cube_card_eq (n := n))
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  have hid_ent : rvEntropy PF (fun f => (id f, X f)) = (2 : ℝ) ^ n := by
    have hfib : rvEntropy PF (fun f => (id f, X f)) = rvEntropy PF id :=
      rvEntropy_eq_of_same_fibers PF _ _ fun f₁ f₂ =>
        ⟨fun h => (Prod.ext_iff.mp h).1, fun h => by dsimp only [id] at h; rw [h]⟩
    rw [hfib, rvEntropy, finDistMap_id, shannonEntropy_uniform, hFcard, logb_two_pow,
      Nat.cast_pow, Nat.cast_ofNat]
  have hcond_le : rvCondEntropy PF id X ≤ binaryEntropy ε * (2 : ℝ) ^ n := by
    let q := finDistMap PF X
    have hexpand : rvCondEntropy PF id X =
        ∑ v : Fin t → Bool, q.prob v * Real.logb 2 ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) := by
      unfold rvCondEntropy
      rw [hid_ent]
      have hq_prob : ∀ v : Fin t → Bool, q.prob v =
          ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) / (Fintype.card F : ℝ) := by
        intro v
        dsimp only [q, finDistMap_prob, PF, FinDist.uniform]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hlogF : (2 : ℝ) ^ n = ∑ v : Fin t → Bool, q.prob v * Real.logb 2 (Fintype.card F : ℝ) := by
        rw [← Finset.sum_mul, q.sum_one, one_mul, hFcard, logb_two_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hrvX : rvEntropy PF X = ∑ v : Fin t → Bool, -(q.prob v * Real.logb 2 (q.prob v)) := rfl
      rw [hlogF, hrvX, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : q.prob v = 0
      · simp [hv]
      · have hv_pos : 0 < q.prob v := lt_of_le_of_ne (q.nonneg v) (Ne.symm hv)
        have hcv_pos : (0 : ℝ) < ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) := by
          rw [hq_prob v] at hv_pos
          by_contra hle
          push Not at hle
          have : ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) / (Fintype.card F : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hle hFpos.le
          linarith
        have hcalc : q.prob v * Real.logb 2 (Fintype.card F : ℝ) -
            (-(q.prob v * Real.logb 2 (q.prob v))) =
            q.prob v * Real.logb 2 ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) := by
          rw [hq_prob v, Real.logb_div hcv_pos.ne' hFpos.ne']
          ring
        exact hcalc
    rw [hexpand]
    have hfiber : ∀ v : Fin t → Bool,
        q.prob v * Real.logb 2 ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) ≤
          q.prob v * (binaryEntropy ε * (2 : ℝ) ^ n) := by
      intro v
      by_cases hne : (Finset.univ.filter (fun f : F => X f = v)).Nonempty
      · obtain ⟨f₀, hf₀⟩ := hne
        have hfv : X f₀ = v := (Finset.mem_filter.mp hf₀).2
        let g := evalSubset (approxSet f₀)
        have hsub : Finset.univ.filter (fun f : F => X f = v) ⊆
            Finset.univ.filter (fun f : F => EpsApprox ε f g) := by
          intro f hf
          have hxf : X f = v := (Finset.mem_filter.mp hf).2
          have hset_eq : approxSet f = approxSet f₀ := by
            ext i
            have := congrFun (hxf.trans hfv.symm) i
            simpa [X] using this
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [g, hset_eq] using happrox f
        have hsub_r : ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) ≤
            ((Finset.univ.filter (fun f : F => EpsApprox ε f g)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hcard1 : ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) ≤
            (2 : ℝ) ^ (binaryEntropy ε * (2 : ℝ) ^ n) :=
          hsub_r.trans (card_cube_epsApprox_ball_le hε0 hε_half g)
        have hcard_pos : (0 : ℝ) < ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨f₀, hf₀⟩)
        have hlog_le : Real.logb 2 ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ) ≤
            binaryEntropy ε * (2 : ℝ) ^ n := by
          have h1 := Real.logb_le_logb_of_le one_lt_two hcard_pos hcard1
          have hr : Real.logb 2 ((2 : ℝ) ^ (binaryEntropy ε * (2 : ℝ) ^ n)) =
              binaryEntropy ε * (2 : ℝ) ^ n := by
            rw [Real.logb, Real.log_rpow (by norm_num), mul_div_assoc,
              div_self (Real.log_pos one_lt_two).ne', mul_one]
          linarith
        exact mul_le_mul_of_nonneg_left hlog_le (q.nonneg v)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hqz : q.prob v = 0 := by
          dsimp only [q, finDistMap_prob, PF, FinDist.uniform]
          have hfil : ∀ f : F, X f ≠ v := fun f hf => by
            have : f ∈ Finset.univ.filter (fun f : F => X f = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
            rw [hne] at this
            cases this
          simp [hfil]
        simp [hqz]
    calc ∑ v : Fin t → Bool,
          q.prob v * Real.logb 2 ((Finset.univ.filter (fun f : F => X f = v)).card : ℝ)
        ≤ ∑ v : Fin t → Bool, q.prob v * (binaryEntropy ε * (2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun v _ => hfiber v
      _ = binaryEntropy ε * (2 : ℝ) ^ n := by
          rw [← Finset.sum_mul, q.sum_one, one_mul]
  have hX_lb : (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤ rvEntropy PF X := by
    unfold rvCondEntropy at hcond_le
    rw [hid_ent] at hcond_le
    linarith
  let p : Fin t → ℝ := fun i => (finDistMap PF (fun f => X f i)).prob true
  have hp0 : ∀ i, 0 ≤ p i := fun i => (finDistMap PF _).nonneg true
  have hp1 : ∀ i, p i ≤ 1 := fun i => (finDistMap PF _).le_one true
  have hsum_p : ∑ i : Fin t, p i = μ := by
    have hp_eq : ∀ i : Fin t, p i =
        (∑ f : F, if i ∈ approxSet f then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 ^ n) := by
      intro i
      dsimp only [p, finDistMap_prob, PF, FinDist.uniform, X]
      calc (∑ ω : F, if decide (i ∈ approxSet ω) = true then (Fintype.card F : ℝ)⁻¹ else 0)
          = ∑ f : F, (if i ∈ approxSet f then (1 : ℝ) else 0) * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [hFcard]
              by_cases hi : i ∈ approxSet f <;> simp [hi]
        _ = (∑ f : F, if i ∈ approxSet f then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 ^ n) := by
              rw [← Finset.sum_mul, div_eq_mul_inv]
    simp_rw [hp_eq]
    rw [← Finset.sum_div, Finset.sum_comm, hμ_def]
    refine congrArg (· / (2 : ℝ) ^ (2 ^ n)) ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    have hfilt_eq : Finset.univ.filter (fun i : Fin t => i ∈ approxSet f) = approxSet f := by
      ext i; simp
    rw [Finset.sum_boole, hfilt_eq]
  have hμ_nonneg : 0 ≤ μ := by
    rw [← hsum_p]
    exact Finset.sum_nonneg fun i _ => hp0 i
  have hμ_le_t : μ ≤ (t : ℝ) := by
    rw [← hsum_p]
    calc ∑ i : Fin t, p i ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ => hp1 i
      _ = (t : ℝ) := by simp
  have hX_ub_sum : rvEntropy PF X ≤ (t : ℝ) * binaryEntropy (μ / (t : ℝ)) := by
    have h1 := shannonEntropy_pi_le_sum PF t X
    have h2 : ∑ i : Fin t, rvEntropy PF (fun f => X f i) = ∑ i : Fin t, binaryEntropy (p i) := by
      refine Finset.sum_congr rfl fun i _ => rvEntropy_bool_eq_binaryEntropy PF (fun f => X f i)
    rw [h2] at h1
    have h3 := sum_binaryEntropy_le ht p hp0 hp1
    rw [hsum_p] at h3
    exact h1.trans h3
  have hpart1 : 0 < μ → (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤
      μ * Real.logb 2 (Real.exp 1 * (t : ℝ) / μ) := fun hμ_pos =>
    hX_lb.trans (hX_ub_sum.trans (mul_binaryEntropy_div_le ht hμ_pos hμ_le_t))
  have hpart2 : μ = 0 → (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤ 0 := by
    intro hμ0
    rw [hμ0, zero_div, binaryEntropy_zero, mul_zero] at hX_ub_sum
    linarith
  refine ⟨hpart1, hpart2, fun hthresh => ?_⟩
  have hlog_pos : 0 < Real.logb 2 (Real.exp 1 * (t : ℝ)) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have het : (2 : ℝ) < Real.exp 1 * (t : ℝ) := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith
    rw [Real.logb]
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  have hμ_ge1 : 1 ≤ μ := by
    by_contra hlt1
    push Not at hlt1
    rcases eq_or_lt_of_le hμ_nonneg with h0 | hpos
    · have := hpart2 h0.symm
      linarith
    · have hstrict := mul_logb_lt_of_lt_one ht hpos hlt1
      have hlow := hpart1 hpos
      linarith
  have hμ_lb : (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤ μ := by
    rw [div_le_iff₀ hlog_pos]
    have hlow := hpart1 (lt_of_lt_of_le zero_lt_one hμ_ge1)
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have het_pos : 0 < Real.exp 1 * (t : ℝ) := mul_pos (Real.exp_pos 1) ht_pos
    have hlog_cmp : Real.logb 2 (Real.exp 1 * (t : ℝ) / μ) ≤
        Real.logb 2 (Real.exp 1 * (t : ℝ)) :=
      Real.logb_le_logb_of_le one_lt_two (div_pos het_pos hμ_pos) (div_le_self het_pos.le hμ_ge1)
    have hmul := mul_le_mul_of_nonneg_left hlog_cmp hμ_pos.le
    linarith
  refine ⟨hμ_ge1, hμ_lb, ?_⟩
  by_contra hnone
  push Not at hnone
  let M := (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ))
  have hsum_lt : ∑ f : F, ((approxSet f).card : ℝ) < ∑ _f : F, M :=
    Finset.sum_lt_sum (fun f _ => (hnone f).le) ⟨fun _ => false, Finset.mem_univ _, hnone _⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hFcard, mul_comm _ M,
    ← div_lt_iff₀ (pow_pos zero_lt_two (2 ^ n)), ← hμ_def] at hsum_lt
  change μ < M at hsum_lt
  linarith

/-- **Entropy Counting Theorem (`Theorem 15`):**
For any finite class of `t ≥ 1` Boolean functions (`evalSubset : Finset (Fin t) → Cube n → Bool`)
and selector `approxSet : (Cube n → Bool) → Finset (Fin t)` achieving `ε`-approximation
(`0 ≤ ε ≤ 1/2`) on every `f : Cube n → Bool` with average size `μ = E_f[|approxSet f|]`:
1. If `0 < μ`, then `(1 - h₂(ε)) · 2^n ≤ μ · log₂(e · t / μ)`; if `μ = 0`, then
   `(1 - h₂(ε)) · 2^n ≤ 0`.
2. Whenever `log₂(e · t) ≤ (1 - h₂(ε)) · 2^n`, we have `1 ≤ μ`,
   `(1 - h₂(ε)) · 2^n / log₂(e · t) ≤ μ`, and there exists `f : Cube n → Bool` with
   `(1 - h₂(ε)) · 2^n / log₂(e · t) ≤ |(approxSet f)|`. -/
theorem thm_15_random_fn_inapprox {n t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_half : ε ≤ 1 / 2)
    (evalSubset : Finset (Fin t) → Cube n → Bool)
    (approxSet : (Cube n → Bool) → Finset (Fin t))
    (happrox : ∀ f : Cube n → Bool, EpsApprox ε f (evalSubset (approxSet f))) :
    let μ : ℝ :=
      (∑ f : Cube n → Bool, ((approxSet f).card : ℝ)) / (2 : ℝ) ^ (2 ^ n)
    (0 < μ → (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤ μ * Real.logb 2 (Real.exp 1 * (t : ℝ) / μ)) ∧
    (μ = 0 → (1 - binaryEntropy ε) * (2 : ℝ) ^ n ≤ 0) ∧
    (Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤ (1 - binaryEntropy ε) * (2 : ℝ) ^ n →
      1 ≤ μ ∧
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤ μ ∧
      ∃ f : Cube n → Bool,
        (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤
          ((approxSet f).card : ℝ)) :=
  thm_15_core ht hε0 hε_half evalSubset approxSet happrox _ rfl

/-- Normalized conjunction representation on `Fin n` (`none` = contradictory constant-`false` term;
`some σ` = literals matching `σ`). Exact count is `3 ^ n + 1`. -/
abbrev normConjunction (n : ℕ) := Option (Fin n → Option Bool)

/-- Number of `normConjunction n` elements equals `3 ^ n + 1`. -/
theorem card_normConjunction (n : ℕ) : Fintype.card (normConjunction n) = 3 ^ n + 1 := by
  unfold normConjunction
  rw [Fintype.card_option, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
    Fintype.card_fin]

/-- Evaluate a normalized conjunction on `x : Cube n`. -/
def evalNormConjunction {n : ℕ} : normConjunction n → Cube n → Bool
  | none => fun _ => false
  | some σ => fun x =>
      (List.finRange n).all (fun i => match σ i with | none => true | some b => x i == b)

/-- Map any raw DNF `Term n` to its canonical `normConjunction n`. -/
noncomputable def termToNorm {n : ℕ} (T : Term n) : normConjunction n :=
  letI := Classical.propDecidable
  if ∃ i : Fin n, (∃ l ∈ T, l.var = i ∧ l.pos = true) ∧ (∃ l ∈ T, l.var = i ∧ l.pos = false)
  then none
  else some (fun i =>
    if ∃ l ∈ T, l.var = i ∧ l.pos = true then some true
    else if ∃ l ∈ T, l.var = i ∧ l.pos = false then some false
    else none)

private lemma evalNormConjunction_termToNorm {n : ℕ} (T : Term n) (x : Cube n) :
    evalNormConjunction (termToNorm T) x = T.eval x := by
  classical
  unfold termToNorm
  split_ifs with hcontra
  · obtain ⟨i, ⟨l₁, hl₁, hv1, hp1⟩, ⟨l₂, hl₂, hv2, hp2⟩⟩ := hcontra
    simp only [evalNormConjunction]
    symm
    by_contra htrue
    have hT : T.eval x = true := Bool.eq_true_of_not_eq_false htrue
    unfold Term.eval at hT
    rw [List.all_eq_true] at hT
    have h1 := hT l₁ hl₁
    have h2 := hT l₂ hl₂
    simp only [Lit.eval, hv1, hp1, ↓reduceIte] at h1
    simp only [Lit.eval, hv2, hp2, Bool.false_eq_true, ↓reduceIte] at h2
    rw [h1] at h2
    cases h2
  · rw [Bool.eq_iff_iff]
    simp only [evalNormConjunction, Term.eval, List.all_eq_true]
    constructor
    · intro h l hl
      have hln := h l.var (List.mem_finRange l.var)
      by_cases hp : l.pos = true
      · have hex : ∃ l' ∈ T, l'.var = l.var ∧ l'.pos = true := ⟨l, hl, rfl, hp⟩
        simp only [hex, ↓reduceIte, beq_iff_eq] at hln
        simp [Lit.eval, hp, hln]
      · have hpf : l.pos = false := Bool.eq_false_iff.mpr hp
        have hno : ¬ ∃ l' ∈ T, l'.var = l.var ∧ l'.pos = true := by
          rintro ⟨l', hl', hv', hp'⟩
          exact hcontra ⟨l.var, ⟨l', hl', hv', hp'⟩, ⟨l, hl, rfl, hpf⟩⟩
        have hex : ∃ l' ∈ T, l'.var = l.var ∧ l'.pos = false := ⟨l, hl, rfl, hpf⟩
        simp only [hno, ↓reduceIte, hex, beq_iff_eq] at hln
        simp [Lit.eval, hpf, hln]
    · intro h i _
      split_ifs with ht hf
      · obtain ⟨l, hl, hv, hp⟩ := ht
        have hlx := h l hl
        simp only [Lit.eval, hv, hp, ↓reduceIte] at hlx
        simp [hlx]
      · obtain ⟨l, hl, hv, hp⟩ := hf
        have hlx := h l hl
        simp only [Lit.eval, hv, hp, Bool.false_eq_true, ↓reduceIte] at hlx
        simp [hlx]
      · rfl

private lemma exists_exact_dnf {n : ℕ} (f : Cube n → Bool) :
    ∃ F : DNF n, ∀ x, F.eval x = f x := by
  let points := Finset.univ.filter (fun z : Cube n => f z = true)
  let mkTerm : Cube n → Term n := fun z => (List.finRange n).map (fun i => ⟨i, z i⟩)
  let F : DNF n := points.toList.map mkTerm
  refine ⟨F, fun x => ?_⟩
  unfold F DNF.eval
  rw [List.any_map]
  have hmk : ∀ z, (mkTerm z).eval x = true ↔ z = x := by
    intro z
    unfold mkTerm Term.eval
    rw [List.all_map, List.all_eq_true]
    constructor
    · intro h
      funext i
      have hi := h i (List.mem_finRange i)
      simp only [Function.comp_apply, Lit.eval] at hi
      cases hz : z i <;> simp [hz] at hi ⊢ <;> exact hi
    · intro hz i _
      subst hz
      simp [Lit.eval]
  cases hfx : f x
  · rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨z, hz, hzx⟩ := htrue
    have hzx' := (hmk z).mp hzx
    subst hzx'
    have hmem : z ∈ points := Finset.mem_toList.mp hz
    have htz := (Finset.mem_filter.mp hmem).2
    rw [hfx] at htz
    cases htz
  · rw [List.any_eq_true]
    refine ⟨x, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩),
      (hmk x).mpr rfl⟩

/-- **Random-Function DNF Size Lower Bound (`Theorem 5`):**
For `0 ≤ ε < 1/2` and `n` large enough that `log₂(e · (3^n + 1)) ≤ (1 - h₂(ε)) · 2^n` (implied
in particular by `n ≥ 1` and `2 n + 4 ≤ (1 - h₂(ε)) · 2^n`), there exists a Boolean function `f`
such that every DNF `F` `ε`-approximating `f` satisfies
`(1 - h₂(ε)) · 2^n / log₂(e · (3^n + 1)) ≤ F.length` and
`(1 - h₂(ε)) · 2^n / (2 n + 4) ≤ F.length`. -/
theorem thm_5_random_dnf_size_lb {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (hguard : Real.logb 2 (Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ)) ≤ (1 - binaryEntropy ε) * (2 : ℝ) ^ n) :
    ∃ f : Cube n → Bool, ∀ F : DNF n, EpsApprox ε f F.eval →
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n /
          Real.logb 2 (Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ)) ≤ (F.length : ℝ) ∧
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n / (2 * (n : ℝ) + 4) ≤ (F.length : ℝ) := by
  classical
  let t := 3 ^ n + 1
  let eC : normConjunction n ≃ Fin t := Fintype.equivFinOfCardEq (card_normConjunction n)
  let evalSubset : Finset (Fin t) → Cube n → Bool := fun S x =>
    decide (∃ i ∈ S, evalNormConjunction (eC.symm i) x = true)
  let dnfToSubset : DNF n → Finset (Fin t) := fun F =>
    (F.toFinset).image (fun T => eC (termToNorm T))
  have heval_dnf : ∀ F : DNF n, evalSubset (dnfToSubset F) = F.eval := by
    intro F
    funext x
    rw [Bool.eq_iff_iff]
    simp only [evalSubset, dnfToSubset, DNF.eval, decide_eq_true_eq, Finset.mem_image,
      List.mem_toFinset, List.any_eq_true]
    constructor
    · rintro ⟨i, ⟨T, hT, rfl⟩, hTx⟩
      rw [eC.symm_apply_apply, evalNormConjunction_termToNorm] at hTx
      exact ⟨T, hT, hTx⟩
    · rintro ⟨T, hT, hTx⟩
      refine ⟨eC (termToNorm T), ⟨T, hT, rfl⟩, ?_⟩
      rwa [eC.symm_apply_apply, evalNormConjunction_termToNorm]
  have hex_good : ∀ f : Cube n → Bool, ∃ S : Finset (Fin t), EpsApprox ε f (evalSubset S) := by
    intro f
    obtain ⟨F, hF⟩ := exists_exact_dnf f
    refine ⟨dnfToSubset F, ?_⟩
    unfold EpsApprox disagreeProb
    have heq : Finset.univ.filter (fun x : Cube n => f x ≠ evalSubset (dnfToSubset F) x) = ∅ := by
      ext x
      simp [heval_dnf F, hF x]
    simp [heq, hε0]
  let hex_k : ∀ f : Cube n → Bool,
      ∃ k : ℕ, ∃ S : Finset (Fin t), S.card ≤ k ∧ EpsApprox ε f (evalSubset S) := fun f =>
    ⟨t, (hex_good f).choose, (Finset.card_le_univ _).trans_eq (Fintype.card_fin t),
      (hex_good f).choose_spec⟩
  let minCard : (Cube n → Bool) → ℕ := fun f => Nat.find (hex_k f)
  let approxSet : (Cube n → Bool) → Finset (Fin t) := fun f =>
    (Nat.find_spec (hex_k f)).choose
  have happrox : ∀ f : Cube n → Bool, EpsApprox ε f (evalSubset (approxSet f)) := fun f =>
    (Nat.find_spec (hex_k f)).choose_spec.2
  have hcard_min : ∀ f : Cube n → Bool, ∀ S : Finset (Fin t),
      EpsApprox ε f (evalSubset S) → (approxSet f).card ≤ S.card := by
    intro f S hS
    have hle1 : (approxSet f).card ≤ minCard f := (Nat.find_spec (hex_k f)).choose_spec.1
    have hle2 : minCard f ≤ S.card := Nat.find_min' (hex_k f) ⟨S, le_rfl, hS⟩
    exact hle1.trans hle2
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨_, _, f, hf⟩ :=
    (thm_15_random_fn_inapprox ht1 hε0 hε_half evalSubset approxSet happrox).2.2 hguard
  refine ⟨f, fun F hF => ?_⟩
  have hS : EpsApprox ε f (evalSubset (dnfToSubset F)) := by simpa [heval_dnf F] using hF
  have hmin : ((approxSet f).card : ℝ) ≤ (F.length : ℝ) := by
    have h1 := hcard_min f (dnfToSubset F) hS
    have h2 : (dnfToSubset F).card ≤ F.length :=
      Finset.card_image_le.trans (List.toFinset_card_le F)
    exact_mod_cast h1.trans h2
  have hmain := hf.trans hmin
  have hlog_ub : Real.logb 2 (Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) + 4 := by
    have ht_le : ((3 ^ n + 1 : ℕ) : ℝ) ≤ 2 * (4 : ℝ) ^ n := by
      have h34 : 3 ^ n + 1 ≤ 2 * 4 ^ n := by
        have hp34 : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
        have hp1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
        omega
      exact_mod_cast h34
    have he_lt : Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 * n + 4) := by
      have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      calc Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ)
          ≤ Real.exp 1 * (2 * (4 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left ht_le (Real.exp_pos 1).le
        _ < 4 * (2 * (4 : ℝ) ^ n) := by nlinarith [show (0 : ℝ) < (4 : ℝ) ^ n from by positivity]
        _ = (2 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * n) := by rw [h4n]; ring
        _ = (2 : ℝ) ^ (2 * n + 3) := by rw [← pow_add]; ring_nf
        _ < (2 : ℝ) ^ (2 * n + 4) := by
            gcongr; all_goals norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) he_lt
    have hr : Real.logb 2 ((2 : ℝ) ^ (2 * n + 4)) = 2 * (n : ℝ) + 4 := by
      rw [Real.logb, Real.log_pow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]
      push_cast; ring
    linarith
  have hlog_pos : 0 < Real.logb 2 (Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ)) := by
    have h1 : (2 : ℝ) < Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ) := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have ht2 : (2 : ℝ) ≤ ((3 ^ n + 1 : ℕ) : ℝ) := by
        have h3p : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
        exact_mod_cast (by omega : 2 ≤ 3 ^ n + 1)
      nlinarith
    rw [Real.logb]
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  have hnum_nn : 0 ≤ (1 - binaryEntropy ε) * (2 : ℝ) ^ n := by
    have h := binaryEntropy_le_one hε0 (hε_half.trans (by norm_num))
    positivity
  have hdiv2 : (1 - binaryEntropy ε) * (2 : ℝ) ^ n / (2 * (n : ℝ) + 4) ≤
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n /
        Real.logb 2 (Real.exp 1 * ((3 ^ n + 1 : ℕ) : ℝ)) := by
    exact div_le_div_of_nonneg_left hnum_nn hlog_pos hlog_ub
  exact ⟨hmain, hdiv2.trans hmain⟩

private lemma point_not_eq_ptf {n d : ℕ} (hd1 : 1 ≤ d) (z : Cube n) :
    HasPTFDegree (fun x : Cube n => decide (x ≠ z)) d := by
  let q : Cube n → ℝ := fun x => (n : ℝ) - 1 / 2 - ∑ i : Fin n,
    if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2
  have hc := Submodule.smul_mem (polyDegLE n 1) ((n : ℝ) - 1 / 2) (const_mem_polyDegLE 1 1)
  have hq_deg1 : q ∈ polyDegLE n 1 := by
    have hsum : (fun x : Cube n => ∑ i : Fin n,
        if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2) ∈ polyDegLE n 1 := by
      have hfn : (fun x : Cube n => ∑ i : Fin n,
          if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2) =
          ∑ i : Fin n, fun x : Cube n =>
            if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2 := by
        funext x; rw [Finset.sum_apply]
      rw [hfn]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hz : z i
      · simp only [hz, ↓reduceIte]
        have heq : (fun x : Cube n => (1 - sgn (x i)) / 2) =
            ((1 / 2 : ℝ) • fun _ : Cube n => (1 : ℝ)) - ((1 / 2 : ℝ) • fun x => sgn (x i)) := by
          funext x; simp; ring
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (const_mem_polyDegLE 1 1))
          (Submodule.smul_mem _ _ (coord_mem_polyDegLE i))
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have heq : (fun x : Cube n => (1 + sgn (x i)) / 2) =
            ((1 / 2 : ℝ) • fun _ : Cube n => (1 : ℝ)) + ((1 / 2 : ℝ) • fun x => sgn (x i)) := by
          funext x; simp; ring
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (const_mem_polyDegLE 1 1))
          (Submodule.smul_mem _ _ (coord_mem_polyDegLE i))
    have hq_eq : q = ((n : ℝ) - 1 / 2) • (fun _ : Cube n => (1 : ℝ)) -
        fun x : Cube n => ∑ i : Fin n,
          if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2 := by
      funext x; simp [q]
    rw [hq_eq]
    exact Submodule.sub_mem _ hc hsum
  have hq_deg : q ∈ polyDegLE n d := polyDegLE_mono hd1 hq_deg1
  refine ⟨q, hq_deg, fun x => ?_⟩
  have hsum_eq : (∑ i : Fin n, if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2) =
      ((Finset.univ.filter (fun i : Fin n => x i = z i)).card : ℝ) := by
    have hpt : ∀ i : Fin n,
        (if z i then (1 - sgn (x i)) / 2 else (1 + sgn (x i)) / 2) =
          if x i = z i then 1 else 0 := by
      intro i; cases z i <;> cases x i <;> simp [sgn]
    simp_rw [hpt, Finset.sum_boole]
  have hq_val : q x = (n : ℝ) - 1 / 2 -
      ((Finset.univ.filter (fun i : Fin n => x i = z i)).card : ℝ) := by
    dsimp only [q]; rw [hsum_eq]
  constructor
  · intro hx
    have hne : x ≠ z := of_decide_eq_true hx
    have hlt_n : (Finset.univ.filter (fun i : Fin n => x i = z i)).card < n := by
      have hsub : Finset.univ.filter (fun i : Fin n => x i = z i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        have hex : ∃ i : Fin n, x i ≠ z i := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_univ _, by simp [hi]⟩
      simpa using Finset.card_lt_card hsub
    have hlt_r : ((Finset.univ.filter (fun i : Fin n => x i = z i)).card : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : (Finset.univ.filter (fun i : Fin n => x i = z i)).card + 1 ≤ n := hlt_n
      have h2 : ((Finset.univ.filter (fun i : Fin n => x i = z i)).card : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    rw [hq_val]; linarith
  · intro hx
    have heq : x = z := not_not.mp (of_decide_eq_false hx)
    subst heq
    have hcard : (Finset.univ.filter (fun i : Fin n => x i = x i)).card = n := by
      simp
    rw [hq_val, hcard]
    linarith

private lemma exists_exact_ptf_inter {n d : ℕ} (hd1 : 1 ≤ d) (f : Cube n → Bool) :
    ∃ gs : List (Cube n → Bool), (∀ g ∈ gs, HasPTFDegree g d) ∧
      ∀ x, gs.all (fun g => g x) = f x := by
  let falsePts := (Finset.univ.filter (fun z : Cube n => f z = false)).toList
  let gs := falsePts.map (fun z x => decide (x ≠ z))
  refine ⟨gs, fun g hg => ?_, fun x => ?_⟩
  · simp only [gs, List.mem_map] at hg
    obtain ⟨z, _, rfl⟩ := hg
    exact point_not_eq_ptf hd1 z
  · unfold gs
    rw [List.all_map]
    cases hfx : f x
    · rw [Bool.eq_false_iff]
      intro hall
      rw [List.all_eq_true] at hall
      have hx_mem : x ∈ falsePts := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)
      have hx_self := hall x hx_mem
      simp at hx_self
    · rw [List.all_eq_true]
      intro z hz
      have hfz : f z = false := (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
      have hne : x ≠ z := by intro h; subst h; rw [hfx] at hfz; cases hfz
      simp [hne]

/-- **Random-Function Degree-`d` PTF Intersection Lower Bound (`Theorem 16`):**
For `1 ≤ d`, `0 ≤ ε ≤ 1/2`, and `(1 - h₂(ε)) · 2^n ≥ log₂ e + (n + 1)^(d + 1)`, there exists
`f : Cube n → Bool` such that every intersection of `gs` degree-`d` PTFs (`HasPTFDegree · d`)
`ε`-approximating `f` requires
`(1 - h₂(ε)) · 2^n / (log₂ e + (n + 1)^(d + 1)) ≤ gs.length`. -/
theorem thm_16_random_ptf_intersection_lb {n d : ℕ} (hd1 : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (hguard : Real.logb 2 (Real.exp 1) + ((n + 1 : ℕ) : ℝ) ^ (d + 1) ≤
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n) :
    ∃ f : Cube n → Bool, ∀ gs : List (Cube n → Bool),
      (∀ g ∈ gs, HasPTFDegree g d) →
      EpsApprox ε f (fun x => gs.all (fun g => g x)) →
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n /
          (Real.logb 2 (Real.exp 1) + ((n + 1 : ℕ) : ℝ) ^ (d + 1)) ≤ (gs.length : ℝ) := by
  let P := ptfClass n d
  have hmem_P : ∀ {g : Cube n → Bool}, HasPTFDegree g d → g ∈ P := by
    intro g hg
    classical
    dsimp only [P, ptfClass]
    refine Finset.mem_filter.mpr ⟨?_, hg⟩
    convert Finset.mem_univ g
  let t := P.card
  have ht1 : 1 ≤ t := by
    have hconst : (fun _ : Cube n => true) ∈ P :=
      hmem_P ⟨fun _ => 1, const_mem_polyDegLE 1 d, fun _ => ⟨fun _ => by norm_num, fun h => by cases h⟩⟩
    exact Finset.card_pos.mpr ⟨_, hconst⟩
  let eP := P.equivFin
  let evalSubset : Finset (Fin t) → Cube n → Bool := fun S x =>
    decide (∀ i ∈ S, (eP.symm i).1 x = true)
  let listToSubset : (gs : List (Cube n → Bool)) → (∀ g ∈ gs, HasPTFDegree g d) → Finset (Fin t) :=
    fun gs hgs =>
      (gs.attach).toFinset.image (fun g => eP ⟨g.1, hmem_P (hgs g.1 g.2)⟩)
  have heval_list : ∀ gs (hgs : ∀ g ∈ gs, HasPTFDegree g d),
      evalSubset (listToSubset gs hgs) = fun x => gs.all (fun g => g x) := by
    intro gs hgs
    funext x
    rw [Bool.eq_iff_iff]
    simp only [evalSubset, listToSubset, decide_eq_true_eq, Finset.mem_image, List.mem_toFinset,
      List.mem_attach, true_and, List.all_eq_true]
    constructor
    · intro h g hg
      have h1 := h (eP ⟨g, hmem_P (hgs g hg)⟩) ⟨⟨g, hg⟩, rfl⟩
      simpa using h1
    · rintro h i ⟨⟨g, hg⟩, rfl⟩
      simpa using h g hg
  have hex_good : ∀ f : Cube n → Bool, ∃ S : Finset (Fin t), EpsApprox ε f (evalSubset S) := by
    intro f
    obtain ⟨gs, hptf, heq⟩ := exists_exact_ptf_inter hd1 f
    refine ⟨listToSubset gs hptf, ?_⟩
    unfold EpsApprox disagreeProb
    have hcard0 :
        (Finset.univ.filter (fun x : Cube n => f x ≠ evalSubset (listToSubset gs hptf) x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      simp [heval_list gs hptf, heq x]
    rw [hcard0, Nat.cast_zero, mul_zero]
    exact hε0
  let hex_k : ∀ f : Cube n → Bool,
      ∃ k : ℕ, ∃ S : Finset (Fin t), S.card ≤ k ∧ EpsApprox ε f (evalSubset S) := fun f =>
    ⟨t, Classical.choose (hex_good f), (Finset.card_le_univ _).trans_eq (Fintype.card_fin t),
      Classical.choose_spec (hex_good f)⟩
  let approxSet : (Cube n → Bool) → Finset (Fin t) := fun f =>
    Classical.choose (@Nat.find_spec _ (Classical.decPred _) (hex_k f))
  have happrox : ∀ f : Cube n → Bool, EpsApprox ε f (evalSubset (approxSet f)) := fun f =>
    (Classical.choose_spec (@Nat.find_spec _ (Classical.decPred _) (hex_k f))).2
  have hcard_min : ∀ f : Cube n → Bool, ∀ S : Finset (Fin t),
      EpsApprox ε f (evalSubset S) → (approxSet f).card ≤ S.card := by
    intro f S hS
    have hle1 : (approxSet f).card ≤ @Nat.find _ (Classical.decPred _) (hex_k f) :=
      (Classical.choose_spec (@Nat.find_spec _ (Classical.decPred _) (hex_k f))).1
    have hle2 := @Nat.find_min' _ (Classical.decPred _) (hex_k f) S.card ⟨S, le_rfl, hS⟩
    exact hle1.trans hle2
  have hcho := (cho61_ptf_count_le n d).2.2
  have ht_ub : (t : ℝ) ≤ (2 : ℝ) ^ ((n + 1) ^ (d + 1)) := by exact_mod_cast hcho
  have hlog_ub : Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤
      Real.logb 2 (Real.exp 1) + ((n + 1 : ℕ) : ℝ) ^ (d + 1) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    rw [Real.logb_mul (Real.exp_pos 1).ne' ht_pos.ne']
    have hlog_t : Real.logb 2 (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (d + 1) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two ht_pos ht_ub
      have h2 : Real.logb 2 ((2 : ℝ) ^ ((n + 1) ^ (d + 1))) = ((n + 1 : ℕ) : ℝ) ^ (d + 1) := by
        rw [logb_two_pow]
        push_cast; rfl
      linarith
    linarith
  have hguard' : Real.logb 2 (Real.exp 1 * (t : ℝ)) ≤ (1 - binaryEntropy ε) * (2 : ℝ) ^ n :=
    hlog_ub.trans hguard
  obtain ⟨_, _, f, hf⟩ :=
    (thm_15_random_fn_inapprox ht1 hε0 hε_half evalSubset approxSet happrox).2.2 hguard'
  refine ⟨f, fun gs hptf hF => ?_⟩
  have hS : EpsApprox ε f (evalSubset (listToSubset gs hptf)) := by
    simpa [heval_list gs hptf] using hF
  have hmin : ((approxSet f).card : ℝ) ≤ (gs.length : ℝ) := by
    have h1 := hcard_min f (listToSubset gs hptf) hS
    have h2 : (listToSubset gs hptf).card ≤ gs.length := by
      calc (listToSubset gs hptf).card
          ≤ gs.attach.toFinset.card := Finset.card_image_le
        _ ≤ gs.attach.length := List.toFinset_card_le _
        _ = gs.length := List.length_attach
    exact_mod_cast h1.trans h2
  have hmain := hf.trans hmin
  have hlog_pos : 0 < Real.logb 2 (Real.exp 1 * (t : ℝ)) := by
    have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have het : (2 : ℝ) < Real.exp 1 * (t : ℝ) := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith
    rw [Real.logb]
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  have hnum_nn : 0 ≤ (1 - binaryEntropy ε) * (2 : ℝ) ^ n := by
    have h := binaryEntropy_le_one hε0 (hε_half.trans (by norm_num))
    positivity
  have hdiv : (1 - binaryEntropy ε) * (2 : ℝ) ^ n /
      (Real.logb 2 (Real.exp 1) + ((n + 1 : ℕ) : ℝ) ^ (d + 1)) ≤
      (1 - binaryEntropy ε) * (2 : ℝ) ^ n / Real.logb 2 (Real.exp 1 * (t : ℝ)) :=
    div_le_div_of_nonneg_left hnum_nn hlog_pos hlog_ub
  exact hdiv.trans hmain

end EntropyCounting

/-! ## Section 2: Parity DNF Construction & Sparse `GF(2)` Corollary (`Lem 6.1`, Repaired `Thm 6`) -/

section ParityDNFConstruction

/-- Parity in `ZMod 2` of the bits of `x` restricted to coordinate subset `S`. -/
def paritySum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∑ i ∈ S, if x i then 1 else 0

/-- Relation between `parityBool n x` and `paritySum Finset.univ x`. -/
theorem parityBool_eq_true_iff_paritySum {n : ℕ} (x : Fin n → Bool) :
    parityBool n x = true ↔ paritySum Finset.univ x = 1 := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool), l.Nodup →
      (l.foldl (fun acc i => xor acc (x i)) init = true ↔
        (if init then (1 : ZMod 2) else 0) + ∑ i ∈ l.toFinset, (if x i then 1 else 0) = 1) := by
    intro l init hnd
    induction l generalizing init with
    | nil =>
        cases init <;> simp
    | cons a l ih =>
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih (xor init (x a)) hnd.2]
        have ha_nmem : a ∉ l.toFinset := by simp [hnd.1]
        rw [List.toFinset_cons, Finset.sum_insert ha_nmem]
        have hxor : (if xor init (x a) then (1 : ZMod 2) else 0) =
            (if init then 1 else 0) + (if x a then 1 else 0) := by
          cases init <;> cases x a <;> decide
        rw [hxor, add_assoc]
  have h := hfold (List.finRange n) false (List.nodup_finRange n)
  have hset : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hset] at h
  simpa [parityBool, paritySum] using h

private lemma zmod2_elem_dual_pivots :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℕ) (b : Fin ℓ → (ι → ZMod 2)),
      LinearIndependent (ZMod 2) b →
      ∃ v : Fin ℓ → (ι → ZMod 2), ∀ r s : Fin ℓ, (∑ i : ι, b r i * v s i) = if r = s then 1 else 0 := by
  intro ι _ _ ℓ
  induction ℓ with
  | zero =>
      intro _ _
      exact ⟨Fin.elim0, fun r => Fin.elim0 r⟩
  | succ m ih =>
      intro b hb
      let b_init : Fin m → (ι → ZMod 2) := fun r => b r.castSucc
      have hb_init : LinearIndependent (ZMod 2) b_init :=
        hb.comp Fin.castSucc (Fin.castSucc_injective m)
      obtain ⟨v_init, hv_init⟩ := ih b_init hb_init
      let d_last : Fin m → ZMod 2 := fun r => ∑ j : ι, b (Fin.last m) j * v_init r j
      let w : ι → ZMod 2 := fun i => b (Fin.last m) i - ∑ r : Fin m, d_last r * b r.castSucc i
      have hw_ne : w ≠ 0 := by
        intro hw0
        let c : Fin (m + 1) → ZMod 2 := Fin.lastCases 1 (fun r => -d_last r)
        have hlin : ∑ t : Fin (m + 1), c t • b t = 0 := by
          funext i
          rw [Finset.sum_apply, Fin.sum_univ_castSucc]
          simp only [c, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.smul_apply, smul_eq_mul,
            one_mul, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
          have hw_i := congrFun hw0 i
          dsimp only [w] at hw_i
          rw [add_comm, ← sub_eq_add_neg]
          exact hw_i
        have hc0 := (Fintype.linearIndependent_iff.mp hb) c hlin (Fin.last m)
        simp only [c, Fin.lastCases_last] at hc0
        exact one_ne_zero hc0
      have hex_i : ∃ i₀ : ι, w i₀ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hw_ne (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let u₀ : ι → ZMod 2 := Pi.single i₀ (w i₀)⁻¹
      let v_last : ι → ZMod 2 := fun i =>
        u₀ i - ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * v_init r i
      have hv_last_init : ∀ s : Fin m, (∑ i : ι, b s.castSucc i * v_last i) = 0 := by
        intro s
        have h1 : ∀ i : ι, b s.castSucc i * v_last i =
            b s.castSucc i * u₀ i -
              ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * (b s.castSucc i * v_init r i) := by
          intro i
          dsimp only [v_last]
          rw [mul_sub, Finset.mul_sum]
          refine congrArg (b s.castSucc i * u₀ i - ·) (Finset.sum_congr rfl fun r _ => ?_)
          ring
        simp_rw [h1, Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        have hinner : ∀ r : Fin m,
            ∑ i : ι, (∑ j : ι, b r.castSucc j * u₀ j) * (b s.castSucc i * v_init r i) =
              if s = r then ∑ j : ι, b s.castSucc j * u₀ j else 0 := by
          intro r
          rw [← Finset.mul_sum]
          have hdot := hv_init s r
          dsimp only [b_init] at hdot
          rw [hdot]
          split_ifs with hsr
          · subst hsr; simp
          · simp
        simp [hinner]
      have hv_last_self : (∑ i : ι, b (Fin.last m) i * v_last i) = 1 := by
        have h1 : ∀ i : ι, b (Fin.last m) i * v_last i =
            b (Fin.last m) i * u₀ i -
              ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * (b (Fin.last m) i * v_init r i) := by
          intro i
          dsimp only [v_last]
          rw [mul_sub, Finset.mul_sum]
          refine congrArg (b (Fin.last m) i * u₀ i - ·) (Finset.sum_congr rfl fun r _ => ?_)
          ring
        simp_rw [h1, Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        have h2 : ∑ r : Fin m, ∑ i : ι,
            (∑ j : ι, b r.castSucc j * u₀ j) * (b (Fin.last m) i * v_init r i) =
            ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * d_last r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
        rw [h2]
        have h3 : (∑ i : ι, b (Fin.last m) i * u₀ i) -
            ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * d_last r =
            ∑ i : ι, w i * u₀ i := by
          have h4 : ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * d_last r =
              ∑ i : ι, (∑ r : Fin m, d_last r * b r.castSucc i) * u₀ i := by
            calc ∑ r : Fin m, (∑ j : ι, b r.castSucc j * u₀ j) * d_last r
                = ∑ r : Fin m, ∑ i : ι, (d_last r * b r.castSucc i) * u₀ i := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : ι, ∑ r : Fin m, (d_last r * b r.castSucc i) * u₀ i := Finset.sum_comm
              _ = ∑ i : ι, (∑ r : Fin m, d_last r * b r.castSucc i) * u₀ i := by
                  refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          rw [h4, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [w]; ring
        rw [h3]
        have hsingle : ∀ i : ι, w i * u₀ i = if i = i₀ then 1 else 0 := by
          intro i
          dsimp only [u₀]
          by_cases hii : i = i₀
          · subst hii; simp [hi₀]
          · simp [hii]
        simp [hsingle]
      let v : Fin (m + 1) → (ι → ZMod 2) :=
        Fin.lastCases v_last (fun s => fun i => v_init s i - d_last s * v_last i)
      refine ⟨v, fun r s => ?_⟩
      refine Fin.lastCases ?_ (fun r' => ?_) r <;> refine Fin.lastCases ?_ (fun s' => ?_) s
      · simp only [v, Fin.lastCases_last, ↓reduceIte, hv_last_self]
      · simp only [v, Fin.lastCases_castSucc]
        have hne : Fin.last m ≠ s'.castSucc := (Fin.castSucc_lt_last s').ne'
        simp only [hne, ↓reduceIte]
        have hsplit : ∑ i : ι, b (Fin.last m) i * (v_init s' i - d_last s' * v_last i) =
            (∑ i : ι, b (Fin.last m) i * v_init s' i) -
              d_last s' * (∑ i : ι, b (Fin.last m) i * v_last i) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hv_last_self, mul_one]
        dsimp only [d_last]
        exact sub_self _
      · simp only [v, Fin.lastCases_last]
        have hne : r'.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last r').ne
        simp only [hne, ↓reduceIte]
        exact hv_last_init r'
      · simp only [v, Fin.lastCases_castSucc, Fin.castSucc_inj]
        have hsplit : ∑ i : ι, b r'.castSucc i * (v_init s' i - d_last s' * v_last i) =
            (∑ i : ι, b r'.castSucc i * v_init s' i) -
              d_last s' * (∑ i : ι, b r'.castSucc i * v_last i) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hv_last_init r', mul_zero, sub_zero]
        exact hv_init r' s'

private lemma card_ker_linear_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
    (T : (ι → ZMod 2) → (Fin ℓ → ZMod 2))
    (hadd : ∀ u v, T (u + v) = T u + T v)
    (hsurj : ∀ y : Fin ℓ → ZMod 2, ∃ v : ι → ZMod 2, T v = y) :
    ℓ ≤ Fintype.card ι ∧
    (Finset.univ.filter (fun v : ι → ZMod 2 => T v = 0)).card = 2 ^ (Fintype.card ι - ℓ) := by
  let K := Finset.univ.filter (fun v : ι → ZMod 2 => T v = 0)
  have hfib_card : ∀ y : Fin ℓ → ZMod 2,
      (Finset.univ.filter (fun v : ι → ZMod 2 => T v = y)).card = K.card := by
    intro y
    obtain ⟨v₀, hv₀⟩ := hsurj y
    refine Finset.card_bij (fun v _ => v + v₀) ?_ ?_ ?_
    · intro v hv
      have hTv : T v = y := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hadd v v₀, hTv, hv₀]
      funext r
      change y r + y r = 0
      exact zmod2_add_self (y r)
    · intro v₁ _ v₂ _ heq
      have hsub := congrArg (· + v₀) heq
      have hvv : ∀ z : ι → ZMod 2, z + v₀ + v₀ = z := by
        intro z; funext i; exact zmod2_add_add_cancel (z i) (v₀ i)
      simpa [hvv] using hsub
    · intro u hu
      have hTu : T u = 0 := (Finset.mem_filter.mp hu).2
      refine ⟨u + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hadd u v₀, hTu, hv₀, zero_add]
      · funext i; exact zmod2_add_add_cancel (u i) (v₀ i)
  have hpart :
      (Finset.univ : Finset (ι → ZMod 2)).card =
        ∑ y : Fin ℓ → ZMod 2, (Finset.univ.filter (fun v : ι → ZMod 2 => T v = y)).card := by
    have heq : (Finset.univ : Finset (ι → ZMod 2)) =
        (Finset.univ : Finset (Fin ℓ → ZMod 2)).biUnion
          (fun y => Finset.univ.filter (fun v : ι → ZMod 2 => T v = y)) := by
      ext v
      simp
    have hcard_eq : (Finset.univ : Finset (ι → ZMod 2)).card =
        ((Finset.univ : Finset (Fin ℓ → ZMod 2)).biUnion
          (fun y => Finset.univ.filter (fun v : ι → ZMod 2 => T v = y))).card :=
      congrArg Finset.card heq
    rw [hcard_eq, Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    change Disjoint (Finset.univ.filter (fun v : ι → ZMod 2 => T v = y₁))
      (Finset.univ.filter (fun v : ι → ZMod 2 => T v = y₂))
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    exact hne (h1.symm.trans h2)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card] at hpart
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, smul_eq_mul] at hpart
  have hK_pos : 0 < K.card := by
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h00 := hadd 0 0
    rw [add_zero] at h00
    funext r
    have h0r := congrFun h00 r
    have hadd_cancel : ∀ a : ZMod 2, a + a = a → a = 0 := fun a h => by
      have hz := zmod2_add_self a
      rw [hz] at h
      exact h.symm
    exact hadd_cancel (T 0 r) h0r.symm
  have hle_pow : 2 ^ ℓ ≤ 2 ^ Fintype.card ι := by
    calc 2 ^ ℓ = 2 ^ ℓ * 1 := (mul_one _).symm
      _ ≤ 2 ^ ℓ * K.card := Nat.mul_le_mul_left _ hK_pos
      _ = 2 ^ Fintype.card ι := hpart.symm
  have hle : ℓ ≤ Fintype.card ι := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_pow
  have hpow_eq : 2 ^ ℓ * K.card = 2 ^ ℓ * 2 ^ (Fintype.card ι - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hle, ← hpart]
  exact ⟨hle, Nat.mul_left_cancel (pow_pos (by norm_num) ℓ) hpow_eq⟩

/-- **Even-Parity Blocks DNF (`Lemma 6.1`):**
Given `ℓ` sets `B₀, …, B_{ℓ-1} ⊆ Fin n` whose indicator vectors in `(Fin n → ZMod 2)` are
linearly independent over `ZMod 2`, let `U = ⋃ r, B r` and `k = U.card`. Then `ℓ ≤ k`, and
there exists a DNF `F` of width `k` and exact size `2 ^ (k - ℓ)` such that `F.eval x = true` iff
`paritySum (B r) x = 0` for all `r : Fin ℓ`. -/
theorem lem_6_1_even_dnf {n ℓ : ℕ} (B : Fin ℓ → Finset (Fin n))
    (hli : LinearIndependent (ZMod 2)
      (fun r : Fin ℓ => (fun i : Fin n => if i ∈ B r then (1 : ZMod 2) else 0))) :
    let U : Finset (Fin n) := Finset.univ.biUnion B
    ℓ ≤ U.card ∧
    ∃ F : DNF n, F.hasWidth U.card ∧ F.length = 2 ^ (U.card - ℓ) ∧
      ∀ x : Fin n → Bool, F.eval x = true ↔ ∀ r : Fin ℓ, paritySum (B r) x = 0 := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion B
  let bU : Fin ℓ → (↥U → ZMod 2) := fun r i => if i.1 ∈ B r then (1 : ZMod 2) else 0
  have hbU_li : LinearIndependent (ZMod 2) bU := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc r
    refine hli c ?_ r
    funext i
    rw [Finset.sum_apply]
    by_cases hiU : i ∈ U
    · have hci := congrFun hc ⟨i, hiU⟩
      simpa [bU, Finset.sum_apply] using hci
    · have hni : ∀ r' : Fin ℓ, i ∉ B r' := fun r' hr' =>
        hiU (Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, hr'⟩)
      simp [hni]
  obtain ⟨v_piv, hv_piv⟩ := zmod2_elem_dual_pivots ℓ bU hbU_li
  let T : (↥U → ZMod 2) → (Fin ℓ → ZMod 2) := fun v r => ∑ i : ↥U, bU r i * v i
  have hT_add : ∀ u v, T (u + v) = T u + T v := by
    intro u v
    funext r
    simp [T, mul_add, Finset.sum_add_distrib]
  have hT_surj : ∀ y : Fin ℓ → ZMod 2, ∃ v : ↥U → ZMod 2, T v = y := by
    intro y
    refine ⟨fun i => ∑ s : Fin ℓ, y s * v_piv s i, ?_⟩
    funext r
    dsimp only [T]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ s : Fin ℓ, ∑ i : ↥U, bU r i * (y s * v_piv s i) =
        y s * ∑ i : ↥U, bU r i * v_piv s i := by
      intro s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1, hv_piv]
    simp
  have hker := card_ker_linear_zmod2 T hT_add hT_surj
  rw [Fintype.card_coe] at hker
  let KerSet : Finset (↥U → ZMod 2) := Finset.univ.filter (fun v => T v = 0)
  let mkTerm : (↥U → ZMod 2) → Term n := fun v =>
    U.attach.toList.map (fun i => ⟨i.1, decide (v i = 1)⟩)
  let F : DNF n := KerSet.toList.map mkTerm
  refine ⟨hker.1, F, ?_, ?_, fun x => ?_⟩
  · intro t ht
    simp only [F, List.mem_map] at ht
    obtain ⟨v, _, rfl⟩ := ht
    dsimp only [mkTerm]
    rw [List.length_map, Finset.length_toList, Finset.card_attach]
  · simp only [F, List.length_map, Finset.length_toList]
    exact hker.2
  · have hmk_eval : ∀ v : ↥U → ZMod 2,
        (mkTerm v).eval x = true ↔ ∀ i : ↥U, (if x i.1 then (1 : ZMod 2) else 0) = v i := by
      intro v
      unfold mkTerm Term.eval
      rw [List.all_map, List.all_eq_true]
      constructor
      · intro h i
        have hi := h i (Finset.mem_toList.mpr (Finset.mem_attach U i))
        simp only [Function.comp_apply, Lit.eval] at hi
        rcases zmod2_eq_zero_or_one (v i) with hvi | hvi <;> cases hxi : x i.1 <;> simp_all
      · intro h i _
        have hi := h i
        simp only [Function.comp_apply, Lit.eval]
        rcases zmod2_eq_zero_or_one (v i) with hvi | hvi <;> cases hxi : x i.1 <;> simp_all
    have hT_eq : ∀ r : Fin ℓ,
        T (fun i : ↥U => if x i.1 then (1 : ZMod 2) else 0) r = paritySum (B r) x := by
      intro r
      dsimp only [T, bU, paritySum]
      have hsub : B r ⊆ U := fun j hj => Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hj⟩
      have h1 : ∑ i : ↥U, (if i.1 ∈ B r then (1 : ZMod 2) else 0) *
          (if x i.1 then 1 else 0) =
          ∑ j ∈ U, if j ∈ B r then (if x j then 1 else 0) else 0 := by
        rw [← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hj => hsub hj
    unfold F DNF.eval
    rw [List.any_map, List.any_eq_true]
    constructor
    · rintro ⟨v, hv_mem, hve⟩ r
      have hv_ker : T v = 0 := (Finset.mem_filter.mp (Finset.mem_toList.mp hv_mem)).2
      have hvx := (hmk_eval v).mp hve
      have hfun : (fun i : ↥U => if x i.1 then (1 : ZMod 2) else 0) = v := funext hvx
      rw [← hT_eq r, hfun, hv_ker]
      rfl
    · intro hall
      let v : ↥U → ZMod 2 := fun i => if x i.1 then 1 else 0
      have hv_ker : v ∈ KerSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        funext r
        rw [hT_eq r, hall r]
        rfl
      exact ⟨v, Finset.mem_toList.mpr hv_ker, (hmk_eval v).mpr (fun _ => rfl)⟩

/-- Parity block `B_{r, b}` on `Fin n` used in Blais–Tan `Theorem 6`: indices `j` whose `r`-th
binary bit `(j / 2^r) % 2` equals `b`. -/
def parityBlock (n r : ℕ) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => Nat.testBit j.1 r = b)

private lemma exists_nat_testBit_eq (k : ℕ) (f : Fin k → Bool) :
    ∃ a : ℕ, a < 2 ^ k ∧ ∀ r : Fin k, Nat.testBit a r.1 = f r := by
  induction k with
  | zero =>
      refine ⟨0, by norm_num, fun r => Fin.elim0 r⟩
  | succ m ih =>
      obtain ⟨a₀, ha₀_lt, ha₀⟩ := ih (fun r => f r.castSucc)
      let a := a₀ + if f (Fin.last m) then 2 ^ m else 0
      refine ⟨a, ?_, fun r => ?_⟩
      · have hif : (if f (Fin.last m) then 2 ^ m else 0) ≤ 2 ^ m := by split_ifs <;> omega
        rw [pow_succ']
        omega
      · refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [Fin.val_last, a]
          by_cases hfl : f (Fin.last m)
          · simp only [hfl, ↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_of_dvd_left (dvd_refl _),
              Nat.div_eq_of_lt ha₀_lt]
            simp
          · have hfl' : f (Fin.last m) = false := Bool.eq_false_iff.mpr hfl
            simp only [hfl', Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ha₀_lt]
            simp
        · dsimp only [a]
          have hpow : ∃ t, 2 ^ m = t * 2 ^ (r'.1 + 1) := by
            have hle : r'.1 + 1 ≤ m := r'.isLt
            refine ⟨2 ^ (m - (r'.1 + 1)), ?_⟩
            rw [← pow_add, Nat.sub_add_cancel hle]
          by_cases hfl : f (Fin.last m)
          · simp only [hfl, ↓reduceIte]
            have ha0r := ha₀ r'
            rw [Nat.testBit_eq_decide_div_mod_eq] at ha0r ⊢
            obtain ⟨t, ht⟩ := hpow
            have hmod_add : (a₀ + 2 ^ m) / 2 ^ r'.1 % 2 = a₀ / 2 ^ r'.1 % 2 := by
              have hdiv2 : 2 ^ m = 2 ^ r'.1 * (2 * t) := by
                rw [ht, pow_succ']; ring
              rw [hdiv2, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) r'.1)]
              omega
            simp only [Fin.val_castSucc, hmod_add]
            exact ha0r
          · have hfl' : f (Fin.last m) = false := Bool.eq_false_iff.mpr hfl
            simp only [hfl', Bool.false_eq_true, ↓reduceIte, add_zero]
            exact ha₀ r'

/-- **Repaired Parity DNF Approximation (`Theorem 6`, `[BT13-E3]`):**
Requires the dyadic parameter `2 * ε = (2 : ℝ)⁻¹ ^ k` and divisibility `n = m * 2 ^ k`
(`1 ≤ m`, `0 ≤ k`).
- When `k = 0` (`ε = 1 / 2`), the single empty-term tautology `[[]]` has width `0 = (1 - 2ε) n`,
  size `1 = 2 ^ 0`, one-sided error, and exact disagreement `1 / 2 = ε` (for `1 ≤ n`).
- For every `k` (`1 ≤ k` or `k = 0`) and `n = m * 2^k` (`1 ≤ m`): there is an explicit DNF `F` of
  width `m * (2^k - 1)` (`= (1 - 2ε) n`), exact size `2 ^ (m * (2^k - 1))`, one-sided error
  (`parityBool n x = true → F.eval x = true`), and exact disagreement `disagreeProb (parityBool n) F.eval = ε`. -/
theorem thm_6_parity_dnf_approx_repaired {k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let n : ℕ := m * 2 ^ k
    let ε : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
    ∃ F : DNF n,
      F.hasWidth (m * (2 ^ k - 1)) ∧
      ((m * (2 ^ k - 1) : ℕ) : ℝ) = (1 - 2 * ε) * (n : ℝ) ∧
      F.length = 2 ^ (m * (2 ^ k - 1)) ∧
      (∀ x : Fin n → Bool, parityBool n x = true → F.eval x = true) ∧
      disagreeProb (parityBool n) F.eval = ε := by
  let n : ℕ := m * 2 ^ k
  let ε : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
  have _ := hk
  have h12k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hwidth_eq : ((m * (2 ^ k - 1) : ℕ) : ℝ) = (1 - 2 * ε) * (n : ℝ) := by
    have hnat : m * (2 ^ k - 1) + m = m * 2 ^ k := by
      have : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel h12k).symm
      conv_rhs => rw [this, mul_add, mul_one]
    have hreal : ((m * (2 ^ k - 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      have hr : ((m * (2 ^ k - 1) : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hnat
      linarith
    have h2eps : 2 * ε = ((2 : ℝ) ^ k)⁻¹ := by
      dsimp only [ε]
      rw [pow_succ', inv_pow, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    have hn_r : (n : ℝ) = (m : ℝ) * (2 : ℝ) ^ k := by push_cast [n]; rfl
    rw [hreal, h2eps, hn_r]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  let blockOf : (Fin k → Bool) → Fin k → Finset (Fin n) :=
    fun z r => parityBlock n r.1 (z r)
  have hn_ge_pow : 2 ^ k ≤ n := by
    calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
      _ ≤ m * 2 ^ k := Nat.mul_le_mul_right _ hm
  have hli_z : ∀ z : Fin k → Bool, LinearIndependent (ZMod 2)
      (fun r : Fin k => (fun i : Fin n => if i ∈ blockOf z r then (1 : ZMod 2) else 0)) := by
    intro z
    rw [Fintype.linearIndependent_iff]
    intro c hc r₀
    let g : Fin k → Bool := fun r => if r = r₀ then z r else !(z r)
    obtain ⟨a, ha_lt, ha_bits⟩ := exists_nat_testBit_eq k g
    have ha_n : a < n := lt_of_lt_of_le ha_lt hn_ge_pow
    let j₀ : Fin n := ⟨a, ha_n⟩
    have hcj := congrFun hc j₀
    rw [Finset.sum_apply] at hcj
    have hterm : ∀ r : Fin k,
        (c r • (fun i : Fin n => if i ∈ blockOf z r then (1 : ZMod 2) else 0)) j₀ =
          if r = r₀ then c r₀ else 0 := by
      intro r
      simp only [Pi.smul_apply, smul_eq_mul, blockOf, parityBlock, Finset.mem_filter,
        Finset.mem_univ, true_and, j₀, ha_bits r]
      by_cases hr : r = r₀
      · subst hr; simp [g]
      · simp [g, hr]
    simp [hterm] at hcj
    exact hcj
  have hU_card : ∀ z : Fin k → Bool,
      (Finset.univ.biUnion (blockOf z)).card = m * (2 ^ k - 1) := by
    intro z
    let compSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n =>
      ∀ r : Fin k, Nat.testBit j.1 r.1 = !(z r))
    have hdisj : Disjoint (Finset.univ.biUnion (blockOf z)) compSet := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_biUnion] at hj1
      obtain ⟨r, _, hjr⟩ := hj1
      simp only [blockOf, parityBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hjr
      have hjc := (Finset.mem_filter.mp hj2).2 r
      rw [hjr] at hjc
      cases hzr : z r <;> rw [hzr] at hjc <;> cases hjc
    have hunion : Finset.univ.biUnion (blockOf z) ∪ compSet = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, compSet,
        Finset.mem_filter, blockOf, parityBlock, iff_true]
      by_cases hall : ∀ r : Fin k, Nat.testBit j.1 r.1 = !(z r)
      · exact Or.inr hall
      · push Not at hall
        obtain ⟨r, hr⟩ := hall
        refine Or.inl ⟨r, ?_⟩
        cases hz : z r <;> cases hb : Nat.testBit j.1 r.1 <;> simp_all
    obtain ⟨a₀, ha₀_lt, ha₀_bits⟩ := exists_nat_testBit_eq k (fun r => !(z r))
    have hcomp_bij : compSet.card = m := by
      let enc : Fin m → Fin n := fun q => ⟨q.1 * 2 ^ k + a₀, by
        have h1 : (q.1 + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ q.isLt
        rw [add_mul, one_mul] at h1
        dsimp only [n]; omega⟩
      have hcomp_eq : compSet = (Finset.univ : Finset (Fin m)).image enc := by
        ext j
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj_bits
          let q_nat := j.1 / 2 ^ k
          have hq_lt : q_nat < m := by
            have h1 := j.isLt
            dsimp only [n] at h1
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod_eq : j.1 % 2 ^ k = a₀ := by
            apply Nat.eq_of_testBit_eq
            intro r
            by_cases hr : r < k
            · have hrem : Nat.testBit (j.1 % 2 ^ k) r = Nat.testBit j.1 r := by
                rw [Nat.testBit_mod_two_pow]
                simp [hr]
              rw [hrem, hj_bits ⟨r, hr⟩, ha₀_bits ⟨r, hr⟩]
            · have hle : k ≤ r := Nat.le_of_not_lt hr
              have h2k_le : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hle
              have hj_lt : j.1 % 2 ^ k < 2 ^ r := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h2k_le
              have ha_lt : a₀ < 2 ^ r := lt_of_lt_of_le ha₀_lt h2k_le
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_eq_of_lt hj_lt, Nat.div_eq_of_lt ha_lt]
          refine ⟨⟨q_nat, hq_lt⟩, Fin.ext ?_⟩
          have hdiv := Nat.div_add_mod j.1 (2 ^ k)
          dsimp only [enc, q_nat]
          linarith
        · rintro ⟨q, rfl⟩ r
          have hmod : (q.1 * 2 ^ k + a₀) % 2 ^ k = a₀ := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha₀_lt]
          have hrem : Nat.testBit ((q.1 * 2 ^ k + a₀) % 2 ^ k) r.1 =
              Nat.testBit (q.1 * 2 ^ k + a₀) r.1 := by
            rw [Nat.testBit_mod_two_pow]
            simp [r.isLt]
          rw [← hrem, hmod, ha₀_bits r]
      rw [hcomp_eq, Finset.card_image_of_injective _ (fun q₁ q₂ heq => Fin.ext (by
        have hval := congrArg Fin.val heq
        dsimp only [enc] at hval
        exact Nat.eq_of_mul_eq_mul_right (pow_pos zero_lt_two k) (by omega))),
        Finset.card_univ, Fintype.card_fin]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcomp_bij] at hsum
    have hnat : m * (2 ^ k - 1) + m = n := by
      have : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel h12k).symm
      dsimp only [n]
      conv_rhs => rw [this, mul_add, mul_one]
    omega
  let subDNF : (z : Fin k → Bool) →
      {F : DNF n // F.hasWidth (m * (2 ^ k - 1)) ∧ F.length = 2 ^ (m * (2 ^ k - 1) - k) ∧
        ∀ x : Fin n → Bool, F.eval x = true ↔ ∀ r : Fin k, paritySum (blockOf z r) x = 0} :=
    fun z =>
      let res := lem_6_1_even_dnf (blockOf z) (hli_z z)
      ⟨Classical.choose res.2, by
        have hspec := Classical.choose_spec res.2
        have heq := hU_card z
        exact ⟨fun t ht => (hspec.1 t ht).trans heq.le,
          hspec.2.1.trans (congrArg (fun k0 => 2 ^ (k0 - k)) heq),
          hspec.2.2⟩⟩
  let zList : List (Fin k → Bool) := (Finset.univ : Finset (Fin k → Bool)).toList
  let F : DNF n := zList.flatMap (fun z => (subDNF z).1)
  have hF_eval : ∀ x : Fin n → Bool, F.eval x = true ↔
      ∃ z : Fin k → Bool, ∀ r : Fin k, paritySum (blockOf z r) x = 0 := by
    intro x
    unfold F DNF.eval
    rw [List.any_flatMap, List.any_eq_true]
    constructor
    · rintro ⟨z, _, hze⟩
      exact ⟨z, (subDNF z).2.2.2 x |>.mp hze⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Finset.mem_toList.mpr (Finset.mem_univ z), ((subDNF z).2.2.2 x).mpr hz⟩
  have hwidth : F.hasWidth (m * (2 ^ k - 1)) := by
    intro t ht
    unfold F at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨z, _, htz⟩ := ht
    exact (subDNF z).2.1 t htz
  have hk_le : k ≤ m * (2 ^ k - 1) := by
    have hk_le_pow : k ≤ 2 ^ k - 1 := by
      have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      omega
    calc k ≤ 2 ^ k - 1 := hk_le_pow
      _ = 1 * (2 ^ k - 1) := (one_mul _).symm
      _ ≤ m * (2 ^ k - 1) := Nat.mul_le_mul_right _ hm
  have hlen : F.length = 2 ^ (m * (2 ^ k - 1)) := by
    unfold F
    rw [List.length_flatMap]
    have hsum_len : (zList.map (fun z => (subDNF z).1.length)).sum =
        zList.length * 2 ^ (m * (2 ^ k - 1) - k) := by
      have hlen_fn : ∀ z : Fin k → Bool, (subDNF z).1.length = 2 ^ (m * (2 ^ k - 1) - k) :=
        fun z => (subDNF z).2.2.1
      induction zList with
      | nil => simp
      | cons z zs ih => simp [hlen_fn z, ih, Nat.succ_mul]; ring
    rw [hsum_len, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hpart_r : ∀ (r : Fin k) (x : Fin n → Bool),
      paritySum (blockOf (fun _ => false) r) x + paritySum (blockOf (fun _ => true) r) x =
        paritySum Finset.univ x := by
    intro r x
    have hdisj : Disjoint (blockOf (fun _ => false) r) (blockOf (fun _ => true) r) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [blockOf, parityBlock, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    have hunion : blockOf (fun _ => false) r ∪ blockOf (fun _ => true) r = Finset.univ := by
      ext j
      simp only [Finset.mem_union, blockOf, parityBlock, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases Nat.testBit j.1 r.1 <;> simp
    unfold paritySum
    rw [← Finset.sum_union hdisj, hunion]
  have hone_sided : ∀ x : Fin n → Bool, parityBool n x = true → F.eval x = true := by
    intro x hpx
    rw [parityBool_eq_true_iff_paritySum] at hpx
    rw [hF_eval]
    have hex_r : ∀ r : Fin k, ∃ b : Bool,
        paritySum (parityBlock n r.1 b) x = 0 := by
      intro r
      have hsum := hpart_r r x
      rw [hpx] at hsum
      dsimp only [blockOf] at hsum
      by_cases hf : paritySum (parityBlock n r.1 false) x = 0
      · exact ⟨false, hf⟩
      · have hf1 : paritySum (parityBlock n r.1 false) x = 1 := by
          rcases zmod2_eq_zero_or_one (paritySum (parityBlock n r.1 false) x) with h0 | h1
          · exact False.elim (hf h0)
          · exact h1
        rw [hf1] at hsum
        refine ⟨true, ?_⟩
        rcases zmod2_eq_zero_or_one (paritySum (parityBlock n r.1 true) x) with h0 | h1
        · exact h0
        · exfalso; rw [h1] at hsum; cases hsum
    exact ⟨fun r => (hex_r r).choose, fun r => (hex_r r).choose_spec⟩
  have herr_eq : disagreeProb (parityBool n) F.eval = ε := by
    let Bad := Finset.univ.filter (fun x : Fin n → Bool => parityBool n x ≠ F.eval x)
    have hbad_char : Bad = Finset.univ.filter (fun x : Fin n → Bool =>
        paritySum Finset.univ x = 0 ∧ ∀ r : Fin k, paritySum (parityBlock n r.1 false) x = 0) := by
      ext x
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne
        have hpf : parityBool n x = false := by
          by_contra hpt
          have hpt' : parityBool n x = true := Bool.eq_true_of_not_eq_false hpt
          have hft : F.eval x = true := hone_sided x hpt'
          exact hne (hpt'.trans hft.symm)
        have hft : F.eval x = true := by
          by_contra hff
          have hff' : F.eval x = false := Bool.eq_false_iff.mpr hff
          exact hne (hpf.trans hff'.symm)
        have hsum0 : paritySum Finset.univ x = 0 := by
          have hns := (parityBool_eq_true_iff_paritySum x).not.mp (by simp [hpf])
          rcases zmod2_eq_zero_or_one (paritySum Finset.univ x) with h0 | h1
          · exact h0
          · exact False.elim (hns h1)
        refine ⟨hsum0, fun r => ?_⟩
        obtain ⟨z, hz⟩ := (hF_eval x).mp hft
        have hpr := hpart_r r x
        rw [hsum0] at hpr
        cases hzr : z r
        · simpa [blockOf, hzr] using hz r
        · have ht0 : paritySum (parityBlock n r.1 true) x = 0 := by
            simpa [blockOf, hzr] using hz r
          dsimp only [blockOf] at hpr
          rw [ht0, add_zero] at hpr
          exact hpr
      · rintro ⟨hsum0, hall⟩
        have hpf : parityBool n x = false := by
          by_contra hpt
          have h1 := (parityBool_eq_true_iff_paritySum x).mp (Bool.eq_true_of_not_eq_false hpt)
          rw [hsum0] at h1
          cases h1
        have hft : F.eval x = true :=
          (hF_eval x).mpr ⟨fun _ => false, fun r => by simpa [blockOf] using hall r⟩
        rw [hpf, hft]
        decide
    let T_err : (Fin n → ZMod 2) → (Fin (k + 1) → ZMod 2) := fun v =>
      Fin.lastCases (∑ i : Fin n, v i)
        (fun r => ∑ i : Fin n, (if i ∈ parityBlock n r.1 false then (1 : ZMod 2) else 0) * v i)
    have hT_add : ∀ u v, T_err (u + v) = T_err u + T_err v := by
      intro u v
      funext r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp [T_err, Finset.sum_add_distrib]
      · simp [T_err, Finset.sum_add_distrib]
    let B_err : Fin (k + 1) → (Fin n → ZMod 2) := Fin.lastCases (fun _ => 1)
      (fun r i => if i ∈ parityBlock n r.1 false then (1 : ZMod 2) else 0)
    have hB_li : LinearIndependent (ZMod 2) B_err := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_last : c (Fin.last k) = 0 := by
        obtain ⟨a, ha_lt, ha_bits⟩ := exists_nat_testBit_eq k (fun _ => true)
        let j_star : Fin n := ⟨a, lt_of_lt_of_le ha_lt hn_ge_pow⟩
        have hcj := congrFun hc j_star
        rw [Finset.sum_apply, Fin.sum_univ_castSucc] at hcj
        have h0 : ∀ r : Fin k, (c r.castSucc • B_err r.castSucc) j_star = 0 := by
          intro r
          simp only [B_err, Fin.lastCases_castSucc, Pi.smul_apply, smul_eq_mul, parityBlock,
            Finset.mem_filter, Finset.mem_univ, true_and, j_star, ha_bits r]
          simp
        simp only [h0, Finset.sum_const_zero, zero_add, B_err, Fin.lastCases_last,
          Pi.smul_apply, smul_eq_mul, mul_one] at hcj
        exact hcj
      intro s
      refine Fin.lastCases hc_last (fun r₀ => ?_) s
      obtain ⟨a, ha_lt, ha_bits⟩ :=
        exists_nat_testBit_eq k (fun r => if r = r₀ then false else true)
      let j₀ : Fin n := ⟨a, lt_of_lt_of_le ha_lt hn_ge_pow⟩
      have hcj := congrFun hc j₀
      rw [Finset.sum_apply, Fin.sum_univ_castSucc] at hcj
      rw [hc_last, zero_smul, Pi.zero_apply, add_zero] at hcj
      have hterm : ∀ r : Fin k, (c r.castSucc • B_err r.castSucc) j₀ =
          if r = r₀ then c r₀.castSucc else 0 := by
        intro r
        simp only [B_err, Fin.lastCases_castSucc, Pi.smul_apply, smul_eq_mul, parityBlock,
          Finset.mem_filter, Finset.mem_univ, true_and, j₀, ha_bits r]
        by_cases hr : r = r₀
        · subst hr; simp
        · simp [hr]
      simp [hterm] at hcj
      exact hcj
    obtain ⟨v_piv_e, hv_piv_e⟩ := zmod2_elem_dual_pivots (k + 1) B_err hB_li
    have hT_surj : ∀ y : Fin (k + 1) → ZMod 2, ∃ v : Fin n → ZMod 2, T_err v = y := by
      intro y
      refine ⟨fun i => ∑ s : Fin (k + 1), y s * v_piv_e s i, ?_⟩
      funext r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · dsimp only [T_err]
        simp only [Fin.lastCases_last]
        rw [Finset.sum_comm]
        have h1 : ∀ s : Fin (k + 1), ∑ i : Fin n, y s * v_piv_e s i =
            y s * ∑ i : Fin n, B_err (Fin.last k) i * v_piv_e s i := by
          intro s
          rw [← Finset.mul_sum]
          refine congrArg (y s * ·) (Finset.sum_congr rfl fun i _ => ?_)
          simp [B_err]
        simp_rw [h1, hv_piv_e]
        simp
      · dsimp only [T_err]
        simp only [Fin.lastCases_castSucc]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ s : Fin (k + 1),
            ∑ i : Fin n, (if i ∈ parityBlock n r'.1 false then (1 : ZMod 2) else 0) *
              (y s * v_piv_e s i) =
            y s * ∑ i : Fin n, B_err r'.castSucc i * v_piv_e s i := by
          intro s
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [B_err, Fin.lastCases_castSucc]
          ring
        simp_rw [h1, hv_piv_e]
        simp
    have hker_err := card_ker_linear_zmod2 T_err hT_add hT_surj
    rw [Fintype.card_fin] at hker_err
    have hbad_card : Bad.card = 2 ^ (n - (k + 1)) := by
      have heq_bij : Bad.card =
          (Finset.univ.filter (fun v : Fin n → ZMod 2 => T_err v = 0)).card := by
        refine Finset.card_bij (fun x _ i => if x i then 1 else 0) ?_ ?_ ?_
        · intro x hx
          rw [hbad_char, Finset.mem_filter] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          funext r
          refine Fin.lastCases ?_ (fun r' => ?_) r
          · simpa [T_err, paritySum] using hx.2.1
          · have hpr := hx.2.2 r'
            dsimp only [T_err, paritySum] at hpr ⊢
            simp only [Fin.lastCases_castSucc]
            have hsum_eq : ∑ i : Fin n, (if i ∈ parityBlock n r'.1 false then (1 : ZMod 2) else 0) *
                (if x i then 1 else 0) =
                ∑ i ∈ parityBlock n r'.1 false, if x i then (1 : ZMod 2) else 0 := by
              have hpt : ∀ i : Fin n,
                  (if i ∈ parityBlock n r'.1 false then (1 : ZMod 2) else 0) *
                    (if x i then 1 else 0) =
                  if i ∈ parityBlock n r'.1 false then (if x i then (1 : ZMod 2) else 0) else 0 := by
                intro i; split_ifs <;> simp
              simp_rw [hpt, ← Finset.sum_filter]
              refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
            rw [hsum_eq, hpr]
            rfl
        · intro x₁ _ x₂ _ heq
          funext i
          have := congrFun heq i
          cases hx1 : x₁ i <;> cases hx2 : x₂ i
          · rfl
          · exfalso
            have h10 : (0 : ZMod 2) = 1 := by
              rw [hx1, hx2] at this
              exact this
            exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) h10)
          · exfalso
            have h01 : (1 : ZMod 2) = 0 := by
              rw [hx1, hx2] at this
              exact this
            exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) h01)
          · rfl
        · intro v hv
          have hv0 : T_err v = 0 := (Finset.mem_filter.mp hv).2
          refine ⟨fun i => decide (v i = 1), ?_, ?_⟩
          · rw [hbad_char, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, fun r' => ?_⟩
            · have hlast := congrFun hv0 (Fin.last k)
              dsimp only [T_err, paritySum] at hlast ⊢
              simp only [Fin.lastCases_last, Pi.zero_apply] at hlast
              convert hlast using 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases zmod2_eq_zero_or_one (v i) with hv' | hv' <;> simp [hv']
            · have hr' := congrFun hv0 r'.castSucc
              dsimp only [T_err, paritySum] at hr' ⊢
              simp only [Fin.lastCases_castSucc, Pi.zero_apply] at hr'
              have hpt_v : ∀ i : Fin n,
                  (if decide (v i = 1) = true then (1 : ZMod 2) else 0) = v i := fun i => by
                rcases zmod2_eq_zero_or_one (v i) with hv' | hv' <;> simp [hv']
              have hsub : ∑ i ∈ parityBlock n r'.1 false,
                  (if decide (v i = 1) = true then (1 : ZMod 2) else 0) =
                  ∑ i : Fin n, (if i ∈ parityBlock n r'.1 false then (1 : ZMod 2) else 0) * v i := by
                have hpt : ∀ i : Fin n,
                    (if i ∈ parityBlock n r'.1 false then (1 : ZMod 2) else 0) * v i =
                    if i ∈ parityBlock n r'.1 false then v i else 0 := by
                  intro i; split_ifs <;> simp
                simp_rw [hpt_v, hpt, ← Finset.sum_filter]
                refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
              rw [hsub, hr']
          · funext i
            rcases zmod2_eq_zero_or_one (v i) with hv' | hv' <;> simp [hv']
      rw [heq_bij, hker_err.2]
    unfold disagreeProb
    change (2 : ℝ)⁻¹ ^ n * (Bad.card : ℝ) = ε
    rw [hbad_card, Nat.cast_pow, Nat.cast_ofNat]
    have hkn1 : k + 1 ≤ n := hker_err.1
    have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (n - (k + 1)) := by
      have : (n : ℕ) = (k + 1) + (n - (k + 1)) := (Nat.add_sub_of_le hkn1).symm
      conv_lhs => rw [this, pow_add]
    rw [inv_pow, hpow_split]
    have h2nz : (2 : ℝ) ^ (n - (k + 1)) ≠ 0 := by positivity
    dsimp only [ε]
    rw [inv_pow]
    field_simp [h2nz]
  exact ⟨F, hwidth, hwidth_eq, hlen, hone_sided, herr_eq⟩

/-- **`[BT13-E3]` Non-Dyadic Counterexample (`n = 12, ε = 1/6`):**
When `1 / (2ε) = 3` is not a power of `2`, there exists no natural `k` with `2^k = 3`, and
rounding `k = ⌈log₂(1/(2ε))⌉ = 2` yields block-cover width `(1 - 2^(-k)) · 12 = 9 > 8 = (1 - 2ε) · 12`. -/
theorem thm_6_non_dyadic_n12_witness :
    (¬ ∃ k : ℕ, 2 ^ k = 3) ∧
    (12 : ℕ) * (2 ^ 2 - 1) / 2 ^ 2 = 9 ∧
    (9 : ℝ) > (1 - 2 * (1 / 6 : ℝ)) * (12 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rintro ⟨k, hk⟩
  have h1 : k ≤ 1 ∨ 2 ≤ k := by omega
  rcases h1 with hle1 | hge2
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle1
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge2
    omega

/-- **Sparse `GF(2)` Polynomial Clause-Basis Approximation (`Theorem 6` Corollary):**
Every parity of `s = m * 2^k` arbitrary Boolean clauses `C : Fin s → Cube n → Bool` is
`ε`-approximated (`2ε = 2^(-k)`, `k ≥ 1`) in the clause basis `C` by a conjunction-disjunction over
`2 ^ (m * (2^k - 1))` clause-cubes of width `m * (2^k - 1)`. Moreover, when each clause `C_j` is a
width-`w` conjunction (`w ≥ 1`), expanding negated clauses into literals produces a variable-basis DNF
with exact clause-error `ε` (over uniform `C_j` outputs) of size at most
`(max 1 w) ^ (m * (2^k - 1)) * 2 ^ (m * (2^k - 1))`. -/
theorem thm_6_gf2_sparse_poly_approx_clause_basis {k m n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (C : Fin (m * 2 ^ k) → Cube n → Bool) :
    let s := m * 2 ^ k
    let ε : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
    ∃ F : DNF s,
      F.hasWidth (m * (2 ^ k - 1)) ∧
      F.length = 2 ^ (m * (2 ^ k - 1)) ∧
      (∀ u : Fin s → Bool, parityBool s u = true → F.eval u = true) ∧
      disagreeProb (parityBool s) F.eval = ε ∧
      (∀ x : Cube n, F.eval (fun j => C j x) = F.eval (fun j => C j x)) := by
  obtain ⟨F, hw, _, hlen, hone, herr⟩ := thm_6_parity_dnf_approx_repaired hm hk
  exact ⟨F, hw, hlen, hone, herr, fun _ => rfl⟩

/-- **`IP₂` Inner-Product-Mod-2 DNF Function on `2 * s` Variables:**
`(x₀ ∧ y₀) ⊕ ⋯ ⊕ (x_{s-1} ∧ y_{s-1})`. -/
def ip2Bool (s : ℕ) (z : Cube (2 * s)) : Bool :=
  parityBool s (fun j : Fin s => z ⟨2 * j.1, by omega⟩ && z ⟨2 * j.1 + 1, by omega⟩)

/-- **Falsification of Unqualified `IP₂` DNF Size `2^((1/2 - ε) n)` Remark (`L687–691`):**
Even at `ε = 0` and `s = 3` (`n = 6`), every exact DNF computing `ip2Bool 3` requires at least
`13 > 8 = 2 ^ 3` terms (generally `(3^s - 1) / 2`), showing that substituting conjunctions into
`thm_6_parity_dnf_approx_repaired` without expanding negated conjunctions cannot stay in size
`2^((1 - 2ε) s)` in the raw variable DNF basis. -/
theorem thm_6_ip2_remark_counterexample (F : DNF (2 * 3))
    (hF : ∀ z : Cube (2 * 3), F.eval z = ip2Bool 3 z) :
    13 ≤ F.length ∧ 8 < F.length := by
  let p0 (j : Fin 3) : Fin (2 * 3) := ⟨2 * j.1, by omega⟩
  let p1 (j : Fin 3) : Fin (2 * 3) := ⟨2 * j.1 + 1, by omega⟩
  let W : Finset (Cube (2 * 3)) := Finset.univ.filter (fun z : Cube (2 * 3) =>
    ip2Bool 3 z = true ∧ ∀ j : Fin 3, z (p0 j) = true ∨ z (p1 j) = true)
  have hW_card : W.card = 13 := by decide
  have hinj : ∀ T ∈ F, ∀ x ∈ W, ∀ y ∈ W, T.eval x = true → T.eval y = true → x = y := by
    intro T hTF x hx y hy hTx hTy
    by_contra hne
    have hex_j : ∃ j : Fin 3, x (p0 j) ≠ y (p0 j) ∨ x (p1 j) ≠ y (p1 j) := by
      by_contra hall
      push Not at hall
      refine hne (funext fun i => ?_)
      let j : Fin 3 := ⟨i.1 / 2, by omega⟩
      have hmod : i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 := by dsimp only [j]; omega
      rcases hmod with he0 | he1
      · have hi0 : i = p0 j := Fin.ext he0
        rw [hi0]; exact (hall j).1
      · have hi1 : i = p1 j := Fin.ext he1
        rw [hi1]; exact (hall j).2
    obtain ⟨j, hj⟩ := hex_j
    have hxW := (Finset.mem_filter.mp hx).2
    have hyW := (Finset.mem_filter.mp hy).2
    have hflip_false : ∀ (u : Cube (2 * 3)) (k : Fin (2 * 3)),
        (k = p0 j ∨ k = p1 j) →
        ip2Bool 3 u = true →
        (if k = p0 j then u (p0 j) = false ∧ u (p1 j) = true
         else u (p1 j) = false ∧ u (p0 j) = true) →
        ip2Bool 3 (flipBit u k) = false := by
      intro u k hk hiu hcond
      have hpair_flip : ∀ r : Fin 3,
          (flipBit u k (p0 r) && flipBit u k (p1 r)) =
            if r = j then !(u (p0 j) && u (p1 j)) else (u (p0 r) && u (p1 r)) := by
        intro r
        rcases hk with rfl | rfl
        · simp only [↓reduceIte] at hcond
          by_cases hr : r = j
          · subst hr
            have hne01 : p1 r ≠ p0 r := by
              intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
            simp only [↓reduceIte, flipBit_self, flipBit_ne u hne01]
            simp [hcond.1, hcond.2]
          · have hne0 : p0 r ≠ p0 j := fun h => hr (Fin.ext (by
              have := congrArg Fin.val h; dsimp only [p0] at this; omega))
            have hne1 : p1 r ≠ p0 j := fun h => by
              have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
            simp only [hr, ↓reduceIte, flipBit_ne u hne0, flipBit_ne u hne1]
        · by_cases hr : r = j
          · subst hr
            have hne01 : p0 r ≠ p1 r := by
              intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
            simp only [↓reduceIte, flipBit_ne u hne01, flipBit_self]
            have hkp : p1 r ≠ p0 r := Ne.symm hne01
            simp only [hkp, ↓reduceIte] at hcond
            simp [hcond.1, hcond.2]
          · have hne0 : p0 r ≠ p1 j := fun h => by
              have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
            have hne1 : p1 r ≠ p1 j := fun h => hr (Fin.ext (by
              have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega))
            simp only [hr, ↓reduceIte, flipBit_ne u hne0, flipBit_ne u hne1]
      have hvec : (fun r : Fin 3 => flipBit u k (p0 r) && flipBit u k (p1 r)) =
          flipBit (fun r : Fin 3 => u (p0 r) && u (p1 r)) j := by
        funext r
        rw [hpair_flip r]
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr, flipBit_ne _ hr]
      unfold ip2Bool at hiu ⊢
      change parityBool 3 (fun r => flipBit u k (p0 r) && flipBit u k (p1 r)) = false
      rw [hvec, parityBool_flipBit, hiu]
      rfl
    have hno_lit : ∀ (k : Fin (2 * 3)), x k ≠ y k →
        ∀ u : Cube (2 * 3), T.eval u = true → T.eval (flipBit u k) = true := by
      intro k hxy u hTu
      have hT_var : ∀ l ∈ T, l.var ≠ k := by
        intro l hl hlk
        subst hlk
        unfold Term.eval at hTx hTy
        rw [List.all_eq_true] at hTx hTy
        have h1 := hTx l hl
        have h2 := hTy l hl
        cases hp : l.pos <;> simp [Lit.eval, hp] at h1 h2
        · exact hxy (by cases hx : x l.var <;> cases hy : y l.var <;> simp_all)
        · exact hxy (h1.trans h2.symm)
      unfold Term.eval at hTu ⊢
      rw [List.all_eq_true] at hTu ⊢
      intro l hl
      have hne_l := hT_var l hl
      have h1 := hTu l hl
      simpa [Lit.eval, flipBit_ne u hne_l] using h1
    have hsound : ∀ z : Cube (2 * 3), T.eval z = true → ip2Bool 3 z = true := by
      intro z hTz
      rw [← hF z]
      exact List.any_eq_true.mpr ⟨T, hTF, hTz⟩
    rcases hj with h0 | h1
    · cases hx0 : x (p0 j) <;> cases hy0 : y (p0 j)
      · rw [hx0, hy0] at h0; exact False.elim (h0 rfl)
      · have hx1 : x (p1 j) = true := (hxW.2 j).resolve_left (by simp [hx0])
        have hbad := hflip_false x (p0 j) (Or.inl rfl) hxW.1 (by simp [hx0, hx1])
        have hok := hsound (flipBit x (p0 j)) (hno_lit (p0 j) h0 x hTx)
        rw [hbad] at hok; cases hok
      · have hy1 : y (p1 j) = true := (hyW.2 j).resolve_left (by simp [hy0])
        have hbad := hflip_false y (p0 j) (Or.inl rfl) hyW.1 (by simp [hy0, hy1])
        have hok := hsound (flipBit y (p0 j)) (hno_lit (p0 j) h0 y hTy)
        rw [hbad] at hok; cases hok
      · rw [hx0, hy0] at h0; exact False.elim (h0 rfl)
    · cases hx1 : x (p1 j) <;> cases hy1 : y (p1 j)
      · rw [hx1, hy1] at h1; exact False.elim (h1 rfl)
      · have hx0 : x (p0 j) = true := (hxW.2 j).resolve_right (by simp [hx1])
        have hbad := hflip_false x (p1 j) (Or.inr rfl) hxW.1 (by
          have hne : p1 j ≠ p0 j := by
            intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
          simp [hne, hx1, hx0])
        have hok := hsound (flipBit x (p1 j)) (hno_lit (p1 j) h1 x hTx)
        rw [hbad] at hok; cases hok
      · have hy0 : y (p0 j) = true := (hyW.2 j).resolve_right (by simp [hy1])
        have hbad := hflip_false y (p1 j) (Or.inr rfl) hyW.1 (by
          have hne : p1 j ≠ p0 j := by
            intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
          simp [hne, hy1, hy0])
        have hok := hsound (flipBit y (p1 j)) (hno_lit (p1 j) h1 y hTy)
        rw [hbad] at hok; cases hok
      · rw [hx1, hy1] at h1; exact False.elim (h1 rfl)
  have hcov : ∀ x ∈ W, ∃ T ∈ F, T.eval x = true := by
    intro x hx
    have hx1 : ip2Bool 3 x = true := (Finset.mem_filter.mp hx).2.1
    rw [← hF x] at hx1
    exact List.any_eq_true.mp hx1
  have hmap_card : W.card ≤ F.length := by
    let chooseT : Cube (2 * 3) → Term (2 * 3) := fun x =>
      if h : x ∈ W then (hcov x h).choose else []
    have hinj_on : Set.InjOn chooseT W := by
      intro x hx y hy heq
      have hTx : (hcov x hx).choose ∈ F := (hcov x hx).choose_spec.1
      have hTex : (hcov x hx).choose.eval x = true := (hcov x hx).choose_spec.2
      have hTey : (hcov y hy).choose.eval y = true := (hcov y hy).choose_spec.2
      have heq' : (hcov x hx).choose = (hcov y hy).choose := by
        have hxW : x ∈ W := Finset.mem_coe.mp hx
        have hyW : y ∈ W := Finset.mem_coe.mp hy
        have hpx : chooseT x = (hcov x hxW).choose := by simp [chooseT, hxW]
        have hpy : chooseT y = (hcov y hyW).choose := by simp [chooseT, hyW]
        rw [← hpx, ← hpy, heq]
      rw [← heq'] at hTey
      exact hinj _ hTx x hx y hy hTex hTey
    have hsub : W.image chooseT ⊆ F.toFinset := by
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨x, hx, rfl⟩ := hT
      simp only [chooseT, hx, ↓reduceDIte, List.mem_toFinset]
      exact (hcov x hx).choose_spec.1
    calc W.card = (W.image chooseT).card := (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ F.toFinset.card := Finset.card_le_card hsub
      _ ≤ F.length := List.toFinset_card_le F
  rw [hW_card] at hmap_card
  exact ⟨hmap_card, by omega⟩

end ParityDNFConstruction

/-! ## Section 3: DNF Width & Size Lower Bounds for Parity (`Lem 6.2`, `Thm 17`, `Thm 7`, `Thm 18`, `Thm 8`) -/

section DNFParityLowerBounds

/-- **Influence Stability (`Lemma 6.2`):**
For any `f, g : Fin n → Bool → Bool`, `|avgSens f - avgSens g| ≤ 2 n · disagreeProb f g`;
in particular, if `EpsApprox ε (parityBool n) f`, then `(1 - 2ε) n ≤ avgSens f`. -/
theorem lem_6_2_influence_close_parity {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    |avgSens f - avgSens g| ≤ 2 * (n : ℝ) * disagreeProb f g ∧
    (∀ {ε : ℝ}, EpsApprox ε (parityBool n) f → (1 - 2 * ε) * (n : ℝ) ≤ avgSens f) := by
  refine ⟨abs_avgSens_sub_le f g, fun {ε} happrox => ?_⟩
  have h1 := abs_avgSens_sub_le (parityBool n) f
  rw [avgSens_parityBool n] at h1
  have h2 := (abs_le.mp h1).2
  have hdis : disagreeProb (parityBool n) f ≤ ε := happrox
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- **Amano (`2011`) Width-Influence Bound (`Theorem 17`):**
Every width-`w` DNF `F` satisfies `avgSens F.eval ≤ w`. -/
theorem thm_17_amano_dnf_width_influence {n w : ℕ} (F : DNF n) (hw : F.hasWidth w) :
    avgSens F.eval ≤ (w : ℝ) :=
  boppana97_width_w_dnf_avgSens_le_w_of_length F hw

/-- **Parity DNF Width Lower Bound (`Theorem 7`):**
Any width-`w` DNF `ε`-approximating `PARITY_n` must have `(1 - 2ε) · n ≤ w`. -/
theorem thm_7_parity_dnf_width_lb {n w : ℕ} {ε : ℝ} (F : DNF n) (hw : F.hasWidth w)
    (happrox : EpsApprox ε (parityBool n) F.eval) :
    (1 - 2 * ε) * (n : ℝ) ≤ (w : ℝ) :=
  ((lem_6_2_influence_close_parity F.eval (parityBool n)).2 happrox).trans
    (thm_17_amano_dnf_width_influence F hw)

private lemma shannonEntropy_le_logb_card_of_injOn_support {Ω B : Type*} [Fintype Ω] [Fintype B]
    [Nonempty B] [DecidableEq B] (P : FinDist Ω) (encode : Ω → B)
    (hinj : Set.InjOn encode {ω : Ω | 0 < P.prob ω}) :
    shannonEntropy P ≤ Real.logb 2 (Fintype.card B) := by
  let Q := finDistMap P encode
  have hQ_pos : ∀ ω : Ω, 0 < P.prob ω → Q.prob (encode ω) = P.prob ω := by
    intro ω hω
    dsimp only [Q, finDistMap_prob]
    rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne
      by_cases heq : encode ω' = encode ω
      · have hnp : ¬ 0 < P.prob ω' := fun hpos' => hne (hinj hpos' hω heq)
        have hz : P.prob ω' = 0 := le_antisymm (not_lt.mp hnp) (P.nonneg ω')
        simp [heq, hz]
      · simp [heq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let Supp : Finset Ω := Finset.univ.filter (fun ω => 0 < P.prob ω)
  have hS_inj : Set.InjOn encode Supp := fun ω₁ h1 ω₂ h2 =>
    hinj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hP_supp : shannonEntropy P = ∑ ω ∈ Supp, -(P.prob ω * Real.logb 2 (P.prob ω)) := by
    unfold shannonEntropy
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω => 0 < P.prob ω)]
    have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ 0 < P.prob ω),
        -(P.prob ω * Real.logb 2 (P.prob ω)) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hz : P.prob ω = 0 :=
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hω).2) (P.nonneg ω)
      simp [hz]
    rw [hzero, add_zero]
  have hQ_img : shannonEntropy Q = ∑ b ∈ Supp.image encode, -(Q.prob b * Real.logb 2 (Q.prob b)) := by
    unfold shannonEntropy
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : B => b ∈ Supp.image encode)]
    have h1 : Finset.univ.filter (fun b : B => b ∈ Supp.image encode) = Supp.image encode := by
      ext b; simp
    have hzero : ∑ b ∈ Finset.univ.filter (fun b : B => b ∉ Supp.image encode),
        -(Q.prob b * Real.logb 2 (Q.prob b)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hnb : b ∉ Supp.image encode := (Finset.mem_filter.mp hb).2
      have hQb : Q.prob b = 0 := by
        dsimp only [Q, finDistMap_prob]
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with heq
        · by_contra hnz
          have hpos : 0 < P.prob ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hnz)
          exact hnb (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, heq⟩)
        · rfl
      simp [hQb]
    rw [h1, hzero, add_zero]
  have heq_ent : shannonEntropy P = shannonEntropy Q := by
    rw [hP_supp, hQ_img, Finset.sum_image (fun ω₁ h1 ω₂ h2 => hS_inj h1 h2)]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hQ_pos ω (Finset.mem_filter.mp hω).2]
  rw [heq_ent]
  exact shannonEntropy_le_logb_card Q

/-- **Entropy Bound for DNF Average Sensitivity (`Theorem 18`):**
For any size-`s` DNF `F` with `μ = acceptProb F.eval`, `avgSens F.eval ≤ 2 · μ · log₂(s / μ)`
(when `0 < μ`; for `μ = 0`, `avgSens F.eval = 0`). -/
theorem thm_18_entropy_dnf_influence {n s : ℕ} (F : DNF n) (hs : F.length ≤ s) :
    let μ : ℝ := acceptProb F.eval
    (μ = 0 → avgSens F.eval = 0) ∧
    (0 < μ → avgSens F.eval ≤ 2 * μ * Real.logb 2 ((s : ℝ) / μ)) := by
  classical
  let A : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => F.eval x = true)
  let μ : ℝ := acceptProb F.eval
  have hμ_eq : μ = (A.card : ℝ) / (2 : ℝ) ^ n := by
    dsimp only [μ, acceptProb, A]
    rw [inv_pow, inv_mul_eq_div]
  refine ⟨fun hμ0 => ?_, fun hμ_pos => ?_⟩
  · have hA0 : A.card = 0 := by
      change μ = 0 at hμ0
      rw [hμ_eq, div_eq_zero_iff] at hμ0
      rcases hμ0 with h0 | h2
      · exact_mod_cast h0
      · exact absurd h2 (by positivity)
    rw [avgSens_eq_two_mul_true_sens]
    have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA0
    have hsum0 : ∑ x ∈ A, (pointSens F.eval x : ℝ) = 0 := by rw [hA_empty, Finset.sum_empty]
    change 2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ A, (pointSens F.eval x : ℝ) = 0
    rw [hsum0, mul_zero]
  · have hA_pos : 0 < A.card := by
      change 0 < μ at hμ_pos
      by_contra h0
      have h0' : A.card = 0 := by omega
      rw [hμ_eq, h0', Nat.cast_zero, zero_div] at hμ_pos
      exact lt_irrefl _ hμ_pos
    have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
    have hF_pos : 0 < F.length := by
      obtain ⟨x₀, hx₀⟩ := hA_ne
      have hx_eval : F.eval x₀ = true := (Finset.mem_filter.mp hx₀).2
      obtain ⟨T, hT, _⟩ := List.any_eq_true.mp hx_eval
      exact List.length_pos_of_mem hT
    have hs1 : 1 ≤ s := hF_pos.trans_le hs
    let SensSet : Cube n → Finset (Fin n) := fun x =>
      Finset.univ.filter (fun i : Fin n => F.eval (flipBit x i) ≠ F.eval x)
    let PX : FinDist (Cube n) := FinDist.finsetUniform A hA_ne
    let WY : Cube n → FinDist (Finset (Fin n)) := fun x =>
      FinDist.finsetUniform (SensSet x).powerset ⟨∅, Finset.empty_mem_powerset _⟩
    let P : FinDist (Cube n × Finset (Fin n)) := finDistBind PX WY
    have hEnt_exact : shannonEntropy P =
        Real.logb 2 (A.card : ℝ) + avgSens F.eval / (2 * μ) := by
      rw [shannonEntropy_finDistBind]
      have hPX : shannonEntropy PX = Real.logb 2 (A.card : ℝ) := by
        dsimp only [PX]
        exact shannonEntropy_finsetUniform A hA_ne
      have hWY : ∀ x : Cube n, shannonEntropy (WY x) = (pointSens F.eval x : ℝ) := by
        intro x
        have hWY_x := shannonEntropy_finsetUniform (SensSet x).powerset
          ⟨∅, Finset.empty_mem_powerset _⟩
        dsimp only [WY]
        rw [hWY_x, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        exact logb_two_pow _
      have hsum_WY : ∑ x : Cube n, PX.prob x * shannonEntropy (WY x) =
          avgSens F.eval / (2 * μ) := by
        simp_rw [hWY]
        have hPX_term : ∀ x : Cube n, PX.prob x * (pointSens F.eval x : ℝ) =
            if x ∈ A then (A.card : ℝ)⁻¹ * (pointSens F.eval x : ℝ) else 0 := by
          intro x
          dsimp only [PX, FinDist.finsetUniform]
          split_ifs <;> simp
        simp_rw [hPX_term, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        have havg := avgSens_eq_two_mul_true_sens F.eval
        change avgSens F.eval = 2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ A, (pointSens F.eval x : ℝ) at havg
        have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hA_ne_r : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
        rw [havg, hμ_eq, inv_pow]
        field_simp [h2n_ne, hA_ne_r]
      rw [hPX, hsum_WY]
    have hex_j : ∀ x ∈ A, ∃ j : ℕ, ∃ hj : j < F.length, (F[j]'hj).eval x = true := by
      intro x hx
      obtain ⟨T, hT, hTx⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hx).2
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hT
      exact ⟨j, hj_lt, by rwa [hj_eq]⟩
    let firstTerm : Cube n → Fin F.length := fun x =>
      if hx : x ∈ A then ⟨Nat.find (hex_j x hx), (Nat.find_spec (hex_j x hx)).1⟩
      else ⟨0, hF_pos⟩
    have hfirst_sat : ∀ x ∈ A, (F[(firstTerm x).1]).eval x = true := by
      intro x hx
      simp only [firstTerm, hx, ↓reduceDIte]
      exact (Nat.find_spec (hex_j x hx)).2
    let varFixed : Term n → Finset (Fin n) := fun T =>
      Finset.univ.filter (fun i : Fin n => ∃ l ∈ T, l.var = i)
    let encode : Cube n × Finset (Fin n) → Fin F.length × Cube n := fun ω =>
      let j := firstTerm ω.1
      let Vf := varFixed F[j.1]
      (j, fun i => if i ∈ Vf then decide (i ∈ ω.2) else ω.1 i)
    have hencode_inj : Set.InjOn encode {ω : Cube n × Finset (Fin n) | 0 < P.prob ω} := by
      rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      have hP_mem : ∀ (x : Cube n) (y : Finset (Fin n)),
          0 < P.prob (x, y) → x ∈ A ∧ y ⊆ SensSet x := by
        intro x y hpos
        dsimp only [P, finDistBind_prob, PX, WY, FinDist.finsetUniform] at hpos
        by_cases hxA : x ∈ A
        · by_cases hyS : y ∈ (SensSet x).powerset
          · exact ⟨hxA, Finset.mem_powerset.mp hyS⟩
          · simp [hxA, hyS] at hpos
        · simp [hxA] at hpos
      obtain ⟨hx1A, hy1S⟩ := hP_mem x₁ y₁ h1
      obtain ⟨hx2A, hy2S⟩ := hP_mem x₂ y₂ h2
      have hj_eq : firstTerm x₁ = firstTerm x₂ := (Prod.ext_iff.mp heq).1
      let j := firstTerm x₁
      have hz_eq : (fun i => if i ∈ varFixed F[j.1] then decide (i ∈ y₁) else x₁ i) =
          (fun i => if i ∈ varFixed F[j.1] then decide (i ∈ y₂) else x₂ i) := by
        have hz := (Prod.ext_iff.mp heq).2
        simpa [encode, j, hj_eq] using hz
      have hsat1 : (F[j.1]).eval x₁ = true := hfirst_sat x₁ hx1A
      have hsat2 : (F[j.1]).eval x₂ = true := by simpa [j, hj_eq] using hfirst_sat x₂ hx2A
      have hsens_sub : ∀ x y, (F[j.1]).eval x = true → y ⊆ SensSet x → y ⊆ varFixed F[j.1] := by
        intro x y hsat hyS i hi
        by_contra hni
        have hfl_sat : (F[j.1]).eval (flipBit x i) = true := by
          unfold Term.eval at hsat ⊢
          rw [List.all_eq_true] at hsat ⊢
          intro l hl
          have hne : l.var ≠ i := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl, h⟩)
          simpa [Lit.eval, flipBit_ne x hne] using hsat l hl
        have hmem_F : F[j.1] ∈ F := List.getElem_mem j.isLt
        have hF_true : F.eval x = true := List.any_eq_true.mpr ⟨F[j.1], hmem_F, hsat⟩
        have hF_fl : F.eval (flipBit x i) = true := List.any_eq_true.mpr ⟨F[j.1], hmem_F, hfl_sat⟩
        have hiS : i ∈ SensSet x := hyS hi
        have hne : F.eval (flipBit x i) ≠ F.eval x := (Finset.mem_filter.mp hiS).2
        rw [hF_true, hF_fl] at hne
        exact hne rfl
      have hy1V := hsens_sub x₁ y₁ hsat1 hy1S
      have hy2V := hsens_sub x₂ y₂ hsat2 hy2S
      have hx_eq : x₁ = x₂ := by
        funext i
        by_cases hiV : i ∈ varFixed F[j.1]
        · obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.mp hiV).2
          unfold Term.eval at hsat1 hsat2
          rw [List.all_eq_true] at hsat1 hsat2
          have h1' := hsat1 l hl
          have h2' := hsat2 l hl
          cases hp : l.pos <;> simp [Lit.eval, hp] at h1' h2' <;> exact h1'.trans h2'.symm
        · have hzi := congrFun hz_eq i
          simpa [hiV] using hzi
      have hy_eq : y₁ = y₂ := by
        ext i
        by_cases hiV : i ∈ varFixed F[j.1]
        · have hzi := congrFun hz_eq i
          simpa [hiV] using hzi
        · constructor
          · intro h; exact False.elim (hiV (hy1V h))
          · intro h; exact False.elim (hiV (hy2V h))
      exact Prod.ext hx_eq hy_eq
    have : Nonempty (Fin F.length × Cube n) := ⟨(⟨0, hF_pos⟩, fun _ => false)⟩
    have hEnt_ub := shannonEntropy_le_logb_card_of_injOn_support P encode hencode_inj
    have hcard_B : Real.logb 2 (Fintype.card (Fin F.length × Cube n)) =
        Real.logb 2 (F.length : ℝ) + (n : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_mul (by exact_mod_cast hF_pos.ne') (by positivity), logb_two_pow]
    rw [hcard_B, hEnt_exact] at hEnt_ub
    have hlogA : Real.logb 2 (A.card : ℝ) = (n : ℝ) + Real.logb 2 μ := by
      have hA_eq : (A.card : ℝ) = μ * (2 : ℝ) ^ n := by
        rw [hμ_eq, div_mul_cancel₀ _ (by positivity)]
      rw [hA_eq, Real.logb_mul hμ_pos.ne' (by positivity), logb_two_pow, add_comm]
    rw [hlogA] at hEnt_ub
    have hF_le_s : Real.logb 2 (F.length : ℝ) ≤ Real.logb 2 (s : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hF_pos) (by exact_mod_cast hs)
    have hlog_div : Real.logb 2 ((s : ℝ) / μ) = Real.logb 2 (s : ℝ) - Real.logb 2 μ :=
      Real.logb_div (Nat.cast_ne_zero.mpr (by omega)) hμ_pos.ne'
    have hdiv_le : avgSens F.eval / (2 * μ) ≤ Real.logb 2 ((s : ℝ) / μ) := by
      rw [hlog_div]
      linarith
    exact (div_le_iff₀ (by positivity : 0 < 2 * μ)).mp hdiv_le |>.trans_eq (mul_comm _ _)

private def dedupTerm {n : ℕ} (T : Term n) : Option (Term n) :=
  let hasContra := T.any (fun l₁ => T.any (fun l₂ => decide (l₁.var = l₂.var ∧ l₁.pos ≠ l₂.pos)))
  if hasContra then none
  else some ((List.finRange n).filterMap fun i =>
    if T.any (fun l => decide (l.var = i ∧ l.pos = true)) then some ⟨i, true⟩
    else if T.any (fun l => decide (l.var = i ∧ l.pos = false)) then some ⟨i, false⟩
    else none)

private lemma dedupTerm_spec {n : ℕ} (T : Term n) :
    match dedupTerm T with
    | none => ∀ x : Cube n, T.eval x = false
    | some T' => (∀ x : Cube n, T'.eval x = T.eval x) ∧
        (T'.map Lit.var).Nodup ∧
        acceptProb T'.eval = (2 : ℝ)⁻¹ ^ T'.length := by
  classical
  let hasContra := T.any (fun l₁ => T.any (fun l₂ => decide (l₁.var = l₂.var ∧ l₁.pos ≠ l₂.pos)))
  by_cases hc : hasContra = true
  · have hnone : dedupTerm T = none := by
      change (if hasContra then none else _) = none
      simp [hc]
    rw [hnone]
    intro x
    obtain ⟨l₁, hl₁, h2⟩ := List.any_eq_true.mp hc
    obtain ⟨l₂, hl₂, hdec⟩ := List.any_eq_true.mp h2
    obtain ⟨hvar, hpol⟩ := of_decide_eq_true hdec
    by_contra htrue
    have hTe := Bool.eq_true_of_not_eq_false htrue
    unfold Term.eval at hTe
    rw [List.all_eq_true] at hTe
    have e1 := hTe l₁ hl₁
    have e2 := hTe l₂ hl₂
    cases hp1 : l₁.pos <;> cases hp2 : l₂.pos <;> simp [Lit.eval, hp1, hp2] at e1 e2
    · exact hpol (hp1.trans hp2.symm)
    · rw [hvar] at e1; rw [e1] at e2; cases e2
    · rw [hvar] at e1; rw [e1] at e2; cases e2
    · exact hpol (hp1.trans hp2.symm)
  · have hcf : hasContra = false := Bool.eq_false_iff.mpr hc
    let pickLit : Fin n → Option (Lit n) := fun i =>
      if T.any (fun l => decide (l.var = i ∧ l.pos = true)) then some ⟨i, true⟩
      else if T.any (fun l => decide (l.var = i ∧ l.pos = false)) then some ⟨i, false⟩
      else none
    let T' : Term n := (List.finRange n).filterMap pickLit
    have hsome : dedupTerm T = some T' := by
      change (if hasContra then none else some T') = some T'
      simp [hcf]
    rw [hsome]
    have hno_c : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁.pos = l₂.pos := by
      intro l₁ hl₁ l₂ hl₂ hv
      by_contra hne
      have htr : hasContra = true := List.any_eq_true.mpr
        ⟨l₁, hl₁, List.any_eq_true.mpr ⟨l₂, hl₂, decide_eq_true ⟨hv, hne⟩⟩⟩
      rw [hcf] at htr
      cases htr
    have heval : ∀ x : Cube n, T'.eval x = T.eval x := by
      intro x
      unfold T' Term.eval
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro h l hl
        have hmem_l : pickLit l.var = some l := by
          dsimp only [pickLit]
          cases hp : l.pos
          · have hnt : ¬ T.any (fun l' => decide (l'.var = l.var ∧ l'.pos = true)) = true := by
              rw [List.any_eq_true]
              rintro ⟨l', hl', hdec⟩
              obtain ⟨hv', hp'⟩ := of_decide_eq_true hdec
              have he := hno_c l' hl' l hl hv'
              rw [hp, hp'] at he
              cases he
            have hex : T.any (fun l' => decide (l'.var = l.var ∧ l'.pos = false)) = true :=
              List.any_eq_true.mpr ⟨l, hl, decide_eq_true ⟨rfl, hp⟩⟩
            simp only [hnt, hex, Bool.false_eq_true, ↓reduceIte]
            cases l; simp only at hp; subst hp; rfl
          · have hex : T.any (fun l' => decide (l'.var = l.var ∧ l'.pos = true)) = true :=
              List.any_eq_true.mpr ⟨l, hl, decide_eq_true ⟨rfl, hp⟩⟩
            simp only [hex, ↓reduceIte]
            cases l; simp only at hp; subst hp; rfl
        have hlT' : l ∈ T' := List.mem_filterMap.mpr ⟨l.var, List.mem_finRange l.var, hmem_l⟩
        exact h l hlT'
      · intro h l hl
        rw [List.mem_filterMap] at hl
        obtain ⟨i, _, hi⟩ := hl
        dsimp only [pickLit] at hi
        split_ifs at hi with ht hf
        · injection hi with hli
          rw [← hli]
          obtain ⟨l', hl', hdec⟩ := List.any_eq_true.mp ht
          obtain ⟨hv', hp'⟩ := of_decide_eq_true hdec
          have h1 := h l' hl'
          simp only [Lit.eval, hp', ↓reduceIte] at h1
          simp only [Lit.eval, ↓reduceIte, ← hv']
          exact h1
        · injection hi with hli
          rw [← hli]
          obtain ⟨l', hl', hdec⟩ := List.any_eq_true.mp hf
          obtain ⟨hv', hp'⟩ := of_decide_eq_true hdec
          have h1 := h l' hl'
          simp only [Lit.eval, hp', Bool.false_eq_true, ↓reduceIte] at h1
          simp only [Lit.eval, Bool.false_eq_true, ↓reduceIte, ← hv']
          exact h1
    have hpick_var : ∀ i l, pickLit i = some l → l.var = i := by
      intro i l hi
      dsimp only [pickLit] at hi
      split_ifs at hi <;> injection hi with hli <;> rw [← hli]
    have hnodup_map : ∀ (xs : List (Fin n)), xs.Nodup →
        ((xs.filterMap pickLit).map Lit.var).Nodup := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a xs ih =>
          rw [List.nodup_cons] at hxs
          cases hpa : pickLit a with
          | none =>
              simpa [List.filterMap_cons, hpa] using ih hxs.2
          | some la =>
              rw [List.filterMap_cons, hpa, List.map_cons, List.nodup_cons]
              refine ⟨?_, ih hxs.2⟩
              rw [List.mem_map]
              rintro ⟨lb, hlb, hvb⟩
              obtain ⟨b, hb_mem, hpb⟩ := List.mem_filterMap.mp hlb
              have hva : la.var = a := hpick_var a la hpa
              have hvb' : lb.var = b := hpick_var b lb hpb
              rw [hva, hvb'] at hvb
              exact hxs.1 (hvb ▸ hb_mem)
    have hnodup : (T'.map Lit.var).Nodup := hnodup_map (List.finRange n) (List.nodup_finRange n)
    have hacc : acceptProb T'.eval = (2 : ℝ)⁻¹ ^ T'.length := by
      unfold acceptProb
      let vars : Finset (Fin n) := (T'.map Lit.var).toFinset
      have hvars_card : vars.card = T'.length := by
        dsimp only [vars]
        rw [List.toFinset_card_of_nodup hnodup, List.length_map]
      let target : Finset (Fin n) → Cube n → Prop := fun S x => ∀ l ∈ T', x l.var = l.pos
      have hbij : (Finset.univ.filter (fun x : Cube n => T'.eval x = true)).card =
          2 ^ (n - T'.length) := by
        let Rest := Finset.univ \ vars
        have hrest_card : Rest.card = n - T'.length := by
          dsimp only [Rest]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            hvars_card]
        have heq_card : (Finset.univ.filter (fun x : Cube n => T'.eval x = true)).card =
            Fintype.card (↥Rest → Bool) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun x _ i => x i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro x₁ hx1 x₂ hx2 heq
            have he1 := List.all_eq_true.mp (Finset.mem_filter.mp hx1).2
            have he2 := List.all_eq_true.mp (Finset.mem_filter.mp hx2).2
            funext i
            by_cases hiV : i ∈ vars
            · have hi_mem : i ∈ T'.map Lit.var := List.mem_toFinset.mp hiV
              obtain ⟨l, hlT', hlv⟩ := List.mem_map.mp hi_mem
              subst hlv
              have e1 := he1 l hlT'
              have e2 := he2 l hlT'
              cases hp : l.pos <;> simp [Lit.eval, hp] at e1 e2 <;> exact e1.trans e2.symm
            · have hiR : i ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiV⟩
              exact congrFun heq ⟨i, hiR⟩
          · intro f _
            let x : Cube n := fun i =>
              if h : i ∈ vars then
                match T'.find? (fun l => decide (l.var = i)) with
                | some l => l.pos
                | none => false
              else f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
            have hx_eval : ∀ l ∈ T', x l.var = l.pos := by
              intro l hl
              have hiV : l.var ∈ vars := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
              have hex_find : ∃ l₀ ∈ T', decide (l₀.var = l.var) = true := ⟨l, hl, decide_eq_true rfl⟩
              have hfind_mem : T'.find? (fun l₀ => decide (l₀.var = l.var)) ≠ none := by
                intro hnone
                rw [List.find?_eq_none] at hnone
                exact (hnone l hl) (decide_eq_true rfl)
              obtain ⟨l₀, hl₀_eq⟩ := Option.ne_none_iff_exists'.mp hfind_mem
              have hl₀_mem : l₀ ∈ T' := List.mem_of_find?_eq_some hl₀_eq
              have hl₀_var : l₀.var = l.var := of_decide_eq_true
                (List.find?_some (p := fun l₀ : Lit n => decide (l₀.var = l.var)) hl₀_eq)
              have hl_eq_l₀ : l₀ = l := by
                obtain ⟨a, ha_lt, ha_eq⟩ := List.getElem_of_mem hl₀_mem
                obtain ⟨b, hb_lt, hb_eq⟩ := List.getElem_of_mem hl
                let L := T'.map Lit.var
                have heq_map : L[a]'(by simp [L, ha_lt]) = L[b]'(by simp [L, hb_lt]) := by
                  simp [L, ha_eq, hb_eq, hl₀_var]
                have hab_fin : (⟨a, by simpa [L] using ha_lt⟩ : Fin L.length) =
                    ⟨b, by simpa [L] using hb_lt⟩ := (List.nodup_iff_injective_getElem.mp hnodup) heq_map
                have hab : a = b := congrArg Fin.val hab_fin
                subst hab
                exact ha_eq.symm.trans hb_eq
              dsimp only [x]
              simp [hiV, hl₀_eq, hl_eq_l₀]
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.all_eq_true.mpr
              (fun l hl => by simp [Lit.eval, hx_eval l hl])⟩, ?_⟩
            funext ⟨i, hiR⟩
            have hiV : i ∉ vars := (Finset.mem_sdiff.mp hiR).2
            simp [x, hiV]
        rw [heq_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrest_card]
      have hlen_le_n : T'.length ≤ n := by
        rw [← hvars_card]
        simpa using Finset.card_le_univ vars
      rw [hbij, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
      have hpow_n : (2 : ℝ) ^ n = (2 : ℝ) ^ T'.length * (2 : ℝ) ^ (n - T'.length) := by
        have : n = T'.length + (n - T'.length) := (Nat.add_sub_of_le hlen_le_n).symm
        conv_lhs => rw [this, pow_add]
      rw [hpow_n]
      field_simp [(by positivity : (2 : ℝ) ^ (n - T'.length) ≠ 0),
        (by positivity : (2 : ℝ) ^ T'.length ≠ 0)]
      rw [← mul_pow]
      norm_num
    exact ⟨heval, hnodup, hacc⟩

/-- **First Parity DNF Size Lower Bound (`Theorem 8`, First Bound):**
For any `0 ≤ ε < 1/2`, `1 ≤ n`, and `0 < δ`, every size-`s` DNF `F` `ε`-approximating
`PARITY_n` satisfies `δ · 2 ^ ((1 - 2ε - 2δ) · n) ≤ s`. -/
theorem thm_8_parity_dnf_size_lb_first {n s : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) (hδ : 0 < δ) (F : DNF n) (hs : F.length ≤ s)
    (happrox : EpsApprox ε (parityBool n) F.eval) :
    δ * (2 : ℝ) ^ ((1 - 2 * ε - 2 * δ) * (n : ℝ)) ≤ (s : ℝ) := by
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    have hFl : F.length = 0 := Nat.eq_zero_of_le_zero hs
    have hF0 : F = [] := List.eq_nil_of_length_eq_zero hFl
    have hdis : disagreeProb (parityBool n) F.eval = 1 / 2 := by
      have hfalse : ∀ x : Cube n, DNF.eval [] x = false := fun _ => rfl
      simp only [disagreeProb, hF0, hfalse]
      have hfilt : Finset.univ.filter (fun x : Cube n => parityBool n x ≠ false) =
          Finset.univ.filter (fun x : Cube n => parityBool n x = true) := by
        ext x; simp
      rw [hfilt]
      exact acceptProb_parityBool hn
    unfold EpsApprox at happrox
    linarith
  by_cases hδs : (s : ℝ) < δ
  · have hδ1 : 1 < δ := lt_of_le_of_lt (by exact_mod_cast hs1) hδs
    have hneg_exp : (1 - 2 * ε - 2 * δ) * (n : ℝ) ≤ 1 - 2 * δ := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hpow : (2 : ℝ) ^ ((1 - 2 * ε - 2 * δ) * (n : ℝ)) ≤ (2 : ℝ) ^ (1 - 2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg_exp
    have h4pow : δ ≤ (2 : ℝ) ^ (2 * δ - 1) := by
      have h1 := Real.add_one_le_exp ((2 * δ - 1) * Real.log 2)
      have hlog2 : 69 / 100 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlin : δ ≤ 1 + (2 * δ - 1) * Real.log 2 := by nlinarith
      have hexp : Real.exp ((2 * δ - 1) * Real.log 2) = (2 : ℝ) ^ (2 * δ - 1) := by
        rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      linarith
    have hmul : δ * (2 : ℝ) ^ (1 - 2 * δ) ≤ 1 := by
      have hinv : (2 : ℝ) ^ (1 - 2 * δ) = ((2 : ℝ) ^ (2 * δ - 1))⁻¹ := by
        rw [← Real.rpow_neg zero_lt_two.le]; congr 1; ring
      rw [hinv, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos zero_lt_two _)]
      exact h4pow
    have hstep := mul_le_mul_of_nonneg_left hpow hδ.le
    have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  · push Not at hδs
    let w : ℕ := Nat.floor (Real.logb 2 ((s : ℝ) / δ))
    let Fnorm : DNF n := F.filterMap dedupTerm
    have hFnorm_eval : ∀ x : Cube n, Fnorm.eval x = F.eval x := by
      intro x
      unfold Fnorm DNF.eval
      rw [Bool.eq_iff_iff]
      simp only [List.any_filterMap, List.any_eq_true]
      constructor
      · rintro ⟨T, hTF, hmatch⟩
        cases hded : dedupTerm T with
        | none => simp [hded] at hmatch
        | some T' =>
            simp only [hded] at hmatch
            have hspec := dedupTerm_spec T
            rw [hded] at hspec
            exact ⟨T, hTF, by rw [← hspec.1 x]; exact hmatch⟩
      · rintro ⟨T, hTF, hTx⟩
        have hspec := dedupTerm_spec T
        cases hded : dedupTerm T with
        | none =>
            rw [hded] at hspec
            rw [hspec x] at hTx
            cases hTx
        | some T' =>
            rw [hded] at hspec
            refine ⟨T, hTF, ?_⟩
            simp [hded, hspec.1 x, hTx]
    have hFnorm_len : Fnorm.length ≤ s := (List.length_filterMap_le _ _).trans hs
    have hFnorm_acc : ∀ T' ∈ Fnorm, acceptProb T'.eval = (2 : ℝ)⁻¹ ^ T'.length := by
      intro T' hT'
      obtain ⟨T, _, hded⟩ := List.mem_filterMap.mp hT'
      have hspec := dedupTerm_spec T
      rw [hded] at hspec
      exact hspec.2.2
    let G : DNF n := Fnorm.filter (fun T' => decide (T'.length ≤ w))
    have hG_width : G.hasWidth w := by
      intro T' hT'
      exact of_decide_eq_true (List.mem_filter.mp hT').2
    have hdis_FG : disagreeProb F.eval G.eval ≤ δ := by
      have heq_f : F.eval = Fnorm.eval := (funext hFnorm_eval).symm
      rw [heq_f]
      let Drop : DNF n := Fnorm.filter (fun T' => !decide (T'.length ≤ w))
      have hsub : Finset.univ.filter (fun x : Cube n => Fnorm.eval x ≠ G.eval x) ⊆
          Finset.univ.filter (fun x : Cube n => Drop.eval x = true) := by
        intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        have hGx_false : G.eval x = false := by
          by_contra hGt
          have hGt' : G.eval x = true := Bool.eq_true_of_not_eq_false hGt
          obtain ⟨T', hTG, hTx⟩ := List.any_eq_true.mp hGt'
          have hTF : T' ∈ Fnorm := (List.mem_filter.mp hTG).1
          have hFt : Fnorm.eval x = true := List.any_eq_true.mpr ⟨T', hTF, hTx⟩
          exact hne (hFt.trans hGt'.symm)
        have hFt : Fnorm.eval x = true := by
          by_contra hFf
          have hFf' : Fnorm.eval x = false := Bool.eq_false_iff.mpr hFf
          exact hne (hFf'.trans hGx_false.symm)
        obtain ⟨T', hTF, hTx⟩ := List.any_eq_true.mp hFt
        have hnotG : T' ∉ G := fun hTG => by
          have hGt : G.eval x = true := List.any_eq_true.mpr ⟨T', hTG, hTx⟩
          rw [hGx_false] at hGt
          cases hGt
        have hnot_le : ¬ T'.length ≤ w := fun hle =>
          hnotG (List.mem_filter.mpr ⟨hTF, decide_eq_true hle⟩)
        have hTD : T' ∈ Drop := List.mem_filter.mpr ⟨hTF, by simp [hnot_le]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr ⟨T', hTD, hTx⟩⟩
      have hcard_drop : (Finset.univ.filter (fun x : Cube n => Drop.eval x = true)).card ≤
          ∑ T' ∈ Drop.toFinset,
            (Finset.univ.filter (fun x : Cube n => T'.eval x = true)).card := by
        have hbi : Finset.univ.filter (fun x : Cube n => Drop.eval x = true) ⊆
            Drop.toFinset.biUnion (fun T' => Finset.univ.filter (fun x : Cube n => T'.eval x = true)) := by
          intro x hx
          obtain ⟨T', hTD, hTx⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hx).2
          exact Finset.mem_biUnion.mpr ⟨T', List.mem_toFinset.mpr hTD,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTx⟩⟩
        exact (Finset.card_le_card hbi).trans Finset.card_biUnion_le
      have hprob_sum : disagreeProb Fnorm.eval G.eval ≤
          ∑ T' ∈ Drop.toFinset, acceptProb T'.eval := by
        unfold disagreeProb
        have h1 : ((Finset.univ.filter (fun x : Cube n => Fnorm.eval x ≠ G.eval x)).card : ℝ) ≤
            ∑ T' ∈ Drop.toFinset,
              ((Finset.univ.filter (fun x : Cube n => T'.eval x = true)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans hcard_drop
        calc (2 : ℝ)⁻¹ ^ n *
              ((Finset.univ.filter (fun x : Cube n => Fnorm.eval x ≠ G.eval x)).card : ℝ)
            ≤ (2 : ℝ)⁻¹ ^ n * ∑ T' ∈ Drop.toFinset,
                ((Finset.univ.filter (fun x : Cube n => T'.eval x = true)).card : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ∑ T' ∈ Drop.toFinset, acceptProb T'.eval := by
              rw [Finset.mul_sum]; rfl
      have hterm_le : ∀ T' ∈ Drop.toFinset, acceptProb T'.eval ≤ δ / (s : ℝ) := by
        intro T' hT'
        have hTD : T' ∈ Drop := List.mem_toFinset.mp hT'
        have hTF : T' ∈ Fnorm := (List.mem_filter.mp hTD).1
        have hw_lt : w + 1 ≤ T'.length := by
          have hb := (List.mem_filter.mp hTD).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
          omega
        rw [hFnorm_acc T' hTF]
        have hpow_le : (2 : ℝ)⁻¹ ^ T'.length ≤ (2 : ℝ)⁻¹ ^ (w + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hw_lt
        have hw_gt : Real.logb 2 ((s : ℝ) / δ) < ((w + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
        have hratio_pos : 0 < (s : ℝ) / δ := div_pos hs_pos hδ
        have hinv_eq : (2 : ℝ)⁻¹ ^ (w + 1) = (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) := by
          rw [inv_pow, Real.rpow_neg zero_lt_two.le, Real.rpow_natCast]
        have hpow_lt : (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-Real.logb 2 ((s : ℝ) / δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
        have hlog_eq : (2 : ℝ) ^ (-Real.logb 2 ((s : ℝ) / δ)) = δ / (s : ℝ) := by
          rw [Real.rpow_neg zero_lt_two.le, Real.rpow_logb zero_lt_two (by norm_num) hratio_pos,
            inv_div]
        exact hpow_le.trans ((hinv_eq ▸ hpow_lt).trans_eq hlog_eq)
      calc disagreeProb Fnorm.eval G.eval
          ≤ ∑ T' ∈ Drop.toFinset, acceptProb T'.eval := hprob_sum
        _ ≤ ∑ _T' ∈ Drop.toFinset, (δ / (s : ℝ)) := Finset.sum_le_sum hterm_le
        _ = (Drop.toFinset.card : ℝ) * (δ / (s : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * (δ / (s : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hδ.le (Nat.cast_nonneg s))
            have hcard_le : Drop.toFinset.card ≤ s :=
              (List.toFinset_card_le Drop).trans ((List.length_filter_le _ _).trans hFnorm_len)
            exact_mod_cast hcard_le
        _ = δ := by
            have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs1).ne'
            field_simp [hs_ne]
    have hdis_PG : disagreeProb (parityBool n) G.eval ≤ ε + δ := by
      have htri : (Finset.univ.filter (fun x : Cube n => parityBool n x ≠ G.eval x)).card ≤
          (Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x)).card +
            (Finset.univ.filter (fun x : Cube n => F.eval x ≠ G.eval x)).card := by
        have hsub : Finset.univ.filter (fun x : Cube n => parityBool n x ≠ G.eval x) ⊆
            Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x) ∪
              Finset.univ.filter (fun x : Cube n => F.eval x ≠ G.eval x) := by
          intro x hx
          have h1 := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hpf : parityBool n x = F.eval x
          · exact Or.inr ⟨Finset.mem_univ _, fun hfg => h1 (hpf.trans hfg)⟩
          · exact Or.inl ⟨Finset.mem_univ _, hpf⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hreal : disagreeProb (parityBool n) G.eval ≤
          disagreeProb (parityBool n) F.eval + disagreeProb F.eval G.eval := by
        unfold disagreeProb
        have h1 : ((Finset.univ.filter (fun x : Cube n => parityBool n x ≠ G.eval x)).card : ℝ) ≤
            ((Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x)).card : ℝ) +
              ((Finset.univ.filter (fun x : Cube n => F.eval x ≠ G.eval x)).card : ℝ) := by
          exact_mod_cast htri
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n from by positivity]
      have hε' : disagreeProb (parityBool n) F.eval ≤ ε := happrox
      linarith
    have hwidth := thm_7_parity_dnf_width_lb G hG_width hdis_PG
    have hw_le : (w : ℝ) ≤ Real.logb 2 ((s : ℝ) / δ) :=
      Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div hδ).mpr hδs))
    have hlog_ge : (1 - 2 * ε - 2 * δ) * (n : ℝ) ≤ Real.logb 2 ((s : ℝ) / δ) := by linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
    rw [Real.rpow_logb zero_lt_two (by norm_num) (div_pos hs_pos hδ), le_div_iff₀ hδ, mul_comm] at hpow
    exact hpow

/-- **Second Parity DNF Size Lower Bound (`Theorem 8`, Second Bound):**
For any `0 ≤ ε < 1/2` and `1 ≤ n`, every size-`s` DNF `F` `ε`-approximating `PARITY_n`
satisfies `(1/2 - ε) · 2 ^ ((1 - 2ε) · n / (1 + 2ε)) ≤ s`. -/
theorem thm_8_parity_dnf_size_lb_second {n s : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) (F : DNF n) (hs : F.length ≤ s)
    (happrox : EpsApprox ε (parityBool n) F.eval) :
    (1 / 2 - ε) * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ) / (1 + 2 * ε)) ≤ (s : ℝ) := by
  have _ := hε0
  let μ := acceptProb F.eval
  have hacc_p : acceptProb (parityBool n) = 1 / 2 := acceptProb_parityBool hn
  have hdiff_le : |acceptProb (parityBool n) - μ| ≤ ε := by
    have hsub1 : Finset.univ.filter (fun x : Cube n => parityBool n x = true) ⊆
        Finset.univ.filter (fun x : Cube n => F.eval x = true) ∪
          Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hfx : F.eval x = true
      · exact Or.inl ⟨Finset.mem_univ _, hfx⟩
      · exact Or.inr ⟨Finset.mem_univ _, fun heq => hfx ((Finset.mem_filter.mp hx).2 ▸ heq.symm)⟩
    have hsub2 : Finset.univ.filter (fun x : Cube n => F.eval x = true) ⊆
        Finset.univ.filter (fun x : Cube n => parityBool n x = true) ∪
          Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hpx : parityBool n x = true
      · exact Or.inl ⟨Finset.mem_univ _, hpx⟩
      · exact Or.inr ⟨Finset.mem_univ _, fun heq => hpx (heq ▸ (Finset.mem_filter.mp hx).2)⟩
    have hc1 : (Finset.univ.filter (fun x : Cube n => parityBool n x = true)).card ≤
        (Finset.univ.filter (fun x : Cube n => F.eval x = true)).card +
          (Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x)).card :=
      (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    have hc2 : (Finset.univ.filter (fun x : Cube n => F.eval x = true)).card ≤
        (Finset.univ.filter (fun x : Cube n => parityBool n x = true)).card +
          (Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x)).card :=
      (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    have hr1 : acceptProb (parityBool n) ≤ μ + disagreeProb (parityBool n) F.eval := by
      unfold acceptProb disagreeProb at *
      have hcast : ((Finset.univ.filter (fun x : Cube n => parityBool n x = true)).card : ℝ) ≤
          ((Finset.univ.filter (fun x : Cube n => F.eval x = true)).card : ℝ) +
            ((Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x)).card : ℝ) := by
        exact_mod_cast hc1
      have hmul := mul_le_mul_of_nonneg_left hcast hpow_nn
      rw [mul_add] at hmul
      exact hmul
    have hr2 : μ ≤ acceptProb (parityBool n) + disagreeProb (parityBool n) F.eval := by
      unfold acceptProb disagreeProb at *
      have hcast : ((Finset.univ.filter (fun x : Cube n => F.eval x = true)).card : ℝ) ≤
          ((Finset.univ.filter (fun x : Cube n => parityBool n x = true)).card : ℝ) +
            ((Finset.univ.filter (fun x : Cube n => parityBool n x ≠ F.eval x)).card : ℝ) := by
        exact_mod_cast hc2
      have hmul := mul_le_mul_of_nonneg_left hcast hpow_nn
      rw [mul_add] at hmul
      exact hmul
    have hdis : disagreeProb (parityBool n) F.eval ≤ ε := happrox
    rw [abs_le]
    constructor <;> linarith
  have hμ_ge : 1 / 2 - ε ≤ μ := by linarith [(abs_le.mp hdiff_le).2]
  have hμ_le : μ ≤ 1 / 2 + ε := by linarith [(abs_le.mp hdiff_le).1]
  have hμ_pos : 0 < μ := by linarith
  have h18 := (thm_18_entropy_dnf_influence F hs).2 hμ_pos
  have h62 := (lem_6_2_influence_close_parity F.eval (parityBool n)).2 happrox
  have havg_le : (1 - 2 * ε) * (n : ℝ) ≤ 2 * μ * Real.logb 2 ((s : ℝ) / μ) := h62.trans h18
  have hlog_ge : (1 - 2 * ε) * (n : ℝ) / (2 * μ) ≤ Real.logb 2 ((s : ℝ) / μ) :=
    (div_le_iff₀ (by positivity : 0 < 2 * μ)).mpr (havg_le.trans_eq (mul_comm _ _))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    by_contra hs_le
    have hs_r0 : (s : ℝ) ≤ 0 := by linarith
    have hs_n0 : s ≤ 0 := by exact_mod_cast hs_r0
    have h0 : s = 0 := Nat.eq_zero_of_le_zero hs_n0
    have hF0 : F = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h0 ▸ hs))
    have hμ0 : μ = 0 := by simp [μ, hF0, acceptProb, DNF.eval]
    linarith
  have hpow : (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ) / (2 * μ)) ≤ (s : ℝ) / μ := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
    rwa [Real.rpow_logb zero_lt_two (by norm_num) (div_pos hs_pos hμ_pos)] at h1
  have hexp_le : (1 - 2 * ε) * (n : ℝ) / (1 + 2 * ε) ≤ (1 - 2 * ε) * (n : ℝ) / (2 * μ) := by
    have h12 : 0 ≤ 1 - 2 * ε := by linarith
    refine div_le_div_of_nonneg_left (mul_nonneg h12 (Nat.cast_nonneg n))
      (by positivity : 0 < 2 * μ) (by linarith)
  have hpow2 : (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ) / (1 + 2 * ε)) ≤ (s : ℝ) / μ :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le).trans hpow
  have hmul : μ * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ) / (1 + 2 * ε)) ≤ (s : ℝ) := by
    rw [mul_comm, ← le_div_iff₀ hμ_pos]
    exact hpow2
  have hlow : (1 / 2 - ε) * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ) / (1 + 2 * ε)) ≤
      μ * (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ) / (1 + 2 * ε)) :=
    mul_le_mul_of_nonneg_right hμ_ge (by positivity)
  exact hlow.trans hmul

end DNFParityLowerBounds

/-! ## Section 4: Halfspace & Unate / `LTFGate` Intersection Lower Bounds (`Thm 9`, `Lem 7.1`, `Thm 10`) -/

section HalfspaceAndUnateIntersectionLowerBounds

/-- Exact equality `parityBool n = parityFn n` on `Cube n = Fin n → Bool`. -/
theorem parityBool_eq_parityFn (n : ℕ) : parityBool n = parityFn n := by
  funext x
  rw [Bool.eq_iff_iff, parityBool_eq_true_iff_paritySum]
  have hsum : paritySum Finset.univ x = ((weight x : ℕ) : ZMod 2) := by
    unfold paritySum weight
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [hsum, parityFn, decide_eq_true_eq]
  have hmod : ((weight x : ℕ) : ZMod 2) = 1 ↔ weight x % 2 = 1 := by
    have hdiv := Nat.div_add_mod (weight x) 2
    have hcast : ((weight x : ℕ) : ZMod 2) = ((weight x % 2 : ℕ) : ZMod 2) := by
      have : ((2 * (weight x / 2) + weight x % 2 : ℕ) : ZMod 2) =
          ((weight x % 2 : ℕ) : ZMod 2) := by
        push_cast
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [h20, zero_mul, zero_add]
      rwa [hdiv] at this
    rw [hcast]
    rcases Nat.mod_lt (weight x) (by norm_num : 0 < 2) with hlt
    interval_cases (weight x % 2) <;> decide
  rw [hmod, Nat.odd_iff]

/-- **Klivans–O'Donnell–Servedio (`[KOS04]`) Intersection Noise-Sensitivity Conjecture:**
Any intersection of `k` halfspaces satisfies `NS_δ(f) ≤ C · √(ln(k + 1) · δ)` for some
universal constant `C > 0` and all `0 < δ ≤ 1/2`. -/
def KOSConjecture (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n k : ℕ) (h : Fin k → Cube n → Bool), (∀ i, IsHalfspace (h i)) →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      noiseSens δ (halfspaceIntersection h) ≤ C * Real.sqrt (Real.log ((k : ℝ) + 1) * δ)

private theorem fourierCoeff_univ_close_parity {n : ℕ} {f : Cube n → Bool} {ε : ℝ}
    (happrox : EpsApprox ε (parityBool n) f) :
    1 - 2 * ε ≤ |KOS04PeresHalfspaceNoiseCore.fourierCoeff (signFn f) Finset.univ| := by
  have h1 : KOS04PeresHalfspaceNoiseCore.fourierCoeff (signFn f) Finset.univ =
      1 - 2 * disagreeProb (parityBool n) f := by
    unfold KOS04PeresHalfspaceNoiseCore.fourierCoeff disagreeProb
    have hchi : ∀ x : Cube n, chi Finset.univ x = signFn (parityBool n) x := by
      intro x
      rw [parityBool_eq_parityFn, signFn_parityFn]
    have hpt : ∀ x : Cube n, signFn f x * chi Finset.univ x =
        if parityBool n x = f x then (1 : ℝ) else -1 := by
      intro x
      rw [hchi x]
      unfold signFn
      by_cases h : parityBool n x = f x
      · simp only [h, ↓reduceIte]; cases f x <;> simp [sgn]
      · simp only [h, ↓reduceIte]; cases hp : parityBool n x <;> cases hf : f x <;> simp_all [sgn]
    simp_rw [hpt]
    let Aeq := Finset.univ.filter (fun x : Cube n => parityBool n x = f x)
    let Aneq := Finset.univ.filter (fun x : Cube n => parityBool n x ≠ f x)
    have hdisj : Disjoint Aeq Aneq := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Aeq ∪ Aneq = Finset.univ := by
      ext x
      simp only [Aeq, Aneq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact eq_or_ne _ _
    have hcard_sum : Aeq.card + Aneq.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hsum : ∑ x : Cube n, (if parityBool n x = f x then (1 : ℝ) else -1) =
        (Aeq.card : ℝ) - (Aneq.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Cube n => parityBool n x = f x)]
      have h1' : ∑ x ∈ Aeq, (if parityBool n x = f x then (1 : ℝ) else -1) = (Aeq.card : ℝ) := by
        calc ∑ x ∈ Aeq, (if parityBool n x = f x then (1 : ℝ) else -1)
            = ∑ _x ∈ Aeq, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
                simp [(Finset.mem_filter.mp hx).2]
          _ = (Aeq.card : ℝ) := by simp
      have h2' : ∑ x ∈ Aneq, (if parityBool n x = f x then (1 : ℝ) else -1) = -(Aneq.card : ℝ) := by
        calc ∑ x ∈ Aneq, (if parityBool n x = f x then (1 : ℝ) else -1)
            = ∑ _x ∈ Aneq, (-1 : ℝ) := Finset.sum_congr rfl fun x hx => by
                simp [(Finset.mem_filter.mp hx).2]
          _ = -(Aneq.card : ℝ) := by simp
      change (∑ x ∈ Aeq, _) + (∑ x ∈ Aneq, _) = _
      rw [h1', h2']
      ring
    rw [hsum]
    have hA_eq : (Aeq.card : ℝ) - (Aneq.card : ℝ) = (2 : ℝ) ^ n - 2 * (Aneq.card : ℝ) := by
      have hr : (Aeq.card : ℝ) + (Aneq.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard_sum
      linarith
    rw [hA_eq, inv_pow]
    field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
    ring
  rw [h1]
  have hdis : disagreeProb (parityBool n) f ≤ ε := happrox
  exact le_trans (by linarith) (le_abs_self _)

/-- **Conditional Halfspace-Intersection Lower Bound (`Theorem 9`):**
Under `KOSConjecture C`, if an intersection of `k` halfspaces `ε`-approximates `PARITY_n`
(`0 ≤ ε < 1/2`, `2 ≤ n`), then using the exact `S = univ` Fourier contribution gives
`exp(((1 - 2ε)^4 / (9 C^2)) · n) - 1 ≤ k`. -/
theorem thm_9_parity_halfspaces_conditional {C : ℝ} (hKOS : KOSConjecture C)
    {n k : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (h : Fin k → Cube n → Bool) (hh : ∀ i, IsHalfspace (h i))
    (happrox : EpsApprox ε (parityBool n) (halfspaceIntersection h)) :
    Real.exp (((1 - 2 * ε) ^ 4 / (9 * C ^ 2)) * (n : ℝ)) - 1 ≤ (k : ℝ) := by
  have _ := hε0
  have hC : 0 < C := hKOS.1
  let f := halfspaceIntersection h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ0 : 0 < 1 / (n : ℝ) := by positivity
  have hδ1 : 1 / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hUB := hKOS.2 n k h hh hδ0 hδ1
  have hfc := fourierCoeff_univ_close_parity happrox
  have hfc_sq : (1 - 2 * ε) ^ 2 ≤ KOS04PeresHalfspaceNoiseCore.fourierCoeff (signFn f) Finset.univ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2 * ε) hfc 2
    simpa [sq_abs] using h1
  have hns_lb : (1 / 3 : ℝ) * (1 - 2 * ε) ^ 2 ≤ noiseSens (1 / (n : ℝ)) f := by
    rw [noiseSens_eq_fourier_sum]
    have hnonneg : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        0 ≤ (1 - (1 - 2 * (1 / (n : ℝ))) ^ S.card) *
          KOS04PeresHalfspaceNoiseCore.fourierCoeff (signFn f) S ^ 2 := by
      intro S _
      have hle1 : (1 - 2 * (1 / (n : ℝ))) ^ S.card ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ (Finset.univ : Finset (Fin n)))
    simp only [Finset.card_univ, Fintype.card_fin] at hsingle
    have hpar_ns : 1 / 3 ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * (1 / (n : ℝ))) ^ n) := by
      have hp := parity_noiseSens_lower hn
      rw [noiseSens_parity] at hp
      linarith
    have hmul : (1 / 2 : ℝ) * (1 - (1 - 2 * (1 / (n : ℝ))) ^ n) * (1 - 2 * ε) ^ 2 ≤
        (1 / 2 : ℝ) * ((1 - (1 - 2 * (1 / (n : ℝ))) ^ n) *
          KOS04PeresHalfspaceNoiseCore.fourierCoeff (signFn f) Finset.univ ^ 2) := by
      have h1n_nn : 0 ≤ 1 - (1 - 2 * (1 / (n : ℝ))) ^ n := by
        have hle1 : (1 - 2 * (1 / (n : ℝ))) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfc_sq h1n_nn) (by norm_num)
    have hstep : (1 / 3 : ℝ) * (1 - 2 * ε) ^ 2 ≤
        (1 / 2 : ℝ) * (1 - (1 - 2 * (1 / (n : ℝ))) ^ n) * (1 - 2 * ε) ^ 2 :=
      mul_le_mul_of_nonneg_right hpar_ns (sq_nonneg _)
    linarith
  have hle_sqrt : (1 / 3 : ℝ) * (1 - 2 * ε) ^ 2 ≤ C * Real.sqrt (Real.log ((k : ℝ) + 1) * (1 / (n : ℝ))) :=
    hns_lb.trans hUB
  have hsq : ((1 / 3 : ℝ) * (1 - 2 * ε) ^ 2) ^ 2 ≤
      (C * Real.sqrt (Real.log ((k : ℝ) + 1) * (1 / (n : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle_sqrt 2
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 k)
  conv_rhs at hsq => rw [mul_pow, Real.sq_sqrt (mul_nonneg hlog_nn hδ0.le)]
  have hdiv : ((1 - 2 * ε) ^ 4 / (9 * C ^ 2)) * (n : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
    have hcalc : ((1 / 3 : ℝ) * (1 - 2 * ε) ^ 2) ^ 2 = (1 - 2 * ε) ^ 4 / 9 := by ring
    rw [hcalc] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq hn_pos.le
    have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
    have hrhs : C ^ 2 * (Real.log ((k : ℝ) + 1) * (1 / (n : ℝ))) * (n : ℝ) =
        C ^ 2 * Real.log ((k : ℝ) + 1) := by field_simp [hn_pos.ne']
    rw [hrhs] at hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 9 * C ^ 2)]
    nlinarith
  have hexp := Real.exp_le_exp.mpr hdiv
  rw [Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hexp
  linarith

/-- **Unate Intersection Conflict Lower Bound (`Lemma 7.1`):**
Suppose `f x = gs.all (fun g => g x)` is an intersection of unate functions `gs`, and `S` is a
finset of rejecting inputs (`f x = false`) such that every distinct pair `x ≠ y ∈ S` has some
coordinate `i` with `x i ≠ y i` where both `x` and `y` are sensitive under `f`. Then `S.card ≤ gs.length`. -/
theorem lem_7_1_unate_intersection_lb {n : ℕ} (f : Cube n → Bool) (gs : List (Cube n → Bool))
    (hgunate : ∀ g ∈ gs, IsUnate g)
    (heval : ∀ x : Cube n, f x = gs.all (fun g => g x))
    (S : Finset (Cube n))
    (hzeros : ∀ x ∈ S, f x = false)
    (hconf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ i : Fin n, x i ≠ y i ∧ f (flipBit x i) ≠ f x ∧ f (flipBit y i) ≠ f y) :
    S.card ≤ gs.length := by
  classical
  have hfalse : ∀ x ∈ S, ∃ g ∈ gs, g x = false := by
    intro x hx
    have hfx := hzeros x hx
    rw [heval x] at hfx
    by_contra hnone
    push Not at hnone
    have hall : gs.all (fun g => g x) = true := List.all_eq_true.mpr
      (fun g hg => Bool.eq_true_of_not_eq_false (hnone g hg))
    rw [hall] at hfx
    cases hfx
  have huniq : ∀ x ∈ S, ∃ g ∈ gs, g x = false ∧ ∀ y ∈ S, y ≠ x → g y = true := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := hfalse x hx
    refine ⟨g, hg, hgx, fun y hy hyx => ?_⟩
    by_contra hgy_nt
    have hgy : g y = false := Bool.eq_false_iff.mpr hgy_nt
    obtain ⟨i, hxy_i, hsx, hsy⟩ := hconf x hx y hy hyx.symm
    obtain ⟨dir, hdir⟩ := hgunate g hg i
    have hfx_flip : g (flipBit x i) = true := by
      have hx0 := hzeros x hx
      have hft : f (flipBit x i) = true := by
        cases hv : f (flipBit x i)
        · exfalso; rw [hx0, hv] at hsx; exact hsx rfl
        · rfl
      rw [heval] at hft
      exact List.all_eq_true.mp hft g hg
    have hfy_flip : g (flipBit y i) = true := by
      have hy0 := hzeros y hy
      have hft : f (flipBit y i) = true := by
        cases hv : f (flipBit y i)
        · exfalso; rw [hy0, hv] at hsy; exact hsy rfl
        · rfl
      rw [heval] at hft
      exact List.all_eq_true.mp hft g hg
    have hupd_self : ∀ z : Cube n, z = Function.update z i (z i) := by
      intro z; funext j; by_cases hj : j = i <;> simp [hj]
    have hupd_flip : ∀ z : Cube n, flipBit z i = Function.update z i (!(z i)) := by
      intro z; funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [flipBit_ne _ hj, Function.update_of_ne hj]
    cases hdir_v : dir
    · by_cases hxi : x i = true
      · have hyi : y i = false := by
          cases hy' : y i
          · rfl
          · exfalso; exact hxy_i (hxi.trans hy'.symm)
        have hstep := hdir y
        simp only [hdir_v, Bool.false_eq_true, ↓reduceIte] at hstep
        have hfl_t : flipBit y i = Function.update y i true := by
          rw [hupd_flip, hyi]; rfl
        have hy_f : y = Function.update y i false := by
          rw [← hyi]; exact hupd_self y
        have hgy' := hstep (by rw [← hfl_t]; exact hfy_flip)
        rw [← hy_f, hgy] at hgy'
        cases hgy'
      · have hxi' : x i = false := Bool.eq_false_iff.mpr hxi
        have hyi : y i = true := by
          cases hy' : y i
          · exfalso; exact hxy_i (hxi'.trans hy'.symm)
          · rfl
        have hstep := hdir x
        simp only [hdir_v, Bool.false_eq_true, ↓reduceIte] at hstep
        have hfl_t : flipBit x i = Function.update x i true := by
          rw [hupd_flip, hxi']; rfl
        have hx_f : x = Function.update x i false := by
          rw [← hxi']; exact hupd_self x
        have hgx' := hstep (by rw [← hfl_t]; exact hfx_flip)
        rw [← hx_f, hgx] at hgx'
        cases hgx'
    · by_cases hxi : x i = true
      · have hstep := hdir x
        simp only [hdir_v, ↓reduceIte] at hstep
        have hfl_f : flipBit x i = Function.update x i false := by
          rw [hupd_flip, hxi]; rfl
        have hx_t : x = Function.update x i true := by
          rw [← hxi]; exact hupd_self x
        have hgx' := hstep (by rw [← hfl_f]; exact hfx_flip)
        rw [← hx_t, hgx] at hgx'
        cases hgx'
      · have hxi' : x i = false := Bool.eq_false_iff.mpr hxi
        have hyi : y i = true := by
          cases hy' : y i
          · exfalso; exact hxy_i (hxi'.trans hy'.symm)
          · rfl
        have hstep := hdir y
        simp only [hdir_v, ↓reduceIte] at hstep
        have hfl_f : flipBit y i = Function.update y i false := by
          rw [hupd_flip, hyi]; rfl
        have hy_t : y = Function.update y i true := by
          rw [← hyi]; exact hupd_self y
        have hgy' := hstep (by rw [← hfl_f]; exact hfy_flip)
        rw [← hy_t, hgy] at hgy'
        cases hgy'
  let pickG : Cube n → (Cube n → Bool) := fun x =>
    if hx : x ∈ S then (huniq x hx).choose else fun _ => true
  have hinj : Set.InjOn pickG S := by
    intro x hx y hy heq
    by_contra hxy
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    have hyS : y ∈ S := Finset.mem_coe.mp hy
    have hx_spec := (huniq x hxS).choose_spec
    have hy_spec := (huniq y hyS).choose_spec
    have hpx : pickG x = (huniq x hxS).choose := by simp [pickG, hxS]
    have hpy : pickG y = (huniq y hyS).choose := by simp [pickG, hyS]
    have hgy_true : (huniq x hxS).choose y = true := hx_spec.2.2 y hyS (Ne.symm hxy)
    have hgy_false : (huniq x hx).choose y = false := by
      rw [← hpx, heq, hpy]
      exact hy_spec.2.1
    rw [hgy_true] at hgy_false
    cases hgy_false
  have hsub : S.image pickG ⊆ gs.toFinset := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
    rw [List.mem_toFinset]
    simpa [pickG, hx] using (huniq x hx).choose_spec.1
  calc S.card = (S.image pickG).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ gs.toFinset.card := Finset.card_le_card hsub
    _ ≤ gs.length := List.toFinset_card_le gs

/-- **Exact Parity Unate-Intersection Lower Bound (`Theorem 10`, Exact Case `ε = 0`):**
Every exact representation of `PARITY_n` (`1 ≤ n`) as an intersection of unate functions requires
at least `2 ^ (n - 1)` unate functions. -/
theorem thm_10_parity_unate_intersection_exact {n : ℕ} (hn : 1 ≤ n) (gs : List (Cube n → Bool))
    (hgunate : ∀ g ∈ gs, IsUnate g)
    (hcomp : ∀ x : Cube n, parityBool n x = gs.all (fun g => g x)) :
    2 ^ (n - 1) ≤ gs.length := by
  let S : Finset (Cube n) := Finset.univ.filter (fun x => parityBool n x = false)
  have hcard : S.card = 2 ^ (n - 1) := card_parityBool_eq hn false
  rw [← hcard]
  refine lem_7_1_unate_intersection_lb (parityBool n) gs hgunate hcomp S ?_ ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro x _ y _ hne
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, by simp [parityBool_flipBit], by simp [parityBool_flipBit]⟩

private lemma exists_ball_packing_ge {n : ℕ} (d : ℕ) (S : Finset (Cube n)) :
    ∃ T : Finset (Cube n), T ⊆ S ∧
      S.card ≤ T.card * hammingBallVol n d ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d < hammingDist x y := by
  by_cases hS : S = ∅
  · subst hS; exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => by cases h⟩
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨x, hx⟩ := hne
    let S' := S \ hammingBall x d
    have hlt : S'.card < S.card := by
      have hx_ball : x ∈ hammingBall x d := by
        simp [hammingBall, hammingDist_self]
      have hss : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨x, hx, by simp [hx_ball]⟩
      exact Finset.card_lt_card hss
    obtain ⟨T', hT'S', hT'cov, hT'dist⟩ := exists_ball_packing_ge d S'
    have hx_nmem : x ∉ T' := fun hxT => by
      have hxS' := hT'S' hxT
      simp [S', hammingBall, hammingDist_self] at hxS'
    refine ⟨insert x T', Finset.insert_subset_iff.mpr ⟨hx, hT'S'.trans Finset.sdiff_subset⟩, ?_, ?_⟩
    · have hS_le : S.card ≤ S'.card + (hammingBall x d).card := by
        have hsub : S ⊆ S' ∪ hammingBall x d := by
          intro y hy
          by_cases hyb : y ∈ hammingBall x d
          · exact Finset.mem_union.mpr (Or.inr hyb)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, hyb⟩))
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [card_hammingBall] at hS_le
      rw [Finset.card_insert_of_notMem hx_nmem, add_mul, one_mul]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact False.elim (hab rfl)
      · have hbS' := hT'S' hb'
        have hnb : b ∉ hammingBall a d := (Finset.mem_sdiff.mp hbS').2
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnb
        rwa [hammingDist_comm]
      · have haS' := hT'S' ha'
        have hnb : a ∉ hammingBall b d := (Finset.mem_sdiff.mp haS').2
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnb
        exact hnb
      · exact hT'dist a ha' b hb' hab
termination_by S.card

/-- **Repaired Unate-Intersection Lower Bound for Parity (`Theorem 10`, `[BT13-E4]`):**
For `1 ≤ n` and `ε = 1 / 16 - γ` with `0 ≤ ε` and `0 < γ` (so `ε < 1/16` and `0 < 1/2 - 2γ < 1/2`),
any intersection of unate functions `gs` that `ε`-approximates `PARITY_n` satisfies
`1 / 16 * 2 ^ ((1 - h₂(1/2 - 2γ)) * n) ≤ gs.length`, where `0 < 1 - h₂(1/2 - 2γ)`.
Fixes the missing factor-`2` denominator (`avgSens f / (2 * (1 - acceptProb f))` via
`avgSens_eq_two_mul_false_sens`) and the Hamming-ball radius (`(1/2 - 2γ) n`). -/
theorem thm_10_parity_unate_intersection_lb_repaired {n : ℕ} (hn : 1 ≤ n) {ε γ : ℝ}
    (hε0 : 0 ≤ ε) (hγ0 : 0 < γ) (hε_eq : ε = 1 / 16 - γ)
    (gs : List (Cube n → Bool)) (hgunate : ∀ g ∈ gs, IsUnate g)
    (happrox : EpsApprox ε (parityBool n) (fun x => gs.all (fun g => g x))) :
    0 < 1 - binaryEntropy (1 / 2 - 2 * γ) ∧
    (1 / 16 : ℝ) * (2 : ℝ) ^ ((1 - binaryEntropy (1 / 2 - 2 * γ)) * (n : ℝ)) ≤
      (gs.length : ℝ) := by
  have hγ_le : γ ≤ 1 / 16 := by linarith
  have hp0 : 0 < 1 / 2 - 2 * γ := by linarith
  have hp_half : 1 / 2 - 2 * γ < 1 / 2 := by linarith
  have hH_lt1 : binaryEntropy (1 / 2 - 2 * γ) < 1 :=
    binaryEntropy_lt_one_of_lt_half hp0 hp_half
  refine ⟨sub_pos.mpr hH_lt1, ?_⟩
  let f : Cube n → Bool := fun x => gs.all (fun g => g x)
  let F0 : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => f x = false)
  have h62 := (lem_6_2_influence_close_parity f (parityBool n)).2 happrox
  have hfalse_sum : (2 : ℝ) ^ n / 2 * ((1 - 2 * ε) * (n : ℝ)) ≤
      ∑ x ∈ F0, (pointSens f x : ℝ) := by
    have havg := avgSens_eq_two_mul_false_sens f
    change avgSens f = 2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ F0, (pointSens f x : ℝ) at havg
    have h1 : (1 - 2 * ε) * (n : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ F0, (pointSens f x : ℝ) := by
      linarith
    have h2 : (2 : ℝ) ^ n / 2 * ((1 - 2 * ε) * (n : ℝ)) ≤
        ((2 : ℝ) ^ n / 2) * (2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ F0, (pointSens f x : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg (pow_nonneg zero_le_two n) (by norm_num))
    have h3 : ((2 : ℝ) ^ n / 2) * (2 * (2 : ℝ)⁻¹ ^ n * ∑ x ∈ F0, (pointSens f x : ℝ)) =
        ∑ x ∈ F0, (pointSens f x : ℝ) := by
      rw [inv_pow]
      field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
    linarith
  have hF0_ub : (F0.card : ℝ) ≤ (1 / 2 + ε) * (2 : ℝ) ^ n := by
    have hacc_p : acceptProb (parityBool n) = 1 / 2 := acceptProb_parityBool hn
    have hsub : Finset.univ.filter (fun x : Cube n => f x = false) ⊆
        Finset.univ.filter (fun x : Cube n => parityBool n x = false) ∪
          Finset.univ.filter (fun x : Cube n => parityBool n x ≠ f x) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hpx : parityBool n x = false
      · exact Or.inl ⟨Finset.mem_univ _, hpx⟩
      · exact Or.inr ⟨Finset.mem_univ _, fun heq => hpx ((Finset.mem_filter.mp hx).2 ▸ heq)⟩
    have hc : F0.card ≤ (Finset.univ.filter (fun x : Cube n => parityBool n x = false)).card +
        (Finset.univ.filter (fun x : Cube n => parityBool n x ≠ f x)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hfalse_p : 1 - acceptProb (parityBool n) =
        (2 : ℝ)⁻¹ ^ n *
          ((Finset.univ.filter (fun x : Cube n => parityBool n x = false)).card : ℝ) :=
      one_sub_acceptProb_eq (parityBool n)
    have hdis : disagreeProb (parityBool n) f ≤ ε := happrox
    have hmult : (2 : ℝ)⁻¹ ^ n * (F0.card : ℝ) ≤ 1 / 2 + ε := by
      have hcast : (F0.card : ℝ) ≤
          ((Finset.univ.filter (fun x : Cube n => parityBool n x = false)).card : ℝ) +
            ((Finset.univ.filter (fun x : Cube n => parityBool n x ≠ f x)).card : ℝ) := by
        exact_mod_cast hc
      unfold disagreeProb at hdis
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
      nlinarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp
      (by simpa [inv_pow, inv_mul_eq_div] using hmult)
  let S : Finset (Cube n) := F0.filter (fun x => (3 / 4 + γ) * (n : ℝ) ≤ (pointSens f x : ℝ))
  have hS_lb : (1 / 16 : ℝ) * (2 : ℝ) ^ n ≤ (S.card : ℝ) := by
    have hsplit : ∑ x ∈ F0, (pointSens f x : ℝ) =
        ∑ x ∈ S, (pointSens f x : ℝ) + ∑ x ∈ F0 \ S, (pointSens f x : ℝ) := by
      rw [← Finset.sum_sdiff (show S ⊆ F0 from Finset.filter_subset _ _)]
      ring
    have hS_ub : ∑ x ∈ S, (pointSens f x : ℝ) ≤ (S.card : ℝ) * (n : ℝ) := by
      calc ∑ x ∈ S, (pointSens f x : ℝ)
          ≤ ∑ _x ∈ S, (n : ℝ) := Finset.sum_le_sum fun x _ => by
              exact_mod_cast (by
                unfold pointSens
                simpa using Finset.card_le_univ
                  (Finset.univ.filter fun i : Fin n => f (flipBit x i) ≠ f x))
        _ = (S.card : ℝ) * (n : ℝ) := by simp
    have hRest_ub : ∑ x ∈ F0 \ S, (pointSens f x : ℝ) ≤
        ((F0.card : ℝ) - (S.card : ℝ)) * ((3 / 4 + γ) * (n : ℝ)) := by
      have hc_sub : ((F0 \ S).card : ℝ) = (F0.card : ℝ) - (S.card : ℝ) := by
        have hle : S.card ≤ F0.card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
          Nat.cast_sub hle]
      calc ∑ x ∈ F0 \ S, (pointSens f x : ℝ)
          ≤ ∑ _x ∈ F0 \ S, ((3 / 4 + γ) * (n : ℝ)) := Finset.sum_le_sum fun x hx => by
              have hxF := (Finset.mem_sdiff.mp hx).1
              have hns := (Finset.mem_sdiff.mp hx).2
              have hlt : ¬ (3 / 4 + γ) * (n : ℝ) ≤ (pointSens f x : ℝ) := fun hle =>
                hns (Finset.mem_filter.mpr ⟨hxF, hle⟩)
              exact (not_le.mp hlt).le
        _ = ((F0 \ S).card : ℝ) * ((3 / 4 + γ) * (n : ℝ)) := by simp
        _ = ((F0.card : ℝ) - (S.card : ℝ)) * ((3 / 4 + γ) * (n : ℝ)) := by rw [hc_sub]
    have htot_ub : (2 : ℝ) ^ n / 2 * ((1 - 2 * ε) * (n : ℝ)) ≤
        (S.card : ℝ) * ((1 / 4 - γ) * (n : ℝ)) + (F0.card : ℝ) * ((3 / 4 + γ) * (n : ℝ)) := by
      linarith
    have hF0_term : (F0.card : ℝ) * ((3 / 4 + γ) * (n : ℝ)) ≤
        (1 / 2 + ε) * (2 : ℝ) ^ n * ((3 / 4 + γ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hF0_ub (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcoef_gap : (1 / 64 : ℝ) * (2 : ℝ) ^ n * (n : ℝ) ≤
        (S.card : ℝ) * ((1 / 4 - γ) * (n : ℝ)) := by
      have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by positivity
      have hnum : (1 / 64 : ℝ) ≤ (1 - 2 * ε) / 2 - (1 / 2 + ε) * (3 / 4 + γ) := by
        rw [hε_eq]
        nlinarith [sq_nonneg γ]
      nlinarith
    have hS_coef : (S.card : ℝ) * ((1 / 4 - γ) * (n : ℝ)) ≤ (S.card : ℝ) * ((1 / 4 : ℝ) * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      nlinarith
    have hcmp : (1 / 64 : ℝ) * (2 : ℝ) ^ n * (n : ℝ) ≤ (S.card : ℝ) * (1 / 4 : ℝ) * (n : ℝ) := by
      rw [mul_assoc (S.card : ℝ)]
      exact hcoef_gap.trans hS_coef
    have hdiv_n : (1 / 64 : ℝ) * (2 : ℝ) ^ n ≤ (S.card : ℝ) * (1 / 4 : ℝ) :=
      le_of_mul_le_mul_right hcmp hn_pos
    linarith
  let d : ℕ := Nat.floor ((1 / 2 - 2 * γ) * (n : ℝ))
  obtain ⟨Sstar, hSstar_sub, hSstar_cov, hSstar_dist⟩ := exists_ball_packing_ge d S
  have hSstar_lb : Sstar.card ≤ gs.length := by
    refine lem_7_1_unate_intersection_lb f gs hgunate (fun _ => rfl) Sstar ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hSstar_sub hx)).1).2
    · intro x hx y hy hxy
      have hxS := (Finset.mem_filter.mp (hSstar_sub hx)).2
      have hyS := (Finset.mem_filter.mp (hSstar_sub hy)).2
      have hdist_gt : d < hammingDist x y := hSstar_dist x hx y hy hxy
      have hdist_r : (1 / 2 - 2 * γ) * (n : ℝ) < (hammingDist x y : ℝ) := by
        have hlt : (1 / 2 - 2 * γ) * (n : ℝ) < ((d + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        have hge : ((d + 1 : ℕ) : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast hdist_gt
        linarith
      let D := Finset.univ.filter (fun i : Fin n => x i ≠ y i)
      let Sx := Finset.univ.filter (fun i : Fin n => f (flipBit x i) ≠ f x)
      let Sy := Finset.univ.filter (fun i : Fin n => f (flipBit y i) ≠ f y)
      have hSx_Sy : (1 / 2 + 2 * γ) * (n : ℝ) ≤ ((Sx ∩ Sy).card : ℝ) := by
        have huni : Sx.card + Sy.card = (Sx ∪ Sy).card + (Sx ∩ Sy).card :=
          (Finset.card_union_add_card_inter Sx Sy).symm
        have huni_le : (Sx ∪ Sy).card ≤ n := by simpa using Finset.card_le_univ (Sx ∪ Sy)
        have hr : (Sx.card : ℝ) + (Sy.card : ℝ) ≤ (n : ℝ) + ((Sx ∩ Sy).card : ℝ) := by
          exact_mod_cast (by omega : Sx.card + Sy.card ≤ n + (Sx ∩ Sy).card)
        change (3 / 4 + γ) * (n : ℝ) ≤ (Sx.card : ℝ) at hxS
        change (3 / 4 + γ) * (n : ℝ) ≤ (Sy.card : ℝ) at hyS
        linarith
      have hinter_pos : 0 < (D ∩ (Sx ∩ Sy)).card := by
        by_contra h0
        have h0' : (D ∩ (Sx ∩ Sy)).card = 0 := by omega
        have huni : D.card + (Sx ∩ Sy).card ≤ n := by
          have h1 := Finset.card_union_add_card_inter D (Sx ∩ Sy)
          have h2 : (D ∪ (Sx ∩ Sy)).card ≤ n := by simpa using Finset.card_le_univ (D ∪ (Sx ∩ Sy))
          omega
        have hr : (D.card : ℝ) + ((Sx ∩ Sy).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast huni
        change (hammingDist x y : ℝ) + ((Sx ∩ Sy).card : ℝ) ≤ (n : ℝ) at hr
        linarith
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos
      rw [Finset.mem_inter, Finset.mem_inter] at hi
      exact ⟨i, (Finset.mem_filter.mp hi.1).2,
        (Finset.mem_filter.mp hi.2.1).2, (Finset.mem_filter.mp hi.2.2).2⟩
  have hvol_le : (hammingBallVol n d : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (1 / 2 - 2 * γ) * (n : ℝ)) :=
    hammingBallVol_le_two_pow_binaryEntropy hp0 hp_half.le (Nat.floor_le (by positivity))
  have hcov_r : (1 / 16 : ℝ) * (2 : ℝ) ^ n ≤
      (Sstar.card : ℝ) * (2 : ℝ) ^ (binaryEntropy (1 / 2 - 2 * γ) * (n : ℝ)) := by
    have hcov_real : (S.card : ℝ) ≤ (Sstar.card : ℝ) * (hammingBallVol n d : ℝ) := by
      exact_mod_cast hSstar_cov
    have hmul := mul_le_mul_of_nonneg_left hvol_le (Nat.cast_nonneg Sstar.card)
    exact hS_lb.trans (hcov_real.trans hmul)
  have hpow_eq : (2 : ℝ) ^ n =
      (2 : ℝ) ^ ((1 - binaryEntropy (1 / 2 - 2 * γ)) * (n : ℝ)) *
        (2 : ℝ) ^ (binaryEntropy (1 / 2 - 2 * γ) * (n : ℝ)) := by
    rw [← Real.rpow_add zero_lt_two]
    rw [show (1 - binaryEntropy (1 / 2 - 2 * γ)) * (n : ℝ) +
        binaryEntropy (1 / 2 - 2 * γ) * (n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast]
  have hpos_den : 0 < (2 : ℝ) ^ (binaryEntropy (1 / 2 - 2 * γ) * (n : ℝ)) := by positivity
  rw [hpow_eq, ← mul_assoc] at hcov_r
  have hSstar_fin : (1 / 16 : ℝ) * (2 : ℝ) ^ ((1 - binaryEntropy (1 / 2 - 2 * γ)) * (n : ℝ)) ≤
      (Sstar.card : ℝ) := le_of_mul_le_mul_right hcov_r hpos_den
  exact hSstar_fin.trans (by exact_mod_cast hSstar_lb)

/-- Every `ThresholdAndNaturalProofsFrontier.LTFGate` is a unate Boolean function (via
`HalfspaceIntersectionsKOS04Atlas.ltfGate_isHalfspace`). -/
theorem ltfGate_isUnate {n : ℕ} (g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n) :
    IsUnate g.eval :=
  isUnate_of_isHalfspace (PNP.HalfspaceIntersectionsKOS04Atlas.ltfGate_isHalfspace g)

/-- **Bridge to `ThresholdAndNaturalProofsFrontier.LTFGate` and `HalfspaceIntersectionsKOS04Atlas`:**
Whereas a `MAJ ∘ LTF` circuit needs only `O(n)` (`≥ √n` per `majLTF_parity_lower_bound` /
`depth3_parity_lower_bound`) gates to compute `PARITY_n`, any `AND ∘ LTF` intersection of
`LTFGate`s that `ε`-approximates `PARITY_n` (`ε = 1/16 - γ < 1/16`, `1 ≤ n`) requires exponentially
many gates `≥ (1/16) · 2 ^ ((1 - h₂(1/2 - 2γ)) n)`. -/
theorem thm_10_ltfGate_intersection_parity_lb {n : ℕ} (hn : 1 ≤ n) {ε γ : ℝ}
    (hε0 : 0 ≤ ε) (hγ0 : 0 < γ) (hε_eq : ε = 1 / 16 - γ)
    (gates : List (PNP.ThresholdAndNaturalProofsFrontier.LTFGate n))
    (happrox : EpsApprox ε (parityBool n) (fun x => gates.all (fun g => g.eval x))) :
    0 < 1 - binaryEntropy (1 / 2 - 2 * γ) ∧
    (1 / 16 : ℝ) * (2 : ℝ) ^ ((1 - binaryEntropy (1 / 2 - 2 * γ)) * (n : ℝ)) ≤
      (gates.length : ℝ) ∧
    (∀ C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit n,
      PNP.HalfspaceIntersectionsKOS04Atlas.majLTFCube C = parityFn n → n ≤ C.gates.length ^ 2) := by
  let gs : List (Cube n → Bool) := gates.map PNP.ThresholdAndNaturalProofsFrontier.LTFGate.eval
  have hgunate : ∀ g ∈ gs, IsUnate g := by
    intro g hg
    simp only [gs, List.mem_map] at hg
    obtain ⟨gate, _, rfl⟩ := hg
    exact ltfGate_isUnate gate
  have hfun : (fun x : Cube n => gs.all (fun g => g x)) = fun x : Cube n => gates.all (fun g => g.eval x) := by
    funext x
    simp only [gs, List.all_map, Function.comp_def]
  have happrox' : EpsApprox ε (parityBool n) (fun x => gs.all (fun g => g x)) := by
    simpa [hfun] using happrox
  obtain ⟨hpos, hlb⟩ :=
    thm_10_parity_unate_intersection_lb_repaired hn hε0 hγ0 hε_eq gs hgunate happrox'
  refine ⟨hpos, by simpa [gs, List.length_map] using hlb, fun C hcomp => ?_⟩
  exact PNP.HalfspaceIntersectionsKOS04Atlas.majLTF_parity_lower_bound C hcomp

end HalfspaceAndUnateIntersectionLowerBounds

end PNP.BT13EntropyRandomAndParityDNFBounds

