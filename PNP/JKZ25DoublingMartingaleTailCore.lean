/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JKZ25LinearHashPotentialCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubling-Potential Tail Bounds & Expected Optimal Max-Load (`JKZ '25` §5 & App. A.1)

This module formalizes Section 5 and Appendix A.1 of Michael Jaber, Vinayak M. Kumar, and David
Zuckerman, *"Linear Hashing Is Optimal"* (*STOC 2025*, `doi:10.1145/3717823.3718208`; ECCC
TR25-064; `doi:10.48550/arXiv.2505.14061`), building on `PNP.JKZ25LinearHashPotentialCore`:

1. **Doubling Markov Tail (`Section 1`):**
   - Formalizes `Fact 1` (Bernoulli), `Fact 2`, the recurrence coefficients `betaFunc` (`β_i`),
     `Claim 3`, `Claim 4`, `Claim 5`, **Lemma 6** (`jkz25_lemma6_strong_tail`), and **Remark 2**
     (`jkz25_remark2_lemma6_tight`, exact two-outcome saturation).
2. **`[JKZ25-E2]` Shift Threshold & Theorem 8 (`Section 2`):**
   - Exhibits the exact counterexample `jkz25_e2_frac_shift_counterexample` (`t = 129 / 79`) to the
     fractional shift `i > log_2(5 / (t - 1))` indexing `2^{log_2(5 / (t - 1)) + j}`, and proves
     the repaired **Theorem 8** (`jkz25_theorem8_doubling_tail`, `Pr[X_k ≥ t^{2^{k-1}}] ≤
     48 ((X₀ - 1)/(t - 1))^2`) via the integer cutoff `i₀ := Nat.clog 2 (Nat.ceil (5 / (t - 1)))`
     and `(13 / 8)^8 > 48`.
3. **General `(m, n)` Tails & `[JKZ25-E3]` Theorem 9 (`Section 3`):**
   - Defines `optLoad m ℓ` (`opt(m, 2^ℓ)`), proves `[JKZ25-E3]`
     `jkz25_e3_small_m_six_opt_gt_m` (`m < 6 * optLoad m ℓ` for all `1 ≤ m ≤ 5` and `1 ≤ ℓ`,
     justifying `6 ≤ m` whenever `r * optLoad m ℓ ≤ m` and `r ≥ 6`), and proves the repaired
     **Theorem 9** (`jkz25_theorem9_surj_quad_tail`) under `u ≥ ℓ + 2 * Nat.clog 2 (ℓ * m)` using
     Theorem 8 in both regimes.
4. **Unconditional Linear Maps, Expected Max-Load, & Theorem 1 (`Section 4`):**
   - Removes surjectivity via nullity Markov (`E[|ker h|] ≤ 2^{u - ℓ} + 1`) and removes the
     lower bound on `u` via zero-padding (`padZeros` / `restrictMap`), yielding **Theorem 10**
     (`jkz25_theorem10_unconditional_quad_tail`, `49 / (r - 2)^2`).
   - Establishes **Theorem 11** (`jkz25_theorem11_expected_max_load`, `E[M] ≤ 16 * optLoad m ℓ`)
     via discrete telescoping, and derives **Theorem 1** (`jkz25_theorem1_main_log_div_loglog`)
     for `ℓ ≥ 2` and `m = 2^ℓ`.
-/

set_option autoImplicit false

namespace PNP.JKZ25DoublingMartingaleTailCore

open PNP.GZ97ErrorReductionAndUniversalHashCore
open PNP.IK10MomentMethodChernoffCore
open PNP.SupermarketMeanFieldDoublyExpTheorem
open PNP.JKZ25LinearHashPotentialCore

/-! ## Section 1: Preliminary Facts, `β_i`, `Claims 3–5`, `Lemma 6`, & `Remark 2` -/

section Lemma6Doubling

/-- **Fact 1 (`fact1_bernoulli`):** For every `x ≥ -1` and `n : ℕ`, `1 + n * x ≤ (1 + x) ^ n`. -/
theorem fact1_bernoulli (x : ℝ) (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n :=
  one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) n

/-- **Fact 2 (`fact2_doubling_gt`):** For `δ ≥ 0`, `t > 1 + 2 * δ`, and any `i : ℕ`,
`1 + 2 ^ (i + 1) * δ < t ^ (2 ^ i)`. -/
theorem fact2_doubling_gt {t δ : ℝ} (hδ : 0 ≤ δ) (ht : 1 + 2 * δ < t) (i : ℕ) :
    1 + (2 : ℝ) ^ (i + 1) * δ < t ^ (2 ^ i) := by
  have h1 : 1 + (2 : ℝ) ^ (i + 1) * δ ≤ (1 + 2 * δ) ^ (2 ^ i) := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 2 * δ) (2 ^ i)
    have heq : 1 + ((2 ^ i : ℕ) : ℝ) * (2 * δ) = 1 + (2 : ℝ) ^ (i + 1) * δ := by
      push_cast; rw [pow_succ]; ring
    linarith
  have hlt : (1 + 2 * δ) ^ (2 ^ i) < t ^ (2 ^ i) :=
    pow_lt_pow_left₀ ht (by linarith) (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0))
  exact lt_of_le_of_lt h1 hlt

/-- Recurrence factor `β_i(t, δ) := (t^{2^i} - (1 + 2^i δ)^2) / (t^{2^i} - (1 + 2^{i+1} δ))`. -/
noncomputable def betaFunc (i : ℕ) (t δ : ℝ) : ℝ :=
  (t ^ (2 ^ i) - (1 + (2 : ℝ) ^ i * δ) ^ 2) /
    (t ^ (2 ^ i) - (1 + (2 : ℝ) ^ (i + 1) * δ))

/-- **Claim 3 (`claim3_beta_shift`):** `β_i(t^2, 2δ) = β_{i+1}(t, δ)`. -/
theorem claim3_beta_shift (i : ℕ) (t δ : ℝ) :
    betaFunc i (t ^ 2) (2 * δ) = betaFunc (i + 1) t δ := by
  unfold betaFunc
  have hp : (t ^ 2) ^ (2 ^ i) = t ^ (2 ^ (i + 1)) := by
    rw [← pow_mul, mul_comm 2 (2 ^ i), ← pow_succ]
  have h1 : (2 : ℝ) ^ i * (2 * δ) = (2 : ℝ) ^ (i + 1) * δ := by rw [pow_succ]; ring
  have h2 : (2 : ℝ) ^ (i + 1) * (2 * δ) = (2 : ℝ) ^ (i + 1 + 1) * δ := by
    rw [pow_succ (2 : ℝ) (i + 1)]; ring
  rw [hp, h1, h2]

/-- Closed form for `betaFunc 0 t δ`. -/
theorem betaFunc_zero (t δ : ℝ) :
    betaFunc 0 t δ = (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ) := by
  unfold betaFunc
  norm_num
  ring

/-- Identity `1 - β_i(t, δ) = (2^i δ)^2 / (t^{2^i} - (1 + 2^{i+1} δ))` when the denominator
is nonzero. -/
theorem one_sub_betaFunc {t δ : ℝ} (hδ : 0 ≤ δ) (ht : 1 + 2 * δ < t) (i : ℕ) :
    1 - betaFunc i t δ =
      ((2 : ℝ) ^ i * δ) ^ 2 / (t ^ (2 ^ i) - (1 + (2 : ℝ) ^ (i + 1) * δ)) := by
  have hden : 0 < t ^ (2 ^ i) - (1 + (2 : ℝ) ^ (i + 1) * δ) :=
    sub_pos.mpr (fact2_doubling_gt hδ ht i)
  unfold betaFunc
  have hpow : (2 : ℝ) ^ (i + 1) * δ = 2 * ((2 : ℝ) ^ i * δ) := by rw [pow_succ]; ring
  rw [hpow] at hden ⊢
  rw [sub_div' hden.ne', div_left_inj' hden.ne']
  ring

-- Helper bound `(1 + 2^i * δ)^2 ≤ (1 + 2 * δ)^(2^i)` for all `i ≥ 1` and `δ ≥ 0`.
private theorem sq_one_add_two_pow_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ i : ℕ, 1 ≤ i → (1 + (2 : ℝ) ^ i * δ) ^ 2 ≤ (1 + 2 * δ) ^ (2 ^ i)
  | 0, h0 => by omega
  | 1, _ => by norm_num
  | i + 2, _ => by
      have ih := sq_one_add_two_pow_le hδ (i + 1) (by omega)
      have hsq : ((1 + (2 : ℝ) ^ (i + 1) * δ) ^ 2) ^ 2 ≤ ((1 + 2 * δ) ^ (2 ^ (i + 1))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      have hexp : ((1 + 2 * δ) ^ (2 ^ (i + 1))) ^ 2 = (1 + 2 * δ) ^ (2 ^ (i + 2)) := by
        rw [← pow_mul, ← pow_succ]
      have hpow : (2 : ℝ) ^ (i + 2) * δ = 2 * ((2 : ℝ) ^ (i + 1) * δ) := by
        rw [pow_succ]; ring
      have hstep : (1 + (2 : ℝ) ^ (i + 2) * δ) ^ 2 ≤ ((1 + (2 : ℝ) ^ (i + 1) * δ) ^ 2) ^ 2 := by
        rw [hpow]
        have hu : 0 ≤ (2 : ℝ) ^ (i + 1) * δ := by positivity
        nlinarith [sq_nonneg ((2 : ℝ) ^ (i + 1) * δ)]
      exact hstep.trans (hsq.trans_eq hexp)

/-- **Claim 4 (`claim4_beta_bounds`):** For `i ≥ 1`, `δ ≥ 0`, and `t > 1 + 2 * δ`,
`0 ≤ β_i(t, δ) ≤ 1`. -/
theorem claim4_beta_bounds {t δ : ℝ} (hδ : 0 ≤ δ) (ht : 1 + 2 * δ < t) (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ betaFunc i t δ ∧ betaFunc i t δ ≤ 1 := by
  have hden : 0 < t ^ (2 ^ i) - (1 + (2 : ℝ) ^ (i + 1) * δ) :=
    sub_pos.mpr (fact2_doubling_gt hδ ht i)
  have hnum : 0 < t ^ (2 ^ i) - (1 + (2 : ℝ) ^ i * δ) ^ 2 := by
    have h1 := sq_one_add_two_pow_le hδ i hi
    have h2 : (1 + 2 * δ) ^ (2 ^ i) < t ^ (2 ^ i) :=
      pow_lt_pow_left₀ ht (by linarith) (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0))
    linarith
  constructor
  · unfold betaFunc
    exact div_nonneg hnum.le hden.le
  · have h1 := one_sub_betaFunc hδ ht i
    have hnn : 0 ≤ 1 - betaFunc i t δ := by
      rw [h1]
      exact div_nonneg (sq_nonneg _) hden.le
    linarith

/-- **Claim 5 (`claim5_beta_linear_lb`):** For `δ ≥ 0`, `x ≥ 1 + 2 * δ`, and `t > 1 + 2 * δ`,
`((t - x) / (t - 1 - 2 * δ)) * β_1(t, δ) ≤ max 0 ((t^2 - x^2) / (t^2 - 1 - 4 * δ))`. -/
theorem claim5_beta_linear_lb {t x δ : ℝ} (hδ : 0 ≤ δ) (hx : 1 + 2 * δ ≤ x)
    (ht : 1 + 2 * δ < t) :
    (t - x) / (t - 1 - 2 * δ) * betaFunc 1 t δ ≤ max 0 ((t ^ 2 - x ^ 2) / (t ^ 2 - 1 - 4 * δ)) := by
  have hden1 : 0 < t - 1 - 2 * δ := by linarith
  have hβ : 0 ≤ betaFunc 1 t δ := (claim4_beta_bounds hδ ht 1 le_rfl).1
  by_cases hxt : t < x
  · have hneg : (t - x) / (t - 1 - 2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden1.le
    have hmul : (t - x) / (t - 1 - 2 * δ) * betaFunc 1 t δ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hβ
    exact hmul.trans (le_max_left _ _)
  · have hx_le : x ≤ t := le_of_not_gt hxt
    have hden2 : 0 < t ^ 2 - 1 - 4 * δ := by
      have hf2 := fact2_doubling_gt hδ ht 1
      norm_num at hf2
      linarith
    have hnum_nn : 0 ≤ t ^ 2 - x ^ 2 := by nlinarith
    have hq_nn : 0 ≤ (t ^ 2 - x ^ 2) / (t ^ 2 - 1 - 4 * δ) := div_nonneg hnum_nn hden2.le
    rw [max_eq_right hq_nn]
    unfold betaFunc
    norm_num
    have hfac :
        (t - x) / (t - 1 - 2 * δ) * ((t ^ 2 - (1 + 2 * δ) ^ 2) / (t ^ 2 - (1 + 4 * δ))) =
          ((t - x) * (t + 1 + 2 * δ)) / (t ^ 2 - 1 - 4 * δ) := by
      have hdiff : t ^ 2 - (1 + 2 * δ) ^ 2 = (t - 1 - 2 * δ) * (t + 1 + 2 * δ) := by ring
      have hden_eq : t ^ 2 - (1 + 4 * δ) = t ^ 2 - 1 - 4 * δ := by ring
      rw [hdiff, hden_eq]
      field_simp [hden1.ne', hden2.ne']
    rw [hfac]
    refine div_le_div_of_nonneg_right ?_ hden2.le
    have hle : t + 1 + 2 * δ ≤ t + x := by linarith
    have hsq_eq : (t - x) * (t + x) = t ^ 2 - x ^ 2 := by ring
    rw [← hsq_eq]
    exact mul_le_mul_of_nonneg_left hle (by linarith)

-- Helper: total weight over `Fin m → C` equals `1`.
private theorem trajWeight_sum_one_core {S C : Type*} [Fintype C] (step : S → C → S)
    (w : S → C → ℝ) (hw1 : ∀ s, ∑ c : C, w s c = 1) :
    ∀ (m : ℕ) (s₀ : S), ∑ ω : Fin m → C, trajWeight step w s₀ ω = 1
  | 0, _ => by simp [trajWeight]
  | m + 1, s₀ => by
      rw [← Equiv.sum_comp (snocEquiv m C).symm, Fintype.sum_prod_type]
      have hfac : ∀ pref : Fin m → C,
          ∑ c : C, trajWeight step w s₀ ((snocEquiv m C).symm (pref, c)) =
            trajWeight step w s₀ pref := by
        intro pref
        have hf : ∀ c : C,
            trajWeight step w s₀ ((snocEquiv m C).symm (pref, c)) =
              trajWeight step w s₀ pref * w (runSeqStep step s₀ pref) c := by
          intro c
          have hpref : (fun j : Fin m => (snocEquiv m C).symm (pref, c) j.castSucc) = pref := by
            funext j; simp [snocEquiv]
          have hlast : (snocEquiv m C).symm (pref, c) (Fin.last m) = c := by simp [snocEquiv]
          simp [trajWeight, hpref, hlast]
        simp_rw [hf, ← Finset.mul_sum, hw1, mul_one]
      simp_rw [hfac]
      exact trajWeight_sum_one_core step w hw1 m s₀

-- Helper: every `trajProb` is at most `1`.
private theorem trajProb_le_one_core {S C : Type*} [Fintype C] (step : S → C → S)
    (w : S → C → ℝ) (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (N : ℕ) (s₀ : S) (P : (Fin N → C) → Prop) [DecidablePred P] :
    trajProb step w N s₀ P ≤ 1 := by
  unfold trajProb
  calc ∑ ω ∈ Finset.univ.filter P, trajWeight step w s₀ ω
      ≤ ∑ ω : Fin N → C, trajWeight step w s₀ ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            trajWeight_nonneg step w hw0 s₀ _
    _ = 1 := trajWeight_sum_one_core step w hw1 N s₀

-- Shift product `∏ i ∈ Ico 1 (k + 1), f (i + 1) = ∏ i ∈ Ico 2 (k + 2), f i`.
private theorem prod_Ico_shift_one (k : ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.Ico 1 (k + 1), f (i + 1) = ∏ i ∈ Finset.Ico 2 (k + 2), f i := by
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro b hb; rw [Finset.mem_Ico] at hb
    exact ⟨b - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

-- Split `f 1 * ∏ i ∈ Ico 2 (k + 2), f i = ∏ i ∈ Ico 1 (k + 2), f i`.
private theorem mul_prod_Ico_two (k : ℕ) (f : ℕ → ℝ) :
    f 1 * ∏ i ∈ Finset.Ico 2 (k + 2), f i = ∏ i ∈ Finset.Ico 1 (k + 2), f i := by
  have hsplit : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp)]

/-- **Lemma 6 (`jkz25_lemma6_strong_tail`):**
For `δ ≥ 0`, `k ≥ 1`, `t > 1 + 2 * δ`, and any finite-state Markov chain `(step, w, val)` whose
reachable states at step `j < k` satisfy `val (step s c) ≥ 1 + 2^{j+1} * δ` and
`E[val (step s c) | s] ≤ (val s)^2`,
`Pr[X_k ≥ t^{2^{k-1}}] ≤ 1 - ((t - (val s₀)^2) / (t - 1 - 2δ)) * ∏_{i=1}^{k-1} β_i(t, δ)`. -/
theorem jkz25_lemma6_strong_tail {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (s₀ : S) {t δ : ℝ}, 0 ≤ δ → 1 + 2 * δ < t →
      (∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
        let s := runSeqStep step s₀ pref
        (∀ c, 0 < w s c → 1 + (2 : ℝ) ^ (j + 1) * δ ≤ val (step s c)) ∧
        ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2) →
      trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω)) ≤
        1 - ((t - (val s₀) ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 k, betaFunc i t δ := by
  classical
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      intro s₀ t δ hδ ht hstep
      have ht_den : 0 < t - 1 - 2 * δ := by linarith
      cases k with
      | zero =>
          simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, pow_one, Finset.Ico_self,
            Finset.prod_empty, mul_one]
          obtain ⟨hge, hexp⟩ := hstep 0 (by omega) Fin.elim0 (by simp [trajWeight])
          have hrun0 : runSeqStep step s₀ Fin.elim0 = s₀ := rfl
          rw [hrun0] at hge hexp
          change trajProb step w 1 s₀ (fun ω => t ≤ val (step s₀ (ω 0))) ≤
            1 - (t - (val s₀) ^ 2) / (t - 1 - 2 * δ)
          let D : ProbDist C := { p := w s₀, nonneg := hw0 s₀, sum_one := hw1 s₀ }
          have hprob_eq :
              trajProb step w 1 s₀ (fun ω => t ≤ val (step s₀ (ω 0))) =
                probEvent D (fun c => t ≤ val (step s₀ c)) := by
            unfold trajProb probEvent D
            dsimp only
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun ω _ => ω 0) ?_ ?_ ?_ ?_
            · intro ω hω; simpa using hω
            · intro ω₁ _ ω₂ _ heq; funext j; rw [Fin.eq_zero j]; exact heq
            · intro c hc; exact ⟨fun _ => c, by simpa using hc, rfl⟩
            · intro ω _; simp [trajWeight, runSeqStep]
          rw [hprob_eq]
          let f : C → ℝ := fun c => if 0 < w s₀ c then val (step s₀ c) - 1 - 2 * δ else 0
          have hf_nn : ∀ c, 0 ≤ f c := by
            intro c; dsimp only [f]
            split_ifs with hc
            · have := hge c hc
              norm_num at this
              linarith
            · exact le_rfl
          have hmark := markov_ineq D f hf_nn ht_den
          have hsub : probEvent D (fun c => t ≤ val (step s₀ c)) ≤
              probEvent D (fun c => t - 1 - 2 * δ ≤ f c) := by
            unfold probEvent D; dsimp only
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hc : 0 < w s₀ c
            · have hf_eq : f c = val (step s₀ c) - 1 - 2 * δ := by simp [f, hc]
              split_ifs with h₁ h₂
              · exact le_rfl
              · exfalso; apply h₂; linarith
              · exact hw0 s₀ c
              · exact le_rfl
            · have hw0c : w s₀ c = 0 := le_antisymm (le_of_not_gt hc) (hw0 s₀ c)
              simp [hw0c]
          have hexp_le :
              IK10MomentMethodChernoffCore.expect D f ≤ (val s₀) ^ 2 - 1 - 2 * δ := by
            unfold IK10MomentMethodChernoffCore.expect D; dsimp only
            have hterm : ∀ c : C, w s₀ c * f c = w s₀ c * val (step s₀ c) - (1 + 2 * δ) * w s₀ c := by
              intro c; dsimp only [f]
              by_cases hc : 0 < w s₀ c
              · simp [hc]; ring
              · have hw0c : w s₀ c = 0 := le_antisymm (le_of_not_gt hc) (hw0 s₀ c)
                simp [hw0c]
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1 s₀]
            linarith [hexp]
          have hdiv_eq : ((val s₀) ^ 2 - 1 - 2 * δ) / (t - 1 - 2 * δ) =
              1 - (t - (val s₀) ^ 2) / (t - 1 - 2 * δ) := by
            field_simp [ht_den.ne']; ring
          exact le_trans hsub (le_trans hmark
            ((div_le_div_of_nonneg_right hexp_le ht_den.le).trans_eq hdiv_eq))
      | succ k' =>
          have h1k : 1 ≤ k' + 1 := by omega
          obtain ⟨hge1_0, hexp_0⟩ := hstep 0 (by omega) Fin.elim0 (by simp [trajWeight])
          have hrun0 : runSeqStep step s₀ Fin.elim0 = s₀ := rfl
          rw [hrun0] at hge1_0 hexp_0
          let consEquiv : C × (Fin (k' + 1) → C) ≃ (Fin (k' + 2) → C) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun ω => (ω 0, Fin.tail ω)
              left_inv := fun ⟨c, ω⟩ => Prod.ext rfl (by funext j; simp)
              right_inv := fun ω => by funext j; refine Fin.cases rfl (fun _ => rfl) j }
          unfold trajProb
          rw [Finset.sum_filter]
          simp only [Nat.add_sub_cancel]
          have hsum_eq :
              (∑ ω : Fin (k' + 2) → C,
                if t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step s₀ ω) then
                  trajWeight step w s₀ ω else 0) =
              ∑ c₀ : C, w s₀ c₀ *
                trajProb step w (k' + 1) (step s₀ c₀)
                  (fun ω => t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω)) := by
            rw [← Equiv.sum_comp consEquiv, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c₀ _ => ?_
            unfold trajProb
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [consEquiv, Equiv.coe_fn_mk, runSeqStep_cons, trajWeight_cons]
            split_ifs <;> ring
          rw [hsum_eq]
          let prod2 := ∏ i ∈ Finset.Ico 2 (k' + 2), betaFunc i t δ
          have hprod2_nn : 0 ≤ prod2 :=
            Finset.prod_nonneg fun i hi =>
              (claim4_beta_bounds hδ ht i (by have := (Finset.mem_Ico.mp hi).1; omega)).1
          let prod1 := ∏ i ∈ Finset.Ico 1 (k' + 2), betaFunc i t δ
          have hprod1_eq : betaFunc 1 t δ * prod2 = prod1 := mul_prod_Ico_two k' (fun i => betaFunc i t δ)
          have hprod1_nn : 0 ≤ prod1 :=
            Finset.prod_nonneg fun i hi =>
              (claim4_beta_bounds hδ ht i (Finset.mem_Ico.mp hi).1).1
          have ht2 : 1 + 2 * (2 * δ) < t ^ 2 := by
            have := fact2_doubling_gt hδ ht 1
            norm_num at this
            linarith
          have hterm_le : ∀ c₀ : C,
              w s₀ c₀ * trajProb step w (k' + 1) (step s₀ c₀)
                (fun ω => t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω)) ≤
              w s₀ c₀ * (1 - (t - val (step s₀ c₀)) / (t - 1 - 2 * δ) * prod1) := by
            intro c₀
            by_cases hc₀ : 0 < w s₀ c₀
            · refine mul_le_mul_of_nonneg_left ?_ (hw0 s₀ c₀)
              have hc1 : 1 + 2 * δ ≤ val (step s₀ c₀) := by
                have := hge1_0 c₀ hc₀
                norm_num at this
                linarith
              have htail_step : ∀ (j : ℕ), j < k' + 1 → ∀ (pref : Fin j → C),
                  0 < trajWeight step w (step s₀ c₀) pref →
                  let s := runSeqStep step (step s₀ c₀) pref
                  (∀ c, 0 < w s c → 1 + (2 : ℝ) ^ (j + 1) * (2 * δ) ≤ val (step s c)) ∧
                  ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2 := by
                intro j hj pref hpos
                have hpos_full : 0 < trajWeight step w s₀ (Fin.cons c₀ pref) := by
                  rw [trajWeight_cons]; exact mul_pos hc₀ hpos
                have hs_full := hstep (j + 1) (by omega) (Fin.cons c₀ pref) hpos_full
                have hs_eq : runSeqStep step s₀ (Fin.cons c₀ pref) =
                    runSeqStep step (step s₀ c₀) pref := runSeqStep_cons step s₀ j c₀ pref
                rw [hs_eq] at hs_full
                refine ⟨fun c hc => ?_, hs_full.2⟩
                have hpow_id : (2 : ℝ) ^ (j + 1) * (2 * δ) = (2 : ℝ) ^ (j + 1 + 1) * δ := by
                  rw [pow_succ (2 : ℝ) (j + 1)]; ring
                rw [hpow_id]
                exact hs_full.1 c hc
              have hih := ih h1k (step s₀ c₀) (t := t ^ 2) (δ := 2 * δ) (by linarith) ht2 htail_step
              have hpow_eq : (t ^ 2) ^ (2 ^ ((k' + 1) - 1)) = t ^ (2 ^ (k' + 1)) := by
                rw [← pow_mul]; congr 1; simp only [Nat.add_sub_cancel]; rw [pow_succ']
              rw [hpow_eq] at hih
              have hshift_prod :
                  ∏ i ∈ Finset.Ico 1 (k' + 1), betaFunc i (t ^ 2) (2 * δ) = prod2 := by
                simp_rw [claim3_beta_shift]
                exact prod_Ico_shift_one k' (fun i => betaFunc i t δ)
              rw [hshift_prod] at hih
              have hden_eq : t ^ 2 - 1 - 2 * (2 * δ) = t ^ 2 - 1 - 4 * δ := by ring
              rw [hden_eq] at hih
              have htot1 := trajProb_le_one_core step w hw0 hw1 (k' + 1) (step s₀ c₀)
                (fun ω => t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω))
              have hmin :
                  trajProb step w (k' + 1) (step s₀ c₀)
                    (fun ω => t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω)) ≤
                  1 - max 0 ((t ^ 2 - (val (step s₀ c₀)) ^ 2) / (t ^ 2 - 1 - 4 * δ)) * prod2 := by
                have hmin1 := le_min htot1 hih
                by_cases hneg : (t ^ 2 - (val (step s₀ c₀)) ^ 2) / (t ^ 2 - 1 - 4 * δ) ≤ 0
                · rw [max_eq_left hneg, zero_mul, sub_zero]; exact htot1
                · have hpos_q : 0 ≤ (t ^ 2 - (val (step s₀ c₀)) ^ 2) / (t ^ 2 - 1 - 4 * δ) :=
                    le_of_not_ge hneg
                  rw [max_eq_right hpos_q]; exact hih
              have hc5 := claim5_beta_linear_lb hδ hc1 ht
              have hprod_mul := mul_le_mul_of_nonneg_right hc5 hprod2_nn
              rw [mul_assoc, hprod1_eq] at hprod_mul
              linarith
            · have hw0c : w s₀ c₀ = 0 := le_antisymm (le_of_not_gt hc₀) (hw0 s₀ c₀)
              simp [hw0c]
          have hsum_le :
              ∑ c₀ : C, w s₀ c₀ * (1 - (t - val (step s₀ c₀)) / (t - 1 - 2 * δ) * prod1) ≤
                1 - (t - (val s₀) ^ 2) / (t - 1 - 2 * δ) * prod1 := by
            have hfac :
                ∑ c₀ : C, w s₀ c₀ * (1 - (t - val (step s₀ c₀)) / (t - 1 - 2 * δ) * prod1) =
                  1 - (t - ∑ c₀ : C, w s₀ c₀ * val (step s₀ c₀)) / (t - 1 - 2 * δ) * prod1 := by
              have hterm_eq : ∀ c₀ : C,
                  w s₀ c₀ * (1 - (t - val (step s₀ c₀)) / (t - 1 - 2 * δ) * prod1) =
                    w s₀ c₀ - (prod1 / (t - 1 - 2 * δ)) * (t * w s₀ c₀ - w s₀ c₀ * val (step s₀ c₀)) := by
                intro c₀; ring
              simp_rw [hterm_eq, Finset.sum_sub_distrib, hw1 s₀, ← Finset.mul_sum]
              have hsum_sub :
                  ∑ c₀ : C, (t * w s₀ c₀ - w s₀ c₀ * val (step s₀ c₀)) =
                    t - ∑ c₀ : C, w s₀ c₀ * val (step s₀ c₀) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1 s₀, mul_one]
              rw [hsum_sub]
              ring
            rw [hfac]
            have hsub_le : (t - (val s₀) ^ 2) / (t - 1 - 2 * δ) * prod1 ≤
                (t - ∑ c₀ : C, w s₀ c₀ * val (step s₀ c₀)) / (t - 1 - 2 * δ) * prod1 := by
              refine mul_le_mul_of_nonneg_right ?_ hprod1_nn
              exact div_le_div_of_nonneg_right (by linarith [hexp_0]) ht_den.le
            linarith
          exact le_trans (Finset.sum_le_sum fun c₀ _ => hterm_le c₀) hsum_le

-- Recursive tight Markov transition for `Remark 2`.
private noncomputable def rem2Step (t δ : ℝ) (s : ℕ × ℝ) (b : Bool) : ℕ × ℝ :=
  if s.1 = 0 then (1, if b then 1 + 2 * δ else t)
  else if s.2 = t ^ (2 ^ (s.1 - 1)) then (s.1 + 1, t ^ (2 ^ s.1))
  else (s.1 + 1, if b then 1 + (2 : ℝ) ^ (s.1 + 1) * δ else t ^ (2 ^ s.1))

private noncomputable def rem2Weight (t δ : ℝ) (s : ℕ × ℝ) (b : Bool) : ℝ :=
  if s.1 = 0 then
    let p₀ := (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ)
    if b then p₀ else 1 - p₀
  else if s.2 = t ^ (2 ^ (s.1 - 1)) then (if b then 1 else 0)
  else
    let pi := betaFunc s.1 t δ
    if b then pi else 1 - pi

private theorem rem2Step_zero {t δ : ℝ} {s : ℕ × ℝ} (h0 : s.1 = 0) (b : Bool) :
    rem2Step t δ s b = (1, if b then 1 + 2 * δ else t) := by
  unfold rem2Step; simp [h0]

private theorem rem2Step_absorb {t δ : ℝ} {s : ℕ × ℝ} (h0 : s.1 ≠ 0)
    (ht : s.2 = t ^ (2 ^ (s.1 - 1))) (b : Bool) :
    rem2Step t δ s b = (s.1 + 1, t ^ (2 ^ s.1)) := by
  unfold rem2Step; simp [h0, ht]

private theorem rem2Step_branch {t δ : ℝ} {s : ℕ × ℝ} (h0 : s.1 ≠ 0)
    (ht : s.2 ≠ t ^ (2 ^ (s.1 - 1))) (b : Bool) :
    rem2Step t δ s b = (s.1 + 1, if b then 1 + (2 : ℝ) ^ (s.1 + 1) * δ else t ^ (2 ^ s.1)) := by
  unfold rem2Step; simp [h0, ht]

private theorem rem2Weight_zero {t δ : ℝ} {s : ℕ × ℝ} (h0 : s.1 = 0) (b : Bool) :
    rem2Weight t δ s b =
      (if b then (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ)
       else 1 - (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ)) := by
  unfold rem2Weight; simp [h0]

private theorem rem2Weight_absorb {t δ : ℝ} {s : ℕ × ℝ} (h0 : s.1 ≠ 0)
    (ht : s.2 = t ^ (2 ^ (s.1 - 1))) (b : Bool) :
    rem2Weight t δ s b = (if b then 1 else 0) := by
  unfold rem2Weight; simp [h0, ht]

private theorem rem2Weight_branch {t δ : ℝ} {s : ℕ × ℝ} (h0 : s.1 ≠ 0)
    (ht : s.2 ≠ t ^ (2 ^ (s.1 - 1))) (b : Bool) :
    rem2Weight t δ s b = (if b then betaFunc s.1 t δ else 1 - betaFunc s.1 t δ) := by
  unfold rem2Weight; simp [h0, ht]

/-- **Remark 2 (`jkz25_remark2_lemma6_tight`):**
For every `δ > 0`, `t > 1 + 2 * δ` satisfying `(1 + δ)^2 ≤ t`, and `k ≥ 1`, the explicit
2-outcome Markov chain (`X₀ = 1 + δ`, `X₁ = 1 + 2δ` with prob `(t - X₀^2)/(t - 1 - 2δ)` else `t`,
and for `i ≥ 1` staying on `t^{2^i}` or branching `1 + 2^i δ ↦ {1 + 2^{i+1} δ, t^{2^i}}` with prob
`β_i(t, δ)`) satisfies every premise of `Lemma 6` and achieves exact equality
`Pr[X_k ≥ t^{2^{k-1}}] = 1 - ((t - X₀^2)/(t - 1 - 2δ)) * ∏_{i=1}^{k-1} β_i(t, δ)`. -/
theorem jkz25_remark2_lemma6_tight {t δ : ℝ} (hδ : 0 ≤ δ) (ht : 1 + 2 * δ < t)
    (hsq : (1 + δ) ^ 2 ≤ t) (k : ℕ) (hk : 1 ≤ k) :
    let X₀ : ℝ := 1 + δ
    let step := rem2Step t δ
    let w := rem2Weight t δ
    (∀ s b, 0 ≤ w s b) ∧ (∀ s, ∑ b : Bool, w s b = 1) ∧
    (∀ (j : ℕ) (pref : Fin j → Bool), 0 < trajWeight step w (0, X₀) pref →
      let s := runSeqStep step (0, X₀) pref
      (∀ b, 0 < w s b → 1 + (2 : ℝ) ^ (j + 1) * δ ≤ (step s b).2) ∧
      ∑ b : Bool, w s b * (step s b).2 = s.2 ^ 2) ∧
    trajProb step w k (0, X₀) (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) =
      1 - ((t - X₀ ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 k, betaFunc i t δ := by
  intro X₀ step w
  have ht_den : 0 < t - 1 - 2 * δ := by linarith
  have hp0_ge : 0 ≤ (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ) :=
    div_nonneg (by linarith) ht_den.le
  have hp0_le : (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ) ≤ 1 := by
    rw [div_le_one ht_den]
    nlinarith [sq_nonneg δ]
  have hw0 : ∀ s b, 0 ≤ w s b := by
    intro s b
    by_cases h0 : s.1 = 0
    · dsimp only [w]; rw [rem2Weight_zero h0]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte]; exact hp0_ge
    · by_cases hs : s.2 = t ^ (2 ^ (s.1 - 1))
      · dsimp only [w]; rw [rem2Weight_absorb h0 hs]
        cases b <;> norm_num
      · dsimp only [w]; rw [rem2Weight_branch h0 hs]
        have hs1 : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr h0
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          linarith [(claim4_beta_bounds hδ ht s.1 hs1).2]
        · simp only [↓reduceIte]
          exact (claim4_beta_bounds hδ ht s.1 hs1).1
  have hw1 : ∀ s, ∑ b : Bool, w s b = 1 := by
    intro s
    rw [Fintype.sum_bool]
    dsimp only [w]
    by_cases h0 : s.1 = 0
    · simp [rem2Weight_zero h0]
    · by_cases hs : s.2 = t ^ (2 ^ (s.1 - 1))
      · simp [rem2Weight_absorb h0 hs]
      · simp [rem2Weight_branch h0 hs]
  have hexact_state : ∀ (j : ℕ) (pref : Fin j → Bool),
      (runSeqStep step (0, X₀) pref).1 = j ∧
      ((∀ i : Fin j, pref i = true) →
        (runSeqStep step (0, X₀) pref).2 = 1 + (2 : ℝ) ^ j * δ) ∧
      ((∃ i : Fin j, pref i = false) →
        (runSeqStep step (0, X₀) pref).2 = t ^ (2 ^ (j - 1))) := by
    intro j
    induction j with
    | zero =>
        intro pref
        refine ⟨rfl, fun _ => by simp [runSeqStep, X₀], fun ⟨i, _⟩ => i.elim0⟩
    | succ j ih =>
        intro pref
        let p : Fin j → Bool := fun i => pref i.castSucc
        obtain ⟨ih1, ihT, ihF⟩ := ih p
        have hstep_eq : runSeqStep step (0, X₀) pref =
            step (runSeqStep step (0, X₀) p) (pref (Fin.last j)) := rfl
        rw [hstep_eq]
        cases j with
        | zero =>
            have hp0 : runSeqStep step (0, X₀) p = (0, X₀) := rfl
            rw [hp0]
            dsimp only [step]
            rw [rem2Step_zero (by rfl)]
            refine ⟨rfl, fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
            · have hlastT : pref (Fin.last 0) = true := h (Fin.last 0)
              rw [hlastT]; norm_num
            · have hlast0 : i = Fin.last 0 := Fin.ext (by omega)
              have hlastF : pref (Fin.last 0) = false := by rw [← hlast0]; exact hi
              rw [hlastF]; simp
        | succ j' =>
            have h1ne : (runSeqStep step (0, X₀) p).1 ≠ 0 := by omega
            by_cases hall : ∀ i : Fin (j' + 1), p i = true
            · have hp2 := ihT hall
              have hne : (runSeqStep step (0, X₀) p).2 ≠
                  t ^ (2 ^ ((runSeqStep step (0, X₀) p).1 - 1)) := by
                rw [hp2, ih1, Nat.add_sub_cancel]
                exact ne_of_lt (fact2_doubling_gt hδ ht j')
              dsimp only [step]
              rw [rem2Step_branch h1ne hne]
              refine ⟨by omega, fun hall2 => ?_, fun ⟨i, hi⟩ => ?_⟩
              · have hlastT : pref (Fin.last (j' + 1)) = true := hall2 (Fin.last (j' + 1))
                rw [hlastT, ih1]
                simp only [↓reduceIte]
              · have hlastF : pref (Fin.last (j' + 1)) = false := by
                  by_cases hlast : i.1 = j' + 1
                  · exact (congrArg pref (Fin.ext hlast)).symm.trans hi
                  · exfalso
                    have hil : i.1 < j' + 1 := by omega
                    have hpt := hall ⟨i.1, hil⟩
                    have hp_eq : p ⟨i.1, hil⟩ = pref i := rfl
                    rw [hp_eq, hi] at hpt
                    cases hpt
                rw [hlastF, ih1, Nat.add_sub_cancel]
                simp only [Bool.false_eq_true, ↓reduceIte]
            · push Not at hall
              obtain ⟨i₀, hi₀⟩ := hall
              have hi₀F : p i₀ = false := Bool.eq_false_iff.mpr hi₀
              have hp2 := ihF ⟨i₀, hi₀F⟩
              have hif_cond : (runSeqStep step (0, X₀) p).2 =
                  t ^ (2 ^ ((runSeqStep step (0, X₀) p).1 - 1)) := by
                rw [hp2, ih1, Nat.add_sub_cancel]
              dsimp only [step]
              rw [rem2Step_absorb h1ne hif_cond]
              refine ⟨by omega, fun hall2 => ?_, fun _ => ?_⟩
              · exfalso
                have ht0 : pref i₀.castSucc = true := hall2 i₀.castSucc
                have hp_eq : p i₀ = pref i₀.castSucc := rfl
                rw [← hp_eq, hi₀F] at ht0
                cases ht0
              · rw [ih1, Nat.add_sub_cancel]
  have hlaw : ∀ (j : ℕ) (pref : Fin j → Bool), 0 < trajWeight step w (0, X₀) pref →
      let s := runSeqStep step (0, X₀) pref
      (∀ b, 0 < w s b → 1 + (2 : ℝ) ^ (j + 1) * δ ≤ (step s b).2) ∧
      ∑ b : Bool, w s b * (step s b).2 = s.2 ^ 2 := by
    intro j pref _
    obtain ⟨h1, hT, hF⟩ := hexact_state j pref
    dsimp only
    cases j with
    | zero =>
        have h0 : runSeqStep step (0, X₀) pref = (0, X₀) := rfl
        rw [h0]
        constructor
        · intro b _
          dsimp only [step]
          rw [rem2Step_zero (by rfl)]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_of_lt (by simpa using fact2_doubling_gt hδ ht 0)
          · simp only [↓reduceIte]; norm_num
        · rw [Fintype.sum_bool]
          dsimp only [step, w]
          rw [rem2Step_zero (by rfl) true, rem2Step_zero (by rfl) false]
          rw [rem2Weight_zero (by rfl) true, rem2Weight_zero (by rfl) false]
          simp only [↓reduceIte, Bool.false_eq_true]
          dsimp only [X₀]
          calc (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ) * (1 + 2 * δ) +
                (1 - (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ)) * t
              = t - ((t - (1 + δ) ^ 2) / (t - 1 - 2 * δ)) * (t - 1 - 2 * δ) := by ring
            _ = t - (t - (1 + δ) ^ 2) := by rw [div_mul_cancel₀ _ ht_den.ne']
            _ = (1 + δ) ^ 2 := by ring
    | succ j' =>
        have hne0 : (runSeqStep step (0, X₀) pref).1 ≠ 0 := by omega
        by_cases hall : ∀ i : Fin (j' + 1), pref i = true
        · have hs2 := hT hall
          have hne_t : (runSeqStep step (0, X₀) pref).2 ≠
              t ^ (2 ^ ((runSeqStep step (0, X₀) pref).1 - 1)) := by
            rw [hs2, h1, Nat.add_sub_cancel]
            exact ne_of_lt (fact2_doubling_gt hδ ht j')
          constructor
          · intro b _
            dsimp only [step]
            rw [rem2Step_branch hne0 hne_t]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [h1]; exact le_of_lt (fact2_doubling_gt hδ ht (j' + 1))
            · simp only [↓reduceIte, h1, le_rfl]
          · rw [Fintype.sum_bool]
            dsimp only [step, w]
            rw [rem2Step_branch hne0 hne_t true, rem2Step_branch hne0 hne_t false]
            rw [rem2Weight_branch hne0 hne_t true, rem2Weight_branch hne0 hne_t false]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h1, hs2]
            unfold betaFunc
            have hden_i : 0 < t ^ (2 ^ (j' + 1)) - (1 + (2 : ℝ) ^ (j' + 1 + 1) * δ) :=
              sub_pos.mpr (fact2_doubling_gt hδ ht (j' + 1))
            let T := t ^ (2 ^ (j' + 1))
            let A := (1 + (2 : ℝ) ^ (j' + 1) * δ) ^ 2
            let B := 1 + (2 : ℝ) ^ (j' + 1 + 1) * δ
            change (T - A) / (T - B) * B + (1 - (T - A) / (T - B)) * T = A
            have hden_eq : T - B ≠ 0 := hden_i.ne'
            calc (T - A) / (T - B) * B + (1 - (T - A) / (T - B)) * T
                = T - ((T - A) / (T - B)) * (T - B) := by ring
              _ = T - (T - A) := by rw [div_mul_cancel₀ _ hden_eq]
              _ = A := by ring
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hs2 := hF ⟨i₀, Bool.eq_false_iff.mpr hi₀⟩
          have heq_t : (runSeqStep step (0, X₀) pref).2 =
              t ^ (2 ^ ((runSeqStep step (0, X₀) pref).1 - 1)) := by
            rw [hs2, h1]
          constructor
          · intro b _
            dsimp only [step]
            rw [rem2Step_absorb hne0 heq_t, h1]
            exact le_of_lt (fact2_doubling_gt hδ ht (j' + 1))
          · rw [Fintype.sum_bool]
            dsimp only [step, w]
            rw [rem2Step_absorb hne0 heq_t true, rem2Step_absorb hne0 heq_t false]
            rw [rem2Weight_absorb hne0 heq_t true, rem2Weight_absorb hne0 heq_t false]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h1, hs2, Nat.add_sub_cancel, ← pow_mul, ← pow_succ]; ring
  have hprob :
      trajProb step w k (0, X₀) (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) =
        1 - ((t - X₀ ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 k, betaFunc i t δ := by
    have hall_true : (∑ ω ∈ Finset.univ, trajWeight step w (0, X₀) ω) = 1 :=
      trajWeight_sum_one_core step w hw1 k (0, X₀)
    have hcomp :
        trajProb step w k (0, X₀) (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) =
          1 - trajWeight step w (0, X₀) (fun _ : Fin k => true) := by
      have hfilt : (Finset.univ.filter fun ω : Fin k → Bool =>
          t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) =
          Finset.univ \ {(fun _ : Fin k => true)} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton]
        by_cases hT : ∀ i : Fin k, ω i = true
        · have hω : ω = fun _ : Fin k => true := funext hT
          subst hω
          have hs2 := (hexact_state k (fun _ : Fin k => true)).2.1 (fun _ => rfl)
          have hlt : (1 + (2 : ℝ) ^ k * δ) < t ^ (2 ^ (k - 1)) := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq]
            exact fact2_doubling_gt hδ ht (k - 1)
          rw [hs2]
          constructor
          · intro h; exfalso; linarith
          · intro h; exfalso; exact h rfl
        · push Not at hT
          obtain ⟨i₀, hi₀⟩ := hT
          have hs2 := (hexact_state k ω).2.2 ⟨i₀, Bool.eq_false_iff.mpr hi₀⟩
          rw [hs2]
          refine ⟨fun _ h => by subst h; exact absurd rfl hi₀, fun _ => le_rfl⟩
      unfold trajProb
      rw [hfilt]
      have hsub : Finset.univ \ {(fun _ : Fin k => true)} =
          Finset.univ.erase (fun _ : Fin k => true) := Finset.sdiff_singleton_eq_erase _ _
      rw [hsub]
      have hsum_add := Finset.add_sum_erase Finset.univ (fun ω : Fin k → Bool =>
        trajWeight step w (0, X₀) ω) (Finset.mem_univ (fun _ : Fin k => true))
      linarith
    have htw_true : ∀ m : ℕ, 1 ≤ m →
        trajWeight step w (0, X₀) (fun _ : Fin m => true) =
          ((t - X₀ ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 m, betaFunc i t δ := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero =>
              simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
              have hrun0 : runSeqStep step (0, X₀) (fun _ : Fin 0 => true) = (0, X₀) := rfl
              change trajWeight step w (0, X₀) (fun _ : Fin 0 => true) *
                  w (runSeqStep step (0, X₀) (fun _ : Fin 0 => true)) true =
                (t - X₀ ^ 2) / (t - 1 - 2 * δ)
              rw [hrun0]
              have htw0 : trajWeight step w (0, X₀) (fun _ : Fin 0 => true) = 1 := by
                simp [trajWeight]
              rw [htw0, one_mul]
              dsimp only [w]
              rw [rem2Weight_zero (by rfl) true]
              simp only [↓reduceIte]
              rfl
          | succ m' =>
              have ihm := ih (by omega)
              change trajWeight step w (0, X₀) (fun _ : Fin (m' + 1) => true) *
                  w (runSeqStep step (0, X₀) (fun _ : Fin (m' + 1) => true)) true =
                ((t - X₀ ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 (m' + 2), betaFunc i t δ
              rw [ihm]
              obtain ⟨h1, hT, _⟩ := hexact_state (m' + 1) (fun _ => true)
              have hne0 : (runSeqStep step (0, X₀) (fun _ : Fin (m' + 1) => true)).1 ≠ 0 := by
                omega
              have hs2 := hT (fun _ => rfl)
              have hne_t : (runSeqStep step (0, X₀) (fun _ : Fin (m' + 1) => true)).2 ≠
                  t ^ (2 ^ ((runSeqStep step (0, X₀) (fun _ : Fin (m' + 1) => true)).1 - 1)) := by
                rw [hs2, h1, Nat.add_sub_cancel]
                exact ne_of_lt (fact2_doubling_gt hδ ht m')
              have hw_eq : w (runSeqStep step (0, X₀) (fun _ : Fin (m' + 1) => true)) true =
                  betaFunc (m' + 1) t δ := by
                dsimp only [w]
                rw [rem2Weight_branch hne0 hne_t true]
                simp only [↓reduceIte]
                rw [h1]
              rw [hw_eq, Finset.prod_Ico_succ_top (by omega : 1 ≤ m' + 1)]
              ring
    rw [hcomp, htw_true k hk]
  exact ⟨hw0, hw1, hlaw, hprob⟩

end Lemma6Doubling

/-! ## Section 2: `[JKZ25-E2]` Integer Shift Threshold & Repaired `Theorem 8` -/

section Theorem8DoublingTail

/-- **`[JKZ25-E2]` Concrete Counterexample to Published Fractional Shift Cutoff
(`jkz25_e2_frac_shift_counterexample`):**
At `t = 129 / 79`, `1 < t ≤ 2` and `5 / (t - 1) = 79 / 10` lies strictly between `2^2 = 4`
and `2^3 = 8`. Consequently `2 < log_2(5 / (t - 1)) < 3`, so `i = 3` is an integer strictly
above `log_2(5 / (t - 1))`, yet `2^3 = 8 < 79 / 5 = 2 * (5 / (t - 1))`: the paper's `L852–861`
re-indexing `i = log_2(5 / (t - 1)) + j` (`j ≥ 1`) skips the integer index `i = 3`, and indeed
`t^{2^2} = (129 / 79)^4 < 8 < 35 = (1 + 5)^2 - 1`. -/
theorem jkz25_e2_frac_shift_counterexample :
    let t : ℝ := 129 / 79
    let X₀ : ℝ := 9 / 8
    1 < X₀ ∧ 1 + 4 * (X₀ - 1) ≤ t ∧ t ≤ 2 ∧
    Real.logb 2 (5 / (t - 1)) < 3 ∧
    (2 : ℝ) ^ (3 : ℕ) < 2 * (5 / (t - 1)) ∧
    t ^ (2 ^ 2) - 1 < 35 := by
  dsimp only
  have hlog : Real.logb 2 (5 / (129 / 79 - 1 : ℝ)) < 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hlog, by norm_num, by norm_num⟩

-- Helper: `(13 / 8 : ℝ) ^ 8 > 48`.
private theorem thirteen_div_eight_pow_eight_gt : (48 : ℝ) < (13 / 8 : ℝ) ^ 8 := by
  norm_num

-- Helper: `2 ^ Nat.clog 2 (Nat.ceil x) < 2 * x` whenever `x ≥ 1`.
private theorem two_pow_clog_ceil_lt {x : ℝ} (hx : 1 < x) :
    ((2 ^ Nat.clog 2 (Nat.ceil x) : ℕ) : ℝ) < 2 * x := by
  set m := Nat.ceil x
  set i₀ := Nat.clog 2 m
  have hm_gt1 : 1 < m := Nat.one_lt_cast.mp (lt_of_lt_of_le hx (Nat.le_ceil x))
  have hi₀_pos : 1 ≤ i₀ := Nat.clog_pos (by decide) hm_gt1
  have hnot : ¬ (m ≤ 2 ^ (i₀ - 1)) := by
    intro hle
    have := Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr hle
    omega
  have hlt_m : 2 ^ (i₀ - 1) < m := lt_of_not_ge hnot
  have hlt_x : ((2 ^ (i₀ - 1) : ℕ) : ℝ) < x := Nat.lt_ceil.mp hlt_m
  have hpow : ((2 ^ i₀ : ℕ) : ℝ) = 2 * ((2 ^ (i₀ - 1) : ℕ) : ℝ) := by
    have hi : i₀ = (i₀ - 1) + 1 := by omega
    conv_lhs => rw [hi, pow_succ]
    push_cast; ring
  rw [hpow]
  linarith

-- Helper: lower bound `(t - 1) / t ≤ Real.log t` for `1 < t`.
private theorem sub_one_div_le_log {t : ℝ} (ht : 1 < t) : (t - 1) / t ≤ Real.log t := by
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have h1 : 1 - t⁻¹ = (t - 1) / t := by
    have ht0 : t ≠ 0 := by linarith
    field_simp [ht0]
  linarith

-- Helper: finite geometric series bound `∑ j < n, (1/4)^j ≤ 4/3`.
private theorem geom_quarter_sum_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have hid : (3 / 4 : ℝ) * ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j = 1 - (1 / 4 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

-- Integer-threshold bound on the tail sum `∑_{i=0}^k 4^i / (t^{2^i} - 1) ≤ 24 / (t - 1)^2`.
private theorem sum_four_pow_div_two_pow_sub_one_le {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) ≤ 24 / (t - 1) ^ 2 := by
  have ht_sub : 0 < t - 1 := by linarith
  have hterm_nn : ∀ i : ℕ, 0 ≤ (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) := by
    intro i
    have hpow : 1 < t ^ (2 ^ i) := one_lt_pow₀ ht1 (pow_ne_zero i (by decide))
    exact div_nonneg (by positivity) (by linarith)
  let x : ℝ := 5 / (t - 1)
  have hx_ge5 : 5 ≤ x := by
    have hle1 : t - 1 ≤ 1 := by linarith
    dsimp only [x]
    rw [le_div_iff₀ ht_sub]
    linarith
  let m : ℕ := Nat.ceil x
  let i₀ : ℕ := Nat.clog 2 m
  have hm_ge5 : 5 ≤ m := by exact_mod_cast le_trans hx_ge5 (Nat.le_ceil x)
  have hi₀_ge3 : 3 ≤ i₀ := by
    have h2lt : 2 ^ 2 < m := by omega
    by_contra hlt
    have hle2 : i₀ ≤ 2 := by omega
    have hm_le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle2
    have hpow4 : (2 ^ 2 : ℕ) = 4 := by decide
    omega
  have hi₀_lb : x ≤ ((2 ^ i₀ : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil x) (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m)
  have hi₀_ub : ((2 ^ i₀ : ℕ) : ℝ) < 2 * x := two_pow_clog_ceil_lt (by linarith)
  have hsub_cov : Finset.range (k + 1) ⊆ Finset.range i₀ ∪ Finset.Ico i₀ (max i₀ (k + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsplit := Finset.sum_le_sum_of_subset_of_nonneg hsub_cov (fun i _ _ => hterm_nn i)
  have hdisj : Disjoint (Finset.range i₀) (Finset.Ico i₀ (max i₀ (k + 1))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  rw [Finset.sum_union hdisj] at hsplit
  have hlow_sum :
      ∑ i ∈ Finset.range i₀, (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) ≤ 20 / (t - 1) ^ 2 := by
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hterm_le : ∀ i : ℕ, (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) ≤ (2 : ℝ) ^ i / Real.log t := by
      intro i
      have hexp_ge : 1 + (2 : ℝ) ^ i * Real.log t ≤ t ^ (2 ^ i) := by
        have h1 := Real.add_one_le_exp ((2 : ℝ) ^ i * Real.log t)
        have h2 : Real.exp ((2 : ℝ) ^ i * Real.log t) = t ^ (2 ^ i) := by
          have hl : (2 : ℝ) ^ i * Real.log t = ((2 ^ i : ℕ) : ℝ) * Real.log t := by
            push_cast; rfl
          rw [hl, Real.exp_nat_mul, Real.exp_log (by linarith)]
        linarith
      have hden_pos : 0 < (2 : ℝ) ^ i * Real.log t := by positivity
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ i)
        hden_pos (by linarith : (2 : ℝ) ^ i * Real.log t ≤ t ^ (2 ^ i) - 1)
      have h42 : (4 : ℝ) ^ i / ((2 : ℝ) ^ i * Real.log t) = (2 : ℝ) ^ i / Real.log t := by
        have h4eq : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
          rw [← mul_pow]; norm_num
        rw [h4eq]
        field_simp [show (2 : ℝ) ^ i ≠ 0 by positivity, hlog_pos.ne']
      exact hdiv.trans_eq h42
    have hsum1 : ∑ i ∈ Finset.range i₀, (2 : ℝ) ^ i / Real.log t =
        ((2 : ℝ) ^ i₀ - 1) / Real.log t := by
      rw [← Finset.sum_div]
      congr 1
      clear * -
      induction i₀ with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hlog_lb : (t - 1) / 2 ≤ Real.log t := by
      have h1 := sub_one_div_le_log ht1
      have h2 : (t - 1) / 2 ≤ (t - 1) / t :=
        div_le_div_of_nonneg_left ht_sub.le (by linarith) ht2
      exact h2.trans h1
    calc ∑ i ∈ Finset.range i₀, (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1)
        ≤ ∑ i ∈ Finset.range i₀, (2 : ℝ) ^ i / Real.log t :=
            Finset.sum_le_sum fun i _ => hterm_le i
      _ = ((2 : ℝ) ^ i₀ - 1) / Real.log t := hsum1
      _ ≤ (2 : ℝ) ^ i₀ / Real.log t :=
            div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      _ ≤ (2 * x) / ((t - 1) / 2) := by
            have h2i_eq : (2 : ℝ) ^ i₀ = ((2 ^ i₀ : ℕ) : ℝ) := by push_cast; rfl
            rw [h2i_eq]
            calc ((2 ^ i₀ : ℕ) : ℝ) / Real.log t
                ≤ (2 * x) / Real.log t :=
                    div_le_div_of_nonneg_right hi₀_ub.le hlog_pos.le
              _ ≤ (2 * x) / ((t - 1) / 2) :=
                    div_le_div_of_nonneg_left (by linarith) (by positivity) hlog_lb
      _ = 20 / (t - 1) ^ 2 := by dsimp only [x]; field_simp [ht_sub.ne']; ring
  let nTail := max i₀ (k + 1) - i₀
  have hhi_sum :
      ∑ i ∈ Finset.Ico i₀ (max i₀ (k + 1)), (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) ≤
        4 / (t - 1) ^ 2 := by
    have hshift :
        ∑ i ∈ Finset.Ico i₀ (max i₀ (k + 1)), (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) =
          (4 : ℝ) ^ i₀ * ∑ j ∈ Finset.range nTail,
            (4 : ℝ) ^ j / (t ^ (2 ^ (i₀ + j)) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i - i₀) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h₁ i₂ h₂ heq
        rw [Finset.mem_Ico] at h₁ h₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨i₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have hi_eq : i₀ + (i - i₀) = i := by omega
        have h4 : (4 : ℝ) ^ i = (4 : ℝ) ^ i₀ * (4 : ℝ) ^ (i - i₀) := by rw [← pow_add, hi_eq]
        have hpow : t ^ (2 ^ i) = t ^ (2 ^ i₀ * 2 ^ (i - i₀)) := by
          congr 1; rw [← pow_add, hi_eq]
        rw [h4, hpow, ← pow_add (2 : ℕ) i₀ (i - i₀)]
        ring
    let A : ℝ := t ^ (2 ^ i₀)
    have hA_gt48 : 48 < A := by
      have hpow_le : (13 / 8 : ℝ) ≤ t ^ (2 ^ (i₀ - 3)) := by
        have hstep1 : 1 + ((2 ^ (i₀ - 3) : ℕ) : ℝ) * (t - 1) ≤ (1 + (t - 1)) ^ (2 ^ (i₀ - 3)) :=
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t - 1) (2 ^ (i₀ - 3))
        have hbase : 1 + (t - 1) = t := by ring
        rw [hbase] at hstep1
        have h58 : (5 / 8 : ℝ) ≤ ((2 ^ (i₀ - 3) : ℕ) : ℝ) * (t - 1) := by
          have h2eq : ((2 ^ i₀ : ℕ) : ℝ) = 8 * ((2 ^ (i₀ - 3) : ℕ) : ℝ) := by
            have hi : i₀ = (i₀ - 3) + 3 := by omega
            conv_lhs => rw [hi, pow_add]
            push_cast; ring
          have hmul : 5 ≤ ((2 ^ i₀ : ℕ) : ℝ) * (t - 1) :=
            (div_le_iff₀ ht_sub).mp (by dsimp only [x] at hi₀_lb; exact hi₀_lb)
          rw [h2eq] at hmul
          linarith
        linarith
      have hA_eq : A = (t ^ (2 ^ (i₀ - 3))) ^ 8 := by
        dsimp only [A]
        rw [← pow_mul]
        congr 1
        have hi : i₀ = (i₀ - 3) + 3 := by omega
        conv_lhs => rw [hi, pow_add]
        norm_num
      have hpow8 := pow_le_pow_left₀ (by norm_num) hpow_le 8
      linarith [thirteen_div_eight_pow_eight_gt, hA_eq]
    have htail_j : ∀ j : ℕ, 1 ≤ j →
        (4 : ℝ) ^ j / (A ^ (2 ^ j) - 1) ≤ (4 / 2303 : ℝ) * (1 / 4 : ℝ) ^ (j - 1) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j' ihj =>
          cases j' with
          | zero =>
              norm_num
              have hA2 : (2303 : ℝ) ≤ A ^ 2 - 1 := by nlinarith
              calc (4 : ℝ) / (A ^ 2 - 1) ≤ 4 / 2303 :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA2
          | succ j'' =>
              have ih1 := ihj (by omega)
              have hAj : 48 ≤ A ^ (2 ^ (j'' + 1)) := by
                have h1 : 1 ≤ 2 ^ (j'' + 1) := Nat.one_le_two_pow
                exact le_trans (by linarith) (pow_le_pow_right₀ (by linarith) h1)
              have hAj_gt1 : 0 < A ^ (2 ^ (j'' + 1)) - 1 := by linarith
              have hfac : A ^ (2 ^ (j'' + 2)) - 1 =
                  (A ^ (2 ^ (j'' + 1)) - 1) * (A ^ (2 ^ (j'' + 1)) + 1) := by
                rw [pow_succ (2 : ℕ) (j'' + 1), pow_mul]; ring
              have hmul_den : 16 * (A ^ (2 ^ (j'' + 1)) - 1) ≤ A ^ (2 ^ (j'' + 2)) - 1 := by
                rw [hfac]
                nlinarith
              have hstep : (4 : ℝ) ^ (j'' + 2) / (A ^ (2 ^ (j'' + 2)) - 1) ≤
                  (1 / 4 : ℝ) * ((4 : ℝ) ^ (j'' + 1) / (A ^ (2 ^ (j'' + 1)) - 1)) := by
                calc (4 : ℝ) ^ (j'' + 2) / (A ^ (2 ^ (j'' + 2)) - 1)
                    ≤ (4 : ℝ) ^ (j'' + 2) / (16 * (A ^ (2 ^ (j'' + 1)) - 1)) :=
                        div_le_div_of_nonneg_left (by positivity) (by linarith) hmul_den
                  _ = (1 / 4 : ℝ) * ((4 : ℝ) ^ (j'' + 1) / (A ^ (2 ^ (j'' + 1)) - 1)) := by
                        rw [pow_succ]; field_simp [hAj_gt1.ne']; ring
              calc (4 : ℝ) ^ (j'' + 2) / (A ^ (2 ^ (j'' + 2)) - 1)
                  ≤ (1 / 4 : ℝ) * ((4 / 2303 : ℝ) * (1 / 4 : ℝ) ^ j'') :=
                      le_trans hstep (mul_le_mul_of_nonneg_left ih1 (by norm_num))
                _ = (4 / 2303 : ℝ) * (1 / 4 : ℝ) ^ (j'' + 1) := by
                      rw [pow_succ (1 / 4 : ℝ) j'']; ring
    have hsum_A : ∑ j ∈ Finset.range nTail, (4 : ℝ) ^ j / (A ^ (2 ^ j) - 1) ≤ 163 / 6909 := by
      cases nTail with
      | zero => simp; norm_num
      | succ n' =>
          rw [Finset.sum_range_succ']
          have h0 : (4 : ℝ) ^ 0 / (A ^ (2 ^ 0) - 1) ≤ 1 / 47 := by
            norm_num
            simpa only [one_div] using
              one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 47) (by linarith)
          have hrest : ∑ j ∈ Finset.range n',
              (4 : ℝ) ^ (j + 1) / (A ^ (2 ^ (j + 1)) - 1) ≤ 16 / 6909 := by
            calc ∑ j ∈ Finset.range n', (4 : ℝ) ^ (j + 1) / (A ^ (2 ^ (j + 1)) - 1)
                ≤ ∑ j ∈ Finset.range n', (4 / 2303 : ℝ) * (1 / 4 : ℝ) ^ j :=
                    Finset.sum_le_sum fun j _ => htail_j (j + 1) (by omega)
              _ = (4 / 2303 : ℝ) * ∑ j ∈ Finset.range n', (1 / 4 : ℝ) ^ j := by rw [← Finset.mul_sum]
              _ ≤ (4 / 2303 : ℝ) * (4 / 3) :=
                    mul_le_mul_of_nonneg_left (geom_quarter_sum_le n') (by norm_num)
              _ = 16 / 6909 := by norm_num
          linarith
    have hpow_rewrite : ∀ j : ℕ, t ^ (2 ^ (i₀ + j)) = A ^ (2 ^ j) := by
      intro j; dsimp only [A]; rw [← pow_mul, ← pow_add]
    simp_rw [hpow_rewrite] at hshift
    rw [hshift]
    have h4i_le : (4 : ℝ) ^ i₀ ≤ 100 / (t - 1) ^ 2 := by
      have h2i_eq : (2 : ℝ) ^ i₀ = ((2 ^ i₀ : ℕ) : ℝ) := by push_cast; rfl
      have h4eq : (4 : ℝ) ^ i₀ = ((2 : ℝ) ^ i₀) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 i₀]
      rw [h4eq, h2i_eq]
      have h2x : ((2 ^ i₀ : ℕ) : ℝ) ≤ 10 / (t - 1) := by
        dsimp only [x] at hi₀_ub
        rw [show (2 : ℝ) * (5 / (t - 1)) = 10 / (t - 1) by ring] at hi₀_ub
        exact hi₀_ub.le
      calc ((2 ^ i₀ : ℕ) : ℝ) ^ 2 ≤ (10 / (t - 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2x 2
        _ = 100 / (t - 1) ^ 2 := by
            have ht_ne : t - 1 ≠ 0 := by linarith
            field_simp [ht_ne]; ring
    calc (4 : ℝ) ^ i₀ * ∑ j ∈ Finset.range nTail, (4 : ℝ) ^ j / (A ^ (2 ^ j) - 1)
        ≤ (100 / (t - 1) ^ 2) * (163 / 6909) :=
            mul_le_mul h4i_le hsum_A (Finset.sum_nonneg fun j _ => by
              have hAj : 1 < A ^ (2 ^ j) := one_lt_pow₀ (by linarith) (pow_ne_zero j (by decide))
              exact div_nonneg (by positivity) (by linarith)) (by positivity)
      _ ≤ 4 / (t - 1) ^ 2 := by
            have hc : (100 : ℝ) * (163 / 6909) ≤ 4 := by norm_num
            have hsq_nn : 0 ≤ ((t - 1) ^ 2)⁻¹ := by positivity
            calc (100 / (t - 1) ^ 2) * (163 / 6909) =
                  ((100 : ℝ) * (163 / 6909)) * ((t - 1) ^ 2)⁻¹ := by ring
              _ ≤ 4 * ((t - 1) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hc hsq_nn
              _ = 4 / (t - 1) ^ 2 := by ring
  exact le_trans hsplit ((add_le_add hlow_sum hhi_sum).trans_eq (by ring))

-- Reachable doubling invariant along positive-weight trajectories.
private theorem reach_doubling_lower_bound {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ)
    (hw0 : ∀ s c, 0 ≤ w s c) (s₀ : S) (k : ℕ)
    (hstep : ∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
      let s := runSeqStep step s₀ pref
      ∀ c, 0 < w s c → 1 + 2 * (val s - 1) ≤ val (step s c)) :
    ∀ (j : ℕ), j ≤ k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
      1 + (2 : ℝ) ^ j * (val s₀ - 1) ≤ val (runSeqStep step s₀ pref) := by
  intro j
  induction j with
  | zero =>
      intro _ pref _
      have h0 : runSeqStep step s₀ pref = s₀ := rfl
      rw [h0]
      norm_num
  | succ j ih =>
      intro hj pref hpos
      let p : Fin j → C := fun i => pref i.castSucc
      let c : C := pref (Fin.last j)
      have hpos_split : 0 < trajWeight step w s₀ p * w (runSeqStep step s₀ p) c := by
        simpa [trajWeight, p, c] using hpos
      have hp_nn := trajWeight_nonneg step w hw0 s₀ p
      have hw_nn := hw0 (runSeqStep step s₀ p) c
      have hp_pos : 0 < trajWeight step w s₀ p := by
        by_contra hnp
        have h0 : trajWeight step w s₀ p = 0 := le_antisymm (le_of_not_gt hnp) hp_nn
        rw [h0, zero_mul] at hpos_split
        exact lt_irrefl 0 hpos_split
      have hc_pos : 0 < w (runSeqStep step s₀ p) c := by
        by_contra hnp
        have h0 : w (runSeqStep step s₀ p) c = 0 := le_antisymm (le_of_not_gt hnp) hw_nn
        rw [h0, mul_zero] at hpos_split
        exact lt_irrefl 0 hpos_split
      have ihp := ih (by omega) p hp_pos
      have hs := hstep j (by omega) p hp_pos c hc_pos
      have hstep_eq : runSeqStep step s₀ pref = step (runSeqStep step s₀ p) c := rfl
      rw [hstep_eq]
      have hpow : (2 : ℝ) ^ (j + 1) * (val s₀ - 1) = 2 * ((2 : ℝ) ^ j * (val s₀ - 1)) := by
        rw [pow_succ]; ring
      linarith

-- Finite union bound `1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i)` when `∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1`.
private theorem one_sub_prod_le_sum_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  have haux : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 ∧ 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha0 := hf0 a (Finset.mem_insert_self a s)
        have ha1 := hf1 a (Finset.mem_insert_self a s)
        obtain ⟨hP0, hP1, hI⟩ := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
        refine ⟨mul_nonneg ha0 hP0, ?_, ?_⟩
        · calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hP1 hP0 zero_le_one
            _ = 1 := one_mul 1
        · nlinarith
  exact haux.2.2

/-- **Repaired Theorem 8 (`jkz25_theorem8_doubling_tail`, `[JKZ25-E2]`):**
Let `(step, w, val)` satisfy `1 < val s₀`, and along every reachable state up to depth `k - 1`,
`val (step s c) - 1 ≥ 2 * (val s - 1)` and `E[val (step s c) | s] ≤ (val s)^2`. For every
`1 + 4 * (val s₀ - 1) ≤ t ≤ 2` and `k ≥ 1`,
`Pr[X_k ≥ t^{2^{k-1}}] ≤ 48 * ((val s₀ - 1) / (t - 1)) ^ 2`. -/
theorem jkz25_theorem8_doubling_tail {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (k : ℕ) (hk : 1 ≤ k) (s₀ : S) {t : ℝ}
    (hX0 : 1 < val s₀) (ht_lb : 1 + 4 * (val s₀ - 1) ≤ t) (ht_ub : t ≤ 2)
    (hstep : ∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
      let s := runSeqStep step s₀ pref
      (∀ c, 0 < w s c → 1 + 2 * (val s - 1) ≤ val (step s c)) ∧
      ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2) :
    trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω)) ≤
      48 * ((val s₀ - 1) / (t - 1)) ^ 2 := by
  let δ : ℝ := val s₀ - 1
  have hδ : 0 < δ := by linarith
  have hδ_le : δ ≤ 1 / 4 := by linarith
  have ht_den : 1 + 2 * δ < t := by linarith
  have ht1 : 1 < t := by linarith
  have hreach := reach_doubling_lower_bound step w val hw0 s₀ k (fun j hj pref hpos =>
    (hstep j hj pref hpos).1)
  have hlem6 := jkz25_lemma6_strong_tail step w val hw0 hw1 k hk s₀ (t := t) (δ := δ)
    hδ.le ht_den (fun j hj pref hpos => by
      refine ⟨fun c hc => ?_, (hstep j hj pref hpos).2⟩
      have h1 := hreach j (by omega) pref hpos
      have h2 := (hstep j hj pref hpos).1 c hc
      have hpow : (2 : ℝ) ^ (j + 1) * δ = 2 * ((2 : ℝ) ^ j * δ) := by rw [pow_succ]; ring
      linarith)
  have hβ0 : betaFunc 0 t δ = (t - (val s₀) ^ 2) / (t - 1 - 2 * δ) := by
    rw [betaFunc_zero]; congr 1; dsimp only [δ]; ring
  have hprod_eq : ((t - (val s₀) ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 k, betaFunc i t δ =
      ∏ i ∈ Finset.Ico 0 k, betaFunc i t δ := by
    rw [← hβ0]
    have hsplit : Finset.Ico 0 k = insert 0 (Finset.Ico 1 k) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
  rw [hprod_eq] at hlem6
  have hβ_bounds : ∀ i : ℕ, 0 ≤ betaFunc i t δ ∧ betaFunc i t δ ≤ 1 := by
    intro i
    cases i with
    | zero =>
        rw [betaFunc_zero]
        have hden : 0 < t - 1 - 2 * δ := by linarith
        have hsq_le : (1 + δ) ^ 2 ≤ t := by
          have : (1 + δ) ^ 2 ≤ 1 + 4 * δ := by nlinarith
          linarith
        have hle1 : (t - (1 + δ) ^ 2) / (t - 1 - 2 * δ) ≤ 1 := by
          rw [div_le_one hden]
          nlinarith [sq_nonneg δ]
        exact ⟨div_nonneg (by linarith) hden.le, hle1⟩
    | succ i' => exact claim4_beta_bounds hδ.le ht_den (i' + 1) (by omega)
  have hunion := one_sub_prod_le_sum_one_sub (Finset.Ico 0 k) (fun i => betaFunc i t δ)
    (fun i _ => (hβ_bounds i).1) (fun i _ => (hβ_bounds i).2)
  have hterm_le : ∀ i : ℕ, 1 - betaFunc i t δ ≤ 2 * δ ^ 2 * ((4 : ℝ) ^ i / (t ^ (2 ^ i) - 1)) := by
    intro i
    rw [one_sub_betaFunc hδ.le ht_den i]
    have hpow2 : ((2 : ℝ) ^ i * δ) ^ 2 = δ ^ 2 * (4 : ℝ) ^ i := by
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num; ring
    rw [hpow2]
    have hf2 : 2 ^ (i + 2) * δ ≤ t ^ (2 ^ i) - 1 := by
      have h1 : 1 + (2 : ℝ) ^ i * (t - 1) ≤ (1 + (t - 1)) ^ (2 ^ i) := by
        simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t - 1) (2 ^ i)
      have hbase : 1 + (t - 1) = t := by ring
      rw [hbase] at h1
      have h4δ : 4 * δ ≤ t - 1 := by linarith
      have hpow_mul : (2 : ℝ) ^ (i + 2) * δ = (2 : ℝ) ^ i * (4 * δ) := by
        rw [pow_add]; norm_num; ring
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i by positivity]
    have hsub_ge : (t ^ (2 ^ i) - 1) / 2 ≤ t ^ (2 ^ i) - (1 + (2 : ℝ) ^ (i + 1) * δ) := by
      have h2pow : (2 : ℝ) ^ (i + 2) * δ = 2 * ((2 : ℝ) ^ (i + 1) * δ) := by
        rw [pow_succ (2 : ℝ) (i + 1)]; ring
      linarith
    have hden_pos : 0 < (t ^ (2 ^ i) - 1) / 2 := by
      have := one_lt_pow₀ ht1 (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0))
      linarith
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ δ ^ 2 * (4 : ℝ) ^ i)
      hden_pos hsub_ge
    calc δ ^ 2 * (4 : ℝ) ^ i / (t ^ (2 ^ i) - (1 + (2 : ℝ) ^ (i + 1) * δ))
        ≤ δ ^ 2 * (4 : ℝ) ^ i / ((t ^ (2 ^ i) - 1) / 2) := hdiv
      _ = 2 * δ ^ 2 * ((4 : ℝ) ^ i / (t ^ (2 ^ i) - 1)) := by
            have hne : t ^ (2 ^ i) - 1 ≠ 0 := by linarith
            field_simp [hne]
  have hsum_ico : ∑ i ∈ Finset.Ico 0 k, (1 - betaFunc i t δ) ≤
      2 * δ ^ 2 * ∑ i ∈ Finset.range (k + 1), (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) := by
    calc ∑ i ∈ Finset.Ico 0 k, (1 - betaFunc i t δ)
        ≤ ∑ i ∈ Finset.Ico 0 k, 2 * δ ^ 2 * ((4 : ℝ) ^ i / (t ^ (2 ^ i) - 1)) :=
            Finset.sum_le_sum fun i _ => hterm_le i
      _ ≤ ∑ i ∈ Finset.range (k + 1), 2 * δ ^ 2 * ((4 : ℝ) ^ i / (t ^ (2 ^ i) - 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega))
              (fun i _ _ => by
                have := one_lt_pow₀ ht1 (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0))
                exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))
      _ = 2 * δ ^ 2 * ∑ i ∈ Finset.range (k + 1), (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) := by
            rw [← Finset.mul_sum]
  have htail := sum_four_pow_div_two_pow_sub_one_le ht1 ht_ub k
  calc trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω))
      ≤ 1 - ∏ i ∈ Finset.Ico 0 k, betaFunc i t δ := hlem6
    _ ≤ ∑ i ∈ Finset.Ico 0 k, (1 - betaFunc i t δ) := hunion
    _ ≤ 2 * δ ^ 2 * ∑ i ∈ Finset.range (k + 1), (4 : ℝ) ^ i / (t ^ (2 ^ i) - 1) := hsum_ico
    _ ≤ 2 * δ ^ 2 * (24 / (t - 1) ^ 2) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 48 * (δ / (t - 1)) ^ 2 := by
          have hne : t - 1 ≠ 0 := by linarith
          field_simp [hne]; ring

end Theorem8DoublingTail

/-! ## Section 3: `opt(m, n)`, `[JKZ25-E3]`, & Repaired `Theorem 9` -/

section Theorem9GeneralTails

/-- Optimal expected max-load scale `opt(m, n)` for `m` balls into `n = 2 ^ ℓ` bins:
- `0` when `m = 0`;
- `ℓ / log₂((2^ℓ * ℓ) / m)` when `1 ≤ m ≤ (1 / 2) * 2^ℓ * ℓ`;
- `m / 2^ℓ` when `m > (1 / 2) * 2^ℓ * ℓ`. -/
noncomputable def optLoad (m ℓ : ℕ) : ℝ :=
  if m = 0 then 0
  else if 2 * m ≤ (2 ^ ℓ : ℕ) * ℓ then
    (ℓ : ℝ) / Real.logb 2 (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ))
  else (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)

/-- Positivity of `optLoad m ℓ` whenever `1 ≤ m` and `1 ≤ ℓ`. -/
theorem optLoad_pos {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) : 0 < optLoad m ℓ := by
  unfold optLoad
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  split_ifs with hreg
  · have harg : 2 ≤ ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hm)]
      exact_mod_cast hreg
    have hlog_ge1 : 1 ≤ Real.logb 2 (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) := by
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [Real.logb, one_le_div hln2]
      exact Real.log_le_log (by norm_num) harg
    exact div_pos (by exact_mod_cast hℓ) (by linarith)
  · positivity

-- Arithmetic helpers for `[JKZ25-E3]`: polynomial vs `2 ^ ℓ` inequalities.
private theorem nat_lt_two_pow : ∀ ℓ : ℕ, ℓ < 2 ^ ℓ
  | 0 => by decide
  | 1 => by decide
  | ℓ + 2 => by
      have ih := nat_lt_two_pow (ℓ + 1)
      have h1 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega

private theorem nat_pow_four_lt_mul_two_pow (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ℓ ^ 4 < 256 * 2 ^ (2 * ℓ) := by
  have hsq : ∀ n : ℕ, n ^ 2 ≤ 16 * 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        by_cases hn : n < 6
        · interval_cases n <;> decide
        · have hge6 : 6 ≤ n := by omega
          have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
          calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
            _ ≤ 2 * (16 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
            _ = 16 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  by_cases h4eq : ℓ = 4
  · subst h4eq; decide
  · have hlt_sq : ℓ ^ 2 < 16 * 2 ^ ℓ := by
      by_cases h5 : ℓ < 6
      · interval_cases ℓ <;> decide
      · have hge6 : ∀ n : ℕ, 6 ≤ n → n ^ 2 < 2 ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
              by_cases h5 : n = 5
              · subst h5; decide
              · have ih' := ih (by omega)
                have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith [show 6 ≤ n by omega]
                calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
                  _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih' (by decide)
                  _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
        have hlt2 := hge6 ℓ (by omega)
        calc ℓ ^ 2 < 2 ^ ℓ := hlt2
          _ ≤ 16 * 2 ^ ℓ := Nat.le_mul_of_pos_left _ (by decide)
    have h4 : ℓ ^ 4 < (16 * 2 ^ ℓ) ^ 2 := by
      calc ℓ ^ 4 = ℓ ^ 2 * ℓ ^ 2 := by ring
        _ < (16 * 2 ^ ℓ) * (16 * 2 ^ ℓ) := Nat.mul_lt_mul_of_lt_of_lt hlt_sq hlt_sq
        _ = (16 * 2 ^ ℓ) ^ 2 := by ring
    have hpow : (16 * 2 ^ ℓ) ^ 2 = 256 * 2 ^ (2 * ℓ) := by
      calc (16 * 2 ^ ℓ) ^ 2 = 256 * (2 ^ ℓ) ^ 2 := by ring
        _ = 256 * 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm ℓ 2]
    exact h4.trans_eq hpow

private theorem nat_pow_five_lt_mul_two_pow (ℓ : ℕ) :
    ℓ ^ 5 < 3125 * 2 ^ ℓ := by
  by_cases hlt : ℓ < 24
  · interval_cases ℓ <;> decide
  · have hge : 24 ≤ ℓ := by omega
    have hdom : ∀ n : ℕ, 24 ≤ n → n ^ 5 < 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
          by_cases h23 : n = 23
          · subst h23; decide
          · have ih' := ih (by omega)
            have hstep : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
              have hn24 : 24 ≤ n := by omega
              have h10 : 10 ≤ n := by omega
              have h10_2 : 10 ≤ n ^ 2 := by nlinarith
              have h10n3 : 10 * n ^ 3 ≤ n ^ 4 :=
                (Nat.mul_le_mul_right (n ^ 3) h10).trans_eq (by ring)
              have h10n2 : 10 * n ^ 2 ≤ n ^ 4 :=
                (Nat.mul_le_mul_right (n ^ 2) h10_2).trans_eq (by ring)
              have h5n1 : 5 * n + 1 ≤ n ^ 2 := by nlinarith
              have hn2_n4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
              have h8n4 : 8 * n ^ 4 ≤ n ^ 5 :=
                (Nat.mul_le_mul_right (n ^ 4) (by omega : 8 ≤ n)).trans_eq (by ring)
              calc (n + 1) ^ 5
                  = n ^ 5 + (5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + (5 * n + 1)) := by ring
                _ ≤ n ^ 5 + (5 * n ^ 4 + n ^ 4 + n ^ 4 + n ^ 4) := by omega
                _ = n ^ 5 + 8 * n ^ 4 := by ring
                _ ≤ n ^ 5 + n ^ 5 := by omega
                _ = 2 * n ^ 5 := by ring
            calc (n + 1) ^ 5 ≤ 2 * n ^ 5 := hstep
              _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih' (by decide)
              _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
    exact lt_of_lt_of_le (hdom ℓ hge) (Nat.le_mul_of_pos_left _ (by decide))

/-- **`[JKZ25-E3]` Small-`m` Unreachability of `r * opt ≤ m` (`jkz25_e3_small_m_six_opt_gt_m`):**
For every `1 ≤ m ≤ 5` and `1 ≤ ℓ`, `m < 6 * optLoad m ℓ`. Consequently, whenever `r ≥ 6`
and `r * optLoad m ℓ ≤ m`, we must have `6 ≤ m` (justifying the `m ≥ 6` regime of `Theorem 9`). -/
theorem jkz25_e3_small_m_six_opt_gt_m {m ℓ : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) (hℓ : 1 ≤ ℓ) :
    (m : ℝ) < 6 * optLoad m ℓ := by
  unfold optLoad
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  split_ifs with hreg
  · have harg : 2 ≤ ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hm1)]
      exact_mod_cast hreg
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pos : 0 < Real.logb 2 (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) := by
      rw [Real.logb]
      have hge1 : 1 ≤ Real.log (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) / Real.log 2 := by
        rw [one_le_div hln2]
        exact Real.log_le_log (by norm_num) harg
      linarith
    rw [mul_div_assoc', lt_div_iff₀ hlog_pos]
    have hpow_nat : ℓ ^ m * 2 ^ (ℓ * m) < m ^ m * 2 ^ (6 * ℓ) := by
      have hm_lt6 : m ≤ 6 := by omega
      have h6_eq : 6 * ℓ = ℓ * m + (6 - m) * ℓ := by
        calc 6 * ℓ = (m + (6 - m)) * ℓ := by congr 1; omega
          _ = ℓ * m + (6 - m) * ℓ := by ring
      rw [h6_eq, pow_add]
      have hcore : ℓ ^ m < m ^ m * 2 ^ ((6 - m) * ℓ) := by
        interval_cases m
        · have h1 := nat_lt_two_pow ℓ
          have h2 : 2 ^ ℓ ≤ 2 ^ (5 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
          norm_num; omega
        · have h1 := nat_lt_two_pow ℓ
          have h2 : ℓ ^ 2 < 2 ^ (2 * ℓ) := by
            calc ℓ ^ 2 < (2 ^ ℓ) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
              _ = 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
          have h3 : 2 ^ (2 * ℓ) ≤ 2 ^ (4 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
          norm_num; omega
        · have h1 := nat_lt_two_pow ℓ
          have h2 : ℓ ^ 3 < 2 ^ (3 * ℓ) := by
            calc ℓ ^ 3 < (2 ^ ℓ) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
              _ = 2 ^ (3 * ℓ) := by rw [← pow_mul, mul_comm]
          have hpos : 0 < 2 ^ ((6 - 3) * ℓ) := Nat.pow_pos (by decide)
          norm_num; omega
        · simpa [show 6 - 4 = 2 by decide] using nat_pow_four_lt_mul_two_pow ℓ hℓ
        · simpa [show 6 - 5 = 1 by decide, one_mul] using nat_pow_five_lt_mul_two_pow ℓ
      calc ℓ ^ m * 2 ^ (ℓ * m)
          < (m ^ m * 2 ^ ((6 - m) * ℓ)) * 2 ^ (ℓ * m) :=
              Nat.mul_lt_mul_of_pos_right hcore (Nat.pow_pos (by decide))
        _ = m ^ m * (2 ^ (ℓ * m) * 2 ^ ((6 - m) * ℓ)) := by ring
    have hpow_real :
        ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ) / (m : ℝ)) ^ m < (2 : ℝ) ^ (6 * ℓ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [div_pow, div_lt_iff₀ (pow_pos hm_pos m)]
      have hcast : ((ℓ ^ m * 2 ^ (ℓ * m) : ℕ) : ℝ) < ((m ^ m * 2 ^ (6 * ℓ) : ℕ) : ℝ) := by
        exact_mod_cast hpow_nat
      push_cast at hcast ⊢
      have hlhs_eq : ((2 : ℝ) ^ ℓ * (ℓ : ℝ)) ^ m = (ℓ : ℝ) ^ m * (2 : ℝ) ^ (ℓ * m) := by
        rw [mul_pow, ← pow_mul, mul_comm ((ℓ : ℝ) ^ m)]
      have hrhs_eq : (2 : ℝ) ^ (6 * ℓ) * (m : ℝ) ^ m = (m : ℝ) ^ m * (2 : ℝ) ^ (6 * ℓ) := by ring
      linarith
    have hlog_lt :
        (m : ℝ) * Real.logb 2 (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) < 6 * (ℓ : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ hln2]
      have h1 : (m : ℝ) * Real.log (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) =
          Real.log ((((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) ^ m) := by
        rw [Real.log_pow]
      have h2 : (6 : ℝ) * (ℓ : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (6 * ℓ)) := by
        rw [Real.log_pow]; push_cast; ring
      rw [h1, h2]
      exact Real.log_lt_log (by positivity) hpow_real
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h2n_lt6 : 2 ^ ℓ < 6 := by
      have hreg2 : 2 ^ ℓ * ℓ < 2 * m := Nat.lt_of_not_ge hreg
      by_cases hℓ3 : 3 ≤ ℓ
      · have : 2 ^ 3 * 3 ≤ 2 ^ ℓ * ℓ :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hℓ3) (by omega : 3 ≤ ℓ)
        omega
      · interval_cases ℓ <;> omega
    have h2n_lt6R : ((2 ^ ℓ : ℕ) : ℝ) < 6 := by exact_mod_cast h2n_lt6
    have hpos2 : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', lt_div_iff₀ hpos2]
    nlinarith

-- Helper: in Case 1 (`2 * m ≤ 2^ℓ * ℓ`), `1 / 2 ≤ optLoad m ℓ`.
private theorem half_le_optLoad_case1 {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (hreg : 2 * m ≤ (2 ^ ℓ : ℕ) * ℓ) : (1 / 2 : ℝ) ≤ optLoad m ℓ := by
  unfold optLoad
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, hreg, ↓reduceIte]
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have harg_ge2 : 2 ≤ ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    exact_mod_cast hreg
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.logb 2 (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) := by
    rw [Real.logb]
    have hge1 : 1 ≤ Real.log (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) / Real.log 2 := by
      rw [one_le_div hln2]
      exact Real.log_le_log (by norm_num) harg_ge2
    linarith
  have harg_le : ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := by
    have hdiv1 : ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ) ≤ ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) :=
      div_le_self (by positivity) hmR
    have hle_2 : (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast (nat_lt_two_pow ℓ).le
    have hmul : ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 * ℓ) := by
      push_cast
      calc (2 : ℝ) ^ ℓ * (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_left hle_2 (by positivity)
        _ = (2 : ℝ) ^ (2 * ℓ) := by rw [← pow_add, two_mul]
    exact hdiv1.trans hmul
  have hlog_le : Real.logb 2 (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) ≤ 2 * (ℓ : ℝ) := by
    rw [Real.logb, div_le_iff₀ hln2]
    have h1 : Real.log (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)) ≤ Real.log ((2 : ℝ) ^ (2 * ℓ)) :=
      Real.log_le_log (by positivity) harg_le
    have h2 : Real.log ((2 : ℝ) ^ (2 * ℓ)) = 2 * (ℓ : ℝ) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; ring
    linarith
  rw [le_div_iff₀ hlog_pos]
  linarith

-- Helper: exponential vs power comparison `Real.exp (r * ℓ / 2) < (2 ^ ℓ) ^ (r - 1)` for `r ≥ 6`.
private theorem exp_half_r_ell_lt_two_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : ℝ} (hr : 6 ≤ r) :
    Real.exp (r * (ℓ : ℝ) / 2) < ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) := by
  have hln2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hineq : r / 2 < (r - 1) * Real.log 2 := by nlinarith
  have hmul : r * (ℓ : ℝ) / 2 < (r - 1) * (ℓ : ℝ) * Real.log 2 := by nlinarith
  have hrhs_eq : ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) = Real.exp ((r - 1) * (ℓ : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    push_cast
    rw [Real.log_pow]
    ring
  rw [hrhs_eq]
  exact Real.exp_lt_exp.mpr hmul

/-- **Repaired Theorem 9 (`jkz25_theorem9_surj_quad_tail`, `[JKZ25-E3]`):**
For integers `ℓ ≥ 1`, `m ≥ 1`, `u ≥ ℓ + 2 * Nat.clog 2 (ℓ * m)`, `n := 2 ^ ℓ`, any `S ⊆ 𝔽₂^u`
of cardinality `m`, and any real `r ≥ 6`,
`Pr_{h ∼ Surj}[M(S, h) ≥ r * optLoad m ℓ] ≤ 48 / (r - 2)^2`. -/
theorem jkz25_theorem9_surj_quad_tail {u ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hu : ℓ + 2 * Nat.clog 2 (ℓ * m) ≤ u) (S : Finset (Cube u)) (hS : S.card = m)
    {r : ℝ} (hr : 6 ≤ r) :
    let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty (by omega)
    probEvent (unifProbDist (SurjF2LinearMap u ℓ))
      (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) ≤ 48 / (r - 2) ^ 2 := by
  classical
  let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty (by omega)
  dsimp only
  have hℓu : ℓ ≤ u := by omega
  by_cases hvac : (m : ℝ) < r * optLoad m ℓ
  · have hzero : probEvent (unifProbDist (SurjF2LinearMap u ℓ))
        (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun h _ => ?_
      have hle : (maxLoad S h.1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hS ▸ maxLoad_le_card S h.1
      have hnot : ¬ (r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) := by linarith
      simp [hnot]
    rw [hzero]
    positivity
  · have hle_m : r * optLoad m ℓ ≤ (m : ℝ) := le_of_not_gt hvac
    have hm6 : 6 ≤ m := by
      by_contra hm_lt
      have hsmall := jkz25_e3_small_m_six_opt_gt_m hm (by omega) hℓ
      have hopt_nn : 0 ≤ optLoad m ℓ := (optLoad_pos hm hℓ).le
      have h6le : 6 * optLoad m ℓ ≤ r * optLoad m ℓ := mul_le_mul_of_nonneg_right hr hopt_nn
      linarith
    let k : ℕ := u - ℓ
    have hk_pow : (ℓ * m) ^ 2 ≤ 2 ^ k := by
      have h1 : ℓ * m ≤ 2 ^ Nat.clog 2 (ℓ * m) := Nat.le_pow_clog (by decide) (ℓ * m)
      have h2 : (ℓ * m) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (ℓ * m)) := by
        calc (ℓ * m) ^ 2 ≤ (2 ^ Nat.clog 2 (ℓ * m)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 2 ^ (2 * Nat.clog 2 (ℓ * m)) := by rw [← pow_mul, mul_comm]
      exact le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hclog_ge1 : 1 ≤ Nat.clog 2 (ℓ * m) := by
      apply Nat.clog_pos (by decide)
      nlinarith
    have hk_ge2 : 2 ≤ k := by omega
    have hk_pos : 1 ≤ k := by omega
    have hm_ne : m ≠ 0 := by omega
    by_cases hreg : 2 * m ≤ (2 ^ ℓ : ℕ) * ℓ
    · have hopt_half := half_le_optLoad_case1 hm hℓ hreg
      have hr_le : r ≤ 2 * (m : ℝ) := by linarith [mul_le_mul_of_nonneg_left hopt_half (by linarith : 0 ≤ r)]
      let b : ℝ := ((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ)
      have hb_ge2 : 2 ≤ b := by
        dsimp only [b]; rw [le_div_iff₀ (by exact_mod_cast hm)]; exact_mod_cast hreg
      have hb_gt1 : 1 < b := by linarith
      have hb_pow_opt : b ^ optLoad m ℓ = ((2 ^ ℓ : ℕ) : ℝ) := by
        have hopt_eq : optLoad m ℓ = (ℓ : ℝ) / Real.logb 2 b := by
          unfold optLoad; simp only [hm_ne, hreg, ↓reduceIte]; rfl
        rw [hopt_eq, Real.rpow_def_of_pos (by linarith)]
        have hb_log_pos : 0 < Real.log b := Real.log_pos hb_gt1
        have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have harg_eq : Real.log b * ((ℓ : ℝ) / Real.logb 2 b) = (ℓ : ℝ) * Real.log 2 := by
          rw [Real.logb]
          field_simp [hb_log_pos.ne', hln2_pos.ne']
        rw [harg_eq, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        push_cast; rfl
      have h0_eq : potential S b (subspaceInit u).vecs =
          1 + (m : ℝ) * (b - 1) / (2 ^ u : ℝ) := by
        change potential S b (Fin.elim0 : Fin 0 → Cube u) = _
        rw [potential_zero_eq, hS]
        have h2u_ne : (2 : ℝ) ^ u ≠ 0 := by positivity
        field_simp [h2u_ne]; ring
      have h0_gt1 : 1 < potential S b (subspaceInit u).vecs := by
        rw [h0_eq]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have : 0 < (m : ℝ) * (b - 1) / (2 ^ u : ℝ) := div_pos (mul_pos hm_pos (by linarith)) (by positivity)
        linarith
      have h0_sub_le : potential S b (subspaceInit u).vecs - 1 ≤ (ℓ : ℝ) / (2 ^ k : ℝ) := by
        rw [h0_eq]
        have h2u : (2 : ℝ) ^ u = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hℓu]
        rw [h2u]
        have hmb : (m : ℝ) * (b - 1) ≤ (2 ^ ℓ : ℝ) * (ℓ : ℝ) := by
          dsimp only [b]
          have hm_neR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
          have h1 : (m : ℝ) * (((((2 ^ ℓ : ℕ) * ℓ : ℕ) : ℝ)) / (m : ℝ) - 1) =
              ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) - (m : ℝ) := by
            push_cast; field_simp [hm_neR]
          rw [h1]
          push_cast
          linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
        calc 1 + (m : ℝ) * (b - 1) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) - 1
            = (m : ℝ) * (b - 1) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) := by ring
          _ ≤ ((2 : ℝ) ^ ℓ * (ℓ : ℝ)) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) :=
              div_le_div_of_nonneg_right hmb (by positivity)
          _ = (ℓ : ℝ) / (2 ^ k : ℝ) := by
              have h2ℓ_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
              field_simp [h2ℓ_ne]
      let t : ℝ := 1 + r * (ℓ : ℝ) / (2 ^ k : ℝ)
      have ht_lb : 1 + 4 * (potential S b (subspaceInit u).vecs - 1) ≤ t := by
        dsimp only [t]
        have h4r : 4 * (potential S b (subspaceInit u).vecs - 1) ≤ 4 * ((ℓ : ℝ) / (2 ^ k : ℝ)) :=
          mul_le_mul_of_nonneg_left h0_sub_le (by norm_num)
        have h4ℓ : 4 * ((ℓ : ℝ) / (2 ^ k : ℝ)) ≤ r * (ℓ : ℝ) / (2 ^ k : ℝ) := by
          rw [show r * (ℓ : ℝ) / (2 ^ k : ℝ) = r * ((ℓ : ℝ) / (2 ^ k : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have ht_ub : t ≤ 2 := by
        dsimp only [t]
        have hnum : r * (ℓ : ℝ) ≤ (2 ^ k : ℝ) := by
          have hℓm : (ℓ : ℝ) * (m : ℝ) ≥ 6 := by
            have : 6 ≤ ℓ * m := by nlinarith
            exact_mod_cast this
          have hk_real : ((ℓ : ℝ) * (m : ℝ)) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk_pow
          calc r * (ℓ : ℝ) ≤ (2 * (m : ℝ)) * (ℓ : ℝ) :=
                mul_le_mul_of_nonneg_right hr_le (by positivity)
            _ = 2 * ((ℓ : ℝ) * (m : ℝ)) := by ring
            _ ≤ ((ℓ : ℝ) * (m : ℝ)) ^ 2 := by nlinarith
            _ ≤ (2 : ℝ) ^ k := hk_real
        have hdiv : r * (ℓ : ℝ) / (2 ^ k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hnum
        linarith
      have ht_pow_lt : t ^ (2 ^ (k - 1)) < ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) := by
        have h1 : t ^ (2 ^ (k - 1)) ≤ Real.exp (r * (ℓ : ℝ) / 2) := by
          have hadd := Real.add_one_le_exp (r * (ℓ : ℝ) / (2 ^ k : ℝ))
          have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ t)
            (by simpa [t, add_comm] using hadd) (2 ^ (k - 1))
          have hexp : (Real.exp (r * (ℓ : ℝ) / (2 ^ k : ℝ))) ^ (2 ^ (k - 1)) =
              Real.exp (r * (ℓ : ℝ) / 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            have hk_eq : k = (k - 1) + 1 := by omega
            have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
            conv_lhs => rw [hk_eq, pow_succ]
            push_cast
            field_simp [hne]
          exact hpow.trans_eq hexp
        exact lt_of_le_of_lt h1 (exp_half_r_ell_lt_two_pow hℓ hr)
      have hev_sub :
          probEvent (unifProbDist (SurjF2LinearMap u ℓ))
            (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) ≤
          trajProb (subspaceStep u) (subspaceWeight u) k (subspaceInit u)
            (fun ω => t ^ (2 ^ (k - 1)) ≤
              potential S b (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs) := by
        have hsurj_mono :
            probEvent (unifProbDist (SurjF2LinearMap u ℓ))
              (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) ≤
            probEvent (unifProbDist (SurjF2LinearMap u ℓ))
              (fun h => ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
                b ^ (S.filter fun z => x + z ∈ kerFinset h.1).card / ((2 ^ ℓ : ℕ) : ℝ)) := by
          refine probEvent_mono _ fun h hh => ?_
          have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; omega)
          obtain ⟨y, hy⟩ := exists_bin_eq_maxLoad S h.1 hS_ne
          obtain ⟨x, hx⟩ := h.2 y
          refine ⟨x, ?_⟩
          have hfilt : (S.filter fun z => x + z ∈ kerFinset h.1).card = maxLoad S h.1 := by
            rw [← hy]
            congr 1; ext z
            simp only [Finset.mem_filter, kerFinset, Finset.mem_univ, true_and]
            rw [← evalF2_eq_iff_add_ker, hx, eq_comm]
          rw [hfilt]
          have hpow_ge : ((2 ^ ℓ : ℕ) : ℝ) ^ r ≤ b ^ (maxLoad S h.1) := by
            have hlhs : ((2 ^ ℓ : ℕ) : ℝ) ^ r = b ^ (r * optLoad m ℓ) := by
              rw [← hb_pow_opt, ← Real.rpow_mul (by linarith), mul_comm]
            rw [hlhs, ← Real.rpow_natCast b]
            exact Real.rpow_le_rpow_of_exponent_le hb_gt1.le hh
          have hdiv_ge : ((2 ^ ℓ : ℕ) : ℝ) ^ r / ((2 ^ ℓ : ℕ) : ℝ) ≤
              b ^ (maxLoad S h.1) / ((2 ^ ℓ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hpow_ge (by positivity)
          have hlhs_div : ((2 ^ ℓ : ℕ) : ℝ) ^ r / ((2 ^ ℓ : ℕ) : ℝ) =
              ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) := by
            conv_lhs => rhs; rw [← Real.rpow_one ((2 ^ ℓ : ℕ) : ℝ)]
            rw [← Real.rpow_sub (by positivity)]
          linarith
        have hP_eq :
            probEvent (unifProbDist (SurjF2LinearMap u ℓ))
              (fun h => ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
                b ^ (S.filter fun z => x + z ∈ kerFinset h.1).card / ((2 ^ ℓ : ℕ) : ℝ)) =
            ∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u =>
                ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
                  b ^ (cosetLoad S (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs x) /
                    ((2 ^ ℓ : ℕ) : ℝ)),
              trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω := by
          have heq := subspaceTraj_prob_eq_surjF2_prob hℓu
            (fun V => ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
              b ^ (S.filter fun z => x + z ∈ V).card / ((2 ^ ℓ : ℕ) : ℝ))
          have hcos : ∀ {i : ℕ} (vs : Fin i → Cube u) (x : Cube u),
              cosetLoad S vs x = (S.filter fun z => x + z ∈ spanFinset vs).card := fun _ _ => rfl
          simp_rw [hcos]
          convert heq.symm
        have htraj_le :
            (∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u =>
                ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
                  b ^ (cosetLoad S (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs x) /
                    ((2 ^ ℓ : ℕ) : ℝ)),
              trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω) ≤
            trajProb (subspaceStep u) (subspaceWeight u) k (subspaceInit u)
              (fun ω => t ^ (2 ^ (k - 1)) ≤
                potential S b (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs) := by
          unfold trajProb
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hpos : 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω
          · have hli := (subspace_runSeqStep_pos_weight k (Nat.sub_le u ℓ) ω).1.mp hpos
            obtain ⟨hdim, _, _⟩ := (subspace_runSeqStep_pos_weight k (Nat.sub_le u ℓ) ω).2 hli
            split_ifs with hex hpot
            · exact le_rfl
            · exfalso; apply hpot
              obtain ⟨x, hx⟩ := hex
              have hlem1x := lemma1_heavy_bin_potential_lb
                (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim_le S
                (runSeqStep (subspaceStep u) (subspaceInit u) ω).indep hb_gt1.le ⟨x, le_rfl⟩
              have huk : (2 ^ (u - (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim) : ℝ) =
                  ((2 ^ ℓ : ℕ) : ℝ) := by
                rw [hdim]; have hsub : u - k = ℓ := by omega
                rw [hsub]; push_cast; rfl
              rw [huk] at hlem1x
              exact le_trans ht_pow_lt.le (le_trans hx hlem1x)
            · exact hpos.le
            · exact le_rfl
          · have hw0 : trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω = 0 :=
              le_antisymm (le_of_not_gt hpos)
                (trajWeight_nonneg _ _ (subspaceWeight_nonneg u) _ _)
            simp only [hw0, ite_self, le_refl]
        exact le_trans hsurj_mono (hP_eq ▸ htraj_le)
      have hthm8 := jkz25_theorem8_doubling_tail (subspaceStep u) (subspaceWeight u)
        (fun s => potential S b s.vecs) (subspaceWeight_nonneg u) (subspaceWeight_sum_one u)
        k hk_pos (subspaceInit u) h0_gt1 ht_lb ht_ub (fun j hj pref hpos => by
          have hju : j < u := by omega
          have hlaw := subspace_potential_step_laws S (show 0 ≤ b by linarith) j hju pref hpos
          refine ⟨fun c hc => ?_, hlaw.2⟩
          have hdoub := (hlaw.1 c hc).1
          linarith)
      have hratio : 48 * ((potential S b (subspaceInit u).vecs - 1) / (t - 1)) ^ 2 ≤
          48 / (r - 2) ^ 2 := by
        have ht_sub_pos : 0 < t - 1 := by linarith
        have hqt : (potential S b (subspaceInit u).vecs - 1) / (t - 1) ≤ 1 / r := by
          have ht_sub_eq : t - 1 = r * (ℓ : ℝ) / (2 ^ k : ℝ) := by dsimp only [t]; ring
          rw [ht_sub_eq]
          have hdiv : (potential S b (subspaceInit u).vecs - 1) / (r * (ℓ : ℝ) / (2 ^ k : ℝ)) ≤
              ((ℓ : ℝ) / (2 ^ k : ℝ)) / (r * (ℓ : ℝ) / (2 ^ k : ℝ)) :=
            div_le_div_of_nonneg_right h0_sub_le (by positivity)
          have hsimp : ((ℓ : ℝ) / (2 ^ k : ℝ)) / (r * (ℓ : ℝ) / (2 ^ k : ℝ)) = 1 / r := by
            have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hℓR, h2k_ne, show r ≠ 0 by linarith]
          exact hdiv.trans_eq hsimp
        have hqt_nn : 0 ≤ (potential S b (subspaceInit u).vecs - 1) / (t - 1) :=
          div_nonneg (by linarith) ht_sub_pos.le
        have hr_le_inv : (1 / r) ^ 2 ≤ (1 / (r - 2)) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        calc 48 * ((potential S b (subspaceInit u).vecs - 1) / (t - 1)) ^ 2
            ≤ 48 * (1 / r) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqt_nn hqt 2) (by norm_num)
          _ ≤ 48 * (1 / (r - 2)) ^ 2 := mul_le_mul_of_nonneg_left hr_le_inv (by norm_num)
          _ = 48 / (r - 2) ^ 2 := by
                have hne : r - 2 ≠ 0 := by linarith
                field_simp [hne]
      exact le_trans hev_sub (le_trans hthm8 hratio)
    · have hreg2 : (2 ^ ℓ : ℕ) * ℓ < 2 * m := Nat.lt_of_not_ge hreg
      have hopt_eq : optLoad m ℓ = (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) := by
        unfold optLoad; simp only [hm_ne, hreg, ↓reduceIte]
      have hr_le : r ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
        rw [hopt_eq] at hle_m
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have h1 : r * (m : ℝ) ≤ (m : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) :=
          (div_le_iff₀ (by positivity)).mp (by simpa [mul_div_assoc'] using hle_m)
        nlinarith
      let b : ℝ := 2
      have hb_ge1 : (1 : ℝ) ≤ b := by norm_num
      have h0_eq : potential S b (subspaceInit u).vecs = 1 + (m : ℝ) / (2 ^ u : ℝ) := by
        change potential S b (Fin.elim0 : Fin 0 → Cube u) = _
        rw [potential_zero_eq, hS]
        have h2u_ne : (2 : ℝ) ^ u ≠ 0 := by positivity
        dsimp only [b]; field_simp [h2u_ne]; ring
      have h0_gt1 : 1 < potential S b (subspaceInit u).vecs := by
        rw [h0_eq]
        have : 0 < (m : ℝ) / (2 ^ u : ℝ) := div_pos (by exact_mod_cast hm) (by positivity)
        linarith
      let t : ℝ := 1 + (r - 2) * (m : ℝ) / (2 ^ u : ℝ)
      have ht_lb : 1 + 4 * (potential S b (subspaceInit u).vecs - 1) ≤ t := by
        rw [h0_eq]
        dsimp only [t]
        have h4 : 4 * ((m : ℝ) / (2 ^ u : ℝ)) ≤ (r - 2) * ((m : ℝ) / (2 ^ u : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [show (r - 2) * (m : ℝ) / (2 ^ u : ℝ) = (r - 2) * ((m : ℝ) / (2 ^ u : ℝ)) by ring]
        linarith
      have ht_ub : t ≤ 2 := by
        dsimp only [t]
        have hnum : (r - 2) * (m : ℝ) ≤ (2 ^ u : ℝ) := by
          have h1 : (r - 2) * (m : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h2 : (m : ℝ) ≤ (2 : ℝ) ^ k := by
            have hm_le : m ≤ ℓ * m := Nat.le_mul_of_pos_left m hℓ
            have hk_m : m ≤ (ℓ * m) ^ 2 := le_trans hm_le (Nat.le_self_pow (by decide) _)
            have h2a : (m : ℝ) ≤ ((ℓ * m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hk_m
            have h2b : ((ℓ * m : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk_pow
            exact h2a.trans h2b
          have h2u : (2 : ℝ) ^ u = ((2 ^ ℓ : ℕ) : ℝ) * (2 : ℝ) ^ k := by
            push_cast; rw [← pow_add, Nat.add_sub_cancel' hℓu]
          rw [h2u]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hdiv : (r - 2) * (m : ℝ) / (2 ^ u : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hnum
        linarith
      have ht_pow_le : t ^ (2 ^ (k - 1)) ≤ (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by
        have hadd := Real.add_one_le_exp ((r - 2) * (m : ℝ) / (2 ^ u : ℝ))
        have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ t)
          (by simpa [t, add_comm] using hadd) (2 ^ (k - 1))
        have hexp : (Real.exp ((r - 2) * (m : ℝ) / (2 ^ u : ℝ))) ^ (2 ^ (k - 1)) =
            Real.exp ((r - 2) * (m : ℝ) / (2 * ((2 ^ ℓ : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have h2u : (2 : ℝ) ^ u = ((2 ^ ℓ : ℕ) : ℝ) * (2 : ℝ) ^ k := by
            push_cast; rw [← pow_add, Nat.add_sub_cancel' hℓu]
          have hk_eq : k = (k - 1) + 1 := by omega
          have h2u' : (2 : ℝ) ^ u = ((2 ^ ℓ : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (k - 1)) := by
            rw [h2u]; conv_lhs => rhs; rw [hk_eq, pow_succ]
            ring
          rw [h2u']
          have hne1 : ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
          push_cast
          field_simp [hne1, hne2]
        have hexp_le : Real.exp ((r - 2) * (m : ℝ) / (2 * ((2 ^ ℓ : ℕ) : ℝ))) ≤
            (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          apply Real.exp_le_exp.mpr
          have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hnn : 0 ≤ (r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) :=
            div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
          calc (r - 2) * (m : ℝ) / (2 * ((2 ^ ℓ : ℕ) : ℝ))
              = (1 / 2 : ℝ) * ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by ring
            _ ≤ Real.log 2 * ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hln2 hnn
        exact le_trans (hpow.trans_eq hexp) hexp_le
      have hev_sub :
          probEvent (unifProbDist (SurjF2LinearMap u ℓ))
            (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) ≤
          trajProb (subspaceStep u) (subspaceWeight u) k (subspaceInit u)
            (fun ω => t ^ (2 ^ (k - 1)) ≤
              potential S b (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs) := by
        have hsurj_mono :
            probEvent (unifProbDist (SurjF2LinearMap u ℓ))
              (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) ≤
            probEvent (unifProbDist (SurjF2LinearMap u ℓ))
              (fun h => ∃ x : Cube u, (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
                (2 : ℝ) ^ (S.filter fun z => x + z ∈ kerFinset h.1).card / ((2 ^ ℓ : ℕ) : ℝ)) := by
          refine probEvent_mono _ fun h hh => ?_
          rw [hopt_eq] at hh
          have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; omega)
          obtain ⟨y, hy⟩ := exists_bin_eq_maxLoad S h.1 hS_ne
          obtain ⟨x, hx⟩ := h.2 y
          refine ⟨x, ?_⟩
          have hfilt : (S.filter fun z => x + z ∈ kerFinset h.1).card = maxLoad S h.1 := by
            rw [← hy]
            congr 1; ext z
            simp only [Finset.mem_filter, kerFinset, Finset.mem_univ, true_and]
            rw [← evalF2_eq_iff_add_ker, hx, eq_comm]
          rw [hfilt]
          have hexp_ge : (r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) + (ℓ : ℝ) ≤ (maxLoad S h.1 : ℝ) := by
            have hℓ_le : (ℓ : ℝ) ≤ 2 * ((m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by
              rw [show 2 * ((m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) = 2 * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) by ring]
              rw [le_div_iff₀ (by positivity)]
              have : ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ 2 * (m : ℝ) := by
                exact_mod_cast hreg2.le
              linarith
            have hsplit : (r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) +
                2 * ((m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) = r * ((m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by ring
            linarith
          have hpow_ge : (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) + (ℓ : ℝ)) ≤
              (2 : ℝ) ^ (maxLoad S h.1) := by
            rw [← Real.rpow_natCast (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
          have hlhs : (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) + (ℓ : ℝ)) /
              ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
            have h2ℓ_eq : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by push_cast; rfl
            rw [h2ℓ_eq]
            field_simp [show (2 : ℝ) ^ ℓ ≠ 0 by positivity]
          linarith [div_le_div_of_nonneg_right hpow_ge (by positivity : (0 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ))]
        have hP_eq :
            probEvent (unifProbDist (SurjF2LinearMap u ℓ))
              (fun h => ∃ x : Cube u, (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
                (2 : ℝ) ^ (S.filter fun z => x + z ∈ kerFinset h.1).card / ((2 ^ ℓ : ℕ) : ℝ)) =
            ∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u =>
                ∃ x : Cube u, (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
                  (2 : ℝ) ^ (cosetLoad S (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs x) /
                    ((2 ^ ℓ : ℕ) : ℝ)),
              trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω := by
          have heq := subspaceTraj_prob_eq_surjF2_prob hℓu
            (fun V => ∃ x : Cube u, (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
              (2 : ℝ) ^ (S.filter fun z => x + z ∈ V).card / ((2 ^ ℓ : ℕ) : ℝ))
          have hcos : ∀ {i : ℕ} (vs : Fin i → Cube u) (x : Cube u),
              cosetLoad S vs x = (S.filter fun z => x + z ∈ spanFinset vs).card := fun _ _ => rfl
          simp_rw [hcos]
          convert heq.symm
        have htraj_le :
            (∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u =>
                ∃ x : Cube u, (2 : ℝ) ^ ((r - 2) * (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
                  (2 : ℝ) ^ (cosetLoad S (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs x) /
                    ((2 ^ ℓ : ℕ) : ℝ)),
              trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω) ≤
            trajProb (subspaceStep u) (subspaceWeight u) k (subspaceInit u)
              (fun ω => t ^ (2 ^ (k - 1)) ≤
                potential S b (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs) := by
          unfold trajProb
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hpos : 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω
          · have hli := (subspace_runSeqStep_pos_weight k (Nat.sub_le u ℓ) ω).1.mp hpos
            obtain ⟨hdim, _, _⟩ := (subspace_runSeqStep_pos_weight k (Nat.sub_le u ℓ) ω).2 hli
            split_ifs with hex hpot
            · exact le_rfl
            · exfalso; apply hpot
              obtain ⟨x, hx⟩ := hex
              have hlem1x := lemma1_heavy_bin_potential_lb
                (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim_le S
                (runSeqStep (subspaceStep u) (subspaceInit u) ω).indep hb_ge1 ⟨x, le_rfl⟩
              have huk : (2 ^ (u - (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim) : ℝ) =
                  ((2 ^ ℓ : ℕ) : ℝ) := by
                rw [hdim]; have hsub : u - k = ℓ := by omega
                rw [hsub]; push_cast; rfl
              rw [huk] at hlem1x
              exact le_trans ht_pow_le (le_trans hx hlem1x)
            · exact hpos.le
            · exact le_rfl
          · have hw0 : trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω = 0 :=
              le_antisymm (le_of_not_gt hpos)
                (trajWeight_nonneg _ _ (subspaceWeight_nonneg u) _ _)
            simp only [hw0, ite_self, le_refl]
        exact le_trans hsurj_mono (hP_eq ▸ htraj_le)
      have hthm8 := jkz25_theorem8_doubling_tail (subspaceStep u) (subspaceWeight u)
        (fun s => potential S b s.vecs) (subspaceWeight_nonneg u) (subspaceWeight_sum_one u)
        k hk_pos (subspaceInit u) h0_gt1 ht_lb ht_ub (fun j hj pref hpos => by
          have hju : j < u := by omega
          have hlaw := subspace_potential_step_laws S (show 0 ≤ b by norm_num) j hju pref hpos
          refine ⟨fun c hc => ?_, hlaw.2⟩
          have hdoub := (hlaw.1 c hc).1
          linarith)
      have hratio : 48 * ((potential S b (subspaceInit u).vecs - 1) / (t - 1)) ^ 2 =
          48 / (r - 2) ^ 2 := by
        rw [h0_eq]
        have hsub0 : 1 + (m : ℝ) / (2 ^ u : ℝ) - 1 = (m : ℝ) / (2 ^ u : ℝ) := by ring
        have hsubt : t - 1 = (r - 2) * (m : ℝ) / (2 ^ u : ℝ) := by dsimp only [t]; ring
        rw [hsub0, hsubt]
        have hm_neR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
        have h2u_ne : (2 : ℝ) ^ u ≠ 0 := by positivity
        have hr_ne : r - 2 ≠ 0 := by linarith
        field_simp [hm_neR, h2u_ne, hr_ne]
      exact le_trans hev_sub (le_trans hthm8 (le_of_eq hratio))

end Theorem9GeneralTails

/-! ## Section 4: Appendix A.1 (`Theorem 10`), `Theorem 11`, & `Theorem 1` -/

section UnconditionalAndExpected

-- Helper: uniform probability equals filtered cardinality divided by total cardinality.
private theorem probEvent_unif_eq_card_div {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    probEvent (unifProbDist α) P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold probEvent unifProbDist
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]

-- Split uniform probability over `F2LinearMap u ℓ` into `¬ IsSurjF2` + surjective uniform prob.
private theorem probEvent_unif_le_not_surj_add_surj {u ℓ : ℕ} (hℓu : ℓ ≤ u)
    (P : F2LinearMap u ℓ → Prop) [DecidablePred P] :
    let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
    probEvent (unifProbDist (F2LinearMap u ℓ)) P ≤
      probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => ¬ IsSurjF2 h) +
      probEvent (unifProbDist (SurjF2LinearMap u ℓ)) (fun h => P h.1) := by
  classical
  let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
  dsimp only
  have hcard_le : Fintype.card (SurjF2LinearMap u ℓ) ≤ Fintype.card (F2LinearMap u ℓ) := by
    simpa [Fintype.card_subtype] using
      Finset.card_le_univ (Finset.univ.filter fun h : F2LinearMap u ℓ => IsSurjF2 h)
  have hcardS_pos : 0 < (Fintype.card (SurjF2LinearMap u ℓ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := SurjF2LinearMap u ℓ)
  rw [probEvent_unif_eq_card_div P,
    probEvent_unif_eq_card_div (fun h : F2LinearMap u ℓ => ¬ IsSurjF2 h),
    probEvent_unif_eq_card_div (fun h : SurjF2LinearMap u ℓ => P h.1)]
  have hsplit : (Finset.univ.filter P).card ≤
      (Finset.univ.filter fun h : F2LinearMap u ℓ => ¬ IsSurjF2 h).card +
      (Finset.univ.filter fun h : SurjF2LinearMap u ℓ => P h.1).card := by
    have hcov : Finset.univ.filter P ⊆
        (Finset.univ.filter fun h : F2LinearMap u ℓ => ¬ IsSurjF2 h) ∪
        (Finset.univ.filter fun h : F2LinearMap u ℓ => IsSurjF2 h ∧ P h) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hh ⊢
      by_cases hs : IsSurjF2 h
      · exact Or.inr ⟨hs, hh⟩
      · exact Or.inl hs
    have hbij : (Finset.univ.filter fun h : F2LinearMap u ℓ => IsSurjF2 h ∧ P h).card =
        (Finset.univ.filter fun h : SurjF2LinearMap u ℓ => P h.1).card := by
      refine Finset.card_bij (fun h hh => ⟨h, (Finset.mem_filter.mp hh).2.1⟩) ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh.2
      · intro _ _ _ _ heq; exact congrArg Subtype.val heq
      · intro hs hhs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhs ⊢
        exact ⟨hs.1, ⟨hs.2, hhs⟩, Subtype.ext rfl⟩
    calc (Finset.univ.filter P).card
        ≤ ((Finset.univ.filter fun h : F2LinearMap u ℓ => ¬ IsSurjF2 h) ∪
            (Finset.univ.filter fun h : F2LinearMap u ℓ => IsSurjF2 h ∧ P h)).card :=
            Finset.card_le_card hcov
      _ ≤ (Finset.univ.filter fun h : F2LinearMap u ℓ => ¬ IsSurjF2 h).card +
            (Finset.univ.filter fun h : F2LinearMap u ℓ => IsSurjF2 h ∧ P h).card :=
            Finset.card_union_le _ _
      _ = _ := by rw [hbij]
  have hle_split : ((Finset.univ.filter P).card : ℝ) / (Fintype.card (F2LinearMap u ℓ) : ℝ) ≤
      ((Finset.univ.filter fun h : F2LinearMap u ℓ => ¬ IsSurjF2 h).card : ℝ) /
        (Fintype.card (F2LinearMap u ℓ) : ℝ) +
      ((Finset.univ.filter fun h : SurjF2LinearMap u ℓ => P h.1).card : ℝ) /
        (Fintype.card (F2LinearMap u ℓ) : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsplit) (by positivity)
  have hsecond : ((Finset.univ.filter fun h : SurjF2LinearMap u ℓ => P h.1).card : ℝ) /
        (Fintype.card (F2LinearMap u ℓ) : ℝ) ≤
      ((Finset.univ.filter fun h : SurjF2LinearMap u ℓ => P h.1).card : ℝ) /
        (Fintype.card (SurjF2LinearMap u ℓ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hcardS_pos (by exact_mod_cast hcard_le)
  linarith

-- Image Finset of a linear map `h : F2LinearMap u ℓ`.
private noncomputable def imFinset {u ℓ : ℕ} (h : F2LinearMap u ℓ) : Finset (Cube ℓ) :=
  (Finset.univ : Finset (Cube u)).image (evalF2 h)

-- Kernel-image cardinality formula `|ker h| * |im h| = 2^u` and non-surjectivity lower bound.
private theorem card_ker_mul_card_im {u ℓ : ℕ} (h : F2LinearMap u ℓ) :
    (kerFinset h).card * (imFinset h).card = 2 ^ u := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := evalF2 h) (s := Finset.univ)
    (t := imFinset h) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hconst : ∀ y ∈ imFinset h,
      (Finset.univ.filter fun x : Cube u => evalF2 h x = y).card = (kerFinset h).card := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun x _ => x₀ + x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and, evalF2_add, hx,
        cube_add_self]
    · intro x₁ _ x₂ _ heq
      calc x₁ = x₀ + (x₀ + x₁) := (cube_add_cancel_left x₀ x₁).symm
        _ = x₀ + (x₀ + x₂) := by rw [heq]
        _ = x₂ := cube_add_cancel_left x₀ x₂
    · intro z hz
      simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨x₀ + z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, cube_add_cancel_left x₀ z⟩
      rw [evalF2_add, hz, add_zero]
  rw [Finset.card_univ, card_cube] at hfib
  rw [hfib]
  have hsum : ∑ y ∈ imFinset h, (Finset.univ.filter fun x : Cube u => evalF2 h x = y).card =
      ∑ _y ∈ imFinset h, (kerFinset h).card := Finset.sum_congr rfl hconst
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem card_ker_ge_of_le {u ℓ : ℕ} (hℓu : ℓ ≤ u) (h : F2LinearMap u ℓ) :
    2 ^ (u - ℓ) ≤ (kerFinset h).card ∧
    (¬ IsSurjF2 h → 2 * 2 ^ (u - ℓ) ≤ (kerFinset h).card) := by
  have hmul := card_ker_mul_card_im h
  have him_le : (imFinset h).card ≤ 2 ^ ℓ := by
    simpa [card_cube] using Finset.card_le_univ (imFinset h)
  have h2u : 2 ^ u = 2 ^ (u - ℓ) * 2 ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓu]
  have hge : 2 ^ (u - ℓ) ≤ (kerFinset h).card := by
    by_contra hlt
    have hlt_ker : (kerFinset h).card < 2 ^ (u - ℓ) := Nat.lt_of_not_ge hlt
    have him_pos : 0 < 2 ^ ℓ := Nat.pow_pos (by decide)
    have h1 : (kerFinset h).card * (imFinset h).card < 2 ^ (u - ℓ) * 2 ^ ℓ := by
      nlinarith
    omega
  refine ⟨hge, fun hns => ?_⟩
  have hmiss : ∃ y₀ : Cube ℓ, y₀ ∉ imFinset h := by
    by_contra hall
    push Not at hall
    apply hns
    intro y
    exact Finset.mem_image.mp (hall y) |> fun ⟨x, _, hx⟩ => ⟨x, hx⟩
  obtain ⟨y₀, hy₀⟩ := hmiss
  let shifted := (imFinset h).image (fun y => y + y₀)
  have hdisj : Disjoint (imFinset h) shifted := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨y₁, hy₁, hy_eq⟩ := Finset.mem_image.mp hy2
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy1
    apply hy₀
    refine Finset.mem_image.mpr ⟨x + x₁, Finset.mem_univ _, ?_⟩
    calc evalF2 h (x + x₁) = evalF2 h x + evalF2 h x₁ := evalF2_add h x x₁
      _ = (evalF2 h x₁ + y₀) + evalF2 h x₁ := by rw [hy_eq]
      _ = y₀ := by rw [add_comm (evalF2 h x₁) y₀, cube_add_cancel_right]
  have hsh_card : shifted.card = (imFinset h).card := by
    refine Finset.card_image_of_injective _ fun a b heq => ?_
    calc a = (a + y₀) + y₀ := (cube_add_cancel_right a y₀).symm
      _ = (b + y₀) + y₀ := by rw [heq]
      _ = b := cube_add_cancel_right b y₀
  have h2im : 2 * (imFinset h).card ≤ 2 ^ ℓ := by
    have hunion : (imFinset h ∪ shifted).card ≤ 2 ^ ℓ := by
      simpa [card_cube] using Finset.card_le_univ (imFinset h ∪ shifted)
    rw [Finset.card_union_of_disjoint hdisj, hsh_card] at hunion
    omega
  by_contra hlt2
  have hlt_ker2 : (kerFinset h).card < 2 * 2 ^ (u - ℓ) := Nat.lt_of_not_ge hlt2
  have him_pos : 0 < 2 ^ ℓ := Nat.pow_pos (by decide)
  have hlt_prod : (kerFinset h).card * (2 * (imFinset h).card) < (2 * 2 ^ (u - ℓ)) * 2 ^ ℓ := by
    nlinarith
  have hlhs_eq : (kerFinset h).card * (2 * (imFinset h).card) = 2 * ((kerFinset h).card * (imFinset h).card) := by ring
  have hrhs_eq : (2 * 2 ^ (u - ℓ)) * 2 ^ ℓ = 2 * (2 ^ (u - ℓ) * 2 ^ ℓ) := by ring
  omega

/-- **Appendix A.1 Nullity Markov Bound (`not_surjF2_prob_le`):**
For `ℓ ≤ u` and a uniformly random linear map `h : 𝔽₂^u → 𝔽₂^ℓ`,
`Pr[¬ IsSurjF2 h] ≤ 1 / 2 ^ (u - ℓ)`. -/
theorem not_surjF2_prob_le {u ℓ : ℕ} (hℓu : ℓ ≤ u) :
    probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => ¬ IsSurjF2 h) ≤
      1 / ((2 ^ (u - ℓ) : ℕ) : ℝ) := by
  classical
  let D := unifProbDist (F2LinearMap u ℓ)
  have hmark := markov_ineq D (fun h => ((kerFinset h).card : ℝ) - ((2 ^ (u - ℓ) : ℕ) : ℝ))
    (fun h => by
      have := (card_ker_ge_of_le hℓu h).1
      have : ((2 ^ (u - ℓ) : ℕ) : ℝ) ≤ ((kerFinset h).card : ℝ) := by exact_mod_cast this
      linarith)
    (show (0 : ℝ) < ((2 ^ (u - ℓ) : ℕ) : ℝ) by positivity)
  have hsub : probEvent D (fun h => ¬ IsSurjF2 h) ≤
      probEvent D (fun h => ((2 ^ (u - ℓ) : ℕ) : ℝ) ≤
        ((kerFinset h).card : ℝ) - ((2 ^ (u - ℓ) : ℕ) : ℝ)) := by
    unfold probEvent D
    refine Finset.sum_le_sum fun h _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have := (card_ker_ge_of_le hℓu h).2 h1
      have : (2 : ℝ) * ((2 ^ (u - ℓ) : ℕ) : ℝ) ≤ ((kerFinset h).card : ℝ) := by
        exact_mod_cast this
      linarith
    · exact (unifProbDist (F2LinearMap u ℓ)).nonneg h
    · exact le_rfl
  have hexp :
      IK10MomentMethodChernoffCore.expect D
        (fun h => ((kerFinset h).card : ℝ) - ((2 ^ (u - ℓ) : ℕ) : ℝ)) ≤ 1 := by
    unfold IK10MomentMethodChernoffCore.expect D unifProbDist
    dsimp only
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htot1 : (∑ _h : F2LinearMap u ℓ, ((Fintype.card (F2LinearMap u ℓ) : ℝ))⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (Fintype.card (F2LinearMap u ℓ) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := F2LinearMap u ℓ)).ne'
      exact mul_inv_cancel₀ hpos
    have hcard_pos : (Fintype.card (F2LinearMap u ℓ) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := F2LinearMap u ℓ)).ne'
    have hsum_ker :
        (Fintype.card (F2LinearMap u ℓ) : ℝ)⁻¹ * ∑ h : F2LinearMap u ℓ, ((kerFinset h).card : ℝ) =
          1 + (((2 ^ u : ℕ) : ℝ) - 1) / ((2 ^ ℓ : ℕ) : ℝ) := by
      have hswap : ∑ h : F2LinearMap u ℓ, ((kerFinset h).card : ℝ) =
          ∑ x : Cube u, ((Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h x = 0).card : ℝ) := by
        have h1 : ∀ h : F2LinearMap u ℓ, ((kerFinset h).card : ℝ) =
            ∑ x : Cube u, if evalF2 h x = 0 then (1 : ℝ) else 0 := by
          intro h
          rw [← Finset.sum_filter]
          simp [kerFinset]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        simp
      rw [hswap]
      have hx0 : (Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h 0 = 0).card =
          Fintype.card (F2LinearMap u ℓ) := by
        rw [Finset.filter_true_of_mem (fun h _ => evalF2_zero h), Finset.card_univ]
      have hx_ne : ∀ x : Cube u, x ≠ 0 →
          ((Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h x = 0).card : ℝ) =
            (Fintype.card (F2LinearMap u ℓ) : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) := by
        intro x hx
        have hfib := linearHash_fiber_card (m := u) (k := ℓ) hx (0 : Cube ℓ)
        have hfibR : ((Finset.univ.filter fun A : LinearHash u ℓ => evalLinearHash A x = 0).card : ℝ) *
            ((2 ^ ℓ : ℕ) : ℝ) = (Fintype.card (LinearHash u ℓ) : ℝ) := by exact_mod_cast hfib
        exact (eq_div_iff (show ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 by positivity)).mpr hfibR
      have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset (Cube u))
        (fun x => ((Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h x = 0).card : ℝ))
        (Finset.mem_univ 0)
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Cube u),
          ((Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h x = 0).card : ℝ) =
          (((2 ^ u : ℕ) : ℝ) - 1) * ((Fintype.card (F2LinearMap u ℓ) : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by
        have hcongr : ∑ x ∈ Finset.univ.erase (0 : Cube u),
            ((Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h x = 0).card : ℝ) =
            ∑ _x ∈ Finset.univ.erase (0 : Cube u),
              (Fintype.card (F2LinearMap u ℓ) : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun x hx => hx_ne x (Finset.mem_erase.mp hx).1
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, card_cube, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow]
        push_cast; rfl
      have htot_sum : ∑ x : Cube u,
          ((Finset.univ.filter fun h : F2LinearMap u ℓ => evalF2 h x = 0).card : ℝ) =
          (Fintype.card (F2LinearMap u ℓ) : ℝ) +
          (((2 ^ u : ℕ) : ℝ) - 1) * ((Fintype.card (F2LinearMap u ℓ) : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) := by
        rw [← hsplit0, hx0, hrest]
      rw [htot_sum]
      field_simp [hcard_pos]
    have hconst_sum :
        (Fintype.card (F2LinearMap u ℓ) : ℝ)⁻¹ *
            ∑ _h : F2LinearMap u ℓ, ((2 ^ (u - ℓ) : ℕ) : ℝ) =
          ((2 ^ (u - ℓ) : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos,
        one_mul]
    rw [hsum_ker, hconst_sum]
    have h2u : ((2 ^ u : ℕ) : ℝ) = ((2 ^ (u - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) := by
      push_cast; rw [← pow_add, Nat.sub_add_cancel hℓu]
    rw [h2u]
    have h2ℓ_ne : ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff_le : ((2 ^ (u - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) - 1 ≤
        ((2 ^ (u - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) := by linarith
    have hdiv_le := div_le_div_of_nonneg_right hdiff_le (by positivity : (0 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ))
    have halg : ((2 ^ (u - ℓ) : ℕ) : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) =
        ((2 ^ (u - ℓ) : ℕ) : ℝ) := by field_simp [h2ℓ_ne]
    linarith
  exact le_trans hsub (le_trans hmark (div_le_div_of_nonneg_right hexp (by positivity)))

-- Pad a `Cube u'` vector with zeros in coordinates `u' .. u - 1`.
private def padZeros {u' u : ℕ} (_h : u' ≤ u) (x : Cube u') : Cube u :=
  fun j => if hj : j.1 < u' then x ⟨j.1, hj⟩ else 0

private theorem padZeros_injective {u' u : ℕ} (h : u' ≤ u) :
    Function.Injective (padZeros h) := by
  intro x₁ x₂ heq
  funext j
  have h1 := congrFun heq ⟨j.1, lt_of_lt_of_le j.isLt h⟩
  simpa [padZeros, j.isLt] using h1

private def restrictMap {u' u ℓ : ℕ} (h : u' ≤ u) (M : F2LinearMap u ℓ) : F2LinearMap u' ℓ :=
  fun k j => M k ⟨j.1, lt_of_lt_of_le j.isLt h⟩

private theorem evalF2_restrictMap {u' u ℓ : ℕ} (h : u' ≤ u) (M : F2LinearMap u ℓ) (x : Cube u') :
    evalF2 (restrictMap h M) x = evalF2 M (padZeros h x) := by
  funext k
  simp only [evalF2, evalLinearHash, cubeDot, restrictMap, padZeros]
  have hsum : (∑ i : Fin u, M k i * (if hi : i.1 < u' then x ⟨i.1, hi⟩ else 0)) =
      ∑ i : Fin u', M k ⟨i.1, lt_of_lt_of_le i.isLt h⟩ * x i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin u => i.1 < u')]
    have hz : ∑ i ∈ (Finset.univ.filter fun i : Fin u => ¬ i.1 < u'),
        M k i * (if hi : i.1 < u' then x ⟨i.1, hi⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : ¬ i.1 < u' := (Finset.mem_filter.mp hi).2
      simp [hnot]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      have hi' : i.1 < u' := (Finset.mem_filter.mp hi).2
      simp [hi']
  exact hsum.symm

-- Product decomposition of `F2LinearMap u ℓ` along `u' ≤ u`.
private def restrictMapEquiv {u' u ℓ : ℕ} (h : u' ≤ u) :
    F2LinearMap u ℓ ≃ F2LinearMap u' ℓ × F2LinearMap (u - u') ℓ where
  toFun M :=
    (restrictMap h M, fun k j => M k ⟨u' + j.1, by omega⟩)
  invFun p k i :=
    if hi : i.1 < u' then p.1 k ⟨i.1, hi⟩ else p.2 k ⟨i.1 - u', by omega⟩
  left_inv M := by
    funext k i
    by_cases hi : i.1 < u'
    · simp [restrictMap, hi]
    · simp only [hi, ↓reduceDIte]
      have hidx : (⟨u' + (i.1 - u'), by omega⟩ : Fin u) = i := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
  right_inv p := by
    refine Prod.ext (funext fun k => funext fun j => ?_) (funext fun k => funext fun j => ?_)
    · simp [restrictMap, j.isLt]
    · have hnot : ¬ u' + j.1 < u' := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨u' + j.1 - u', by omega⟩ : Fin (u - u')) = j := by
        apply Fin.ext; dsimp; omega
      rw [hidx]

/-- Transferring any event on `maxLoad S h'` (`u' ≤ u`) to `maxLoad (S.image (padZeros h)) h`. -/
theorem probEvent_maxLoad_padZeros {u' u ℓ : ℕ} (h : u' ≤ u) (S : Finset (Cube u'))
    (P : ℕ → Prop) [DecidablePred P] :
    probEvent (unifProbDist (F2LinearMap u' ℓ)) (fun M' => P (maxLoad S M')) =
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun M => P (maxLoad (S.image (padZeros h)) M)) := by
  classical
  have hmax : ∀ M : F2LinearMap u ℓ,
      maxLoad (S.image (padZeros h)) M = maxLoad S (restrictMap h M) := by
    intro M
    unfold maxLoad
    refine Finset.sup_congr rfl fun y _ => ?_
    have hfilt : ((S.image (padZeros h)).filter fun z => evalF2 M z = y) =
        (S.filter fun x => evalF2 (restrictMap h M) x = y).image (padZeros h) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, (evalF2_restrictMap h M x).trans hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (evalF2_restrictMap h M x).symm.trans hy⟩
    rw [hfilt, Finset.card_image_of_injective _ (padZeros_injective h)]
  have heq :
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun M => P (maxLoad (S.image (padZeros h)) M)) =
      probEvent (unifProbDist (F2LinearMap u ℓ)) (fun M => P (maxLoad S (restrictMap h M))) := by
    unfold probEvent; refine Finset.sum_congr rfl fun M _ => ?_; dsimp only; simp only [hmax M]
  rw [heq]
  unfold probEvent unifProbDist
  dsimp only
  rw [← Equiv.sum_comp (restrictMapEquiv h).symm, Fintype.sum_prod_type]
  have hinner : ∀ M' : F2LinearMap u' ℓ,
      (∑ M2 : F2LinearMap (u - u') ℓ,
        if P (maxLoad S (restrictMap h ((restrictMapEquiv h).symm (M', M2)))) then
          ((Fintype.card (F2LinearMap u ℓ) : ℝ))⁻¹ else 0) =
      (Fintype.card (F2LinearMap (u - u') ℓ) : ℝ) *
        (if P (maxLoad S M') then ((Fintype.card (F2LinearMap u ℓ) : ℝ))⁻¹ else 0) := by
    intro M'
    have hres : ∀ M2 : F2LinearMap (u - u') ℓ,
        restrictMap h ((restrictMapEquiv h).symm (M', M2)) = M' := by
      intro M2
      exact congrArg Prod.fst ((restrictMapEquiv h).apply_symm_apply (M', M2))
    simp_rw [hres, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun M' _ => hinner M']
  have hcard_mul : (Fintype.card (F2LinearMap u ℓ) : ℝ) =
      (Fintype.card (F2LinearMap u' ℓ) : ℝ) * (Fintype.card (F2LinearMap (u - u') ℓ) : ℝ) := by
    exact_mod_cast (Fintype.card_congr (restrictMapEquiv h (ℓ := ℓ))).trans (Fintype.card_prod _ _)
  have hpos1 : (Fintype.card (F2LinearMap u' ℓ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := F2LinearMap u' ℓ)).ne'
  have hpos2 : (Fintype.card (F2LinearMap (u - u') ℓ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := F2LinearMap (u - u') ℓ)).ne'
  rw [hcard_mul]
  refine Finset.sum_congr rfl fun M' _ => ?_
  split_ifs
  · field_simp [hpos1, hpos2]
  · ring

/-- **Theorem 10 (`jkz25_theorem10_unconditional_quad_tail`):**
For all integers `1 ≤ ℓ ≤ u`, any nonempty subset `S ⊆ 𝔽₂^u` (`1 ≤ S.card`), and any `r ≥ 6`,
a uniformly random linear map `h : 𝔽₂^u → 𝔽₂^ℓ` satisfies
`Pr[M(S, h) ≥ r * optLoad S.card ℓ] ≤ 49 / (r - 2) ^ 2`. -/
theorem jkz25_theorem10_unconditional_quad_tail {u ℓ : ℕ} (hℓ : 1 ≤ ℓ) (_hℓu : ℓ ≤ u)
    (S : Finset (Cube u)) (hm : 1 ≤ S.card) {r : ℝ} (hr : 6 ≤ r) :
    probEvent (unifProbDist (F2LinearMap u ℓ))
      (fun h => r * optLoad S.card ℓ ≤ (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2 := by
  classical
  let m := S.card
  by_cases hvac : (m : ℝ) < r * optLoad m ℓ
  · have hzero : probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad m ℓ ≤ (maxLoad S h : ℝ)) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun h _ => ?_
      have hle : (maxLoad S h : ℝ) ≤ (m : ℝ) := by exact_mod_cast maxLoad_le_card S h
      have hnot : ¬ (r * optLoad m ℓ ≤ (maxLoad S h : ℝ)) := by linarith
      simp [hnot]
    rw [hzero]
    positivity
  · have hle_m : r * optLoad m ℓ ≤ (m : ℝ) := le_of_not_gt hvac
    have hm6 : 6 ≤ m := by
      by_contra hm_lt
      have hsmall := jkz25_e3_small_m_six_opt_gt_m hm (by omega) hℓ
      have hopt_nn : 0 ≤ optLoad m ℓ := (optLoad_pos hm hℓ).le
      have h6le : 6 * optLoad m ℓ ≤ r * optLoad m ℓ := mul_le_mul_of_nonneg_right hr hopt_nn
      linarith
    have hr_le : r ≤ 2 * (m : ℝ) := by
      by_cases hreg : 2 * m ≤ (2 ^ ℓ : ℕ) * ℓ
      · have hopt_half := half_le_optLoad_case1 hm hℓ hreg
        linarith [mul_le_mul_of_nonneg_left hopt_half (by linarith : 0 ≤ r)]
      · have hreg2 : (2 ^ ℓ : ℕ) * ℓ < 2 * m := Nat.lt_of_not_ge hreg
        have hm_ne : m ≠ 0 := by omega
        have hopt_eq : optLoad m ℓ = (m : ℝ) / ((2 ^ ℓ : ℕ) : ℝ) := by
          unfold optLoad; simp only [hm_ne, hreg, ↓reduceIte]
        rw [hopt_eq] at hle_m
        have hr_2n : r ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have h1 : r * (m : ℝ) ≤ (m : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) :=
            (div_le_iff₀ (by positivity)).mp (by simpa [mul_div_assoc'] using hle_m)
          nlinarith
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        have h2n_lt : ((2 ^ ℓ : ℕ) : ℝ) < 2 * (m : ℝ) := by
          have : ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hreg2
          nlinarith
        linarith
    let u₀ : ℕ := max u (ℓ + 2 * Nat.clog 2 (2 * ℓ * m))
    have huu0 : u ≤ u₀ := le_max_left _ _
    have hℓu0 : ℓ + 2 * Nat.clog 2 (ℓ * m) ≤ u₀ := by
      have hclog_mono : Nat.clog 2 (ℓ * m) ≤ Nat.clog 2 (2 * ℓ * m) :=
        Nat.clog_mono_right 2 (by nlinarith)
      have hle_right : ℓ + 2 * Nat.clog 2 (2 * ℓ * m) ≤ u₀ := le_max_right _ _
      omega
    have hℓ_le_u0 : ℓ ≤ u₀ := by omega
    let T : Finset (Cube u₀) := S.image (padZeros huu0)
    have hT_card : T.card = m := Finset.card_image_of_injective S (padZeros_injective huu0)
    have hpad := @probEvent_maxLoad_padZeros u u₀ ℓ huu0 S (fun k => r * optLoad m ℓ ≤ (k : ℝ)) _
    have hsplit := probEvent_unif_le_not_surj_add_surj hℓ_le_u0
      (fun h : F2LinearMap u₀ ℓ => r * optLoad m ℓ ≤ (maxLoad T h : ℝ))
    have hns := not_surjF2_prob_le hℓ_le_u0
    have hthm9 := jkz25_theorem9_surj_quad_tail hℓ hm hℓu0 T hT_card hr
    have h2u0_ge : (r - 2) ^ 2 ≤ ((2 ^ (u₀ - ℓ) : ℕ) : ℝ) := by
      have hpow_nat : (2 * ℓ * m) ^ 2 ≤ 2 ^ (u₀ - ℓ) := by
        have h1 : 2 * ℓ * m ≤ 2 ^ Nat.clog 2 (2 * ℓ * m) :=
          Nat.le_pow_clog (by decide) (2 * ℓ * m)
        have h2 : (2 * ℓ * m) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (2 * ℓ * m)) := by
          calc (2 * ℓ * m) ^ 2 ≤ (2 ^ Nat.clog 2 (2 * ℓ * m)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 2 ^ (2 * Nat.clog 2 (2 * ℓ * m)) := by rw [← pow_mul, mul_comm]
        have hle_right : ℓ + 2 * Nat.clog 2 (2 * ℓ * m) ≤ u₀ := le_max_right _ _
        exact le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow_real : (2 * (ℓ : ℝ) * (m : ℝ)) ^ 2 ≤ ((2 ^ (u₀ - ℓ) : ℕ) : ℝ) := by
        exact_mod_cast hpow_nat
      have hr2_le : (r - 2) ^ 2 ≤ (2 * (ℓ : ℝ) * (m : ℝ)) ^ 2 := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        have hsub_le : r - 2 ≤ 2 * (ℓ : ℝ) * (m : ℝ) := by nlinarith
        exact pow_le_pow_left₀ (by linarith) hsub_le 2
      exact hr2_le.trans hpow_real
    have hns_le : 1 / ((2 ^ (u₀ - ℓ) : ℕ) : ℝ) ≤ 1 / (r - 2) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : 0 < r - 2)) h2u0_ge
    rw [hpad]
    have _instS : Nonempty (SurjF2LinearMap u₀ ℓ) := surjF2LinearMap_nonempty hℓ_le_u0
    calc probEvent (unifProbDist (F2LinearMap u₀ ℓ))
          (fun h => r * optLoad m ℓ ≤ (maxLoad T h : ℝ))
        ≤ probEvent (unifProbDist (F2LinearMap u₀ ℓ)) (fun h => ¬ IsSurjF2 h) +
          probEvent (unifProbDist (SurjF2LinearMap u₀ ℓ))
            (fun h => r * optLoad m ℓ ≤ (maxLoad T h.1 : ℝ)) := hsplit
      _ ≤ 1 / ((2 ^ (u₀ - ℓ) : ℕ) : ℝ) + 48 / (r - 2) ^ 2 := add_le_add hns hthm9
      _ ≤ 1 / (r - 2) ^ 2 + 48 / (r - 2) ^ 2 := add_le_add hns_le le_rfl
      _ = 49 / (r - 2) ^ 2 := by ring

/-- Strict tail version of `Theorem 10` (`jkz25_theorem10_strict_quad_tail`), valid for all
subsets `S` including `S = ∅`. -/
theorem jkz25_theorem10_strict_quad_tail {u ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓu : ℓ ≤ u)
    (S : Finset (Cube u)) {r : ℝ} (hr : 6 ≤ r) :
    probEvent (unifProbDist (F2LinearMap u ℓ))
      (fun h => r * optLoad S.card ℓ < (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2 := by
  classical
  by_cases hm0 : S.card = 0
  · have hzero : probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad S.card ℓ < (maxLoad S h : ℝ)) = 0 := by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hm0
      unfold probEvent
      refine Finset.sum_eq_zero fun h _ => ?_
      have hmax0 : maxLoad S h = 0 := by
        have hle := maxLoad_le_card S h
        omega
      have hopt0 : optLoad S.card ℓ = 0 := by simp [optLoad, hm0]
      simp [hmax0, hopt0]
    rw [hzero]
    positivity
  · have hm : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr hm0
    have hmono : probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad S.card ℓ < (maxLoad S h : ℝ)) ≤
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad S.card ℓ ≤ (maxLoad S h : ℝ)) :=
      probEvent_mono _ fun _ h => h.le
    exact hmono.trans (jkz25_theorem10_unconditional_quad_tail hℓ hℓu S hm hr)

-- Helper: finite telescoping identity over `Icc A B`.
private theorem sum_Icc_sub_telescope :
    ∀ (B A : ℕ), 1 ≤ A → A ≤ B + 1 → ∀ (g : ℕ → ℝ),
      ∑ k ∈ Finset.Icc A B, (g (k - 1) - g k) = g (A - 1) - g B
  | 0, A, hA, hAB, g => by
      have hA1 : A = 1 := by omega
      subst hA1
      simp
  | B + 1, A, hA, hAB, g => by
      by_cases hlt : A = B + 2
      · subst hlt
        have hemp : Finset.Icc (B + 2) (B + 1) = ∅ := by ext; simp
        rw [hemp, Finset.sum_empty]
        simp [sub_self]
      · have hle : A ≤ B + 1 := by omega
        have ih := sum_Icc_sub_telescope B A hA hle g
        have hsplit : Finset.Icc A (B + 1) = insert (B + 1) (Finset.Icc A B) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring

-- Helper: natural number layer-cake identity `a = ∑ k ∈ Icc 1 m, if k ≤ a then 1 else 0`.
private theorem nat_eq_sum_Icc_indicator {a m : ℕ} (ha : a ≤ m) :
    (a : ℝ) = ∑ k ∈ Finset.Icc 1 m, if k ≤ a then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.Icc 1 m).filter (fun k => k ≤ a) = Finset.Icc 1 a := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt, Nat.card_Icc]
  have hsub : a + 1 - 1 = a := by omega
  rw [hsub]

-- Helper: any `probEvent` over a `ProbDist` is at most `1`.
private theorem probEvent_le_one {Ω : Type*} [Fintype Ω] (D : ProbDist Ω)
    (P : Ω → Prop) [DecidablePred P] : probEvent D P ≤ 1 :=
  (probEvent_mono D fun _ _ => trivial).trans_eq (by unfold probEvent; simp [D.sum_one])

/-- **Theorem 11 (`jkz25_theorem11_expected_max_load`):**
For all integers `1 ≤ ℓ ≤ u` and any `S ⊆ 𝔽₂^u`, the expected max-load over a uniformly
random linear map `h : 𝔽₂^u → 𝔽₂^ℓ` satisfies `E_h[M(S, h)] ≤ 16 * optLoad S.card ℓ`. -/
theorem jkz25_theorem11_expected_max_load {u ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓu : ℓ ≤ u)
    (S : Finset (Cube u)) :
    IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
      (fun h => (maxLoad S h : ℝ)) ≤ 16 * optLoad S.card ℓ := by
  classical
  let m := S.card
  by_cases hm0 : m = 0
  · have hopt0 : optLoad m ℓ = 0 := by simp [optLoad, m, hm0]
    rw [hopt0, mul_zero]
    unfold IK10MomentMethodChernoffCore.expect
    refine le_of_eq (Finset.sum_eq_zero fun h _ => ?_)
    have hmax0 : maxLoad S h = 0 := by have := maxLoad_le_card S h; omega
    simp [hmax0]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let opt := optLoad m ℓ
    have hopt_pos : 0 < opt := optLoad_pos hm hℓ
    have hlayer :
        IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
          (fun h => (maxLoad S h : ℝ)) =
        ∑ k ∈ Finset.Icc 1 m,
          probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ)) := by
      unfold IK10MomentMethodChernoffCore.expect probEvent
      have hterm : ∀ h : F2LinearMap u ℓ,
          (unifProbDist (F2LinearMap u ℓ)).p h * (maxLoad S h : ℝ) =
            ∑ k ∈ Finset.Icc 1 m,
              if (k : ℝ) ≤ (maxLoad S h : ℝ) then
                (unifProbDist (F2LinearMap u ℓ)).p h else 0 := by
        intro h
        conv_lhs => rw [nat_eq_sum_Icc_indicator (maxLoad_le_card S h)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk1 : k ≤ maxLoad S h
        · have hk2 : (k : ℝ) ≤ (maxLoad S h : ℝ) := by exact_mod_cast hk1
          simp [hk1, hk2]
        · have hk2 : ¬ (k : ℝ) ≤ (maxLoad S h : ℝ) := by exact_mod_cast hk1
          simp [hk1, hk2]
      simp_rw [hterm]
      rw [Finset.sum_comm]
    rw [hlayer]
    let K := Nat.floor (9 * opt)
    have hK_le : (K : ℝ) ≤ 9 * opt := Nat.floor_le (by positivity)
    have h9_lt : 9 * opt < (K : ℝ) + 1 := Nat.lt_floor_add_one (9 * opt)
    by_cases hmK : m ≤ K
    · calc ∑ k ∈ Finset.Icc 1 m,
            probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ))
          ≤ ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => probEvent_le_one _ _
        _ = (m : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; congr 1
        _ ≤ (K : ℝ) := by exact_mod_cast hmK
        _ ≤ 9 * opt := hK_le
        _ ≤ 16 * opt := by linarith
    · have hKm : K + 1 ≤ m := Nat.lt_of_not_ge hmK
      have hsplit_top : Finset.Icc 1 m =
          Finset.Icc 1 K ∪ insert (K + 1) (Finset.Icc (K + 2) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 K) (insert (K + 1) (Finset.Icc (K + 2) m)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1
        rw [Finset.mem_insert, Finset.mem_Icc] at hk2
        omega
      have hnotmem : K + 1 ∉ Finset.Icc (K + 2) m := by simp
      rw [hsplit_top, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
      have hlow : ∑ k ∈ Finset.Icc 1 K,
          probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ)) ≤
          (K : ℝ) := by
        calc ∑ k ∈ Finset.Icc 1 K,
              probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ))
            ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
                probEvent_le_one _ _
          _ = (K : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; congr 1
      have hterm_thm10 : ∀ k : ℕ, K + 1 ≤ k →
          probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ)) ≤
            49 / ((k : ℝ) / opt - 2) ^ 2 := by
        intro k hk
        have hkR : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        have hr_ge9 : 9 ≤ (k : ℝ) / opt := by
          rw [le_div_iff₀ hopt_pos]; linarith
        have hthm10 := jkz25_theorem10_unconditional_quad_tail hℓ hℓu S hm
          (r := (k : ℝ) / opt) (by linarith)
        have hreq : ((k : ℝ) / opt) * optLoad S.card ℓ = (k : ℝ) := by
          dsimp only [opt, m] at *; field_simp [hopt_pos.ne']
        simpa only [hreq] using hthm10
      let x : ℝ := ((K + 1 : ℕ) : ℝ) / opt - 2
      have hx_gt7 : 7 < x := by
        dsimp only [x]
        push_cast
        have h9lt : 9 < ((K : ℝ) + 1) / opt := (lt_div_iff₀ hopt_pos).mpr h9_lt
        linarith
      have hmid : probEvent (unifProbDist (F2LinearMap u ℓ))
          (fun h => ((K + 1 : ℕ) : ℝ) ≤ (maxLoad S h : ℝ)) ≤ 49 / x ^ 2 :=
        hterm_thm10 (K + 1) le_rfl
      have htail : ∑ k ∈ Finset.Icc (K + 2) m,
          probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ)) ≤
          49 * opt / x := by
        let g : ℕ → ℝ := fun k => 1 / ((k : ℝ) / opt - 2)
        have hg_le : ∀ k : ℕ, K + 2 ≤ k →
            49 / ((k : ℝ) / opt - 2) ^ 2 ≤ 49 * opt * (g (k - 1) - g k) := by
          intro k hk
          have hk1 : K + 1 ≤ k - 1 := by omega
          have h7_a : 7 < ((k - 1 : ℕ) : ℝ) / opt - 2 := by
            have hkR : ((K + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
            have : x ≤ ((k - 1 : ℕ) : ℝ) / opt - 2 := by
              dsimp only [x]; gcongr
            linarith
          have ha_pos : 0 < ((k - 1 : ℕ) : ℝ) / opt - 2 := by linarith
          have hb_pos : 0 < (k : ℝ) / opt - 2 := by
            have hlt : ((k - 1 : ℕ) : ℝ) / opt - 2 < (k : ℝ) / opt - 2 := by
              have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
              gcongr
            linarith
          have hsub_g : g (k - 1) - g k =
              (opt)⁻¹ / ((((k - 1 : ℕ) : ℝ) / opt - 2) * ((k : ℝ) / opt - 2)) := by
            dsimp only [g]
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
            have h1_pos : (k : ℝ) - 1 - 2 * opt ≠ 0 := by
              have hdiv : ((k : ℝ) - 1 - 2 * opt) / opt = ((k - 1 : ℕ) : ℝ) / opt - 2 := by
                rw [hcast]; field_simp [hopt_pos.ne']
              intro hz; rw [hz, zero_div] at hdiv; exact ha_pos.ne' hdiv.symm
            have h2_pos : (k : ℝ) - 2 * opt ≠ 0 := by
              have hdiv : ((k : ℝ) - 2 * opt) / opt = (k : ℝ) / opt - 2 := by
                field_simp [hopt_pos.ne']
              intro hz; rw [hz, zero_div] at hdiv; exact hb_pos.ne' hdiv.symm
            rw [show ((k - 1 : ℕ) : ℝ) / opt - 2 = ((k : ℝ) - 1 - 2 * opt) / opt by
                rw [hcast]; field_simp [hopt_pos.ne'],
              show (k : ℝ) / opt - 2 = ((k : ℝ) - 2 * opt) / opt by
                field_simp [hopt_pos.ne']]
            field_simp [hopt_pos.ne', h1_pos, h2_pos]
            ring
          rw [hsub_g]
          have hprod_le : (((k - 1 : ℕ) : ℝ) / opt - 2) * ((k : ℝ) / opt - 2) ≤
              ((k : ℝ) / opt - 2) ^ 2 := by
            have hle_ab : ((k - 1 : ℕ) : ℝ) / opt - 2 ≤ (k : ℝ) / opt - 2 := by
              have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              gcongr
            rw [sq]
            exact mul_le_mul_of_nonneg_right hle_ab hb_pos.le
          have hinv_le : 1 / ((k : ℝ) / opt - 2) ^ 2 ≤
              1 / ((((k - 1 : ℕ) : ℝ) / opt - 2) * ((k : ℝ) / opt - 2)) :=
            one_div_le_one_div_of_le (mul_pos ha_pos hb_pos) hprod_le
          have halg : 49 * opt * ((opt)⁻¹ / ((((k - 1 : ℕ) : ℝ) / opt - 2) * ((k : ℝ) / opt - 2))) =
              49 * (1 / ((((k - 1 : ℕ) : ℝ) / opt - 2) * ((k : ℝ) / opt - 2))) := by
            field_simp [hopt_pos.ne']
          rw [halg]
          have h49 : 49 / ((k : ℝ) / opt - 2) ^ 2 = 49 * (1 / ((k : ℝ) / opt - 2) ^ 2) := by ring
          rw [h49]
          exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        calc ∑ k ∈ Finset.Icc (K + 2) m,
              probEvent (unifProbDist (F2LinearMap u ℓ)) (fun h => (k : ℝ) ≤ (maxLoad S h : ℝ))
            ≤ ∑ k ∈ Finset.Icc (K + 2) m, 49 / ((k : ℝ) / opt - 2) ^ 2 :=
                Finset.sum_le_sum fun k hk =>
                  hterm_thm10 k (by have := (Finset.mem_Icc.mp hk).1; omega)
          _ ≤ ∑ k ∈ Finset.Icc (K + 2) m, 49 * opt * (g (k - 1) - g k) :=
                Finset.sum_le_sum fun k hk =>
                  hg_le k (Finset.mem_Icc.mp hk).1
          _ = 49 * opt * ∑ k ∈ Finset.Icc (K + 2) m, (g (k - 1) - g k) := by rw [← Finset.mul_sum]
          _ = 49 * opt * (g (K + 1) - g m) := by
                rw [sum_Icc_sub_telescope m (K + 2) (by omega) (by omega)]
                simp
          _ ≤ 49 * opt * g (K + 1) := by
                have hgm_nn : 0 ≤ g m := by
                  dsimp only [g]
                  have hm_ge : K + 1 ≤ m := hKm
                  have hmR : ((K + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
                  have : x ≤ (m : ℝ) / opt - 2 := by dsimp only [x]; gcongr
                  exact div_nonneg (by norm_num) (by linarith)
                exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 49 * opt / x := by dsimp only [g, x]; ring
      let δ : ℝ := 9 * opt - (K : ℝ)
      have hδ0 : 0 ≤ δ := by linarith
      have hδ1 : δ ≤ 1 := by linarith
      have h1δ : 1 - δ = (x - 7) * opt := by
        dsimp only [δ, x]
        push_cast
        field_simp [hopt_pos.ne']
        ring
      have hslack : 0 ≤ 16 * opt - ((K : ℝ) + 49 / x ^ 2 + 49 * opt / x) := by
        have hident :
            16 * opt - ((K : ℝ) + 49 / x ^ 2 + 49 * opt / x) =
              ((1 - δ) * (7 * x - 49) + δ * (x ^ 2 - 49)) / x ^ 2 := by
          have hK_eq : (K : ℝ) = 9 * opt - δ := by dsimp only [δ]; ring
          have hopt_x : 7 * opt * (x - 7) = 7 * (1 - δ) := by
            rw [h1δ]; ring
          rw [hK_eq]
          have hx_ne : x ≠ 0 := by linarith
          field_simp [hx_ne]
          nlinarith [h1δ]
        rw [hident]
        have hpos_num : 0 ≤ (1 - δ) * (7 * x - 49) + δ * (x ^ 2 - 49) := by
          have h1 : 0 ≤ 7 * x - 49 := by linarith
          have h2 : 0 ≤ x ^ 2 - 49 := by nlinarith
          nlinarith
        exact div_nonneg hpos_num (sq_nonneg x)
      linarith

/-- **Theorem 1 (`jkz25_theorem1_main_log_div_loglog`, `[JKZ25-E1]` `ℓ ≥ 2` guard):**
For integers `ℓ ≥ 2`, `u ≥ ℓ`, `n := 2 ^ ℓ`, and any `S ⊆ 𝔽₂^u` of cardinality `n`, a uniformly
random linear map `h : 𝔽₂^u → 𝔽₂^ℓ` achieves
`E_h[M(S, h)] ≤ 16 * log₂ n / log₂(log₂ n)`. -/
theorem jkz25_theorem1_main_log_div_loglog {u ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓu : ℓ ≤ u)
    (S : Finset (Cube u)) (hS : S.card = 2 ^ ℓ) :
    IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
      (fun h => (maxLoad S h : ℝ)) ≤
      16 * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) / Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) := by
  have hthm11 := jkz25_theorem11_expected_max_load (by omega : 1 ≤ ℓ) hℓu S
  have hopt_eq : optLoad S.card ℓ =
      Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) / Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) := by
    rw [hS]
    have hm_ne : 2 ^ ℓ ≠ 0 := pow_ne_zero ℓ (by decide)
    have hreg : 2 * 2 ^ ℓ ≤ 2 ^ ℓ * ℓ := by
      have := Nat.mul_le_mul_left (2 ^ ℓ) hℓ
      linarith
    unfold optLoad
    simp only [hm_ne, hreg, ↓reduceIte]
    have harg : (((2 ^ ℓ * ℓ : ℕ) : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
      push_cast
      have h2ℓ_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
      field_simp [h2ℓ_ne]
    have hlog2n : Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
      push_cast; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [harg, hlog2n]
  rw [hopt_eq] at hthm11
  simpa only [mul_div_assoc'] using hthm11

end UnconditionalAndExpected

end PNP.JKZ25DoublingMartingaleTailCore

