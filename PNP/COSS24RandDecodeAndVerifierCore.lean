/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.COSS24ExpanderCodeEasyDeepFlipCore
import PNP.COSS24DeterministicDecodeCore
import PNP.AKS87ExpanderChernoffCore
import PNP.HeytingFPBinaryBridgeCore

/-!
# COSS '24 Full-Radius Randomized Decoding (`Theorem 6` / `Theorem 23`) & `BMPolyTimeFn` Verifier

This module formalizes `Section 4` (`Algorithm 5`, `Claims 26–28`, `Lemmas 24–25`, and `Theorem 6`
/ `Theorem 23`) of Kuan Cheng, Minghui Ouyang, Chong Shangguan, and Yuanting Shen, *When Can an
Expander Code Correct `Ω(n)` Errors in `O(n)` Time?*, *APPROX/RANDOM 2024*, LIPIcs Vol. 317,
pp. 61:1–61:23 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.61`; full version
`arXiv:2312.16087v2`, `https://doi.org/10.48550/arXiv.2312.16087`; *IEEE Trans. Inf. Theory*, Oct
2025, `https://doi.org/10.1109/tit.2025.3586842`), together with a clocked `Type 0` `BMPolyTimeFn`
Tanner syndrome verifier:

1. **Inline Finite `[0, 1]` Hoeffding & Full-Radius `α n` Randomized Decoding (`Section 1`):**
   - Proves Hoeffding's Bernoulli MGF lemma (`(1 - p) e^{-λ p} + p e^{λ (1 - p)} ≤ e^{λ² / 8}`)
     and exact finite product-space concentration on `Fin n → Fin K` inline with zero external
     measure theory.
   - Implements pre-guarded `randDecodeActive` (testing `|U| ≤ (δ - 1/d0) c γ n` at the **top** of
     every round with explicit `ε = ε₀ δ² / 4` so `|M| = Θ(n)` on every sampling pass), proves
     **`Claims 26–28`**, **`Lemmas 24–25`**, and **`Theorem 6` / `Theorem 23`**
     (`coSS24_theorem6_randomized_decode`), bridged alongside `AKS87ExpanderChernoffCore`.
2. **Clocked `Type 0` `BMPolyTimeFn` Tanner Syndrome Verifier (`Section 2`):**
   - Compiles the exact `m`-bit syndrome vector and codeword verifier of any `(G, C₀)` into an
     explicit 4-register `RProg 4` program and lifts to `PNP.HeytingFPBinaryBridge.BMPolyTimeFn`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.COSS24RandDecodeAndVerifierCore

open scoped BigOperators
open Finset
open PNP.COSS24ExpanderCodeEasyDeepFlipCore
open PNP.COSS24DeterministicDecodeCore

/-! ## Section 1: Inline Finite `[0, 1]` Hoeffding & Full-Radius `α n` Randomized Decoding (`Theorem 6/23`) -/

section RandomizedDecoding

/-- **Inline Hoeffding Bernoulli MGF Lemma (`hoeffding_bernoulli_mgf`):**
For every `p ∈ [0, 1]` and every `t : ℝ`,
`(1 - p) * exp (-t * p) + p * exp (t * (1 - p)) ≤ exp (t ^ 2 / 8)`. -/
theorem hoeffding_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  -- Prove for nonneg t first, then deduce for negative t by symmetry p ↔ 1 - p
  suffices hnonneg : ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {u : ℝ}, 0 ≤ u →
      (1 - q) * Real.exp (-u * q) + q * Real.exp (u * (1 - q)) ≤ Real.exp (u ^ 2 / 8) by
    rcases le_total 0 t with ht | ht
    · exact hnonneg hp0 hp1 ht
    · have hsym := hnonneg (q := 1 - p) (by linarith) (by linarith) (u := -t) (by linarith)
      have hlhs :
          (1 - (1 - p)) * Real.exp (-(-t) * (1 - p)) + (1 - p) * Real.exp ((-t) * (1 - (1 - p))) =
            (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by ring_nf
      have hrhs : (-t) ^ 2 / 8 = t ^ 2 / 8 := by ring
      rw [hlhs, hrhs] at hsym
      exact hsym
  intro q hq0 hq1 u hu0
  set φ : ℝ → ℝ := fun x => (1 - q) * Real.exp (-x * q) + q * Real.exp (x * (1 - q))
  have hφ_pos : ∀ x : ℝ, 0 < φ x := by
    intro x
    have he1 := Real.exp_pos (-x * q)
    have he2 := Real.exp_pos (x * (1 - q))
    by_cases hq : q = 0
    · simp only [φ, hq, sub_zero, one_mul, zero_mul, add_zero]
      exact Real.exp_pos _
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
      have h1 : 0 ≤ (1 - q) * Real.exp (-x * q) := mul_nonneg (by linarith) (le_of_lt he1)
      have h2 : 0 < q * Real.exp (x * (1 - q)) := mul_pos hq_pos he2
      linarith
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ
      ((1 - q) * (-q * Real.exp (-x * q)) + q * ((1 - q) * Real.exp (x * (1 - q)))) x := by
    intro x
    have d1 : HasDerivAt (fun x => -x * q) (-q) x := by
      simpa using ((hasDerivAt_id x).neg.mul_const q)
    have d2 : HasDerivAt (fun x => x * (1 - q)) (1 - q) x := by
      simpa using ((hasDerivAt_id x).mul_const (1 - q))
    have e1 : HasDerivAt (fun x => Real.exp (-x * q)) (Real.exp (-x * q) * (-q)) x := d1.exp
    have e2 : HasDerivAt (fun x => Real.exp (x * (1 - q))) (Real.exp (x * (1 - q)) * (1 - q)) x := d2.exp
    refine ((e1.const_mul (1 - q)).add (e2.const_mul q)).congr_deriv ?_
    ring
  set ψ : ℝ → ℝ := fun x => q * Real.exp (x * (1 - q)) / φ x
  have hψ_bounds : ∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1 := by
    intro x
    have hp := hφ_pos x
    have hnum_nn : 0 ≤ q * Real.exp (x * (1 - q)) := mul_nonneg hq0 (le_of_lt (Real.exp_pos _))
    have hrem_nn : 0 ≤ (1 - q) * Real.exp (-x * q) := mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    refine ⟨div_nonneg hnum_nn (le_of_lt hp), (div_le_one hp).mpr ?_⟩
    dsimp only [φ]
    linarith
  have hlog_deriv : ∀ x : ℝ, HasDerivAt (fun x => Real.log (φ x)) (ψ x - q) x := by
    intro x
    refine ((hφ_deriv x).log (ne_of_gt (hφ_pos x))).congr_deriv ?_
    have hne := ne_of_gt (hφ_pos x)
    dsimp only [ψ, φ] at hne ⊢
    set E1 := Real.exp (-x * q)
    set E2 := Real.exp (x * (1 - q))
    field_simp [hne]
    ring
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ x * (1 - ψ x)) x := by
    intro x
    have dnum : HasDerivAt (fun x => q * Real.exp (x * (1 - q)))
        (q * (1 - q) * Real.exp (x * (1 - q))) x := by
      have d2 : HasDerivAt (fun x => x * (1 - q)) (1 - q) x := by
        simpa using ((hasDerivAt_id x).mul_const (1 - q))
      refine (d2.exp.const_mul q).congr_deriv ?_; ring
    refine (dnum.div (hφ_deriv x) (ne_of_gt (hφ_pos x))).congr_deriv ?_
    have hne := ne_of_gt (hφ_pos x)
    dsimp only [ψ, φ] at hne ⊢
    set E1 := Real.exp (-x * q)
    set E2 := Real.exp (x * (1 - q))
    field_simp [hne]
    ring
  -- f'(x) = x / 4 - (ψ x - q) has derivative 1/4 - ψ x (1 - ψ x) = (ψ x - 1/2)^2 ≥ 0
  set f' : ℝ → ℝ := fun x => x / 4 - (ψ x - q)
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (1 / 4 - ψ x * (1 - ψ x)) x := by
    intro x
    have d1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    have d2 : HasDerivAt (fun x => ψ x - q) (ψ x * (1 - ψ x)) x := by
      simpa using (hψ_deriv x).sub_const q
    exact d1.sub d2
  have hf'_mono : MonotoneOn f' (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (hf'_deriv x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hf'_deriv x).differentiableAt.differentiableWithinAt)
    · intro x _
      rw [(hf'_deriv x).deriv]
      nlinarith [sq_nonneg (ψ x - 1 / 2)]
  have hf'_zero : f' 0 = 0 := by
    dsimp only [f', ψ, φ]
    simp
  have hf'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x := by
    intro x hx
    rw [← hf'_zero]
    exact hf'_mono (Set.mem_Ici.mpr le_rfl) hx hx
  set f : ℝ → ℝ := fun x => x ^ 2 / 8 - Real.log (φ x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have d1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (x / 4) x := by
      have := ((hasDerivAt_pow 2 x).div_const 8)
      convert this using 1
      ring
    exact d1.sub (hlog_deriv x)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(hf_deriv x).deriv]
      exact hf'_nonneg x (interior_subset hx)
  have hf_zero : f 0 = 0 := by
    dsimp only [f, φ]
    simp
  have hfu : 0 ≤ f u := by
    rw [← hf_zero]
    exact hf_mono (Set.mem_Ici.mpr le_rfl) hu0 hu0
  have hlog_le : Real.log (φ u) ≤ u ^ 2 / 8 := by
    dsimp only [f] at hfu; linarith
  calc
    φ u = Real.exp (Real.log (φ u)) := (Real.exp_log (hφ_pos u)).symm
    _ ≤ Real.exp (u ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Exact product-space expectation of a product over `Fin n → Fin K` (`K ≥ 1`). -/
theorem sum_prod_pi_fin {n K : Nat} (g : Fin n → Fin K → ℝ) :
    ∑ ω : Fin n → Fin K, ∏ i : Fin n, g i (ω i) =
      ∏ i : Fin n, ∑ a : Fin K, g i a :=
  (Fintype.prod_sum g).symm

/-- Exact MGF factorization for independent threshold Bernoullis on the finite uniform space
`Fin n → Fin K` (`0 < K`): for `X_v(ω) = 1_{(ω v).val < tau v}` (`tau v ≤ K`),
`𝔼[exp(λ ∑_{v ∈ S} (X_v - p_v))] ≤ exp(|S| * λ² / 8)`. -/
theorem finite_bernoulli_prod_mgf_le {n K : Nat} (hK : 0 < K)
    (tau : Fin n → Nat) (htau : ∀ v, tau v ≤ K) (S : Finset (Fin n)) (lam : ℝ) :
    (∑ ω : Fin n → Fin K,
        Real.exp (lam * ∑ v ∈ S, ((if (ω v).val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ)))) /
      ((K : ℝ) ^ n) ≤
      Real.exp ((S.card : ℝ) * lam ^ 2 / 8) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos hK_pos n
  set g : Fin n → Fin K → ℝ := fun v a =>
    if v ∈ S then
      Real.exp (lam * ((if a.val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ)))
    else 1
  have hsum_eq :
      ∑ ω : Fin n → Fin K,
          Real.exp (lam * ∑ v ∈ S, ((if (ω v).val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ))) =
        ∏ v : Fin n, ∑ a : Fin K, g v a := by
    rw [← sum_prod_pi_fin g]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter (p := fun v => v ∈ S)]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun v => v ∈ S) = S := by
      ext v; simp
    rw [hfilt]
  rw [hsum_eq]
  have hKn_prod : (K : ℝ) ^ n = ∏ _v : Fin n, (K : ℝ) := by simp
  rw [hKn_prod, ← Finset.prod_div_distrib]
  have hfactor : ∀ v : Fin n,
      (∑ a : Fin K, g v a) / (K : ℝ) ≤ if v ∈ S then Real.exp (lam ^ 2 / 8) else 1 := by
    intro v
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, g]
      set p : ℝ := (tau v : ℝ) / (K : ℝ)
      have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (le_of_lt hK_pos)
      have hp1 : p ≤ 1 := (div_le_one hK_pos).mpr (Nat.cast_le.mpr (htau v))
      have hcnt_lt : (Finset.univ.filter (fun a : Fin K => a.val < tau v)).card = tau v := by
        have hbij :
            (Finset.univ.filter (fun a : Fin K => a.val < tau v)).card =
              (Finset.univ : Finset (Fin (tau v))).card := by
          refine Finset.card_bij
            (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin (tau v) → Nat) h))
            (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.isLt (htau v)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
        simpa using hbij
      have hcnt_ge : (Finset.univ.filter (fun a : Fin K => ¬(a.val < tau v))).card = K - tau v := by
        have hcomp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
          (fun a : Fin K => a.val < tau v) (fun _ => (1 : Nat))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, hcnt_lt] at hcomp
        omega
      have hsplit :
          ∑ a : Fin K, Real.exp (lam * ((if a.val < tau v then (1 : ℝ) else 0) - p)) =
            (tau v : ℝ) * Real.exp (lam * (1 - p)) + ((K - tau v : Nat) : ℝ) * Real.exp (-lam * p) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin K => a.val < tau v)]
        congr 1
        · calc
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => a.val < tau v),
                Real.exp (lam * ((if a.val < tau v then (1 : ℝ) else 0) - p))
              = ∑ _a ∈ Finset.univ.filter (fun a : Fin K => a.val < tau v), Real.exp (lam * (1 - p)) := by
                  refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
            _ = (tau v : ℝ) * Real.exp (lam * (1 - p)) := by
                  rw [Finset.sum_const, hcnt_lt, nsmul_eq_mul]
        · calc
            ∑ a ∈ Finset.univ.filter (fun a : Fin K => ¬a.val < tau v),
                Real.exp (lam * ((if a.val < tau v then (1 : ℝ) else 0) - p))
              = ∑ _a ∈ Finset.univ.filter (fun a : Fin K => ¬a.val < tau v), Real.exp (-lam * p) := by
                  refine Finset.sum_congr rfl fun a ha => by
                    have hna := (Finset.mem_filter.mp ha).2
                    simp only [hna, ↓reduceIte, zero_sub]
                    congr 1; ring
            _ = ((K - tau v : Nat) : ℝ) * Real.exp (-lam * p) := by
                  rw [Finset.sum_const, hcnt_ge, nsmul_eq_mul]
      rw [hsplit]
      have hdiv_eq :
          ((tau v : ℝ) * Real.exp (lam * (1 - p)) + ((K - tau v : Nat) : ℝ) * Real.exp (-lam * p)) /
              (K : ℝ) =
            (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p)) := by
        have hsub_cast : ((K - tau v : Nat) : ℝ) = (K : ℝ) - (tau v : ℝ) :=
          Nat.cast_sub (htau v)
        rw [hsub_cast]
        dsimp only [p]
        field_simp [ne_of_gt hK_pos]
        ring
      rw [hdiv_eq]
      exact hoeffding_bernoulli_mgf hp0 hp1 lam
    · simp only [hv, ↓reduceIte, g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, div_self (ne_of_gt hK_pos), le_refl]
  have hprod_nonneg : ∀ (T : Finset (Fin n)),
      ∏ v ∈ T, (∑ a : Fin K, g v a) / (K : ℝ) ≤
        ∏ v ∈ T, if v ∈ S then Real.exp (lam ^ 2 / 8) else 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_nn : 0 ≤ (∑ b : Fin K, g a b) / (K : ℝ) := by
          refine div_nonneg (Finset.sum_nonneg fun b _ => ?_) (le_of_lt hK_pos)
          dsimp only [g]; split_ifs <;> positivity
        have hT_nn : 0 ≤ ∏ v ∈ T, (∑ b : Fin K, g v b) / (K : ℝ) := by
          refine Finset.prod_nonneg fun v _ => div_nonneg (Finset.sum_nonneg fun b _ => ?_) (le_of_lt hK_pos)
          dsimp only [g]; split_ifs <;> positivity
        have hga_nn : 0 ≤ if a ∈ S then Real.exp (lam ^ 2 / 8) else 1 := by
          split_ifs; exact le_of_lt (Real.exp_pos _); norm_num
        exact mul_le_mul (hfactor a) ih hT_nn hga_nn
  have hprod_le := hprod_nonneg Finset.univ
  have hrhs_eq :
      ∏ v : Fin n, (if v ∈ S then Real.exp (lam ^ 2 / 8) else 1) =
        Real.exp ((S.card : ℝ) * lam ^ 2 / 8) := by
    rw [← Finset.prod_filter (p := fun v => v ∈ S)]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun v => v ∈ S) = S := by
      ext v; simp
    rw [hfilt, Finset.prod_const, ← Real.exp_nat_mul]
    congr 1; ring
  rwa [hrhs_eq] at hprod_le

/-- **Inline Finite `[0, 1]` Upper Hoeffding Inequality (`finite_hoeffding_upper`):**
For independent threshold Bernoullis `X_v(ω) = 1_{(ω v).val < tau v}` on `Fin n → Fin K` (`K > 0`),
`S.Nonempty`, and `Δ ≥ 0`,
`Pr[∑_{v ∈ S} X_v ≥ ∑_{v ∈ S} p_v + Δ] ≤ exp (-2 * Δ² / |S|)`. -/
theorem finite_hoeffding_upper {n K : Nat} (hK : 0 < K)
    (tau : Fin n → Nat) (htau : ∀ v, tau v ≤ K) {S : Finset (Fin n)} (hS : S.Nonempty)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
        ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) + Δ ≤
          ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0))).card : ℝ) / ((K : ℝ) ^ n) ≤
      Real.exp (-2 * Δ ^ 2 / (S.card : ℝ)) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hK) n
  set lam : ℝ := 4 * Δ / (S.card : ℝ)
  have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hS_pos)
  -- Markov inequality with exp (lam * (sum - mu - Δ))
  have hmarkov :
      (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
          ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) + Δ ≤
            ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0))).card : ℝ) ≤
        Real.exp (-lam * Δ) * ∑ ω : Fin n → Fin K,
          Real.exp (lam * ∑ v ∈ S,
            ((if (ω v).val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ))) := by
    rw [Finset.mul_sum]
    have hcard_eq :
        (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
            ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) + Δ ≤
              ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0))).card : ℝ) =
          ∑ ω : Fin n → Fin K,
            if ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) + Δ ≤
                ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Real.exp_add]
    split_ifs with h
    · refine Real.one_le_exp ?_
      rw [Finset.sum_sub_distrib]
      nlinarith
    · exact le_of_lt (Real.exp_pos _)
  have hdiv := div_le_div_of_nonneg_right hmarkov (le_of_lt hKn_pos)
  rw [mul_div_assoc] at hdiv
  have hmgf := finite_bernoulli_prod_mgf_le hK tau htau S lam
  have hcomb :
      Real.exp (-lam * Δ) *
          ((∑ ω : Fin n → Fin K, Real.exp (lam * ∑ v ∈ S,
            ((if (ω v).val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ)))) / ((K : ℝ) ^ n)) ≤
        Real.exp (-lam * Δ) * Real.exp ((S.card : ℝ) * lam ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
  rw [← Real.exp_add] at hcomb
  have hexp_eq : -lam * Δ + (S.card : ℝ) * lam ^ 2 / 8 = -2 * Δ ^ 2 / (S.card : ℝ) := by
    dsimp only [lam]
    field_simp [ne_of_gt hS_pos]
    ring
  rw [hexp_eq] at hcomb
  exact le_trans hdiv hcomb

/-- **Inline Finite `[0, 1]` Lower Hoeffding Inequality (`finite_hoeffding_lower`):**
For independent threshold Bernoullis `X_v(ω) = 1_{(ω v).val < tau v}` on `Fin n → Fin K` (`K > 0`),
`S.Nonempty`, and `Δ ≥ 0`,
`Pr[∑_{v ∈ S} X_v ≤ ∑_{v ∈ S} p_v - Δ] ≤ exp (-2 * Δ² / |S|)`. -/
theorem finite_hoeffding_lower {n K : Nat} (hK : 0 < K)
    (tau : Fin n → Nat) (htau : ∀ v, tau v ≤ K) {S : Finset (Fin n)} (hS : S.Nonempty)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
        ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0) ≤
          ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) - Δ)).card : ℝ) / ((K : ℝ) ^ n) ≤
      Real.exp (-2 * Δ ^ 2 / (S.card : ℝ)) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hK) n
  set lam : ℝ := 4 * Δ / (S.card : ℝ)
  have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hS_pos)
  have hmarkov :
      (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
          ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0) ≤
            ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) - Δ)).card : ℝ) ≤
        Real.exp (-lam * Δ) * ∑ ω : Fin n → Fin K,
          Real.exp ((-lam) * ∑ v ∈ S,
            ((if (ω v).val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ))) := by
    rw [Finset.mul_sum]
    have hcard_eq :
        (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
            ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0) ≤
              ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) - Δ)).card : ℝ) =
          ∑ ω : Fin n → Fin K,
            if ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0) ≤
                ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) - Δ then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Real.exp_add]
    split_ifs with h
    · refine Real.one_le_exp ?_
      rw [Finset.sum_sub_distrib]
      nlinarith
    · exact le_of_lt (Real.exp_pos _)
  have hdiv := div_le_div_of_nonneg_right hmarkov (le_of_lt hKn_pos)
  rw [mul_div_assoc] at hdiv
  have hmgf := finite_bernoulli_prod_mgf_le hK tau htau S (-lam)
  have hcomb :
      Real.exp (-lam * Δ) *
          ((∑ ω : Fin n → Fin K, Real.exp ((-lam) * ∑ v ∈ S,
            ((if (ω v).val < tau v then (1 : ℝ) else 0) - (tau v : ℝ) / (K : ℝ)))) / ((K : ℝ) ^ n)) ≤
        Real.exp (-lam * Δ) * Real.exp ((S.card : ℝ) * (-lam) ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
  rw [← Real.exp_add] at hcomb
  have hexp_eq : -lam * Δ + (S.card : ℝ) * (-lam) ^ 2 / 8 = -2 * Δ ^ 2 / (S.card : ℝ) := by
    dsimp only [lam]
    field_simp [ne_of_gt hS_pos]
    ring
  rw [hexp_eq] at hcomb
  exact le_trans hdiv hcomb

/-- Explicit randomized concentration margin `ε = ε₀ δ² / 4` (`[COSS24-E3]`). -/
def cossEpsRand (δ : ℚ) : ℚ :=
  cossEps0 δ * δ ^ 2 / 4

/-- Explicit per-round randomized contraction rate `ρ = 3 ε (δ (t + 1) - 1) / (4 t)`. -/
def cossRhoRand (δ : ℚ) : ℚ :=
  3 * cossEpsRand δ * (δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (4 * (cossT δ : ℚ))

/-- Constant number of randomized passes `R_rand = minDecaySteps (1 - ρ) (γ / α)` independent of `n`. -/
def cossRandRounds (c d0 : Nat) (α δ : ℚ) : Nat :=
  minDecaySteps (1 - cossRhoRand δ) (cossGamma c d0 α δ / α)

/-- Bounds on `ε_rand`, `ρ_rand`, and `R_rand`: `0 < ε_rand ≤ 1/8`, `0 < ρ_rand < 1`, and
`(1 - ρ_rand) ^ R_rand * α ≤ γ`. -/
theorem cossRand_params_bounds {c d0 : Nat} {α δ : ℚ}
    (hc : 0 < c) (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδd0 : 3 < δ * (d0 : ℚ)) :
    (0 < cossEpsRand δ ∧ cossEpsRand δ ≤ 1 / 8) ∧
    (0 < cossRhoRand δ ∧ cossRhoRand δ < 1) ∧
    (1 - cossRhoRand δ) ^ (cossRandRounds c d0 α δ) * α ≤ cossGamma c d0 α δ := by
  rcases cossT_bounds hδ_pos hδ_le with ⟨ht1, hδt, hδt1⟩
  rcases cossEps0_bounds hδ_pos hδ_le with ⟨he0_pos, he0_le, _⟩
  rcases cossGamma_bounds hc hα_pos hδ_pos hδ_le hδd0 with ⟨hγ_pos, _, _, _⟩
  have hδ2_pos : 0 < δ ^ 2 := by positivity
  have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
  have heR_pos : 0 < cossEpsRand δ := by unfold cossEpsRand; positivity
  have heR_le : cossEpsRand δ ≤ 1 / 8 := by
    unfold cossEpsRand
    have : cossEps0 δ * δ ^ 2 ≤ 1 / 2 := by nlinarith
    linarith
  have ht_pos : (0 : ℚ) < (cossT δ : ℚ) := Nat.cast_pos.mpr ht1
  have hfrac_pos : 0 < (δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ) :=
    div_pos (sub_pos.mpr hδt1) ht_pos
  have hfrac_le : (δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ) ≤ 1 := by
    rw [div_le_one ht_pos]
    push_cast
    have ht1q : (1 : ℚ) ≤ (cossT δ : ℚ) := Nat.one_le_cast.mpr ht1
    nlinarith
  have hρ_eq : cossRhoRand δ = (3 / 4) * cossEpsRand δ *
      ((δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ)) := by
    unfold cossRhoRand; ring
  have hρ_pos : 0 < cossRhoRand δ := by rw [hρ_eq]; positivity
  have hρ_lt : cossRhoRand δ < 1 := by rw [hρ_eq]; nlinarith
  have hpow := pow_minDecaySteps_le (sub_pos.mpr hρ_lt) (by linarith) (div_pos hγ_pos hα_pos)
  refine ⟨⟨heR_pos, heR_le⟩, ⟨hρ_pos, hρ_lt⟩, (le_div_iff₀ hα_pos).mp hpow⟩

/-- Sampled flip set `P(ω) ⊆ S` in one randomized round: includes `v ∈ touchedVars` iff
`(ω v).val < activeVoteCount v` (probability `τ_v / (2 c)` independently for each `v`). -/
def randSampleSet {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (st : DecodeState n m) (ω : Fin n → Fin (2 * c)) :
    Finset (Fin n) :=
  (touchedVars G C0 t st.1 st.2).filter (fun v => (ω v).val < activeVoteCount G C0 t st.1 st.2 v)

/-- One active-`U` randomized sampling and bit-flipping step returning `(st', ops)`. -/
def randStepActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (st : DecodeState n m) (ω : Fin n → Fin (2 * c)) :
    DecodeState n m × Nat :=
  let P := randSampleSet G C0 t st ω
  let st' := (flipBits st.1 P, updateUnsatChecks G C0 st.1 st.2 P)
  let ops := st.2.card + (touchedVars G C0 t st.1 st.2).card + P.card + (G.nbrs P).card
  (st', ops)

/-- `randStepActive` preserves `ValidState` and executes `≤ (3 + c) * |U|` operations. -/
theorem randStepActive_valid_and_ops {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) {st : DecodeState n m} (hst : ValidState G C0 st)
    (ω : Fin n → Fin (2 * c)) :
    ValidState G C0 (randStepActive G C0 t st ω).1 ∧
    (randStepActive G C0 t st ω).2 ≤ (3 + c) * st.2.card := by
  unfold randStepActive
  dsimp only
  set P := randSampleSet G C0 t st ω
  constructor
  · unfold ValidState
    dsimp only
    rw [hst]
    exact updateUnsatChecks_eq_unsatChecks G C0 st.1 P
  · have h1 : (touchedVars G C0 t st.1 st.2).card ≤ st.2.card := card_touchedVars_le G C0 t st.1 st.2
    have h2 : P.card ≤ (touchedVars G C0 t st.1 st.2).card := Finset.card_filter_le _ _
    have h3 : (G.nbrs P).card ≤ c * P.card := G.card_nbrs_le P
    have h4 : c * P.card ≤ c * st.2.card := Nat.mul_le_mul_left c (le_trans h2 h1)
    have h5 : (3 + c) * st.2.card = 3 * st.2.card + c * st.2.card := Nat.add_mul 3 c st.2.card
    omega

/-- Exact expectation identity for `|P|` (`Claim 26` expectation):
`∑_{v ∈ S} τ_v / (2 c) = |M| / (2 c)` where `|M| = |A| + |B|`. -/
theorem randSample_expected_card {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {st : DecodeState n m} (hst : ValidState G C0 st) (y : BinVec n) :
    ∑ v ∈ touchedVars G C0 t st.1 st.2, (activeVoteCount G C0 t st.1 st.2 v : ℝ) / ((2 * c : Nat) : ℝ) =
      (((goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card : Nat) : ℝ) / ((2 * c : Nat) : ℝ) := by
  rw [← Finset.sum_div]
  congr 1
  have hsum_nat :
      ∑ v ∈ touchedVars G C0 t st.1 st.2, activeVoteCount G C0 t st.1 st.2 v =
        (goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card := by
    rw [← sum_m_mul_bucket_eq G C0 t st.1 y]
    rw [hst]
    have hEq_cnt :
        ∑ v ∈ touchedVars G C0 t st.1 (unsatChecks G C0 st.1),
            activeVoteCount G C0 t st.1 (unsatChecks G C0 st.1) v =
          ∑ v ∈ (Finset.Icc 1 c).biUnion (fullFlipBucket G C0 t st.1), fullVoteCount G C0 t st.1 v := by
      have hset :
          touchedVars G C0 t st.1 (unsatChecks G C0 st.1) =
            (Finset.Icc 1 c).biUnion (fullFlipBucket G C0 t st.1) := by
        ext v
        simp only [mem_touchedVars_iff, activeVoteCount_eq_full G C0 ht, Finset.mem_biUnion,
          Finset.mem_Icc, fullFlipBucket, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h1
          exact ⟨fullVoteCount G C0 t st.1 v, ⟨h1, fullVoteCount_le_c G C0 t st.1 v⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
          exact hk1
      rw [hset]
      exact Finset.sum_congr rfl fun v _ => activeVoteCount_eq_full G C0 ht st.1 v
    rw [hEq_cnt, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      calc
        ∑ v ∈ fullFlipBucket G C0 t st.1 k, fullVoteCount G C0 t st.1 v
          = ∑ _v ∈ fullFlipBucket G C0 t st.1 k, k :=
              Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = k * (fullFlipBucket G C0 t st.1 k).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  exact_mod_cast hsum_nat

/-- Exact expectation lower bound for `|P ∩ F|` (`Claim 27` expectation):
`∑_{v ∈ S ∩ F} τ_v / (2 c) ≥ |A| / (2 c)`. -/
theorem randSample_expected_corrupt_ge {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {st : DecodeState n m} (hst : ValidState G C0 st) (y : BinVec n) :
    ((goodChecks G C0 t st.1 y).card : ℝ) / ((2 * c : Nat) : ℝ) ≤
      ∑ v ∈ touchedVars G C0 t st.1 st.2 ∩ corruptSet st.1 y,
        (activeVoteCount G C0 t st.1 st.2 v : ℝ) / ((2 * c : Nat) : ℝ) := by
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnat :
      (goodChecks G C0 t st.1 y).card ≤
        ∑ v ∈ touchedVars G C0 t st.1 st.2 ∩ corruptSet st.1 y,
          activeVoteCount G C0 t st.1 st.2 v := by
    rw [← sum_goodVotesTo_buckets_eq G C0 t st.1 y]
    have h1 :
        ∑ k ∈ Finset.Icc 1 c, goodVotesTo G C0 t st.1 y (fullFlipBucket G C0 t st.1 k) ≤
          ∑ k ∈ Finset.Icc 1 c, k * (fullFlipBucket G C0 t st.1 k ∩ corruptSet st.1 y).card :=
      Finset.sum_le_sum fun k _ => claim15_cleared_denom G C0 t st.1 y k
    have h2 :
        ∑ k ∈ Finset.Icc 1 c, k * (fullFlipBucket G C0 t st.1 k ∩ corruptSet st.1 y).card =
          ∑ v ∈ touchedVars G C0 t st.1 st.2 ∩ corruptSet st.1 y,
            activeVoteCount G C0 t st.1 st.2 v := by
      rw [hst]
      have hset :
          touchedVars G C0 t st.1 (unsatChecks G C0 st.1) ∩ corruptSet st.1 y =
            (Finset.Icc 1 c).biUnion (fun k => fullFlipBucket G C0 t st.1 k ∩ corruptSet st.1 y) := by
        ext v
        simp only [Finset.mem_inter, mem_touchedVars_iff, activeVoteCount_eq_full G C0 ht,
          Finset.mem_biUnion, Finset.mem_Icc, fullFlipBucket, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1, hvF⟩
          exact ⟨fullVoteCount G C0 t st.1 v, ⟨h1, fullVoteCount_le_c G C0 t st.1 v⟩, rfl, hvF⟩
        · rintro ⟨k, ⟨hk1, _⟩, rfl, hvF⟩
          exact ⟨hk1, hvF⟩
      rw [hset, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        calc
          k * (fullFlipBucket G C0 t st.1 k ∩ corruptSet st.1 y).card
            = ∑ _v ∈ fullFlipBucket G C0 t st.1 k ∩ corruptSet st.1 y, k := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ v ∈ fullFlipBucket G C0 t st.1 k ∩ corruptSet st.1 y,
                activeVoteCount G C0 t st.1 (unsatChecks G C0 st.1) v := by
                refine Finset.sum_congr rfl fun v hv => ?_
                rw [activeVoteCount_eq_full G C0 ht]
                exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2.symm
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp (Finset.mem_inter.mp hv1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).1).2)
    omega
  exact_mod_cast hnat

/-- Cardinality of `touchedVars` is at most `|M| = |A| + |B|`. -/
theorem card_touchedVars_le_card_M {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {st : DecodeState n m} (hst : ValidState G C0 st) (y : BinVec n) :
    (touchedVars G C0 t st.1 st.2).card ≤
      (goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card := by
  have hsum := randSample_expected_card G C0 ht hst y
  have h1 :
      (touchedVars G C0 t st.1 st.2).card ≤
        ∑ v ∈ touchedVars G C0 t st.1 st.2, activeVoteCount G C0 t st.1 st.2 v := by
    calc
      (touchedVars G C0 t st.1 st.2).card = ∑ _v ∈ touchedVars G C0 t st.1 st.2, 1 := by simp
      _ ≤ ∑ v ∈ touchedVars G C0 t st.1 st.2, activeVoteCount G C0 t st.1 st.2 v :=
          Finset.sum_le_sum fun v hv => (mem_touchedVars_iff G C0 t st.1 st.2 v).mp hv
  have hsum_nat :
      ∑ v ∈ touchedVars G C0 t st.1 st.2, activeVoteCount G C0 t st.1 st.2 v =
        (goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card := by
    have h2 :
        ∑ v ∈ touchedVars G C0 t st.1 st.2, (activeVoteCount G C0 t st.1 st.2 v : ℝ) =
          (((goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card : Nat) : ℝ) := by
      by_cases hc0 : c = 0
      · subst hc0
        have hA0 : (goodChecks G C0 t st.1 y).card = 0 := by
          have := (card_good_add_bad_le G C0 ht (x := st.1) (y := y))
          unfold goodChecks
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ h
          have hsome : (checkFlipVote G C0 t st.1 u).isSome = true := (Bool.and_eq_true _ _ ▸ h).1
          rw [Option.isSome_iff_exists] at hsome
          rcases hsome with ⟨v, hv⟩
          have hvc := fullVoteCount_le_c G C0 t st.1 v
          have hpos : 1 ≤ fullVoteCount G C0 t st.1 v :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv⟩⟩
          omega
        have hB0 : (badChecks G C0 t st.1 y).card = 0 := by
          unfold badChecks
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ h
          have hsome : (checkFlipVote G C0 t st.1 u).isSome = true := (Bool.and_eq_true _ _ ▸ h).1
          rw [Option.isSome_iff_exists] at hsome
          rcases hsome with ⟨v, hv⟩
          have hvc := fullVoteCount_le_c G C0 t st.1 v
          have hpos : 1 ≤ fullVoteCount G C0 t st.1 v :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv⟩⟩
          omega
        have hS0 : touchedVars G C0 t st.1 st.2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have h1 := (mem_touchedVars_iff G C0 t st.1 st.2 v).mp hv
          rw [hst, activeVoteCount_eq_full G C0 ht] at h1
          have hvc := fullVoteCount_le_c G C0 t st.1 v
          omega
        simp [hA0, hB0, hS0]
      · have h2c_ne : ((2 * c : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Finset.sum_div] at hsum
        exact (div_left_inj' h2c_ne).mp hsum
    exact_mod_cast h2
  omega

/-- **`Claim 26` (`claim26_sampled_size_conc`, `COSS '24` Section 4.1):**
For any `ε' > 0`, `c > 0`, `2 t < d0`, and valid state `st` with `|M| = |A| + |B| ≥ 1`,
the upper-tail failure probability `Pr[|P| ≥ (1 + ε') * |M| / (2 c)]` is at most
`exp (-ε'² * |M| / (2 c²))` (and two-sided deviation is at most `2 * exp (-ε'² * |M| / (2 c²))`). -/
theorem claim26_sampled_size_conc {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (hc : 0 < c) {t : Nat} (ht : 2 * t < d0)
    {st : DecodeState n m} (hst : ValidState G C0 st) (y : BinVec n)
    (hM_pos : 1 ≤ (goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card)
    {ε' : ℝ} (hε' : 0 ≤ ε') :
    let M : ℝ := (((goodChecks G C0 t st.1 y).card + (badChecks G C0 t st.1 y).card : Nat) : ℝ)
    (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        (1 + ε') * (M / ((2 * c : Nat) : ℝ)) ≤ ((randSampleSet G C0 t st ω).card : ℝ))).card : ℝ) /
      (((2 * c : Nat) : ℝ) ^ n) ≤
      Real.exp (-(ε' ^ 2 * M / (2 * (c : ℝ) ^ 2))) := by
  intro M
  set S := touchedVars G C0 t st.1 st.2
  set tau : Fin n → Nat := activeVoteCount G C0 t st.1 st.2
  have htau : ∀ v, tau v ≤ 2 * c := by
    intro v
    dsimp only [tau]
    rw [hst, activeVoteCount_eq_full G C0 ht]
    have := fullVoteCount_le_c G C0 t st.1 v
    omega
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum := randSample_expected_card G C0 ht hst y
    change ∑ v ∈ S, (tau v : ℝ) / ((2 * c : Nat) : ℝ) = M / ((2 * c : Nat) : ℝ) at hsum
    rw [hne, Finset.sum_empty] at hsum
    have h2c_pos : (0 : ℝ) < ((2 * c : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_gt : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hpos : (0 : ℝ) < M / ((2 * c : Nat) : ℝ) := div_pos hM_gt h2c_pos
    linarith
  have h2c_pos : 0 < 2 * c := by omega
  set Δ : ℝ := ε' * (M / ((2 * c : Nat) : ℝ))
  have hΔ_nn : 0 ≤ Δ := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    positivity
  have hup := finite_hoeffding_upper h2c_pos tau htau hS_ne hΔ_nn
  have hcard_eq : ∀ ω : Fin n → Fin (2 * c),
      ((randSampleSet G C0 t st ω).card : ℝ) =
        ∑ v ∈ S, if (ω v).val < tau v then (1 : ℝ) else 0 := by
    intro ω
    unfold randSampleSet
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmu := randSample_expected_card G C0 ht hst y
  have hfilt_eq :
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        (1 + ε') * (M / ((2 * c : Nat) : ℝ)) ≤ ((randSampleSet G C0 t st ω).card : ℝ)) =
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        ∑ v ∈ S, (tau v : ℝ) / ((2 * c : Nat) : ℝ) + Δ ≤
          ∑ v ∈ S, if (ω v).val < tau v then (1 : ℝ) else 0) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard_eq, hmu]
    dsimp only [Δ, M]
    constructor <;> intro h <;> linarith
  rw [hfilt_eq]
  refine le_trans hup (Real.exp_le_exp.mpr ?_)
  have hS_le_M : (S.card : ℝ) ≤ M := by
    dsimp only [S, M]
    exact_mod_cast card_touchedVars_le_card_M G C0 ht hst y
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hstep : 2 * Δ ^ 2 / M ≤ 2 * Δ ^ 2 / (S.card : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hS_pos hS_le_M
  have heq_rhs : 2 * Δ ^ 2 / M = ε' ^ 2 * M / (2 * (c : ℝ) ^ 2) := by
    dsimp only [Δ]
    push_cast
    field_simp [ne_of_gt hM_pos_r, ne_of_gt hc_pos_r]
  have hneg_eq : -2 * Δ ^ 2 / (S.card : ℝ) = -(2 * Δ ^ 2 / (S.card : ℝ)) := by ring
  linarith

/-- **`Claim 27` (`claim27_sampled_corrupt_conc`, `COSS '24` Section 4.1):**
Whenever `δ d0 > 3`, `1 ≤ |F| ≤ α n`, and `st` is valid, with `ε = cossEpsRand δ = ε₀ δ² / 4`,
`Pr[|P ∩ F| ≤ (1/2 + ε) * |M| / (2 c)] ≤ exp (-ε² * |M| / (2 c²))`. -/
theorem claim27_sampled_corrupt_conc {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    {st : DecodeState n m} (hst : ValidState G.toRegBipartiteGraph C0 st)
    (hF_pos : 1 ≤ (corruptSet st.1 y).card)
    (hF : ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ)) :
    let M : ℝ := (((goodChecks G.toRegBipartiteGraph C0 (cossT δ) st.1 y).card +
      (badChecks G.toRegBipartiteGraph C0 (cossT δ) st.1 y).card : Nat) : ℝ)
    let ε : ℝ := (cossEpsRand δ : ℝ)
    (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        ((randSampleSet G.toRegBipartiteGraph C0 (cossT δ) st ω ∩ corruptSet st.1 y).card : ℝ) ≤
          (1 / 2 + ε) * (M / ((2 * c : Nat) : ℝ)))).card : ℝ) / (((2 * c : Nat) : ℝ) ^ n) ≤
      Real.exp (-(ε ^ 2 * M / (2 * (c : ℝ) ^ 2))) := by
  intro M ε
  set t := cossT δ
  set SF := touchedVars G.toRegBipartiteGraph C0 t st.1 st.2 ∩ corruptSet st.1 y
  set tau : Fin n → Nat := activeVoteCount G.toRegBipartiteGraph C0 t st.1 st.2
  rcases cossT_bounds G.hδ_pos G.hδ_le with ⟨ht1, _, hδt1⟩
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, h2t, _, _⟩
  have htau : ∀ v, tau v ≤ 2 * c := by
    intro v
    dsimp only [tau]
    rw [hst, activeVoteCount_eq_full G.toRegBipartiteGraph C0 h2t]
    have := fullVoteCount_le_c G.toRegBipartiteGraph C0 t st.1 v
    dsimp only [t] at this
    omega
  -- Show |A| ≥ (1/2 + 2 ε) * M from Equation (7) and (8)
  have hA_ge_M : (1 / 2 + 2 * ε) * M ≤ ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℝ) := by
    have hdiff := card_good_sub_bad_ge G C0 hδd0 hy hF
    have hsum_le := card_good_add_bad_le G.toRegBipartiteGraph C0 h2t (x := st.1) hy
    have hAB_le :
        (((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card +
          (badChecks G.toRegBipartiteGraph C0 t st.1 y).card : Nat) : ℚ) ≤
          (c : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
      exact_mod_cast le_trans hsum_le.1 hsum_le.2
    have hq :
        (1 / 2 + 2 * cossEpsRand δ) *
            (((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card +
              (badChecks G.toRegBipartiteGraph C0 t st.1 y).card : Nat) : ℚ) ≤
          ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℚ) := by
      have he_eq : 2 * cossEpsRand δ = cossEps0 δ * δ ^ 2 / 2 := by unfold cossEpsRand; ring
      rw [he_eq]
      have h1 : cossEps0 δ * δ ^ 2 *
          (((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card +
            (badChecks G.toRegBipartiteGraph C0 t st.1 y).card : Nat) : ℚ) ≤
          cossEps0 δ * δ ^ 2 * ((c : ℚ) * ((corruptSet st.1 y).card : ℚ)) := by
        have := (cossEps0_bounds G.hδ_pos G.hδ_le).1
        exact mul_le_mul_of_nonneg_left hAB_le (by positivity)
      push_cast at h1 ⊢
      linarith
    have hr :
        (((1 / 2 + 2 * cossEpsRand δ) *
            (((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card +
              (badChecks G.toRegBipartiteGraph C0 t st.1 y).card : Nat) : ℚ) : ℚ) : ℝ) ≤
          (((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    push_cast at hr
    dsimp only [M, ε, t] at hr ⊢
    push_cast
    exact hr
  have hM_pos : (0 : ℝ) < M := by
    have hA_eq := goodChecks_eq_nbrsLe G.toRegBipartiteGraph C0 h2t (x := st.1) hy
    have hprop := G.card_nbrs_le_t_ge (corruptSet st.1 y) hF ht1
    rw [← hA_eq] at hprop
    have hA_pos_q : (0 : ℚ) < ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℚ) := by
      have h1 : (0 : ℚ) < (δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ) :=
        div_pos (sub_pos.mpr hδt1) (Nat.cast_pos.mpr ht1)
      have h2 : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
      have h3 : (0 : ℚ) < ((corruptSet st.1 y).card : ℚ) := Nat.cast_pos.mpr hF_pos
      have h4 := mul_pos (mul_pos h1 h2) h3
      linarith
    have hA_pos_r : (0 : ℝ) < ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℝ) := by
      exact_mod_cast hA_pos_q
    dsimp only [M]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (badChecks G.toRegBipartiteGraph C0 t st.1 y).card]
  have h2c_pos_nat : 0 < 2 * c := by have := G.hc; omega
  have h2c_pos : (0 : ℝ) < ((2 * c : Nat) : ℝ) := Nat.cast_pos.mpr h2c_pos_nat
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact_mod_cast (cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0).1.1
  have hexp_Y :
      (1 / 2 + 2 * ε) * (M / ((2 * c : Nat) : ℝ)) ≤
        ∑ v ∈ SF, (tau v : ℝ) / ((2 * c : Nat) : ℝ) := by
    have h1 := randSample_expected_corrupt_ge G.toRegBipartiteGraph C0 h2t hst y
    have h2 : (1 / 2 + 2 * ε) * (M / ((2 * c : Nat) : ℝ)) ≤
        ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℝ) / ((2 * c : Nat) : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hA_ge_M (le_of_lt h2c_pos)
    exact le_trans h2 h1
  have hSF_ne : SF.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hexp_Y
    have : 0 < (1 / 2 + 2 * ε) * (M / ((2 * c : Nat) : ℝ)) := by positivity
    linarith
  set Δ : ℝ := ε * (M / ((2 * c : Nat) : ℝ))
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hlow := finite_hoeffding_lower h2c_pos_nat tau htau hSF_ne hΔ_nn
  have hcard_eq : ∀ ω : Fin n → Fin (2 * c),
      ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) =
        ∑ v ∈ SF, if (ω v).val < tau v then (1 : ℝ) else 0 := by
    intro ω
    have hEq_set :
        randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y =
          SF.filter (fun v => (ω v).val < tau v) := by
      ext v
      simp only [randSampleSet, SF, tau, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hEq_set, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub_filt :
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) ≤
          (1 / 2 + ε) * (M / ((2 * c : Nat) : ℝ))) ⊆
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        ∑ v ∈ SF, (if (ω v).val < tau v then (1 : ℝ) else 0) ≤
          ∑ v ∈ SF, (tau v : ℝ) / ((2 * c : Nat) : ℝ) - Δ) := by
    intro ω hω
    have h1 := (Finset.mem_filter.mp hω).2
    rw [hcard_eq] at h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_⟩
    dsimp only [Δ]
    linarith
  have hprob_le :
      (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) ≤
          (1 / 2 + ε) * (M / ((2 * c : Nat) : ℝ)))).card : ℝ) / (((2 * c : Nat) : ℝ) ^ n) ≤
      Real.exp (-2 * Δ ^ 2 / (SF.card : ℝ)) :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_filt)) (by positivity))
      hlow
  refine le_trans hprob_le (Real.exp_le_exp.mpr ?_)
  have hSF_le_M : (SF.card : ℝ) ≤ M := by
    have h1 : SF.card ≤ (touchedVars G.toRegBipartiteGraph C0 t st.1 st.2).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 := card_touchedVars_le_card_M G.toRegBipartiteGraph C0 h2t hst y
    dsimp only [M, t]
    exact_mod_cast le_trans h1 h2
  have hSF_pos : (0 : ℝ) < (SF.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSF_ne)
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr G.hc
  have hstep : 2 * Δ ^ 2 / M ≤ 2 * Δ ^ 2 / (SF.card : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hSF_pos hSF_le_M
  have heq_rhs : 2 * Δ ^ 2 / M = ε ^ 2 * M / (2 * (c : ℝ) ^ 2) := by
    dsimp only [Δ]
    push_cast
    field_simp [ne_of_gt hM_pos, ne_of_gt hc_pos_r]
  have hneg_eq : -2 * Δ ^ 2 / (SF.card : ℝ) = -(2 * Δ ^ 2 / (SF.card : ℝ)) := by ring
  linarith

/-- **`Claim 28` (`claim28_unsat_guard_implies_gamma`, `COSS '24` Section 4.1):**
If `δ d0 > 3`, `|F| ≤ α n`, and `|U(x)| ≤ (δ - 1 / d0) * c * γ * n`, then `|F| ≤ γ n`. -/
theorem claim28_unsat_guard_implies_gamma {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ))
    (hU : ((unsatChecks G.toRegBipartiteGraph C0 x).card : ℚ) ≤
      (δ - 1 / (d0 : ℚ)) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ)) :
    ((corruptSet x y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) := by
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, _, hd0_4, _⟩
  have hlb := card_unsatChecks_ge G C0 (by omega) hy hF
  have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd01_pos : (0 : ℚ) < ((d0 - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
  have hrat_gt : δ - 1 / (d0 : ℚ) < (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ) := by
    have hEq : δ - 1 / (d0 : ℚ) = (δ * (d0 : ℚ) - 1) / (d0 : ℚ) := by
      field_simp [ne_of_gt hd0_pos]
    rw [hEq, div_lt_div_iff₀ hd0_pos hd01_pos]
    have hcast : ((d0 - 1 : Nat) : ℚ) = (d0 : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    nlinarith
  have hδd0_sub_pos : 0 < δ - 1 / (d0 : ℚ) := by
    have hEq : δ - 1 / (d0 : ℚ) = (δ * (d0 : ℚ) - 1) / (d0 : ℚ) := by
      field_simp [ne_of_gt hd0_pos]
    rw [hEq]
    exact div_pos (by linarith) hd0_pos
  by_contra hgt
  push Not at hgt
  have h1 :
      (δ - 1 / (d0 : ℚ)) * (c : ℚ) * (cossGamma c d0 α δ * (n : ℚ)) <
        ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet x y).card : ℚ) := by
    have ha := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hrat_gt hc_pos)
      (lt_of_le_of_lt (mul_nonneg (le_of_lt (cossGamma_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0).1)
        (Nat.cast_nonneg n)) hgt)
    have hb := mul_lt_mul_of_pos_left hgt (mul_pos hδd0_sub_pos hc_pos)
    linarith
  linarith

/-- Explicit positive exponent rate `κ_rand` (independent of `n`) for `Algorithm 5` failure
probability `≤ 3 * R_rand * exp (-κ_rand * n)`. -/
def cossRandDecayRate (c d0 : Nat) (α δ : ℚ) : ℚ :=
  let t := cossT δ
  let cM := ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) *
    (δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ
  (cossEpsRand δ) ^ 2 * cM / (8 * (c : ℚ) ^ 2)

/-- `cossRandDecayRate > 0` whenever `δ d0 > 3`. -/
theorem cossRandDecayRate_pos {c d0 : Nat} {α δ : ℚ}
    (hc : 0 < c) (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδd0 : 3 < δ * (d0 : ℚ)) :
    0 < cossRandDecayRate c d0 α δ := by
  rcases cossT_bounds hδ_pos hδ_le with ⟨ht1, _, hδt1⟩
  rcases cossT_lt_d0 hδ_pos hδ_le hδd0 with ⟨_, _, hd0_4, _⟩
  rcases cossGamma_bounds hc hα_pos hδ_pos hδ_le hδd0 with ⟨hγ_pos, _, _, _⟩
  have heR_pos := (cossRand_params_bounds hc hα_pos hδ_pos hδ_le hδd0).1.1
  have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : 0 < δ - 1 / (d0 : ℚ) := by
    have : δ - 1 / (d0 : ℚ) = (δ * (d0 : ℚ) - 1) / (d0 : ℚ) := by field_simp [ne_of_gt hd0_pos]
    rw [this]; exact div_pos (by linarith) hd0_pos
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
  have ht_pos : (0 : ℚ) < (cossT δ : ℚ) := Nat.cast_pos.mpr ht1
  have hfrac_pos : 0 < (δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ) :=
    div_pos (sub_pos.mpr hδt1) ht_pos
  unfold cossRandDecayRate
  dsimp only
  positivity

/-- Single-round randomized contraction failure bound (`[COSS24-E3]`): whenever `|F| ≤ α n` and
the top-of-loop guard fails (`|U| > (δ - 1 / d0) c γ n`), we have `|M| ≥ c_M * n = Θ(n)` and
`Pr[|F'| > (1 - ρ) |F|] ≤ 3 * exp (-κ_rand * n)`. -/
theorem randStep_contraction_fail_prob {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    {st : DecodeState n m} (hst : ValidState G.toRegBipartiteGraph C0 st)
    (hF : ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ))
    (hguard_fail : (δ - 1 / (d0 : ℚ)) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) < (st.2.card : ℚ)) :
    (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
          ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω).1.1 y).card : ℚ))).card : ℝ) /
      (((2 * c : Nat) : ℝ) ^ n) ≤
      3 * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) := by
  set t := cossT δ
  rcases cossT_bounds G.hδ_pos G.hδ_le with ⟨ht1, _, hδt1⟩
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, h2t, hd0_4, _⟩
  rcases cossGamma_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨hγ_pos, _, _, _⟩
  rcases cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨⟨heR_pos, _⟩, ⟨hρ_pos, _⟩, _⟩
  have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht1
  have hsub_pos : 0 < δ - 1 / (d0 : ℚ) := by
    have : δ - 1 / (d0 : ℚ) = (δ * (d0 : ℚ) - 1) / (d0 : ℚ) := by field_simp [ne_of_gt hd0_pos]
    rw [this]; exact div_pos (by linarith) hd0_pos
  -- From guard failure and |U| ≤ c |F|, deduce |F| > (δ - 1/d0) γ n ≥ 0, hence |F| ≥ 1
  have hU_le_cF : (st.2.card : ℚ) ≤ (c : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
    rw [hst]
    exact_mod_cast card_unsatChecks_le G.toRegBipartiteGraph C0 hy
  have hF_gt : (δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ * (n : ℚ) < ((corruptSet st.1 y).card : ℚ) := by
    have h1 : (c : ℚ) * ((δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ * (n : ℚ)) <
        (c : ℚ) * ((corruptSet st.1 y).card : ℚ) := by linarith
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hc_pos)
  have hF_pos : 1 ≤ (corruptSet st.1 y).card := by
    by_contra h0
    have hcard0 : (corruptSet st.1 y).card = 0 := by omega
    rw [hcard0, Nat.cast_zero] at hF_gt
    have : (0 : ℚ) ≤ (δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ * (n : ℚ) := by
      have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      positivity
    linarith
  -- Lower bound |M| = |A| + |B| ≥ |A| ≥ ((δ(t+1)-1)/t) c |F| ≥ cM * n
  set M_nat := (goodChecks G.toRegBipartiteGraph C0 t st.1 y).card +
    (badChecks G.toRegBipartiteGraph C0 t st.1 y).card
  have hA_lb :
      ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) ≤
        ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℚ) := by
    have hA_eq := goodChecks_eq_nbrsLe G.toRegBipartiteGraph C0 h2t (x := st.1) hy
    have hprop := G.card_nbrs_le_t_ge (corruptSet st.1 y) hF ht1
    rwa [← hA_eq] at hprop
  have hM_lb_F :
      ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) ≤
        (M_nat : ℚ) := by
    have hM_cast : (M_nat : ℚ) =
        ((goodChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℚ) +
          ((badChecks G.toRegBipartiteGraph C0 t st.1 y).card : ℚ) := Nat.cast_add _ _
    linarith [Nat.cast_nonneg (α := ℚ) (badChecks G.toRegBipartiteGraph C0 t st.1 y).card]
  have hM_pos : 1 ≤ M_nat := by
    by_contra h0
    have hM0 : M_nat = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM_lb_F
    have hfrac_pos : 0 < (δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ) := div_pos (sub_pos.mpr hδt1) ht_pos
    have hF_pos_q : (0 : ℚ) < ((corruptSet st.1 y).card : ℚ) := Nat.cast_pos.mpr hF_pos
    have : (0 : ℚ) < ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) :=
      mul_pos (mul_pos hfrac_pos hc_pos) hF_pos_q
    linarith
  have hM_lb_n :
      ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) *
          (δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ * (n : ℚ) ≤ (M_nat : ℚ) := by
    have hfrac_pos : 0 < (δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ) := div_pos (sub_pos.mpr hδt1) ht_pos
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hF_gt) (mul_nonneg (le_of_lt hfrac_pos) (le_of_lt hc_pos))
    linarith
  -- Good event: |P| < (1 + ε/2) M/(2c) AND |P ∩ F| > (1/2 + ε) M/(2c) ⇒ |F'| ≤ (1 - ρ) |F|
  set ε : ℝ := (cossEpsRand δ : ℝ)
  set M : ℝ := (M_nat : ℝ)
  have h2c_pos : (0 : ℝ) < ((2 * c : Nat) : ℝ) := Nat.cast_pos.mpr (by have := G.hc; omega)
  have hbad_sub :
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
          ((corruptSet (randStepActive G.toRegBipartiteGraph C0 t st ω).1.1 y).card : ℚ)) ⊆
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        (1 + ε / 2) * (M / ((2 * c : Nat) : ℝ)) ≤
          ((randSampleSet G.toRegBipartiteGraph C0 t st ω).card : ℝ)) ∪
      (Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) ≤
          (1 / 2 + ε) * (M / ((2 * c : Nat) : ℝ))) := by
    intro ω hω
    have hfail_q := (Finset.mem_filter.mp hω).2
    by_contra hnot
    rw [Finset.mem_union] at hnot
    push Not at hnot
    rcases hnot with ⟨hnot1, hnot2⟩
    have hP_lt : ((randSampleSet G.toRegBipartiteGraph C0 t st ω).card : ℝ) <
        (1 + ε / 2) * (M / ((2 * c : Nat) : ℝ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot1
      exact hnot1
    have hPF_gt : (1 / 2 + ε) * (M / ((2 * c : Nat) : ℝ)) <
        ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot2
      exact hnot2
    -- |F'| = |F| + |P| - 2 |P ∩ F| ≤ |F| - (3 ε / (4 c)) * M ≤ (1 - ρ) |F|
    have hcard_eq :
        ((corruptSet (randStepActive G.toRegBipartiteGraph C0 t st ω).1.1 y).card : ℝ) +
          2 * ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) =
          ((corruptSet st.1 y).card : ℝ) + ((randSampleSet G.toRegBipartiteGraph C0 t st ω).card : ℝ) := by
      unfold randStepActive
      dsimp only
      exact_mod_cast card_corruptSet_flipBits_add st.1 y (randSampleSet G.toRegBipartiteGraph C0 t st ω)
    have hF'_le_r :
        ((corruptSet (randStepActive G.toRegBipartiteGraph C0 t st ω).1.1 y).card : ℝ) ≤
          ((corruptSet st.1 y).card : ℝ) - (3 * ε / 2) * (M / ((2 * c : Nat) : ℝ)) := by
      linarith
    have hM_lb_F_r :
        ((((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) : ℚ) : ℝ) ≤
          M := by
      dsimp only [M]
      exact_mod_cast hM_lb_F
    push_cast at hM_lb_F_r
    have hε_pos_r : 0 < ε := by dsimp only [ε]; exact_mod_cast heR_pos
    have hred_ge :
        (cossRhoRand δ : ℝ) * ((corruptSet st.1 y).card : ℝ) ≤
          (3 * ε / 2) * (M / ((2 * c : Nat) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hM_lb_F_r
        (div_nonneg (by linarith : (0 : ℝ) ≤ 3 * ε / 2) (le_of_lt h2c_pos))
      have hEq :
          (3 * ε / 2) / ((2 * c : Nat) : ℝ) *
              ((((δ : ℝ) * (((t + 1 : Nat) : ℝ)) - 1) / (t : ℝ)) * (c : ℝ) * ((corruptSet st.1 y).card : ℝ)) =
            (cossRhoRand δ : ℝ) * ((corruptSet st.1 y).card : ℝ) := by
        dsimp only [ε]
        unfold cossRhoRand
        push_cast
        have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp G.hc)
        have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht1)
        field_simp [hc_ne, ht_ne]
        ring
      have hEq2 : (3 * ε / 2) * (M / ((2 * c : Nat) : ℝ)) = (3 * ε / 2) / ((2 * c : Nat) : ℝ) * M := by ring
      push_cast at hmul hEq2 hEq ⊢
      linarith
    have hfail_r :
        (1 - (cossRhoRand δ : ℝ)) * ((corruptSet st.1 y).card : ℝ) <
          ((corruptSet (randStepActive G.toRegBipartiteGraph C0 t st ω).1.1 y).card : ℝ) := by
      have hcast := Rat.cast_lt (K := ℝ).mpr hfail_q
      push_cast at hcast
      exact hcast
    linarith
  have h26 := claim26_sampled_size_conc G.toRegBipartiteGraph C0 G.hc h2t hst y hM_pos
    (ε' := ε / 2) (by
      have hε_pos : 0 < ε := by dsimp only [ε]; exact_mod_cast heR_pos
      linarith)
  have h27 := claim27_sampled_corrupt_conc G C0 hδd0 hy hst hF_pos hF
  have hunion :
      (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
        (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
          ((corruptSet (randStepActive G.toRegBipartiteGraph C0 t st ω).1.1 y).card : ℚ))).card : ℝ) /
        (((2 * c : Nat) : ℝ) ^ n) ≤
      Real.exp (-((ε / 2) ^ 2 * M / (2 * (c : ℝ) ^ 2))) +
        Real.exp (-(ε ^ 2 * M / (2 * (c : ℝ) ^ 2))) := by
    have hcard_u :
        (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
          (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
            ((corruptSet (randStepActive G.toRegBipartiteGraph C0 t st ω).1.1 y).card : ℚ))).card : ℝ) ≤
        (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
          (1 + ε / 2) * (M / ((2 * c : Nat) : ℝ)) ≤
            ((randSampleSet G.toRegBipartiteGraph C0 t st ω).card : ℝ))).card : ℝ) +
        (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω =>
          ((randSampleSet G.toRegBipartiteGraph C0 t st ω ∩ corruptSet st.1 y).card : ℝ) ≤
            (1 / 2 + ε) * (M / ((2 * c : Nat) : ℝ)))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hbad_sub) (Finset.card_union_le _ _)
    have hdiv := div_le_div_of_nonneg_right hcard_u (by positivity : (0 : ℝ) ≤ ((2 * c : Nat) : ℝ) ^ n)
    rw [add_div] at hdiv
    exact le_trans hdiv (add_le_add h26 h27)
  have hM_lb_n_r :
      ((((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) *
          (δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ * (n : ℚ) : ℚ) : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast hM_lb_n
  have hrate_le :
      (cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ) ≤ (ε / 2) ^ 2 * M / (2 * (c : ℝ) ^ 2) := by
    have hEq_lhs :
        (cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ) =
          ε ^ 2 * ((((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) *
            (δ - 1 / (d0 : ℚ)) * cossGamma c d0 α δ * (n : ℚ) : ℚ) : ℝ) / (8 * (c : ℝ) ^ 2) := by
      dsimp only [ε]
      unfold cossRandDecayRate
      push_cast
      ring
    have hEq_rhs : (ε / 2) ^ 2 * M / (2 * (c : ℝ) ^ 2) = ε ^ 2 * M / (8 * (c : ℝ) ^ 2) := by ring
    rw [hEq_lhs, hEq_rhs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_lb_n_r (sq_nonneg ε)) (by positivity)
  have hrate_le2 :
      (cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ) ≤ ε ^ 2 * M / (2 * (c : ℝ) ^ 2) := by
    have h1 : (ε / 2) ^ 2 * M / (2 * (c : ℝ) ^ 2) ≤ ε ^ 2 * M / (2 * (c : ℝ) ^ 2) := by
      have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have h1' : (ε / 2) ^ 2 ≤ ε ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1' hM_nn) (by positivity)
    exact le_trans hrate_le h1
  have hexp1 : Real.exp (-((ε / 2) ^ 2 * M / (2 * (c : ℝ) ^ 2))) ≤
      Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(ε ^ 2 * M / (2 * (c : ℝ) ^ 2))) ≤
      Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) := Real.exp_pos _
  linarith

/-- Recursive pre-guarded randomized loop (`Algorithm 5`, `[COSS24-E3]`): tests the termination
guard `|U| ≤ (δ - 1 / d0) c γ n` at the **top** of every round BEFORE sampling, invoking
`mainDecodeActive` immediately upon triggering (or at the end of `r` rounds). -/
def randDecodeLoop {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0)
    (α δ : ℚ) :
    (r : Nat) → DecodeState n m → (Fin r → Fin n → Fin (2 * c)) → BinVec n × Nat
  | 0, st, _ =>
      let res := mainDecodeActive G C0 α δ st.1
      (res.1, res.2)
  | r + 1, st, ωs =>
      if (st.2.card : ℚ) ≤ (δ - 1 / (d0 : ℚ)) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) then
        let res := mainDecodeActive G C0 α δ st.1
        (res.1, res.2)
      else
        let step := randStepActive G C0 (cossT δ) st (ωs 0)
        let rest := randDecodeLoop G C0 α δ r step.1 (fun i => ωs i.succ)
        (rest.1, step.2 + rest.2)

/-- **`Algorithm 5` (`randDecodeActive` — Pre-Guarded Full-Radius Randomized Decoder,
`[COSS24-E3]`):** runs `R_rand = cossRandRounds c d0 α δ` top-guarded sampling rounds followed by
`mainDecodeActive`, returning `(x_out, total_ops)`. -/
def randDecodeActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (α δ : ℚ) (x : BinVec n)
    (ωs : Fin (cossRandRounds c d0 α δ) → Fin n → Fin (2 * c)) : BinVec n × Nat :=
  let st0 := initDecodeState G C0 x
  let res := randDecodeLoop G C0 α δ (cossRandRounds c d0 α δ) st0 ωs
  (res.1, m + res.2)

/-- Explicit constant `C_rand` (independent of `n`) for `Lemma 25` linear-time randomized decoding. -/
def randDecodeOpsConst (c d d0 : Nat) (α δ : ℚ) : ℚ :=
  (c : ℚ) + ((cossRandRounds c d0 α δ : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) +
    mainDecodeOpsConst c d d0 α δ

/-- **Per-Trajectory Linear Operation Bound (`Lemma 25`, `randDecodeLoop_good_ops_le`):**
Whenever every sampling step encounters a valid contraction coin, `randDecodeLoop` recovers `y`
in at most `r * (3 + c) * c * n + mainDecodeOpsConst * n = O(n)` total differential operations. -/
theorem randDecodeLoop_good_ops_le {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y) :
    ∀ (r : Nat) (st : DecodeState n m) (ωs : Fin r → Fin n → Fin (2 * c)),
      ValidState G.toRegBipartiteGraph C0 st →
      ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ) →
      (1 - cossRhoRand δ) ^ r * ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) →
      (∀ k : Fin r,
        ∀ st_k : DecodeState n m,
          ValidState G.toRegBipartiteGraph C0 st_k →
          ((corruptSet st_k.1 y).card : ℚ) ≤ α * (n : ℚ) →
          (δ - 1 / (d0 : ℚ)) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) < (st_k.2.card : ℚ) →
          ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st_k (ωs k)).1.1 y).card : ℚ) ≤
            (1 - cossRhoRand δ) * ((corruptSet st_k.1 y).card : ℚ)) →
      (randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).1 = y ∧
      ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).2 : ℚ) ≤
        (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
          mainDecodeOpsConst c d d0 α δ * (n : ℚ)
  | 0, st, _, _, _, hF_γ, _ => by
      simp only [pow_zero, one_mul] at hF_γ
      have hdet := coSS24_theorem3_deterministic_decode G C0 hδd0 hy hF_γ
      unfold randDecodeLoop
      dsimp only
      exact ⟨hdet.1, by simp [hdet.2]⟩
  | r + 1, st, ωs, hst, hF_α, hF_dec, hgood_all => by
      rcases cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨_, ⟨hρ_pos, hρ_lt⟩, _⟩
      unfold randDecodeLoop
      dsimp only
      by_cases hguard :
          (st.2.card : ℚ) ≤ (δ - 1 / (d0 : ℚ)) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ)
      · simp only [hguard, ↓reduceIte]
        have hF_γ := claim28_unsat_guard_implies_gamma G C0 hδd0 hy hF_α (hst ▸ hguard)
        have hdet := coSS24_theorem3_deterministic_decode G C0 hδd0 hy hF_γ
        have hnn : 0 ≤ ((r + 1 : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) := by positivity
        exact ⟨hdet.1, by linarith [hdet.2]⟩
      · simp only [hguard, ↓reduceIte]
        push Not at hguard
        have hstep := randStepActive_valid_and_ops G.toRegBipartiteGraph C0 (cossT δ) hst (ωs 0)
        have hF1_con := hgood_all 0 st hst hF_α hguard
        have hF1_α :
            ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1.1 y).card : ℚ) ≤
              α * (n : ℚ) := by
          have : ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1.1 y).card : ℚ) ≤
              ((corruptSet st.1 y).card : ℚ) := by
            nlinarith [Nat.cast_nonneg (α := ℚ) (corruptSet st.1 y).card]
          exact le_trans this hF_α
        have hF1_dec :
            (1 - cossRhoRand δ) ^ r *
              ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1.1 y).card : ℚ) ≤
              cossGamma c d0 α δ * (n : ℚ) := by
          have hmul := mul_le_mul_of_nonneg_left hF1_con (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - cossRhoRand δ) r)
          rw [pow_succ'] at hF_dec
          nlinarith
        have ih := randDecodeLoop_good_ops_le G C0 hδd0 hy r
          (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1 (fun i => ωs i.succ)
          hstep.1 hF1_α hF1_dec (fun k => hgood_all k.succ)
        have hm_le_cn : (m : ℚ) ≤ (c : ℚ) * (n : ℚ) := by
          have hedge := G.toRegBipartiteGraph.reg_edge_count
          have hd1 : 1 ≤ d := G.hd
          have hm_nat : m ≤ c * n := by
            calc m = 1 * m := (Nat.one_mul m).symm
              _ ≤ d * m := Nat.mul_le_mul_right m hd1
              _ = c * n := hedge.symm
          exact_mod_cast hm_nat
        have hU_le_m : st.2.card ≤ m := by
          calc st.2.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := by simp
        have hops_step : ((randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).2 : ℚ) ≤
            ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) := by
          have h1 : ((randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).2 : ℚ) ≤
              ((3 + c : Nat) : ℚ) * (m : ℚ) := by
            exact_mod_cast le_trans hstep.2 (Nat.mul_le_mul_left (3 + c) hU_le_m)
          have h2 := mul_le_mul_of_nonneg_left hm_le_cn (Nat.cast_nonneg (α := ℚ) (3 + c))
          linarith
        exact ⟨ih.1, by push_cast at hops_step ih ⊢; linarith [ih.2]⟩

/-- Joint correctness + `O(n)` operation bound (`Lemma 25` + `Theorem 6` / `Theorem 23`):
fiber induction proving `Pr[out ≠ y ∨ ops > budget] ≤ 3 * r * exp (-κ_rand * n)`. -/
theorem randDecodeLoop_joint_fail_prob_le {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y) :
    ∀ (r : Nat) (st : DecodeState n m),
      ValidState G.toRegBipartiteGraph C0 st →
      ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ) →
      (1 - cossRhoRand δ) ^ r * ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) →
      (((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωs =>
          (randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).1 ≠ y ∨
          (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
            mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
            ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).2 : ℚ))).card : ℝ) /
        ((((2 * c : Nat) : ℝ) ^ n) ^ r) ≤
        (3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ))
  | 0, st, _, _, hF_γ => by
      simp only [pow_zero, one_mul] at hF_γ
      have hdet := coSS24_theorem3_deterministic_decode G C0 hδd0 hy hF_γ
      have hempty :
          (Finset.univ : Finset (Fin 0 → Fin n → Fin (2 * c))).filter (fun ωs =>
            (randDecodeLoop G.toRegBipartiteGraph C0 α δ 0 st ωs).1 ≠ y ∨
            (0 : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
              mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
              ((randDecodeLoop G.toRegBipartiteGraph C0 α δ 0 st ωs).2 : ℚ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ωs _
        unfold randDecodeLoop
        dsimp only
        push Not
        exact ⟨hdet.1, by linarith [hdet.2]⟩
      simp only [Nat.cast_zero] at hempty ⊢
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  | r + 1, st, hst, hF_α, hF_dec => by
      have h2c_pos : (0 : ℝ) < ((2 * c : Nat) : ℝ) ^ n :=
        pow_pos (Nat.cast_pos.mpr (by have := G.hc; omega)) n
      have h2c_pow_pos : (0 : ℝ) < (((2 * c : Nat) : ℝ) ^ n) ^ r := pow_pos h2c_pos r
      by_cases hguard :
          (st.2.card : ℚ) ≤ (δ - 1 / (d0 : ℚ)) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ)
      · have hF_γ := claim28_unsat_guard_implies_gamma G C0 hδd0 hy hF_α (hst ▸ hguard)
        have hdet := coSS24_theorem3_deterministic_decode G C0 hδd0 hy hF_γ
        have hempty :
            (Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
              (randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).1 ≠ y ∨
              ((r + 1 : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                ((randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).2 : ℚ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ωs _
          unfold randDecodeLoop
          dsimp only
          simp only [hguard, ↓reduceIte]
          push Not
          have hnn : 0 ≤ ((r + 1 : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) := by positivity
          exact ⟨hdet.1, by linarith [hdet.2]⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
      · push Not at hguard
        have hm_le_cn : (m : ℚ) ≤ (c : ℚ) * (n : ℚ) := by
          have hedge := G.toRegBipartiteGraph.reg_edge_count
          have hd1 : 1 ≤ d := G.hd
          have hm_nat : m ≤ c * n := by
            calc m = 1 * m := (Nat.one_mul m).symm
              _ ≤ d * m := Nat.mul_le_mul_right m hd1
              _ = c * n := hedge.symm
          exact_mod_cast hm_nat
        have hU_le_m : st.2.card ≤ m := by
          calc st.2.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := by simp
        have hstep_ops : ∀ ω0 : Fin n → Fin (2 * c),
            ((randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).2 : ℚ) ≤
              ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) := by
          intro ω0
          have hst0 := (randStepActive_valid_and_ops G.toRegBipartiteGraph C0 (cossT δ) hst ω0).2
          have h1 : ((randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).2 : ℚ) ≤
              ((3 + c : Nat) : ℚ) * (m : ℚ) := by
            exact_mod_cast le_trans hst0 (Nat.mul_le_mul_left (3 + c) hU_le_m)
          have h2 := mul_le_mul_of_nonneg_left hm_le_cn (Nat.cast_nonneg (α := ℚ) (3 + c))
          linarith
        have hcard_le_sum :
            ((Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
              (randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).1 ≠ y ∨
              ((r + 1 : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                ((randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).2 : ℚ))).card ≤
            ∑ ω0 : Fin n → Fin (2 * c),
              ((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωr =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                  (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).1 ≠ y ∨
                (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).2 : ℚ))).card := by
          have hsub :
              (Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).1 ≠ y ∨
                ((r + 1 : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).2 : ℚ)) ⊆
              (Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                  (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1 (fun i => ωs i.succ)).1 ≠ y ∨
                (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1 (fun i => ωs i.succ)).2 : ℚ)) := by
            intro ωs hωs
            have hcond := (Finset.mem_filter.mp hωs).2
            unfold randDecodeLoop at hcond
            dsimp only at hcond
            simp only [not_le.mpr hguard, ↓reduceIte] at hcond
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ ωs, ?_⟩
            rcases hcond with hne | hbig
            · exact Or.inl hne
            · right
              have hso := hstep_ops (ωs 0)
              push_cast at hso hbig ⊢
              linarith
          have hbij :
              ((Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                  (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1 (fun i => ωs i.succ)).1 ≠ y ∨
                (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1
                      (fun i => ωs i.succ)).2 : ℚ))).card =
              ∑ ω0 : Fin n → Fin (2 * c),
                ((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωr =>
                  (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).1 ≠ y ∨
                  (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                    mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                    ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                      (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).2 : ℚ))).card := by
            have hprod :
                ((Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
                  (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1 (fun i => ωs i.succ)).1 ≠ y ∨
                  (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                    mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                    ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                      (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st (ωs 0)).1
                      (fun i => ωs i.succ)).2 : ℚ))).card =
                ((Finset.univ : Finset ((Fin n → Fin (2 * c)) × (Fin r → Fin n → Fin (2 * c)))).filter (fun p =>
                  (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st p.1).1 p.2).1 ≠ y ∨
                  (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                    mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                    ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                      (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st p.1).1 p.2).2 : ℚ))).card := by
              refine Finset.card_bij (fun ωs _ => (ωs 0, fun i => ωs i.succ)) ?_ ?_ ?_
              · intro ωs hωs
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hωs).2⟩
              · intro ωs₁ _ ωs₂ _ heq
                funext i
                refine Fin.cases (congrArg Prod.fst heq) (fun j => congrFun (congrArg Prod.snd heq) j) i
              · intro p hp
                refine ⟨Fin.cons p.1 p.2, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩, ?_⟩
                ext <;> simp
            rw [hprod, Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ω0 _ => ?_
            rw [Finset.card_filter]
          exact le_trans (Finset.card_le_card hsub) (le_of_eq hbij)
        have hstep_fail := randStep_contraction_fail_prob G C0 hδd0 hy hst hF_α hguard
        rcases cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨_, ⟨_, hρ_lt⟩, _⟩
        have hsum_le :
            (∑ ω0 : Fin n → Fin (2 * c),
              (((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωr =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                  (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).1 ≠ y ∨
                (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).2 : ℚ))).card : ℝ)) ≤
            (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω0 =>
              (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ))).card : ℝ) *
              ((((2 * c : Nat) : ℝ) ^ n) ^ r) +
            (((2 * c : Nat) : ℝ) ^ n) *
              ((3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) *
                ((((2 * c : Nat) : ℝ) ^ n) ^ r)) := by
          have hpt : ∀ ω0 : Fin n → Fin (2 * c),
              (((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωr =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                  (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).1 ≠ y ∨
                (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).2 : ℚ))).card : ℝ) ≤
              (if (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                  ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ)
               then ((((2 * c : Nat) : ℝ) ^ n) ^ r) else 0) +
              (3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) *
                ((((2 * c : Nat) : ℝ) ^ n) ^ r) := by
            intro ω0
            by_cases hbad :
                (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                  ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ)
            · simp only [hbad, ↓reduceIte]
              have hle_all : ∀ s : Finset (Fin r → Fin n → Fin (2 * c)), s.card ≤ ((2 * c) ^ n) ^ r := by
                intro s
                calc s.card ≤ (Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).card := Finset.card_le_univ _
                  _ = ((2 * c) ^ n) ^ r := by simp [Fintype.card_pi]
              have hle_all_r :
                  (((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωr =>
                    (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                      (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).1 ≠ y ∨
                    (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                      mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                      ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                        (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).2 : ℚ))).card : ℝ) ≤
                    ((((2 * c : Nat) : ℝ) ^ n) ^ r) := by exact_mod_cast hle_all _
              have hnn : 0 ≤ (3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) *
                  ((((2 * c : Nat) : ℝ) ^ n) ^ r) := by positivity
              linarith
            · simp only [hbad, ↓reduceIte, zero_add]
              push Not at hbad
              have hst1 := (randStepActive_valid_and_ops G.toRegBipartiteGraph C0 (cossT δ) hst ω0).1
              have hF1_α :
                  ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ) ≤
                    α * (n : ℚ) := by
                have hρ_pos := (cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0).2.1
                have hle_F :
                    ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ) ≤
                      ((corruptSet st.1 y).card : ℚ) := by
                  nlinarith [Nat.cast_nonneg (α := ℚ) (corruptSet st.1 y).card]
                exact le_trans hle_F hF_α
              have hF1_dec :
                  (1 - cossRhoRand δ) ^ r *
                    ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ) ≤
                    cossGamma c d0 α δ * (n : ℚ) := by
                have hmul := mul_le_mul_of_nonneg_left hbad
                  (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - cossRhoRand δ) r)
                rw [pow_succ'] at hF_dec
                nlinarith
              have ih := randDecodeLoop_joint_fail_prob_le G C0 hδd0 hy r
                (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 hst1 hF1_α hF1_dec
              exact (div_le_iff₀ h2c_pow_pos).mp ih
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Fin (2 * c))))
            (fun ω0 _ => hpt ω0)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum
          have hcard_univ : (Fintype.card (Fin n → Fin (2 * c)) : ℝ) = ((2 * c : Nat) : ℝ) ^ n := by simp
          rw [nsmul_eq_mul, hcard_univ] at hsum
          have hsum_bad :
              (∑ ω0 : Fin n → Fin (2 * c),
                if (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                    ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ)
                then ((((2 * c : Nat) : ℝ) ^ n) ^ r) else 0) =
              (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω0 =>
                (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                  ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ))).card : ℝ) *
                ((((2 * c : Nat) : ℝ) ^ n) ^ r) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          linarith
        have hcast_le :
            (((Finset.univ : Finset (Fin (r + 1) → Fin n → Fin (2 * c))).filter (fun ωs =>
              (randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).1 ≠ y ∨
              ((r + 1 : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                ((randDecodeLoop G.toRegBipartiteGraph C0 α δ (r + 1) st ωs).2 : ℚ))).card : ℝ) ≤
            ∑ ω0 : Fin n → Fin (2 * c),
              (((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωr =>
                (randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                  (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).1 ≠ y ∨
                (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
                  mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
                  ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r
                    (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1 ωr).2 : ℚ))).card : ℝ) := by
          exact_mod_cast hcard_le_sum
        rw [pow_succ']
        have hdiv := div_le_div_of_nonneg_right (le_trans hcast_le hsum_le)
          (mul_nonneg (le_of_lt h2c_pos) (le_of_lt h2c_pow_pos))
        have hsimp :
            ((((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω0 =>
              (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ))).card : ℝ) *
              ((((2 * c : Nat) : ℝ) ^ n) ^ r) +
              (((2 * c : Nat) : ℝ) ^ n) *
                ((3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) *
                  ((((2 * c : Nat) : ℝ) ^ n) ^ r))) /
              ((((2 * c : Nat) : ℝ) ^ n) * ((((2 * c : Nat) : ℝ) ^ n) ^ r)) =
            (((Finset.univ : Finset (Fin n → Fin (2 * c))).filter (fun ω0 =>
              (1 - cossRhoRand δ) * ((corruptSet st.1 y).card : ℚ) <
                ((corruptSet (randStepActive G.toRegBipartiteGraph C0 (cossT δ) st ω0).1.1 y).card : ℚ))).card : ℝ) /
              (((2 * c : Nat) : ℝ) ^ n) +
            (3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) := by
          field_simp [ne_of_gt h2c_pos, ne_of_gt h2c_pow_pos]
        rw [hsimp] at hdiv
        have hr1 : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
        rw [hr1]
        linarith

/-- Fiber-splitting failure probability bound for `Lemma 24` (corollary of
`randDecodeLoop_joint_fail_prob_le`). -/
theorem randDecodeLoop_fail_prob_le {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (r : Nat) (st : DecodeState n m)
    (hst : ValidState G.toRegBipartiteGraph C0 st)
    (hF_α : ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ))
    (hF_dec : (1 - cossRhoRand δ) ^ r * ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ)) :
    (((Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωs =>
        (randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).1 ≠ y)).card : ℝ) /
      ((((2 * c : Nat) : ℝ) ^ n) ^ r) ≤
      (3 * r : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) := by
  have hsub :
      (Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωs =>
        (randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).1 ≠ y) ⊆
      (Finset.univ : Finset (Fin r → Fin n → Fin (2 * c))).filter (fun ωs =>
        (randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).1 ≠ y ∨
        (r : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
          mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
          ((randDecodeLoop G.toRegBipartiteGraph C0 α δ r st ωs).2 : ℚ)) := by
    intro ωs hωs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ωs, Or.inl (Finset.mem_filter.mp hωs).2⟩
  have hjoint := randDecodeLoop_joint_fail_prob_le G C0 hδd0 hy r st hst hF_α hF_dec
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity))
    hjoint

/-- **`Lemma 24` (`lemma24_randDecode_correct_prob`, `COSS '24` Section 4):**
Whenever `δ d0 > 3` and `d_H(x, y) ≤ α n` (full expansion radius!), `randDecodeActive` fails to
recover `y` with probability at most `3 * R_rand * exp (-κ_rand * n) = exp (-Θ_{c,δ,d0,α}(n))`. -/
theorem lemma24_randDecode_correct_prob {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : (hammingDist x y : ℚ) ≤ α * (n : ℚ)) :
    (((Finset.univ : Finset (Fin (cossRandRounds c d0 α δ) → Fin n → Fin (2 * c))).filter
        (fun ωs => (randDecodeActive G.toRegBipartiteGraph C0 α δ x ωs).1 ≠ y)).card : ℝ) /
      ((((2 * c : Nat) : ℝ) ^ n) ^ (cossRandRounds c d0 α δ)) ≤
      (3 * (cossRandRounds c d0 α δ) : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) := by
  rcases cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨_, ⟨_, hρ_lt⟩, hR_pow⟩
  have hF_dec :
      (1 - cossRhoRand δ) ^ (cossRandRounds c d0 α δ) * ((corruptSet x y).card : ℚ) ≤
        cossGamma c d0 α δ * (n : ℚ) := by
    change ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ) at hF
    have h1 := mul_le_mul_of_nonneg_left hF
      (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - cossRhoRand δ) (cossRandRounds c d0 α δ))
    have h2 := mul_le_mul_of_nonneg_right hR_pow (Nat.cast_nonneg (α := ℚ) n)
    linarith
  exact randDecodeLoop_fail_prob_le G C0 hδd0 hy (cossRandRounds c d0 α δ)
    (initDecodeState G.toRegBipartiteGraph C0 x) (initDecodeState_valid _ _ _) hF hF_dec

/-- **`Theorem 6` / `Theorem 23` (`coSS24_theorem6_randomized_decode`, `COSS '24` Sections 1 & 4 —
Full-Radius `α n` Randomized `O(n)`-Operation Decoding):**
For every `(c, d, α, δ)`-bipartite expander `G` and `[d, k0, d0]`-linear inner code `C₀` with
**`δ * d0 > 3`**, whenever `y ∈ T(G, C₀)` and `d_H(x, y) ≤ α n`, pre-guarded `randDecodeActive`
recovers **`y` exactly in `≤ randDecodeOpsConst c d d0 α δ * n = O_{c,d,d0,α,δ}(n)` operations**
with failure probability at most `3 * R_rand * exp (-κ_rand * n) = exp (-Θ_{c,δ,d0,α}(n))`. -/
theorem coSS24_theorem6_randomized_decode {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : (hammingDist x y : ℚ) ≤ α * (n : ℚ)) :
    0 < cossRandDecayRate c d0 α δ ∧
    (((Finset.univ : Finset (Fin (cossRandRounds c d0 α δ) → Fin n → Fin (2 * c))).filter
        (fun ωs =>
          (randDecodeActive G.toRegBipartiteGraph C0 α δ x ωs).1 ≠ y ∨
          randDecodeOpsConst c d d0 α δ * (n : ℚ) <
            ((randDecodeActive G.toRegBipartiteGraph C0 α δ x ωs).2 : ℚ))).card : ℝ) /
      ((((2 * c : Nat) : ℝ) ^ n) ^ (cossRandRounds c d0 α δ)) ≤
      (3 * (cossRandRounds c d0 α δ) : ℝ) * Real.exp (-(cossRandDecayRate c d0 α δ : ℝ) * (n : ℝ)) := by
  refine ⟨cossRandDecayRate_pos G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0, ?_⟩
  rcases cossRand_params_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨_, ⟨_, hρ_lt⟩, hR_pow⟩
  have hF_dec :
      (1 - cossRhoRand δ) ^ (cossRandRounds c d0 α δ) * ((corruptSet x y).card : ℚ) ≤
        cossGamma c d0 α δ * (n : ℚ) := by
    change ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ) at hF
    have h1 := mul_le_mul_of_nonneg_left hF
      (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - cossRhoRand δ) (cossRandRounds c d0 α δ))
    have h2 := mul_le_mul_of_nonneg_right hR_pow (Nat.cast_nonneg (α := ℚ) n)
    linarith
  have hm_le_cn : (m : ℚ) ≤ (c : ℚ) * (n : ℚ) := by
    have hedge := G.toRegBipartiteGraph.reg_edge_count
    have hd1 : 1 ≤ d := G.hd
    have hm_nat : m ≤ c * n := by
      calc m = 1 * m := (Nat.one_mul m).symm
        _ ≤ d * m := Nat.mul_le_mul_right m hd1
        _ = c * n := hedge.symm
    exact_mod_cast hm_nat
  have hsub :
      (Finset.univ : Finset (Fin (cossRandRounds c d0 α δ) → Fin n → Fin (2 * c))).filter
        (fun ωs =>
          (randDecodeActive G.toRegBipartiteGraph C0 α δ x ωs).1 ≠ y ∨
          randDecodeOpsConst c d d0 α δ * (n : ℚ) <
            ((randDecodeActive G.toRegBipartiteGraph C0 α δ x ωs).2 : ℚ)) ⊆
      (Finset.univ : Finset (Fin (cossRandRounds c d0 α δ) → Fin n → Fin (2 * c))).filter
        (fun ωs =>
          (randDecodeLoop G.toRegBipartiteGraph C0 α δ (cossRandRounds c d0 α δ)
            (initDecodeState G.toRegBipartiteGraph C0 x) ωs).1 ≠ y ∨
          ((cossRandRounds c d0 α δ : Nat) : ℚ) * ((3 + c : Nat) : ℚ) * (c : ℚ) * (n : ℚ) +
            mainDecodeOpsConst c d d0 α δ * (n : ℚ) <
            ((randDecodeLoop G.toRegBipartiteGraph C0 α δ (cossRandRounds c d0 α δ)
              (initDecodeState G.toRegBipartiteGraph C0 x) ωs).2 : ℚ)) := by
    intro ωs hωs
    have hcond := (Finset.mem_filter.mp hωs).2
    unfold randDecodeActive randDecodeOpsConst at hcond
    dsimp only at hcond
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ωs, ?_⟩
    rcases hcond with hne | hbig
    · exact Or.inl hne
    · right
      push_cast at hbig ⊢
      linarith
  have hjoint := randDecodeLoop_joint_fail_prob_le G C0 hδd0 hy (cossRandRounds c d0 α δ)
    (initDecodeState G.toRegBipartiteGraph C0 x) (initDecodeState_valid _ _ _) hF hF_dec
  have h2c_nn : (0 : ℝ) ≤ (((2 * c : Nat) : ℝ) ^ n) ^ (cossRandRounds c d0 α δ) := by positivity
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) h2c_nn) hjoint

/-- Comparative concentration bridge pairing COSS '24's independent `[0, 1]` finite Hoeffding
inequality (`finite_hoeffding_upper`) with `AKS87ExpanderChernoffCore`'s spectral expander-walk
Chernoff inequality (`aks87_expander_two_sided_chernoff`). -/
theorem coSS24_vs_aks87_concentration_bridge :
    (∀ {n K : Nat} (_hK : 0 < K) (tau : Fin n → Nat) (_htau : ∀ v, tau v ≤ K)
        {S : Finset (Fin n)} (_hS : S.Nonempty) {Δ : ℝ} (_hΔ : 0 ≤ Δ),
      (((Finset.univ : Finset (Fin n → Fin K)).filter (fun ω =>
          ∑ v ∈ S, (tau v : ℝ) / (K : ℝ) + Δ ≤
            ∑ v ∈ S, (if (ω v).val < tau v then (1 : ℝ) else 0))).card : ℝ) / ((K : ℝ) ^ n) ≤
        Real.exp (-2 * Δ ^ 2 / (S.card : ℝ))) ∧
    (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : PNP.AKS87ExpanderWalkHittingCore.LabelledGraph V L} {lam : ℝ},
      PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam → lam ≤ 1 →
      ∀ (n : ℕ) (B : Finset V) {ε : ℝ}, 0 ≤ ε → ε ≤ 2 →
        PNP.AKS87ExpanderChernoffCore.deviationProb G n B (lam + ε) ≤
          2 * Real.exp (-((1 - lam) * ε ^ 2 * (n + 1) / 4))) :=
  ⟨fun {_ _} hK tau htau {_} hS {_} hΔ => finite_hoeffding_upper hK tau htau hS hΔ,
   fun {_ _ _ _ _ _ _ _ _} hG hlam1 n B {_} hε0 hε2 =>
     PNP.AKS87ExpanderChernoffCore.aks87_expander_two_sided_chernoff hG hlam1 n B hε0 hε2⟩

end RandomizedDecoding

/-! ## Section 2: Clocked `Type 0` `BMPolyTimeFn` Tanner Syndrome Verifier -/

section BMPolyTimeSyndromeVerifier

open PNP.HeytingFPBinaryBridge

/-- Convert a `ZMod 2` bit to a `Bool` (`1 ↦ true`, `0 ↦ false`). -/
def zmod2ToBool (b : ZMod 2) : Bool := decide (b = 1)

/-- Convert a `Bool` to a `ZMod 2` bit (`true ↦ 1`, `false ↦ 0`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Round-trip `boolToZMod2 (zmod2ToBool b) = b`. -/
theorem boolToZMod2_zmod2ToBool (b : ZMod 2) : boolToZMod2 (zmod2ToBool b) = b := by
  revert b; decide

/-- Round-trip `zmod2ToBool (boolToZMod2 b) = b`. -/
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- Encode a binary vector `x : BinVec n` as a `Word` (`List Bool`) of length `n`. -/
def vecToWord {n : Nat} (x : BinVec n) : PNP.HeytingRefutationLattice.Word :=
  (List.finRange n).map (fun i => zmod2ToBool (x i))

/-- Decode a `Word` into `BinVec n` (padding missing entries with `0`). -/
def wordToVec (n : Nat) (w : PNP.HeytingRefutationLattice.Word) : BinVec n :=
  fun i => boolToZMod2 (w.getD i.val false)

/-- `vecToWord x` has exact length `n`. -/
theorem vecToWord_length {n : Nat} (x : BinVec n) : (vecToWord x).length = n := by
  simp [vecToWord]

/-- Exact round-trip `wordToVec n (vecToWord x) = x`. -/
theorem wordToVec_vecToWord {n : Nat} (x : BinVec n) : wordToVec n (vecToWord x) = x := by
  funext i
  unfold wordToVec vecToWord
  simp [List.getD_eq_getElem?_getD, i.isLt, boolToZMod2_zmod2ToBool]

/-- Reference `m`-bit syndrome word for `(G, C₀)`: returns `[!C0.mem (x_{N(0)}), …, !C0.mem (x_{N(m-1)})]`
when `w.length = n`, and `[]` when `w.length ≠ n`. -/
def tannerSyndromeWord {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (w : PNP.HeytingRefutationLattice.Word) :
    PNP.HeytingRefutationLattice.Word :=
  if w.length = n then
    (List.finRange m).map (fun u => !(C0.mem (restrictCheck G (wordToVec n w) u)))
  else
    []

/-- Reference Boolean codeword-membership test for `T(G, C₀)` on `Word`. -/
def tannerCheckWord {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  decide (w.length = n) && (tannerSyndromeWord G C0 w).all (fun b => !b)

/-- `tannerCheckWord G C0 (vecToWord x) = true ↔ TannerCode G C0 x`. -/
theorem tannerCheckWord_vecToWord_iff {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) :
    tannerCheckWord G C0 (vecToWord x) = true ↔ TannerCode G C0 x := by
  unfold tannerCheckWord tannerSyndromeWord TannerCode
  simp only [vecToWord_length, ↓reduceIte, decide_true, Bool.true_and, wordToVec_vecToWord,
    List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_apply, Bool.not_not, true_implies]

/-- Local helper: updating register `j` with its current content is the identity. -/
private theorem supd_same' {k : Nat} (s : SState k) (j : Fin k) : supd s j (s j) = s := by
  funext i; unfold supd; split_ifs with h; exact h ▸ rfl; rfl

/-- Local helper: exact 4-register sum formula for `rtotalLen`. -/
private theorem rtotalLen_eq_sum4 (s : RState 4) :
    rtotalLen s = (s 0).length + (s 1).length + (s 2).length + (s 3).length := by
  dsimp only [rtotalLen, totalLen, stoList]
  have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- Local helper: popping one bit from register `j` reduces `rtotalLen` by `1`. -/
private theorem rtotalLen_supd_cons (s : RState 4) (j : Fin 4) (b : Bool)
    (bs : PNP.HeytingRefutationLattice.Word) (h : s j = b :: bs) :
    rtotalLen (supd s j bs) + 1 = rtotalLen s := by
  have h1 := totalLen_supd s j bs
  change rtotalLen (supd s j bs) + (s j).length = rtotalLen s + bs.length at h1
  rw [h, List.length_cons] at h1
  omega

/-- Local helper: replacing register `j` with a shorter word never increases `rtotalLen`. -/
private theorem rtotalLen_supd_le (s : RState 4) (j : Fin 4)
    (w : PNP.HeytingRefutationLattice.Word) (h : w.length ≤ (s j).length) :
    rtotalLen (supd s j w) ≤ rtotalLen s := by
  have h1 := totalLen_supd s j w
  change rtotalLen (supd s j w) + (s j).length = rtotalLen s + w.length at h1
  omega

/-- 4-register `RProg 4` subroutine that pops `k` bits from register `2` (scratch copy of input)
and pushes the `k`-th bit (`getD k false`) onto register `3` (check buffer). -/
def extractBitRProg : Nat → RProg 4
  | 0 => .popBit 2 (.pushBit 3 false) (.pushBit 3 false) (.pushBit 3 true)
  | k + 1 => .popBit 2 (.pushBit 3 false) (extractBitRProg k) (extractBitRProg k)

/-- `RRun` specification for `extractBitRProg k`: leaves registers `0, 1` untouched, clears
scratch register `2` (or leaves tail), and pushes `w.getD k false` onto register `3`. -/
theorem extractBitRProg_run :
    ∀ (k : Nat) (s : RState 4),
      ∃ r2', r2'.length ≤ (s 2).length ∧
        RRun (extractBitRProg k) s (supd (supd s 2 r2') 3 ((s 2).getD k false :: s 3))
          (k + 2) (rtotalLen s + 1)
  | 0, s => by
      cases hw : s 2 with
      | nil =>
          refine ⟨[], by simp [hw], ?_⟩
          have h1 := RRun.pushBit (3 : Fin 4) false s
          have h0 := RRun.popBitNil (p0 := .pushBit 3 false) (p1 := .pushBit 3 true) hw h1
          have hsupd : supd (supd s 2 []) 3 (false :: s 3) = supd s 3 (false :: s 3) := by
            funext i; fin_cases i <;> simp [supd, hw]
          simpa [extractBitRProg, List.getD, hsupd] using h0.mono (by omega) (by omega)
      | cons b bs =>
          refine ⟨bs, by simp [hw], ?_⟩
          have h1 := RRun.pushBit (3 : Fin 4) b (supd s 2 bs)
          have hlen : rtotalLen (supd s 2 bs) + 1 = rtotalLen s :=
            rtotalLen_supd_cons s 2 b bs hw
          have h0 : RRun (extractBitRProg 0) s (supd (supd s 2 bs) 3 (b :: (supd s 2 bs) 3))
              (1 + 1) (max (rtotalLen s) (rtotalLen (supd s 2 bs) + 1)) :=
            RRun.popBitCons hw (by cases b <;> exact h1)
          have h3 : (supd s 2 bs) 3 = s 3 := by simp [supd]
          rw [h3] at h0
          simpa [List.getD] using h0.mono (by omega) (by rw [hlen]; omega)
  | k + 1, s => by
      cases hw : s 2 with
      | nil =>
          refine ⟨[], by simp [hw], ?_⟩
          have h1 := RRun.pushBit (3 : Fin 4) false s
          have h0 := RRun.popBitNil (p0 := extractBitRProg k) (p1 := extractBitRProg k) hw h1
          have hsupd : supd (supd s 2 []) 3 (false :: s 3) = supd s 3 (false :: s 3) := by
            funext i; fin_cases i <;> simp [supd, hw]
          simpa [extractBitRProg, List.getD, hsupd] using h0.mono (by omega) (by omega)
      | cons b bs =>
          obtain ⟨r2', hr2', hrec⟩ := extractBitRProg_run k (supd s 2 bs)
          have hlen : rtotalLen (supd s 2 bs) + 1 = rtotalLen s :=
            rtotalLen_supd_cons s 2 b bs hw
          have hs2 : (supd s 2 bs) 2 = bs := by simp [supd]
          have hs3 : (supd s 2 bs) 3 = s 3 := by simp [supd]
          rw [hs2] at hr2'; rw [hs2, hs3] at hrec
          have hsupd : supd (supd (supd s 2 bs) 2 r2') 3 (bs.getD k false :: s 3) =
              supd (supd s 2 r2') 3 (bs.getD k false :: s 3) := by
            funext i; fin_cases i <;> simp [supd]
          rw [hsupd] at hrec
          have hpop : RRun (extractBitRProg (k + 1)) s
              (supd (supd s 2 r2') 3 (bs.getD k false :: s 3))
              ((k + 2) + 1) (max (rtotalLen s) (rtotalLen (supd s 2 bs) + 1)) :=
            RRun.popBitCons hw (by cases b <;> exact hrec)
          refine ⟨r2', by simp [hw]; omega, ?_⟩
          simpa [List.getD] using hpop.mono (by omega) (by rw [hlen]; omega)

/-- Copy saved input from register `1` into scratch register `2`, extract the `idx`-th bit onto
register `3`, and clear scratch register `2`. -/
def fetchBitRProg (idx : Nat) : RProg 4 :=
  .seq (.copyTo 1 2) (.seq (extractBitRProg idx) (.clear 2))

/-- `RRun` specification for `fetchBitRProg idx` assuming `s 2 = []`: preserves `s 0, s 1, s 2 = []`
and pushes `(s 1).getD idx false` onto register `3`. -/
theorem fetchBitRProg_run (idx : Nat) (s : RState 4) (h2 : s 2 = []) :
    RRun (fetchBitRProg idx) s (supd s 3 ((s 1).getD idx false :: s 3))
      (idx + 4) (rtotalLen s + (s 1).length + 1) := by
  have hcopy := RRun.copyTo (src := (1 : Fin 4)) (dst := (2 : Fin 4)) (by decide) s
  set s1 := supd s 2 (s 1)
  have hl1 : rtotalLen s1 = rtotalLen s + (s 1).length := by
    have := totalLen_supd s 2 (s 1)
    change totalLen s1 + (s 2).length = totalLen s + (s 1).length at this
    rw [h2, List.length_nil, Nat.add_zero] at this
    exact this
  obtain ⟨r2', hr2', hext⟩ := extractBitRProg_run idx s1
  have hs1_2 : s1 2 = s 1 := by simp [s1, supd]
  have hs1_3 : s1 3 = s 3 := by simp [s1, supd]
  rw [hs1_2] at hr2'; rw [hs1_2, hs1_3] at hext
  set s2 := supd (supd s1 2 r2') 3 ((s 1).getD idx false :: s 3)
  have hclr := RRun.clear (2 : Fin 4) s2
  have hl2 : rtotalLen s2 ≤ rtotalLen s + (s 1).length + 1 := by
    have hsum : rtotalLen s2 = (s 0).length + (s 1).length + r2'.length + (s 3).length + 1 := by
      rw [rtotalLen_eq_sum4]; simp [s2, s1, supd]; omega
    have hsum0 : rtotalLen s = (s 0).length + (s 1).length + (s 3).length := by
      rw [rtotalLen_eq_sum4]; simp [h2]
    omega
  have hfin : supd s2 2 [] = supd s 3 ((s 1).getD idx false :: s 3) := by
    funext i; fin_cases i <;> simp [s2, s1, supd, h2]
  rw [hfin] at hclr
  exact (hcopy.seq (hext.seq hclr)).mono (by omega) (by rw [hl1]; omega)

/-- Extract the `d`-bit check word `[x_{N(u), 0}, …, x_{N(u), d-1}]` into register `3` by fetching
ports in reverse order (`d - 1` down to `0`). -/
def fetchCheckBitsAux {n m c d : Nat} (G : RegBipartiteGraph n m c d) (u : Fin m) :
    List (Fin d) → RProg 4
  | [] => .nop
  | j :: rest => .seq (fetchCheckBitsAux G u rest) (fetchBitRProg (G.checkNbr u j).val)

/-- `RRun` specification for `fetchCheckBitsAux`: pushes `js.map (fun j => (s 1).getD (G.checkNbr u j) false)`
onto register `3` while keeping `s 0, s 1, s 2 = []` unchanged. -/
theorem fetchCheckBitsAux_run {n m c d : Nat} (G : RegBipartiteGraph n m c d) (u : Fin m) :
    ∀ (js : List (Fin d)) (s : RState 4), s 2 = [] →
      RRun (fetchCheckBitsAux G u js) s
        (supd s 3 (js.map (fun j => (s 1).getD (G.checkNbr u j).val false) ++ s 3))
        (js.length * (n + 4)) (rtotalLen s + (s 1).length + js.length + 1)
  | [], s, _ => by
      simp only [fetchCheckBitsAux, List.map_nil, List.nil_append, supd_same', List.length_nil,
        Nat.zero_mul, Nat.add_zero]
      exact (RRun.nop s).mono le_rfl (by omega)
  | j :: rest, s, h2 => by
      have ih := fetchCheckBitsAux_run G u rest s h2
      set s1 := supd s 3 (rest.map (fun j' => (s 1).getD (G.checkNbr u j').val false) ++ s 3)
      have hs1_1 : s1 1 = s 1 := by simp [s1, supd]
      have hs1_2 : s1 2 = [] := by simp [s1, supd, h2]
      have hs1_3 : s1 3 = rest.map (fun j' => (s 1).getD (G.checkNbr u j').val false) ++ s 3 := by
        simp [s1, supd]
      have hlen1 : rtotalLen s1 = rtotalLen s + rest.length := by
        have := totalLen_supd s 3 (rest.map (fun j' => (s 1).getD (G.checkNbr u j').val false) ++ s 3)
        simp only [List.length_append, List.length_map] at this
        change totalLen s1 + (s 3).length = totalLen s + (rest.length + (s 3).length) at this
        change totalLen s1 = totalLen s + rest.length
        omega
      have hf := fetchBitRProg_run (G.checkNbr u j).val s1 hs1_2
      rw [hs1_1, hs1_3] at hf
      have hfin : supd s1 3 ((s 1).getD (G.checkNbr u j).val false ::
          (rest.map (fun j' => (s 1).getD (G.checkNbr u j').val false) ++ s 3)) =
          supd s 3 ((j :: rest).map (fun j' => (s 1).getD (G.checkNbr u j').val false) ++ s 3) := by
        funext i; fin_cases i <;> simp [s1, supd]
      rw [hfin] at hf
      have hlt_n : (G.checkNbr u j).val < n := (G.checkNbr u j).isLt
      exact (ih.seq hf).mono
        (by simp only [List.length_cons]; rw [Nat.succ_mul]; omega)
        (by simp only [List.length_cons]; rw [hlen1]; omega)

/-- Depth-`k` binary decision tree in `RProg 4` that pops `k` bits from register `3` and pushes
`!(pred (rev_prefix ++ popped))` onto register `0`. -/
def evalBoolTreeRProg : (k : Nat) → (PNP.HeytingRefutationLattice.Word → Bool) → RProg 4
  | 0, pred => .pushBit 0 (pred [])
  | k + 1, pred =>
      .popBit 3
        (.pushBit 0 false)
        (evalBoolTreeRProg k (fun bs => pred (false :: bs)))
        (evalBoolTreeRProg k (fun bs => pred (true :: bs)))

/-- Exact `RRun` specification for `evalBoolTreeRProg k pred`: when `s 3 = w` with `w.length = k`,
consumes register `3` to `[]` and pushes `pred w` onto register `0` in `k + 1` steps. -/
theorem evalBoolTreeRProg_run :
    ∀ (k : Nat) (pred : PNP.HeytingRefutationLattice.Word → Bool)
      (w : PNP.HeytingRefutationLattice.Word) (s : RState 4),
      s 3 = w → w.length = k →
      RRun (evalBoolTreeRProg k pred) s
        (supd (supd s 3 []) 0 (pred w :: s 0)) (k + 1) (rtotalLen s + 1)
  | 0, pred, [], s, hs3, _ => by
      have h1 := RRun.pushBit (0 : Fin 4) (pred []) s
      have hsupd : supd (supd s 3 []) 0 (pred [] :: s 0) = supd s 0 (pred [] :: s 0) := by
        funext i; fin_cases i <;> simp [supd, hs3]
      rw [hsupd]
      exact h1
  | 0, _, _ :: _, _, _, hlen => by simp at hlen
  | k + 1, _, [], _, _, hlen => by simp at hlen
  | k + 1, pred, b :: bs, s, hs3, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrec := evalBoolTreeRProg_run k (fun xs => pred (b :: xs)) bs (supd s 3 bs)
        (by simp [supd]) hlen
      have hs0 : (supd s 3 bs) 0 = s 0 := by simp [supd]
      rw [hs0] at hrec
      have hsupd : supd (supd (supd s 3 bs) 3 []) 0 (pred (b :: bs) :: s 0) =
          supd (supd s 3 []) 0 (pred (b :: bs) :: s 0) := by
        funext i; fin_cases i <;> simp [supd]
      rw [hsupd] at hrec
      have hlen_s : rtotalLen (supd s 3 bs) + 1 = rtotalLen s := rtotalLen_supd_cons s 3 b bs hs3
      have hpop : RRun (evalBoolTreeRProg (k + 1) pred) s
          (supd (supd s 3 []) 0 (pred (b :: bs) :: s 0))
          ((k + 1) + 1) (max (rtotalLen s) (rtotalLen (supd s 3 bs) + 1)) :=
        RRun.popBitCons hs3 (by cases b <;> exact hrec)
      exact hpop.mono le_rfl (by rw [hlen_s]; omega)

/-- Evaluate check `u` on the saved word in register `1` and push its syndrome bit
`!(C0.mem (x_{N(u)}))` onto register `0`. -/
def evalCheckRProg {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (u : Fin m) : RProg 4 :=
  .seq (fetchCheckBitsAux G u (List.finRange d))
    (evalBoolTreeRProg d (fun bs => !(C0.mem (wordToVec d bs))))

/-- `RRun` specification for `evalCheckRProg` when `s 2 = []` and `s 3 = []`. -/
theorem evalCheckRProg_run {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (u : Fin m) (s : RState 4) (h2 : s 2 = []) (h3 : s 3 = []) :
    RRun (evalCheckRProg G C0 u) s
      (supd s 0 ((!(C0.mem (restrictCheck G (wordToVec n (s 1)) u))) :: s 0))
      (d * (n + 4) + d + 1) (rtotalLen s + (s 1).length + d + 1) := by
  have hfetch := fetchCheckBitsAux_run G u (List.finRange d) s h2
  set w := (List.finRange d).map (fun j => (s 1).getD (G.checkNbr u j).val false)
  have hw_len : w.length = d := by simp [w]
  rw [h3, List.append_nil] at hfetch
  have htree := evalBoolTreeRProg_run d (fun bs => !(C0.mem (wordToVec d bs))) w (supd s 3 w)
    (by simp [supd]) hw_len
  have hvec : wordToVec d w = restrictCheck G (wordToVec n (s 1)) u := by
    funext j
    unfold wordToVec restrictCheck w
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [hvec] at htree
  have hfin : supd (supd (supd s 3 w) 3 []) 0
      ((!(C0.mem (restrictCheck G (wordToVec n (s 1)) u))) :: (supd s 3 w) 0) =
      supd s 0 ((!(C0.mem (restrictCheck G (wordToVec n (s 1)) u))) :: s 0) := by
    funext i; fin_cases i <;> simp [supd, h3]
  rw [hfin] at htree
  have hl1 : rtotalLen (supd s 3 w) = rtotalLen s + d := by
    have := totalLen_supd s 3 w
    change totalLen (supd s 3 w) + (s 3).length = totalLen s + w.length at this
    rw [h3, List.length_nil, Nat.add_zero, hw_len] at this
    exact this
  exact (hfetch.seq htree).mono
    (by simp only [List.length_finRange]; omega)
    (by simp only [List.length_finRange]; rw [hl1]; omega)

/-- Evaluate a list of checks `us` pushing their syndrome bits in order onto register `0`. -/
def evalChecksAux {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) : List (Fin m) → RProg 4
  | [] => .nop
  | u :: rest => .seq (evalChecksAux G C0 rest) (evalCheckRProg G C0 u)

/-- `RRun` specification for `evalChecksAux`. -/
theorem evalChecksAux_run {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) :
    ∀ (us : List (Fin m)) (s : RState 4), s 2 = [] → s 3 = [] →
      RRun (evalChecksAux G C0 us) s
        (supd s 0 (us.map (fun u => !(C0.mem (restrictCheck G (wordToVec n (s 1)) u))) ++ s 0))
        (us.length * (d * (n + 4) + d + 1)) (rtotalLen s + (s 1).length + us.length + d + 1)
  | [], s, _, _ => by
      simp only [evalChecksAux, List.map_nil, List.nil_append, supd_same', List.length_nil,
        Nat.zero_mul, Nat.add_zero]
      exact (RRun.nop s).mono le_rfl (by omega)
  | u :: rest, s, h2, h3 => by
      have ih := evalChecksAux_run G C0 rest s h2 h3
      set s1 := supd s 0 (rest.map (fun u' => !(C0.mem (restrictCheck G (wordToVec n (s 1)) u'))) ++ s 0)
      have hs1_1 : s1 1 = s 1 := by simp [s1, supd]
      have hs1_2 : s1 2 = [] := by simp [s1, supd, h2]
      have hs1_3 : s1 3 = [] := by simp [s1, supd, h3]
      have hl1 : rtotalLen s1 = rtotalLen s + rest.length := by
        have := totalLen_supd s 0 (rest.map (fun u' => !(C0.mem (restrictCheck G (wordToVec n (s 1)) u'))) ++ s 0)
        simp only [List.length_append, List.length_map] at this
        change totalLen s1 + (s 0).length = totalLen s + (rest.length + (s 0).length) at this
        change totalLen s1 = totalLen s + rest.length
        omega
      have hc := evalCheckRProg_run G C0 u s1 hs1_2 hs1_3
      rw [hs1_1] at hc
      have hfin : supd s1 0 ((!(C0.mem (restrictCheck G (wordToVec n (s 1)) u))) :: s1 0) =
          supd s 0 ((u :: rest).map (fun u' => !(C0.mem (restrictCheck G (wordToVec n (s 1)) u'))) ++ s 0) := by
        funext i; fin_cases i <;> simp [s1, supd]
      rw [hfin] at hc
      exact (ih.seq hc).mono
        (by simp only [List.length_cons, Nat.succ_mul]; omega)
        (by simp only [List.length_cons]; rw [hl1]; omega)

/-- Check that register `0` has exact length `k`, branching to `pEq` (with reg `0` = `[]`) if
`(s 0).length = k`, and to `pNe` (with reg `0` cleared to `[]`) otherwise. -/
def checkLenRProg : Nat → RProg 4 → RProg 4 → RProg 4
  | 0, pEq, pNe => .popBit 0 pEq (.seq (.clear 0) pNe) (.seq (.clear 0) pNe)
  | k + 1, pEq, pNe => .popBit 0 pNe (checkLenRProg k pEq pNe) (checkLenRProg k pEq pNe)

/-- `RRun` specification for `checkLenRProg`: branches accurately on `(s 0).length = k` while
leaving registers `1, 2, 3` untouched. -/
theorem checkLenRProg_run :
    ∀ (k : Nat) (pEq pNe : RProg 4) (s sEq sNe : RState 4) (T M : Nat),
      RRun pEq (supd s 0 []) sEq T M →
      RRun pNe (supd s 0 []) sNe T M →
      RRun (checkLenRProg k pEq pNe) s (if (s 0).length = k then sEq else sNe)
        (T + k + 2) (max (rtotalLen s) M)
  | 0, pEq, pNe, s, sEq, sNe, T, M, hEq, hNe => by
      cases hw : s 0 with
      | nil =>
          have hs0 : supd s 0 [] = s := by rw [← hw, supd_same']
          rw [hs0] at hEq
          have h := RRun.popBitNil (p0 := .seq (.clear 0) pNe) (p1 := .seq (.clear 0) pNe) hw hEq
          simp only [hw, List.length_nil, ↓reduceIte]
          exact h.mono (by omega) le_rfl
      | cons b bs =>
          have hclr := RRun.clear (0 : Fin 4) (supd s 0 bs)
          have hsupd : supd (supd s 0 bs) 0 [] = supd s 0 [] := by
            funext i; fin_cases i <;> simp [supd]
          rw [hsupd] at hclr
          have hl : rtotalLen (supd s 0 bs) + 1 = rtotalLen s := rtotalLen_supd_cons s 0 b bs hw
          have hseq := hclr.seq hNe
          have hpop := RRun.popBitCons hw (pN := pEq) (p0 := .seq (.clear 0) pNe)
            (p1 := .seq (.clear 0) pNe) (by cases b <;> exact hseq)
          simp only [hw, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
          exact hpop.mono (by omega) (by omega)
  | k + 1, pEq, pNe, s, sEq, sNe, T, M, hEq, hNe => by
      cases hw : s 0 with
      | nil =>
          have hs0 : supd s 0 [] = s := by rw [← hw, supd_same']
          rw [hs0] at hNe
          have h := RRun.popBitNil (p0 := checkLenRProg k pEq pNe) (p1 := checkLenRProg k pEq pNe) hw hNe
          simp only [hw, List.length_nil, Nat.zero_ne_add_one, ↓reduceIte]
          exact h.mono (by omega) le_rfl
      | cons b bs =>
          have hsupd : supd (supd s 0 bs) 0 [] = supd s 0 [] := by
            funext i; fin_cases i <;> simp [supd]
          have hEq' : RRun pEq (supd (supd s 0 bs) 0 []) sEq T M := by rwa [hsupd]
          have hNe' : RRun pNe (supd (supd s 0 bs) 0 []) sNe T M := by rwa [hsupd]
          have ih := checkLenRProg_run k pEq pNe (supd s 0 bs) sEq sNe T M hEq' hNe'
          have hs0' : (supd s 0 bs) 0 = bs := by simp [supd]
          rw [hs0'] at ih
          have hl : rtotalLen (supd s 0 bs) + 1 = rtotalLen s := rtotalLen_supd_cons s 0 b bs hw
          have hpop := RRun.popBitCons hw (pN := pNe)
            (p0 := checkLenRProg k pEq pNe) (p1 := checkLenRProg k pEq pNe)
            (by cases b <;> exact ih)
          simp only [hw, List.length_cons, Nat.succ.injEq]
          exact hpop.mono (by omega) (by omega)

/-- Complete 4-register `RProg 4` computing `tannerSyndromeWord G C0`. -/
def tannerSyndromeRProg {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) : RProg 4 :=
  .seq (.copyTo 0 1) (checkLenRProg n (evalChecksAux G C0 (List.finRange m)) .nop)

/-- **Clocked `Type 0` `BMPolyTimeFn` Tanner Syndrome Verifier (`tannerSyndromeWord_bmPolyTimeFn`):**
For every `(c, d)`-regular bipartite graph `G` and linear inner code `C₀`, the exact `m`-bit
syndrome function `tannerSyndromeWord G C0` is computable by a physical clocked 3-symbol
`BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem tannerSyndromeWord_bmPolyTimeFn {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) :
    BMPolyTimeFn (tannerSyndromeWord G C0) := by
  let cT : Nat := m * (d * (n + 4) + d + 1) + n + 3
  let cM : Nat := 2 + m + d + 1
  apply bmPolyTimeFn_of_rprog (n := 3) (tannerSyndromeRProg G C0) cT 0 cM 1
  intro w
  set s0 := initRState 3 w
  have hs0_0 : s0 0 = w := rfl
  have hs0_1 : s0 1 = [] := rfl
  have hs0_2 : s0 2 = [] := rfl
  have hs0_3 : s0 3 = [] := rfl
  have hl0 : rtotalLen s0 = w.length := by
    rw [rtotalLen_eq_sum4, hs0_0, hs0_1, hs0_2, hs0_3]
    simp
  have hcopy := RRun.copyTo (src := (0 : Fin 4)) (dst := (1 : Fin 4)) (by decide) s0
  set s1 := supd s0 1 w
  have hl1 : rtotalLen s1 = 2 * w.length := by
    have := totalLen_supd s0 1 w
    change totalLen s1 + (s0 1).length = totalLen s0 + w.length at this
    rw [hs0_1, List.length_nil, Nat.add_zero] at this
    change rtotalLen s1 = rtotalLen s0 + w.length at this
    omega
  set s1clr := supd s1 0 []
  have hl1clr : rtotalLen s1clr = w.length := by
    rw [rtotalLen_eq_sum4]
    simp [s1clr, s1, supd, hs0_2, hs0_3]
  have hs1clr_1 : s1clr 1 = w := by simp [s1clr, s1, supd]
  have hs1clr_2 : s1clr 2 = [] := by simp [s1clr, s1, supd, hs0_2]
  have hs1clr_3 : s1clr 3 = [] := by simp [s1clr, s1, supd, hs0_3]
  have hs1clr_0 : s1clr 0 = [] := by simp [s1clr, supd]
  have heval := evalChecksAux_run G C0 (List.finRange m) s1clr hs1clr_2 hs1clr_3
  rw [hs1clr_1, hs1clr_0, List.append_nil, List.length_finRange, hl1clr] at heval
  have hnop := RRun.nop s1clr
  rw [hl1clr] at hnop
  set T := m * (d * (n + 4) + d + 1)
  set M := 2 * w.length + m + d + 1
  have hbranch := checkLenRProg_run n (evalChecksAux G C0 (List.finRange m)) .nop s1
    (supd s1clr 0 ((List.finRange m).map (fun u => !(C0.mem (restrictCheck G (wordToVec n w) u)))))
    s1clr T M
    (heval.mono le_rfl (by omega))
    (hnop.mono (Nat.zero_le T) (by omega))
  have hs1_0 : s1 0 = w := by simp [s1, supd, hs0_0]
  rw [hs1_0] at hbranch
  have hfull := hcopy.seq hbranch
  rcases hfull with ⟨t, mPeak, ht, hm, hruns⟩
  refine ⟨t, mPeak, _, ?_, ?_, hruns, ?_⟩
  · simp only [Nat.pow_zero, Nat.mul_one]
    dsimp only [cT, T] at ht ⊢
    omega
  · simp only [Nat.pow_one]
    dsimp only [cM, M] at hm ⊢
    rw [hs0_0, hl0, hl1] at hm
    have hmul : (2 + m + d + 1) * (w.length + 1) =
        2 * w.length + (m + d + 1) * w.length + 2 + m + d + 1 := by ring
    omega
  · unfold tannerSyndromeWord
    split_ifs with hlen
    · simp [supd]
    · exact hs1clr_0

/-- Reduce the syndrome word in register `0` to `[all (fun b => !b)]` (returning `[true]` iff
register `0` has length `m` and every bit is `false`, else `[false]`). -/
def allFalseRProg : RProg 4 :=
  .seq (.pushBit 2 true)
    (.seq (.whilePop 0 .nop (.clear 2))
      (.popBit 2 (.pushBit 0 false) (.pushBit 0 true) (.pushBit 0 true)))

/-- `RRun` specification for `allFalseRProg`: replaces `s 0` with `[(s 0).all (fun b => !b)]`
assuming `s 2 = []`. -/
theorem allFalseRProg_loop_run :
    ∀ (w : PNP.HeytingRefutationLattice.Word) (s : RState 4),
      s 0 = w → (s 2 = [] ∨ s 2 = [true]) →
      RRun (.whilePop 0 .nop (.clear 2)) s
        (supd (supd s 0 []) 2 (if w.all (fun b => !b) then s 2 else []))
        (2 * w.length + 1) (rtotalLen s)
  | [], s, h0, _ => by
      simp only [List.all_nil, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.zero_add]
      have h := RRun.whileNil h0 (p0 := .nop) (p1 := .clear 2)
      have hs : supd (supd s 0 []) 2 (s 2) = s := by
        funext i; fin_cases i <;> simp [supd, h0]
      rw [hs]
      exact h
  | b :: bs, s, h0, h2 => by
      have hl : rtotalLen (supd s 0 bs) + 1 = rtotalLen s := rtotalLen_supd_cons s 0 b bs h0
      cases b with
      | false =>
          have hbody := RRun.nop (supd s 0 bs)
          have hs2 : (supd s 0 bs) 2 = s 2 := by simp [supd]
          have ih := allFalseRProg_loop_run bs (supd s 0 bs) (by simp [supd]) (hs2 ▸ h2)
          rw [hs2] at ih
          have hfin : supd (supd (supd s 0 bs) 0 []) 2 (if bs.all (fun x => !x) then s 2 else []) =
              supd (supd s 0 []) 2 (if (false :: bs).all (fun x => !x) then s 2 else []) := by
            funext i; fin_cases i <;> simp [supd]
          rw [hfin] at ih
          have hw := RRun.whileCons h0 hbody ih
          exact hw.mono (by simp only [List.length_cons]; omega) (by omega)
      | true =>
          have hbody := RRun.clear (2 : Fin 4) (supd s 0 bs)
          set s1 := supd (supd s 0 bs) 2 []
          have hs1_0 : s1 0 = bs := by simp [s1, supd]
          have hs1_2 : s1 2 = [] := by simp [s1, supd]
          have hl1 : rtotalLen s1 ≤ rtotalLen (supd s 0 bs) :=
            rtotalLen_supd_le (supd s 0 bs) 2 [] (Nat.zero_le _)
          have ih := allFalseRProg_loop_run bs s1 hs1_0 (Or.inl hs1_2)
          rw [hs1_2] at ih
          have hfin : supd (supd s1 0 []) 2 (if bs.all (fun x => !x) then [] else []) =
              supd (supd s 0 []) 2 (if (true :: bs).all (fun x => !x) then s 2 else []) := by
            funext i; fin_cases i <;> simp [s1, supd]
          rw [hfin] at ih
          have hw := RRun.whileCons h0 hbody ih
          exact hw.mono (by simp only [List.length_cons]; omega) (by omega)

/-- Complete 4-register `RProg 4` deciding `tannerCheckWord G C0`. -/
def tannerCheckRProg {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) : RProg 4 :=
  .seq (.copyTo 0 1)
    (checkLenRProg n
      (.seq (evalChecksAux G C0 (List.finRange m)) allFalseRProg)
      (.pushBit 0 false))

/-- **Clocked `Type 0` `BMPolyTimeFn` Tanner Codeword Verifier (`tannerCheckWord_bmPolyTimeFn`):**
For every `(c, d)`-regular bipartite graph `G` and binary linear inner code `C₀`, the codeword
membership predicate `fun w => [tannerCheckWord G C0 w]` is computable in polynomial time on a
physical clocked 3-symbol `BinaryMachine` (`BMPolyTimeFn`). -/
theorem tannerCheckWord_bmPolyTimeFn {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) :
    BMPolyTimeFn (fun w => [tannerCheckWord G C0 w]) := by
  let cT : Nat := m * (d * (n + 4) + d + 1) + 2 * m + n + 7
  let cM : Nat := 2 + m + d + 3
  apply bmPolyTimeFn_of_rprog (n := 3) (tannerCheckRProg G C0) cT 0 cM 1
  intro w
  set s0 := initRState 3 w
  have hs0_0 : s0 0 = w := rfl
  have hs0_1 : s0 1 = [] := rfl
  have hs0_2 : s0 2 = [] := rfl
  have hs0_3 : s0 3 = [] := rfl
  have hl0 : rtotalLen s0 = w.length := by
    rw [rtotalLen_eq_sum4, hs0_0, hs0_1, hs0_2, hs0_3]
    simp
  have hcopy := RRun.copyTo (src := (0 : Fin 4)) (dst := (1 : Fin 4)) (by decide) s0
  set s1 := supd s0 1 w
  have hl1 : rtotalLen s1 = 2 * w.length := by
    have := totalLen_supd s0 1 w
    change totalLen s1 + (s0 1).length = totalLen s0 + w.length at this
    rw [hs0_1, List.length_nil, Nat.add_zero] at this
    change rtotalLen s1 = rtotalLen s0 + w.length at this
    omega
  set s1clr := supd s1 0 []
  have hl1clr : rtotalLen s1clr = w.length := by
    rw [rtotalLen_eq_sum4]
    simp [s1clr, s1, supd, hs0_2, hs0_3]
  have hs1clr_1 : s1clr 1 = w := by simp [s1clr, s1, supd]
  have hs1clr_2 : s1clr 2 = [] := by simp [s1clr, s1, supd, hs0_2]
  have hs1clr_3 : s1clr 3 = [] := by simp [s1clr, s1, supd, hs0_3]
  have hs1clr_0 : s1clr 0 = [] := by simp [s1clr, supd]
  set syn := (List.finRange m).map (fun u => !(C0.mem (restrictCheck G (wordToVec n w) u)))
  have heval := evalChecksAux_run G C0 (List.finRange m) s1clr hs1clr_2 hs1clr_3
  rw [hs1clr_1, hs1clr_0, List.append_nil, List.length_finRange, hl1clr] at heval
  set s2 := supd s1clr 0 syn
  have hl2 : rtotalLen s2 = w.length + m := by
    have := totalLen_supd s1clr 0 syn
    change totalLen s2 + (s1clr 0).length = totalLen s1clr + syn.length at this
    rw [hs1clr_0, List.length_nil, Nat.add_zero] at this
    change rtotalLen s2 = rtotalLen s1clr + syn.length at this
    have hsyn_len : syn.length = m := by simp [syn]
    omega
  -- Run allFalseRProg on s2
  have hpush2 := RRun.pushBit (2 : Fin 4) true s2
  set s3 := supd s2 2 [true]
  have hs2_2 : s2 2 = [] := by simp [s2, supd, hs1clr_2]
  have hs3_eq : supd s2 2 (true :: s2 2) = s3 := by rw [hs2_2]
  rw [hs3_eq] at hpush2
  have hl3 : rtotalLen s3 = w.length + m + 1 := by
    have := totalLen_supd s2 2 [true]
    change totalLen s3 + (s2 2).length = totalLen s2 + 1 at this
    rw [hs2_2, List.length_nil, Nat.add_zero] at this
    change rtotalLen s3 = rtotalLen s2 + 1 at this
    omega
  have hloop := allFalseRProg_loop_run syn s3 (by simp [s3, s2, supd]) (Or.inr (by simp [s3, supd]))
  have hs3_2 : s3 2 = [true] := by simp [s3, supd]
  rw [hs3_2] at hloop
  set s4 := supd (supd s3 0 []) 2 (if syn.all (fun b => !b) then [true] else [])
  have hsyn_len : syn.length = m := by simp [syn]
  have hpop_final :
      RRun (.popBit 2 (.pushBit 0 false) (.pushBit 0 true) (.pushBit 0 true)) s4
        (supd (supd s4 2 []) 0 [syn.all (fun b => !b)]) 2 (rtotalLen s4 + 1) := by
    cases ha : syn.all (fun b => !b) with
    | false =>
        have hs4_2 : s4 2 = [] := by simp [s4, supd, ha]
        have hs4_0 : s4 0 = [] := by simp [s4, supd]
        have hpb := RRun.pushBit (0 : Fin 4) false s4
        rw [hs4_0] at hpb
        have hp := RRun.popBitNil (p0 := .pushBit 0 true) (p1 := .pushBit 0 true) hs4_2 hpb
        have hfin : supd (supd s4 2 []) 0 [false] = supd s4 0 [false] := by
          funext i; fin_cases i <;> simp [supd, hs4_2]
        rw [hfin]
        exact hp.mono (by omega) (by omega)
    | true =>
        have hs4_2 : s4 2 = [true] := by simp [s4, supd, ha]
        have hpb := RRun.pushBit (0 : Fin 4) true (supd s4 2 [])
        have hs4_0 : (supd s4 2 []) 0 = [] := by simp [s4, supd]
        rw [hs4_0] at hpb
        have hl4 : rtotalLen (supd s4 2 []) + 1 = rtotalLen s4 :=
          rtotalLen_supd_cons s4 2 true [] hs4_2
        have hp := RRun.popBitCons hs4_2
          (pN := .pushBit 0 false) (p0 := .pushBit 0 true) (p1 := .pushBit 0 true) hpb
        exact hp.mono (by omega) (by omega)
  have hl4_le : rtotalLen s4 ≤ w.length + 1 := by
    rw [rtotalLen_eq_sum4]
    have h4_0 : s4 0 = [] := by simp [s4, supd]
    have h4_1 : s4 1 = w := by simp [s4, s3, s2, s1clr, s1, supd]
    have h4_2 : (s4 2).length ≤ 1 := by
      have : s4 2 = if syn.all (fun b => !b) then [true] else [] := by simp [s4, supd]
      rw [this]; split_ifs <;> simp
    have h4_3 : s4 3 = [] := by simp [s4, s3, s2, s1clr, s1, supd, hs0_3]
    rw [h4_0, h4_1, h4_3]
    simp only [List.length_nil]
    omega
  have hallF := hpush2.seq (hloop.seq hpop_final)
  have hEqBranch := heval.seq hallF
  have hNeBranch := RRun.pushBit (0 : Fin 4) false s1clr
  rw [hs1clr_0, hl1clr] at hNeBranch
  set T := m * (d * (n + 4) + d + 1) + 2 * m + 4
  set M := 2 * w.length + m + d + 3
  have hbranch := checkLenRProg_run n
    (.seq (evalChecksAux G C0 (List.finRange m)) allFalseRProg)
    (.pushBit 0 false)
    s1
    (supd (supd s4 2 []) 0 [syn.all (fun b => !b)])
    (supd s1clr 0 [false])
    T M
    (hEqBranch.mono (by dsimp only [T]; omega) (by dsimp only [M]; omega))
    (hNeBranch.mono (by dsimp only [T]; omega) (by dsimp only [M]; omega))
  have hs1_0 : s1 0 = w := by simp [s1, supd, hs0_0]
  rw [hs1_0] at hbranch
  have hfull := hcopy.seq hbranch
  rcases hfull with ⟨t, mPeak, ht, hm, hruns⟩
  refine ⟨t, mPeak, _, ?_, ?_, hruns, ?_⟩
  · simp only [Nat.pow_zero, Nat.mul_one]
    dsimp only [cT, T] at ht ⊢
    omega
  · simp only [Nat.pow_one]
    dsimp only [cM, M] at hm ⊢
    rw [hs0_0, hl0, hl1] at hm
    have hmul : (2 + m + d + 3) * (w.length + 1) =
        2 * w.length + (m + d + 3) * w.length + 2 + m + d + 3 := by ring
    omega
  · unfold tannerCheckWord tannerSyndromeWord
    split_ifs with hlen
    · simp [supd, syn, hlen]
    · simp [supd, hlen]

end BMPolyTimeSyndromeVerifier

end PNP.COSS24RandDecodeAndVerifierCore
