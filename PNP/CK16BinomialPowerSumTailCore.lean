/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Binomial Power-Sum Tail Bounds, Empirical Entropy Tails, and Karamata Shifting (`CK16` §6)

This module formalizes Section 6 (and the technical lemmas supporting Sections 4.1–4.4) of Amit
Chakrabarti and Sagar Kale, *"Strong Fooling Sets for Multi-Player Communication with Applications
to Deterministic Estimation of Stream Statistics"*, *FOCS 2016*
(`https://doi.org/10.1109/FOCS.2016.14`), *ECCC TR16-111*
(`https://eccc.weizmann.ac.il/report/2016/111/`):

1. **Finite Bernoulli Product Spaces & Chernoff Bounds (`Section 1`):**
   - Exact finite product distributions `prodBernProb` and `prodDistOf`, Markov's inequality,
     generalized `Lemma 6.2` (`lem_6_2_indicator_chernoff` & `lem_6_2_binomial_chernoff`), and
     standard multiplicative lower/upper Chernoff tails (`chernoff_lower_tail`,
     `chernoff_upper_tail`).
2. **Dyadic Power-Tower Upper Tail (`Section 2`, `Theorem 6.1 / Lemma 4.4`, `[CK16-E1]`):**
   - Elementary telescoping sum `∑_{m=1}^M m^{-2} ≤ 2 - 1 / M < 2` (zero Basel-series black box).
   - Explicit `M = 0` counterexample witness (`ck16_e1_M_zero_witness`) at `k = 2, θ = 3 / 8` and
     repaired `thm_6_1_power_sum_upper_tail` handling both `M = 0` (`E_0` branch) and `M ≥ 1` with
     explicit `b(k) = 3 + e^{2k}`, `c(k) > 0`, and `t₀(q, k)`.
3. **Lower Power-Sum Tail (`Lemma 6.3 / 4.5`) & Repaired Empirical Entropy Tail (`Lemma 6.4`, `[CK16-E3]`):**
   - Proves `lem_6_3_power_sum_lower_tail`.
   - Proves the refutation witness at `q t = 32` (`ck16_e3_bug_a_refutation`: `2 < ln(4 e)`), the
     repaired weak form (`lem_6_4_weak_repaired`) at `t ≥ 40 / q` with exact `(1 / 8) log₂(n / 8)`
     bound, and the full `(1 ± δ)`-parameterized tail (`lem_6_4_entropy_tail`) preserving
     `Theorem 4.8`'s `1 / ((1 + ε) α)` exponent.
4. **Karamata's Inequality, `Lemma 6.5 / 4.3` (`[CK16-E5]`), & Bucket Convexity (`Section 4`):**
   - Zero-calculus discrete Karamata's inequality (`karamata_inequality`) via secant-slope
     monotonicity and summation by parts.
   - Counterexample witness showing `g(0) = 0` is mandatory (`ck16_lem_4_3_g0_guard_counterexample`),
     repaired `lem_6_5_convex_shift` guarding `m = r` (`ℓ = 0`), and the bucket-convexity bounds
     for `Theorem 4.9`.
-/

set_option autoImplicit false

namespace PNP.CK16BinomialPowerSumTailCore

open scoped BigOperators

/-! ## Section 1: Finite Product Distributions, Markov, and Chernoff Bounds (`Lem 6.2`) -/

/-- Bernoulli weight of a single Boolean outcome `b` under success probability `q`. -/
def bernWeight (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

/-- Exact finite product Bernoulli(`q`) probability mass function on `ι → Bool`. -/
def prodBernProb {ι : Type*} [Fintype ι] (q : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, bernWeight q (ω i)

/-- Exact `n`-fold independent product distribution `μ^⊗n` on `Fin n → Ω`. -/
def prodDistOf {n : Nat} {Ω : Type*} (μ : Ω → ℝ) (ω : Fin n → Ω) : ℝ :=
  ∏ j : Fin n, μ (ω j)

/-- Exact finite event probability `Pr_w[P] = ∑_{ω : P ω} w ω`. -/
noncomputable def probEvent {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  open Classical in ∑ ω : Ω, if P ω then w ω else 0

/-- Exact finite expectation `E_w[f] = ∑_ω w ω · f ω`. -/
def expect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

/-- Hamming weight `|{i : Fin t | x i = true}|` of a `t`-bit Boolean vector. -/
def hamming {t : Nat} (x : Fin t → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin t => x i = true).card

/-- `bernWeight q b` is nonnegative for `q ∈ [0, 1]`. -/
theorem bernWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    0 ≤ bernWeight q b := by
  cases b <;> simp [bernWeight] <;> linarith

/-- `∑ b : Bool, bernWeight q b = 1`. -/
theorem sum_bernWeight_eq_one (q : ℝ) : ∑ b : Bool, bernWeight q b = 1 := by
  simp [bernWeight]

/-- `prodBernProb q ω` is nonnegative for `q ∈ [0, 1]`. -/
theorem prodBernProb_nonneg {ι : Type*} [Fintype ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ω : ι → Bool) : 0 ≤ prodBernProb q ω :=
  Finset.prod_nonneg fun i _ => bernWeight_nonneg hq0 hq1 (ω i)

/-- `prodBernProb q` sums to `1` over all `ω : ι → Bool`. -/
theorem sum_prodBernProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) :
    ∑ ω : ι → Bool, prodBernProb q ω = 1 := by
  unfold prodBernProb
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => bernWeight q b)]
  simp [bernWeight]

/-- `prodDistOf μ` is nonnegative whenever `μ` is nonnegative. -/
theorem prodDistOf_nonneg {n : Nat} {Ω : Type*} {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (ω : Fin n → Ω) : 0 ≤ prodDistOf μ ω :=
  Finset.prod_nonneg fun j _ => hμ (ω j)

/-- `prodDistOf μ` sums to `1` whenever `∑ x, μ x = 1`. -/
theorem sum_prodDistOf_eq_one {n : Nat} {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hsum : ∑ x : Ω, μ x = 1) : ∑ ω : Fin n → Ω, prodDistOf μ ω = 1 := by
  unfold prodDistOf
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Ω) => μ x)]
  simp [hsum]

/-- Expectation of a product of coordinate functions factors under `prodDistOf μ`. -/
theorem expect_prodDistOf_prod {n : Nat} {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (g : Ω → ℝ) :
    expect (prodDistOf μ) (fun ω : Fin n → Ω => ∏ j : Fin n, g (ω j)) = (expect μ g) ^ n := by
  unfold expect prodDistOf
  have hmul : ∀ ω : Fin n → Ω,
      (∏ j : Fin n, μ (ω j)) * (∏ j : Fin n, g (ω j)) = ∏ j : Fin n, (μ (ω j) * g (ω j)) :=
    fun ω => (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Ω) => μ x * g x)]
  simp

/-- Event probability is nonnegative when weights are nonnegative. -/
theorem probEvent_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (P : Ω → Prop) : 0 ≤ probEvent w P := by
  open Classical in
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hw ω; exact le_rfl]

/-- Monotonicity of finite event probability. -/
theorem probEvent_mono {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {P Q : Ω → Prop} (hPQ : ∀ ω, P ω → Q ω) : probEvent w P ≤ probEvent w Q := by
  open Classical in
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω
  · have hQ : Q ω := hPQ ω hP
    simp [hP, hQ]
  · by_cases hQ : Q ω <;> simp [hP, hQ, hw ω]

/-- Finite union bound for two events. -/
theorem probEvent_or_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (P Q : Ω → Prop) : probEvent w (fun ω => P ω ∨ Q ω) ≤ probEvent w P + probEvent w Q := by
  open Classical in
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ, hw ω]

/-- Finite union bound over a `Finset` of indexed events. -/
theorem probEvent_exists_le_sum {Ω ι : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (I : Finset ι) (E : ι → Ω → Prop) :
    probEvent w (fun ω => ∃ i ∈ I, E i ω) ≤ ∑ i ∈ I, probEvent w (E i) := by
  open Classical in
  unfold probEvent
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hex : ∃ i ∈ I, E i ω
  · rcases hex with ⟨i₀, hi₀I, hi₀E⟩
    simp only [show ∃ i ∈ I, E i ω from ⟨i₀, hi₀I, hi₀E⟩, ↓reduceIte]
    calc
      w ω = (if E i₀ ω then w ω else 0) := by simp [hi₀E]
      _ ≤ ∑ i ∈ I, if E i ω then w ω else 0 :=
        Finset.single_le_sum (f := fun i => if E i ω then w ω else 0)
          (fun i _ => by split_ifs <;> [exact hw ω; exact le_rfl]) hi₀I
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hw ω; exact le_rfl]

/-- Complement identity `Pr[P] + Pr[¬ P] = ∑ w`. -/
theorem probEvent_add_compl {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (P : Ω → Prop) :
    probEvent w P + probEvent w (fun ω => ¬ P ω) = ∑ ω : Ω, w ω := by
  open Classical in
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hP : P ω <;> simp [hP]

/-- Probabilistic method: if `Pr[¬ P] < 1` under a probability distribution `w`, then `∃ ω, P ω`. -/
theorem exists_of_probEvent_not_lt_one {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (_hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1) {P : Ω → Prop}
    (hlt : probEvent w (fun ω => ¬ P ω) < 1) : ∃ ω : Ω, P ω := by
  by_contra hall
  push Not at hall
  have h1 : probEvent w (fun ω => ¬ P ω) = 1 := by
    unfold probEvent
    rw [Finset.sum_congr rfl (g := w) fun ω _ => by simp [hall ω], hsum]
  linarith

/-- Finite Markov inequality: for `a > 0` and nonnegative `f`, `Pr[a ≤ f] ≤ E[f] / a`. -/
theorem markov_ineq {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    probEvent w (fun ω => a ≤ f ω) ≤ expect w f / a := by
  open Classical in
  rw [le_div_iff₀ ha]
  unfold probEvent expect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : a ≤ f ω
  · simp only [h, ↓reduceIte]
    nlinarith [hw ω]
  · simp only [h, ↓reduceIte, zero_mul]
    exact mul_nonneg (hw ω) (hf ω)

/-- **`CK16 Lemma 6.2` (Generalized Indicator-Sum Chernoff Bound):**
Let `μ` be any finite probability distribution on `Ω` and `E : Ω → Prop` have `Pr_μ[E] ≤ q`.
For any `0 < q < κ` and `n : Nat`, the sum `S(ω) = ∑_{j < n} 1_{E(ω j)}` satisfies
`Pr[S ≥ κ n] ≤ exp(-κ n ln(κ / (e q)) - q n) ≤ exp(-κ n ln(κ / (e q)))`. -/
theorem lem_6_2_indicator_chernoff {Ω : Type*} [Fintype Ω] {n : Nat}
    {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : Ω, μ x = 1)
    (E : Ω → Prop) {q κ : ℝ} (hq : 0 < q) (hqκ : q < κ)
    (hE : probEvent μ E ≤ q) :
    probEvent (prodDistOf μ)
        (fun ω : Fin n → Ω =>
          open Classical in κ * (n : ℝ) ≤ ∑ j : Fin n, if E (ω j) then (1 : ℝ) else 0) ≤
      Real.exp (-κ * (n : ℝ) * Real.log (κ / (Real.exp 1 * q)) - q * (n : ℝ)) ∧
    Real.exp (-κ * (n : ℝ) * Real.log (κ / (Real.exp 1 * q)) - q * (n : ℝ)) ≤
      Real.exp (-κ * (n : ℝ) * Real.log (κ / (Real.exp 1 * q))) := by
  open Classical in
  have hκpos : 0 < κ := lt_trans hq hqκ
  let lam : ℝ := Real.log (κ / q)
  have hlam_pos : 0 < lam := Real.log_pos (by rwa [one_lt_div hq])
  -- Single-coordinate MGF bound: `E_μ[exp(lam · 1_E)] ≤ exp(κ - q)`.
  have hmgf1 : expect μ (fun x => Real.exp (lam * (if E x then (1 : ℝ) else 0))) ≤
      Real.exp (κ - q) := by
    have hsplit : expect μ (fun x => Real.exp (lam * (if E x then (1 : ℝ) else 0))) =
        1 + probEvent μ E * (Real.exp lam - 1) := by
      unfold expect probEvent
      have hterm : ∀ x : Ω,
          μ x * Real.exp (lam * (if E x then (1 : ℝ) else 0)) =
            μ x + (if E x then μ x else 0) * (Real.exp lam - 1) := by
        intro x
        by_cases hx : E x
        · simp [hx]; ring
        · simp [hx]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, hμ1, ← Finset.sum_mul]
    rw [hsplit]
    have hexp_lam : Real.exp lam = κ / q := Real.exp_log (div_pos hκpos hq)
    have hexp_ge1 : 0 ≤ Real.exp lam - 1 := by
      rw [hexp_lam, sub_nonneg, one_le_div hq]; exact le_of_lt hqκ
    have h1 : 1 + probEvent μ E * (Real.exp lam - 1) ≤ 1 + q * (κ / q - 1) := by
      rw [hexp_lam]
      have hge : 0 ≤ κ / q - 1 := by rw [← hexp_lam]; exact hexp_ge1
      have := mul_le_mul_of_nonneg_right hE hge
      linarith
    have h2 : 1 + q * (κ / q - 1) = 1 + (κ - q) := by
      field_simp [ne_of_gt hq]
    have h3 : 1 + (κ - q) ≤ Real.exp (κ - q) := by linarith [Real.add_one_le_exp (κ - q)]
    linarith
  have hmgf_nn : 0 ≤ expect μ (fun x => Real.exp (lam * (if E x then (1 : ℝ) else 0))) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ0 x) (le_of_lt (Real.exp_pos _))
  -- Apply Markov to `f(ω) = exp(lam * S(ω))` at threshold `a = exp(lam * κ * n)`.
  let f : (Fin n → Ω) → ℝ := fun ω =>
    Real.exp (lam * ∑ j : Fin n, if E (ω j) then (1 : ℝ) else 0)
  have hf_eq : ∀ ω : Fin n → Ω,
      f ω = ∏ j : Fin n, Real.exp (lam * (if E (ω j) then (1 : ℝ) else 0)) := by
    intro ω
    dsimp only [f]
    rw [Finset.mul_sum, Real.exp_sum]
  have hE_f : expect (prodDistOf μ) f ≤ Real.exp ((κ - q) * (n : ℝ)) := by
    have hEq : expect (prodDistOf μ) f =
        (expect μ (fun x => Real.exp (lam * (if E x then (1 : ℝ) else 0)))) ^ n := by
      have : expect (prodDistOf μ) f =
          expect (prodDistOf μ) (fun ω => ∏ j : Fin n, Real.exp (lam * (if E (ω j) then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun ω _ => by rw [hf_eq]
      rw [this]
      exact expect_prodDistOf_prod μ (fun x => Real.exp (lam * (if E x then (1 : ℝ) else 0)))
    rw [hEq]
    calc
      (expect μ (fun x => Real.exp (lam * (if E x then (1 : ℝ) else 0)))) ^ n
          ≤ (Real.exp (κ - q)) ^ n := pow_le_pow_left₀ hmgf_nn hmgf1 n
      _ = Real.exp ((n : ℝ) * (κ - q)) := (Real.exp_nat_mul (κ - q) n).symm
      _ = Real.exp ((κ - q) * (n : ℝ)) := by ring_nf
  have hmark := markov_ineq (prodDistOf_nonneg hμ0) (fun ω => le_of_lt (Real.exp_pos _))
    (Real.exp_pos (lam * (κ * (n : ℝ)))) (f := f)
  have hmono : probEvent (prodDistOf μ)
      (fun ω : Fin n → Ω => κ * (n : ℝ) ≤ ∑ j : Fin n, if E (ω j) then (1 : ℝ) else 0) ≤
      probEvent (prodDistOf μ) (fun ω => Real.exp (lam * (κ * (n : ℝ))) ≤ f ω) := by
    apply probEvent_mono (prodDistOf_nonneg hμ0)
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt hlam_pos))
  have hlog_eq : Real.log (κ / (Real.exp 1 * q)) = lam - 1 := by
    dsimp only [lam]
    rw [Real.log_div (ne_of_gt hκpos) (by positivity),
      Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hq), Real.log_exp,
      Real.log_div (ne_of_gt hκpos) (ne_of_gt hq)]
    ring
  have hmain : probEvent (prodDistOf μ)
      (fun ω : Fin n → Ω => κ * (n : ℝ) ≤ ∑ j : Fin n, if E (ω j) then (1 : ℝ) else 0) ≤
      Real.exp (-κ * (n : ℝ) * Real.log (κ / (Real.exp 1 * q)) - q * (n : ℝ)) := by
    calc
      probEvent (prodDistOf μ) _ ≤ expect (prodDistOf μ) f / Real.exp (lam * (κ * (n : ℝ))) :=
        hmono.trans hmark
      _ ≤ Real.exp ((κ - q) * (n : ℝ)) / Real.exp (lam * (κ * (n : ℝ))) :=
        div_le_div_of_nonneg_right hE_f (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((κ - q) * (n : ℝ) - lam * (κ * (n : ℝ))) := (Real.exp_sub _ _).symm
      _ = Real.exp (-κ * (n : ℝ) * Real.log (κ / (Real.exp 1 * q)) - q * (n : ℝ)) := by
        rw [hlog_eq]; ring_nf
  refine ⟨hmain, Real.exp_le_exp.mpr ?_⟩
  have hqn : 0 ≤ q * (n : ℝ) := by positivity
  linarith

/-- **`CK16 Lemma 6.2` (Binomial Special Case):**
For `0 ≤ q₁ ≤ q < κ` with `q₁ ≤ 1` and `Y ∼ B(t, q₁)`,
`Pr[Y ≥ κ t] ≤ exp(-κ t ln(κ / (e q)) - q t) ≤ exp(-κ t ln(κ / (e q)))`. -/
theorem lem_6_2_binomial_chernoff {t : Nat} {q₁ q κ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₁q : q₁ ≤ q) (hq : 0 < q) (hqκ : q < κ) :
    probEvent (prodBernProb q₁) (fun x : Fin t → Bool => κ * (t : ℝ) ≤ (hamming x : ℝ)) ≤
      Real.exp (-κ * (t : ℝ) * Real.log (κ / (Real.exp 1 * q)) - q * (t : ℝ)) ∧
    Real.exp (-κ * (t : ℝ) * Real.log (κ / (Real.exp 1 * q)) - q * (t : ℝ)) ≤
      Real.exp (-κ * (t : ℝ) * Real.log (κ / (Real.exp 1 * q))) := by
  have hE : probEvent (bernWeight q₁) (fun b : Bool => b = true) ≤ q := by
    have heq : probEvent (bernWeight q₁) (fun b : Bool => b = true) = q₁ := by
      open Classical in
      simp [probEvent, bernWeight]
    linarith
  have h := lem_6_2_indicator_chernoff (n := t) (bernWeight_nonneg hq₁0 hq₁1)
    (sum_bernWeight_eq_one q₁) (fun b : Bool => b = true) hq hqκ hE
  have hham : ∀ x : Fin t → Bool,
      (hamming x : ℝ) = ∑ j : Fin t, @ite ℝ (x j = true) (Classical.propDecidable _) (1 : ℝ) 0 := by
    intro x
    unfold hamming
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : x j = true <;> simp [hj]
  have hprob_eq : probEvent (prodBernProb q₁) (fun x : Fin t → Bool => κ * (t : ℝ) ≤ (hamming x : ℝ)) =
      probEvent (prodDistOf (bernWeight q₁))
        (fun ω : Fin t → Bool =>
          κ * (t : ℝ) ≤ ∑ j : Fin t, @ite ℝ (ω j = true) (Classical.propDecidable _) (1 : ℝ) 0) := by
    unfold probEvent prodBernProb prodDistOf
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [hham x]
  rw [hprob_eq]
  exact h

private lemma lower_chernoff_exponent {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let g : ℝ → ℝ := fun u => (1 - u) * Real.log (1 - u) + u - u ^ 2 / 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - u) - u) u := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hne : 1 - u ≠ 0 := ne_of_gt h1u
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
      simpa [div_eq_mul_inv] using hsub.log hne
    have hmul := hsub.mul hlog
    have hadd := hmul.add (hasDerivAt_id u)
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      have h2 := (hasDerivAt_pow 2 u).div_const 2
      convert h2 using 1
      ring
    have htot := hadd.sub hsq
    have hfun : (((fun x : ℝ => 1 - x) * fun x : ℝ => Real.log (1 - x)) + id - fun x : ℝ => x ^ 2 / 2) = g := by
      ext x; simp [g]
    rw [hfun] at htot
    convert htot using 1
    field_simp [hne]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
    · intro u hu
      exact (hderiv u ⟨hu.1, lt_of_le_of_lt hu.2 hδ1⟩).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u ⟨le_of_lt hu.1, lt_trans hu.2 hδ1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd := (hderiv u ⟨le_of_lt hu.1, lt_trans hu.2 hδ1⟩).deriv
      rw [hd]
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hln := Real.log_le_sub_one_of_pos h1u
      linarith
  have hge := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp only [g] at hge hg0
  linarith

private lemma log_one_add_ge_two_mul_div {δ : ℝ} (hδ0 : 0 ≤ δ) :
    2 * δ / (2 + δ) ≤ Real.log (1 + δ) := by
  let h : ℝ → ℝ := fun u => Real.log (1 + u) - 2 * u / (2 + u)
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt h (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have h2u : 0 < 2 + u := by linarith [Set.mem_Ici.mp hu]
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log (ne_of_gt h1u)
    have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hden : HasDerivAt (fun x : ℝ => 2 + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (2 : ℝ)
    have hq := hnum.div hden (ne_of_gt h2u)
    have htot := hlog.sub hq
    convert htot using 1
    field_simp [ne_of_gt h1u, ne_of_gt h2u]
    ring
  have hmono : MonotoneOn h (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
    · intro u hu
      exact (hderiv u hu.1).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u (le_of_lt hu.1)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u (le_of_lt hu.1)).deriv]
      have hu0 : 0 ≤ u := le_of_lt hu.1
      positivity
  have hge := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp only [h] at hge hh0
  linarith

private lemma upper_chernoff_exponent {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let g : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) - u - u ^ 2 / 3
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (Real.log (1 + u) - 2 * u / 3) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hadd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using hadd1.log (ne_of_gt h1u)
    have hmul := hadd1.mul hlog
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 3) (2 * u / 3) u := by
      have h2 := (hasDerivAt_pow 2 u).div_const 3
      convert h2 using 1
      ring
    have htot := (hmul.sub (hasDerivAt_id u)).sub hsq
    have hfun : (((fun x : ℝ => 1 + x) * fun x : ℝ => Real.log (1 + x)) - id - fun x : ℝ => x ^ 2 / 3) = g := by
      ext x; simp [g]
    rw [hfun] at htot
    convert htot using 1
    field_simp [ne_of_gt h1u]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
    · intro u hu
      exact (hderiv u ⟨hu.1, hu.2.trans hδ1⟩).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u ⟨le_of_lt hu.1, (le_of_lt hu.2).trans hδ1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 ≤ u := le_of_lt hu.1
      have hu1 : u ≤ 1 := (le_of_lt hu.2).trans hδ1
      rw [(hderiv u ⟨hu0, hu1⟩).deriv]
      have hln := log_one_add_ge_two_mul_div hu0
      have hcmp : 2 * u / 3 ≤ 2 * u / (2 + u) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      linarith
  have hge := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp only [g] at hge hg0
  linarith

/-- Standard multiplicative lower-tail Chernoff bound on `B(t, q)`:
for `0 < q ≤ 1` and `0 < δ < 1`, `Pr[Y ≤ (1 - δ) q t] ≤ exp(-δ^2 q t / 2)`. -/
theorem chernoff_lower_tail {t : Nat} {q δ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probEvent (prodBernProb q) (fun x : Fin t → Bool => (hamming x : ℝ) ≤ (1 - δ) * q * (t : ℝ)) ≤
      Real.exp (-δ ^ 2 * q * (t : ℝ) / 2) := by
  let lam : ℝ := -Real.log (1 - δ)
  have h1δ : 0 < 1 - δ := by linarith
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have hneg : Real.log (1 - δ) < 0 := Real.log_neg h1δ (by linarith)
    linarith
  have hmgf1 : expect (bernWeight q) (fun b : Bool => Real.exp (-lam * (if b then (1 : ℝ) else 0))) ≤
      Real.exp (-δ * q) := by
    have hcalc : expect (bernWeight q) (fun b : Bool => Real.exp (-lam * (if b then (1 : ℝ) else 0))) =
        1 - δ * q := by
      simp only [expect, Fintype.sum_bool, bernWeight, ↓reduceIte, Bool.false_eq_true, mul_one,
        mul_zero, Real.exp_zero]
      have hexp : Real.exp (-lam) = 1 - δ := by
        dsimp only [lam]; rw [neg_neg, Real.exp_log h1δ]
      rw [hexp]
      ring
    rw [hcalc]
    linarith [Real.add_one_le_exp (-δ * q)]
  have hmgf_nn : 0 ≤ expect (bernWeight q)
      (fun b : Bool => Real.exp (-lam * (if b then (1 : ℝ) else 0))) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (bernWeight_nonneg (le_of_lt hq0) hq1 b)
      (le_of_lt (Real.exp_pos _))
  let f : (Fin t → Bool) → ℝ := fun x => Real.exp (-lam * (hamming x : ℝ))
  have hf_eq : ∀ x : Fin t → Bool,
      f x = ∏ j : Fin t, Real.exp (-lam * (if x j then (1 : ℝ) else 0)) := by
    intro x
    dsimp only [f]
    have hham : (hamming x : ℝ) = ∑ j : Fin t, if x j then (1 : ℝ) else 0 := by
      unfold hamming; rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hham, Finset.mul_sum, Real.exp_sum]
  have hEf : expect (prodBernProb q) f ≤ Real.exp (-δ * q * (t : ℝ)) := by
    have hEq : expect (prodBernProb q) f =
        (expect (bernWeight q) (fun b : Bool => Real.exp (-lam * (if b then (1 : ℝ) else 0)))) ^ t := by
      have h1 : expect (prodBernProb q) f =
          expect (prodDistOf (bernWeight q))
            (fun x : Fin t → Bool => ∏ j : Fin t, Real.exp (-lam * (if x j then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun x _ => by rw [hf_eq]; rfl
      rw [h1]
      exact expect_prodDistOf_prod (bernWeight q) (fun b : Bool => Real.exp (-lam * (if b then (1 : ℝ) else 0)))
    rw [hEq]
    calc
      (expect (bernWeight q) _) ^ t ≤ (Real.exp (-δ * q)) ^ t := pow_le_pow_left₀ hmgf_nn hmgf1 t
      _ = Real.exp ((t : ℝ) * (-δ * q)) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-δ * q * (t : ℝ)) := by ring_nf
  have hmono : probEvent (prodBernProb q)
        (fun x : Fin t → Bool => (hamming x : ℝ) ≤ (1 - δ) * q * (t : ℝ)) ≤
      probEvent (prodBernProb q)
        (fun x : Fin t → Bool => Real.exp (-lam * ((1 - δ) * q * (t : ℝ))) ≤ f x) := by
    apply probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) hq1)
    intro x hx
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmark := markov_ineq (prodBernProb_nonneg (le_of_lt hq0) hq1)
    (fun x => le_of_lt (Real.exp_pos _)) (Real.exp_pos (-lam * ((1 - δ) * q * (t : ℝ)))) (f := f)
  have hexp_le := lower_chernoff_exponent (le_of_lt hδ0) hδ1
  calc
    probEvent (prodBernProb q) _ ≤ expect (prodBernProb q) f / Real.exp (-lam * ((1 - δ) * q * (t : ℝ))) :=
      hmono.trans hmark
    _ ≤ Real.exp (-δ * q * (t : ℝ)) / Real.exp (-lam * ((1 - δ) * q * (t : ℝ))) :=
      div_le_div_of_nonneg_right hEf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-δ * q * (t : ℝ) - -lam * ((1 - δ) * q * (t : ℝ))) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * q * (t : ℝ) / 2) := by
      apply Real.exp_le_exp.mpr
      dsimp only [lam]
      have hqt : 0 ≤ q * (t : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hexp_le hqt
      linarith

/-- Standard multiplicative upper-tail Chernoff bound on `B(t, q)`:
for `0 < q ≤ 1` and `0 < δ ≤ 1`, `Pr[Y ≥ (1 + δ) q t] ≤ exp(-δ^2 q t / 3)`. -/
theorem chernoff_upper_tail {t : Nat} {q δ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    probEvent (prodBernProb q) (fun x : Fin t → Bool => (1 + δ) * q * (t : ℝ) ≤ (hamming x : ℝ)) ≤
      Real.exp (-δ ^ 2 * q * (t : ℝ) / 3) := by
  let lam : ℝ := Real.log (1 + δ)
  have h1δ : 0 < 1 + δ := by linarith
  have hlam_pos : 0 < lam := Real.log_pos (by linarith)
  have hmgf1 : expect (bernWeight q) (fun b : Bool => Real.exp (lam * (if b then (1 : ℝ) else 0))) ≤
      Real.exp (δ * q) := by
    have hcalc : expect (bernWeight q) (fun b : Bool => Real.exp (lam * (if b then (1 : ℝ) else 0))) =
        1 + δ * q := by
      simp only [expect, Fintype.sum_bool, bernWeight, ↓reduceIte, Bool.false_eq_true, mul_one,
        mul_zero, Real.exp_zero]
      have hexp : Real.exp lam = 1 + δ := Real.exp_log h1δ
      rw [hexp]
      ring
    rw [hcalc]
    linarith [Real.add_one_le_exp (δ * q)]
  have hmgf_nn : 0 ≤ expect (bernWeight q)
      (fun b : Bool => Real.exp (lam * (if b then (1 : ℝ) else 0))) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (bernWeight_nonneg (le_of_lt hq0) hq1 b)
      (le_of_lt (Real.exp_pos _))
  let f : (Fin t → Bool) → ℝ := fun x => Real.exp (lam * (hamming x : ℝ))
  have hf_eq : ∀ x : Fin t → Bool,
      f x = ∏ j : Fin t, Real.exp (lam * (if x j then (1 : ℝ) else 0)) := by
    intro x
    dsimp only [f]
    have hham : (hamming x : ℝ) = ∑ j : Fin t, if x j then (1 : ℝ) else 0 := by
      unfold hamming; rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hham, Finset.mul_sum, Real.exp_sum]
  have hEf : expect (prodBernProb q) f ≤ Real.exp (δ * q * (t : ℝ)) := by
    have hEq : expect (prodBernProb q) f =
        (expect (bernWeight q) (fun b : Bool => Real.exp (lam * (if b then (1 : ℝ) else 0)))) ^ t := by
      have h1 : expect (prodBernProb q) f =
          expect (prodDistOf (bernWeight q))
            (fun x : Fin t → Bool => ∏ j : Fin t, Real.exp (lam * (if x j then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun x _ => by rw [hf_eq]; rfl
      rw [h1]
      exact expect_prodDistOf_prod (bernWeight q) (fun b : Bool => Real.exp (lam * (if b then (1 : ℝ) else 0)))
    rw [hEq]
    calc
      (expect (bernWeight q) _) ^ t ≤ (Real.exp (δ * q)) ^ t := pow_le_pow_left₀ hmgf_nn hmgf1 t
      _ = Real.exp ((t : ℝ) * (δ * q)) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (δ * q * (t : ℝ)) := by ring_nf
  have hmono : probEvent (prodBernProb q)
        (fun x : Fin t → Bool => (1 + δ) * q * (t : ℝ) ≤ (hamming x : ℝ)) ≤
      probEvent (prodBernProb q)
        (fun x : Fin t → Bool => Real.exp (lam * ((1 + δ) * q * (t : ℝ))) ≤ f x) := by
    apply probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) hq1)
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (le_of_lt hlam_pos))
  have hmark := markov_ineq (prodBernProb_nonneg (le_of_lt hq0) hq1)
    (fun x => le_of_lt (Real.exp_pos _)) (Real.exp_pos (lam * ((1 + δ) * q * (t : ℝ)))) (f := f)
  have hexp_le := upper_chernoff_exponent (le_of_lt hδ0) hδ1
  calc
    probEvent (prodBernProb q) _ ≤ expect (prodBernProb q) f / Real.exp (lam * ((1 + δ) * q * (t : ℝ))) :=
      hmono.trans hmark
    _ ≤ Real.exp (δ * q * (t : ℝ)) / Real.exp (lam * ((1 + δ) * q * (t : ℝ))) :=
      div_le_div_of_nonneg_right hEf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (δ * q * (t : ℝ) - lam * ((1 + δ) * q * (t : ℝ))) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * q * (t : ℝ) / 3) := by
      apply Real.exp_le_exp.mpr
      dsimp only [lam]
      have hqt : 0 ≤ q * (t : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hexp_le hqt
      linarith

/-- Upper-tail Chernoff bound for the total sum `∑_{j : Fin n} Y_j` of `n` independent `B(t, q)`
random variables: `Pr[∑ Y_j > (1 + δ) q t n] ≤ exp(-δ^2 q t n / 3)`. -/
theorem chernoff_total_sum_upper_tail {n t : Nat} {q δ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          (1 + δ) * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)) ≤
      Real.exp (-δ ^ 2 * q * (t : ℝ) * (n : ℝ) / 3) := by
  let e : (Fin n → Fin t → Bool) ≃ (Fin (n * t) → Bool) :=
    (Equiv.curry (Fin n) (Fin t) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  have hwt : ∀ ω : Fin n → Fin t → Bool, prodDistOf (prodBernProb q) ω = prodBernProb q (e ω) := by
    intro ω
    unfold prodDistOf prodBernProb
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv finProdFinEquiv
      (fun p : Fin n × Fin t => bernWeight q (ω p.1 p.2))
      (fun i : Fin (n * t) => bernWeight q (e ω i))
      (fun p => by simp [e, Equiv.arrowCongr, Function.uncurry])
  have hsum_ham : ∀ ω : Fin n → Fin t → Bool,
      (∑ j : Fin n, hamming (ω j)) = hamming (e ω) := by
    intro ω
    unfold hamming
    have h1 : ∑ j : Fin n, (Finset.univ.filter fun i : Fin t => ω j i = true).card =
        (Finset.univ.filter fun p : Fin n × Fin t => ω p.1 p.2 = true).card := by
      simp_rw [Finset.card_filter]
      exact (Fintype.sum_prod_type (fun p : Fin n × Fin t => if ω p.1 p.2 = true then 1 else 0)).symm
    rw [h1]
    refine Finset.card_bij (fun p _ => finProdFinEquiv p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e, Equiv.arrowCongr, Function.uncurry] using hp
    · intro p₁ _ p₂ _ h
      exact finProdFinEquiv.injective h
    · intro idx hidx
      refine ⟨finProdFinEquiv.symm idx, ?_, finProdFinEquiv.apply_symm_apply idx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      simpa [e, Equiv.arrowCongr, Function.uncurry] using hidx
  have hprob_eq : probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          (1 + δ) * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)) ≤
      probEvent (prodBernProb q)
        (fun x : Fin (n * t) → Bool => (1 + δ) * q * ((n * t : Nat) : ℝ) ≤ (hamming x : ℝ)) := by
    open Classical in
    unfold probEvent
    dsimp only
    have hreidx :
        (∑ ω : Fin n → Fin t → Bool,
          if (1 + δ) * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)
          then prodDistOf (prodBernProb q) ω else 0) =
        ∑ x : Fin (n * t) → Bool,
          if (1 + δ) * q * (t : ℝ) * (n : ℝ) < (hamming x : ℝ)
          then prodBernProb q x else 0 := by
      refine Fintype.sum_equiv e _ _ fun ω => ?_
      have hcast : ∑ j : Fin n, (hamming (ω j) : ℝ) = (hamming (e ω) : ℝ) := by
        rw [← Nat.cast_sum, hsum_ham]
      rw [hcast, hwt]
    rw [hreidx]
    apply Finset.sum_le_sum
    intro x _
    have hcast : (1 + δ) * q * ((n * t : Nat) : ℝ) = (1 + δ) * q * (t : ℝ) * (n : ℝ) := by
      push_cast; ring
    rw [hcast]
    by_cases hlt : (1 + δ) * q * (t : ℝ) * (n : ℝ) < (hamming x : ℝ)
    · have hle : (1 + δ) * q * (t : ℝ) * (n : ℝ) ≤ (hamming x : ℝ) := le_of_lt hlt
      simp [hlt, hle]
    · split_ifs
      · exact prodBernProb_nonneg (le_of_lt hq0) hq1 x
      · exact le_rfl
  have hch := chernoff_upper_tail (t := n * t) hq0 hq1 hδ0 hδ1
  have hcast_exp : -δ ^ 2 * q * ((n * t : Nat) : ℝ) / 3 = -δ ^ 2 * q * (t : ℝ) * (n : ℝ) / 3 := by
    push_cast; ring
  rw [hcast_exp] at hch
  exact hprob_eq.trans hch

/-! ## Section 2: `Theorem 6.1 / Lemma 4.4` Dyadic Power-Tower Upper Tail (`[CK16-E1]`) -/

/-- `k`-th frequency moment `F_k(f) = ∑_{i : f_i ≠ 0} f_i^k` (so `F_0` counts nonzero coordinates
and `F_k = ∑ f_i^k` for all `k > 0`). -/
noncomputable def freqMoment {n : Nat} (k : ℝ) (f : Fin n → Nat) : ℝ :=
  ∑ i : Fin n, if f i = 0 then 0 else (f i : ℝ) ^ k

/-- `k`-th power sum `Z(ω) = ∑_{j=1}^n Y_j^k` of `n` independent `B(t, q)` counts `Y_j = |ω j|`. -/
noncomputable def binPowerSum {n t : Nat} (k : ℝ) (ω : Fin n → Fin t → Bool) : ℝ :=
  freqMoment k fun j => hamming (ω j)

/-- Elementary telescoping bound `∑_{m=1}^M m^{-2} ≤ 2 - 1 / M` for `1 ≤ M` (`[CK16-E1]`,
eliminating any analytic Basel-series dependency). -/
theorem sum_inv_sq_le_two_sub_inv (M : Nat) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp; norm_num
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.sum_insert hnotmem]
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((m + 1 : Nat) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : Nat) : ℝ) := by
          rw [div_sub_div _ _ (ne_of_gt hmpos) (ne_of_gt hm1pos), one_mul, mul_one]
          have hsub : ((m + 1 : Nat) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
          rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        linarith

/-- Elementary bound `∑_{m=1}^M m^{-2} ≤ 2` for ALL `M : Nat`. -/
theorem sum_inv_sq_le_two (M : Nat) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have h := sum_inv_sq_le_two_sub_inv M (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Elementary inequality `x · ln(e / x) ≤ 1` for all `x > 0`. -/
theorem mul_log_exp_div_le_one {x : ℝ} (hx : 0 < x) :
    x * Real.log (Real.exp 1 / x) ≤ 1 := by
  rw [Real.log_div (Real.exp_ne_zero 1) (ne_of_gt hx), Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hx)
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hx)
  nlinarith

/-- **`[CK16-E1]` Explicit `M = 0` Witness (`k = 2, θ = 3 / 8`):**
For `k = 2` and `q = 3 / (8 e^2) ∈ (2^{-2} / e^2, 1 / (2 e^2))`, `θ = e^2 q = 3 / 8` already lies
in `(2^{-k}, 1 / 2)`, making `θ^k = 9 / 64 < 1 / 4 = 2^{-k}` so `M = 0` (witnessing why
`Theorem 6.1` must branch on `M = 0` or guard `q ≤ 2^{-k} / e^2`). -/
theorem ck16_e1_M_zero_witness :
    let k : ℝ := 2
    let q : ℝ := 3 / (8 * Real.exp 1 ^ 2)
    let θ : ℝ := Real.exp 1 ^ 2 * q
    0 < q ∧ q < 1 / (2 * Real.exp 1 ^ 2) ∧
    (2 : ℝ) ^ (-k) < θ ∧ θ < 1 / 2 ∧ θ ^ k < (2 : ℝ) ^ (-k) := by
  intro k q θ
  have hepos : (0 : ℝ) < Real.exp 1 ^ 2 := by positivity
  have hθ : θ = 3 / 8 := by dsimp only [θ, q]; field_simp [ne_of_gt hepos]
  have h2k : (2 : ℝ) ^ (-k) = 1 / 4 := by dsimp only [k]; norm_num
  refine ⟨by positivity, ?_, by rw [hθ, h2k]; norm_num, by rw [hθ]; norm_num, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [hθ, h2k]
    dsimp only [k]
    norm_num

private lemma exists_dyadic_tower_params {k q : ℝ} (hk : 1 < k)
    (hq0 : 0 < q) (hqhi : q < 1 / (2 * Real.exp 1 ^ 2)) :
    ∃ (M : Nat) (θ : ℝ),
      (2 : ℝ) ^ (-k) < θ ∧ θ ≤ 1 / 2 ∧
      θ ^ (k ^ M) = Real.exp 1 ^ 2 * q ∧
      (1 ≤ M → (M : ℝ) ≤ (Real.log 2 / Real.log k) * Real.logb 2 (Real.logb 2 (1 / q))) := by
  set a : ℝ := Real.exp 1 ^ 2 * q
  have ha0 : 0 < a := by positivity
  have hahi : a < 1 / 2 := by
    have hepos : (0 : ℝ) < Real.exp 1 ^ 2 := by positivity
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1 ^ 2)).mp hqhi
    dsimp only [a]
    linarith
  by_cases ha_gt : (2 : ℝ) ^ (-k) < a
  · refine ⟨0, a, ha_gt, le_of_lt hahi, by simp, fun h => by omega⟩
  · push Not at ha_gt
    -- Here `0 < a ≤ 2 ^ (-k)`, so `-Real.log a ≥ k * Real.log 2 > 0`.
    set L : ℝ := -Real.log a
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_ge : k * Real.log 2 ≤ L := by
      have hln := Real.log_le_log ha0 ha_gt
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hln
      dsimp only [L]; linarith
    have hL_pos : 0 < L := by nlinarith
    -- Since `k > 1`, `k^m → ∞`, so there exists `m : Nat` with `L / k^m < k * log 2`.
    have hex : ∃ m : Nat, L < k * Real.log 2 * k ^ m := by
      have hgrow : ∃ m : Nat, L / (k * Real.log 2) < k ^ m := by
        obtain ⟨m, hm⟩ := exists_nat_gt (L / (k * Real.log 2) / (k - 1))
        refine ⟨m, ?_⟩
        have hbern : 1 + (m : ℝ) * (k - 1) ≤ k ^ m := by
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ k - 1 by linarith) m
          simpa using this
        have hkm : 0 < k - 1 := by linarith
        have h1 : L / (k * Real.log 2) < (m : ℝ) * (k - 1) := (div_lt_iff₀ hkm).mp hm
        linarith
      rcases hgrow with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hpos : 0 < k * Real.log 2 := by positivity
      have := (div_lt_iff₀ hpos).mp hm
      linarith
    let M : Nat := Nat.find hex
    have hM_spec : L < k * Real.log 2 * k ^ M := Nat.find_spec hex
    have hM_pos : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      rw [hM0, pow_zero, mul_one] at hM_spec
      linarith
    have hM_prev : k * Real.log 2 * k ^ (M - 1) ≤ L := by
      have hlt : M - 1 < M := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      exact hnot
    let v : ℝ := L / k ^ M
    have hkM_pos : 0 < k ^ M := by positivity
    have hv_lt : v < k * Real.log 2 := (div_lt_iff₀ hkM_pos).mpr hM_spec
    have hv_ge : Real.log 2 ≤ v := by
      have hsplit : k ^ M = k * k ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
      rw [le_div_iff₀ hkM_pos, hsplit]
      linarith
    let θ : ℝ := Real.exp (-v)
    have hθ_gt : (2 : ℝ) ^ (-k) < θ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_lt_exp.mpr
      linarith
    have hθ_le : θ ≤ 1 / 2 := by
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [h12]
      exact Real.exp_le_exp.mpr (by linarith)
    have hθ_pow : θ ^ (k ^ M) = a := by
      dsimp only [θ, v]
      rw [← Real.exp_mul]
      have hcancel : -(L / k ^ M) * k ^ M = Real.log a := by
        field_simp [ne_of_gt hkM_pos]
        dsimp only [L]; ring
      rw [hcancel, Real.exp_log ha0]
    refine ⟨M, θ, hθ_gt, hθ_le, hθ_pow, fun _ => ?_⟩
    -- Prove `M ≤ (ln 2 / ln k) * log₂(log₂(1 / q))` from `k^M ≤ L / log 2 < log₂(1 / q)`.
    have hM_kpow : k ^ M ≤ Real.logb 2 (1 / q) := by
      have h1 : k ^ M * Real.log 2 ≤ L := by
        have h := (le_div_iff₀ hkM_pos).mp hv_ge
        linarith
      have hL_lt : L < Real.log (1 / q) := by
        dsimp only [L, a]
        rw [Real.log_mul (by positivity) (ne_of_gt hq0), Real.log_pow, Real.log_exp,
          Real.log_div one_ne_zero (ne_of_gt hq0), Real.log_one, zero_sub]
        push_cast
        linarith
      have h2 : k ^ M ≤ L / Real.log 2 := (le_div_iff₀ hlog2).mpr h1
      have h3 : L / Real.log 2 ≤ Real.log (1 / q) / Real.log 2 :=
        div_le_div_of_nonneg_right (le_of_lt hL_lt) (le_of_lt hlog2)
      simpa [Real.logb] using h2.trans h3
    have hlogk_pos : 0 < Real.log k := Real.log_pos hk
    have hln := Real.log_le_log hkM_pos hM_kpow
    rw [Real.log_pow] at hln
    have hdiv : (M : ℝ) ≤ Real.log (Real.logb 2 (1 / q)) / Real.log k :=
      (le_div_iff₀ hlogk_pos).mpr (by linarith)
    have hlogb_eq : Real.log (Real.logb 2 (1 / q)) =
        Real.log 2 * Real.logb 2 (Real.logb 2 (1 / q)) := by
      conv_rhs => rw [Real.logb]
      rw [mul_div_cancel₀ _ (ne_of_gt hlog2)]
    rw [hlogb_eq] at hdiv
    have hmul_eq : Real.log 2 * Real.logb 2 (Real.logb 2 (1 / q)) / Real.log k =
        Real.log 2 / Real.log k * Real.logb 2 (Real.logb 2 (1 / q)) := by ring
    linarith

-- Deterministic bucketing lemma for `thm_6_1_power_sum_upper_tail`.
private lemma thm_6_1_det_bucket_bound {n t M : Nat} {k q θ : ℝ}
    (hk : 1 < k) (hq0 : 0 < q) (htpos : (0 : ℝ) < (t : ℝ))
    (hθ_pos : 0 < θ) (hθ_pow : θ ^ (k ^ M) = Real.exp 1 ^ 2 * q)
    (ω : Fin n → Fin t → Bool)
    (hE0 : (open Classical in ∑ j : Fin n, if θ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) ≤
      q ^ k * (n : ℝ))
    (hEm : ∀ m ∈ Finset.Icc 1 M,
      (open Classical in ∑ j : Fin n, if θ ^ (k ^ m) * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) ≤
        (1 / (m : ℝ) ^ 2) * q ^ k * (θ ^ (k ^ m))⁻¹ * (n : ℝ)) :
    binPowerSum k ω ≤ (3 + Real.exp (2 * k)) * q ^ k * (t : ℝ) ^ k * (n : ℝ) := by
  open Classical in
  have hterm_bound : ∀ j : Fin n,
      (if hamming (ω j) = 0 then (0 : ℝ) else (hamming (ω j) : ℝ) ^ k) ≤
        (if θ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (t : ℝ) ^ k else 0) +
        (∑ m ∈ Finset.Icc 1 M,
          if θ ^ (k ^ m) * (t : ℝ) ≤ (hamming (ω j) : ℝ) ∧
             (hamming (ω j) : ℝ) < θ ^ (k ^ (m - 1)) * (t : ℝ)
          then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0) +
        (Real.exp 1 ^ 2 * q * (t : ℝ)) ^ k := by
    intro j
    let y : ℝ := (hamming (ω j) : ℝ)
    have hy_nn : 0 ≤ y := Nat.cast_nonneg _
    have hy_le_t : y ≤ (t : ℝ) := by
      have h : hamming (ω j) ≤ t := by
        simpa [hamming] using Finset.card_filter_le (Finset.univ : Finset (Fin t)) _
      exact Nat.cast_le.mpr h
    have hterm_le_yk : (if hamming (ω j) = 0 then (0 : ℝ) else y ^ k) ≤ y ^ k := by
      split_ifs
      · exact Real.rpow_nonneg hy_nn k
      · exact le_rfl
    have hmid_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 M,
        if θ ^ (k ^ m) * (t : ℝ) ≤ y ∧ y < θ ^ (k ^ (m - 1)) * (t : ℝ)
        then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0 :=
      Finset.sum_nonneg fun m _ => by split_ifs <;> [exact Real.rpow_nonneg (by positivity) k; exact le_rfl]
    have hhigh_nn : 0 ≤ if θ * (t : ℝ) ≤ y then (t : ℝ) ^ k else 0 := by
      split_ifs <;> [positivity; exact le_rfl]
    have hlow_nn : 0 ≤ (Real.exp 1 ^ 2 * q * (t : ℝ)) ^ k := Real.rpow_nonneg (by positivity) k
    by_cases hhi : θ * (t : ℝ) ≤ y
    · have hyk : y ^ k ≤ (t : ℝ) ^ k := Real.rpow_le_rpow hy_nn hy_le_t (by linarith)
      have hite : (if θ * (t : ℝ) ≤ y then (t : ℝ) ^ k else 0) = (t : ℝ) ^ k := by simp [hhi]
      change (if hamming (ω j) = 0 then (0 : ℝ) else y ^ k) ≤ _
      linarith
    · push Not at hhi
      by_cases hlo : y < Real.exp 1 ^ 2 * q * (t : ℝ)
      · have hyk : y ^ k ≤ (Real.exp 1 ^ 2 * q * (t : ℝ)) ^ k :=
          Real.rpow_le_rpow hy_nn (le_of_lt hlo) (by linarith)
        change (if hamming (ω j) = 0 then (0 : ℝ) else y ^ k) ≤ _
        linarith
      · push Not at hlo
        have hexm : ∃ m : Nat, θ ^ (k ^ m) * (t : ℝ) ≤ y := ⟨M, by rwa [hθ_pow]⟩
        let m₀ : Nat := Nat.find hexm
        have hm₀_spec : θ ^ (k ^ m₀) * (t : ℝ) ≤ y := Nat.find_spec hexm
        have hm₀_le : m₀ ≤ M := Nat.find_min' hexm (by rwa [hθ_pow])
        have hm₀_pos : 1 ≤ m₀ := by
          by_contra h0
          have hm0 : m₀ = 0 := by omega
          rw [hm0, pow_zero, Real.rpow_one] at hm₀_spec
          linarith
        have hm₀_prev : y < θ ^ (k ^ (m₀ - 1)) * (t : ℝ) := by
          have hnot := Nat.find_min hexm (show m₀ - 1 < m₀ by omega)
          push Not at hnot
          exact hnot
        have hm₀_mem : m₀ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm₀_pos, hm₀_le⟩
        have hyk : y ^ k ≤ (θ ^ (k ^ (m₀ - 1)) * (t : ℝ)) ^ k :=
          Real.rpow_le_rpow hy_nn (le_of_lt hm₀_prev) (by linarith)
        have hsingle : (θ ^ (k ^ (m₀ - 1)) * (t : ℝ)) ^ k ≤
            ∑ m ∈ Finset.Icc 1 M,
              if θ ^ (k ^ m) * (t : ℝ) ≤ y ∧ y < θ ^ (k ^ (m - 1)) * (t : ℝ)
              then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0 := by
          have hval : (if θ ^ (k ^ m₀) * (t : ℝ) ≤ y ∧ y < θ ^ (k ^ (m₀ - 1)) * (t : ℝ)
              then (θ ^ (k ^ (m₀ - 1)) * (t : ℝ)) ^ k else 0) =
              (θ ^ (k ^ (m₀ - 1)) * (t : ℝ)) ^ k := by
            simp [hm₀_spec, hm₀_prev]
          rw [← hval]
          exact Finset.single_le_sum
            (f := fun m => if θ ^ (k ^ m) * (t : ℝ) ≤ y ∧ y < θ ^ (k ^ (m - 1)) * (t : ℝ)
              then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0)
            (fun m _ => by split_ifs <;> [exact Real.rpow_nonneg (by positivity) k; exact le_rfl])
            hm₀_mem
        change (if hamming (ω j) = 0 then (0 : ℝ) else y ^ k) ≤ _
        linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_bound j
  simp only [Finset.sum_add_distrib] at hsum
  have hpart1 : (∑ j : Fin n, if θ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (t : ℝ) ^ k else 0) ≤
      q ^ k * (t : ℝ) ^ k * (n : ℝ) := by
    have heq : (∑ j : Fin n, if θ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (t : ℝ) ^ k else 0) =
        (∑ j : Fin n, if θ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) * (t : ℝ) ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [heq]
    have := mul_le_mul_of_nonneg_right hE0 (Real.rpow_nonneg (le_of_lt htpos) k)
    linarith
  have hpart2 : (∑ j : Fin n, ∑ m ∈ Finset.Icc 1 M,
        if θ ^ (k ^ m) * (t : ℝ) ≤ (hamming (ω j) : ℝ) ∧
           (hamming (ω j) : ℝ) < θ ^ (k ^ (m - 1)) * (t : ℝ)
        then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0) ≤
      2 * q ^ k * (t : ℝ) ^ k * (n : ℝ) := by
    rw [Finset.sum_comm]
    have hm_bound : ∀ m ∈ Finset.Icc 1 M,
        (∑ j : Fin n,
          if θ ^ (k ^ m) * (t : ℝ) ≤ (hamming (ω j) : ℝ) ∧
             (hamming (ω j) : ℝ) < θ ^ (k ^ (m - 1)) * (t : ℝ)
          then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0) ≤
        (1 / (m : ℝ) ^ 2) * (q ^ k * (t : ℝ) ^ k * (n : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpow_eq : (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k = θ ^ (k ^ m) * (t : ℝ) ^ k := by
        rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hθ_pos _)) (le_of_lt htpos),
          ← Real.rpow_mul (le_of_lt hθ_pos)]
        congr 2
        have hkm : k ^ (m - 1) * k = k ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        exact hkm
      have hdrop : (∑ j : Fin n,
          if θ ^ (k ^ m) * (t : ℝ) ≤ (hamming (ω j) : ℝ) ∧
             (hamming (ω j) : ℝ) < θ ^ (k ^ (m - 1)) * (t : ℝ)
          then (θ ^ (k ^ (m - 1)) * (t : ℝ)) ^ k else 0) ≤
          (∑ j : Fin n, if θ ^ (k ^ m) * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) *
            (θ ^ (k ^ m) * (t : ℝ) ^ k) := by
        rw [hpow_eq, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h1 h2
        · simp
        · exact absurd h1.1 h2
        · simp; positivity
        · simp
      have hmul := mul_le_mul_of_nonneg_right (hEm m hm) (by positivity : 0 ≤ θ ^ (k ^ m) * (t : ℝ) ^ k)
      have hcancel : (1 / (m : ℝ) ^ 2) * q ^ k * (θ ^ (k ^ m))⁻¹ * (n : ℝ) *
          (θ ^ (k ^ m) * (t : ℝ) ^ k) =
          (1 / (m : ℝ) ^ 2) * (q ^ k * (t : ℝ) ^ k * (n : ℝ)) := by
        have hne : θ ^ (k ^ m) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hθ_pos _)
        field_simp [hne]
      linarith
    calc
      ∑ m ∈ Finset.Icc 1 M, _ ≤ ∑ m ∈ Finset.Icc 1 M,
          (1 / (m : ℝ) ^ 2) * (q ^ k * (t : ℝ) ^ k * (n : ℝ)) := Finset.sum_le_sum hm_bound
      _ = (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) * (q ^ k * (t : ℝ) ^ k * (n : ℝ)) := by
        rw [← Finset.sum_mul]
      _ ≤ 2 * (q ^ k * (t : ℝ) ^ k * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_le_two M) (by positivity)
      _ = 2 * q ^ k * (t : ℝ) ^ k * (n : ℝ) := by ring
  have hpart3 : (∑ _j : Fin n, (Real.exp 1 ^ 2 * q * (t : ℝ)) ^ k) =
      Real.exp (2 * k) * q ^ k * (t : ℝ) ^ k * (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.mul_rpow (by positivity) (le_of_lt htpos),
      Real.mul_rpow (by positivity) (le_of_lt hq0)]
    have he2k : (Real.exp 1 ^ 2) ^ k = Real.exp (2 * k) := by
      rw [show Real.exp 1 ^ 2 = Real.exp 2 by rw [← Real.exp_nat_mul]; norm_num,
        ← Real.exp_mul]
    rw [he2k]
    ring
  change binPowerSum k ω ≤ _
  dsimp only [binPowerSum, freqMoment]
  have hcomb : (3 + Real.exp (2 * k)) * q ^ k * (t : ℝ) ^ k * (n : ℝ) =
      q ^ k * (t : ℝ) ^ k * (n : ℝ) + 2 * q ^ k * (t : ℝ) ^ k * (n : ℝ) +
        Real.exp (2 * k) * q ^ k * (t : ℝ) ^ k * (n : ℝ) := by ring
  linarith

-- Shared Chernoff tail lemma for each bucket exceedance event `E_0` or `E_m` in `thm_6_1`.
private lemma thm_6_1_bucket_event_tail {n t : Nat} {q κ x : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx_pos : 0 < x)
    (hE_le : probEvent (prodBernProb q) (fun v : Fin t → Bool => κ * (t : ℝ) ≤ (hamming v : ℝ)) ≤
      Real.exp (-κ * (t : ℝ)))
    (hlt_x : Real.exp (-κ * (t : ℝ)) < x) :
    probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          open Classical in x * (n : ℝ) <
            ∑ j : Fin n, if κ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-x * κ * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
  have h62 := lem_6_2_indicator_chernoff (n := n) (prodBernProb_nonneg (le_of_lt hq0) hq1)
    (sum_prodBernProb_eq_one q) (fun v : Fin t → Bool => κ * (t : ℝ) ≤ (hamming v : ℝ))
    (Real.exp_pos _) hlt_x hE_le
  have hmono : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in x * (n : ℝ) <
          ∑ j : Fin n, if κ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) ≤
      probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in x * (n : ℝ) ≤
          ∑ j : Fin n, if κ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) :=
    probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) hq1)) fun _ h => le_of_lt h
  have hle := (hmono.trans h62.1).trans h62.2
  have hsimp_exp : -x * (n : ℝ) * Real.log (x / (Real.exp 1 * Real.exp (-κ * (t : ℝ)))) ≤
      -x * κ * (t : ℝ) * (n : ℝ) + (n : ℝ) := by
    have hlog_eq : Real.log (x / (Real.exp 1 * Real.exp (-κ * (t : ℝ)))) =
        κ * (t : ℝ) - Real.log (Real.exp 1 / x) := by
      rw [Real.log_div (ne_of_gt hx_pos) (by positivity),
        Real.log_mul (Real.exp_ne_zero 1) (Real.exp_ne_zero _),
        Real.log_exp, Real.log_exp, Real.log_div (Real.exp_ne_zero 1) (ne_of_gt hx_pos),
        Real.log_exp]
      ring
    rw [hlog_eq]
    have hx1 := mul_log_exp_div_le_one hx_pos
    have hmul := mul_le_mul_of_nonneg_right hx1 (Nat.cast_nonneg (α := ℝ) n)
    have hrew : -x * (n : ℝ) * (κ * (t : ℝ) - Real.log (Real.exp 1 / x)) =
        -x * κ * (t : ℝ) * (n : ℝ) + (x * Real.log (Real.exp 1 / x)) * (n : ℝ) := by ring
    linarith
  exact hle.trans (Real.exp_le_exp.mpr hsimp_exp)

/-- **`CK16 Theorem 6.1 / Lemma 4.4` (Dyadic Power-Tower Upper Tail for `∑ Y_j^k`, Repaired `[CK16-E1]`):**
For every `k > 1`, with explicit `b = 3 + e^{2k}` and `c = (1/2) min((ln k / ln 2)^2, 2^{-k}) > 0`,
for every `q ∈ (0, 1 / (2 e^2))` there exists an explicit threshold `t₀` such that for all `n ≥ 1`
and `t ≥ t₀`:
`Pr[∑_{j=1}^n Y_j^k > b q^k t^k n] ≤ exp(-c q^k t n / (log₂ log₂(1 / q))^2)`.
Handles BOTH `M = 0` (`E_0` directly) and `M ≥ 1` (full dyadic power-tower partition) with zero
division-by-zero and elementary telescoping `∑_{m=1}^M m^{-2} ≤ 2`. -/
theorem thm_6_1_power_sum_upper_tail (k : ℝ) (hk : 1 < k) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
      ∀ q : ℝ, 0 < q → q < 1 / (2 * Real.exp 1 ^ 2) →
        ∃ t₀ : Nat, ∀ (n t : Nat), 1 ≤ n → t₀ ≤ t →
          probEvent (prodDistOf (prodBernProb q))
              (fun ω : Fin n → Fin t → Bool =>
                b * q ^ k * (t : ℝ) ^ k * (n : ℝ) < binPowerSum k ω) ≤
            Real.exp (-c * q ^ k * (t : ℝ) * (n : ℝ) /
              (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log k := Real.log_pos hk
  let b : ℝ := 3 + Real.exp (2 * k)
  let c : ℝ := (1 / 2) * min ((Real.log k / Real.log 2) ^ 2) ((2 : ℝ) ^ (-k))
  have hb_pos : 0 < b := by positivity
  have hc_pos : 0 < c := by
    dsimp only [c]
    apply mul_pos (by norm_num)
    exact lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) (-k))
  refine ⟨b, c, hb_pos, hc_pos, fun q hq0 hqhi => ?_⟩
  have hq1 : q ≤ 1 := by
    have he2 : (1 : ℝ) < 2 * Real.exp 1 ^ 2 := by
      have he : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      nlinarith
    have hlt1 : 1 / (2 * Real.exp 1 ^ 2) < 1 := (div_lt_one (by positivity)).mpr he2
    linarith
  have hL_gt1 : 1 < Real.logb 2 (Real.logb 2 (1 / q)) := by
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4lt : (4 : ℝ) < 1 / q := by
      have h1 : (4 : ℝ) < 2 * Real.exp 1 ^ 2 := by nlinarith
      have h2 : 2 * Real.exp 1 ^ 2 < 1 / q := by
        rw [lt_div_iff₀ hq0]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1 ^ 2)).mp hqhi
        linarith
      linarith
    have hlog1 : (2 : ℝ) < Real.logb 2 (1 / q) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h22]; exact h4lt
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith)]
    simpa using hlog1
  obtain ⟨M, θ, hθ_gt, hθ_le, hθ_pow, hM_ub⟩ := exists_dyadic_tower_params hk hq0 hqhi
  have hθ_pos : 0 < θ := lt_trans (Real.rpow_pos_of_pos (by norm_num) (-k)) hθ_gt
  have hθ_lt1 : θ < 1 := by linarith
  let γmin : ℝ := if M = 0 then (2 : ℝ) ^ (-k) else min (1 / (M : ℝ) ^ 2) ((2 : ℝ) ^ (-k))
  have hγmin_pos : 0 < γmin := by
    dsimp only [γmin]
    split_ifs with hM0
    · exact Real.rpow_pos_of_pos (by norm_num) (-k)
    · have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      exact lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) (-k))
  have hc_le_half_γ : c / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 ≤ (1 / 2) * γmin := by
    have hLsq : 1 < (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 := by nlinarith
    dsimp only [γmin, c]
    split_ifs with hM0
    · calc
        (1 / 2) * min ((Real.log k / Real.log 2) ^ 2) ((2 : ℝ) ^ (-k)) /
            (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2
            ≤ (1 / 2) * ((2 : ℝ) ^ (-k)) / 1 := by
              apply div_le_div₀ (by positivity)
              · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
              · norm_num
              · exact le_of_lt hLsq
        _ = (1 / 2) * (2 : ℝ) ^ (-k) := by rw [div_one]
    · have hM1 : 1 ≤ M := by omega
      have hMle := hM_ub hM1
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have h1 : ((Real.log k / Real.log 2) ^ 2) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 ≤
          1 / (M : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hmul : (M : ℝ) * (Real.log k / Real.log 2) ≤ Real.logb 2 (Real.logb 2 (1 / q)) := by
          have := mul_le_mul_of_nonneg_left hMle (by positivity : 0 ≤ Real.log k / Real.log 2)
          have hcancel : (Real.log k / Real.log 2) * (Real.log 2 / Real.log k) = 1 := by
            field_simp [ne_of_gt hlog2_pos, ne_of_gt hlogk_pos]
          linarith [show (Real.log k / Real.log 2) * ((Real.log 2 / Real.log k) *
              Real.logb 2 (Real.logb 2 (1 / q))) = Real.logb 2 (Real.logb 2 (1 / q)) by
            rw [← mul_assoc, hcancel, one_mul]]
        have hsq := pow_le_pow_left₀ (by positivity) hmul 2
        have hcomm : (Real.log k / Real.log 2) ^ 2 * (M : ℝ) ^ 2 =
            ((M : ℝ) * (Real.log k / Real.log 2)) ^ 2 := by ring
        linarith
      have h2 : (2 : ℝ) ^ (-k) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 ≤ (2 : ℝ) ^ (-k) :=
        div_le_self (le_of_lt (Real.rpow_pos_of_pos (by norm_num) (-k))) (le_of_lt hLsq)
      have hmin : min ((Real.log k / Real.log 2) ^ 2) ((2 : ℝ) ^ (-k)) /
          (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 ≤ min (1 / (M : ℝ) ^ 2) ((2 : ℝ) ^ (-k)) := by
        rw [le_min_iff]
        exact ⟨(div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1,
               (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans h2⟩
      have hhalf := mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hrew : (1 / 2) * min ((Real.log k / Real.log 2) ^ 2) ((2 : ℝ) ^ (-k)) /
          (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 =
          (1 / 2) * (min ((Real.log k / Real.log 2) ^ 2) ((2 : ℝ) ^ (-k)) /
            (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2) := by ring
      linarith
  let T1 : ℝ := (Real.log (((M : ℝ) + 1) ^ 2 / q ^ k) + 1) / (Real.exp 1 ^ 2 * q)
  let T2 : ℝ := (4 * (Real.log ((M : ℝ) + 1) + 1)) / (γmin * q ^ k)
  let t₀ : Nat := max 1 (⌈max T1 T2⌉₊ + 1)
  refine ⟨t₀, fun n t hn ht => ?_⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht_ge_T1 : T1 < (t : ℝ) := by
    have h1 : max T1 T2 ≤ (⌈max T1 T2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max T1 T2⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by
      have : ⌈max T1 T2⌉₊ + 1 ≤ t := (le_max_right 1 _).trans ht
      exact_mod_cast this
    linarith [le_max_left T1 T2]
  have ht_ge_T2 : T2 < (t : ℝ) := by
    have h1 : max T1 T2 ≤ (⌈max T1 T2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max T1 T2⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by
      have : ⌈max T1 T2⌉₊ + 1 ≤ t := (le_max_right 1 _).trans ht
      exact_mod_cast this
    linarith [le_max_right T1 T2]
  have heq5 : ∀ κ : ℝ, Real.exp 1 ^ 2 * q ≤ κ →
      probEvent (prodBernProb q) (fun x : Fin t → Bool => κ * (t : ℝ) ≤ (hamming x : ℝ)) ≤
        Real.exp (-κ * (t : ℝ)) := by
    intro κ hκ
    have hqltκ : q < κ := by
      have he2 : (1 : ℝ) < Real.exp 1 ^ 2 := by
        have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        nlinarith
      nlinarith
    have hκpos : 0 < κ := lt_trans hq0 hqltκ
    have h62 := lem_6_2_binomial_chernoff (t := t) (le_of_lt hq0) hq1 le_rfl hq0 hqltκ
    have hle := h62.1.trans h62.2
    have hln_ge1 : 1 ≤ Real.log (κ / (Real.exp 1 * q)) := by
      have hdiv_ge : Real.exp 1 ≤ κ / (Real.exp 1 * q) := by
        rw [le_div_iff₀ (by positivity)]
        have : Real.exp 1 * (Real.exp 1 * q) = Real.exp 1 ^ 2 * q := by ring
        linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (κ / (Real.exp 1 * q)) := Real.log_le_log (Real.exp_pos 1) hdiv_ge
    have hκt_pos : 0 < κ * (t : ℝ) := mul_pos hκpos htpos
    have hmul := mul_le_mul_of_nonneg_left hln_ge1 (le_of_lt hκt_pos)
    exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have hθkm_ge : ∀ m : Nat, m ≤ M → Real.exp 1 ^ 2 * q ≤ θ ^ (k ^ m) := by
    intro m hm
    rw [← hθ_pow]
    exact Real.rpow_le_rpow_of_exponent_ge hθ_pos (le_of_lt hθ_lt1) (pow_le_pow_right₀ (le_of_lt hk) hm)
  let countGe : ℝ → (Fin n → Fin t → Bool) → ℝ := fun κ ω =>
    open Classical in ∑ j : Fin n, if κ * (t : ℝ) ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0
  let E0 : (Fin n → Fin t → Bool) → Prop := fun ω => q ^ k * (n : ℝ) < countGe θ ω
  let Em : Nat → (Fin n → Fin t → Bool) → Prop := fun m ω =>
    (1 / (m : ℝ) ^ 2) * q ^ k * (θ ^ (k ^ m))⁻¹ * (n : ℝ) < countGe (θ ^ (k ^ m)) ω
  have hdet : ∀ ω : Fin n → Fin t → Bool,
      b * q ^ k * (t : ℝ) ^ k * (n : ℝ) < binPowerSum k ω →
      E0 ω ∨ ∃ m ∈ Finset.Icc 1 M, Em m ω := by
    intro ω hgt
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hE0, hEm⟩
    dsimp only [E0, Em, countGe] at hE0 hEm
    push Not at hE0 hEm
    have hZ_le := thm_6_1_det_bucket_bound hk hq0 htpos hθ_pos hθ_pow ω hE0 hEm
    linarith
  have hPr_E0 : probEvent (prodDistOf (prodBernProb q)) E0 ≤
      Real.exp (-θ * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
    have hE_le := heq5 θ (by simpa using hθkm_ge 0 (Nat.zero_le M))
    have hlt_x : Real.exp (-θ * (t : ℝ)) < q ^ k := by
      have h1 : Real.log (((M : ℝ) + 1) ^ 2 / q ^ k) + 1 < Real.exp 1 ^ 2 * q * (t : ℝ) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.exp 1 ^ 2 * q)).mp ht_ge_T1
        linarith
      have h2 : Real.exp 1 ^ 2 * q * (t : ℝ) ≤ θ * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (by simpa using hθkm_ge 0 (Nat.zero_le M)) (le_of_lt htpos)
      have h3 : Real.log (1 / q ^ k) < θ * (t : ℝ) := by
        have hMge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
        have hlog_le : Real.log (1 / q ^ k) ≤ Real.log (((M : ℝ) + 1) ^ 2 / q ^ k) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hMge1 (by positivity))
        linarith
      have hexp := Real.exp_lt_exp.mpr (show -θ * (t : ℝ) < -Real.log (1 / q ^ k) by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at hexp
      exact hexp
    have htail := thm_6_1_bucket_event_tail (n := n) hq0 hq1 (Real.rpow_pos_of_pos hq0 k) hE_le hlt_x
    exact htail.trans (le_of_eq (by congr 1; ring))
  have hPr_Em : ∀ m ∈ Finset.Icc 1 M,
      probEvent (prodDistOf (prodBernProb q)) (Em m) ≤
        Real.exp (-(1 / (M : ℝ) ^ 2) * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    let κm : ℝ := θ ^ (k ^ m)
    let xm : ℝ := (1 / (m : ℝ) ^ 2) * q ^ k * κm⁻¹
    have hκm_ge : Real.exp 1 ^ 2 * q ≤ κm := hθkm_ge m hmM
    have hκm_pos : 0 < κm := Real.rpow_pos_of_pos hθ_pos _
    have hκm_le1 : κm ≤ 1 := Real.rpow_le_one (le_of_lt hθ_pos) (le_of_lt hθ_lt1) (by positivity)
    have hxm_pos : 0 < xm := by positivity
    have hE_le := heq5 κm hκm_ge
    have hlt_x : Real.exp (-κm * (t : ℝ)) < xm := by
      have h1 : Real.log (((M : ℝ) + 1) ^ 2 / q ^ k) + 1 < Real.exp 1 ^ 2 * q * (t : ℝ) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.exp 1 ^ 2 * q)).mp ht_ge_T1
        linarith
      have h2 : Real.exp 1 ^ 2 * q * (t : ℝ) ≤ κm * (t : ℝ) :=
        mul_le_mul_of_nonneg_right hκm_ge (le_of_lt htpos)
      have hinv_le : 1 / xm ≤ ((M : ℝ) + 1) ^ 2 / q ^ k := by
        have hm_le : (m : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
          have : (m : ℝ) ≤ (M : ℝ) + 1 := by
            have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
            linarith
          exact pow_le_pow_left₀ (le_of_lt hmpos) this 2
        have h1xm : 1 / xm = (m : ℝ) ^ 2 * κm / q ^ k := by
          dsimp only [xm]; field_simp [ne_of_gt hmpos, ne_of_gt hκm_pos, ne_of_gt (Real.rpow_pos_of_pos hq0 k)]
        rw [h1xm]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          (m : ℝ) ^ 2 * κm ≤ (m : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hκm_le1 (by positivity)
          _ = (m : ℝ) ^ 2 := mul_one _
          _ ≤ ((M : ℝ) + 1) ^ 2 := hm_le
      have h3 : Real.log (1 / xm) < κm * (t : ℝ) := by
        have hlog_le := Real.log_le_log (by positivity) hinv_le
        linarith
      have hexp := Real.exp_lt_exp.mpr (show -κm * (t : ℝ) < -Real.log (1 / xm) by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at hexp
      exact hexp
    have htail := thm_6_1_bucket_event_tail (n := n) hq0 hq1 hxm_pos hE_le hlt_x
    have hxm_κm : xm * κm = (1 / (m : ℝ) ^ 2) * q ^ k := by
      dsimp only [xm]; field_simp [ne_of_gt hκm_pos]
    have hinv_m : 1 / (M : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (le_of_lt hmpos) (Nat.cast_le.mpr hmM) 2)
    have hfac : 0 ≤ q ^ k * (t : ℝ) * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hinv_m hfac
    have hexp_le : -xm * κm * (t : ℝ) * (n : ℝ) + (n : ℝ) ≤
        -(1 / (M : ℝ) ^ 2) * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ) := by
      have hrew : -xm * κm * (t : ℝ) * (n : ℝ) = -(1 / (m : ℝ) ^ 2) * (q ^ k * (t : ℝ) * (n : ℝ)) := by
        calc
          -xm * κm * (t : ℝ) * (n : ℝ) = -(xm * κm) * (t : ℝ) * (n : ℝ) := by ring
          _ = -((1 / (m : ℝ) ^ 2) * q ^ k) * (t : ℝ) * (n : ℝ) := by rw [hxm_κm]
          _ = -(1 / (m : ℝ) ^ 2) * (q ^ k * (t : ℝ) * (n : ℝ)) := by ring
      have hrew2 : -(1 / (M : ℝ) ^ 2) * q ^ k * (t : ℝ) * (n : ℝ) =
          -(1 / (M : ℝ) ^ 2) * (q ^ k * (t : ℝ) * (n : ℝ)) := by ring
      linarith
    exact htail.trans (Real.exp_le_exp.mpr hexp_le)
  have hunion : probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool => b * q ^ k * (t : ℝ) ^ k * (n : ℝ) < binPowerSum k ω) ≤
      ((M : ℝ) + 1) * Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
    have h1 := probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) hq1)) hdet
    have h2 := probEvent_or_le (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) hq1))
      E0 (fun ω => ∃ m ∈ Finset.Icc 1 M, Em m ω)
    have h3 := probEvent_exists_le_sum (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) hq1))
      (Finset.Icc 1 M) Em
    have hγ_le_θ : γmin ≤ θ := by
      have hle : γmin ≤ (2 : ℝ) ^ (-k) := by
        dsimp only [γmin]
        split_ifs
        · exact le_rfl
        · exact min_le_right _ _
      exact le_of_lt (lt_of_le_of_lt hle hθ_gt)
    have hfac : 0 ≤ q ^ k * (t : ℝ) * (n : ℝ) := by positivity
    have hE0_γ : probEvent (prodDistOf (prodBernProb q)) E0 ≤
        Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hγ_le_θ hfac
      exact hPr_E0.trans (Real.exp_le_exp.mpr (by
        have hrew1 : -θ * q ^ k * (t : ℝ) * (n : ℝ) = -(θ * (q ^ k * (t : ℝ) * (n : ℝ))) := by ring
        have hrew2 : -γmin * q ^ k * (t : ℝ) * (n : ℝ) = -(γmin * (q ^ k * (t : ℝ) * (n : ℝ))) := by ring
        linarith))
    have hEm_sum : ∑ m ∈ Finset.Icc 1 M, probEvent (prodDistOf (prodBernProb q)) (Em m) ≤
        (M : ℝ) * Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
      by_cases hM0 : M = 0
      · subst hM0; simp
      · have hγ_le_M : γmin ≤ 1 / (M : ℝ) ^ 2 := by
          dsimp only [γmin]; simp only [hM0, ↓reduceIte]; exact min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_right hγ_le_M hfac
        calc
          ∑ m ∈ Finset.Icc 1 M, probEvent (prodDistOf (prodBernProb q)) (Em m)
              ≤ ∑ _m ∈ Finset.Icc 1 M, Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) :=
                Finset.sum_le_sum fun m hm => (hPr_Em m hm).trans (Real.exp_le_exp.mpr (by
                  have hrew1 : -(1 / (M : ℝ) ^ 2) * q ^ k * (t : ℝ) * (n : ℝ) =
                      -(1 / (M : ℝ) ^ 2 * (q ^ k * (t : ℝ) * (n : ℝ))) := by ring
                  have hrew2 : -γmin * q ^ k * (t : ℝ) * (n : ℝ) =
                      -(γmin * (q ^ k * (t : ℝ) * (n : ℝ))) := by ring
                  linarith))
          _ = (M : ℝ) * Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by
                simp [Nat.card_Icc]
    have hrhs_eq : ((M : ℝ) + 1) * Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) =
        Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) +
          (M : ℝ) * Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) := by ring
    linarith
  have habsorb : ((M : ℝ) + 1) * Real.exp (-γmin * q ^ k * (t : ℝ) * (n : ℝ) + (n : ℝ)) ≤
      Real.exp (-(1 / 2) * γmin * q ^ k * (t : ℝ) * (n : ℝ)) := by
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [← Real.exp_log hM1_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht_mul : 4 * (Real.log ((M : ℝ) + 1) + 1) < γmin * q ^ k * (t : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < γmin * q ^ k)).mp ht_ge_T2
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogM_nn : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hmul_n : (4 * (Real.log ((M : ℝ) + 1) + 1)) * (n : ℝ) ≤ γmin * q ^ k * (t : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt ht_mul) (le_of_lt hnpos)
    have hlog_le : Real.log ((M : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn1 hlogM_nn
      linarith
    linarith
  have hfinal : Real.exp (-(1 / 2) * γmin * q ^ k * (t : ℝ) * (n : ℝ)) ≤
      Real.exp (-c * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hfac : 0 ≤ q ^ k * (t : ℝ) * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hc_le_half_γ hfac
    have hrhs : -c * q ^ k * (t : ℝ) * (n : ℝ) / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 =
        -(c / (Real.logb 2 (Real.logb 2 (1 / q))) ^ 2 * (q ^ k * (t : ℝ) * (n : ℝ))) := by ring
    rw [hrhs]
    linarith
  exact (hunion.trans habsorb).trans hfinal

/-! ## Section 3: Lower Power-Sum Tail (`Lem 6.3`) and Empirical Entropy Tail (`Lem 6.4`, `[CK16-E3]`) -/

/-- **`CK16 Lemma 6.3 / Lemma 4.5` (Lower Tail of Binomial Power Sum):**
For `0 ≤ k`, `0 < q < 1`, `32 / q ≤ t`, and `1 ≤ n`:
`Pr[∑_{j=1}^n Y_j^k < q^k t^k n / 2^{k+1}] ≤ exp(-q t n / 32)`. -/
theorem lem_6_3_power_sum_lower_tail {n t : Nat} {k q : ℝ}
    (hk : 0 ≤ k) (hq0 : 0 < q) (hq1 : q < 1) (ht : 32 / q ≤ (t : ℝ)) :
    probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          binPowerSum k ω < q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
      Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) := by
  have hqt32 : 32 ≤ q * (t : ℝ) := by
    have := (div_le_iff₀ hq0).mp ht; linarith
  -- Single bin lower tail `Pr[Y_j < q t / 2] ≤ exp(-q t / 8)`.
  have hbin : probEvent (prodBernProb q) (fun x : Fin t → Bool => (hamming x : ℝ) < q * (t : ℝ) / 2) ≤
      Real.exp (-q * (t : ℝ) / 8) := by
    have hch := chernoff_lower_tail (t := t) hq0 (le_of_lt hq1) (δ := 1 / 2)
      (by norm_num) (by norm_num)
    have hmono := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
      (P := fun x : Fin t → Bool => (hamming x : ℝ) < q * (t : ℝ) / 2)
      (Q := fun x : Fin t → Bool => (hamming x : ℝ) ≤ (1 - 1 / 2) * q * (t : ℝ))
      (fun x hx => by linarith)
    have hexp : -(1 / 2 : ℝ) ^ 2 * q * (t : ℝ) / 2 = -q * (t : ℝ) / 8 := by ring
    rw [hexp] at hch
    exact hmono.trans hch
  -- Apply `Lemma 6.2` to `#bad = ∑ 1_{Y_j < qt/2}` with threshold `κ = 1 / 2`.
  have hlt_half : Real.exp (-q * (t : ℝ) / 8) < 1 / 2 := by
    have hln2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h4 : Real.log 2 < q * (t : ℝ) / 8 := by linarith
    have hexp := Real.exp_lt_exp.mpr (show -q * (t : ℝ) / 8 < -Real.log 2 by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at hexp
    rwa [one_div]
  have h62 := lem_6_2_indicator_chernoff (n := n) (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
    (sum_prodBernProb_eq_one q) (fun x : Fin t → Bool => (hamming x : ℝ) < q * (t : ℝ) / 2)
    (Real.exp_pos _) hlt_half hbin
  have hbad_le : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in (n : ℝ) / 2 < ∑ j : Fin n,
          if (hamming (ω j) : ℝ) < q * (t : ℝ) / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) := by
    have hmono : probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          open Classical in (n : ℝ) / 2 < ∑ j : Fin n,
            if (hamming (ω j) : ℝ) < q * (t : ℝ) / 2 then (1 : ℝ) else 0) ≤
        probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          open Classical in (1 / 2 : ℝ) * (n : ℝ) ≤ ∑ j : Fin n,
            if (hamming (ω j) : ℝ) < q * (t : ℝ) / 2 then (1 : ℝ) else 0) :=
      probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1)))
        fun ω h => by linarith
    have hle := (hmono.trans h62.1).trans h62.2
    have hlog2e : Real.log (2 * Real.exp 1) ≤ 2 := by
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
      linarith [Real.log_two_lt_d9]
    have hlog_eq : Real.log ((1 / 2 : ℝ) / (Real.exp 1 * Real.exp (-q * (t : ℝ) / 8))) =
        q * (t : ℝ) / 8 - Real.log (2 * Real.exp 1) := by
      rw [Real.log_div (by norm_num) (by positivity),
        Real.log_mul (Real.exp_ne_zero 1) (Real.exp_ne_zero _),
        Real.log_exp, Real.log_exp, Real.log_div one_ne_zero (by norm_num), Real.log_one,
        Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
      ring
    exact hle.trans (Real.exp_le_exp.mpr (by
      rw [hlog_eq]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith))
  -- Deterministic implication: `#good ≥ n / 2` implies `Z ≥ q^k t^k n / 2^{k+1}`.
  have hdet : ∀ ω : Fin n → Fin t → Bool,
      binPowerSum k ω < q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1) →
      open Classical in (n : ℝ) / 2 < ∑ j : Fin n,
        if (hamming (ω j) : ℝ) < q * (t : ℝ) / 2 then (1 : ℝ) else 0 := by
    open Classical in
    intro ω hlt
    by_contra hle
    push Not at hle
    have hgood : (n : ℝ) / 2 ≤ ∑ j : Fin n,
        if q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0 := by
      have htot : (∑ j : Fin n, if (hamming (ω j) : ℝ) < q * (t : ℝ) / 2 then (1 : ℝ) else 0) +
          (∑ j : Fin n, if q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) = (n : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ j : Fin n,
            (if (hamming (ω j) : ℝ) < q * (t : ℝ) / 2 then (1 : ℝ) else 0) +
            (if q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) = 1 := by
          intro j
          by_cases h : (hamming (ω j) : ℝ) < q * (t : ℝ) / 2
          · simp [h, not_le.mpr h]
          · simp [h, not_lt.mp h]
        simp_rw [this]
        simp
      linarith
    have hqt_pos : 0 < q * (t : ℝ) / 2 := by linarith
    have hZ_ge : q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1) ≤ binPowerSum k ω := by
      have hstep : (∑ j : Fin n, if q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ)
            then (q * (t : ℝ) / 2) ^ k else 0) ≤ binPowerSum k ω := by
        unfold binPowerSum freqMoment
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ)
        · have hne0 : hamming (ω j) ≠ 0 := by
            intro h0; rw [h0, Nat.cast_zero] at hj; linarith
          simp only [hj, hne0, ↓reduceIte]
          exact Real.rpow_le_rpow (le_of_lt hqt_pos) hj hk
        · simp only [hj, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact Real.rpow_nonneg (Nat.cast_nonneg _) k
      have hfact : (∑ j : Fin n, if q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ)
            then (q * (t : ℝ) / 2) ^ k else 0) =
          (∑ j : Fin n, if q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ) then (1 : ℝ) else 0) *
            (q * (t : ℝ) / 2) ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      have hpow_eq : (n : ℝ) / 2 * (q * (t : ℝ) / 2) ^ k =
          q ^ k * (t : ℝ) ^ k * (n : ℝ) / (2 : ℝ) ^ (k + 1) := by
        have htpos : 0 < (t : ℝ) := by
          have : 0 < q * (t : ℝ) := by linarith
          exact pos_of_mul_pos_right this (le_of_lt hq0)
        rw [Real.div_rpow (by positivity) (by norm_num),
          Real.mul_rpow (le_of_lt hq0) (le_of_lt htpos),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
      have hmul := mul_le_mul_of_nonneg_right hgood (Real.rpow_nonneg (le_of_lt hqt_pos) k)
      linarith
    linarith
  exact (probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))) hdet).trans hbad_le

/-- Empirical Shannon entropy `ENT(f) = (1 / M) ∑_{i : f_i ≠ 0} f_i log₂(M / f_i)` of a
nonnegative integer frequency vector `f : Fin n → Nat`, where `M = ∑_i f_i`. -/
noncomputable def empEntropy {n : Nat} (f : Fin n → Nat) : ℝ :=
  let M : Nat := ∑ i : Fin n, f i
  if M = 0 then 0
  else (1 / (M : ℝ)) * ∑ i : Fin n,
    if f i = 0 then 0 else (f i : ℝ) * Real.logb 2 ((M : ℝ) / (f i : ℝ))

/-- Every summand in `empEntropy` is nonnegative (`f_i ≤ M` implies `log₂(M / f_i) ≥ 0`). -/
theorem empEntropy_term_nonneg {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    0 ≤ if f i = 0 then (0 : ℝ)
      else (f i : ℝ) * Real.logb 2 (((∑ j : Fin n, f j : Nat) : ℝ) / (f i : ℝ)) := by
  by_cases h0 : f i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : (0 : ℝ) < (f i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : f i ≤ ∑ j : Fin n, f j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hge1 : 1 ≤ ((∑ j : Fin n, f j : Nat) : ℝ) / (f i : ℝ) := by
      rw [one_le_div hpos]; exact_mod_cast hle
    exact mul_nonneg (le_of_lt hpos) (Real.logb_nonneg (by norm_num) hge1)

/-- **`[CK16-E3]` Bug (a) Refutation Witness (`q t = 32` fails `q t / 16 ≥ ln(4 e)`):**
With the restored factor `2` in the two-sided Chernoff bound `Pr[Y_j ∉ [qt/2, 2qt]] ≤ 2 exp(-qt/8)`,
the `Lemma 6.2` exponent requires `q t / 16 ≥ ln(4 e) = 1 + 2 ln 2 ≈ 2.3863`, which strictly fails
at `q t = 32` (`32 / 16 = 2 < ln(4 e)`). -/
theorem ck16_e3_bug_a_refutation : (32 : ℝ) / 16 < Real.log (4 * Real.exp 1) := by
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

/-- **`[CK16-E3]` Bug (a) Repair Threshold (`q t ≥ 40` satisfies `ln(4 e) < q t / 16`):** -/
theorem ck16_e3_bug_a_repair_threshold {q t : ℝ} (hqt : 40 ≤ q * t) :
    Real.log (4 * Real.exp 1) < q * t / 16 := by
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-- **`CK16 Lemma 6.4` (Repaired Weak Form `[CK16-E3]` Bugs (a) & (b)):**
For `0 < q < 1`, `40 / q ≤ t` (repairing `t = 32 / q`), and `8 ≤ n`:
`Pr[ENT(Y) < (1 / 8) log₂(n / 8)] ≤ 2 exp(-q t n / 32)` (repairing `(1 / 8) log₂(n / 4)` from
`M ≥ q t n / 4`), and `≤ exp(-q t n / 40)` whenever `160 ≤ q t n`. -/
theorem lem_6_4_weak_repaired {n t : Nat} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 40 / q ≤ (t : ℝ)) (hn : 8 ≤ n) :
    probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          empEntropy (fun j => hamming (ω j)) < Real.logb 2 ((n : ℝ) / 8) / 8) ≤
      2 * Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) ∧
    (160 ≤ q * (t : ℝ) * (n : ℝ) →
      probEvent (prodDistOf (prodBernProb q))
          (fun ω : Fin n → Fin t → Bool =>
            empEntropy (fun j => hamming (ω j)) < Real.logb 2 ((n : ℝ) / 8) / 8) ≤
        Real.exp (-q * (t : ℝ) * (n : ℝ) / 40)) := by
  have hqt40 : 40 ≤ q * (t : ℝ) := by have := (div_le_iff₀ hq0).mp ht; linarith
  have hqt_pos : 0 < q * (t : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- Two-sided single-bin Chernoff with explicit factor `2`: `Pr[Y_j ∉ [qt/2, 2qt]] ≤ 2 exp(-qt/8)`.
  let badBin : (Fin t → Bool) → Prop := fun x =>
    (hamming x : ℝ) < q * (t : ℝ) / 2 ∨ 2 * q * (t : ℝ) < (hamming x : ℝ)
  have hbin : probEvent (prodBernProb q) badBin ≤ 2 * Real.exp (-q * (t : ℝ) / 8) := by
    have hlo : probEvent (prodBernProb q) (fun x : Fin t → Bool => (hamming x : ℝ) < q * (t : ℝ) / 2) ≤
        Real.exp (-q * (t : ℝ) / 8) := by
      have hch := chernoff_lower_tail (t := t) hq0 (le_of_lt hq1) (δ := 1 / 2)
        (by norm_num) (by norm_num)
      have hmono := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
        (P := fun x : Fin t → Bool => (hamming x : ℝ) < q * (t : ℝ) / 2)
        (Q := fun x : Fin t → Bool => (hamming x : ℝ) ≤ (1 - 1 / 2) * q * (t : ℝ))
        (fun x hx => by linarith)
      have hexp : -(1 / 2 : ℝ) ^ 2 * q * (t : ℝ) / 2 = -q * (t : ℝ) / 8 := by ring
      rw [hexp] at hch
      exact hmono.trans hch
    have hhi : probEvent (prodBernProb q) (fun x : Fin t → Bool => 2 * q * (t : ℝ) < (hamming x : ℝ)) ≤
        Real.exp (-q * (t : ℝ) / 8) := by
      have hch := chernoff_upper_tail (t := t) hq0 (le_of_lt hq1) (δ := 1)
        (by norm_num) le_rfl
      have hmono := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
        (P := fun x : Fin t → Bool => 2 * q * (t : ℝ) < (hamming x : ℝ))
        (Q := fun x : Fin t → Bool => (1 + 1) * q * (t : ℝ) ≤ (hamming x : ℝ))
        (fun x hx => by linarith)
      have h38 : Real.exp (-(1 : ℝ) ^ 2 * q * (t : ℝ) / 3) ≤ Real.exp (-q * (t : ℝ) / 8) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (hmono.trans hch).trans h38
    have hor := probEvent_or_le (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
      (fun x : Fin t → Bool => (hamming x : ℝ) < q * (t : ℝ) / 2)
      (fun x : Fin t → Bool => 2 * q * (t : ℝ) < (hamming x : ℝ))
    linarith
  have hlt_half : 2 * Real.exp (-q * (t : ℝ) / 8) < 1 / 2 := by
    have hln4e := ck16_e3_bug_a_repair_threshold hqt40
    have hln4 : Real.log 4 < q * (t : ℝ) / 8 := by
      have h1 : Real.log 4 < Real.log (4 * Real.exp 1) := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]; linarith
      linarith
    have hexp := Real.exp_lt_exp.mpr (show -q * (t : ℝ) / 8 < -Real.log 4 by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at hexp
    linarith
  have h62 := lem_6_2_indicator_chernoff (n := n) (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
    (sum_prodBernProb_eq_one q) badBin (by positivity) hlt_half hbin
  have hbad_bins : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in (n : ℝ) / 2 < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) ≤
      Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) := by
    have hmono : probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          open Classical in (n : ℝ) / 2 < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) ≤
        probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          (1 / 2 : ℝ) * (n : ℝ) ≤
            ∑ j : Fin n, @ite ℝ (badBin (ω j)) (Classical.propDecidable _) (1 : ℝ) 0) := by
      apply probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1)))
      intro ω hω
      have hsum_eq : (open Classical in ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) =
          ∑ j : Fin n, @ite ℝ (badBin (ω j)) (Classical.propDecidable _) (1 : ℝ) 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases hj : badBin (ω j) <;> simp [hj]
      linarith
    have hle := (hmono.trans h62.1).trans h62.2
    have hlog_eq : Real.log ((1 / 2 : ℝ) / (Real.exp 1 * (2 * Real.exp (-q * (t : ℝ) / 8)))) =
        q * (t : ℝ) / 8 - Real.log (4 * Real.exp 1) := by
      rw [Real.log_div (by norm_num) (by positivity),
        Real.log_mul (Real.exp_ne_zero 1) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_ne_zero _),
        Real.log_exp, Real.log_exp, Real.log_div one_ne_zero (by norm_num), Real.log_one,
        Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp,
        show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hln4e := ck16_e3_bug_a_repair_threshold hqt40
    exact hle.trans (Real.exp_le_exp.mpr (by rw [hlog_eq]; nlinarith))
  have htot_hi : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        2 * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)) ≤
      Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) := by
    have hch := chernoff_total_sum_upper_tail (n := n) (t := t) hq0 (le_of_lt hq1) (δ := 1)
      (by norm_num) le_rfl
    have h1 : (1 + (1 : ℝ)) * q * (t : ℝ) * (n : ℝ) = 2 * q * (t : ℝ) * (n : ℝ) := by ring
    rw [h1] at hch
    exact hch.trans (Real.exp_le_exp.mpr (by nlinarith))
  -- Deterministic implication: good total mass & `≥ n / 2` good bins ⇒ `ENT ≥ (1 / 8) log₂(n / 8)`.
  have hdet : ∀ ω : Fin n → Fin t → Bool,
      empEntropy (fun j => hamming (ω j)) < Real.logb 2 ((n : ℝ) / 8) / 8 →
      (2 * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)) ∨
      (open Classical in (n : ℝ) / 2 < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) := by
    open Classical in
    intro ω hlt
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hM_le, hbad_le⟩
    have hgood : (n : ℝ) / 2 ≤ ∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0 := by
      have htot : (∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) +
          (∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0) = (n : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ j : Fin n, (if badBin (ω j) then (1 : ℝ) else 0) +
            (if ¬ badBin (ω j) then (1 : ℝ) else 0) = 1 := fun j => by
          by_cases h : badBin (ω j) <;> simp [h]
        simp_rw [this]; simp
      linarith
    set M : Nat := ∑ j : Fin n, hamming (ω j)
    have hMcast : (M : ℝ) = ∑ j : Fin n, (hamming (ω j) : ℝ) := Nat.cast_sum _ _
    have hM_ge : q * (t : ℝ) * (n : ℝ) / 4 ≤ (M : ℝ) := by
      have hstep : (∑ j : Fin n, if ¬ badBin (ω j) then q * (t : ℝ) / 2 else 0) ≤
          ∑ j : Fin n, (hamming (ω j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hg : ¬ badBin (ω j)
        · have hite : (if ¬ badBin (ω j) then q * (t : ℝ) / 2 else 0) = q * (t : ℝ) / 2 := by simp [hg]
          rw [hite]
          have h1 : ¬ ((hamming (ω j) : ℝ) < q * (t : ℝ) / 2) := fun h => hg (Or.inl h)
          linarith
        · have hite : (if ¬ badBin (ω j) then q * (t : ℝ) / 2 else 0) = 0 := by simp [hg]
          rw [hite]; exact Nat.cast_nonneg _
      have hfact : (∑ j : Fin n, if ¬ badBin (ω j) then q * (t : ℝ) / 2 else 0) =
          (∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0) * (q * (t : ℝ) / 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hMcast]
      nlinarith [mul_le_mul_of_nonneg_right hgood (by positivity : 0 ≤ q * (t : ℝ) / 2)]
    have hM_pos : 0 < (M : ℝ) := by nlinarith
    have hM_ne : M ≠ 0 := by intro h0; rw [h0, Nat.cast_zero] at hM_pos; linarith
    have hn8 : (1 : ℝ) ≤ (n : ℝ) / 8 := by
      have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / 8) := Real.logb_nonneg (by norm_num) hn8
    have hent_ge : Real.logb 2 ((n : ℝ) / 8) / 8 ≤ empEntropy (fun j => hamming (ω j)) := by
      have hent_eq : empEntropy (fun j => hamming (ω j)) =
          (1 / (M : ℝ)) * ∑ j : Fin n,
            if hamming (ω j) = 0 then 0
            else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by
        unfold empEntropy
        change (if M = 0 then 0 else (1 / (M : ℝ)) * ∑ j : Fin n,
            if hamming (ω j) = 0 then 0
            else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ))) = _
        simp only [hM_ne, ↓reduceIte]
      rw [hent_eq]
      have hsum_ge : (∑ j : Fin n, if ¬ badBin (ω j)
            then (q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8) else 0) ≤
          ∑ j : Fin n, if hamming (ω j) = 0 then 0
            else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hg : ¬ badBin (ω j)
        · have hj_lo : q * (t : ℝ) / 2 ≤ (hamming (ω j) : ℝ) := by
            have : ¬ ((hamming (ω j) : ℝ) < q * (t : ℝ) / 2) := fun h => hg (Or.inl h); linarith
          have hj_hi : (hamming (ω j) : ℝ) ≤ 2 * q * (t : ℝ) := by
            have : ¬ (2 * q * (t : ℝ) < (hamming (ω j) : ℝ)) := fun h => hg (Or.inr h); linarith
          have hj_pos : 0 < (hamming (ω j) : ℝ) := by linarith
          have hj_ne : hamming (ω j) ≠ 0 := by
            intro h0; rw [h0, Nat.cast_zero] at hj_pos; linarith
          have hratio : (n : ℝ) / 8 ≤ (M : ℝ) / (hamming (ω j) : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hj_pos]
            nlinarith
          have hlog_le : Real.logb 2 ((n : ℝ) / 8) ≤ Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
          have hl : (if ¬ badBin (ω j) then (q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8) else 0) =
              (q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8) := by simp [hg]
          have hr : (if hamming (ω j) = 0 then (0 : ℝ) else
              (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ))) =
              (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by simp [hj_ne]
          rw [hl, hr]
          exact mul_le_mul hj_lo hlog_le hlog_nn (le_of_lt hj_pos)
        · have hl : (if ¬ badBin (ω j) then (q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8) else 0) = 0 := by
            simp [hg]
          rw [hl]
          exact empEntropy_term_nonneg (fun j => hamming (ω j)) j
      have hfact : (∑ j : Fin n, if ¬ badBin (ω j)
            then (q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8) else 0) =
          (∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0) *
            ((q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      have hnum : ((n : ℝ) / 2) * ((q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8)) ≤
          ∑ j : Fin n, if hamming (ω j) = 0 then 0
            else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hgood (by positivity : 0 ≤ (q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8))
        linarith
      have hinv : 1 / (2 * q * (t : ℝ) * (n : ℝ)) ≤ 1 / (M : ℝ) :=
        one_div_le_one_div_of_le hM_pos (by rwa [hMcast])
      have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
      calc
        Real.logb 2 ((n : ℝ) / 8) / 8
            = (1 / (2 * q * (t : ℝ) * (n : ℝ))) *
                (((n : ℝ) / 2) * ((q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8))) := by
              field_simp [ne_of_gt hq0, ne_of_gt ht_pos, ne_of_gt hnpos]; ring
        _ ≤ (1 / (M : ℝ)) * (((n : ℝ) / 2) * ((q * (t : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 8))) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
        _ ≤ (1 / (M : ℝ)) * ∑ j : Fin n, if hamming (ω j) = 0 then 0
              else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
    linarith
  have hmain : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        empEntropy (fun j => hamming (ω j)) < Real.logb 2 ((n : ℝ) / 8) / 8) ≤
      2 * Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) := by
    have h1 := probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))) hdet
    have h2 := probEvent_or_le (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1)))
      (fun ω : Fin n → Fin t → Bool => 2 * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in (n : ℝ) / 2 < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0)
    linarith
  refine ⟨hmain, fun h160 => ?_⟩
  have h2_le : 2 * Real.exp (-q * (t : ℝ) * (n : ℝ) / 32) ≤ Real.exp (-q * (t : ℝ) * (n : ℝ) / 40) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hln2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  exact hmain.trans h2_le

-- Deterministic entropy lower bound for `lem_6_4_entropy_tail` when total mass and bad-bin counts are controlled.
private lemma lem_6_4_det_entropy_ge {n t : Nat} {ε δ q : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 < q)
    (hn : 2 ≤ n) (htpos : (0 : ℝ) < (t : ℝ))
    (hratio_δ : 1 / (1 + ε / 2) ≤ (1 - δ) ^ 2 / (1 + δ))
    (hn_ge_K : (1 + δ) / (1 - δ) ^ 2 ≤ (n : ℝ))
    (hlogK_le : Real.logb 2 ((1 + δ) / (1 - δ) ^ 2) ≤ (ε / (2 * (1 + ε))) * Real.logb 2 (n : ℝ))
    (ω : Fin n → Fin t → Bool)
    (hM_le : ∑ j : Fin n, (hamming (ω j) : ℝ) ≤ (1 + δ) * q * (t : ℝ) * (n : ℝ))
    (hbad_le : (open Classical in ∑ j : Fin n,
      if ((hamming (ω j) : ℝ) < (1 - δ) * q * (t : ℝ) ∨ (1 + δ) * q * (t : ℝ) < (hamming (ω j) : ℝ))
      then (1 : ℝ) else 0) ≤ δ * (n : ℝ)) :
    Real.logb 2 (n : ℝ) / (1 + ε) ≤ empEntropy (fun j => hamming (ω j)) := by
  open Classical in
  let badBin : (Fin t → Bool) → Prop := fun x =>
    (hamming x : ℝ) < (1 - δ) * q * (t : ℝ) ∨ (1 + δ) * q * (t : ℝ) < (hamming x : ℝ)
  let Kδ : ℝ := (1 + δ) / (1 - δ) ^ 2
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hKδ_pos : 0 < Kδ := by dsimp only [Kδ]; positivity
  have hgood : (1 - δ) * (n : ℝ) ≤ ∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0 := by
    have htot : (∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) +
        (∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0) = (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ j : Fin n, (if badBin (ω j) then (1 : ℝ) else 0) +
          (if ¬ badBin (ω j) then (1 : ℝ) else 0) = 1 := fun j => by
        by_cases h : badBin (ω j) <;> simp [h]
      simp_rw [this]; simp
    linarith
  let M : Nat := ∑ j : Fin n, hamming (ω j)
  have hMcast : (M : ℝ) = ∑ j : Fin n, (hamming (ω j) : ℝ) := Nat.cast_sum _ _
  have hM_ge : (1 - δ) ^ 2 * q * (t : ℝ) * (n : ℝ) ≤ (M : ℝ) := by
    have hstep : (∑ j : Fin n, if ¬ badBin (ω j) then (1 - δ) * q * (t : ℝ) else 0) ≤
        ∑ j : Fin n, (hamming (ω j) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hg : ¬ badBin (ω j)
      · have hite : (if ¬ badBin (ω j) then (1 - δ) * q * (t : ℝ) else 0) = (1 - δ) * q * (t : ℝ) := by
          simp [hg]
        rw [hite]
        have : ¬ ((hamming (ω j) : ℝ) < (1 - δ) * q * (t : ℝ)) := fun h => hg (Or.inl h)
        linarith
      · have hite : (if ¬ badBin (ω j) then (1 - δ) * q * (t : ℝ) else 0) = 0 := by simp [hg]
        rw [hite]; exact Nat.cast_nonneg _
    have hfact : (∑ j : Fin n, if ¬ badBin (ω j) then (1 - δ) * q * (t : ℝ) else 0) =
        (∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0) * ((1 - δ) * q * (t : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hMcast]
    have hmul := mul_le_mul_of_nonneg_right hgood (by positivity : 0 ≤ (1 - δ) * q * (t : ℝ))
    have hrew : (1 - δ) ^ 2 * q * (t : ℝ) * (n : ℝ) = ((1 - δ) * (n : ℝ)) * ((1 - δ) * q * (t : ℝ)) := by ring
    linarith
  have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM_ne : M ≠ 0 := by intro h0; rw [h0, Nat.cast_zero] at hM_pos; linarith
  have hlog_nK_nn : 0 ≤ Real.logb 2 ((n : ℝ) / Kδ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hKδ_pos]
    exact hn_ge_K
  have hent_ge : ((1 - δ) ^ 2 / (1 + δ)) * Real.logb 2 ((n : ℝ) / Kδ) ≤
      empEntropy (fun j => hamming (ω j)) := by
    have hent_eq : empEntropy (fun j => hamming (ω j)) =
        (1 / (M : ℝ)) * ∑ j : Fin n,
          if hamming (ω j) = 0 then 0
          else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by
      unfold empEntropy
      change (if M = 0 then 0 else (1 / (M : ℝ)) * ∑ j : Fin n,
          if hamming (ω j) = 0 then 0
          else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ))) = _
      simp only [hM_ne, ↓reduceIte]
    rw [hent_eq]
    have hsum_ge : (∑ j : Fin n, if ¬ badBin (ω j)
          then ((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ) else 0) ≤
        ∑ j : Fin n, if hamming (ω j) = 0 then 0
          else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hg : ¬ badBin (ω j)
      · have hj_lo : (1 - δ) * q * (t : ℝ) ≤ (hamming (ω j) : ℝ) := by
          have : ¬ ((hamming (ω j) : ℝ) < (1 - δ) * q * (t : ℝ)) := fun h => hg (Or.inl h); linarith
        have hj_hi : (hamming (ω j) : ℝ) ≤ (1 + δ) * q * (t : ℝ) := by
          have : ¬ ((1 + δ) * q * (t : ℝ) < (hamming (ω j) : ℝ)) := fun h => hg (Or.inr h); linarith
        have hj_pos : 0 < (hamming (ω j) : ℝ) := lt_of_lt_of_le (by positivity) hj_lo
        have hj_ne : hamming (ω j) ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hj_pos; linarith
        have hratio : (n : ℝ) / Kδ ≤ (M : ℝ) / (hamming (ω j) : ℝ) := by
          rw [div_le_div_iff₀ hKδ_pos hj_pos]
          have hKmul : (n : ℝ) * (hamming (ω j) : ℝ) ≤
              ((1 - δ) ^ 2 * q * (t : ℝ) * (n : ℝ)) * Kδ := by
            have hsimp : ((1 - δ) ^ 2 * q * (t : ℝ) * (n : ℝ)) * Kδ =
                (n : ℝ) * ((1 + δ) * q * (t : ℝ)) := by
              dsimp only [Kδ]; field_simp [ne_of_gt h1δ_pos]
            rw [hsimp]
            exact mul_le_mul_of_nonneg_left hj_hi (le_of_lt hnpos)
          exact hKmul.trans (mul_le_mul_of_nonneg_right hM_ge (le_of_lt hKδ_pos))
        have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
        have hl : (if ¬ badBin (ω j) then ((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ) else 0) =
            ((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ) := by simp [hg]
        have hr : (if hamming (ω j) = 0 then (0 : ℝ) else
            (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ))) =
            (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by simp [hj_ne]
        rw [hl, hr]
        exact mul_le_mul hj_lo hlog_le hlog_nK_nn (le_of_lt hj_pos)
      · have hl : (if ¬ badBin (ω j) then ((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ) else 0) = 0 := by
          simp [hg]
        rw [hl]
        exact empEntropy_term_nonneg (fun j => hamming (ω j)) j
    have hfact : (∑ j : Fin n, if ¬ badBin (ω j)
          then ((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ) else 0) =
        (∑ j : Fin n, if ¬ badBin (ω j) then (1 : ℝ) else 0) *
          (((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hnum : ((1 - δ) * (n : ℝ)) * (((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ)) ≤
        ∑ j : Fin n, if hamming (ω j) = 0 then 0
          else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hgood (by positivity :
        0 ≤ ((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ))
      linarith
    have hinv : 1 / ((1 + δ) * q * (t : ℝ) * (n : ℝ)) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos (by rwa [hMcast])
    calc
      ((1 - δ) ^ 2 / (1 + δ)) * Real.logb 2 ((n : ℝ) / Kδ)
          = (1 / ((1 + δ) * q * (t : ℝ) * (n : ℝ))) *
              (((1 - δ) * (n : ℝ)) * (((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ))) := by
            field_simp [ne_of_gt hq0, ne_of_gt htpos, ne_of_gt hnpos, ne_of_gt (show 0 < 1 + δ by linarith)]
      _ ≤ (1 / (M : ℝ)) *
            (((1 - δ) * (n : ℝ)) * (((1 - δ) * q * (t : ℝ)) * Real.logb 2 ((n : ℝ) / Kδ))) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
      _ ≤ (1 / (M : ℝ)) * ∑ j : Fin n, if hamming (ω j) = 0 then 0
            else (hamming (ω j) : ℝ) * Real.logb 2 ((M : ℝ) / (hamming (ω j) : ℝ)) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
  have hlog_ge : (1 - ε / (2 * (1 + ε))) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) / Kδ) := by
    rw [Real.logb_div (ne_of_gt hnpos) (ne_of_gt hKδ_pos)]
    linarith
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hcomb : Real.logb 2 (n : ℝ) / (1 + ε) ≤ ((1 - δ) ^ 2 / (1 + δ)) * Real.logb 2 ((n : ℝ) / Kδ) := by
    have hcancel : (1 / (1 + ε / 2)) * (1 - ε / (2 * (1 + ε))) = 1 / (1 + ε) := by
      field_simp [ne_of_gt (show 0 < 1 + ε / 2 by linarith), ne_of_gt (show 0 < 1 + ε by linarith)]
      ring
    have h1 : (1 / (1 + ε / 2)) * ((1 - ε / (2 * (1 + ε))) * Real.logb 2 (n : ℝ)) ≤
        ((1 - δ) ^ 2 / (1 + δ)) * Real.logb 2 ((n : ℝ) / Kδ) := by
      apply mul_le_mul hratio_δ hlog_ge
      · have : 0 ≤ 1 - ε / (2 * (1 + ε)) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        exact mul_nonneg this hlogn_nn
      · positivity
    have hlhs : Real.logb 2 (n : ℝ) / (1 + ε) =
        (1 / (1 + ε / 2)) * ((1 - ε / (2 * (1 + ε))) * Real.logb 2 (n : ℝ)) := by
      rw [← mul_assoc, hcancel]; ring
    linarith
  linarith

/-- **`CK16 Lemma 6.4` (Full `(1 ± δ)`-Parameterized Form for `Theorem 4.8`, `[CK16-E3]`):**
For every `ε > 0`, there exist `c_ε > 0`, `T_ε > 0`, and `n₀ ≥ 2` such that for every
`q ∈ (0, 1)`, every `n ≥ n₀`, and every `t ≥ T_ε / q`:
`Pr[ENT(Y) < log₂(n) / (1 + ε)] ≤ exp(-c_ε q t n)`. -/
theorem lem_6_4_entropy_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ (c T : ℝ) (n₀ : Nat), 0 < c ∧ 0 < T ∧ 2 ≤ n₀ ∧
      ∀ (q : ℝ) (n t : Nat), 0 < q → q < 1 → n₀ ≤ n → T / q ≤ (t : ℝ) →
        probEvent (prodDistOf (prodBernProb q))
            (fun ω : Fin n → Fin t → Bool =>
              empEntropy (fun j => hamming (ω j)) < Real.logb 2 (n : ℝ) / (1 + ε)) ≤
          Real.exp (-c * q * (t : ℝ) * (n : ℝ)) := by
  let δ : ℝ := min (1 / 4) (ε / (6 * (1 + ε)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ1 : δ < 1 := by linarith
  have hδ_ε : δ ≤ ε / (6 * (1 + ε)) := min_le_right _ _
  have hratio_δ : 1 / (1 + ε / 2) ≤ (1 - δ) ^ 2 / (1 + δ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith), one_mul]
    have hδ_mul : 6 * δ * (1 + ε) ≤ ε := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (1 + ε))).mp hδ_ε
      linarith
    nlinarith
  let Kδ : ℝ := (1 + δ) / (1 - δ) ^ 2
  have hKδ_ge1 : 1 ≤ Kδ := by
    dsimp only [Kδ]; rw [one_le_div (by nlinarith)]; nlinarith
  let n₀ : Nat := max 2 (⌈(2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε))⌉₊ + ⌈Kδ⌉₊ + 1)
  let c : ℝ := δ ^ 3 / 12
  let T : ℝ := max (6 * (Real.log (2 * Real.exp 1 / δ) + 1) / δ ^ 2) (12 / δ ^ 3) + 1
  have hT_pos : 0 < T := by
    dsimp only [T]
    have : 0 ≤ max (6 * (Real.log (2 * Real.exp 1 / δ) + 1) / δ ^ 2) (12 / δ ^ 3) :=
      le_trans (by positivity) (le_max_right _ _)
    linarith
  refine ⟨c, T, n₀, by positivity, hT_pos, le_max_left 2 _, fun q n t hq0 hq1 hn ht => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (div_pos hT_pos hq0) ht
  have hqt_geT : T ≤ q * (t : ℝ) := by
    have := (div_le_iff₀ hq0).mp ht; linarith
  have ht_ge1 : 6 * (Real.log (2 * Real.exp 1 / δ) + 1) / (δ ^ 2 * q) < (t : ℝ) := by
    rw [div_lt_iff₀ (by positivity : 0 < δ ^ 2 * q)]
    have h1 : 6 * (Real.log (2 * Real.exp 1 / δ) + 1) / δ ^ 2 < T := by
      dsimp only [T]; linarith [le_max_left (6 * (Real.log (2 * Real.exp 1 / δ) + 1) / δ ^ 2) (12 / δ ^ 3)]
    have h2 : 6 * (Real.log (2 * Real.exp 1 / δ) + 1) / δ ^ 2 < q * (t : ℝ) := lt_of_lt_of_le h1 hqt_geT
    have h3 := (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp h2
    linarith
  have ht_ge2 : 12 / (δ ^ 3 * q) < (t : ℝ) := by
    rw [div_lt_iff₀ (by positivity : 0 < δ ^ 3 * q)]
    have h1 : 12 / δ ^ 3 < T := by
      dsimp only [T]; linarith [le_max_right (6 * (Real.log (2 * Real.exp 1 / δ) + 1) / δ ^ 2) (12 / δ ^ 3)]
    have h2 : 12 / δ ^ 3 < q * (t : ℝ) := lt_of_lt_of_le h1 hqt_geT
    have h3 := (div_lt_iff₀ (by positivity : 0 < δ ^ 3)).mp h2
    linarith
  have hlog_bound : Real.log (2 * Real.exp 1 / δ) + 1 < δ ^ 2 * q * (t : ℝ) / 6 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 * q)).mp ht_ge1
    linarith
  let badBin : (Fin t → Bool) → Prop := fun x =>
    (hamming x : ℝ) < (1 - δ) * q * (t : ℝ) ∨ (1 + δ) * q * (t : ℝ) < (hamming x : ℝ)
  have hbin : probEvent (prodBernProb q) badBin ≤ 2 * Real.exp (-δ ^ 2 * q * (t : ℝ) / 3) := by
    have hlo : probEvent (prodBernProb q) (fun x : Fin t → Bool => (hamming x : ℝ) < (1 - δ) * q * (t : ℝ)) ≤
        Real.exp (-δ ^ 2 * q * (t : ℝ) / 3) := by
      have h1 := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
        (P := fun x : Fin t → Bool => (hamming x : ℝ) < (1 - δ) * q * (t : ℝ))
        (Q := fun x : Fin t → Bool => (hamming x : ℝ) ≤ (1 - δ) * q * (t : ℝ))
        (fun _ h => le_of_lt h)
      have h2 := chernoff_lower_tail (t := t) hq0 (le_of_lt hq1) hδ0 hδ1
      exact (h1.trans h2).trans (Real.exp_le_exp.mpr (by
        have hnn : 0 ≤ δ ^ 2 * q * (t : ℝ) := by positivity
        linarith))
    have hhi : probEvent (prodBernProb q) (fun x : Fin t → Bool => (1 + δ) * q * (t : ℝ) < (hamming x : ℝ)) ≤
        Real.exp (-δ ^ 2 * q * (t : ℝ) / 3) := by
      have h1 := probEvent_mono (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
        (P := fun x : Fin t → Bool => (1 + δ) * q * (t : ℝ) < (hamming x : ℝ))
        (Q := fun x : Fin t → Bool => (1 + δ) * q * (t : ℝ) ≤ (hamming x : ℝ))
        (fun _ h => le_of_lt h)
      exact h1.trans (chernoff_upper_tail (t := t) hq0 (le_of_lt hq1) hδ0 (le_of_lt hδ1))
    have hor := probEvent_or_le (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
      (fun x : Fin t → Bool => (hamming x : ℝ) < (1 - δ) * q * (t : ℝ))
      (fun x : Fin t → Bool => (1 + δ) * q * (t : ℝ) < (hamming x : ℝ))
    linarith
  have hlt_δ : 2 * Real.exp (-δ ^ 2 * q * (t : ℝ) / 3) < δ := by
    have hln : Real.log (2 / δ) < δ ^ 2 * q * (t : ℝ) / 3 := by
      have h1 : Real.log (2 / δ) < Real.log (2 * Real.exp 1 / δ) := by
        apply Real.log_lt_log (by positivity)
        have he : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        rw [div_lt_div_iff_of_pos_right hδ0]; linarith
      have hpos : 0 < Real.log (2 * Real.exp 1 / δ) := Real.log_pos (by
        rw [one_lt_div hδ0]
        have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        linarith)
      linarith
    have hexp := Real.exp_lt_exp.mpr (show -δ ^ 2 * q * (t : ℝ) / 3 < -Real.log (2 / δ) by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp
    have hmul := mul_lt_mul_of_pos_left hexp (by norm_num : (0 : ℝ) < 2)
    have hrhs : 2 * (2 / δ)⁻¹ = δ := by field_simp [ne_of_gt hδ0]
    linarith
  have h62 := lem_6_2_indicator_chernoff (n := n) (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))
    (sum_prodBernProb_eq_one q) badBin (by positivity) hlt_δ hbin
  have hbad_bins : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in δ * (n : ℝ) < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) ≤
      Real.exp (-δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 6) := by
    have hmono : probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          open Classical in δ * (n : ℝ) < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) ≤
        probEvent (prodDistOf (prodBernProb q))
        (fun ω : Fin n → Fin t → Bool =>
          δ * (n : ℝ) ≤ ∑ j : Fin n, @ite ℝ (badBin (ω j)) (Classical.propDecidable _) (1 : ℝ) 0) := by
      apply probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1)))
      intro ω hω
      have hsum_eq : (open Classical in ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) =
          ∑ j : Fin n, @ite ℝ (badBin (ω j)) (Classical.propDecidable _) (1 : ℝ) 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases hj : badBin (ω j) <;> simp [hj]
      linarith
    have hle := (hmono.trans h62.1).trans h62.2
    have hlog_eq : Real.log (δ / (Real.exp 1 * (2 * Real.exp (-δ ^ 2 * q * (t : ℝ) / 3)))) =
        δ ^ 2 * q * (t : ℝ) / 3 - Real.log (2 * Real.exp 1 / δ) := by
      rw [Real.log_div (ne_of_gt hδ0) (by positivity),
        Real.log_mul (Real.exp_ne_zero 1) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_ne_zero _),
        Real.log_exp, Real.log_exp, Real.log_div (by positivity) (ne_of_gt hδ0),
        Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
      ring
    exact hle.trans (Real.exp_le_exp.mpr (by
      rw [hlog_eq]
      have h1 : δ ^ 2 * q * (t : ℝ) / 6 ≤ δ ^ 2 * q * (t : ℝ) / 3 - Real.log (2 * Real.exp 1 / δ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ * (n : ℝ))
      have hrew : -δ * (n : ℝ) * (δ ^ 2 * q * (t : ℝ) / 3 - Real.log (2 * Real.exp 1 / δ)) =
          -(δ * (n : ℝ) * (δ ^ 2 * q * (t : ℝ) / 3 - Real.log (2 * Real.exp 1 / δ))) := by ring
      have hrew2 : δ * (n : ℝ) * (δ ^ 2 * q * (t : ℝ) / 6) = δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 6 := by ring
      linarith))
  have htot_hi : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        (1 + δ) * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)) ≤
      Real.exp (-δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 6) := by
    have hch := chernoff_total_sum_upper_tail (n := n) (t := t) hq0 (le_of_lt hq1) hδ0 (le_of_lt hδ1)
    exact hch.trans (Real.exp_le_exp.mpr (by
      have hfac : 0 ≤ δ ^ 2 * q * (t : ℝ) * (n : ℝ) := by positivity
      have hle : δ / 6 ≤ 1 / 3 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hfac
      have hrew1 : δ / 6 * (δ ^ 2 * q * (t : ℝ) * (n : ℝ)) = δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 6 := by ring
      have hrew2 : 1 / 3 * (δ ^ 2 * q * (t : ℝ) * (n : ℝ)) = δ ^ 2 * q * (t : ℝ) * (n : ℝ) / 3 := by ring
      linarith))
  have hn_ge_K : Kδ ≤ (n : ℝ) := by
    have h1 : Kδ ≤ (⌈Kδ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈Kδ⌉₊ ≤ n := by
      have : ⌈Kδ⌉₊ ≤ n₀ := (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans (le_max_right 2 _))
      omega
    have h2r : (⌈Kδ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hlogK_le : Real.logb 2 Kδ ≤ (ε / (2 * (1 + ε))) * Real.logb 2 (n : ℝ) := by
    have hn_pow : (2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε)) ≤ (n : ℝ) := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε)) ≤
          (⌈(2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε))⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈(2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε))⌉₊ ≤ n := by
        have : ⌈(2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε))⌉₊ ≤ n₀ :=
          (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans (le_max_right 2 _))
        omega
      have h2r : (⌈(2 : ℝ) ^ (Real.logb 2 Kδ * (2 * (1 + ε) / ε))⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast h2
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hn_pow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ε / (2 * (1 + ε)))
    have hcancel : (ε / (2 * (1 + ε))) * (Real.logb 2 Kδ * (2 * (1 + ε) / ε)) = Real.logb 2 Kδ := by
      field_simp [ne_of_gt hε, ne_of_gt (show 0 < 1 + ε by linarith)]
    linarith
  have hdet : ∀ ω : Fin n → Fin t → Bool,
      empEntropy (fun j => hamming (ω j)) < Real.logb 2 (n : ℝ) / (1 + ε) →
      ((1 + δ) * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ)) ∨
      (open Classical in δ * (n : ℝ) < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0) := by
    intro ω hlt
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hM_le, hbad_le⟩
    have hge := lem_6_4_det_entropy_ge hε hδ0 hδ1 hq0 hn2 htpos hratio_δ hn_ge_K hlogK_le ω hM_le hbad_le
    linarith
  have h2exp : probEvent (prodDistOf (prodBernProb q))
      (fun ω : Fin n → Fin t → Bool =>
        empEntropy (fun j => hamming (ω j)) < Real.logb 2 (n : ℝ) / (1 + ε)) ≤
      2 * Real.exp (-δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 6) := by
    have h1 := probEvent_mono (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1))) hdet
    have h2 := probEvent_or_le (prodDistOf_nonneg (prodBernProb_nonneg (le_of_lt hq0) (le_of_lt hq1)))
      (fun ω : Fin n → Fin t → Bool => (1 + δ) * q * (t : ℝ) * (n : ℝ) < ∑ j : Fin n, (hamming (ω j) : ℝ))
      (fun ω : Fin n → Fin t → Bool =>
        open Classical in δ * (n : ℝ) < ∑ j : Fin n, if badBin (ω j) then (1 : ℝ) else 0)
    linarith
  have habs : 2 * Real.exp (-δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 6) ≤
      Real.exp (-c * q * (t : ℝ) * (n : ℝ)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h12 : 12 < δ ^ 3 * q * (t : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 3 * q)).mp ht_ge2
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hln2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h12n : 12 * (1 : ℝ) ≤ δ ^ 3 * q * (t : ℝ) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (le_of_lt h12) (le_of_lt hnpos)
      have h2 := mul_le_mul_of_nonneg_left hn1 (by norm_num : (0 : ℝ) ≤ 12)
      linarith
    have hrew : -c * q * (t : ℝ) * (n : ℝ) = -δ ^ 3 * q * (t : ℝ) * (n : ℝ) / 12 := by
      dsimp only [c]; ring
    linarith
  exact h2exp.trans habs

/-! ## Section 4: Karamata's Inequality, `Lemma 6.5 / 4.3` (`[CK16-E5]`), and Bucket Convexity -/

-- Secant slope of `g` between distinct points `x, y`.
private noncomputable def secSlope (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (g x - g y) / (x - y)

private lemma secSlope_symm (g : ℝ → ℝ) (x y : ℝ) : secSlope g x y = secSlope g y x := by
  unfold secSlope
  by_cases h : x = y
  · subst h; simp
  · have h1 : x - y ≠ 0 := sub_ne_zero.mpr h
    have h2 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]
    ring

private lemma secSlope_le_of_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (hne₁ : x₁ ≠ y₁) (hne₂ : x₂ ≠ y₂) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    secSlope g x₁ y₁ ≤ secSlope g x₂ y₂ := by
  -- Reduce WLOG to `u₁ < v₁`, `u₂ < v₂` with `u₁ ≤ u₂` and `v₁ ≤ v₂`.
  have hord : ∀ {u₁ v₁ u₂ v₂ : ℝ}, 0 ≤ u₁ → 0 ≤ v₁ → 0 ≤ u₂ → 0 ≤ v₂ →
      u₁ < v₁ → u₂ < v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ → secSlope g u₁ v₁ ≤ secSlope g u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ huv₁ huv₂ hu hv
    have hsec_l : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a < b → b < c →
        secSlope g a b ≤ secSlope g a c := by
      intro a b c ha _ hc hab hbc
      rw [secSlope_symm g a b, secSlope_symm g a c]
      exact hg.secant_mono_aux2 ha hc hab hbc
    have hsec_m : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a < b → b < c →
        secSlope g a c ≤ secSlope g b c := by
      intro a b c ha _ hc hab hbc
      rw [secSlope_symm g a c, secSlope_symm g b c]
      exact hg.secant_mono_aux3 ha hc hab hbc
    have hsec_r : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a < b → b < c →
        secSlope g a b ≤ secSlope g b c := fun ha hb hc hab hbc =>
      (hsec_l ha hb hc hab hbc).trans (hsec_m ha hb hc hab hbc)
    by_cases h1 : u₁ = u₂
    · subst h1
      rcases eq_or_lt_of_le hv with rfl | hvlt
      · exact le_rfl
      · exact hsec_l hu₁ hv₁ hv₂ huv₁ hvlt
    · have hult : u₁ < u₂ := lt_of_le_of_ne hu h1
      by_cases h2 : v₁ = v₂
      · subst h2
        exact hsec_m hu₁ hu₂ hv₁ hult huv₂
      · have hvlt : v₁ < v₂ := lt_of_le_of_ne hv h2
        by_cases hcmp : v₁ < u₂
        · exact (hsec_r hu₁ hv₁ hu₂ huv₁ hcmp).trans (hsec_r hv₁ hu₂ hv₂ hcmp huv₂)
        · push Not at hcmp
          rcases eq_or_lt_of_le hcmp with rfl | hlt'
          · exact hsec_r hu₁ hv₁ hv₂ huv₁ huv₂
          · exact (hsec_l hu₁ hv₁ hv₂ huv₁ hvlt).trans (hsec_m hu₁ hu₂ hv₂ hult huv₂)
  rcases lt_or_gt_of_ne hne₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hne₂ with h2 | h2
  · exact hord hx₁ hy₁ hx₂ hy₂ h1 h2 hx hy
  · rw [secSlope_symm g x₂ y₂]
    have hmin : x₁ ≤ y₂ := le_trans (le_of_lt h1) hy
    have hmax : y₁ ≤ x₂ := le_trans hy (le_of_lt h2)
    exact hord hx₁ hy₁ hy₂ hx₂ h1 h2 hmin hmax
  · rw [secSlope_symm g x₁ y₁]
    have hmin : y₁ ≤ x₂ := le_trans (le_of_lt h1) hx
    have hmax : x₁ ≤ y₂ := le_trans hx (le_of_lt h2)
    exact hord hy₁ hx₁ hx₂ hy₂ h1 h2 hmin hmax
  · rw [secSlope_symm g x₁ y₁, secSlope_symm g x₂ y₂]
    exact hord hy₁ hx₁ hy₂ hx₂ h1 h2 hy hx

private lemma karamata_strict_ne {m : Nat} {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    (a b : Fin m → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a) (hb_anti : Antitone b) (hne : ∀ i, a i ≠ b i)
    (hmaj : ∀ k ≤ m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), a i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), b i)
    (hsum : ∑ i : Fin m, a i = ∑ i : Fin m, b i) :
    ∑ i : Fin m, g (a i) ≤ ∑ i : Fin m, g (b i) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · let c : Fin m → ℝ := fun i => secSlope g (a i) (b i)
    have hc_anti : Antitone c := by
      intro i j hij
      exact secSlope_le_of_convex hg (ha0 j) (hb0 j) (ha0 i) (hb0 i) (hne j) (hne i)
        (ha_anti hij) (hb_anti hij)
    let D : Nat → ℝ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), (a i - b i)
    have hD_le : ∀ k ≤ m, D k ≤ 0 := by
      intro k hk
      dsimp only [D]
      rw [Finset.sum_sub_distrib, sub_nonpos]
      exact hmaj k hk
    have hDm : D m = 0 := by
      dsimp only [D]
      have hall : (Finset.univ.filter fun i : Fin m => i.1 < m) = Finset.univ := by
        ext i; simp
      rw [hall, Finset.sum_sub_distrib, hsum, sub_self]
    have hD0 : D 0 = 0 := by simp [D]
    have hD_step : ∀ (i : Fin m), D (i.1 + 1) - D i.1 = a i - b i := by
      intro i
      dsimp only [D]
      have hins : Finset.univ.filter (fun j : Fin m => j.1 < i.1 + 1) =
          insert i (Finset.univ.filter fun j : Fin m => j.1 < i.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr hlt
        · rintro (rfl | hlt) <;> omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin m => j.1 < i.1) := by simp
      rw [hins, Finset.sum_insert hnot]
      ring
    -- Extend `c` to `Nat → ℝ` so summation by parts carries zero dependent-index friction.
    let cExt : Nat → ℝ := fun idx => if h : idx < m then c ⟨idx, h⟩ else 0
    have hcExt_eq : ∀ i : Fin m, cExt i.1 = c i := fun i => by
      dsimp only [cExt]; simp [i.2]
    have hsbp : ∀ k (hk : k ≤ m),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), c i * (a i - b i)) =
          (if k = 0 then 0 else cExt (k - 1) * D k) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 + 1 < k),
            (cExt i.1 - cExt (i.1 + 1)) * D (i.1 + 1) := by
      intro k
      induction k with
      | zero => intro _; simp [D]
      | succ k ih =>
          intro hk
          have hih := ih (Nat.le_of_succ_le hk)
          let last : Fin m := ⟨k, hk⟩
          have hins1 : Finset.univ.filter (fun i : Fin m => i.1 < k + 1) =
              insert last (Finset.univ.filter fun i : Fin m => i.1 < k) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hi
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr hlt
            · rintro (rfl | hlt)
              · exact Nat.lt_succ_self k
              · exact Nat.lt_succ_of_lt hlt
          have hnot1 : last ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by simp [last]
          rw [hins1, Finset.sum_insert hnot1, hih]
          have hstep := hD_step last
          have hlast_val : last.1 = k := rfl
          rw [hlast_val] at hstep
          have hc_last : c last = cExt k := (hcExt_eq last).symm
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : Finset.univ.filter (fun i : Fin m => i.1 + 1 < 1) = ∅ := by
              ext i; simp
            have h0' : Finset.univ.filter (fun i : Fin m => i.1 + 1 < 0) = ∅ := by
              ext i; simp
            rw [h0, h0']
            simp only [Finset.sum_empty, ↓reduceIte, one_ne_zero, Nat.sub_self, add_zero, zero_add]
            rw [hc_last]
            have hD1 : D 1 = a last - b last := by linarith [hD0, hstep]
            rw [hD1]
          · let prev : Fin m := ⟨k - 1, by omega⟩
            have hins2 : Finset.univ.filter (fun i : Fin m => i.1 + 1 < k + 1) =
                insert prev (Finset.univ.filter fun i : Fin m => i.1 + 1 < k) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro hi
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
                · exact Or.inl (Fin.ext (show i.1 = prev.1 by dsimp only [prev]; omega))
                · exact Or.inr hlt
              · rintro (rfl | hlt)
                · dsimp only [prev]; omega
                · exact Nat.lt_succ_of_lt hlt
            have hnot2 : prev ∉ Finset.univ.filter (fun i : Fin m => i.1 + 1 < k) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, prev]; omega
            rw [hins2, Finset.sum_insert hnot2]
            simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
            have hprev_val : prev.1 = k - 1 := rfl
            have hprev_succ : prev.1 + 1 = k := by dsimp only [prev]; omega
            rw [hprev_val, hprev_succ, hc_last]
            have hdist : cExt k * (a last - b last) = cExt k * (D (k + 1) - D k) := by rw [hstep]
            linarith
    have hdiff : ∑ i : Fin m, (g (a i) - g (b i)) ≤ 0 := by
      have hterm : ∀ i : Fin m, g (a i) - g (b i) = c i * (a i - b i) := by
        intro i
        dsimp only [c, secSlope]
        exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (hne i))).symm
      simp_rw [hterm]
      have hall : (Finset.univ.filter fun i : Fin m => i.1 < m) = Finset.univ := by
        ext i; simp
      rw [← hall, hsbp m le_rfl]
      simp only [hm0, ↓reduceIte, hDm, mul_zero, zero_add]
      apply Finset.sum_nonpos
      intro i hi
      have hi_lt : i.1 + 1 < m := (Finset.mem_filter.mp hi).2
      have hcdiff : 0 ≤ cExt i.1 - cExt (i.1 + 1) := by
        rw [hcExt_eq i]
        have hsucc : cExt (i.1 + 1) = c ⟨i.1 + 1, hi_lt⟩ := by dsimp only [cExt]; simp [hi_lt]
        rw [hsucc]
        have hle : i ≤ ⟨i.1 + 1, hi_lt⟩ := Nat.le_succ i.1
        linarith [hc_anti hle]
      exact mul_nonpos_of_nonneg_of_nonpos hcdiff (hD_le (i.1 + 1) (le_of_lt hi_lt))
    rw [Finset.sum_sub_distrib] at hdiff
    linarith

private lemma sum_sdiff_add_sum_inter_local {α : Type*} [DecidableEq α]
    (A S : Finset α) (f : α → ℝ) :
    (∑ i ∈ A \ S, f i) + (∑ i ∈ A ∩ S, f i) = ∑ i ∈ A, f i := by
  have hdisj : Disjoint (A \ S) (A ∩ S) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hun : (A \ S) ∪ (A ∩ S) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [← Finset.sum_union hdisj, hun]

/-- **Zero-Calculus Discrete Karamata's Inequality:**
If `g : ℝ → ℝ` is convex on `[0, ∞)` and `b` majorizes `a` (both nonnegative and nonincreasing,
with equal total sums and `∑_{i < k} a_i ≤ ∑_{i < k} b_i` for all `k`), then
`∑_i g(a_i) ≤ ∑_i g(b_i)`. -/
theorem karamata_inequality {n : Nat} {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    (a b : Fin n → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a) (hb_anti : Antitone b)
    (hmaj : ∀ k ≤ n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), a i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), b i)
    (hsum : ∑ i : Fin n, a i = ∑ i : Fin n, b i) :
    ∑ i : Fin n, g (a i) ≤ ∑ i : Fin n, g (b i) := by
  classical
  -- Filter out coordinates where `a i = b i`, preserving order, partial-sum majorization, and sum diff!
  let S : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ b i
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let a' : Fin S.card → ℝ := fun j => a (e j).1
  let b' : Fin S.card → ℝ := fun j => b (e j).1
  have ha'0 : ∀ j, 0 ≤ a' j := fun j => ha0 (e j).1
  have hb'0 : ∀ j, 0 ≤ b' j := fun j => hb0 (e j).1
  have ha'_anti : Antitone a' := fun i j hij => ha_anti (e.monotone hij)
  have hb'_anti : Antitone b' := fun i j hij => hb_anti (e.monotone hij)
  have hne' : ∀ j, a' j ≠ b' j := fun j => (Finset.mem_filter.mp (e j).2).2
  have hmaj' : ∀ k ≤ S.card,
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.card => j.1 < k), a' j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.card => j.1 < k), b' j := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · let thresh : Nat := (e ⟨k - 1, by omega⟩).1.1 + 1
      have hthresh_le : thresh ≤ n := (e ⟨k - 1, by omega⟩).1.2
      have hsub_eq : ∀ f : Fin n → ℝ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin S.card => j.1 < k), f (e j).1 =
          ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < thresh) ∩ S, f i := by
        intro f
        refine Finset.sum_bij (fun j _ => (e j).1) ?_ ?_ ?_ ?_
        · intro j hj
          have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
          have hjle : j ≤ ⟨k - 1, by omega⟩ := by change j.1 ≤ k - 1; omega
          have hele : (e j).1 ≤ (e ⟨k - 1, by omega⟩).1 := e.monotone hjle
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_of_le hele⟩, (e j).2⟩
        · intro j₁ _ j₂ _ h
          exact e.injective (Subtype.ext h)
        · intro i hi
          rcases Finset.mem_inter.mp hi with ⟨hiT, hiS⟩
          have hilt : i.1 < thresh := (Finset.mem_filter.mp hiT).2
          let j : Fin S.card := e.symm ⟨i, hiS⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [j]⟩
          have hej : (e j).1 = i := by simp [j]
          have hle_val : (e j).1 ≤ (e ⟨k - 1, by omega⟩).1 := by
            rw [hej]; exact Nat.lt_succ_iff.mp hilt
          have hjle : j ≤ ⟨k - 1, by omega⟩ := e.le_iff_le.mp hle_val
          change j.1 < k
          have : j.1 ≤ k - 1 := hjle
          omega
        · intro _ _; rfl
      rw [hsub_eq a, hsub_eq b]
      have hcomp_eq : ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < thresh) \ S, a i =
          ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < thresh) \ S, b i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
        exact hnotS
      have hsplit_a := sum_sdiff_add_sum_inter_local (Finset.univ.filter fun i : Fin n => i.1 < thresh) S a
      have hsplit_b := sum_sdiff_add_sum_inter_local (Finset.univ.filter fun i : Fin n => i.1 < thresh) S b
      have hfull := hmaj thresh hthresh_le
      linarith
  have hsum_eq : ∀ f : Fin n → ℝ, ∑ j : Fin S.card, f (e j).1 = ∑ i ∈ S, f i := by
    intro f
    refine Finset.sum_bij (fun j _ => (e j).1) (fun j _ => (e j).2)
      (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
      (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have hsum' : ∑ j : Fin S.card, a' j = ∑ j : Fin S.card, b' j := by
    rw [hsum_eq a, hsum_eq b]
    have hcomp : ∑ i ∈ Finset.univ \ S, a i = ∑ i ∈ Finset.univ \ S, b i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
      exact hnotS
    have h1 := sum_sdiff_add_sum_inter_local (Finset.univ : Finset (Fin n)) S a
    have h2 := sum_sdiff_add_sum_inter_local (Finset.univ : Finset (Fin n)) S b
    simp only [Finset.univ_inter] at h1 h2
    linarith
  have hkar := karamata_strict_ne hg a' b' ha'0 hb'0 ha'_anti hb'_anti hne' hmaj' hsum'
  have hkar_S : ∑ i ∈ S, g (a i) ≤ ∑ i ∈ S, g (b i) := by
    rw [← hsum_eq (fun i => g (a i)), ← hsum_eq (fun i => g (b i))]
    exact hkar
  have hcomp_g : ∑ i ∈ Finset.univ \ S, g (a i) = ∑ i ∈ Finset.univ \ S, g (b i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
    rw [hnotS]
  have hg1 := sum_sdiff_add_sum_inter_local (Finset.univ : Finset (Fin n)) S (fun i => g (a i))
  have hg2 := sum_sdiff_add_sum_inter_local (Finset.univ : Finset (Fin n)) S (fun i => g (b i))
  simp only [Finset.univ_inter] at hg1 hg2
  linarith

/-- **Cold-P2 `g(0) = 0` Necessity Witness for `Lemma 4.3 / 6.5`:**
Without `g(0) = 0`, `g(x) = x^2 + 10` is convex and nondecreasing on `[0, ∞)`, yet on
`n = 100, t = 2, f = (1, 0, ..., 0)` (`m = 1, r = 1, ℓ = 0`) we get `∑ g(f_i) = 1001 > 11 = 0·g(2) + 1·g(1)`. -/
theorem ck16_lem_4_3_g0_guard_counterexample :
    let g : ℝ → ℝ := fun x => x ^ 2 + 10
    let f : Fin 100 → Nat := fun i => if i.1 = 0 then 1 else 0
    (∑ i : Fin 100, f i = 1) ∧
    (Finset.univ.filter fun i : Fin 100 => f i ≠ 0).card = 1 ∧
    (0 : ℝ) * g 2 + (1 : ℝ) * g 1 < ∑ i : Fin 100, g (f i : ℝ) := by
  intro g f
  refine ⟨by decide, by decide, ?_⟩
  have hsum : ∑ i : Fin 100, g (f i : ℝ) = 1001 := by
    have hterm : ∀ i : Fin 100, g (f i : ℝ) = (if i.1 = 0 then (1 : ℝ) else 0) + 10 := by
      intro i; dsimp only [g, f]; split_ifs <;> norm_num
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin 100, if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
      have hrew : (∑ i : Fin 100, if i.1 = 0 then (1 : ℝ) else 0) =
          ∑ i : Fin 100, if i = (0 : Fin 100) then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i.1 = 0
        · have heq : i = (0 : Fin 100) := Fin.ext h
          simp [heq]
        · have hne : i ≠ (0 : Fin 100) := fun heq => h (congrArg Fin.val heq)
          simp [h, hne]
      rw [hrew, Finset.sum_ite_eq']
      simp
    norm_num [h1]
  rw [hsum]
  dsimp only [g]
  norm_num

-- Sorting helper: for any `f : Fin n → Nat`, there exists a permutation `σ : Equiv.Perm (Fin n)`
-- such that `f ∘ σ` is nonincreasing (`Antitone`).
private lemma exists_perm_antitone {n : Nat} (f : Fin n → Nat) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun i => f (σ i)) := by
  let r : Fin n → Fin n → Prop := fun i j => f j < f i ∨ (f j = f i ∧ i.1 ≤ j.1)
  let : DecidableRel r := fun i j => inferInstanceAs (Decidable (f j < f i ∨ (f j = f i ∧ i.1 ≤ j.1)))
  have : Std.Total r := ⟨fun i j => by dsimp only [r]; omega⟩
  have : IsTrans (Fin n) r := ⟨fun a b c hab hbc => by dsimp only [r] at hab hbc ⊢; omega⟩
  have : Std.Antisymm r := ⟨fun a b hab hba => by dsimp only [r] at hab hba; exact Fin.ext (by omega)⟩
  let L : List (Fin n) := (Finset.univ : Finset (Fin n)).sort r
  have hlen : L.length = n := by
    dsimp only [L]
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  have hnodup : L.Nodup := Finset.sort_nodup (Finset.univ : Finset (Fin n)) r
  let σfun : Fin n → Fin n := fun i => L[i.1]'(by rw [hlen]; exact i.2)
  have hinj : Function.Injective σfun := by
    intro i j hij
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.1, by rw [hlen]; exact i.2⟩) (a₂ := ⟨j.1, by rw [hlen]; exact j.2⟩) hij
    exact Fin.ext (congrArg (fun z : Fin L.length => z.1) hidx)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, ?_⟩
  intro i j hij
  have hpair : L.Pairwise r := Finset.pairwise_sort (Finset.univ : Finset (Fin n)) r
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hr := (List.pairwise_iff_getElem.mp hpair) i.1 j.1
      (by rw [hlen]; exact i.2) (by rw [hlen]; exact j.2) hlt
    dsimp only [r] at hr
    change f (σfun j) ≤ f (σfun i)
    dsimp only [σfun]
    omega

/-- **`CK16 Lemma 6.5 / Lemma 4.3` (Karamata Convexity Shifting, Repaired `[CK16-E5]` + `g(0) = 0`):**
Let `g : ℝ → ℝ` be convex and nondecreasing on `[0, ∞)` with `g(0) = 0`, and `f : Fin n → Nat`
satisfy `∀ i, f i ≤ t` (`t ≥ 2`), `F_1(f) = m`, `F_0(f) ≥ r`, and `m ≤ r t`. Put
`ℓ = ⌈(m - r) / (t - 1)⌉ = (m - r + (t - 2)) / (t - 1)`. Then `ℓ ≤ r` and
`∑_i g(f_i) ≤ ℓ · g(t) + (r - ℓ) · g(1)`.
Explicitly guards the `m = r` (`ℓ = 0`) boundary against `ℓ - 1` underflow. -/
theorem lem_6_5_convex_shift {n t m r : Nat} {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg_mono : MonotoneOn g (Set.Ici 0)) (hg0 : g 0 = 0)
    (ht : 2 ≤ t) (f : Fin n → Nat) (hf_le : ∀ i, f i ≤ t)
    (hm : ∑ i : Fin n, f i = m)
    (hr : r ≤ (Finset.univ.filter fun i : Fin n => f i ≠ 0).card)
    (hmrt : m ≤ r * t) :
    let ℓ : Nat := (m - r + (t - 2)) / (t - 1)
    ℓ ≤ r ∧ ∑ i : Fin n, g (f i : ℝ) ≤ (ℓ : ℝ) * g (t : ℝ) + ((r - ℓ : Nat) : ℝ) * g 1 := by
  intro ℓ
  have hr_le_m : r ≤ m := by
    have h1 : (Finset.univ.filter fun i : Fin n => f i ≠ 0).card ≤ ∑ i : Fin n, f i := by
      calc
        (Finset.univ.filter fun i : Fin n => f i ≠ 0).card
            = ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i ≠ 0), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i ≠ 0), f i :=
            Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, f i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hr_le_n : r ≤ n := by
    have h := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => f i ≠ 0)
    simp only [Fintype.card_fin] at h
    omega
  have hℓ_le_r : ℓ ≤ r := by
    dsimp only [ℓ]
    have hmul : m - r + (t - 2) < (r + 1) * (t - 1) := by
      have : r * (t - 1) = r * t - r := by simpa using Nat.mul_sub_left_distrib r t 1
      have : (r + 1) * (t - 1) = r * (t - 1) + (t - 1) := by ring
      omega
    have hlt := (Nat.div_lt_iff_lt_mul (show 0 < t - 1 by omega)).mpr hmul
    omega
  refine ⟨hℓ_le_r, ?_⟩
  -- `[CK16-E5]` Guard `m = r` (`ℓ = 0`) cleanly to avoid `ℓ - 1` underflow!
  by_cases hmr : m = r
  · have hℓ0 : ℓ = 0 := by
      dsimp only [ℓ]
      rw [hmr, Nat.sub_self, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [hℓ0, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
    have hnz_card : (Finset.univ.filter fun i : Fin n => f i ≠ 0).card = r := by
      have h1 : (Finset.univ.filter fun i : Fin n => f i ≠ 0).card ≤ m := by
        calc
          (Finset.univ.filter fun i : Fin n => f i ≠ 0).card
              = ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i ≠ 0), 1 := by simp
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i ≠ 0), f i :=
              Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : Fin n, f i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = m := hm
      omega
    have hall_le1 : ∀ i : Fin n, f i ≠ 0 → f i = 1 := by
      intro i hi
      by_contra hne1
      have hge2 : 2 ≤ f i := by have := Nat.pos_of_ne_zero hi; omega
      have hsum_gt : r < ∑ j : Fin n, f j := by
        have hnz : i ∈ Finset.univ.filter (fun j : Fin n => f j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have h1 : (Finset.univ.filter fun j : Fin n => f j ≠ 0).card <
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => f j ≠ 0), f j := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_lt_sum (fun j hj => Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2)
            ⟨i, hnz, by omega⟩
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => f j ≠ 0), f j ≤ ∑ j : Fin n, f j :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      omega
    have hsum_eq : ∑ i : Fin n, g (f i : ℝ) = (r : ℝ) * g 1 := by
      have hterm : ∀ i : Fin n, g (f i : ℝ) = if f i ≠ 0 then g 1 else 0 := by
        intro i
        by_cases hi : f i ≠ 0
        · simp [hall_le1 i hi]
        · push Not at hi; simp [hi, hg0]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hnz_card]
    rw [hsum_eq]
  · -- Main branch: `m > r`, hence `1 ≤ ℓ ≤ r ≤ n`.
    have hℓ_pos : 1 ≤ ℓ := by
      dsimp only [ℓ]
      have hge : t - 1 ≤ m - r + (t - 2) := by omega
      exact (Nat.le_div_iff_mul_le (show 0 < t - 1 by omega)).mpr (by omega)
    obtain ⟨σ, hσ_anti⟩ := exists_perm_antitone f
    let aN : Fin n → Nat := fun i => f (σ i)
    have haN_sum : ∑ i : Fin n, aN i = m := by
      rw [Equiv.sum_comp σ f]; exact hm
    have haN_le_t : ∀ i, aN i ≤ t := fun i => hf_le (σ i)
    have haN_nz : r ≤ (Finset.univ.filter fun i : Fin n => aN i ≠ 0).card := by
      have hbij : (Finset.univ.filter fun i : Fin n => aN i ≠ 0).card =
          (Finset.univ.filter fun i : Fin n => f i ≠ 0).card := by
        refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i hi
          exact ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [aN] using (Finset.mem_filter.mp hi).2⟩, by simp⟩
      rw [hbij]; exact hr
    have haN_pos_r : ∀ i : Fin n, i.1 < r → 1 ≤ aN i := by
      intro i hir
      by_contra h0
      have hi0 : aN i = 0 := by omega
      have hsub : Finset.univ.filter (fun j : Fin n => aN j ≠ 0) ⊆
          Finset.univ.filter (fun j : Fin n => j.1 < i.1) := by
        intro j hj
        have hjne : aN j ≠ 0 := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : i ≤ j := by change i.1 ≤ j.1; omega
        have := hσ_anti hle
        change aN j ≤ aN i at this
        omega
      have hcard := Finset.card_le_card hsub
      have hlt : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card ≤ i.1 := by
        let e : { j : Fin n // j.1 < i.1 } → Fin i.1 := fun j => ⟨j.1.1, j.2⟩
        have hinj : Function.Injective e := fun x y h =>
          Subtype.ext (Fin.ext (show x.1.1 = y.1.1 from congrArg (fun z : Fin i.1 => z.1) h))
        have hc := Fintype.card_le_of_injective e hinj
        simpa [Fintype.card_subtype] using hc
      omega
    -- Construct `f*` (`bN`): `t` on `0..ℓ-2`, remainder `mid` at `ℓ-1`, `1` on `ℓ..r-1`, `0` on `r..n-1`.
    have hdiv_lo : (ℓ - 1) * (t - 1) < m - r := by
      dsimp only [ℓ]
      have hlt : (m - r + (t - 2)) / (t - 1) - 1 < (m - r + (t - 2)) / (t - 1) := by omega
      have hmul := Nat.div_mul_le_self (m - r + (t - 2)) (t - 1)
      have hmod := Nat.mod_lt (m - r + (t - 2)) (show 0 < t - 1 by omega)
      have hdm := Nat.div_add_mod (m - r + (t - 2)) (t - 1)
      have h1 : ((m - r + (t - 2)) / (t - 1) - 1) * (t - 1) + (t - 1) =
          ((m - r + (t - 2)) / (t - 1)) * (t - 1) := by
        have := Nat.sub_add_cancel hℓ_pos
        calc
          ((m - r + (t - 2)) / (t - 1) - 1) * (t - 1) + (t - 1)
              = (((m - r + (t - 2)) / (t - 1) - 1) + 1) * (t - 1) := by ring
          _ = ((m - r + (t - 2)) / (t - 1)) * (t - 1) := by rw [this]
      rw [Nat.mul_comm] at hdm
      omega
    have hdiv_hi : m - r ≤ ℓ * (t - 1) := by
      dsimp only [ℓ]
      have hdm := Nat.div_add_mod (m - r + (t - 2)) (t - 1)
      have hmod := Nat.mod_lt (m - r + (t - 2)) (show 0 < t - 1 by omega)
      rw [Nat.mul_comm] at hdm
      omega
    let mid : Nat := m - (ℓ - 1) * t - (r - ℓ)
    have hmid_lo : 1 < mid := by
      dsimp only [mid]
      have h1 : (ℓ - 1) * t = (ℓ - 1) * (t - 1) + (ℓ - 1) := by
        calc
          (ℓ - 1) * t = (ℓ - 1) * ((t - 1) + 1) := by congr 1; omega
          _ = (ℓ - 1) * (t - 1) + (ℓ - 1) := by ring
      omega
    have hmid_hi : mid ≤ t := by
      dsimp only [mid]
      have h1 : ℓ * (t - 1) = (ℓ - 1) * (t - 1) + (t - 1) := by
        calc
          ℓ * (t - 1) = ((ℓ - 1) + 1) * (t - 1) := by rw [Nat.sub_add_cancel hℓ_pos]
          _ = (ℓ - 1) * (t - 1) + (t - 1) := by ring
      have h2 : (ℓ - 1) * t = (ℓ - 1) * (t - 1) + (ℓ - 1) := by
        calc
          (ℓ - 1) * t = (ℓ - 1) * ((t - 1) + 1) := by congr 1; omega
          _ = (ℓ - 1) * (t - 1) + (ℓ - 1) := by ring
      omega
    let bN : Fin n → Nat := fun i =>
      if i.1 < ℓ - 1 then t
      else if i.1 = ℓ - 1 then mid
      else if i.1 < r then 1
      else 0
    have hbN_anti : Antitone bN := by
      intro i j hij
      dsimp only [bN]
      split_ifs <;> omega
    have hcard_lt : ∀ k ≤ n, (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
      intro k hk
      have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k).card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun z : Fin k => z.1) h)
        · intro j _
          exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      simpa using hbij
    have hbN_sum_r : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), bN i = m := by
      have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), bN i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < ℓ - 1), t) +
          mid +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r), 1) := by
        have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r),
            bN i = (if i.1 < ℓ - 1 then t else 0) +
                   (if i.1 = ℓ - 1 then mid else 0) +
                   (if ℓ ≤ i.1 ∧ i.1 < r then 1 else 0) := by
          intro i hi
          have hir : i.1 < r := (Finset.mem_filter.mp hi).2
          dsimp only [bN]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r),
              if i.1 < ℓ - 1 then t else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < ℓ - 1), t := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r),
              if i.1 = ℓ - 1 then mid else 0) = mid := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hsing : ((Finset.univ.filter fun i : Fin n => i.1 < r).filter fun i => i.1 = ℓ - 1) =
              {⟨ℓ - 1, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hsing, Finset.sum_singleton]
        have hs3 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r),
              if ℓ ≤ i.1 ∧ i.1 < r then 1 else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r), 1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hs1, hs2, hs3]
      rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
        hcard_lt (ℓ - 1) (by omega)]
      have hcard_tail : (Finset.univ.filter fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r).card = r - ℓ := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.1 < ℓ)
            (Finset.univ.filter fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hun : (Finset.univ.filter fun i : Fin n => i.1 < ℓ) ∪
            (Finset.univ.filter fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r) =
            Finset.univ.filter fun i : Fin n => i.1 < r := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hun, hcard_lt r hr_le_n, hcard_lt ℓ (by omega)] at hcu
        omega
      rw [hcard_tail]
      have h1 : (ℓ - 1) * t = (ℓ - 1) * (t - 1) + (ℓ - 1) := by
        calc
          (ℓ - 1) * t = (ℓ - 1) * ((t - 1) + 1) := by congr 1; omega
          _ = (ℓ - 1) * (t - 1) + (ℓ - 1) := by ring
      dsimp only [mid]
      omega
    have hbN_sum : ∑ i : Fin n, bN i = m := by
      have hsplit : ∑ i : Fin n, bN i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), bN i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i.1 < r)), bN i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < r) bN).symm
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i.1 < r)), bN i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hge : ¬ (i.1 < r) := (Finset.mem_filter.mp hi).2
        dsimp only [bN]
        split_ifs <;> omega
      rw [hsplit, hbN_sum_r, hzero, add_zero]
    -- Majorization: for every `k ≤ n`, `∑_{i < k} aN i ≤ ∑_{i < k} bN i`.
    have hmajN : ∀ k ≤ n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), aN i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), bN i := by
      intro k hk
      by_cases hk1 : k < ℓ
      · apply Finset.sum_le_sum
        intro i hi
        have hil : i.1 < ℓ - 1 := by have := (Finset.mem_filter.mp hi).2; omega
        simp only [bN, hil, ↓reduceIte]
        exact haN_le_t i
      · by_cases hk2 : r ≤ k
        · have hb_ge : m ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), bN i := by
            rw [← hbN_sum_r]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk2⟩
            · intro _ _ _; exact Nat.zero_le _
          have ha_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), aN i ≤ m := by
            rw [← haN_sum]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          omega
        · -- Middle regime `ℓ ≤ k < r`: tail `k..r-1` has `aN i ≥ 1 = bN i`, so prefix `aN` ≤ prefix `bN`!
          have hkr : k < r := by omega
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.1 < k)
              (Finset.univ.filter fun i : Fin n => k ≤ i.1 ∧ i.1 < r) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          have hun : (Finset.univ.filter fun i : Fin n => i.1 < k) ∪
              (Finset.univ.filter fun i : Fin n => k ≤ i.1 ∧ i.1 < r) =
              Finset.univ.filter fun i : Fin n => i.1 < r := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have htail_ge : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < r), bN i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < r), aN i := by
            apply Finset.sum_le_sum
            intro i hi
            have hki := (Finset.mem_filter.mp hi).2
            have hbi : bN i = 1 := by dsimp only [bN]; split_ifs <;> omega
            rw [hbi]
            exact haN_pos_r i hki.2
          have hsplit_a : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), aN i) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < r), aN i) ≤ m := by
            rw [← Finset.sum_union hdisj, hun, ← haN_sum]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hsplit_b : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), bN i) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < r), bN i) = m := by
            rw [← Finset.sum_union hdisj, hun, hbN_sum_r]
          omega
    -- Apply Karamata's inequality to `aN` and `bN` cast to `ℝ`!
    have hkar := karamata_inequality hg_conv
      (fun i => (aN i : ℝ)) (fun i => (bN i : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (fun _ _ hij => Nat.cast_le.mpr (hσ_anti hij))
      (fun _ _ hij => Nat.cast_le.mpr (hbN_anti hij))
      (fun k hk => by exact_mod_cast hmajN k hk)
      (by
        have h1 : (∑ i : Fin n, (aN i : ℝ)) = (m : ℝ) := by exact_mod_cast haN_sum
        have h2 : (∑ i : Fin n, (bN i : ℝ)) = (m : ℝ) := by exact_mod_cast hbN_sum
        exact h1.trans h2.symm)
    have hperm_eq : ∑ i : Fin n, g (f i : ℝ) = ∑ i : Fin n, g (aN i : ℝ) :=
      (Equiv.sum_comp σ (fun i => g (f i : ℝ))).symm
    have hgb_le : ∑ i : Fin n, g (bN i : ℝ) ≤ (ℓ : ℝ) * g (t : ℝ) + ((r - ℓ : Nat) : ℝ) * g 1 := by
      have hterm : ∀ i : Fin n, g (bN i : ℝ) ≤
          (if i.1 < ℓ then g (t : ℝ) else 0) + (if ℓ ≤ i.1 ∧ i.1 < r then g 1 else 0) := by
        intro i
        dsimp only [bN]
        split_ifs <;> try omega
        · simp
        · exact le_trans (hg_mono (Set.mem_Ici.mpr (Nat.cast_nonneg mid))
            (Set.mem_Ici.mpr (Nat.cast_nonneg t)) (Nat.cast_le.mpr hmid_hi)) (by simp)
        · simp
        · simp [hg0]
      calc
        ∑ i : Fin n, g (bN i : ℝ) ≤ ∑ i : Fin n,
            ((if i.1 < ℓ then g (t : ℝ) else 0) + (if ℓ ≤ i.1 ∧ i.1 < r then g 1 else 0)) :=
          Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin n, if i.1 < ℓ then g (t : ℝ) else 0) +
            (∑ i : Fin n, if ℓ ≤ i.1 ∧ i.1 < r then g 1 else 0) := Finset.sum_add_distrib
        _ = (ℓ : ℝ) * g (t : ℝ) + ((r - ℓ : Nat) : ℝ) * g 1 := by
          rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
            add_zero, add_zero, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            hcard_lt ℓ (by omega)]
          have hcard_tail : (Finset.univ.filter fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r).card = r - ℓ := by
            have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.1 < ℓ)
                (Finset.univ.filter fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              have := (Finset.mem_filter.mp h1).2
              have := (Finset.mem_filter.mp h2).2
              omega
            have hun : (Finset.univ.filter fun i : Fin n => i.1 < ℓ) ∪
                (Finset.univ.filter fun i : Fin n => ℓ ≤ i.1 ∧ i.1 < r) =
                Finset.univ.filter fun i : Fin n => i.1 < r := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hcu := Finset.card_union_of_disjoint hdisj
            rw [hun, hcard_lt r hr_le_n, hcard_lt ℓ (by omega)] at hcu
            omega
          rw [hcard_tail]
    rw [hperm_eq]
    exact hkar.trans hgb_le

/-- **Bucket Convexity Bounds (`k > 1`, `CK16 §4.4` for `Theorem 4.9`):**
For any nonempty bucket `B` of size `β = B.card`, `Q = ∑ j ∈ B, f j`, and `k > 1`:
`β · (Q / β)^k ≤ ∑_{j ∈ B} f_j^k ≤ Q^k = β · (Q / β)^k · β^{k - 1}`. -/
theorem bucket_rpow_gt1_bounds {α : Type*} (B : Finset α) (hB : B.Nonempty)
    (f : α → Nat) {k : ℝ} (hk : 1 < k) :
    let Q : Nat := ∑ j ∈ B, f j
    let S : ℝ := ∑ j ∈ B, if f j = 0 then 0 else (f j : ℝ) ^ k
    (B.card : ℝ) * ((Q : ℝ) / (B.card : ℝ)) ^ k ≤ S ∧
    S ≤ (B.card : ℝ) * ((Q : ℝ) / (B.card : ℝ)) ^ k * (B.card : ℝ) ^ (k - 1) := by
  intro Q S
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hQcast : (Q : ℝ) = ∑ j ∈ B, (f j : ℝ) := Nat.cast_sum _ _
  have hS_eq : S = ∑ j ∈ B, (f j : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : f j = 0
    · simp [h0, Real.zero_rpow (by linarith : k ≠ 0)]
    · simp [h0]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) :=
    convexOn_rpow (le_of_lt hk)
  have hlo : (B.card : ℝ) * ((Q : ℝ) / (B.card : ℝ)) ^ k ≤ S := by
    have hjens := hconv.map_sum_le (t := B) (w := fun _ => (1 : ℝ) / (B.card : ℝ))
      (p := fun j => (f j : ℝ)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hBpos])
      (fun j _ => Set.mem_Ici.mpr (Nat.cast_nonneg (f j)))
    simp only [smul_eq_mul] at hjens
    have hlhs : ∑ j ∈ B, (1 / (B.card : ℝ)) * (f j : ℝ) = (Q : ℝ) / (B.card : ℝ) := by
      rw [← Finset.mul_sum, ← hQcast, one_div, inv_mul_eq_div]
    have hrhs : ∑ j ∈ B, (1 / (B.card : ℝ)) * (f j : ℝ) ^ k = S / (B.card : ℝ) := by
      rw [← Finset.mul_sum, ← hS_eq, one_div, inv_mul_eq_div]
    rw [hlhs, hrhs, le_div_iff₀ hBpos] at hjens
    linarith
  have hhi : S ≤ (B.card : ℝ) * ((Q : ℝ) / (B.card : ℝ)) ^ k * (B.card : ℝ) ^ (k - 1) := by
    have hrhs_eq : (B.card : ℝ) * ((Q : ℝ) / (B.card : ℝ)) ^ k * (B.card : ℝ) ^ (k - 1) = (Q : ℝ) ^ k := by
      rw [Real.div_rpow (Nat.cast_nonneg Q) (le_of_lt hBpos)]
      have hB1 : (B.card : ℝ) * (B.card : ℝ) ^ (k - 1) = (B.card : ℝ) ^ k := by
        calc
          (B.card : ℝ) * (B.card : ℝ) ^ (k - 1)
              = (B.card : ℝ) ^ (1 : ℝ) * (B.card : ℝ) ^ (k - 1) := by rw [Real.rpow_one]
          _ = (B.card : ℝ) ^ (1 + (k - 1)) := (Real.rpow_add hBpos _ _).symm
          _ = (B.card : ℝ) ^ k := by ring_nf
      calc
        (B.card : ℝ) * ((Q : ℝ) ^ k / (B.card : ℝ) ^ k) * (B.card : ℝ) ^ (k - 1)
            = ((B.card : ℝ) * (B.card : ℝ) ^ (k - 1)) * ((Q : ℝ) ^ k / (B.card : ℝ) ^ k) := by ring
        _ = (B.card : ℝ) ^ k * ((Q : ℝ) ^ k / (B.card : ℝ) ^ k) := by rw [hB1]
        _ = (Q : ℝ) ^ k := mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hBpos k))
    rw [hrhs_eq, hS_eq]
    by_cases hQ0 : Q = 0
    · have hall0 : ∀ j ∈ B, f j = 0 := fun j hj =>
        Nat.eq_zero_of_le_zero (by rw [← hQ0]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
      have h0 : ∑ j ∈ B, (f j : ℝ) ^ k = 0 := Finset.sum_eq_zero fun j hj => by
        rw [hall0 j hj, Nat.cast_zero, Real.zero_rpow (by linarith)]
      rw [h0, hQ0, Nat.cast_zero, Real.zero_rpow (by linarith)]
    · have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
      have hterm : ∀ j ∈ B, (f j : ℝ) ^ k ≤ (f j : ℝ) * (Q : ℝ) ^ (k - 1) := by
        intro j hj
        by_cases hj0 : f j = 0
        · simp [hj0, Real.zero_rpow (by linarith : k ≠ 0)]
        · have hjpos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
          have hjleQ : (f j : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
          have hpow := Real.rpow_le_rpow (le_of_lt hjpos) hjleQ (show 0 ≤ k - 1 by linarith)
          calc
            (f j : ℝ) ^ k = (f j : ℝ) ^ (1 + (k - 1)) := by ring_nf
            _ = (f j : ℝ) * (f j : ℝ) ^ (k - 1) := by rw [Real.rpow_add hjpos, Real.rpow_one]
            _ ≤ (f j : ℝ) * (Q : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left hpow (le_of_lt hjpos)
      calc
        ∑ j ∈ B, (f j : ℝ) ^ k ≤ ∑ j ∈ B, (f j : ℝ) * (Q : ℝ) ^ (k - 1) := Finset.sum_le_sum hterm
        _ = (Q : ℝ) * (Q : ℝ) ^ (k - 1) := by rw [← Finset.sum_mul, ← hQcast]
        _ = (Q : ℝ) ^ k := by
          calc
            (Q : ℝ) * (Q : ℝ) ^ (k - 1) = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ (k - 1) := by rw [Real.rpow_one]
            _ = (Q : ℝ) ^ (1 + (k - 1)) := (Real.rpow_add hQpos _ _).symm
            _ = (Q : ℝ) ^ k := by ring_nf
  exact ⟨hlo, hhi⟩

/-- **Bucket Concavity Bounds (`0 < k < 1`, `CK16 §4.4` for `Theorem 4.9`):**
For any nonempty bucket `B` of size `β = B.card`, `Q = ∑ j ∈ B, f j`, and `0 < k < 1`:
`Q^k ≤ ∑_{j ∈ B} f_j^k ≤ Q^k · β^{1 - k}`. -/
theorem bucket_rpow_lt1_bounds {α : Type*} (B : Finset α) (hB : B.Nonempty)
    (f : α → Nat) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let Q : Nat := ∑ j ∈ B, f j
    let S : ℝ := ∑ j ∈ B, if f j = 0 then 0 else (f j : ℝ) ^ k
    (Q : ℝ) ^ k ≤ S ∧ S ≤ (Q : ℝ) ^ k * (B.card : ℝ) ^ (1 - k) := by
  intro Q S
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hQcast : (Q : ℝ) = ∑ j ∈ B, (f j : ℝ) := Nat.cast_sum _ _
  have hS_eq : S = ∑ j ∈ B, (f j : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : f j = 0
    · simp [h0, Real.zero_rpow (by linarith : k ≠ 0)]
    · simp [h0]
  have hlo : (Q : ℝ) ^ k ≤ S := by
    rw [hS_eq]
    by_cases hQ0 : Q = 0
    · rw [hQ0, Nat.cast_zero, Real.zero_rpow (by linarith)]
      exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) k
    · have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
      have hterm : ∀ j ∈ B, (f j : ℝ) * (Q : ℝ) ^ (k - 1) ≤ (f j : ℝ) ^ k := by
        intro j hj
        by_cases hj0 : f j = 0
        · simp [hj0, Real.zero_rpow (by linarith : k ≠ 0)]
        · have hjpos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
          have hjleQ : (f j : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
          have hpow : (Q : ℝ) ^ (k - 1) ≤ (f j : ℝ) ^ (k - 1) := by
            have h1 := Real.rpow_le_rpow (le_of_lt hjpos) hjleQ (show 0 ≤ 1 - k by linarith)
            have hinv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hjpos (1 - k)) h1
            have hneg : ∀ x : ℝ, 0 < x → x ^ (k - 1) = 1 / x ^ (1 - k) := fun x hx => by
              rw [one_div, ← Real.rpow_neg (le_of_lt hx)]; congr 1; ring
            rw [hneg (Q : ℝ) hQpos, hneg (f j : ℝ) hjpos]
            exact hinv
          calc
            (f j : ℝ) * (Q : ℝ) ^ (k - 1) ≤ (f j : ℝ) * (f j : ℝ) ^ (k - 1) :=
              mul_le_mul_of_nonneg_left hpow (le_of_lt hjpos)
            _ = (f j : ℝ) ^ k := by
              calc
                (f j : ℝ) * (f j : ℝ) ^ (k - 1)
                    = (f j : ℝ) ^ (1 : ℝ) * (f j : ℝ) ^ (k - 1) := by rw [Real.rpow_one]
                _ = (f j : ℝ) ^ (1 + (k - 1)) := (Real.rpow_add hjpos _ _).symm
                _ = (f j : ℝ) ^ k := by ring_nf
      calc
        (Q : ℝ) ^ k = (Q : ℝ) * (Q : ℝ) ^ (k - 1) := by
          calc
            (Q : ℝ) ^ k = (Q : ℝ) ^ (1 + (k - 1)) := by ring_nf
            _ = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ (k - 1) := Real.rpow_add hQpos _ _
            _ = (Q : ℝ) * (Q : ℝ) ^ (k - 1) := by rw [Real.rpow_one]
        _ = ∑ j ∈ B, (f j : ℝ) * (Q : ℝ) ^ (k - 1) := by rw [← Finset.sum_mul, ← hQcast]
        _ ≤ ∑ j ∈ B, (f j : ℝ) ^ k := Finset.sum_le_sum hterm
  have hhi : S ≤ (Q : ℝ) ^ k * (B.card : ℝ) ^ (1 - k) := by
    -- Apply Jensen to the convex function `y ↦ y ^ (1 / k)` (`1 / k > 1`) on `y_j = f_j ^ k`.
    have hp_ge1 : (1 : ℝ) ≤ 1 / k := (one_le_div hk0).mpr (le_of_lt hk1)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => y ^ (1 / k)) := convexOn_rpow hp_ge1
    have hjens := hconv.map_sum_le (t := B) (w := fun _ => (1 : ℝ) / (B.card : ℝ))
      (p := fun j => (f j : ℝ) ^ k) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hBpos])
      (fun j _ => Set.mem_Ici.mpr (Real.rpow_nonneg (Nat.cast_nonneg (f j)) k))
    simp only [smul_eq_mul] at hjens
    have hlhs : ∑ j ∈ B, (1 / (B.card : ℝ)) * (f j : ℝ) ^ k = S / (B.card : ℝ) := by
      rw [← Finset.mul_sum, ← hS_eq, one_div, inv_mul_eq_div]
    have hrhs : ∑ j ∈ B, (1 / (B.card : ℝ)) * ((f j : ℝ) ^ k) ^ (1 / k) = (Q : ℝ) / (B.card : ℝ) := by
      have hterm : ∀ j ∈ B, ((f j : ℝ) ^ k) ^ (1 / k) = (f j : ℝ) := fun j _ => by
        rw [← Real.rpow_mul (Nat.cast_nonneg (f j)), mul_one_div_cancel (ne_of_gt hk0), Real.rpow_one]
      have hrew : ∑ j ∈ B, (1 / (B.card : ℝ)) * ((f j : ℝ) ^ k) ^ (1 / k) =
          ∑ j ∈ B, (1 / (B.card : ℝ)) * (f j : ℝ) :=
        Finset.sum_congr rfl fun j hj => by rw [hterm j hj]
      rw [hrew, ← Finset.mul_sum, ← hQcast, one_div, inv_mul_eq_div]
    rw [hlhs, hrhs] at hjens
    have hS_nn : 0 ≤ S := by
      rw [hS_eq]; exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) k
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hS_nn (le_of_lt hBpos)) (1 / k))
      hjens (le_of_lt hk0)
    rw [← Real.rpow_mul (div_nonneg hS_nn (le_of_lt hBpos)),
      one_div_mul_cancel (ne_of_gt hk0), Real.rpow_one, div_le_iff₀ hBpos] at hpow
    have heq : ((Q : ℝ) / (B.card : ℝ)) ^ k * (B.card : ℝ) = (Q : ℝ) ^ k * (B.card : ℝ) ^ (1 - k) := by
      rw [Real.div_rpow (Nat.cast_nonneg Q) (le_of_lt hBpos)]
      have hB1 : (B.card : ℝ) / (B.card : ℝ) ^ k = (B.card : ℝ) ^ (1 - k) := by
        calc
          (B.card : ℝ) / (B.card : ℝ) ^ k = (B.card : ℝ) ^ (1 : ℝ) / (B.card : ℝ) ^ k := by
            rw [Real.rpow_one]
          _ = (B.card : ℝ) ^ (1 - k) := (Real.rpow_sub hBpos _ _).symm
      calc
        (Q : ℝ) ^ k / (B.card : ℝ) ^ k * (B.card : ℝ)
            = (Q : ℝ) ^ k * ((B.card : ℝ) / (B.card : ℝ) ^ k) := by ring
        _ = (Q : ℝ) ^ k * (B.card : ℝ) ^ (1 - k) := by rw [hB1]
    linarith
  exact ⟨hlo, hhi⟩

/-- **Bucket `F_0` Presence-Bit Bounds (`k = 0`, `CK16 §4.4` for `Theorem 4.9`):**
For any bucket `B` of size `β = B.card` and `Q = ∑ j ∈ B, f j`:
`1_{Q > 0} ≤ |{j ∈ B | f j ≠ 0}| ≤ β · 1_{Q > 0}`. -/
theorem bucket_f0_bounds {α : Type*} [DecidableEq α] (B : Finset α) (f : α → Nat) :
    let Q : Nat := ∑ j ∈ B, f j
    let nz : Nat := (B.filter fun j => f j ≠ 0).card
    (if Q = 0 then 0 else 1) ≤ nz ∧ nz ≤ B.card * (if Q = 0 then 0 else 1) := by
  intro Q nz
  by_cases hQ0 : Q = 0
  · have hnz0 : nz = 0 := by
      dsimp only [nz]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      push Not
      exact Nat.eq_zero_of_le_zero (by rw [← hQ0]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    simp [hQ0, hnz0]
  · have hex : ∃ j ∈ B, f j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ0 (Finset.sum_eq_zero hall)
    rcases hex with ⟨j₀, hj₀B, hj₀ne⟩
    have hpos : 1 ≤ nz := Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨hj₀B, hj₀ne⟩⟩
    have hle : nz ≤ B.card := Finset.card_filter_le B _
    simp [hQ0, hpos, hle]

/-! ## Section 5: Matrix Row Marginalization, Separating-Matrix Existence & Entropy Chain Rule -/

/-- Product Bernoulli(`q`) distribution on `M × n` binary matrices `R : Fin M → Fin n → Bool`. -/
def matProb {M n : Nat} (q : ℝ) (R : Fin M → Fin n → Bool) : ℝ :=
  prodDistOf (prodBernProb q) R

/-- `matProb q` is nonnegative for `q ∈ [0, 1]`. -/
theorem matProb_nonneg {M n : Nat} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (R : Fin M → Fin n → Bool) : 0 ≤ matProb q R :=
  prodDistOf_nonneg (prodBernProb_nonneg hq0 hq1) R

/-- `matProb q` sums to `1` over all `M × n` binary matrices. -/
theorem sum_matProb_eq_one {M n : Nat} (q : ℝ) :
    ∑ R : Fin M → Fin n → Bool, matProb q R = 1 :=
  sum_prodDistOf_eq_one (sum_prodBernProb_eq_one q)

private lemma prodDist_marginal_subset {M : Nat} {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hsum : ∑ x : Ω, μ x = 1) (S : Finset (Fin M))
    (P : ((i : S) → Ω) → Prop) :
    probEvent (prodDistOf μ) (fun R : Fin M → Ω => P (fun i : S => R i.1)) =
      probEvent (fun R : (i : S) → Ω => ∏ i : S, μ (R i)) P := by
  classical
  let e : (Fin M → Ω) ≃ (((i : S) → Ω) × ((j : { j : Fin M // j ∉ S }) → Ω)) :=
    { toFun := fun R => (fun i => R i.1, fun j => R j.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun R => by funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext i; simp [i.2]
        · funext j; simp [j.2] }
  have hwt : ∀ R : Fin M → Ω,
      prodDistOf μ R = (∏ i : S, μ (R i.1)) * (∏ j : { j : Fin M // j ∉ S }, μ (R j.1)) := by
    intro R
    unfold prodDistOf
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin M => i ∈ S)]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun _ _ => rfl)
  unfold probEvent
  have hreidx : (∑ R : Fin M → Ω, if P (fun i : S => R i.1) then prodDistOf μ R else 0) =
      ∑ p : ((i : S) → Ω) × ((j : { j : Fin M // j ∉ S }) → Ω),
        if P p.1 then (∏ i : S, μ (p.1 i)) * (∏ j : { j : Fin M // j ∉ S }, μ (p.2 j)) else 0 := by
    refine Fintype.sum_equiv e _ _ fun R => ?_
    rw [hwt R]; rfl
  rw [hreidx, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R₁ _ => ?_
  by_cases hP : P R₁
  · simp only [hP, ↓reduceIte]
    rw [← Finset.mul_sum]
    have hcomp1 : ∑ R₂ : (j : { j : Fin M // j ∉ S }) → Ω, ∏ j : { j : Fin M // j ∉ S }, μ (R₂ j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : { j : Fin M // j ∉ S }) (x : Ω) => μ x)]
      simp [hsum]
    rw [hcomp1, mul_one]
  · simp [hP]

/-- **Single-Row Marginalization:** Under `matProb q`, any fixed row `R r₀` has exact marginal
distribution `prodBernProb q`. -/
theorem matProb_single_row {M n : Nat} (q : ℝ) (r₀ : Fin M) (P : (Fin n → Bool) → Prop) :
    probEvent (matProb q) (fun R : Fin M → Fin n → Bool => P (R r₀)) =
      probEvent (prodBernProb q) P := by
  classical
  let S : Finset (Fin M) := {r₀}
  have h1 := prodDist_marginal_subset (prodBernProb q) (sum_prodBernProb_eq_one q) S
    (fun f : (i : S) → (Fin n → Bool) => P (f ⟨r₀, Finset.mem_singleton_self r₀⟩))
  change probEvent (prodDistOf (prodBernProb q)) (fun R : Fin M → Fin n → Bool => P (R r₀)) = _
  rw [h1]
  let e : ((i : S) → (Fin n → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun f => f ⟨r₀, Finset.mem_singleton_self r₀⟩
      invFun := fun v _ => v
      left_inv := fun f => by
        funext ⟨i, hi⟩
        have heq : i = r₀ := Finset.mem_singleton.mp hi
        subst heq; rfl
      right_inv := fun _ => rfl }
  unfold probEvent
  refine Fintype.sum_equiv e _ _ fun f => ?_
  have hprod : (∏ i : S, prodBernProb q (f i)) = prodBernProb q (e f) := by
    have huniv : (Finset.univ : Finset S) = {⟨r₀, Finset.mem_singleton_self r₀⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
      exact Finset.mem_singleton.mp hi
    rw [huniv, Finset.prod_singleton]; rfl
  dsimp only; rw [hprod]; rfl

/-- **`t`-Distinct-Rows Marginalization:** Under `matProb q`, for any injective `idx : Fin t → Fin M`,
the transposed `n × t` submatrix `(j, i) ↦ R (idx i) j` has exact marginal distribution
`prodDistOf (prodBernProb q)` on `Fin n → Fin t → Bool`. -/
theorem matProb_distinct_rows {M n t : Nat} (q : ℝ) (idx : Fin t → Fin M)
    (hinj : Function.Injective idx) (Q : (Fin n → Fin t → Bool) → Prop) :
    probEvent (matProb q) (fun R : Fin M → Fin n → Bool => Q (fun j i => R (idx i) j)) =
      probEvent (prodDistOf (prodBernProb q)) Q := by
  classical
  let S : Finset (Fin M) := Finset.univ.image idx
  have hmem : ∀ i : Fin t, idx i ∈ S := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have h1 := prodDist_marginal_subset (prodBernProb q) (sum_prodBernProb_eq_one q) S
    (fun f : (r : S) → (Fin n → Bool) => Q (fun j i => f ⟨idx i, hmem i⟩ j))
  change probEvent (prodDistOf (prodBernProb q))
    (fun R : Fin M → Fin n → Bool => Q (fun j i => R (idx i) j)) = _
  rw [h1]
  let eIdx : Fin t ≃ S :=
    Equiv.ofBijective (fun i => ⟨idx i, hmem i⟩)
      ⟨fun _ _ h => hinj (congrArg Subtype.val h),
       fun ⟨r, hr⟩ => by rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  let e : ((r : S) → (Fin n → Bool)) ≃ (Fin n → Fin t → Bool) :=
    { toFun := fun f j i => f ⟨idx i, hmem i⟩ j
      invFun := fun g r j => g j (eIdx.symm r)
      left_inv := fun f => by
        funext r j
        have h : (⟨idx (eIdx.symm r), hmem (eIdx.symm r)⟩ : S) = r := eIdx.apply_symm_apply r
        change f (⟨idx (eIdx.symm r), hmem (eIdx.symm r)⟩ : S) j = f r j
        rw [h]
      right_inv := fun g => by
        funext j i
        have h : eIdx.symm ⟨idx i, hmem i⟩ = i := eIdx.symm_apply_apply i
        change g j (eIdx.symm ⟨idx i, hmem i⟩) = g j i
        rw [h] }
  unfold probEvent
  refine Fintype.sum_equiv e _ _ fun f => ?_
  have hwt : (∏ r : S, prodBernProb q (f r)) = prodDistOf (prodBernProb q) (e f) := by
    unfold prodDistOf prodBernProb
    have hre : (∏ r : S, ∏ j : Fin n, bernWeight q (f r j)) =
        ∏ i : Fin t, ∏ j : Fin n, bernWeight q (f ⟨idx i, hmem i⟩ j) :=
      (Fintype.prod_equiv eIdx
        (fun i : Fin t => ∏ j : Fin n, bernWeight q (f ⟨idx i, hmem i⟩ j))
        (fun r : S => ∏ j : Fin n, bernWeight q (f r j)) fun _ => rfl).symm
    rw [hre, Finset.prod_comm]; rfl
  dsimp only; rw [hwt]; rfl

private lemma two_pow_mul_exp_lt_half_core {N : Nat} {a : ℝ}
    (h : ((N + 1 : Nat) : ℝ) * Real.log 2 < a) :
    (2 : ℝ) ^ N * Real.exp (-a) < 1 / 2 := by
  have h1 : (2 : ℝ) ^ (N + 1) = Real.exp (((N + 1 : Nat) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp := Real.exp_lt_exp.mpr (show ((N + 1 : Nat) : ℝ) * Real.log 2 - a < 0 by linarith)
  rw [Real.exp_zero, Real.exp_sub, ← h1] at hexp
  rw [Real.exp_neg]
  have hrew : (2 : ℝ) ^ (N + 1) / Real.exp a = 2 * ((2 : ℝ) ^ N * (Real.exp a)⁻¹) := by
    rw [div_eq_mul_inv, pow_succ]; ring
  linarith

/-- **Probabilistic Existence of Separating Binary Matrices (`CK16 §§4.2–4.3`):**
Given single-row failure tail `Pr[Bad₁] ≤ exp(-a₁)` and `t`-distinct-rows failure tail
`Pr[Bad₂] ≤ exp(-a₂)` with `(N + 1) ln 2 < a₁` and `(N t + 1) ln 2 < a₂`, there exists a
deterministic matrix `R : Fin (2 ^ N) → Fin n → Bool` avoiding `Bad₁` on every row and avoiding
`Bad₂` on every `t`-tuple of distinct rows. -/
theorem exists_separating_matrix_of_tails {n t N : Nat} {q a₁ a₂ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P₁ : (Fin n → Bool) → Prop) (P₂ : (Fin n → Fin t → Bool) → Prop)
    (hP₁ : probEvent (prodBernProb q) P₁ ≤ Real.exp (-a₁))
    (hP₂ : probEvent (prodDistOf (prodBernProb q)) P₂ ≤ Real.exp (-a₂))
    (ha₁ : ((N + 1 : Nat) : ℝ) * Real.log 2 < a₁)
    (ha₂ : ((N * t + 1 : Nat) : ℝ) * Real.log 2 < a₂) :
    ∃ R : Fin (2 ^ N) → Fin n → Bool,
      (∀ r : Fin (2 ^ N), ¬ P₁ (R r)) ∧
      (∀ idx : Fin t → Fin (2 ^ N), Function.Injective idx → ¬ P₂ (fun j i => R (idx i) j)) := by
  classical
  let M : Nat := 2 ^ N
  let Bad₁ : (Fin M → Fin n → Bool) → Prop := fun R => ∃ r : Fin M, P₁ (R r)
  let Bad₂ : (Fin M → Fin n → Bool) → Prop :=
    fun R => ∃ idx : Fin t → Fin M, Function.Injective idx ∧ P₂ (fun j i => R (idx i) j)
  have hPr1 : probEvent (matProb q) Bad₁ < 1 / 2 := by
    have hsub : probEvent (matProb q) Bad₁ ≤
        ∑ r : Fin M, probEvent (matProb q) (fun R => P₁ (R r)) :=
      (probEvent_mono (matProb_nonneg hq0 hq1)
        (fun _ ⟨r, hr⟩ => ⟨r, Finset.mem_univ r, hr⟩)).trans
        (probEvent_exists_le_sum (matProb_nonneg hq0 hq1) Finset.univ (fun r R => P₁ (R r)))
    have hsum : probEvent (matProb q) Bad₁ ≤ (2 : ℝ) ^ N * Real.exp (-a₁) := by
      calc
        probEvent (matProb q) Bad₁ ≤ ∑ _r : Fin M, Real.exp (-a₁) :=
          hsub.trans (Finset.sum_le_sum fun r _ => by rw [matProb_single_row]; exact hP₁)
        _ = (2 : ℝ) ^ N * Real.exp (-a₁) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [M]
    exact lt_of_le_of_lt hsum (two_pow_mul_exp_lt_half_core ha₁)
  have hPr2 : probEvent (matProb q) Bad₂ < 1 / 2 := by
    let InjIdx : Finset (Fin t → Fin M) := Finset.univ.filter Function.Injective
    have hsub : probEvent (matProb q) Bad₂ ≤
        ∑ idx ∈ InjIdx, probEvent (matProb q) (fun R => P₂ (fun j i => R (idx i) j)) :=
      (probEvent_mono (matProb_nonneg hq0 hq1)
        (fun _ ⟨idx, hinj, h⟩ => ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, h⟩)).trans
        (probEvent_exists_le_sum (matProb_nonneg hq0 hq1) InjIdx
          (fun idx R => P₂ (fun j i => R (idx i) j)))
    have hcard : (InjIdx.card : ℝ) ≤ (2 : ℝ) ^ (N * t) := by
      have h1 : InjIdx.card ≤ Fintype.card (Fin t → Fin M) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin t → Fin M) = 2 ^ (N * t) := by simp [M, Fintype.card_pi, ← pow_mul]
      rw [h2] at h1; exact_mod_cast h1
    have hsum : probEvent (matProb q) Bad₂ ≤ (2 : ℝ) ^ (N * t) * Real.exp (-a₂) := by
      calc
        probEvent (matProb q) Bad₂ ≤ ∑ _idx ∈ InjIdx, Real.exp (-a₂) :=
          hsub.trans (Finset.sum_le_sum fun idx hidx => by
            rw [matProb_distinct_rows q idx (Finset.mem_filter.mp hidx).2]; exact hP₂)
        _ = (InjIdx.card : ℝ) * Real.exp (-a₂) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (N * t) * Real.exp (-a₂) :=
          mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
    exact lt_of_le_of_lt hsum (two_pow_mul_exp_lt_half_core ha₂)
  have hlt1 : probEvent (matProb q) (fun R => ¬ (¬ Bad₁ R ∧ ¬ Bad₂ R)) < 1 := by
    have h1 := probEvent_mono (matProb_nonneg hq0 hq1)
      (P := fun R => ¬ (¬ Bad₁ R ∧ ¬ Bad₂ R)) (Q := fun R => Bad₁ R ∨ Bad₂ R) (fun _ h => by tauto)
    have h2 := probEvent_or_le (matProb_nonneg hq0 hq1) Bad₁ Bad₂
    linarith
  obtain ⟨R, hG1, hG2⟩ := exists_of_probEvent_not_lt_one (matProb_nonneg hq0 hq1)
    (sum_matProb_eq_one q) hlt1
  dsimp only [Bad₁, Bad₂] at hG1 hG2
  push Not at hG1 hG2
  exact ⟨R, hG1, hG2⟩

/-- Binary entropy function `H_2(x) = -x log₂ x - (1 - x) log₂(1 - x)` on `(0, 1)` (extended by `0`). -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0 else -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- Every frequency vector on `Fin n` (`n ≥ 1`) satisfies `0 ≤ empEntropy f ≤ log₂ n`. -/
theorem empEntropy_le_logb {n : Nat} (hn : 1 ≤ n) (f : Fin n → Nat) :
    0 ≤ empEntropy f ∧ empEntropy f ≤ Real.logb 2 (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  unfold empEntropy
  set M : Nat := ∑ j : Fin n, f j
  by_cases hM0 : M = 0
  · simp [hM0, hlogn_nn]
  · simp only [hM0, ↓reduceIte]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => empEntropy_term_nonneg f j)
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hterm : ∀ j : Fin n,
          (if f j = 0 then (0 : ℝ) else (f j : ℝ) * Real.logb 2 ((M : ℝ) / (f j : ℝ))) ≤
          (f j : ℝ) * Real.logb 2 (n : ℝ) + ((M : ℝ) / (n : ℝ) - (f j : ℝ)) / Real.log 2 := by
        intro j
        by_cases hj : f j = 0
        · simp only [hj, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, sub_zero]; positivity
        · simp only [hj, ↓reduceIte]
          have hjpos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
          have hln := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / ((n : ℝ) * (f j : ℝ)) by positivity)
          have hlog_split : Real.logb 2 ((M : ℝ) / (f j : ℝ)) =
              Real.logb 2 (n : ℝ) + Real.log ((M : ℝ) / ((n : ℝ) * (f j : ℝ))) / Real.log 2 := by
            rw [Real.logb, Real.logb, Real.log_div (ne_of_gt hMpos) (ne_of_gt hjpos),
              Real.log_div (ne_of_gt hMpos) (by positivity),
              Real.log_mul (ne_of_gt hnpos) (ne_of_gt hjpos)]
            field_simp [ne_of_gt hlog2_pos]; ring
          rw [hlog_split, mul_add]
          have hmul := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hln (le_of_lt hlog2_pos)) (le_of_lt hjpos)
          have hsimp : (f j : ℝ) * (((M : ℝ) / ((n : ℝ) * (f j : ℝ)) - 1) / Real.log 2) =
              ((M : ℝ) / (n : ℝ) - (f j : ℝ)) / Real.log 2 := by
            field_simp [ne_of_gt hjpos, ne_of_gt hnpos, ne_of_gt hlog2_pos]
          linarith
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hMcast : (∑ j : Fin n, (f j : ℝ)) = (M : ℝ) := (Nat.cast_sum _ _).symm
      rw [hMcast, mul_div_cancel₀ _ (ne_of_gt hnpos), sub_self, zero_div, add_zero] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (M : ℝ))
      have hcancel : (1 / (M : ℝ)) * ((M : ℝ) * Real.logb 2 (n : ℝ)) = Real.logb 2 (n : ℝ) := by
        field_simp [ne_of_gt hMpos]
      linarith

/-- **Entropy Chain Rule for Splitting Out Coordinate `M₀`:**
If `f : Fin n → Nat` has total mass `m = ∑ f_j > 0`, `0 < f M₀ < m`, and `γ = f M₀ / m`, then
`empEntropy f = binEntropy γ + (1 - γ) * empEntropy (fun j => if j = M₀ then 0 else f j)`. -/
theorem empEntropy_chain_rule {n : Nat} (f : Fin n → Nat) (M₀ : Fin n)
    (hpos : 0 < f M₀) (hlt : f M₀ < ∑ j : Fin n, f j) :
    let m : Nat := ∑ j : Fin n, f j
    let γ : ℝ := (f M₀ : ℝ) / (m : ℝ)
    empEntropy f = binEntropy γ + (1 - γ) * empEntropy (fun j => if j = M₀ then 0 else f j) := by
  intro m γ
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfpos : (0 : ℝ) < (f M₀ : ℝ) := by exact_mod_cast hpos
  have hfne : f M₀ ≠ 0 := by omega
  let f' : Fin n → Nat := fun j => if j = M₀ then 0 else f j
  let m' : Nat := ∑ j : Fin n, f' j
  have hm'_eq : m' = m - f M₀ := by
    have hsplit : ∑ j : Fin n, f j = f M₀ + ∑ j : Fin n, f' j := by
      have h1 : ∀ j : Fin n, f j = (if j = M₀ then f M₀ else 0) + f' j := fun j => by
        dsimp only [f']; by_cases hj : j = M₀ <;> simp [hj]
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h1 j
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    omega
  have hm'_pos : 0 < m' := by omega
  have hm'_ne : m' ≠ 0 := by omega
  have hm'_r : (m' : ℝ) = (m : ℝ) - (f M₀ : ℝ) := by rw [hm'_eq, Nat.cast_sub (le_of_lt hlt)]
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  have hγ0 : 0 < γ := div_pos hfpos hmpos
  have hγ1 : γ < 1 := (div_lt_one hmpos).mpr (by exact_mod_cast hlt)
  have h1γ : 1 - γ = (m' : ℝ) / (m : ℝ) := by
    dsimp only [γ]; rw [hm'_r]; field_simp [ne_of_gt hmpos]
  have hbin : binEntropy γ =
      (1 / (m : ℝ)) * ((f M₀ : ℝ) * Real.logb 2 ((m : ℝ) / (f M₀ : ℝ)) +
        (m' : ℝ) * Real.logb 2 ((m : ℝ) / (m' : ℝ))) := by
    unfold binEntropy
    have hnot : ¬ (γ ≤ 0 ∨ 1 ≤ γ) := by push Not; exact ⟨hγ0, hγ1⟩
    simp only [hnot, ↓reduceIte]
    rw [h1γ]
    dsimp only [γ]
    rw [Real.logb_div (ne_of_gt hfpos) (ne_of_gt hmpos),
      Real.logb_div (ne_of_gt hm'_pos_r) (ne_of_gt hmpos),
      Real.logb_div (ne_of_gt hmpos) (ne_of_gt hfpos),
      Real.logb_div (ne_of_gt hmpos) (ne_of_gt hm'_pos_r)]
    field_simp [ne_of_gt hmpos]; ring
  unfold empEntropy
  change (if m = 0 then 0 else (1 / (m : ℝ)) * ∑ j : Fin n,
      if f j = 0 then 0 else (f j : ℝ) * Real.logb 2 ((m : ℝ) / (f j : ℝ))) =
    binEntropy γ + (1 - γ) * (if m' = 0 then 0 else (1 / (m' : ℝ)) * ∑ j : Fin n,
      if f' j = 0 then 0 else (f' j : ℝ) * Real.logb 2 ((m' : ℝ) / (f' j : ℝ)))
  simp only [hm0, hm'_ne, ↓reduceIte]
  rw [hbin, h1γ]
  have hterm_split : ∀ j : Fin n,
      (if f j = 0 then (0 : ℝ) else (f j : ℝ) * Real.logb 2 ((m : ℝ) / (f j : ℝ))) =
      (if j = M₀ then (f M₀ : ℝ) * Real.logb 2 ((m : ℝ) / (f M₀ : ℝ)) else 0) +
      (if f' j = 0 then (0 : ℝ) else (f' j : ℝ) * Real.logb 2 ((m' : ℝ) / (f' j : ℝ))) +
      (f' j : ℝ) * Real.logb 2 ((m : ℝ) / (m' : ℝ)) := by
    intro j
    by_cases hj : j = M₀
    · subst hj; simp [f', hfne]
    · simp only [hj, ↓reduceIte, f', zero_add]
      by_cases hf0 : f j = 0
      · simp [hf0]
      · simp only [hf0, ↓reduceIte]
        have hfj_pos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
        have hlog_add : Real.logb 2 ((m : ℝ) / (f j : ℝ)) =
            Real.logb 2 ((m' : ℝ) / (f j : ℝ)) + Real.logb 2 ((m : ℝ) / (m' : ℝ)) := by
          rw [← Real.logb_mul (by positivity) (by positivity)]
          congr 1; field_simp [ne_of_gt hm'_pos_r, ne_of_gt hfj_pos]
        rw [hlog_add]; ring
  simp_rw [hterm_split, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ← Finset.sum_mul]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hm'cast : (∑ j : Fin n, (f' j : ℝ)) = (m' : ℝ) := (Nat.cast_sum _ _).symm
  rw [hm'cast]
  field_simp [ne_of_gt hmpos, ne_of_gt hm'_pos_r]
  ring

end PNP.CK16BinomialPowerSumTailCore
