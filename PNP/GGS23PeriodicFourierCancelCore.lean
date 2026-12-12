/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GGS23MarkovCycleDecompositionCore
import PNP.GGS23NegativeBinomialCoverCore

/-!
# GGS23 Core III: Global Period Bound, Conjugated Finite DFT, & Main Lower Bounds

This module is the third of four modules formalizing Ofer Grossman, Meghal Gupta, and Mark Sellke,
*"Tight Space Lower Bound for Pseudo-Deterministic Approximate Counting"* (*FOCS 2023*,
`doi:10.1109/FOCS57990.2023.00091`; `arXiv:2304.01438v3`, `doi:10.48550/arXiv.2304.01438`),
with zero external black boxes and zero `MeasureTheory` dependencies.

## Contents

1. **Pure-`ℕ` Global Period `β ≤ n²` (`Section 1`, Repaired `Lemma 3.5`, `0` `Real.log`):**
   - Defines `primeExp`, `globalPeriod` (`β`), and reduced periods `M_v = m_v / gcd(m_v, β)`.
   - Proves `β ^ 11 ≤ (10 * n) ^ 20` for any real probability distribution `w` purely via integer
     ceiling approximations and prime-power divisibility (`0` `Real.log`), deducing `β ≤ n²` for
     `n ≥ 10¹⁰` and `P[p ∣ M_v] < 11/20` for every prime `p`.
   - Refutes the `n ≤ 10⁹` regime (`ggs23_lemma_3_5_small_n_refuted`).
2. **Discrete IVT from `a₀ = ⌊N / (2 β)⌋` & `ω̄_s` Bounds (`Section 2`, `Lemmas 3.6–3.8`):**
   - Proves `ggs23_lemma_3_6` starting at `a₀ = N / (2 * β)` so `T' = a * β - t > n³³` holds.
   - Proves `ggs23_lemma_3_7` (`ω̄_s ≤ 0.01` when `F(s) = 0`, `ω̄_s ≥ 0.99` when `F(s) = 1`) and
     `ggs23_lemma_3_8` (`|avg ω̄ - 1/2| ≤ 0.02`).
3. **Finite DFT on `Z_M`, Conjugated Parseval `(4.4)`, & Fourier Cancellation (`Section 3`):**
   - Develops `eChar`, `dft`, period-refinement invariance (`dft_period_mul`), and conjugated
     Parseval (`parseval_conj_eq_4_4`) using elementary complex exponentials (`0` `MeasureTheory`).
   - Proves repaired `Proposition 4.1` (`E[S_d]²`), `Proposition 4.2`, repaired `(S, S')`-averaged
     `Lemma 4.3`, and `Lemma 3.9` for all `L ≥ n³`.
4. **Main Theorems (`Theorem 1.5`, `Theorem 1.2`, `Corollary 1.3`, `Remark 1.4`), Morris
   Separation, & Paper Bug Refutations (`Section 4`):**
   - Proves `ggs23_theorem_1_5_amplified`, `ggs23_theorem_1_5` (`N ≤ n ^ 5508`),
     `ggs23_theorem_1_2` (`Ω(log N)` bits for `(N, f N)`-thresholding), finite-horizon
     `ggs23_corollary_1_3` (`(1 ± 1/2)`-approximate counting on `t ≤ N_max`), and
     `ggs23_remark_1_4_heavy_hitters` (`10%`-heavy-hitters).
   - Formalizes `Example 1` (2-state Threshold Morris Counter separating randomized `O(1)`-state
     thresholding from pseudo-determinism) and concrete counterexamples refuting the paper's
     unconjugated Eq. `(4.4)`, `Prop 4.1` type error, and unaveraged `Lemma 4.3`.
-/

set_option autoImplicit false

namespace PNP.GGS23PeriodicFourierCancelCore

open Finset BigOperators
open PNP.GGS23MarkovCycleDecompositionCore
open PNP.GGS23NegativeBinomialCoverCore

/-! ## Section 1: Pure-`ℕ` Global Period `β ≤ n²` (Repaired `Lemma 3.5`, `0` `Real.log`) -/

/-- Largest exponent `e ≤ 10 * n` such that `11 / 20 ≤ ∑_{v ∈ S, p^e ∣ m v} w v` (defaults to `0`
if the filtered set were empty). -/
noncomputable def primeExp {α : Type*} (n : ℕ) (S : Finset α) (m : α → ℕ) (w : α → ℝ)
    (p : ℕ) : ℕ :=
  let cand := (Finset.range (10 * n + 1)).filter fun e =>
    (11 / 20 : ℝ) ≤ ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), w v
  if h : cand.Nonempty then cand.max' h else 0

/-- Global period `β = ∏_{p ≤ 10n prime} p ^ (primeExp n S m w p)` of `Lemma 3.5`. -/
noncomputable def globalPeriod {α : Type*} (n : ℕ) (S : Finset α) (m : α → ℕ) (w : α → ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 (10 * n)).filter Nat.Prime, p ^ primeExp n S m w p

/-- Reduced period `M_v = m_v / gcd(m_v, β)`. -/
noncomputable def reducedPeriod {α : Type*} (n : ℕ) (S : Finset α) (m : α → ℕ) (w : α → ℝ)
    (v : α) : ℕ :=
  m v / Nat.gcd (m v) (globalPeriod n S m w)

-- Pure-`ℕ` linear growth separation: `M * A ^ (M - 1) ≤ (A + 1) ^ M` for `M ≥ 1`.
private theorem nat_mul_pow_le_succ_pow (A : ℕ) :
    ∀ M : ℕ, 1 ≤ M → M * A ^ (M - 1) ≤ (A + 1) ^ M
  | 0, h => by omega
  | 1, _ => by simp
  | M + 2, _ => by
      have ih := nat_mul_pow_le_succ_pow A (M + 1) (by omega)
      have hpow : A ^ (M + 1) ≤ (A + 1) ^ (M + 1) := Nat.pow_le_pow_left (by omega) _
      have hstep : (M + 2) * A ^ (M + 1) = ((M + 1) * A ^ M) * A + A ^ (M + 1) := by
        rw [pow_succ]; ring
      have hrhs : (A + 1) ^ (M + 2) = (A + 1) ^ (M + 1) * A + (A + 1) ^ (M + 1) := by
        rw [pow_succ]; ring
      have hsub : M + 2 - 1 = M + 1 := by omega
      simp only [Nat.add_sub_cancel] at ih
      rw [hsub, hstep, hrhs]
      exact Nat.add_le_add (Nat.mul_le_mul_right A ih) hpow

-- Pure-`ℕ` asymptotic dominance: if `∀ M ≥ 1, B ^ M ≤ C * A ^ M` with `A ≥ 1`, then `B ≤ A`.
private theorem nat_le_of_pow_le_mul_pow {A B C : ℕ} (hA : 1 ≤ A)
    (h : ∀ M : ℕ, 1 ≤ M → B ^ M ≤ C * A ^ M) : B ≤ A := by
  by_contra hgt
  push Not at hgt
  have hB : A + 1 ≤ B := hgt
  let M := C * A + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  have h1 : (A + 1) ^ M ≤ B ^ M := Nat.pow_le_pow_left hB M
  have h2 := h M hM
  have h3 := nat_mul_pow_le_succ_pow A M hM
  have h4 : C * A ^ M < M * A ^ (M - 1) := by
    have hA_pos : 0 < A ^ (M - 1) := Nat.pow_pos hA
    have heq : M * A ^ (M - 1) = C * (A * A ^ (M - 1)) + A ^ (M - 1) := by
      dsimp only [M]; ring
    have hpowM : A * A ^ (M - 1) = A ^ M := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    rw [heq, hpowM]
    omega
  omega

-- Helper: `p ^ e ≤ 10 * n` implies `e < 10 * n + 1` for prime `p ≥ 2`.
private theorem exp_lt_of_prime_pow_le {p e K : ℕ} (hp : Nat.Prime p) (hle : p ^ e ≤ K) :
    e < K + 1 := by
  have h2 : 2 ≤ p := hp.two_le
  have hlin : e < 2 ^ e := Nat.lt_two_pow_self
  have hpow : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left h2 e
  omega

-- Characterization of `primeExp`: attains `≥ 11/20` and `primeExp + 1` drops strictly `< 11/20`.
private theorem primeExp_spec {α : Type*} (n : ℕ) (S : Finset α) (m : α → ℕ) (w : α → ℝ)
    (hm : ∀ v ∈ S, 1 ≤ m v ∧ m v ≤ 10 * n)
    (hw_sum : ∑ v ∈ S, w v = 1) {p : ℕ} (hp : Nat.Prime p) :
    (11 / 20 : ℝ) ≤ ∑ v ∈ S.filter (fun v => p ^ primeExp n S m w p ∣ m v), w v ∧
    ∑ v ∈ S.filter (fun v => p ^ (primeExp n S m w p + 1) ∣ m v), w v < 11 / 20 := by
  let cand := (Finset.range (10 * n + 1)).filter fun e =>
    (11 / 20 : ℝ) ≤ ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), w v
  have h0_mem : 0 ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_range, pow_zero, one_dvd, Finset.filter_true]
    exact ⟨Nat.succ_pos _, by linarith⟩
  have hne : cand.Nonempty := ⟨0, h0_mem⟩
  have hdef : primeExp n S m w p = cand.max' hne := dite_eq_left hne
  have hmax_mem : cand.max' hne ∈ cand := Finset.max'_mem cand hne
  have hge : (11 / 20 : ℝ) ≤ ∑ v ∈ S.filter (fun v => p ^ primeExp n S m w p ∣ m v), w v := by
    rw [hdef]
    exact (Finset.mem_filter.mp hmax_mem).2
  refine ⟨hge, ?_⟩
  by_contra hnot
  push Not at hnot
  -- Show `primeExp + 1 < 10 * n + 1` because `S.filter` must be nonempty!
  have hfilt_ne : (S.filter (fun v => p ^ (primeExp n S m w p + 1) ∣ m v)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hnot
    linarith
  rcases hfilt_ne with ⟨v, hv⟩
  have hvS := (Finset.mem_filter.mp hv).1
  have hdvd := (Finset.mem_filter.mp hv).2
  have hpow_le : p ^ (primeExp n S m w p + 1) ≤ 10 * n :=
    le_trans (Nat.le_of_dvd (hm v hvS).1 hdvd) (hm v hvS).2
  have hexp_lt : primeExp n S m w p + 1 < 10 * n + 1 := exp_lt_of_prime_pow_le hp hpow_le
  have hsucc_mem : primeExp n S m w p + 1 ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hexp_lt, hnot⟩
  have hle_max : primeExp n S m w p + 1 ≤ cand.max' hne := Finset.le_max' cand _ hsucc_mem
  omega

-- Prime factorization of `globalPeriod` equals `primeExp` for every prime `p`.
private theorem globalPeriod_factorization {α : Type*} (n : ℕ) (S : Finset α) (m : α → ℕ)
    (w : α → ℝ) (hm : ∀ v ∈ S, 1 ≤ m v ∧ m v ≤ 10 * n)
    (hw_sum : ∑ v ∈ S, w v = 1) {p : ℕ} (hp : Nat.Prime p) :
    (globalPeriod n S m w).factorization p = primeExp n S m w p := by
  let Pset := (Finset.Icc 1 (10 * n)).filter Nat.Prime
  have hne0 : ∀ q ∈ Pset, q ^ primeExp n S m w q ≠ 0 := fun q hq =>
    pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero
  unfold globalPeriod
  rw [Nat.factorization_prod hne0, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ Pset, (q ^ primeExp n S m w q).factorization p =
      if q = p then primeExp n S m w p else 0 := fun q hq => by
    have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq).2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Ne.symm hqp]
  rw [Finset.sum_congr rfl hterm]
  by_cases hp_le : p ≤ 10 * n
  · have hp_mem : p ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩, hp⟩
    simp [Finset.sum_ite_eq', hp_mem]
  · have hp_not : p ∉ Pset := fun h => hp_le (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    simp only [Finset.sum_ite_eq', hp_not, ite_false]
    -- Show `primeExp n S m w p = 0` since `p > 10 * n` divides no `m v` for `v ∈ S`.
    have hspec := (primeExp_spec n S m w hm hw_sum hp).1
    by_contra hpos
    have he1 : 1 ≤ primeExp n S m w p := by omega
    have hemp : S.filter (fun v => p ^ primeExp n S m w p ∣ m v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v hv hdvd
      have hpow_le : p ^ primeExp n S m w p ≤ 10 * n :=
        le_trans (Nat.le_of_dvd (hm v hv).1 hdvd) (hm v hv).2
      have hp_le' : p ≤ p ^ primeExp n S m w p := Nat.le_self_pow (by omega) p
      omega
    rw [hemp, Finset.sum_empty] at hspec
    linarith

-- Pairwise-coprime prime-power product divisibility: `∏ p ∈ P, p ^ k p ∣ X` if each `p ^ k p ∣ X`.
private theorem prod_prime_pow_dvd_of_forall {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (k : ℕ → ℕ) (X : ℕ) (hX : X ≠ 0) (hdvd : ∀ p ∈ P, p ^ k p ∣ X) :
    (∏ p ∈ P, p ^ k p) ∣ X := by
  have hprod_ne : (∏ p ∈ P, p ^ k p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p hp).ne_zero
  rw [← Nat.factorization_le_iff_dvd hprod_ne hX]
  intro q
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).ne_zero),
    Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ P, (p ^ k p).factorization q = if p = q then k q else 0 := fun p hp => by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hP p hp).factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ P
  · simp only [Finset.sum_ite_eq', hq, ite_true]
    exact ((hP q hq).pow_dvd_iff_le_factorization hX).mp (hdvd q hq)
  · simp [Finset.sum_ite_eq', hq]

/-- **Repaired `Lemma 3.5` of GGS23 (Pure-`ℕ`, Zero `Real.log`, `n ≥ 10¹⁰`):**
For any finite set `S`, periods `1 ≤ m v ≤ 10 * n` on `S`, and real probability weights `w` on `S`:
1. `1 ≤ β` and `β ^ 11 ≤ (10 * n) ^ 20` (for ALL `n ≥ 1`, zero `Real.log`),
2. For `n ≥ 10¹⁰`: `(10 * n) ^ 20 ≤ n ^ 22`, hence `β ≤ n²`,
3. For every `v ∈ S`: `1 ≤ M_v ≤ 10 * n` and `m v ∣ M_v * β`,
4. For every prime `p`: `∑_{v ∈ S, p ∣ M_v} w v < 11 / 20`. -/
theorem ggs23_lemma_3_5 {α : Type*} (n : ℕ) (hn : 10 ^ 10 ≤ n) (S : Finset α)
    (m : α → ℕ) (w : α → ℝ)
    (hm : ∀ v ∈ S, 1 ≤ m v ∧ m v ≤ 10 * n)
    (hw_nn : ∀ v ∈ S, 0 ≤ w v) (hw_sum : ∑ v ∈ S, w v = 1) :
    let β := globalPeriod n S m w
    1 ≤ β ∧
    β ^ 11 ≤ (10 * n) ^ 20 ∧
    β ≤ n ^ 2 ∧
    (∀ v ∈ S, 1 ≤ reducedPeriod n S m w v ∧ reducedPeriod n S m w v ≤ 10 * n ∧
      m v ∣ reducedPeriod n S m w v * β) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∑ v ∈ S.filter (fun v => p ∣ reducedPeriod n S m w v), w v < 11 / 20) := by
  intro β
  let Pset := (Finset.Icc 1 (10 * n)).filter Nat.Prime
  have hP_prime : ∀ p ∈ Pset, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hβ_pos : 1 ≤ β := by
    have hpos : 0 < ∏ p ∈ Pset, p ^ primeExp n S m w p :=
      Finset.prod_pos fun p hp => Nat.pow_pos (hP_prime p hp).pos
    exact hpos
  -- Step 1: Prove `β ^ (11 * M) ≤ (10 * n) ^ S.card * ((10 * n) ^ 20) ^ M` for all `M ≥ 1`.
  have hpow_all : ∀ M : ℕ, 1 ≤ M →
      (β ^ 11) ^ M ≤ (10 * n) ^ S.card * ((10 * n) ^ 20) ^ M := by
    intro M hM
    let c : α → ℕ := fun v => Nat.ceil ((20 * M : ℝ) * w v)
    let X : ℕ := ∏ v ∈ S, m v ^ c v
    have hX_pos : 0 < X := Finset.prod_pos fun v hv => Nat.pow_pos (hm v hv).1
    have hX_ne : X ≠ 0 := ne_of_gt hX_pos
    -- For every prime `p ∈ Pset`, `p ^ (11 * M * primeExp p) ∣ X`.
    have hp_dvd : ∀ p ∈ Pset, p ^ (11 * M * primeExp n S m w p) ∣ X := by
      intro p hp
      have hp_pr := hP_prime p hp
      let e := primeExp n S m w p
      have hw_ge : (11 / 20 : ℝ) ≤ ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), w v :=
        (primeExp_spec n S m w hm hw_sum hp_pr).1
      have hc_ge : 11 * M ≤ ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), c v := by
        have hR : ((11 * M : ℕ) : ℝ) ≤
            ((∑ v ∈ S.filter (fun v => p ^ e ∣ m v), c v : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          calc ((11 * M : ℕ) : ℝ) = (20 * M : ℝ) * (11 / 20 : ℝ) := by push_cast; ring
            _ ≤ (20 * M : ℝ) * ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), w v :=
                  mul_le_mul_of_nonneg_left hw_ge (by positivity)
            _ = ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), (20 * M : ℝ) * w v := by rw [Finset.mul_sum]
            _ ≤ ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), (c v : ℝ) :=
                  Finset.sum_le_sum fun v _ => Nat.le_ceil _
        exact_mod_cast hR
      rw [hp_pr.pow_dvd_iff_le_factorization hX_ne]
      rw [Nat.factorization_prod (fun v hv => pow_ne_zero _ (ne_of_gt (hm v hv).1)),
        Finsupp.finsetSum_apply]
      calc 11 * M * e
          ≤ (∑ v ∈ S.filter (fun v => p ^ e ∣ m v), c v) * e := Nat.mul_le_mul_right e hc_ge
        _ = ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), c v * e := by rw [Finset.sum_mul]
        _ ≤ ∑ v ∈ S.filter (fun v => p ^ e ∣ m v), (m v ^ c v).factorization p := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvS := (Finset.mem_filter.mp hv).1
              have hpe := (Finset.mem_filter.mp hv).2
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
              exact Nat.mul_le_mul_left (c v)
                ((hp_pr.pow_dvd_iff_le_factorization (ne_of_gt (hm v hvS).1)).mp hpe)
        _ ≤ ∑ v ∈ S, (m v ^ c v).factorization p :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    have hβ_dvd : (β ^ 11) ^ M ∣ X := by
      have heq : (β ^ 11) ^ M = ∏ p ∈ Pset, p ^ (11 * M * primeExp n S m w p) := by
        dsimp only [β, globalPeriod]
        rw [← pow_mul, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      rw [heq]
      exact prod_prime_pow_dvd_of_forall hP_prime _ X hX_ne hp_dvd
    -- Upper bound `X ≤ (10 * n) ^ (∑ v ∈ S, c v)` and `∑ v ∈ S, c v ≤ 20 * M + S.card`.
    have hsum_c : ∑ v ∈ S, c v ≤ 20 * M + S.card := by
      have hR : ((∑ v ∈ S, c v : ℕ) : ℝ) ≤ ((20 * M + S.card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        have hlt_each : ∀ v ∈ S, (c v : ℝ) ≤ (20 * M : ℝ) * w v + 1 := fun v hv => by
          have hnn : 0 ≤ (20 * M : ℝ) * w v := mul_nonneg (by positivity) (hw_nn v hv)
          exact le_of_lt (Nat.ceil_lt_add_one hnn)
        calc ∑ v ∈ S, (c v : ℝ)
            ≤ ∑ v ∈ S, ((20 * M : ℝ) * w v + 1) := Finset.sum_le_sum hlt_each
          _ = (20 * M : ℝ) * ∑ v ∈ S, w v + (S.card : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                  mul_one]
          _ = ((20 * M + S.card : ℕ) : ℝ) := by rw [hw_sum]; push_cast; ring
      exact_mod_cast hR
    calc (β ^ 11) ^ M
        ≤ X := Nat.le_of_dvd hX_pos hβ_dvd
      _ ≤ ∏ v ∈ S, (10 * n) ^ c v :=
            Finset.prod_le_prod fun v hv => Nat.pow_le_pow_left (hm v hv).2 (c v)
      _ = (10 * n) ^ ∑ v ∈ S, c v := Finset.prod_pow_eq_pow_sum S c (10 * n)
      _ ≤ (10 * n) ^ (20 * M + S.card) := Nat.pow_le_pow_right (by omega) hsum_c
      _ = (10 * n) ^ S.card * ((10 * n) ^ 20) ^ M := by
            rw [pow_add, ← pow_mul, mul_comm]
  have hβ11 : β ^ 11 ≤ (10 * n) ^ 20 :=
    nat_le_of_pow_le_mul_pow (Nat.one_le_pow 20 (10 * n) (by omega)) hpow_all
  -- Step 2: Since `n ≥ 10¹⁰`, `(10 * n)^20 = 10^20 * n^20 ≤ n^2 * n^20 = (n^2)^11`, so `β ≤ n^2`.
  have h10n20 : (10 * n) ^ 20 ≤ (n ^ 2) ^ 11 := by
    have h1020 : 10 ^ 20 ≤ n ^ 2 := by
      have : (10 ^ 10) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
      simpa [← pow_mul] using this
    calc (10 * n) ^ 20 = 10 ^ 20 * n ^ 20 := mul_pow 10 n 20
      _ ≤ n ^ 2 * n ^ 20 := Nat.mul_le_mul_right _ h1020
      _ = (n ^ 2) ^ 11 := by ring
  have hβ_le : β ≤ n ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hpow : (n ^ 2) ^ 11 < β ^ 11 := Nat.pow_lt_pow_left hgt (by norm_num)
    omega
  -- Step 3: Reduced period `M_v = m v / gcd(m v, β)` properties.
  have hred : ∀ v ∈ S, 1 ≤ reducedPeriod n S m w v ∧ reducedPeriod n S m w v ≤ 10 * n ∧
      m v ∣ reducedPeriod n S m w v * β := by
    intro v hv
    let g := Nat.gcd (m v) β
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left β (hm v hv).1
    have hg_dvd_m : g ∣ m v := Nat.gcd_dvd_left (m v) β
    have hg_dvd_β : g ∣ β := Nat.gcd_dvd_right (m v) β
    have hg_le_m : g ≤ m v := Nat.le_of_dvd (hm v hv).1 hg_dvd_m
    refine ⟨Nat.div_pos hg_le_m hg_pos, le_trans (Nat.div_le_self _ _) (hm v hv).2, ?_⟩
    refine ⟨β / g, ?_⟩
    have h1 : reducedPeriod n S m w v * g = m v := Nat.div_mul_cancel hg_dvd_m
    have h2 : β / g * g = β := Nat.div_mul_cancel hg_dvd_β
    calc reducedPeriod n S m w v * β
        = reducedPeriod n S m w v * (β / g * g) := by rw [h2]
      _ = (reducedPeriod n S m w v * g) * (β / g) := by ring
      _ = m v * (β / g) := by rw [h1]
  -- Step 4: For every prime `p`, `p ∣ M_v ↔ p^(primeExp p + 1) ∣ m v`, so mass `< 11/20`.
  have hp_red : ∀ p : ℕ, Nat.Prime p →
      ∑ v ∈ S.filter (fun v => p ∣ reducedPeriod n S m w v), w v < 11 / 20 := by
    intro p hp
    have hsub : S.filter (fun v => p ∣ reducedPeriod n S m w v) ⊆
        S.filter (fun v => p ^ (primeExp n S m w p + 1) ∣ m v) := by
      intro v hv
      have hvS := (Finset.mem_filter.mp hv).1
      have hpd := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
      have hm_ne : m v ≠ 0 := ne_of_gt (hm v hvS).1
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      let g := Nat.gcd (m v) β
      have hg_ne : g ≠ 0 := ne_of_gt (Nat.gcd_pos_of_pos_left β (hm v hvS).1)
      have hred_ne : reducedPeriod n S m w v ≠ 0 := ne_of_gt (hred v hvS).1
      have hfac_m : (m v).factorization p = (reducedPeriod n S m w v).factorization p +
          g.factorization p := by
        have hmul : reducedPeriod n S m w v * g = m v :=
          Nat.div_mul_cancel (Nat.gcd_dvd_left (m v) β)
        rw [← hmul, Nat.factorization_mul hred_ne hg_ne, Finsupp.add_apply]
      have hfac_red : 1 ≤ (reducedPeriod n S m w v).factorization p := by
        have hpd1 : p ^ 1 ∣ reducedPeriod n S m w v := by simpa using hpd
        exact (hp.pow_dvd_iff_le_factorization hred_ne).mp hpd1
      have hfac_g : g.factorization p = min ((m v).factorization p) (β.factorization p) := by
        rw [Nat.factorization_gcd hm_ne hβ_ne]; rfl
      have hfac_β : β.factorization p = primeExp n S m w p :=
        globalPeriod_factorization n S m w hm hw_sum hp
      rw [hp.pow_dvd_iff_le_factorization hm_ne]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ =>
      hw_nn v (Finset.mem_filter.mp hv).1
    exact lt_of_le_of_lt hle (primeExp_spec n S m w hm hw_sum hp).2
  exact ⟨hβ_pos, hβ11, hβ_le, hred, hp_red⟩

/-- **Formal Refutation of `Lemma 3.5` for `n ≤ 10⁹`:**
The inequality `(10 * n) ^ 20 ≤ n ^ 22` fails at both `n = 5000` and `n = 10⁹`, proving that
`n ≥ 10¹⁰` is sharp for `β ≤ n²`. -/
theorem ggs23_lemma_3_5_small_n_refuted :
    5000 ^ 22 < (10 * 5000) ^ 20 ∧ (10 ^ 9) ^ 22 < (10 * 10 ^ 9) ^ 20 := by
  constructor <;> norm_num

/-! ## Section 2: Discrete IVT (`Lemma 3.6`, `a₀ = ⌊N / (2 β)⌋`), `Lemma 3.7`, & `Lemma 3.8` -/

/-- Binary threshold indicator `F(s) = 0` if `acceptProb M U s ≤ 10⁻⁴` else `1`. -/
noncomputable def thresholdInd {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (s : ℕ) : ℝ :=
  if acceptProb M U s ≤ 1 / 10000 then 0 else 1

/-- Sliding arithmetic-progression average `F̄_a = (1 / L_blk) ∑_{i < L_blk} F((a + i) β)`. -/
noncomputable def blockAvgF {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (β L_blk a : ℕ) : ℝ :=
  (1 / (L_blk : ℝ)) * ∑ i ∈ Finset.range L_blk, thresholdInd M U ((a + i) * β)

/-- **Repaired `Lemma 3.6` (Discrete IVT Starting at `a₀ = ⌊N / (2 β)⌋`):**
Starting the discrete intermediate value argument at `a₀ = N / (2 * β)` guarantees BOTH
`|blockAvgF M U β L_blk a - 1/2| ≤ 1/100` AND `a * β ≥ N / 2 - β` (hence `T' = a * β - t > n³³`
for any `t ≤ N / 100`), while keeping every queried index `(a + i) * β ≤ Tmax`. -/
theorem ggs23_lemma_3_6 {n N M_thr Tmax β : ℕ} (M : StreamingThresholdChain n)
    (U : Finset (Fin n)) (hn : 10 ^ 10 ≤ n) (hN : n ^ 34 < N)
    (hβ1 : 1 ≤ β) (hβ2 : β ≤ n ^ 2) (hTmax : M_thr + n ^ 5 + n ^ 2 ≤ Tmax)
    (hsol : SolvesApproxThresholdUpTo M U N M_thr Tmax (1 / 10000)) :
    let L_blk := n ^ 5 / β
    ∃ a : ℕ,
      N / (2 * β) ≤ a ∧
      a * β + n ^ 5 ≤ Tmax ∧
      |blockAvgF M U β L_blk a - 1 / 2| ≤ 1 / 100 := by
  intro L_blk
  have hL_ge_n3 : n ^ 3 ≤ L_blk := by
    dsimp only [L_blk]
    rw [Nat.le_div_iff_mul_le hβ1]
    calc n ^ 3 * β ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul_left _ hβ2
      _ = n ^ 5 := by ring
  have hL_ge_100 : 100 ≤ L_blk := by
    have : 100 ≤ n ^ 3 := le_trans (by omega : 100 ≤ n) (Nat.le_self_pow (by norm_num) n)
    omega
  have hL_pos : (0 : ℝ) < (L_blk : ℝ) := by exact_mod_cast (by omega : 0 < L_blk)
  have hLβ_le : L_blk * β ≤ n ^ 5 := Nat.div_mul_le_self (n ^ 5) β
  let a₀ : ℕ := N / (2 * β)
  -- Check `(a₀ + L_blk) * β ≤ N`.
  have ha0_upper : (a₀ + L_blk) * β ≤ N := by
    have h1 : a₀ * (2 * β) ≤ N := Nat.div_mul_le_self N (2 * β)
    have h2 : n ^ 5 < N / 2 := by
      have h5_lt : 2 * n ^ 5 + 2 < n ^ 34 := by
        have h29 : 3 < n ^ 29 := lt_of_lt_of_le (by omega : 3 < n) (Nat.le_self_pow (by norm_num) n)
        have hn5 : 2 ≤ n ^ 5 := le_trans (by omega : 2 ≤ n) (Nat.le_self_pow (by norm_num) n)
        calc 2 * n ^ 5 + 2 ≤ 3 * n ^ 5 := by omega
          _ < n ^ 29 * n ^ 5 := Nat.mul_lt_mul_of_pos_right h29 (by omega)
          _ = n ^ 34 := by rw [← pow_add]
      omega
    rw [Nat.add_mul]
    have h3 : a₀ * β ≤ N / 2 := by
      have : 2 * (a₀ * β) ≤ N := by linarith
      omega
    omega
  -- Check `blockAvgF a₀ = 1`.
  have hFa0 : blockAvgF M U β L_blk a₀ = 1 := by
    unfold blockAvgF
    have hall1 : ∀ i ∈ Finset.range L_blk, thresholdInd M U ((a₀ + i) * β) = 1 := by
      intro i hi
      have hilt : i < L_blk := Finset.mem_range.mp hi
      have hleN : (a₀ + i) * β ≤ N :=
        le_trans (Nat.mul_le_mul_right β (by omega : a₀ + i ≤ a₀ + L_blk)) ha0_upper
      have hacc := hsol.1 _ hleN
      unfold thresholdInd
      rw [ite_eq_right (by linarith)]
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel (ne_of_gt hL_pos)
  -- Right endpoint `a₁ := max a₀ ((M_thr + β - 1) / β)` satisfies `a₁ * β + n^5 ≤ Tmax` and `Fbar a₁ = 0`.
  let a_hi : ℕ := (M_thr + β - 1) / β
  have hahi_ge : M_thr ≤ a_hi * β := by
    have hdiv : β * a_hi + (M_thr + β - 1) % β = M_thr + β - 1 := Nat.div_add_mod (M_thr + β - 1) β
    have hmod : (M_thr + β - 1) % β < β := Nat.mod_lt _ hβ1
    have hmul : a_hi * β = β * a_hi := mul_comm _ _
    omega
  have hahi_le : a_hi * β ≤ M_thr + β := by
    have h1 : a_hi * β ≤ M_thr + β - 1 := Nat.div_mul_le_self _ β
    omega
  have hMN : N < M_thr := by
    by_contra hle
    push Not at hle
    have h1 := hsol.1 M_thr hle
    have h2 := hsol.2.1 M_thr le_rfl (by omega)
    linarith
  have ha0_le_ahi : a₀ ≤ a_hi := by
    have h1 : a₀ * β ≤ N := le_trans (Nat.mul_le_mul_right β (Nat.le_add_right a₀ L_blk)) ha0_upper
    by_contra hgt
    push Not at hgt
    have : a_hi * β + β ≤ a₀ * β := by
      have : (a_hi + 1) * β ≤ a₀ * β := Nat.mul_le_mul_right β hgt
      rw [Nat.add_mul, one_mul] at this
      exact this
    omega
  have hahi_Tmax : a_hi * β + n ^ 5 ≤ Tmax := by omega
  have hFa_hi : blockAvgF M U β L_blk a_hi = 0 := by
    unfold blockAvgF
    have hall0 : ∀ i ∈ Finset.range L_blk, thresholdInd M U ((a_hi + i) * β) = 0 := by
      intro i hi
      have hilt : i < L_blk := Finset.mem_range.mp hi
      have hgeM : M_thr ≤ (a_hi + i) * β :=
        le_trans hahi_ge (Nat.mul_le_mul_right β (Nat.le_add_right a_hi i))
      have hleT : (a_hi + i) * β ≤ Tmax := by
        rw [Nat.add_mul]
        have : i * β ≤ L_blk * β := Nat.mul_le_mul_right β (le_of_lt hilt)
        omega
      have hacc := hsol.2.1 _ hgeM hleT
      unfold thresholdInd
      rw [ite_eq_left hacc]
    rw [Finset.sum_congr rfl hall0, Finset.sum_const_zero, mul_zero]
  -- Step bound: `|blockAvgF (a + 1) - blockAvgF a| ≤ 1 / L_blk ≤ 1 / 100`.
  have hstep : ∀ a : ℕ, |blockAvgF M U β L_blk (a + 1) - blockAvgF M U β L_blk a| ≤ 1 / 100 := by
    intro a
    unfold blockAvgF
    rw [← mul_sub]
    have htele :
        ∑ i ∈ Finset.range L_blk, thresholdInd M U ((a + 1 + i) * β) -
          ∑ i ∈ Finset.range L_blk, thresholdInd M U ((a + i) * β) =
        thresholdInd M U ((a + L_blk) * β) - thresholdInd M U (a * β) := by
      have h1 : ∑ i ∈ Finset.range L_blk, thresholdInd M U ((a + 1 + i) * β) =
          ∑ i ∈ Finset.range L_blk, thresholdInd M U ((a + (i + 1)) * β) :=
        Finset.sum_congr rfl fun i _ => by congr 2; omega
      rw [h1]
      have hadd := Finset.sum_range_succ (fun i => thresholdInd M U ((a + i) * β)) L_blk
      have hadd' := Finset.sum_range_succ' (fun i => thresholdInd M U ((a + i) * β)) L_blk
      simp only [Nat.add_zero] at hadd'
      linarith
    rw [htele, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
    have h01 : ∀ s, 0 ≤ thresholdInd M U s ∧ thresholdInd M U s ≤ 1 := fun s => by
      unfold thresholdInd; split_ifs <;> norm_num
    have hdiff_le : |thresholdInd M U ((a + L_blk) * β) - thresholdInd M U (a * β)| ≤ 1 := by
      rw [abs_le]
      have h1 := h01 ((a + L_blk) * β)
      have h2 := h01 (a * β)
      constructor <;> linarith
    have hinv : (1 / (L_blk : ℝ)) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL_ge_100)
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt (one_div_pos.mpr hL_pos))
    linarith
  -- Discrete IVT on `[a₀, a_hi]` via least `k ≤ a_hi - a₀` with `blockAvgF (a₀ + k) ≤ 1/2`.
  have hex : ∃ k : ℕ, blockAvgF M U β L_blk (a₀ + k) ≤ 1 / 2 :=
    ⟨a_hi - a₀, by rw [Nat.add_sub_of_le ha0_le_ahi, hFa_hi]; norm_num⟩
  let k := Nat.find hex
  have hk_le : blockAvgF M U β L_blk (a₀ + k) ≤ 1 / 2 := Nat.find_spec hex
  have hk_le_hi : k ≤ a_hi - a₀ := Nat.find_min' hex (by rw [Nat.add_sub_of_le ha0_le_ahi, hFa_hi]; norm_num)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have heq0 : k = 0 := by omega
    rw [heq0, Nat.add_zero, hFa0] at hk_le
    linarith
  have hprev_gt : (1 / 2 : ℝ) < blockAvgF M U β L_blk (a₀ + (k - 1)) := by
    by_contra hnot
    push Not at hnot
    exact Nat.find_min hex (by omega : k - 1 < k) hnot
  have hstep_k := hstep (a₀ + (k - 1))
  have hadd_eq : a₀ + (k - 1) + 1 = a₀ + k := by omega
  rw [hadd_eq] at hstep_k
  have habs : |blockAvgF M U β L_blk (a₀ + k) - 1 / 2| ≤ 1 / 100 := by
    rw [abs_le] at hstep_k ⊢
    constructor <;> linarith
  refine ⟨a₀ + k, Nat.le_add_right a₀ k, ?_, habs⟩
  have hale : a₀ + k ≤ a_hi := by omega
  have hmul_le : (a₀ + k) * β ≤ a_hi * β := Nat.mul_le_mul_right β hale
  omega

/-- Normalizing mass `Z_S = ∑_{v ∈ S} stateDist M t v * pEv M v` of the conditioned good event
`{x_t ∈ S ∧ E_{x_t}}`. -/
noncomputable def goodEventMass {n : ℕ} (M : StreamingThresholdChain n) (t : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ v ∈ S, stateDist M t v * pEv M v

/-- Marginal weight `w_good(v) = stateDist M t v * pEv M v / goodEventMass M t S` on `v ∈ S`. -/
noncomputable def goodMarginalWeight {n : ℕ} (M : StreamingThresholdChain n) (t : ℕ)
    (S : Finset (Fin n)) (v : Fin n) : ℝ :=
  stateDist M t v * pEv M v / goodEventMass M t S

/-- Joint weight `μ_pair(v, ℓ) = goodMarginalWeight(v) * pTyp(v, ℓ)` over `(v ∈ S, ℓ)`. -/
noncomputable def pairWeight {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (t : ℕ)
    (S : Finset (Fin n)) (p : Fin n × (Fin (n ^ 14) → Fin (n ^ 18))) : ℝ :=
  if p.1 ∈ S then goodMarginalWeight M t S p.1 * pTyp M hn p.1 p.2 else 0

/-- Mixture acceptance probability `ω̄_s = E_{(v, ℓ) ~ μ_pair}[P_{w ~ ω_{v, ℓ, s}}[w ∈ U]]`. -/
noncomputable def omegaBar {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (t : ℕ)
    (S : Finset (Fin n)) (U : Finset (Fin n)) (T' s : ℕ) : ℝ :=
  ∑ v ∈ S, goodMarginalWeight M t S v *
    ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18), pTyp M hn v ℓ *
      ∑ w ∈ U, omegaDist M hn v ℓ T' t s w

/-- **Repaired `Lemma 3.7` of GGS23:**
For `n ≥ 10¹⁰`, `(t, S)` from `Lemma 3.1`, `T' > n³³`, and `s ∈ [T' + t, T' + t + n⁵]`:
1. If `acceptProb M U s ≤ 10⁻⁴`, then `omegaBar M hn1 t S U T' s ≤ 1/100`.
2. If `1 - 10⁻⁴ ≤ acceptProb M U s`, then `99/100 ≤ omegaBar M hn1 t S U T' s`. -/
theorem ggs23_lemma_3_7 {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ^ 10 ≤ n)
    (t : ℕ) (S U : Finset (Fin n)) {T' s : ℕ} (hT' : n ^ 33 < T')
    (hs : s ∈ Finset.Icc (T' + t) (T' + t + n ^ 5))
    (hS_mass : (1 / 2 : ℝ) ≤ ∑ v ∈ S, stateDist M t v)
    (hS_ret : ∀ v ∈ S,
      (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r ∧
      1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v) :
    let hn1 : 1 ≤ n := by omega
    (acceptProb M U s ≤ 1 / 10000 → omegaBar M hn1 t S U T' s ≤ 1 / 100) ∧
    (1 - 1 / 10000 ≤ acceptProb M U s → 99 / 100 ≤ omegaBar M hn1 t S U T' s) := by
  intro hn1
  have hZ_ge : (1 / 3 : ℝ) ≤ goodEventMass M t S := by
    unfold goodEventMass
    calc (1 / 3 : ℝ) ≤ (99 / 100 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (99 / 100 : ℝ) * ∑ v ∈ S, stateDist M t v := by linarith
      _ = ∑ v ∈ S, stateDist M t v * (99 / 100 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ v ∈ S, stateDist M t v * pEv M v :=
            Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (pEv_ge_99_div_100 M (by omega) v (hS_ret v hv).2)
                (stateDist_nonneg M t v)
  have hZ_pos : 0 < goodEventMass M t S := by linarith
  have hts : t ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
  -- Key lower bound valid for ANY subset `E : Finset (Fin n)`:
  -- `goodEventMass M t S * (3 / 100) * omegaBar M hn1 t S E T' s ≤ acceptProb M E s`.
  have hkey : ∀ E : Finset (Fin n),
      goodEventMass M t S * (3 / 100 : ℝ) * omegaBar M hn1 t S E T' s ≤ acceptProb M E s := by
    intro E
    have hchap : acceptProb M E s =
        ∑ v : Fin n, stateDist M t v * ∑ w ∈ E, stepDist M v (s - t) w := by
      unfold acceptProb stateDist
      have hadd : t + (s - t) = s := Nat.add_sub_of_le hts
      calc ∑ w ∈ E, stepDist M M.start s w
          = ∑ w ∈ E, ∑ v : Fin n, stepDist M M.start t v * stepDist M v (s - t) w := by
              refine Finset.sum_congr rfl fun w _ => ?_
              conv_lhs => rw [← hadd]
              exact stepDist_add M M.start t (s - t) w
        _ = ∑ v : Fin n, ∑ w ∈ E, stepDist M M.start t v * stepDist M v (s - t) w := Finset.sum_comm
        _ = ∑ v : Fin n, stepDist M M.start t v * ∑ w ∈ E, stepDist M v (s - t) w :=
              Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    have hrew : goodEventMass M t S * (3 / 100 : ℝ) * omegaBar M hn1 t S E T' s =
        ∑ v ∈ S, stateDist M t v *
          (pEv M v * ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
            pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * ∑ w ∈ E, omegaDist M hn1 v ℓ T' t s w)) := by
      unfold omegaBar goodMarginalWeight
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hZ_ne : goodEventMass M t S ≠ 0 := ne_of_gt hZ_pos
      have hmul_in : (3 / 100 : ℝ) *
          ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18), pTyp M hn1 v ℓ * ∑ w ∈ E, omegaDist M hn1 v ℓ T' t s w =
          ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
            pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * ∑ w ∈ E, omegaDist M hn1 v ℓ T' t s w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      have hcoeff : goodEventMass M t S * (3 / 100 : ℝ) *
          (stateDist M t v * pEv M v / goodEventMass M t S) =
          stateDist M t v * (pEv M v * (3 / 100 : ℝ)) := by
        field_simp [hZ_ne]
      rw [← mul_assoc, hcoeff, mul_assoc (stateDist M t v), mul_assoc (pEv M v), hmul_in]
    rw [hrew, hchap]
    calc ∑ v ∈ S, stateDist M t v *
            (pEv M v * ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
              pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * ∑ w ∈ E, omegaDist M hn1 v ℓ T' t s w))
        ≤ ∑ v ∈ S, stateDist M t v * ∑ w ∈ E, stepDist M v (s - t) w := by
            refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (stateDist_nonneg M t v)
            have hswap : pEv M v * ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
                pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * ∑ w ∈ E, omegaDist M hn1 v ℓ T' t s w) =
                ∑ w ∈ E, pEv M v * ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
                  pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * omegaDist M hn1 v ℓ T' t s w) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            rw [hswap]
            exact Finset.sum_le_sum fun w _ =>
              stepDist_ge_disintegrated_omega M hn v (hS_ret v hv).1 (hS_ret v hv).2 hT' hs w
      _ ≤ ∑ v : Fin n, stateDist M t v * ∑ w ∈ E, stepDist M v (s - t) w :=
            Finset.sum_le_univ_sum_of_nonneg fun v =>
              mul_nonneg (stateDist_nonneg M t v)
                (Finset.sum_nonneg fun w _ => stepDist_nonneg M v _ w)
  -- Complement identity `omegaBar U + omegaBar Uᶜ = 1`.
  have hcompl : omegaBar M hn1 t S U T' s + omegaBar M hn1 t S Uᶜ T' s = 1 := by
    unfold omegaBar
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ v ∈ S,
        goodMarginalWeight M t S v *
            ∑ ℓ, pTyp M hn1 v ℓ * ∑ w ∈ U, omegaDist M hn1 v ℓ T' t s w +
          goodMarginalWeight M t S v *
            ∑ ℓ, pTyp M hn1 v ℓ * ∑ w ∈ Uᶜ, omegaDist M hn1 v ℓ T' t s w =
        goodMarginalWeight M t S v := by
      intro v hv
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hinner : ∀ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
          pTyp M hn1 v ℓ * ∑ w ∈ U, omegaDist M hn1 v ℓ T' t s w +
            pTyp M hn1 v ℓ * ∑ w ∈ Uᶜ, omegaDist M hn1 v ℓ T' t s w = pTyp M hn1 v ℓ := by
        intro ℓ
        rw [← mul_add, Finset.sum_add_sum_compl,
          ((ggs23_lemma_3_4 M hn v (hS_ret v hv).2 ℓ hT').1.1 s hs).2, mul_one]
      rw [Finset.sum_congr rfl fun ℓ _ => hinner ℓ,
        (pTyp_prob M (by omega) v (hS_ret v hv).1 (hS_ret v hv).2).2, mul_one]
    rw [Finset.sum_congr rfl hterm]
    unfold goodMarginalWeight
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have hω_nn : 0 ≤ omegaBar M hn1 t S U T' s := by
    unfold omegaBar
    refine Finset.sum_nonneg fun v hv => mul_nonneg ?_ (Finset.sum_nonneg fun ℓ _ => mul_nonneg ?_ ?_)
    · unfold goodMarginalWeight
      exact div_nonneg (mul_nonneg (stateDist_nonneg M t v)
        (le_trans (by norm_num) (pEv_ge_99_div_100 M (by omega) v (hS_ret v hv).2))) (le_of_lt hZ_pos)
    · exact (pTyp_prob M (by omega) v (hS_ret v hv).1 (hS_ret v hv).2).1 ℓ
    · exact Finset.sum_nonneg fun w _ => ((ggs23_lemma_3_4 M hn v (hS_ret v hv).2 ℓ hT').1.1 s hs).1 w
  have hωc_nn : 0 ≤ omegaBar M hn1 t S Uᶜ T' s := by
    unfold omegaBar
    refine Finset.sum_nonneg fun v hv => mul_nonneg ?_ (Finset.sum_nonneg fun ℓ _ => mul_nonneg ?_ ?_)
    · unfold goodMarginalWeight
      exact div_nonneg (mul_nonneg (stateDist_nonneg M t v)
        (le_trans (by norm_num) (pEv_ge_99_div_100 M (by omega) v (hS_ret v hv).2))) (le_of_lt hZ_pos)
    · exact (pTyp_prob M (by omega) v (hS_ret v hv).1 (hS_ret v hv).2).1 ℓ
    · exact Finset.sum_nonneg fun w _ => ((ggs23_lemma_3_4 M hn v (hS_ret v hv).2 ℓ hT').1.1 s hs).1 w
  constructor
  · intro hle
    have h1 := hkey U
    have h2 : (1 / 100 : ℝ) * omegaBar M hn1 t S U T' s ≤
        goodEventMass M t S * (3 / 100 : ℝ) * omegaBar M hn1 t S U T' s := by
      nlinarith
    linarith
  · intro hge
    have hc_le : acceptProb M Uᶜ s ≤ 1 / 10000 := by
      have := acceptProb_add_compl M U s; linarith
    have h1 := hkey Uᶜ
    have h2 : (1 / 100 : ℝ) * omegaBar M hn1 t S Uᶜ T' s ≤
        goodEventMass M t S * (3 / 100 : ℝ) * omegaBar M hn1 t S Uᶜ T' s := by
      nlinarith
    linarith

/-- **`Lemma 3.8` of GGS23:**
If `|blockAvgF M U β L_blk a - 1/2| ≤ 1/100` and `|omegaBar ((a+i)β) - F((a+i)β)| ≤ 1/100`
for all `i < L_blk`, then `|(1 / L_blk) ∑_{i < L_blk} omegaBar ((a+i)β) - 1/2| ≤ 2/100`. -/
theorem ggs23_lemma_3_8 {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n)
    (t : ℕ) (S U : Finset (Fin n)) (T' β L_blk a : ℕ) (hL : 1 ≤ L_blk)
    (hF : |blockAvgF M U β L_blk a - 1 / 2| ≤ 1 / 100)
    (hclose : ∀ i ∈ Finset.range L_blk,
      |omegaBar M hn t S U T' ((a + i) * β) - thresholdInd M U ((a + i) * β)| ≤ 1 / 100) :
    |(1 / (L_blk : ℝ)) * ∑ i ∈ Finset.range L_blk, omegaBar M hn t S U T' ((a + i) * β) - 1 / 2| ≤
      2 / 100 := by
  have hL_pos : (0 : ℝ) < (L_blk : ℝ) := by exact_mod_cast hL
  have hdiff :
      |(1 / (L_blk : ℝ)) * ∑ i ∈ Finset.range L_blk, omegaBar M hn t S U T' ((a + i) * β) -
        blockAvgF M U β L_blk a| ≤ 1 / 100 := by
    unfold blockAvgF
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
    calc (1 / (L_blk : ℝ)) *
            |∑ i ∈ Finset.range L_blk,
              (omegaBar M hn t S U T' ((a + i) * β) - thresholdInd M U ((a + i) * β))|
        ≤ (1 / (L_blk : ℝ)) *
            ∑ i ∈ Finset.range L_blk,
              |omegaBar M hn t S U T' ((a + i) * β) - thresholdInd M U ((a + i) * β)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (L_blk : ℝ)) * ∑ _i ∈ Finset.range L_blk, (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hclose) (by positivity)
      _ = 1 / 100 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [ne_of_gt hL_pos]
  rw [abs_le] at hdiff hF ⊢
  constructor <;> linarith

/-! ## Section 3: Finite DFT on `Z_M`, Conjugated Parseval `(4.4)`, & `Lemma 3.9` -/

/-- Additive complex character `e(α) = exp(2 π i α)` at rational frequency `α : ℚ`. -/
noncomputable def eChar (α : ℚ) : ℂ :=
  Complex.exp ((α : ℝ) * (2 * Real.pi * Complex.I))

/-- Multiplicativity: `eChar (α + β) = eChar α * eChar β`. -/
theorem eChar_add (α β : ℚ) : eChar (α + β) = eChar α * eChar β := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `eChar` of any integer is `1`. -/
theorem eChar_int (k : ℤ) : eChar (k : ℚ) = 1 := by
  unfold eChar
  simp [Complex.exp_int_mul_two_pi_mul_I]

/-- Complex conjugate: `star (eChar α) = eChar (-α)`. -/
theorem star_eChar (α : ℚ) : (starRingEnd ℂ) (eChar α) = eChar (-α) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Rat.cast_neg,
    Complex.ofReal_neg]
  ring

/-- Powers of `eChar`: `(eChar α) ^ k = eChar ((k : ℚ) * α)`. -/
theorem eChar_pow (α : ℚ) : ∀ k : ℕ, eChar α ^ k = eChar ((k : ℚ) * α)
  | 0 => by simp [eChar]
  | k + 1 => by
      rw [pow_succ, eChar_pow α k, ← eChar_add]
      congr 1; push_cast; ring

-- Elementary geometric sum identity `(z - 1) * ∑_{j < M} z^j = z^M - 1` (zero extra imports).
private theorem sub_one_mul_geom_sum (z : ℂ) :
    ∀ M : ℕ, (z - 1) * ∑ j ∈ Finset.range M, z ^ j = z ^ M - 1
  | 0 => by simp
  | M + 1 => by
      rw [Finset.sum_range_succ, mul_add, sub_one_mul_geom_sum z M, pow_succ]
      ring

-- Non-triviality: `eChar (r / M) ≠ 1` whenever `0 < r < M`.
private theorem eChar_div_ne_one {r M : ℕ} (hr0 : 0 < r) (hrM : r < M) :
    eChar ((r : ℚ) / (M : ℚ)) ≠ 1 := by
  intro heq
  have hre := congrArg Complex.re heq
  unfold eChar at hre
  have hθ : (((r : ℚ) / (M : ℚ) : ℚ) : ℝ) * (2 * Real.pi * Complex.I) =
      (((r : ℝ) / (M : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hθ, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  let θ : ℝ := (r : ℝ) / (M : ℝ) * (2 * Real.pi)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hrlt : (r : ℝ) < (M : ℝ) := by exact_mod_cast hrM
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]
    have hdiv : (r : ℝ) / (M : ℝ) < 1 := (div_lt_one hM).mpr hrlt
    nlinarith
  have hcos_lt : Real.cos θ < 1 := by
    rcases le_or_gt θ Real.pi with hle | hgt
    · have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt hπ))
        ⟨le_of_lt hθ_pos, hle⟩ hθ_pos
      simpa [Real.cos_zero] using h1
    · have h2 : 0 < 2 * Real.pi - θ := by linarith
      have h3 : 2 * Real.pi - θ ≤ Real.pi := by linarith
      have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt hπ))
        ⟨le_of_lt h2, h3⟩ h2
      have hper : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
        rw [Real.cos_two_pi_sub]
      rw [hper, Real.cos_zero] at h1
      exact h1
  linarith

/-- Discrete character orthogonality on `Fin M`: for `M ≥ 1` and `r : ℤ`,
`∑_{j < M} eChar (j * r / M) = if (M : ℤ) ∣ r then M else 0`. -/
theorem eChar_orthog {M : ℕ} (hM : 1 ≤ M) (r : ℤ) :
    ∑ j ∈ Finset.range M, eChar (((j : ℚ) * (r : ℚ)) / (M : ℚ)) =
      if (M : ℤ) ∣ r then (M : ℂ) else 0 := by
  have hsum_pow : ∑ j ∈ Finset.range M, eChar (((j : ℚ) * (r : ℚ)) / (M : ℚ)) =
      ∑ j ∈ Finset.range M, eChar ((r : ℚ) / (M : ℚ)) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eChar_pow]
    congr 1; ring
  rw [hsum_pow]
  by_cases hdvd : (M : ℤ) ∣ r
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : eChar ((((M : ℤ) * k : ℤ) : ℚ) / (M : ℚ)) = 1 := by
      have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have heq : ((((M : ℤ) * k : ℤ) : ℚ) / (M : ℚ)) = (k : ℚ) := by
        push_cast; field_simp [hM_ne]
      rw [heq]
      exact eChar_int k
    rw [h1]
    simp
  · rw [ite_eq_right hdvd]
    let z := eChar ((r : ℚ) / (M : ℚ))
    have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [eChar_pow]
      have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have heq : (M : ℚ) * ((r : ℚ) / (M : ℚ)) = (r : ℚ) := by field_simp [hM_ne]
      rw [heq]
      exact eChar_int r
    -- Write `r = (M : ℤ) * q + rem` with `0 < rem < M` so `z = eChar (rem / M) ≠ 1`.
    have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
    let remZ := r % (M : ℤ)
    have hrem_nn : 0 ≤ remZ := Int.emod_nonneg r (ne_of_gt hM_posZ)
    have hrem_lt : remZ < (M : ℤ) := Int.emod_lt_of_pos r hM_posZ
    have hrem_ne0 : remZ ≠ 0 := fun h0 => hdvd (Int.dvd_of_emod_eq_zero h0)
    let rem : ℕ := remZ.toNat
    have hrem_cast : (rem : ℤ) = remZ := Int.toNat_of_nonneg hrem_nn
    have hrem_pos : 0 < rem := by omega
    have hrem_ltM : rem < M := by omega
    have hz_eq : z = eChar ((rem : ℚ) / (M : ℚ)) := by
      dsimp only [z]
      have hdiv_mod : (M : ℤ) * (r / (M : ℤ)) + remZ = r := Int.mul_ediv_add_emod r (M : ℤ)
      have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hsplit : (r : ℚ) / (M : ℚ) = ((r / (M : ℤ) : ℤ) : ℚ) + (rem : ℚ) / (M : ℚ) := by
        have hQ : ((M : ℤ) : ℚ) * ((r / (M : ℤ) : ℤ) : ℚ) + (rem : ℚ) = (r : ℚ) := by
          rw [← hrem_cast] at hdiv_mod
          exact_mod_cast hdiv_mod
        field_simp [hM_ne]
        push_cast at hQ ⊢
        linarith
      rw [hsplit, eChar_add, eChar_int, one_mul]
    have hz_ne : z ≠ 1 := by rw [hz_eq]; exact eChar_div_ne_one hrem_pos hrem_ltM
    have hprod := sub_one_mul_geom_sum z M
    rw [hzM, sub_self] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz_ne)

/-- Frequency grid `Z_m = {0, 1/m, ..., (m - 1)/m} ⊂ ℚ`. -/
def freqSet (m : ℕ) : Finset ℚ :=
  (Finset.range m).image fun r : ℕ => (r : ℚ) / (m : ℚ)

/-- Nonzero frequency grid `Z_m^* = Z_m \ {0}`. -/
def freqSetNonzero (m : ℕ) : Finset ℚ :=
  (freqSet m).erase 0

/-- Discrete Fourier transform `Ŝ(α)` (`Eq. (4.1)`) of an `m`-periodic real sequence `S`:
`(1 / m) ∑_{j < m} eChar (j * α) * S j` for `α ∈ Z_m`, and `0` otherwise. -/
noncomputable def dft (m : ℕ) (S : ℕ → ℝ) (α : ℚ) : ℂ :=
  if α ∈ freqSet m then
    (1 / (m : ℂ)) * ∑ j ∈ Finset.range m, eChar ((j : ℚ) * α) * (S j : ℂ)
  else 0

/-- `m`-periodicity predicate on `S : ℕ → ℝ`. -/
def IsPeriodicSeq (m : ℕ) (S : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, S (i + m) = S i

/-- Multiples of period preserve periodicity: `S (i + q * m) = S i`. -/
theorem isPeriodicSeq_add_mul {m : ℕ} {S : ℕ → ℝ} (hS : IsPeriodicSeq m S) (i : ℕ) :
    ∀ q : ℕ, S (i + q * m) = S i
  | 0 => by simp
  | q + 1 => by
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hS, isPeriodicSeq_add_mul hS i q]

/-- Zero frequency equals the one-period average: `dft m S 0 = (1 / m) ∑_{j < m} S j`. -/
theorem dft_zero {m : ℕ} (hm : 1 ≤ m) (S : ℕ → ℝ) :
    dft m S 0 = (((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, S j : ℝ) : ℂ) := by
  have h0_mem : (0 : ℚ) ∈ freqSet m :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp⟩
  unfold dft
  rw [ite_eq_left h0_mem]
  have he0 : ∀ j : ℕ, eChar ((j : ℚ) * 0) = 1 := fun j => by simp [eChar]
  simp_rw [he0, one_mul]
  push_cast
  rfl

/-- **Period-Refinement Invariance of `dft`:**
If `S` is `m`-periodic (`1 ≤ m`) and `1 ≤ k`, then `dft (k * m) S α = dft m S α` for all `α : ℚ`. -/
theorem dft_period_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {S : ℕ → ℝ}
    (hS : IsPeriodicSeq m S) (α : ℚ) :
    dft (k * m) S α = dft m S α := by
  have hkm_pos : 1 ≤ k * m := Nat.mul_pos hk hm
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsub : freqSet m ⊆ freqSet (k * m) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    refine Finset.mem_image.mpr ⟨k * r, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hk
    · push_cast; field_simp [hmQ, hkQ]
  by_cases hα : α ∈ freqSet (k * m)
  · rcases Finset.mem_image.mp hα with ⟨r, hr, rfl⟩
    have hr_lt : r < k * m := Finset.mem_range.mp hr
    unfold dft
    rw [ite_eq_left hα]
    -- Factor `∑_{j < k * m}` into `q < k` and `i < m` via `j = q * m + i`.
    have hsplit :
        ∑ j ∈ Finset.range (k * m), eChar ((j : ℚ) * ((r : ℚ) / ((k * m : ℕ) : ℚ))) * (S j : ℂ) =
        (∑ q ∈ Finset.range k, eChar (((q : ℚ) * (r : ℚ)) / (k : ℚ))) *
          (∑ i ∈ Finset.range m, eChar ((i : ℚ) * ((r : ℚ) / ((k * m : ℕ) : ℚ))) * (S i : ℂ)) := by
      have hbij :
          ∑ j ∈ Finset.range (k * m),
            eChar ((j : ℚ) * ((r : ℚ) / ((k * m : ℕ) : ℚ))) * (S j : ℂ) =
          ∑ p ∈ Finset.range k ×ˢ Finset.range m,
            eChar (((p.1 * m + p.2 : ℕ) : ℚ) * ((r : ℚ) / ((k * m : ℕ) : ℚ))) *
              (S (p.1 * m + p.2) : ℂ) := by
        symm
        refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * m + p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          have hp1 : p.1 < k := Finset.mem_range.mp h1
          have hp2 : p.2 < m := Finset.mem_range.mp h2
          have hlt : p.1 * m + p.2 < (p.1 + 1) * m := by
            rw [Nat.add_mul, one_mul]; omega
          have hle : (p.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hp1
          exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hle)
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
          have hp2 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
          have hdiv : p₁.1 = p₂.1 := by
            have h1 : (p₁.1 * m + p₁.2) / m = p₁.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hp1, Nat.add_zero]
            have h2 : (p₂.1 * m + p₂.2) / m = p₂.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hp2, Nat.add_zero]
            rw [← h1, ← h2, heq]
          have hmod : p₁.2 = p₂.2 := by rw [hdiv] at heq; omega
          exact Prod.ext hdiv hmod
        · intro j hj
          have hj_lt : j < k * m := Finset.mem_range.mp hj
          refine ⟨(j / m, j % m), ?_, by dsimp; exact Nat.div_add_mod' j m⟩
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj_lt), Nat.mod_lt j hm⟩
        · intro _ _; rfl
      rw [hbij, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show q * m + i = i + q * m by omega, isPeriodicSeq_add_mul hS i q]
      have harg : (((i + q * m : ℕ) : ℚ) * ((r : ℚ) / ((k * m : ℕ) : ℚ))) =
          ((q : ℚ) * (r : ℚ)) / (k : ℚ) + (i : ℚ) * ((r : ℚ) / ((k * m : ℕ) : ℚ)) := by
        push_cast; field_simp [hmQ, hkQ]; ring
      rw [harg, eChar_add]
      ring
    rw [hsplit]
    have horth := eChar_orthog hk (r : ℤ)
    have hnorm : ∑ q ∈ Finset.range k, eChar (((q : ℚ) * (r : ℚ)) / (k : ℚ)) =
        if (k : ℤ) ∣ (r : ℤ) then (k : ℂ) else 0 := by simpa using horth
    rw [hnorm]
    by_cases hkr : k ∣ r
    · have hkrZ : (k : ℤ) ∣ (r : ℤ) := by exact_mod_cast hkr
      rw [ite_eq_left hkrZ]
      rcases hkr with ⟨r', rfl⟩
      have hr'_lt : r' < m := Nat.lt_of_mul_lt_mul_left hr_lt
      have hrat_eq : ((k * r' : ℕ) : ℚ) / ((k * m : ℕ) : ℚ) = (r' : ℚ) / (m : ℚ) := by
        push_cast; field_simp [hkQ, hmQ]
      have hmem_m : ((k * r' : ℕ) : ℚ) / ((k * m : ℕ) : ℚ) ∈ freqSet m := by
        rw [hrat_eq]
        exact Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr hr'_lt, rfl⟩
      rw [ite_eq_left hmem_m]
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast
      field_simp [hkC, hmC]
      refine Finset.sum_congr rfl fun x _ => by rw [mul_comm (x : ℚ) (r' : ℚ)]
    · have hkrZ : ¬ (k : ℤ) ∣ (r : ℤ) := fun hd => hkr (by exact_mod_cast hd)
      rw [ite_eq_right hkrZ, zero_mul, mul_zero]
      have hnot_m : (r : ℚ) / ((k * m : ℕ) : ℚ) ∉ freqSet m := by
        intro hm_in
        rcases Finset.mem_image.mp hm_in with ⟨r', _, hr'_eq⟩
        have hcross : (r : ℚ) * (m : ℚ) = (r' : ℚ) * ((k * m : ℕ) : ℚ) := by
          field_simp [hmQ, hkQ] at hr'_eq
          push_cast at hr'_eq ⊢
          linarith
        have hnat : r * m = r' * (k * m) := by exact_mod_cast hcross
        have hr_eq : r = k * r' := by
          have : r * m = (k * r') * m := by linarith
          exact Nat.eq_of_mul_eq_mul_right hm this
        exact hkr ⟨r', hr_eq⟩
      rw [ite_eq_right hnot_m]
  · unfold dft
    rw [ite_eq_right hα, ite_eq_right (fun hm_in => hα (hsub hm_in))]

/-- **Conjugated Parseval Identity (`Repaired Eq. (4.4)`):**
For `m`-periodic `S`, `m'`-periodic `S'` (`1 ≤ m, m'`), and `M = m * m'`:
`∑_{α ∈ Z_M} dft m S α * star (dft m' S' α) = ((1 / M) ∑_{j < M} S j * S' j : ℂ)`. -/
theorem parseval_conj_eq_4_4 {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    {S S' : ℕ → ℝ} (hS : IsPeriodicSeq m S) (hS' : IsPeriodicSeq m' S') :
    let M := m * m'
    ∑ α ∈ freqSet M, dft m S α * (starRingEnd ℂ) (dft m' S' α) =
      (((1 / (M : ℝ)) * ∑ j ∈ Finset.range M, S j * S' j : ℝ) : ℂ) := by
  intro M
  have hM : 1 ≤ M := Nat.mul_pos hm hm'
  have hM_neQ : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  -- Replace `dft m S` and `dft m' S'` by `dft M S` and `dft M S'` via `dft_period_mul`.
  have hrew : ∀ α ∈ freqSet M,
      dft m S α * (starRingEnd ℂ) (dft m' S' α) =
        dft M S α * (starRingEnd ℂ) (dft M S' α) := fun α _ => by
    have h1 : dft M S α = dft m S α := by
      dsimp only [M]; rw [mul_comm]; exact dft_period_mul hm hm' hS α
    have h2 : dft M S' α = dft m' S' α := dft_period_mul hm' hm hS' α
    rw [h1, h2]
  rw [Finset.sum_congr rfl hrew]
  -- Reindex `α ∈ freqSet M` by `r ∈ range M`.
  have hbij : ∑ α ∈ freqSet M, dft M S α * (starRingEnd ℂ) (dft M S' α) =
      ∑ r ∈ Finset.range M,
        dft M S ((r : ℚ) / (M : ℚ)) * (starRingEnd ℂ) (dft M S' ((r : ℚ) / (M : ℚ))) := by
    unfold freqSet
    refine Finset.sum_image fun r₁ _ r₂ _ heq => ?_
    have hQ : (r₁ : ℚ) = (r₂ : ℚ) := (div_left_inj' hM_neQ).mp heq
    exact_mod_cast hQ
  rw [hbij]
  -- Expand both DFTs and swap the `r` sum inside `(j, k)`.
  have hexp : ∀ r ∈ Finset.range M,
      dft M S ((r : ℚ) / (M : ℚ)) * (starRingEnd ℂ) (dft M S' ((r : ℚ) / (M : ℚ))) =
        (1 / ((M : ℂ) * (M : ℂ))) *
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            ((S j * S' k : ℝ) : ℂ) * eChar ((((r : ℚ) * ((j : ℤ) - (k : ℤ) : ℤ)) : ℚ) / (M : ℚ)) := by
    intro r hr
    have hmem : (r : ℚ) / (M : ℚ) ∈ freqSet M := Finset.mem_image.mpr ⟨r, hr, rfl⟩
    unfold dft
    rw [ite_eq_left hmem, ite_eq_left hmem]
    simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, Complex.conj_ofReal]
    have hfac :
        ((1 / (M : ℂ)) * ∑ j ∈ Finset.range M, eChar ((j : ℚ) * ((r : ℚ) / (M : ℚ))) * (S j : ℂ)) *
          ((1 / (M : ℂ)) * ∑ k ∈ Finset.range M,
            (starRingEnd ℂ) (eChar ((k : ℚ) * ((r : ℚ) / (M : ℚ)))) * (S' k : ℂ)) =
        (1 / ((M : ℂ) * (M : ℂ))) *
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (eChar ((j : ℚ) * ((r : ℚ) / (M : ℚ))) * (S j : ℂ)) *
              ((starRingEnd ℂ) (eChar ((k : ℚ) * ((r : ℚ) / (M : ℚ)))) * (S' k : ℂ)) := by
      rw [← Finset.sum_mul_sum]; ring
    rw [hfac]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [star_eChar]
    have hprod : eChar ((j : ℚ) * ((r : ℚ) / (M : ℚ))) *
        eChar (-((k : ℚ) * ((r : ℚ) / (M : ℚ)))) =
        eChar ((((r : ℚ) * ((j : ℤ) - (k : ℤ) : ℤ)) : ℚ) / (M : ℚ)) := by
      rw [← eChar_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul]
    calc eChar ((j : ℚ) * ((r : ℚ) / (M : ℚ))) * (S j : ℂ) *
            (eChar (-((k : ℚ) * ((r : ℚ) / (M : ℚ)))) * (S' k : ℂ))
        = (S j : ℂ) * (S' k : ℂ) *
            (eChar ((j : ℚ) * ((r : ℚ) / (M : ℚ))) * eChar (-((k : ℚ) * ((r : ℚ) / (M : ℚ))))) := by
              ring
      _ = (S j : ℂ) * (S' k : ℂ) *
            eChar ((((r : ℚ) * ((j : ℤ) - (k : ℤ) : ℤ)) : ℚ) / (M : ℚ)) := by rw [hprod]
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range M,
      (∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
        ((S j * S' k : ℝ) : ℂ) * eChar ((((r : ℚ) * ((j : ℤ) - (k : ℤ) : ℤ)) : ℚ) / (M : ℚ))) =
      ((S j * S' j : ℝ) : ℂ) * (M : ℂ) := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · rw [← Finset.mul_sum]
      have horth := eChar_orthog hM ((j : ℤ) - (j : ℤ))
      simp only [sub_self, dvd_zero, ite_true] at horth
      simpa using congrArg (fun x => ((S j * S' j : ℝ) : ℂ) * x) horth
    · intro k hk hkj
      have hk_lt : k < M := Finset.mem_range.mp hk
      rw [← Finset.mul_sum]
      have hndvd : ¬ (M : ℤ) ∣ ((j : ℤ) - (k : ℤ)) := by
        rintro ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        subst hq0
        exact hkj (by omega)
      have horth := eChar_orthog hM ((j : ℤ) - (k : ℤ))
      rw [ite_eq_right hndvd] at horth
      have hzero : ∑ r ∈ Finset.range M,
          eChar ((((r : ℚ) * ((j : ℤ) - (k : ℤ) : ℤ)) : ℚ) / (M : ℚ)) = 0 := by simpa using horth
      rw [hzero, mul_zero]
    · intro hnot; exact absurd hj hnot
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  push_cast
  field_simp [hM_neC]

/-- Parseval `L²` norm identity: `∑_{α ∈ Z_m} normSq (dft m S α) = (1 / m) ∑_{j < m} (S j)²`. -/
theorem parseval_l2_normSq {m : ℕ} (hm : 1 ≤ m) {S : ℕ → ℝ} (hS : IsPeriodicSeq m S) :
    ∑ α ∈ freqSet m, Complex.normSq (dft m S α) = (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (S j) ^ 2 := by
  have hp := parseval_conj_eq_4_4 hm hm hS hS
  have hre := congrArg Complex.re hp
  simp only [Complex.ofReal_re] at hre
  -- On LHS, `dft m S α = 0` outside `freqSet m`, so summing over `freqSet (m * m)` equals `freqSet m`.
  have hsub : freqSet m ⊆ freqSet (m * m) := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨r, hr, rfl⟩
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    refine Finset.mem_image.mpr ⟨m * r, Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left
      (Finset.mem_range.mp hr) hm), ?_⟩
    push_cast; field_simp [hmQ]
  have hcut : ∑ α ∈ freqSet (m * m), dft m S α * (starRingEnd ℂ) (dft m S α) =
      ∑ α ∈ freqSet m, dft m S α * (starRingEnd ℂ) (dft m S α) := by
    symm
    refine Finset.sum_subset hsub fun α _ hnot => ?_
    unfold dft; rw [ite_eq_right hnot, zero_mul]
  rw [hcut] at hre
  have hlhs : (∑ α ∈ freqSet m, dft m S α * (starRingEnd ℂ) (dft m S α)).re =
      ∑ α ∈ freqSet m, Complex.normSq (dft m S α) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ => by rw [Complex.mul_conj, Complex.ofReal_re]
  -- On RHS, `S` is `m`-periodic so average over `m * m` equals average over `m`.
  have hrhs : (1 / ((m * m : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m * m), S j * S j =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (S j) ^ 2 := by
    have hblock : ∀ q : ℕ, ∑ j ∈ Finset.range (q * m), S j * S j =
        (q : ℝ) * ∑ j ∈ Finset.range m, (S j) ^ 2 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
          rw [Nat.add_mul, one_mul, Finset.sum_range_add, ih]
          have htail : ∑ x ∈ Finset.range m, S (q * m + x) * S (q * m + x) =
              ∑ x ∈ Finset.range m, (S x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Nat.add_comm, isPeriodicSeq_add_mul hS x q, sq]
          rw [htail]; push_cast; ring
    rw [hblock m]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast; field_simp [hmR]
  linarith

/-- Deterministic periodic truncation error: for `M`-periodic `f` with `|f j| ≤ 1` (`1 ≤ M, L`),
`|(1 / L) ∑_{d < L} f d - (1 / M) ∑_{j < M} f j| ≤ 2 * M / L`. -/
theorem periodic_avg_trunc_error {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) {f : ℕ → ℝ}
    (hper : IsPeriodicSeq M f) (hbnd : ∀ j, |f j| ≤ 1) :
    |(1 / (L : ℝ)) * ∑ d ∈ Finset.range L, f d - (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, f j| ≤
      2 * (M : ℝ) / (L : ℝ) := by
  let q := L / M
  let r := L % M
  have hL_eq : q * M + r = L := by
    dsimp only [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod L M
  have hr_lt : r < M := Nat.mod_lt L hM
  have hsum_qM : ∑ d ∈ Finset.range (q * M), f d = (q : ℝ) * ∑ j ∈ Finset.range M, f j := by
    induction q with
    | zero => simp
    | succ q' ih =>
        rw [Nat.add_mul, one_mul, Finset.sum_range_add, ih]
        have htail : ∑ x ∈ Finset.range M, f (q' * M + x) = ∑ x ∈ Finset.range M, f x :=
          Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm, isPeriodicSeq_add_mul hper x q']
        rw [htail]; push_cast; ring
  have hsum_L : ∑ d ∈ Finset.range L, f d =
      (q : ℝ) * ∑ j ∈ Finset.range M, f j + ∑ x ∈ Finset.range r, f (q * M + x) := by
    rw [← hL_eq, Finset.sum_range_add, hsum_qM]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hL_real : (L : ℝ) = (q : ℝ) * (M : ℝ) + (r : ℝ) := by exact_mod_cast hL_eq.symm
  have hrew : (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, f d - (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, f j =
      (1 / (L : ℝ)) *
        ((∑ x ∈ Finset.range r, f (q * M + x)) -
          ((r : ℝ) / (M : ℝ)) * ∑ j ∈ Finset.range M, f j) := by
    rw [hsum_L]
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    field_simp [hL_ne, hM_ne]
    rw [hL_real]
    ring
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
  have h1 : |∑ x ∈ Finset.range r, f (q * M + x)| ≤ (r : ℝ) := by
    calc |∑ x ∈ Finset.range r, f (q * M + x)|
        ≤ ∑ x ∈ Finset.range r, |f (q * M + x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun x _ => hbnd _
      _ = (r : ℝ) := by simp
  have h2 : |((r : ℝ) / (M : ℝ)) * ∑ j ∈ Finset.range M, f j| ≤ (r : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsumM : |∑ j ∈ Finset.range M, f j| ≤ (M : ℝ) := by
      calc |∑ j ∈ Finset.range M, f j|
          ≤ ∑ j ∈ Finset.range M, |f j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hbnd _
        _ = (M : ℝ) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsumM (by positivity : 0 ≤ (r : ℝ) / (M : ℝ))
    have hsimp : (r : ℝ) / (M : ℝ) * (M : ℝ) = (r : ℝ) := div_mul_cancel₀ _ (ne_of_gt hM_pos)
    linarith
  have hr_le : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hr_lt
  have htri : |(∑ x ∈ Finset.range r, f (q * M + x)) -
      ((r : ℝ) / (M : ℝ)) * ∑ j ∈ Finset.range M, f j| ≤ 2 * (M : ℝ) := by
    calc |(∑ x ∈ Finset.range r, f (q * M + x)) -
            ((r : ℝ) / (M : ℝ)) * ∑ j ∈ Finset.range M, f j|
        ≤ |∑ x ∈ Finset.range r, f (q * M + x)| +
            |((r : ℝ) / (M : ℝ)) * ∑ j ∈ Finset.range M, f j| := abs_sub _ _
      _ ≤ (r : ℝ) + (r : ℝ) := add_le_add h1 h2
      _ ≤ 2 * (M : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt (one_div_pos.mpr hL_pos))
  linarith [show (1 / (L : ℝ)) * (2 * (M : ℝ)) = 2 * (M : ℝ) / (L : ℝ) by ring]

/-- **Repaired `Proposition 4.1` of GGS23 (Corrected `E[S_d]²` & Conjugated Parseval):**
For a finite ensemble `(S a, m a)` with probability weights `μ a` (`1 ≤ m a ≤ 10 * n`,
`|S a d| ≤ 1`) and any `L ≥ 1`:
1. `|(1/L) ∑_{d < L} (E[S_d])² - E_{a,b}[Re ⟨Ŝ_a, Ŝ_b⟩]| ≤ 200 * n² / L`,
2. `|((1/L) ∑_{d < L} E[S_d])² - E_{a,b}[Ŝ_a(0).re * Ŝ_b(0).re]| ≤ 40 * n / L`. -/
theorem ggs23_prop_4_1 {ι : Type*} [Fintype ι] (n L : ℕ) (hL : 1 ≤ L)
    (μ : ι → ℝ) (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a : ι, μ a = 1)
    (m : ι → ℕ) (S : ι → ℕ → ℝ)
    (hm : ∀ a, 1 ≤ m a ∧ m a ≤ 10 * n)
    (hper : ∀ a, IsPeriodicSeq (m a) (S a))
    (hbnd : ∀ a d, |S a d| ≤ 1) :
    |(1 / (L : ℝ)) * ∑ d ∈ Finset.range L, (∑ a : ι, μ a * S a d) ^ 2 -
      ∑ a : ι, ∑ b : ι, μ a * μ b *
        (∑ α ∈ freqSet (m a * m b), dft (m a) (S a) α * (starRingEnd ℂ) (dft (m b) (S b) α)).re| ≤
      200 * (n : ℝ) ^ 2 / (L : ℝ) ∧
    |((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, ∑ a : ι, μ a * S a d) ^ 2 -
      ∑ a : ι, ∑ b : ι, μ a * μ b * (dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re| ≤
      40 * (n : ℝ) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Part 1: Expand `(∑ a, μ a * S a d)^2` and apply `periodic_avg_trunc_error` + `parseval_conj_eq_4_4`.
  have hpart1 :
      |(1 / (L : ℝ)) * ∑ d ∈ Finset.range L, (∑ a : ι, μ a * S a d) ^ 2 -
        ∑ a : ι, ∑ b : ι, μ a * μ b *
          (∑ α ∈ freqSet (m a * m b), dft (m a) (S a) α * (starRingEnd ℂ) (dft (m b) (S b) α)).re| ≤
        200 * (n : ℝ) ^ 2 / (L : ℝ) := by
    have hsq_exp :
        (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, (∑ a : ι, μ a * S a d) ^ 2 =
          ∑ a : ι, ∑ b : ι, μ a * μ b *
            ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d * S b d) := by
      have hex : ∀ d, (∑ a : ι, μ a * S a d) ^ 2 =
          ∑ a : ι, ∑ b : ι, μ a * μ b * (S a d * S b d) := fun d => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hex]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hsq_exp, ← Finset.sum_sub_distrib]
    have hsub_in : ∀ a : ι,
        (∑ b : ι, μ a * μ b * ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d * S b d)) -
          ∑ b : ι, μ a * μ b *
            (∑ α ∈ freqSet (m a * m b), dft (m a) (S a) α * (starRingEnd ℂ) (dft (m b) (S b) α)).re =
        ∑ b : ι, μ a * μ b *
          ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d * S b d -
            (1 / ((m a * m b : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m a * m b), S a j * S b j) := by
      intro a
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hp := congrArg Complex.re
        (parseval_conj_eq_4_4 (hm a).1 (hm b).1 (hper a) (hper b))
      simp only [Complex.ofReal_re] at hp
      rw [hp]
      ring
    rw [Finset.sum_congr rfl fun a _ => hsub_in a]
    calc |∑ a : ι, ∑ b : ι, μ a * μ b *
            ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d * S b d -
              (1 / ((m a * m b : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m a * m b), S a j * S b j)|
        ≤ ∑ a : ι, ∑ b : ι, μ a * μ b *
            |(1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d * S b d -
              (1 / ((m a * m b : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m a * m b), S a j * S b j| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ_nn a) (hμ_nn b))]
      _ ≤ ∑ a : ι, ∑ b : ι, μ a * μ b * (200 * (n : ℝ) ^ 2 / (L : ℝ)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ_nn a) (hμ_nn b))
            have hper_ab : IsPeriodicSeq (m a * m b) (fun d => S a d * S b d) := fun i => by
              have h1 : S a (i + m a * m b) = S a i := by
                rw [mul_comm]; exact isPeriodicSeq_add_mul (hper a) i (m b)
              have h2 : S b (i + m a * m b) = S b i := isPeriodicSeq_add_mul (hper b) i (m a)
              dsimp only
              rw [h1, h2]
            have hbnd_ab : ∀ d, |S a d * S b d| ≤ 1 := fun d => by
              rw [abs_mul]
              nlinarith [hbnd a d, hbnd b d, abs_nonneg (S a d), abs_nonneg (S b d)]
            have herr := periodic_avg_trunc_error (Nat.mul_pos (hm a).1 (hm b).1) hL hper_ab hbnd_ab
            have hMle : ((m a * m b : ℕ) : ℝ) ≤ 100 * (n : ℝ) ^ 2 := by
              have hnat : m a * m b ≤ 100 * n ^ 2 := by
                calc m a * m b ≤ (10 * n) * (10 * n) := Nat.mul_le_mul (hm a).2 (hm b).2
                  _ = 100 * n ^ 2 := by ring
              exact_mod_cast hnat
            have hdiv_le : 2 * ((m a * m b : ℕ) : ℝ) / (L : ℝ) ≤ 200 * (n : ℝ) ^ 2 / (L : ℝ) := by
              exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
            exact le_trans herr hdiv_le
      _ = 200 * (n : ℝ) ^ 2 / (L : ℝ) := by
            have h1 : ∑ a : ι, ∑ b : ι, μ a * μ b * (200 * (n : ℝ) ^ 2 / (L : ℝ)) =
                (∑ a : ι, μ a) * (∑ b : ι, μ b) * (200 * (n : ℝ) ^ 2 / (L : ℝ)) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
            rw [h1, hμ_sum, one_mul, one_mul]
  -- Part 2: `|A - B| ≤ 20 * n / L` and `|A|, |B| ≤ 1` imply `|A² - B²| ≤ 40 * n / L`.
  have hpart2 :
      |((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, ∑ a : ι, μ a * S a d) ^ 2 -
        ∑ a : ι, ∑ b : ι, μ a * μ b * (dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re| ≤
        40 * (n : ℝ) / (L : ℝ) := by
    let A := (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, ∑ a : ι, μ a * S a d
    let B := ∑ a : ι, μ a * (dft (m a) (S a) 0).re
    have hB2 : ∑ a : ι, ∑ b : ι, μ a * μ b * (dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re =
        B ^ 2 := by
      dsimp only [B]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hB2]
    have hA_bnd : |A| ≤ 1 := by
      dsimp only [A]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
      calc (1 / (L : ℝ)) * |∑ d ∈ Finset.range L, ∑ a : ι, μ a * S a d|
          ≤ (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, ∑ a : ι, μ a * |S a d| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
              rw [abs_mul, abs_of_nonneg (hμ_nn a)]
        _ ≤ (1 / (L : ℝ)) * ∑ _d ∈ Finset.range L, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by positivity)
              calc ∑ a : ι, μ a * |S a d| ≤ ∑ a : ι, μ a * 1 :=
                    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbnd a d) (hμ_nn a)
                _ = 1 := by simp [hμ_sum]
        _ = 1 := by simp [ne_of_gt hL_pos]
    have hB_bnd : |B| ≤ 1 := by
      dsimp only [B]
      calc |∑ a : ι, μ a * (dft (m a) (S a) 0).re|
          ≤ ∑ a : ι, μ a * |(dft (m a) (S a) 0).re| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
              rw [abs_mul, abs_of_nonneg (hμ_nn a)]
        _ ≤ ∑ a : ι, μ a * 1 := by
              refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn a)
              rw [dft_zero (hm a).1, Complex.ofReal_re, abs_mul,
                abs_of_pos (one_div_pos.mpr (by exact_mod_cast (hm a).1 : (0 : ℝ) < (m a : ℝ)))]
              have hm_pos : (0 : ℝ) < (m a : ℝ) := by exact_mod_cast (hm a).1
              calc (1 / (m a : ℝ)) * |∑ j ∈ Finset.range (m a), S a j|
                  ≤ (1 / (m a : ℝ)) * ∑ _j ∈ Finset.range (m a), (1 : ℝ) :=
                      mul_le_mul_of_nonneg_left
                        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hbnd a j))
                        (by positivity)
                _ = 1 := by simp [ne_of_gt hm_pos]
        _ = 1 := by simp [hμ_sum]
    have hAB_diff : |A - B| ≤ 20 * (n : ℝ) / (L : ℝ) := by
      have hA_eq : A = ∑ a : ι, μ a * ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d) := by
        dsimp only [A]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; ring
      rw [hA_eq]
      dsimp only [B]
      rw [← Finset.sum_sub_distrib]
      calc |∑ a : ι, (μ a * ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d) -
              μ a * (dft (m a) (S a) 0).re)|
          ≤ ∑ a : ι, μ a * |(1 / (L : ℝ)) * ∑ d ∈ Finset.range L, S a d -
              (1 / (m a : ℝ)) * ∑ j ∈ Finset.range (m a), S a j| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg (hμ_nn a), dft_zero (hm a).1, Complex.ofReal_re]
        _ ≤ ∑ a : ι, μ a * (20 * (n : ℝ) / (L : ℝ)) := by
              refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn a)
              have herr := periodic_avg_trunc_error (hm a).1 hL (hper a) (hbnd a)
              have hma : (m a : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast (hm a).2
              exact le_trans herr (div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos))
        _ = 20 * (n : ℝ) / (L : ℝ) := by rw [← Finset.sum_mul, hμ_sum, one_mul]
    have hdiff_sq : |A ^ 2 - B ^ 2| = |A + B| * |A - B| := by
      rw [← abs_mul]; congr 1; ring
    have hsum_le2 : |A + B| ≤ 2 := by
      calc |A + B| ≤ |A| + |B| := abs_add_le A B
        _ ≤ 2 := by linarith
    rw [hdiff_sq]
    have hmul := mul_le_mul hsum_le2 hAB_diff (abs_nonneg _) (by norm_num)
    linarith [show (2 : ℝ) * (20 * (n : ℝ) / (L : ℝ)) = 40 * (n : ℝ) / (L : ℝ) by ring]
  exact ⟨hpart1, hpart2⟩

-- Finite Cauchy–Schwarz on `ℝ`: `(∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2)`.
private theorem finset_cauchy_schwarz {α : Type*} (s : Finset α) (u v : α → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      2 * ((∑ i ∈ s, (u i) ^ 2) * (∑ j ∈ s, (v j) ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    have hterm : ∀ i j, (u i * v j - u j * v i) ^ 2 =
        (u i) ^ 2 * (v j) ^ 2 + (u j) ^ 2 * (v i) ^ 2 - 2 * ((u i * v i) * (u j * v j)) :=
      fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, (u i) ^ 2 * (v j) ^ 2 =
        (∑ i ∈ s, (u i) ^ 2) * (∑ j ∈ s, (v j) ^ 2) := (Finset.sum_mul_sum _ _ _ _).symm
    have h2 : ∑ i ∈ s, ∑ j ∈ s, (u j) ^ 2 * (v i) ^ 2 =
        (∑ i ∈ s, (u i) ^ 2) * (∑ j ∈ s, (v j) ^ 2) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * ((u i * v i) * (u j * v j)) =
        2 * (∑ i ∈ s, u i * v i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    rw [h1, h2, h3]
    ring
  linarith

/-- **`Proposition 4.2` of GGS23 (Conjugated Cross-Frequency Bound):**
For `m`-periodic `S` and `m'`-periodic `S'` with `|S|, |S'| ≤ 1` (`1 ≤ m, m'`):
`(∑_{α ∈ Z_{m m'}} Ŝ(α) * star(Ŝ'(α))).re ≤ Ŝ(0).re * Ŝ'(0).re + √(∑_{α ∈ Z_{m'}^*} |Ŝ(α)|²)`. -/
theorem ggs23_prop_4_2 {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    {S S' : ℕ → ℝ} (hS' : IsPeriodicSeq m' S')
    (hbnd' : ∀ j, |S' j| ≤ 1) :
    (∑ α ∈ freqSet (m * m'), dft m S α * (starRingEnd ℂ) (dft m' S' α)).re ≤
      (dft m S 0).re * (dft m' S' 0).re +
        Real.sqrt (∑ α ∈ freqSetNonzero m', Complex.normSq (dft m S α)) := by
  have hM : 1 ≤ m * m' := Nat.mul_pos hm hm'
  have h0_M : (0 : ℚ) ∈ freqSet (m * m') :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hM, by simp⟩
  have hsub_m' : freqSet m' ⊆ freqSet (m * m') := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨r, hr, rfl⟩
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hm'Q : (m' : ℚ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
    refine Finset.mem_image.mpr ⟨m * r, Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hm), ?_⟩
    push_cast; field_simp [hmQ, hm'Q]
  -- Drop `α ∉ freqSet m'` where `dft m' S' α = 0`, then split off `α = 0`.
  have hcut : ∑ α ∈ freqSet (m * m'), dft m S α * (starRingEnd ℂ) (dft m' S' α) =
      dft m S 0 * (starRingEnd ℂ) (dft m' S' 0) +
        ∑ α ∈ freqSetNonzero m', dft m S α * (starRingEnd ℂ) (dft m' S' α) := by
    have h1 : ∑ α ∈ freqSet (m * m'), dft m S α * (starRingEnd ℂ) (dft m' S' α) =
        ∑ α ∈ freqSet m', dft m S α * (starRingEnd ℂ) (dft m' S' α) := by
      symm
      refine Finset.sum_subset hsub_m' fun α _ hnot => ?_
      unfold dft; rw [ite_eq_right hnot, map_zero, mul_zero]
    rw [h1]
    have h0_m' : (0 : ℚ) ∈ freqSet m' :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm', by simp⟩
    exact (Finset.add_sum_erase _ _ h0_m').symm
  rw [hcut, Complex.add_re]
  have h0_re : (dft m S 0 * (starRingEnd ℂ) (dft m' S' 0)).re =
      (dft m S 0).re * (dft m' S' 0).re := by
    rw [dft_zero hm, dft_zero hm']
    simp
  rw [h0_re]
  -- Bound `(∑_{α ∈ Z_{m'}^*} Ŝ(α) * star(Ŝ'(α))).re ≤ √(∑ |Ŝ|²) * √(∑ |Ŝ'|²) ≤ √(∑ |Ŝ|²)`.
  have hre_le : (∑ α ∈ freqSetNonzero m', dft m S α * (starRingEnd ℂ) (dft m' S' α)).re ≤
      ∑ α ∈ freqSetNonzero m',
        Real.sqrt (Complex.normSq (dft m S α)) * Real.sqrt (Complex.normSq (dft m' S' α)) := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have hcs_z : (dft m S α * (starRingEnd ℂ) (dft m' S' α)).re ≤
        Real.sqrt (Complex.normSq (dft m S α)) * Real.sqrt (Complex.normSq (dft m' S' α)) := by
      rw [← Real.sqrt_mul (Complex.normSq_nonneg _)]
      have hsq : ((dft m S α * (starRingEnd ℂ) (dft m' S' α)).re) ^ 2 ≤
          Complex.normSq (dft m S α) * Complex.normSq (dft m' S' α) := by
        rw [← Complex.normSq_conj (dft m' S' α), ← Complex.normSq_mul]
        have hre2 := Complex.re_sq_le_normSq (dft m S α * (starRingEnd ℂ) (dft m' S' α))
        rw [sq]
        exact hre2
      exact Real.le_sqrt_of_sq_le hsq
    exact hcs_z
  have hcs := finset_cauchy_schwarz (freqSetNonzero m')
    (fun α => Real.sqrt (Complex.normSq (dft m S α)))
    (fun α => Real.sqrt (Complex.normSq (dft m' S' α)))
  have hsq1 : ∑ α ∈ freqSetNonzero m', (Real.sqrt (Complex.normSq (dft m S α))) ^ 2 =
      ∑ α ∈ freqSetNonzero m', Complex.normSq (dft m S α) :=
    Finset.sum_congr rfl fun α _ => Real.sq_sqrt (Complex.normSq_nonneg _)
  have hsq2 : ∑ α ∈ freqSetNonzero m', (Real.sqrt (Complex.normSq (dft m' S' α))) ^ 2 ≤ 1 := by
    have heq : ∑ α ∈ freqSetNonzero m', (Real.sqrt (Complex.normSq (dft m' S' α))) ^ 2 =
        ∑ α ∈ freqSetNonzero m', Complex.normSq (dft m' S' α) :=
      Finset.sum_congr rfl fun α _ => Real.sq_sqrt (Complex.normSq_nonneg _)
    rw [heq]
    calc ∑ α ∈ freqSetNonzero m', Complex.normSq (dft m' S' α)
        ≤ ∑ α ∈ freqSet m', Complex.normSq (dft m' S' α) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
              fun _ _ _ => Complex.normSq_nonneg _
      _ = (1 / (m' : ℝ)) * ∑ j ∈ Finset.range m', (S' j) ^ 2 := parseval_l2_normSq hm' hS'
      _ ≤ (1 / (m' : ℝ)) * ∑ _j ∈ Finset.range m', (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            have h1 := hbnd' j
            rw [← sq_abs (S' j)]
            nlinarith [abs_nonneg (S' j)]
      _ = 1 := by
            have hm'R : (m' : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
            simp [hm'R]
  rw [hsq1] at hcs
  have hle_sq : (∑ α ∈ freqSetNonzero m',
      Real.sqrt (Complex.normSq (dft m S α)) * Real.sqrt (Complex.normSq (dft m' S' α))) ^ 2 ≤
      ∑ α ∈ freqSetNonzero m', Complex.normSq (dft m S α) := by
    have hnn1 : 0 ≤ ∑ α ∈ freqSetNonzero m', Complex.normSq (dft m S α) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    nlinarith
  have hfinal := le_trans hre_le (Real.le_sqrt_of_sq_le hle_sq)
  linarith

-- Key number-theoretic lemma: any nonzero `α ∈ Z_m^*` has a prime factor `p ∣ α.den` dividing
-- EVERY `m'` with `α ∈ Z_{m'}^*`.
private theorem exists_prime_dvd_of_mem_freqSetNonzero {α : ℚ} :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ m' : ℕ, 1 ≤ m' → α ∈ freqSetNonzero m' → p ∣ m' := by
  by_cases hden : α.den = 1
  · -- If `α.den = 1`, `α` is a nonzero integer, so `α ∉ freqSetNonzero m'` for ALL `m' ≥ 1`!
    refine ⟨2, Nat.prime_two, fun m' hm' hmem => ?_⟩
    exfalso
    have hmem_f : α ∈ freqSet m' := Finset.mem_of_mem_erase hmem
    have hne0 : α ≠ 0 := Finset.ne_of_mem_erase hmem
    rcases Finset.mem_image.mp hmem_f with ⟨r, hr, hr_eq⟩
    have hr_lt : r < m' := Finset.mem_range.mp hr
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0; simp at hr_eq; exact hne0 hr_eq.symm
    have hα_pos : (0 : ℚ) < α := by rw [← hr_eq]; positivity
    have hα_lt1 : α < 1 := by
      rw [← hr_eq, div_lt_one (by exact_mod_cast hm' : (0 : ℚ) < (m' : ℚ))]
      exact_mod_cast hr_lt
    have hα_int : α = (α.num : ℚ) := by
      have := (Rat.num_div_den α).symm
      rw [hden, Nat.cast_one, div_one] at this
      exact this
    have hnum_pos : (0 : ℤ) < α.num := by
      have : (0 : ℚ) < (α.num : ℚ) := hα_int ▸ hα_pos
      exact_mod_cast this
    have hnum_lt1 : α.num < 1 := by
      have : (α.num : ℚ) < 1 := hα_int ▸ hα_lt1
      exact_mod_cast this
    omega
  · -- Otherwise `α.den ≥ 2`, so `p = α.den.minFac` is prime and divides `m'` whenever `α ∈ Z_{m'}^*`.
    have hden_ge2 : 2 ≤ α.den := by have := α.den_pos; omega
    let p := α.den.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd_den : p ∣ α.den := Nat.minFac_dvd α.den
    refine ⟨p, hp, fun m' hm' hmem => ?_⟩
    have hmem_f : α ∈ freqSet m' := Finset.mem_of_mem_erase hmem
    rcases Finset.mem_image.mp hmem_f with ⟨r, _, hr_eq⟩
    have hdivInt : α = Rat.divInt (r : ℤ) (m' : ℤ) := by
      rw [← hr_eq, Rat.divInt_eq_div]
      simp
    have hden_dvd : (α.den : ℤ) ∣ (m' : ℤ) := by
      rw [hdivInt]
      exact Rat.den_dvd (r : ℤ) (m' : ℤ)
    have hden_dvd_nat : α.den ∣ m' := by exact_mod_cast hden_dvd
    exact dvd_trans hp_dvd_den hden_dvd_nat

/-- **Repaired `(S, S')`-Averaged `Lemma 4.3` of GGS23 (`0` `MeasureTheory`):**
If `∀ p prime, ∑_{b : p ∣ m b} μ b ≤ ε`, then averaging over independent `(a, b) ~ μ × μ` yields
`∑ a, ∑ b, μ a * μ b * √(∑_{α ∈ Z_{m b}^*} |Ŝ_a(α)|²) ≤ √ε`. -/
theorem ggs23_lemma_4_3 {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a : ι, μ a = 1)
    (m : ι → ℕ) (S : ι → ℕ → ℝ)
    (hm : ∀ a, 1 ≤ m a) (hper : ∀ a, IsPeriodicSeq (m a) (S a)) (hbnd : ∀ a d, |S a d| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hprime : ∀ p : ℕ, Nat.Prime p → ∑ b ∈ Finset.univ.filter (fun b => p ∣ m b), μ b ≤ ε) :
    ∑ a : ι, ∑ b : ι,
        μ a * μ b * Real.sqrt (∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α)) ≤
      Real.sqrt ε := by
  -- Step 1: Bound the squared expectation `∑ a, ∑ b, μ a * μ b * ∑_{α ∈ Z_{m b}^*} |Ŝ_a(α)|² ≤ ε`.
  have hsq_exp :
      ∑ a : ι, ∑ b : ι,
          μ a * μ b * ∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α) ≤ ε := by
    have hinner : ∀ a : ι,
        ∑ b : ι, μ b * ∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α) ≤ ε := by
      intro a
      -- Restrict `α` to `freqSetNonzero (m a)` since `dft (m a) (S a) α = 0` outside `freqSet (m a)`.
      have hcut : ∀ b : ι,
          ∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α) =
            ∑ α ∈ freqSetNonzero (m a),
              if α ∈ freqSetNonzero (m b) then Complex.normSq (dft (m a) (S a) α) else 0 := by
        intro b
        rw [← Finset.sum_filter]
        have h1 : (freqSetNonzero (m a)).filter (fun α => α ∈ freqSetNonzero (m b)) =
            (freqSetNonzero (m b)).filter (fun α => α ∈ freqSetNonzero (m a)) := by
          ext α; simp [and_comm]
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot => ?_
        have hne0 : α ≠ 0 := Finset.ne_of_mem_erase hα
        have hnot_ma : α ∉ freqSet (m a) := fun hmem =>
          hnot (Finset.mem_filter.mpr ⟨hα, Finset.mem_erase.mpr ⟨hne0, hmem⟩⟩)
        unfold dft
        rw [ite_eq_right hnot_ma, map_zero]
      simp_rw [hcut, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ α ∈ freqSetNonzero (m a),
              ∑ b : ι, μ b *
                (if α ∈ freqSetNonzero (m b) then Complex.normSq (dft (m a) (S a) α) else 0)
          = ∑ α ∈ freqSetNonzero (m a),
              Complex.normSq (dft (m a) (S a) α) *
                ∑ b ∈ Finset.univ.filter (fun b => α ∈ freqSetNonzero (m b)), μ b := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        _ ≤ ∑ α ∈ freqSetNonzero (m a), Complex.normSq (dft (m a) (S a) α) * ε := by
              refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
              obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd_of_mem_freqSetNonzero (α := α)
              have hsub : Finset.univ.filter (fun b => α ∈ freqSetNonzero (m b)) ⊆
                  Finset.univ.filter (fun b => p ∣ m b) := by
                intro b hb
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
                  hpdvd (m b) (hm b) (Finset.mem_filter.mp hb).2⟩
              exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hμ_nn b)
                (hprime p hp)
        _ = (∑ α ∈ freqSetNonzero (m a), Complex.normSq (dft (m a) (S a) α)) * ε :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ε := by
              refine mul_le_mul_of_nonneg_right ?_ hε
              calc ∑ α ∈ freqSetNonzero (m a), Complex.normSq (dft (m a) (S a) α)
                  ≤ ∑ α ∈ freqSet (m a), Complex.normSq (dft (m a) (S a) α) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
                        fun _ _ _ => Complex.normSq_nonneg _
                _ = (1 / (m a : ℝ)) * ∑ j ∈ Finset.range (m a), (S a j) ^ 2 :=
                      parseval_l2_normSq (hm a) (hper a)
                _ ≤ (1 / (m a : ℝ)) * ∑ _j ∈ Finset.range (m a), (1 : ℝ) := by
                      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
                      have h1 := hbnd a j
                      rw [← sq_abs (S a j)]
                      nlinarith [abs_nonneg (S a j)]
                _ = 1 := by
                      have hma_pos := hm a
                      have hmaR : (m a : ℝ) ≠ 0 := by exact_mod_cast (by omega : m a ≠ 0)
                      simp [hmaR]
        _ = ε := one_mul ε
    calc ∑ a : ι, ∑ b : ι,
            μ a * μ b * ∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α)
        = ∑ a : ι, μ a * ∑ b : ι,
            μ b * ∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a : ι, μ a * ε := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hinner a) (hμ_nn a)
      _ = ε := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  -- Step 2: Apply Cauchy–Schwarz over `ι × ι` to get `E[√X] ≤ √(E[X]) ≤ √ε`.
  let u : ι × ι → ℝ := fun p => Real.sqrt (μ p.1 * μ p.2)
  let v : ι × ι → ℝ := fun p =>
    Real.sqrt (μ p.1 * μ p.2) *
      Real.sqrt (∑ α ∈ freqSetNonzero (m p.2), Complex.normSq (dft (m p.1) (S p.1) α))
  have hcs := finset_cauchy_schwarz (Finset.univ : Finset (ι × ι)) u v
  have hlhs_eq : ∑ p : ι × ι, u p * v p =
      ∑ a : ι, ∑ b : ι,
        μ a * μ b * Real.sqrt (∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [u, v]
    rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hμ_nn a) (hμ_nn b))]
  have hu2 : ∑ p : ι × ι, (u p) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a b : ι, (u (a, b)) ^ 2 = μ a * μ b := fun a b =>
      Real.sq_sqrt (mul_nonneg (hμ_nn a) (hμ_nn b))
    simp_rw [hterm]
    rw [← Finset.sum_mul_sum, hμ_sum, one_mul]
  have hv2 : ∑ p : ι × ι, (v p) ^ 2 =
      ∑ a : ι, ∑ b : ι,
        μ a * μ b * ∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ_nn a) (hμ_nn b)),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
  rw [hlhs_eq, hu2, hv2, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le (le_trans hcs hsq_exp)

/-- **`Lemma 3.9` of GGS23 (Generalized to Any `L ≥ n³`, `n ≥ 100000`):**
Given a finite distribution `μ` over `m`-periodic sequences `S : ι → ℕ → ℝ` with `1 ≤ m a ≤ 10 * n`,
`|S a d| ≤ 1`, average bias `|(1/L) ∑_{d < L} E[S_d]| ≤ 1/10`, and prime divisibility mass
`P[p ∣ m] ≤ 11/20` for every prime `p`, there exists `d < L` such that `|E[S_d]| ≤ 9/10`. -/
theorem ggs23_lemma_3_9 {ι : Type*} [Fintype ι] (n L : ℕ) (hn : 100000 ≤ n) (hL : n ^ 3 ≤ L)
    (μ : ι → ℝ) (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a : ι, μ a = 1)
    (m : ι → ℕ) (S : ι → ℕ → ℝ)
    (hm : ∀ a, 1 ≤ m a ∧ m a ≤ 10 * n)
    (hper : ∀ a, IsPeriodicSeq (m a) (S a))
    (hbnd : ∀ a d, |S a d| ≤ 1)
    (hmean : |(1 / (L : ℝ)) * ∑ d ∈ Finset.range L, ∑ a : ι, μ a * S a d| ≤ 1 / 10)
    (hprime : ∀ p : ℕ, Nat.Prime p →
      ∑ b ∈ Finset.univ.filter (fun b => p ∣ m b), μ b ≤ 11 / 20) :
    ∃ d ∈ Finset.range L, |∑ a : ι, μ a * S a d| ≤ 9 / 10 := by
  have hL_pos : 1 ≤ L := le_trans (Nat.one_le_pow 3 n (by omega)) hL
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h41 := ggs23_prop_4_1 n L hL_pos μ hμ_nn hμ_sum m S hm hper hbnd
  have h43 := ggs23_lemma_4_3 μ hμ_nn hμ_sum m S (fun a => (hm a).1) hper hbnd (by norm_num) hprime
  -- Bound `E_{a,b}[Re ⟨Ŝ_a, Ŝ_b⟩] ≤ E_{a,b}[Ŝ_a(0) Ŝ_b(0)] + √(11/20)`.
  have hf_le :
      ∑ a : ι, ∑ b : ι, μ a * μ b *
          (∑ α ∈ freqSet (m a * m b), dft (m a) (S a) α * (starRingEnd ℂ) (dft (m b) (S b) α)).re ≤
        ∑ a : ι, ∑ b : ι, μ a * μ b * (dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re +
          Real.sqrt (11 / 20) := by
    have hpw :
        ∑ a : ι, ∑ b : ι, μ a * μ b *
            (∑ α ∈ freqSet (m a * m b), dft (m a) (S a) α * (starRingEnd ℂ) (dft (m b) (S b) α)).re ≤
          ∑ a : ι, ∑ b : ι, μ a * μ b *
            ((dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re +
              Real.sqrt (∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α))) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left
          (ggs23_prop_4_2 (hm a).1 (hm b).1 (hper b) (hbnd b))
          (mul_nonneg (hμ_nn a) (hμ_nn b))
    have hsplit :
        ∑ a : ι, ∑ b : ι, μ a * μ b *
            ((dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re +
              Real.sqrt (∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α))) =
          (∑ a : ι, ∑ b : ι, μ a * μ b * (dft (m a) (S a) 0).re * (dft (m b) (S b) 0).re) +
          (∑ a : ι, ∑ b : ι, μ a * μ b *
            Real.sqrt (∑ α ∈ freqSetNonzero (m b), Complex.normSq (dft (m a) (S a) α))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    linarith
  -- Numeric bounds: `√(11/20) ≤ 3/4`, `200 n² / L ≤ 1/100`, `40 n / L ≤ 1/100`, `mean² ≤ 1/100`.
  have hsqrt : Real.sqrt (11 / 20 : ℝ) ≤ 3 / 4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hL_ge_n3 : (n : ℝ) ^ 3 ≤ (L : ℝ) := by exact_mod_cast hL
  have hn_ge : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have herr1 : 200 * (n : ℝ) ^ 2 / (L : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hL_posR (by norm_num)]
    have h1 : 20000 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have : (20000 : ℝ) ≤ (n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      linarith [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]
    linarith
  have herr2 : 40 * (n : ℝ) / (L : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hL_posR (by norm_num)]
    have h1 : 4000 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : (4000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (le_of_lt hn_posR)
      linarith [show (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 by ring]
    linarith
  have hmean_sq : ((1 / (L : ℝ)) * ∑ d ∈ Finset.range L, ∑ a : ι, μ a * S a d) ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hmean 2
    linarith [show ((1 / 10 : ℝ) ^ 2) = 1 / 100 by norm_num]
  have h41_1 := (abs_le.mp h41.1).2
  have h41_2 := (abs_le.mp h41.2).1
  -- Conclude `(1/L) ∑_{d < L} (E[S_d])² ≤ 78/100 < 81/100 = (9/10)²`.
  have havg_lt : (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, (∑ a : ι, μ a * S a d) ^ 2 < 81 / 100 := by
    linarith
  -- By averaging, some `d ∈ range L` satisfies `(E[S_d])² ≤ 81/100`, hence `|E[S_d]| ≤ 9/10`.
  by_contra hnone
  push Not at hnone
  have hall_gt : ∀ d ∈ Finset.range L, (81 / 100 : ℝ) < (∑ a : ι, μ a * S a d) ^ 2 := by
    intro d hd
    have hgt := hnone d hd
    rw [← sq_abs]
    nlinarith
  have hsum_ge : (81 / 100 : ℝ) ≤ (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, (∑ a : ι, μ a * S a d) ^ 2 := by
    calc (81 / 100 : ℝ)
        = (1 / (L : ℝ)) * ∑ _d ∈ Finset.range L, (81 / 100 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [ne_of_gt hL_posR]
      _ ≤ (1 / (L : ℝ)) * ∑ d ∈ Finset.range L, (∑ a : ι, μ a * S a d) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => le_of_lt (hall_gt d hd))
              (by positivity)
  linarith

/-! ## Section 4: `Theorem 1.5`, `Theorem 1.2`, `Corollary 1.3`, `Remark 1.4`, & Refutations -/

/-- **Amplified `Theorem 1.5` (Finite-Horizon Form, `ε = 10⁻⁴`, `n ≥ 10¹⁰`, `N > n³⁴`):**
No `n`-state Markov chain (`n ≥ 10¹⁰`) can `(N, M_thr)`-solve the `10⁻⁴`-pseudo-deterministic
approximate threshold problem up to horizon `Tmax ≥ M_thr + n⁵ + n²` whenever `n³⁴ < N`. -/
theorem ggs23_theorem_1_5_amplified {n N M_thr Tmax : ℕ} (M : StreamingThresholdChain n)
    (U : Finset (Fin n)) (hn : 10 ^ 10 ≤ n) (hN : n ^ 34 < N)
    (hTmax : M_thr + n ^ 5 + n ^ 2 ≤ Tmax)
    (hsol : SolvesApproxThresholdUpTo M U N M_thr Tmax (1 / 10000)) : False := by
  have hn1 : 1 ≤ n := by omega
  -- Step 1: `Lemma 3.1` gives `1 ≤ t ≤ N/100` and good set `S` with `P[x_t ∈ S] ≥ 1/2`.
  obtain ⟨t, S, ht1, ht_le, hS_mass, hS_ret⟩ := ggs23_lemma_3_1 M (by omega) hN
  have hS_ret' : ∀ v ∈ S,
      (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r ∧
      1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v := hS_ret
  -- Step 2: `Lemma 3.5` on `S` with exact marginal weights `goodMarginalWeight M t S`.
  let m_per : Fin n → ℕ := fun v => modeReturnPeriod M hn1 v
  let w_marg : Fin n → ℝ := goodMarginalWeight M t S
  have hZ_ge : (1 / 3 : ℝ) ≤ goodEventMass M t S := by
    unfold goodEventMass
    calc (1 / 3 : ℝ) ≤ (99 / 100 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (99 / 100 : ℝ) * ∑ v ∈ S, stateDist M t v := by linarith
      _ = ∑ v ∈ S, stateDist M t v * (99 / 100 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ v ∈ S, stateDist M t v * pEv M v :=
            Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (pEv_ge_99_div_100 M (by omega) v (hS_ret v hv).2)
                (stateDist_nonneg M t v)
  have hZ_pos : 0 < goodEventMass M t S := by linarith
  have hm_bnd : ∀ v ∈ S, 1 ≤ m_per v ∧ m_per v ≤ 10 * n := fun v _ =>
    ⟨(modeReturnPeriod_spec M hn1 v).1, (modeReturnPeriod_spec M hn1 v).2.1⟩
  have hw_nn : ∀ v ∈ S, 0 ≤ w_marg v := fun v hv =>
    div_nonneg (mul_nonneg (stateDist_nonneg M t v)
      (le_trans (by norm_num) (pEv_ge_99_div_100 M (by omega) v (hS_ret v hv).2))) (le_of_lt hZ_pos)
  have hw_sum : ∑ v ∈ S, w_marg v = 1 := by
    unfold w_marg goodMarginalWeight
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have h35 := ggs23_lemma_3_5 n hn S m_per w_marg hm_bnd hw_nn hw_sum
  let β := globalPeriod n S m_per w_marg
  have hβ1 : 1 ≤ β := h35.1
  have hβ2 : β ≤ n ^ 2 := h35.2.2.1
  have hred := h35.2.2.2.1
  have hprime_v := h35.2.2.2.2
  -- Step 3: `Lemma 3.6` gives `a ≥ N / (2 β)` with `|F̄_a - 1/2| ≤ 1/100` and `a β + n⁵ ≤ Tmax`.
  let L_blk := n ^ 5 / β
  obtain ⟨a, ha_ge, ha_Tmax, hFa⟩ := ggs23_lemma_3_6 M U hn hN hβ1 hβ2 hTmax hsol
  have hL_ge_n3 : n ^ 3 ≤ L_blk := by
    dsimp only [L_blk]
    rw [Nat.le_div_iff_mul_le hβ1]
    calc n ^ 3 * β ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul_left _ hβ2
      _ = n ^ 5 := by ring
  have hL_pos : 1 ≤ L_blk := le_trans (Nat.one_le_pow 3 n (by omega)) hL_ge_n3
  have hLβ_le : L_blk * β ≤ n ^ 5 := Nat.div_mul_le_self (n ^ 5) β
  -- Verify `T' = a * β - t > n ^ 33` and `a * β ≥ t`.
  have haβ_ge : N / 2 - β ≤ a * β := by
    have h1 : (N / (2 * β)) * β ≤ a * β := Nat.mul_le_mul_right β ha_ge
    have hdiv := Nat.div_add_mod N (2 * β)
    have hmod : N % (2 * β) < 2 * β := Nat.mod_lt N (by omega)
    have h2 : 2 * ((N / (2 * β)) * β) = (2 * β) * (N / (2 * β)) := by ring
    omega
  have hT'_gt : n ^ 33 < a * β - t := by
    have h1 : 10 * n ^ 33 < n ^ 34 := by
      have h10 : 10 < n := by omega
      calc 10 * n ^ 33 < n * n ^ 33 := Nat.mul_lt_mul_of_pos_right h10 (by positivity)
        _ = n ^ 34 := by ring
    have h2 : 10 * n ^ 2 < n ^ 33 := by
      have h31 : 10 < n ^ 31 := lt_of_lt_of_le (by omega : 10 < n) (Nat.le_self_pow (by norm_num) n)
      calc 10 * n ^ 2 < n ^ 31 * n ^ 2 := Nat.mul_lt_mul_of_pos_right h31 (by positivity)
        _ = n ^ 33 := by rw [← pow_add]
    omega
  have ht_le_aβ : t ≤ a * β := by omega
  let T' := a * β - t
  have hT'_add : T' + t = a * β := Nat.sub_add_cancel ht_le_aβ
  -- Step 4: `Lemma 3.7` & `Lemma 3.8` on `s_i = (a + i) * β ∈ [a * β, a * β + n⁵]`.
  have hs_mem : ∀ i ∈ Finset.range L_blk, (a + i) * β ∈ Finset.Icc (T' + t) (T' + t + n ^ 5) := by
    intro i hi
    have hilt : i < L_blk := Finset.mem_range.mp hi
    rw [hT'_add, Finset.mem_Icc]
    refine ⟨Nat.mul_le_mul_right β (Nat.le_add_right a i), ?_⟩
    rw [Nat.add_mul]
    have : i * β ≤ L_blk * β := Nat.mul_le_mul_right β (le_of_lt hilt)
    omega
  have hclose : ∀ i ∈ Finset.range L_blk,
      |omegaBar M hn1 t S U T' ((a + i) * β) - thresholdInd M U ((a + i) * β)| ≤ 1 / 100 := by
    intro i hi
    have hsi := hs_mem i hi
    have h37 := ggs23_lemma_3_7 M hn t S U hT'_gt hsi hS_mass hS_ret'
    have hleT : (a + i) * β ≤ Tmax := by
      have := (Finset.mem_Icc.mp hsi).2; rw [hT'_add] at this; omega
    have hω_le1 : omegaBar M hn1 t S U T' ((a + i) * β) ≤ 1 := by
      unfold omegaBar
      calc ∑ v ∈ S, goodMarginalWeight M t S v *
              ∑ ℓ, pTyp M hn1 v ℓ * ∑ w ∈ U, omegaDist M hn1 v ℓ T' t ((a + i) * β) w
          ≤ ∑ v ∈ S, goodMarginalWeight M t S v * 1 := by
              refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw_nn v hv)
              calc ∑ ℓ, pTyp M hn1 v ℓ * ∑ w ∈ U, omegaDist M hn1 v ℓ T' t ((a + i) * β) w
                  ≤ ∑ ℓ, pTyp M hn1 v ℓ * 1 := by
                      refine Finset.sum_le_sum fun ℓ _ =>
                        mul_le_mul_of_nonneg_left ?_
                          ((pTyp_prob M (by omega) v (hS_ret v hv).1 (hS_ret v hv).2).1 ℓ)
                      have hdist := (ggs23_lemma_3_4 M hn v (hS_ret v hv).2 ℓ hT'_gt).1.1 _ hsi
                      calc ∑ w ∈ U, omegaDist M hn1 v ℓ T' t ((a + i) * β) w
                          ≤ ∑ w : Fin n, omegaDist M hn1 v ℓ T' t ((a + i) * β) w :=
                              Finset.sum_le_univ_sum_of_nonneg hdist.1
                        _ = 1 := hdist.2
                _ = 1 := by simp [(pTyp_prob M (by omega) v (hS_ret v hv).1 (hS_ret v hv).2).2]
        _ = 1 := by simp only [mul_one]; exact hw_sum
    have hω_nn : 0 ≤ omegaBar M hn1 t S U T' ((a + i) * β) := by
      unfold omegaBar
      refine Finset.sum_nonneg fun v hv => mul_nonneg (hw_nn v hv)
        (Finset.sum_nonneg fun ℓ _ => mul_nonneg
          ((pTyp_prob M (by omega) v (hS_ret v hv).1 (hS_ret v hv).2).1 ℓ)
          (Finset.sum_nonneg fun w _ =>
            ((ggs23_lemma_3_4 M hn v (hS_ret v hv).2 ℓ hT'_gt).1.1 _ hsi).1 w))
    rcases hsol.2.2 ((a + i) * β) hleT with h0 | h1
    · have hle := h37.1 h0
      unfold thresholdInd
      rw [ite_eq_left h0, sub_zero, abs_of_nonneg hω_nn]
      exact hle
    · have hge := h37.2 h1
      unfold thresholdInd
      rw [ite_eq_right (by linarith)]
      rw [abs_le]
      constructor <;> linarith
  have h38 := ggs23_lemma_3_8 M hn1 t S U T' β L_blk a hL_pos hFa hclose
  -- Step 5: Construct the `[-1, 1]` periodic ensemble on `ι := {v // v ∈ S} × (Fin (n^14) → Fin (n^18))`
  -- and apply `Lemma 3.9`!
  let ι := {v : Fin n // v ∈ S} × (Fin (n ^ 14) → Fin (n ^ 18))
  let μ : ι → ℝ := fun p => w_marg p.1.val * pTyp M hn1 p.1.val p.2
  let M_seq : ι → ℕ := fun p => reducedPeriod n S m_per w_marg p.1.val
  -- Define each sequence periodically for ALL `d : ℕ` using `d % M_seq p` (agrees with `ω` on `d < L_blk`!).
  let S_seq : ι → ℕ → ℝ := fun p d =>
    2 * (∑ w ∈ U, omegaDist M hn1 p.1.val p.2 T' t ((a + d % M_seq p) * β) w) - 1
  have hμ_nn : ∀ p : ι, 0 ≤ μ p := fun p =>
    mul_nonneg (hw_nn p.1.val p.1.property)
      ((pTyp_prob M (by omega) p.1.val (hS_ret p.1.val p.1.property).1
        (hS_ret p.1.val p.1.property).2).1 p.2)
  have hμ_sum : ∑ p : ι, μ p = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ v : {v : Fin n // v ∈ S}, ∑ ℓ, μ (v, ℓ) = w_marg v.val := fun v => by
      dsimp only [μ]
      rw [← Finset.mul_sum,
        (pTyp_prob M (by omega) v.val (hS_ret v.val v.property).1 (hS_ret v.val v.property).2).2,
        mul_one]
    simp_rw [hinner]
    rw [Finset.sum_coe_sort S w_marg]
    exact hw_sum
  have hM_bnd : ∀ p : ι, 1 ≤ M_seq p ∧ M_seq p ≤ 10 * n := fun p =>
    ⟨(hred p.1.val p.1.property).1, (hred p.1.val p.1.property).2.1⟩
  have hper_seq : ∀ p : ι, IsPeriodicSeq (M_seq p) (S_seq p) := fun p i => by
    dsimp only [S_seq]
    rw [Nat.add_mod_right]
  -- Crucial agreement: for every `p : ι` and `d < L_blk`, `S_seq p d = 2 * P_{ω_{v,ℓ,(a+d)β}}[U] - 1`!
  have hagree : ∀ (p : ι) (d : ℕ), d < L_blk →
      S_seq p d = 2 * (∑ w ∈ U, omegaDist M hn1 p.1.val p.2 T' t ((a + d) * β) w) - 1 := by
    intro p d hd
    dsimp only [S_seq]
    have hMp_pos : 1 ≤ M_seq p := (hM_bnd p).1
    have hMp_lt_L : M_seq p ≤ L_blk := by
      have h10n_le_n3 : 10 * n ≤ n ^ 3 := by
        have h10 : 10 ≤ n ^ 2 := by
          calc 10 ≤ n := by omega
            _ ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        calc 10 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right n h10
          _ = n ^ 3 := by ring
      exact le_trans (hM_bnd p).2 (le_trans h10n_le_n3 hL_ge_n3)
    have hrem_lt : d % M_seq p < L_blk := lt_of_lt_of_le (Nat.mod_lt d hMp_pos) hMp_lt_L
    have hs1 := hs_mem (d % M_seq p) (Finset.mem_range.mpr hrem_lt)
    have hs2 := hs_mem d (Finset.mem_range.mpr hd)
    have hmod_eq : ((a + d % M_seq p) * β) % m_per p.1.val = ((a + d) * β) % m_per p.1.val := by
      have hdvd : m_per p.1.val ∣ M_seq p * β := (hred p.1.val p.1.property).2.2
      have hdiv_mod : d = M_seq p * (d / M_seq p) + d % M_seq p := (Nat.div_add_mod d (M_seq p)).symm
      have heq : (a + d) * β = (a + d % M_seq p) * β + (M_seq p * β) * (d / M_seq p) := by
        conv_lhs => rw [hdiv_mod]
        ring
      rcases hdvd with ⟨c, hc⟩
      rw [heq, hc, mul_assoc, Nat.add_mul_mod_self_left]
    have h34_per := (ggs23_lemma_3_4 M hn p.1.val (hS_ret p.1.val p.1.property).2 p.2 hT'_gt).1.2
      _ hs1 _ hs2 hmod_eq
    congr 2
    exact Finset.sum_congr rfl fun w _ => h34_per w
  have hbnd_seq : ∀ p d, |S_seq p d| ≤ 1 := by
    intro p d
    have hMp_pos : 1 ≤ M_seq p := (hM_bnd p).1
    have hMp_le_L : M_seq p ≤ L_blk := by
      have h10n : 10 * n ≤ n ^ 3 := by
        have h10 : 10 ≤ n ^ 2 := le_trans (by omega : 10 ≤ n) (Nat.le_self_pow (by norm_num) n)
        calc 10 * n ≤ n ^ 2 * n := Nat.mul_le_mul_right n h10
          _ = n ^ 3 := by ring
      exact le_trans (hM_bnd p).2 (le_trans h10n hL_ge_n3)
    have hrem_mem := hs_mem (d % M_seq p) (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt d hMp_pos) hMp_le_L))
    have hdist := (ggs23_lemma_3_4 M hn p.1.val (hS_ret p.1.val p.1.property).2 p.2 hT'_gt).1.1 _ hrem_mem
    have hsum_nn : 0 ≤ ∑ w ∈ U, omegaDist M hn1 p.1.val p.2 T' t ((a + d % M_seq p) * β) w :=
      Finset.sum_nonneg fun w _ => hdist.1 w
    have hsum_le1 : ∑ w ∈ U, omegaDist M hn1 p.1.val p.2 T' t ((a + d % M_seq p) * β) w ≤ 1 :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg hdist.1) (le_of_eq hdist.2)
    dsimp only [S_seq]
    rw [abs_le]; constructor <;> linarith
  -- Expected value `∑ p, μ p * S_seq p d = 2 * omegaBar ((a + d) * β) - 1` for every `d < L_blk`!
  have hE_eq : ∀ d < L_blk,
      ∑ p : ι, μ p * S_seq p d = 2 * omegaBar M hn1 t S U T' ((a + d) * β) - 1 := by
    intro d hd
    have hrew : ∀ p : ι, μ p * S_seq p d =
        2 * (μ p * ∑ w ∈ U, omegaDist M hn1 p.1.val p.2 T' t ((a + d) * β) w) - μ p := fun p => by
      rw [hagree p d hd]; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum]
    congr 2
    rw [Fintype.sum_prod_type]
    unfold omegaBar
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [μ, w_marg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have hmean : |(1 / (L_blk : ℝ)) * ∑ d ∈ Finset.range L_blk, ∑ p : ι, μ p * S_seq p d| ≤ 1 / 10 := by
    have hsum_rew : ∑ d ∈ Finset.range L_blk, ∑ p : ι, μ p * S_seq p d =
        2 * (∑ d ∈ Finset.range L_blk, omegaBar M hn1 t S U T' ((a + d) * β)) - (L_blk : ℝ) := by
      have h1 : ∀ d ∈ Finset.range L_blk,
          ∑ p : ι, μ p * S_seq p d = 2 * omegaBar M hn1 t S U T' ((a + d) * β) - 1 :=
        fun d hd => hE_eq d (Finset.mem_range.mp hd)
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum_rew]
    have hL_ne : (L_blk : ℝ) ≠ 0 := by exact_mod_cast (by omega : L_blk ≠ 0)
    have hlin : (1 / (L_blk : ℝ)) *
        (2 * ∑ d ∈ Finset.range L_blk, omegaBar M hn1 t S U T' ((a + d) * β) - (L_blk : ℝ)) =
        2 * ((1 / (L_blk : ℝ)) * ∑ d ∈ Finset.range L_blk, omegaBar M hn1 t S U T' ((a + d) * β) -
          1 / 2) := by
      field_simp [hL_ne]
    rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hprime_ι : ∀ p : ℕ, Nat.Prime p →
      ∑ b ∈ Finset.univ.filter (fun b : ι => p ∣ M_seq b), μ b ≤ 11 / 20 := by
    intro p hp
    have hsum_eq : ∑ b ∈ Finset.univ.filter (fun b : ι => p ∣ M_seq b), μ b =
        ∑ v ∈ S.filter (fun v => p ∣ reducedPeriod n S m_per w_marg v), w_marg v := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hinner : ∀ v : {v : Fin n // v ∈ S},
          ∑ ℓ, (if p ∣ M_seq (v, ℓ) then μ (v, ℓ) else 0) =
            if p ∣ reducedPeriod n S m_per w_marg v.val then w_marg v.val else 0 := fun v => by
        dsimp only [M_seq, μ]
        by_cases hd : p ∣ reducedPeriod n S m_per w_marg v.val
        · simp only [ite_eq_left hd, ← Finset.mul_sum,
            (pTyp_prob M (by omega) v.val (hS_ret v.val v.property).1 (hS_ret v.val v.property).2).2,
            mul_one]
        · simp [ite_eq_right hd]
      simp_rw [hinner]
      rw [Finset.sum_coe_sort S (fun v => if p ∣ reducedPeriod n S m_per w_marg v then w_marg v else 0),
        ← Finset.sum_filter]
    rw [hsum_eq]
    exact le_of_lt (hprime_v p hp)
  -- Invoke `Lemma 3.9` -> contradiction with `Lemma 3.7`!
  obtain ⟨d, hd_mem, hd_le⟩ := ggs23_lemma_3_9 n L_blk (by omega) hL_ge_n3 μ hμ_nn hμ_sum
    M_seq S_seq hM_bnd hper_seq hbnd_seq hmean hprime_ι
  have hd_lt : d < L_blk := Finset.mem_range.mp hd_mem
  rw [hE_eq d hd_lt] at hd_le
  have hsd_mem := hs_mem d hd_mem
  have h37d := ggs23_lemma_3_7 M hn t S U hT'_gt hsd_mem hS_mass hS_ret'
  have hleT : (a + d) * β ≤ Tmax := by
    have := (Finset.mem_Icc.mp hsd_mem).2; rw [hT'_add] at this; omega
  rw [abs_le] at hd_le
  rcases hsol.2.2 ((a + d) * β) hleT with h0 | h1
  · have := h37d.1 h0; linarith
  · have := h37d.2 h1; linarith

/-- **Finite-Horizon `Theorem 1.5` (Unamplified `ε = 1/3`, All `n : ℕ`):**
If `(M, U)` on `Fin n` solves `(N, M_thr)`-thresholding up to `Tmax ≥ M_thr + (n^162)^5 + (n^162)^2`
with error `1/3`, then `2 ≤ n` and `N ≤ n ^ 5508`. -/
theorem ggs23_theorem_1_5_upTo {n N M_thr Tmax : ℕ} (M : StreamingThresholdChain n)
    (U : Finset (Fin n)) (hTmax : M_thr + (n ^ 162) ^ 5 + (n ^ 162) ^ 2 ≤ Tmax)
    (hsol : SolvesApproxThresholdUpTo M U N M_thr Tmax (1 / 3)) :
    2 ≤ n ∧ N ≤ n ^ 5508 := by
  have hn2 : 2 ≤ n := solvesApproxThresholdUpTo_two_le_states hsol (by omega) (by norm_num)
  refine ⟨hn2, ?_⟩
  by_contra hgt
  push Not at hgt
  have hamp := tensorChain_162_amplifies_upTo hsol hn2
  have hN_gt : (n ^ 162) ^ 34 < N := by
    have hexp : (n ^ 162) ^ 34 = n ^ 5508 := by
      rw [← pow_mul]
    rw [hexp]
    exact hgt
  exact ggs23_theorem_1_5_amplified (tensorChain M 162) (majAcceptSet U 162)
    hamp.1 hN_gt hTmax hamp.2

/-- **`Theorem 1.5` of GGS23 (Unbounded Markov Chain Formulation, `0` Black-Boxes):**
For any `f : ℕ → ℕ` and any `n`-state pseudo-deterministic Markov chain `(M, U)` that
`(N, f N)`-solves the approximate threshold problem (`Definition 3`), `2 ≤ n` and `N ≤ n ^ 5508`. -/
theorem ggs23_theorem_1_5 {n N : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n))
    (f : ℕ → ℕ) (hsol : SolvesApproxThreshold M U N f (1 / 3)) :
    2 ≤ n ∧ N ≤ n ^ 5508 :=
  ggs23_theorem_1_5_upTo M U le_rfl
    (solvesApproxThreshold_to_upTo hsol (f N + (n ^ 162) ^ 5 + (n ^ 162) ^ 2))

/-- A `b`-bit randomized streaming algorithm over alphabet `Alph` with outputs in `Out`, represented
as a `2 ^ b`-state time-homogeneous Markov transition system driven by incoming stream tokens. -/
structure PseudoDetStreamingAlgo (Alph Out : Type) (b : ℕ) where
  -- Initial `b`-bit memory state.
  start : Fin (2 ^ b)
  -- Per-token transition probabilities `step s x s'`.
  step : Fin (2 ^ b) → Alph → Fin (2 ^ b) → ℝ
  -- Nonnegativity of transition probabilities.
  step_nonneg : ∀ s x s', 0 ≤ step s x s'
  -- Row-stochasticity for every state `s` and token `x`.
  step_sum_one : ∀ s x, ∑ s' : Fin (2 ^ b), step s x s' = 1
  -- Deterministic output readout function from the final `b`-bit state.
  out : Fin (2 ^ b) → Out

/-- Exact state distribution of `A : PseudoDetStreamingAlgo Alph Out b` after reading stream `σ`. -/
def PseudoDetStreamingAlgo.streamDist {Alph Out : Type} {b : ℕ}
    (A : PseudoDetStreamingAlgo Alph Out b) : List Alph → Fin (2 ^ b) → ℝ
  | [] => fun s => if s = A.start then 1 else 0
  | x :: xs => fun s => ∑ u : Fin (2 ^ b), A.streamDist xs u * A.step u x s

/-- Output probability `P[A(σ) = y]` for a stream `σ` (reading `σ` in reverse order, or equivalently
applying `streamDist` to `σ.reverse` — on constant streams `replicate t σ₀` both coincide!). -/
def PseudoDetStreamingAlgo.outProb {Alph Out : Type} [DecidableEq Out] {b : ℕ}
    (A : PseudoDetStreamingAlgo Alph Out b) (σ : List Alph) (y : Out) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => A.out s = y), A.streamDist σ.reverse s

/-- Restrict `A` to unary streams `List.replicate t σ₀` as a `StreamingThresholdChain (2 ^ b)`. -/
def PseudoDetStreamingAlgo.toUnaryChain {Alph Out : Type} {b : ℕ}
    (A : PseudoDetStreamingAlgo Alph Out b) (σ₀ : Alph) : StreamingThresholdChain (2 ^ b) where
  start := A.start
  trans u v := A.step u σ₀ v
  trans_nonneg u v := A.step_nonneg u σ₀ v
  trans_sum_one u := A.step_sum_one u σ₀

/-- Exact agreement between `A.streamDist (List.replicate t σ₀)` and `stateDist (A.toUnaryChain σ₀) t`. -/
theorem streamDist_replicate_eq_stateDist {Alph Out : Type} {b : ℕ}
    (A : PseudoDetStreamingAlgo Alph Out b) (σ₀ : Alph) :
    ∀ (t : ℕ) (s : Fin (2 ^ b)),
      A.streamDist (List.replicate t σ₀) s = stateDist (A.toUnaryChain σ₀) t s
  | 0, s => rfl
  | t + 1, s => by
      simp only [List.replicate_succ, PseudoDetStreamingAlgo.streamDist, stateDist, stepDist]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [streamDist_replicate_eq_stateDist A σ₀ t u]
      rfl

/-- Exact agreement of `A.outProb (List.replicate t σ₀) y` with `acceptProb` of `toUnaryChain`. -/
theorem outProb_replicate_eq_acceptProb {Alph Out : Type} [DecidableEq Out] {b : ℕ}
    (A : PseudoDetStreamingAlgo Alph Out b) (σ₀ : Alph) (y : Out) (t : ℕ) :
    A.outProb (List.replicate t σ₀) y =
      acceptProb (A.toUnaryChain σ₀) (Finset.univ.filter fun s => A.out s = y) t := by
  unfold PseudoDetStreamingAlgo.outProb acceptProb
  rw [List.reverse_replicate]
  exact Finset.sum_congr rfl fun s _ => streamDist_replicate_eq_stateDist A σ₀ t s

/-- **`Definition 1` (Pseudo-Determinism on a Stream Family):**
On every stream `σ` in `Valid`, there exists a canonical output `F σ` produced with probability `≥ 2/3`. -/
def IsPseudoDetStreamOn {Alph Out : Type} [DecidableEq Out] {b : ℕ}
    (A : PseudoDetStreamingAlgo Alph Out b) (Valid : List Alph → Prop) : Prop :=
  ∀ σ, Valid σ → ∃ y : Out, (2 / 3 : ℝ) ≤ A.outProb σ y

/-- **`Theorem 1.2` of GGS23 (`Ω(log N)` Space Lower Bound for Approximate Thresholding):**
For any `f : ℕ → ℕ`, any `b`-bit pseudo-deterministic streaming algorithm solving the
`(N, f N)`-approximate threshold problem on streams over `Alph` (containing some token `σ₀ : Alph`)
satisfies:
1. `1 ≤ b` and `N ≤ 2 ^ (5508 * b)`,
2. `Nat.clog 2 N ≤ 5508 * b`,
3. For `1 ≤ N`: `Real.log (N : ℝ) / (5508 * Real.log 2) ≤ (b : ℝ)`. -/
theorem ggs23_theorem_1_2 {Alph : Type} (σ₀ : Alph) {b N : ℕ} (f : ℕ → ℕ)
    (A : PseudoDetStreamingAlgo Alph Bool b)
    (hpd : IsPseudoDetStreamOn A (fun _ => True))
    (hlo : ∀ t ≤ N, (2 / 3 : ℝ) ≤ A.outProb (List.replicate t σ₀) true)
    (hhi : ∀ t, f N ≤ t → (2 / 3 : ℝ) ≤ A.outProb (List.replicate t σ₀) false) :
    1 ≤ b ∧ N ≤ 2 ^ (5508 * b) ∧ Nat.clog 2 N ≤ 5508 * b ∧
      (1 ≤ N → Real.log (N : ℝ) / (5508 * Real.log 2) ≤ (b : ℝ)) := by
  let U := Finset.univ.filter fun s : Fin (2 ^ b) => A.out s = true
  have hcompl_eq : (Finset.univ.filter fun s : Fin (2 ^ b) => A.out s = false) = Uᶜ := by
    ext s; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    cases A.out s <;> simp
  have hsol : SolvesApproxThreshold (A.toUnaryChain σ₀) U N f (1 / 3) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
    · have h := hlo t ht
      rw [outProb_replicate_eq_acceptProb] at h
      linarith
    · have h := hhi t ht
      rw [outProb_replicate_eq_acceptProb, hcompl_eq] at h
      have hsum := acceptProb_add_compl (A.toUnaryChain σ₀) U t
      linarith
    · rcases hpd (List.replicate t σ₀) trivial with ⟨y, hy⟩
      cases y
      · left
        rw [outProb_replicate_eq_acceptProb, hcompl_eq] at hy
        have hsum := acceptProb_add_compl (A.toUnaryChain σ₀) U t
        linarith
      · right
        rw [outProb_replicate_eq_acceptProb] at hy
        linarith
  obtain ⟨h2le, hNle⟩ := ggs23_theorem_1_5 (A.toUnaryChain σ₀) U f hsol
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have heq0 : b = 0 := by omega
    subst heq0; simp at h2le
  have hN_pow : N ≤ 2 ^ (5508 * b) := by
    rw [← pow_mul, mul_comm] at hNle
    exact hNle
  have hclog : Nat.clog 2 N ≤ 5508 * b := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hN_pow
  refine ⟨hb1, hN_pow, hclog, fun hN1 => ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have hNR : (N : ℝ) ≤ ((2 : ℝ) ^ (5508 * b)) := by exact_mod_cast hN_pow
  have hlog_le := Real.log_le_log (by exact_mod_cast hN1 : (0 : ℝ) < (N : ℝ)) hNR
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le
  linarith

/-- **`Corollary 1.3` of GGS23 (Finite-Horizon `(1 ± 1/2)` Approximate Counting Lower Bound):**
Any `b`-bit pseudo-deterministic streaming algorithm solving `(1 ± 1/2)`-approximate counting for
all stream lengths `t ≤ N_max` satisfies `N_max / 8 ≤ 2 ^ (5508 * b)` (and `1 ≤ b` whenever
`8 ≤ N_max`), giving an unconditional `Ω(log N_max)` bit-space lower bound. -/
theorem ggs23_corollary_1_3 {Alph : Type} (σ₀ : Alph) {b N_max : ℕ}
    (A : PseudoDetStreamingAlgo Alph ℕ b)
    (hpd : IsPseudoDetStreamOn A (fun σ => σ.length ≤ N_max))
    (happrox : ∀ t ≤ N_max, ∃ y : ℕ, (2 / 3 : ℝ) ≤ A.outProb (List.replicate t σ₀) y ∧
      (t : ℝ) / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3 * (t : ℝ) / 2) :
    N_max / 8 ≤ 2 ^ (5508 * b) := by
  let N_thr := N_max / 8
  let M_thr := 4 * N_thr
  by_cases hbig : 2 ^ (5508 * b) < N_thr
  · exfalso
    -- Construct Boolean thresholding post-processing `out' s := decide (2 * A.out s ≤ 3 * N_thr)`.
    let U : Finset (Fin (2 ^ b)) := Finset.univ.filter fun s => 2 * A.out s ≤ 3 * N_thr
    have hM_le_Nmax : M_thr + ((2 ^ b) ^ 162) ^ 5 + ((2 ^ b) ^ 162) ^ 2 ≤ N_max := by
      have hpow5508 : (2 ^ b) ^ 5508 = 2 ^ (5508 * b) := by rw [← pow_mul, mul_comm]
      have h1 : ((2 ^ b) ^ 162) ^ 5 ≤ 2 ^ (5508 * b) := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : ((2 ^ b) ^ 162) ^ 2 ≤ 2 ^ (5508 * b) := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp only [M_thr, N_thr] at hbig ⊢
      omega
    -- Verify `SolvesApproxThresholdUpTo (A.toUnaryChain σ₀) U N_thr M_thr N_max (1 / 3)`.
    have hsol : SolvesApproxThresholdUpTo (A.toUnaryChain σ₀) U N_thr M_thr N_max (1 / 3) := by
      refine ⟨fun t ht => ?_, fun t h1 h2 => ?_, fun t ht => ?_⟩
      · obtain ⟨y, hy_p, _, hy_hi⟩ := happrox t (by dsimp [N_thr] at ht; omega)
        have hy_le : 2 * y ≤ 3 * N_thr := by
          have : (2 * y : ℝ) ≤ (3 * N_thr : ℝ) := by
            have htR : (t : ℝ) ≤ (N_thr : ℝ) := by exact_mod_cast ht
            linarith
          exact_mod_cast this
        have hsub : Finset.univ.filter (fun s : Fin (2 ^ b) => A.out s = y) ⊆ U := by
          intro s hs
          have hsy : A.out s = y := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsy ▸ hy_le⟩
        rw [outProb_replicate_eq_acceptProb] at hy_p
        have hle_acc := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun s _ _ => stateDist_nonneg (A.toUnaryChain σ₀) t s
        unfold acceptProb at hy_p ⊢
        linarith
      · obtain ⟨y, hy_p, hy_lo, _⟩ := happrox t h2
        have hy_gt : 3 * N_thr < 2 * y := by
          have ht_ge : (4 * N_thr : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
          have hN_pos : 0 < N_thr := lt_of_le_of_lt (Nat.zero_le _) hbig
          have hNR : (1 : ℝ) ≤ (N_thr : ℝ) := by exact_mod_cast hN_pos
          have : (3 * N_thr : ℝ) < (2 * y : ℝ) := by linarith
          exact_mod_cast this
        have hsub : Finset.univ.filter (fun s : Fin (2 ^ b) => A.out s = y) ⊆ Uᶜ := by
          intro s hs
          have hsy : A.out s = y := (Finset.mem_filter.mp hs).2
          simp only [U, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          omega
        rw [outProb_replicate_eq_acceptProb] at hy_p
        have hle_c := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun s _ _ => stateDist_nonneg (A.toUnaryChain σ₀) t s
        have hsum := acceptProb_add_compl (A.toUnaryChain σ₀) U t
        unfold acceptProb at hsum hy_p ⊢
        linarith
      · obtain ⟨y, hy_p⟩ := hpd (List.replicate t σ₀) (by simp [ht])
        rw [outProb_replicate_eq_acceptProb] at hy_p
        by_cases hy : 2 * y ≤ 3 * N_thr
        · right
          have hsub : Finset.univ.filter (fun s : Fin (2 ^ b) => A.out s = y) ⊆ U := by
            intro s hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2 ▸ hy⟩
          have hle_acc := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun s _ _ => stateDist_nonneg (A.toUnaryChain σ₀) t s
          unfold acceptProb at hy_p ⊢
          linarith
        · left
          have hsub : Finset.univ.filter (fun s : Fin (2 ^ b) => A.out s = y) ⊆ Uᶜ := by
            intro s hs
            simp only [U, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [(Finset.mem_filter.mp hs).2]
            exact hy
          have hle_c := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun s _ _ => stateDist_nonneg (A.toUnaryChain σ₀) t s
          have hsum := acceptProb_add_compl (A.toUnaryChain σ₀) U t
          unfold acceptProb at hsum hy_p ⊢
          linarith
    obtain ⟨_, hNle⟩ := ggs23_theorem_1_5_upTo (A.toUnaryChain σ₀) U hM_le_Nmax hsol
    rw [← pow_mul, mul_comm] at hNle
    omega
  · omega

/-- **`Remark 1.4` of GGS23 (Pseudo-Deterministic `10%`-Heavy-Hitters Space Lower Bound):**
Any `b`-bit pseudo-deterministic streaming algorithm that, on `{false, true}` streams with prefix
`false^{9N}` followed by `true^t`, outputs a bit appearing at least `10%` of the time must satisfy
`1 ≤ b`, `N ≤ (2 ^ b + 1) ^ 5508`, and `N ≤ 2 ^ (5508 * (b + 1))` (reducing from `(N + 1, 81 * N + 1)`
thresholding by prepending a single start state that transitions in one step to the post-`false^{9N}`
distribution). -/
theorem ggs23_remark_1_4_heavy_hitters {b N : ℕ}
    (A : PseudoDetStreamingAlgo Bool Bool b)
    (hpd : IsPseudoDetStreamOn A (fun _ => True))
    (hhh : ∀ t : ℕ,
      let σ := List.replicate (9 * N) false ++ List.replicate t true
      (t ≤ N → (2 / 3 : ℝ) ≤ A.outProb σ false) ∧
      (81 * N ≤ t → (2 / 3 : ℝ) ≤ A.outProb σ true)) :
    1 ≤ b ∧ N ≤ (2 ^ b + 1) ^ 5508 ∧ N ≤ 2 ^ (5508 * (b + 1)) := by
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hbe0 : b = 0 := by omega
    subst hbe0
    have h0 := (hhh 0).1 (Nat.zero_le N)
    have h1 := (hhh (81 * N)).2 le_rfl
    have hcard : ∀ s : Fin (2 ^ 0), s = 0 := fun s => Fin.ext (by omega)
    cases hout : A.out 0
    · have hempty : Finset.univ.filter (fun s : Fin (2 ^ 0) => A.out s = true) = ∅ := by
        ext s; simp [hcard s, hout]
      unfold PseudoDetStreamingAlgo.outProb at h1
      rw [hempty, Finset.sum_empty] at h1
      linarith
    · have hempty : Finset.univ.filter (fun s : Fin (2 ^ 0) => A.out s = false) = ∅ := by
        ext s; simp [hcard s, hout]
      unfold PseudoDetStreamingAlgo.outProb at h0
      rw [hempty, Finset.sum_empty] at h0
      linarith
  let π₀ : Fin (2 ^ b) → ℝ := A.streamDist (List.replicate (9 * N) false)
  have hπ₀_nn : ∀ s : Fin (2 ^ b), 0 ≤ π₀ s := fun s => by
    dsimp only [π₀]
    rw [streamDist_replicate_eq_stateDist]
    exact stateDist_nonneg (A.toUnaryChain false) (9 * N) s
  have hπ₀_sum : ∑ s : Fin (2 ^ b), π₀ s = 1 := by
    have hrew : ∀ s : Fin (2 ^ b), π₀ s = stateDist (A.toUnaryChain false) (9 * N) s := fun s =>
      streamDist_replicate_eq_stateDist A false (9 * N) s
    simp_rw [hrew]
    exact stateDist_sum_one (A.toUnaryChain false) (9 * N)
  -- Prepend a fresh start state `Fin.last (2 ^ b)` whose 1-step transition jumps directly to `π₀`.
  let M_ext : StreamingThresholdChain (2 ^ b + 1) := {
    start := Fin.last (2 ^ b)
    trans := fun u v =>
      Fin.lastCases
        (Fin.lastCases (0 : ℝ) (fun v' => π₀ v') v)
        (fun u' => Fin.lastCases (0 : ℝ) (fun v' => A.step u' true v') v)
        u
    trans_nonneg := fun u v => by
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · simp only [Fin.lastCases_last]
        refine Fin.lastCases ?_ (fun v' => ?_) v
        · simp
        · simp [hπ₀_nn]
      · simp only [Fin.lastCases_castSucc]
        refine Fin.lastCases ?_ (fun v' => ?_) v
        · simp
        · simp [A.step_nonneg]
    trans_sum_one := fun u => by
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · rw [Fin.sum_univ_castSucc]
        simp [hπ₀_sum]
      · rw [Fin.sum_univ_castSucc]
        simp [A.step_sum_one]
  }
  -- Exact state distribution of `M_ext` at step `t + 1`: zero at `Fin.last`, exact stream dist on `Fin.castSucc`.
  have hst_ext : ∀ t : ℕ,
      stateDist M_ext (t + 1) (Fin.last (2 ^ b)) = 0 ∧
      ∀ s : Fin (2 ^ b),
        stateDist M_ext (t + 1) (Fin.castSucc s) =
          A.streamDist (List.replicate t true ++ List.replicate (9 * N) false) s := by
    intro t
    induction t with
    | zero =>
        constructor
        · unfold stateDist
          simp [stepDist, M_ext]
        · intro s
          unfold stateDist
          simp [stepDist, M_ext, π₀]
    | succ t ih =>
        constructor
        · unfold stateDist
          rw [stepDist, Fin.sum_univ_castSucc]
          change ∑ x : Fin (2 ^ b), stateDist M_ext (t + 1) (Fin.castSucc x) *
              M_ext.trans (Fin.castSucc x) (Fin.last (2 ^ b)) +
            stateDist M_ext (t + 1) (Fin.last (2 ^ b)) *
              M_ext.trans (Fin.last (2 ^ b)) (Fin.last (2 ^ b)) = 0
          simp [M_ext]
        · intro s
          unfold stateDist
          rw [stepDist, Fin.sum_univ_castSucc]
          change ∑ u : Fin (2 ^ b), stateDist M_ext (t + 1) (Fin.castSucc u) *
              M_ext.trans (Fin.castSucc u) (Fin.castSucc s) +
            stateDist M_ext (t + 1) (Fin.last (2 ^ b)) *
              M_ext.trans (Fin.last (2 ^ b)) (Fin.castSucc s) = _
          rw [ih.1, zero_mul, add_zero]
          simp only [List.replicate_succ, List.cons_append, PseudoDetStreamingAlgo.streamDist]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [ih.2 u]
          simp [M_ext]
  let U_ext : Finset (Fin (2 ^ b + 1)) :=
    Finset.univ.filter fun v => Fin.lastCases true (fun s => decide (A.out s = false)) v = true
  have hacc0 : acceptProb M_ext U_ext 0 = 1 := by
    unfold acceptProb stateDist stepDist
    have hmem : Fin.last (2 ^ b) ∈ U_ext := by simp [U_ext]
    rw [← Finset.add_sum_erase _ _ hmem]
    simp [M_ext]
  have hacc_succ : ∀ t : ℕ,
      acceptProb M_ext U_ext (t + 1) =
        A.outProb (List.replicate (9 * N) false ++ List.replicate t true) false := by
    intro t
    unfold acceptProb PseudoDetStreamingAlgo.outProb
    rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
    rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, (hst_ext t).1, ite_true, add_zero]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(hst_ext t).2 s]
    by_cases hs : A.out s = false
    · simp [hs]
    · simp [hs]
  have hcompl_succ : ∀ t : ℕ,
      1 - acceptProb M_ext U_ext (t + 1) =
        A.outProb (List.replicate (9 * N) false ++ List.replicate t true) true := by
    intro t
    have htot : A.outProb (List.replicate (9 * N) false ++ List.replicate t true) false +
        A.outProb (List.replicate (9 * N) false ++ List.replicate t true) true = 1 := by
      unfold PseudoDetStreamingAlgo.outProb
      rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      have hrew : ∀ s : Fin (2 ^ b),
          (if A.out s = false then
            A.streamDist (List.replicate t true ++ List.replicate (9 * N) false) s else 0) +
          (if A.out s = true then
            A.streamDist (List.replicate t true ++ List.replicate (9 * N) false) s else 0) =
          stateDist M_ext (t + 1) (Fin.castSucc s) := fun s => by
        rw [(hst_ext t).2 s]
        cases A.out s <;> simp
      simp_rw [hrew]
      have hsum1 := stateDist_sum_one M_ext (t + 1)
      rw [Fin.sum_univ_castSucc, (hst_ext t).1, add_zero] at hsum1
      exact hsum1
    rw [hacc_succ t]
    linarith
  have hsol : SolvesApproxThreshold M_ext U_ext (N + 1) (fun _ => 81 * N + 1) (1 / 3) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k => ?_⟩
    · cases k with
      | zero => rw [hacc0]; norm_num
      | succ t =>
          rw [hacc_succ t]
          have h := (hhh t).1 (by omega)
          linarith
    · cases k with
      | zero => dsimp only at hk; omega
      | succ t =>
          dsimp only at hk
          have h := (hhh t).2 (by omega)
          have hc := hcompl_succ t
          linarith
    · cases k with
      | zero => right; rw [hacc0]; norm_num
      | succ t =>
          obtain ⟨y, hy⟩ := hpd (List.replicate (9 * N) false ++ List.replicate t true) trivial
          cases y
          · right; rw [hacc_succ t]; linarith
          · left; have hc := hcompl_succ t; linarith
  obtain ⟨_, hNle⟩ := ggs23_theorem_1_5 M_ext U_ext (fun _ => 81 * N + 1) hsol
  have hpow_le : (2 ^ b + 1) ^ 5508 ≤ 2 ^ (5508 * (b + 1)) := by
    have h1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
      rw [pow_succ]; omega
    have hmono : ∀ k : ℕ, (2 ^ b + 1) ^ k ≤ (2 ^ (b + 1)) ^ k := fun k => Nat.pow_le_pow_left h1 k
    calc (2 ^ b + 1) ^ 5508 ≤ (2 ^ (b + 1)) ^ 5508 := hmono 5508
      _ = 2 ^ (5508 * (b + 1)) := by rw [← pow_mul, mul_comm]
  have hN_le : N ≤ (2 ^ b + 1) ^ 5508 := Nat.le_of_succ_le hNle
  exact ⟨hb1, hN_le, le_trans hN_le hpow_le⟩

/-- **Example 1 Separation (`Threshold Morris Counter` vs. Pseudo-Determinism):**
For every `N ≥ 3`, the 2-state Markov chain `(v₀ → v₁ w.p. 1/(3N), v₁ absorbing, U = {v₀})` solves
randomized `(N, 10 * N)`-approximate thresholding (`acceptProb t ≥ 2/3` for `t ≤ N` and
`acceptProb t ≤ 1/3` for `t ≥ 10 * N`) using only `2` states (`1` bit), YET violates
pseudo-determinism (`∃ t, 1/3 < acceptProb t ∧ acceptProb t < 2/3`). -/
theorem ggs23_example_1_morris_counter {N : ℕ} (hN : 3 ≤ N) :
    ∃ (M : StreamingThresholdChain 2) (U : Finset (Fin 2)),
      (∀ t ≤ N, (2 / 3 : ℝ) ≤ acceptProb M U t) ∧
      (∀ t, 10 * N ≤ t → acceptProb M U t ≤ 1 / 3) ∧
      (∃ t : ℕ, (1 / 3 : ℝ) < acceptProb M U t ∧ acceptProb M U t < 2 / 3) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let p : ℝ := 1 / (3 * (N : ℝ))
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 / 9 := by
    dsimp [p]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let M : StreamingThresholdChain 2 := {
    start := 0
    trans := fun u v =>
      if u = 0 then (if v = 0 then 1 - p else p) else (if v = 1 then 1 else 0)
    trans_nonneg := fun u v => by fin_cases u <;> fin_cases v <;> dsimp <;> linarith
    trans_sum_one := fun u => by fin_cases u <;> rw [Fin.sum_univ_two] <;> dsimp <;> ring
  }
  let U : Finset (Fin 2) := {0}
  have hacc : ∀ t : ℕ, acceptProb M U t = (1 - p) ^ t := by
    intro t
    have hst : stateDist M t 0 = (1 - p) ^ t := by
      induction t with
      | zero => simp [stateDist, stepDist, M]
      | succ t ih =>
          unfold stateDist at ih ⊢
          rw [stepDist, Fin.sum_univ_two, ih]
          dsimp only [M]
          simp [pow_succ]
    unfold acceptProb
    rw [Finset.sum_singleton, hst]
  refine ⟨M, U, ?_, ?_, ?_⟩
  · intro t ht
    rw [hacc]
    -- Bernoulli `(1 - p)^t ≥ 1 - t * p ≥ 1 - N / (3N) = 2/3`.
    have hbern : ∀ k : ℕ, 1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]
          have h1mp : 0 ≤ 1 - p := by linarith
          have hmul := mul_le_mul_of_nonneg_right ih h1mp
          push_cast
          nlinarith [show 0 ≤ (k : ℝ) * p * p by positivity]
    have htR : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht
    have htp : (t : ℝ) * p ≤ 1 / 3 := by
      dsimp only [p]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [hbern t]
  · intro t ht
    rw [hacc]
    -- `(1 - p)^t ≤ (1 - p)^(10N) ≤ 1 / (1 + 10 N p) = 1 / (1 + 10/3) = 3/13 ≤ 1/3`!
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    have h1mp_le1 : 1 - p ≤ 1 := by linarith
    have hmono : (1 - p) ^ t ≤ (1 - p) ^ (10 * N) := pow_le_pow_of_le_one h1mp_nn h1mp_le1 ht
    -- `(1 + p)^k * (1 - p)^k = (1 - p^2)^k ≤ 1`, and `(1 + p)^k ≥ 1 + k * p`.
    have hprod_le1 : (1 + p) ^ (10 * N) * (1 - p) ^ (10 * N) ≤ 1 := by
      rw [← mul_pow]
      have h1 : (1 + p) * (1 - p) = 1 - p ^ 2 := by ring
      rw [h1]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h1pp_ge : 1 + ((10 * N : ℕ) : ℝ) * p ≤ (1 + p) ^ (10 * N) := by
      have haux : ∀ k : ℕ, 1 + (k : ℝ) * p ≤ (1 + p) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ]
            have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + p)
            push_cast
            nlinarith [show 0 ≤ (k : ℝ) * p * p by positivity]
      exact haux (10 * N)
    have hval : 1 + ((10 * N : ℕ) : ℝ) * p = 13 / 3 := by
      dsimp only [p]; push_cast; field_simp [ne_of_gt hN_pos]; ring
    rw [hval] at h1pp_ge
    have hle : (1 - p) ^ (10 * N) ≤ 3 / 13 := by
      nlinarith [pow_nonneg h1mp_nn (10 * N)]
    linarith
  · -- Discrete IVT: least `t` with `(1 - p)^t < 2/3` has `t ≥ 1` and
    -- `(1 - p)^t = (1 - p)^(t-1) * (1 - p) ≥ (2/3) * (8/9) > 1/3`.
    have hex : ∃ t : ℕ, acceptProb M U t < 2 / 3 :=
      ⟨10 * N, by
        have h1 : acceptProb M U (10 * N) ≤ 1 / 3 := by
          rw [hacc]
          have h1mp_nn : 0 ≤ 1 - p := by linarith
          have hprod : (1 + p) ^ (10 * N) * (1 - p) ^ (10 * N) ≤ 1 := by
            rw [← mul_pow, show (1 + p) * (1 - p) = 1 - p ^ 2 by ring]
            exact pow_le_one₀ (by nlinarith) (by nlinarith)
          have haux : ∀ k : ℕ, 1 + (k : ℝ) * p ≤ (1 + p) ^ k := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
                rw [pow_succ]; push_cast
                nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + p),
                  show 0 ≤ (k : ℝ) * p * p by positivity]
          have hval : 1 + ((10 * N : ℕ) : ℝ) * p = 13 / 3 := by
            dsimp only [p]; push_cast; field_simp [ne_of_gt hN_pos]; ring
          have hge := haux (10 * N)
          rw [hval] at hge
          nlinarith [pow_nonneg h1mp_nn (10 * N)]
        linarith⟩
    let t := Nat.find hex
    have ht_lt : acceptProb M U t < 2 / 3 := Nat.find_spec hex
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, hacc, pow_zero] at ht_lt
      linarith
    have hprev : (2 / 3 : ℝ) ≤ acceptProb M U (t - 1) := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex (by omega : t - 1 < t) hlt
    refine ⟨t, ?_, ht_lt⟩
    rw [hacc] at hprev ⊢
    rw [← Nat.sub_add_cancel ht_pos, pow_succ]
    nlinarith

/-- **Formal Refutation of Unconjugated Eq. `(4.4)` Parseval Identity:**
For the `4`-periodic indicator `S = (0, 1, 0, 0)` on `Z_4`:
1. The unconjugated sum `∑_{α ∈ Z_4} (dft 4 S α) ^ 2` equals `0 ≠ 1 / 4 = (1 / 4) ∑ S(j)²`,
2. The repaired conjugated sum `∑_{α ∈ Z_4} dft 4 S α * star (dft 4 S α)` equals `1 / 4`. -/
theorem ggs23_eq_4_4_unconjugated_parseval_refuted :
    let S : ℕ → ℝ := fun j => if j % 4 = 1 then 1 else 0
    IsPeriodicSeq 4 S ∧
    (1 / (4 : ℝ)) * ∑ j ∈ Finset.range 4, (S j) ^ 2 = 1 / 4 ∧
    (∑ α ∈ freqSet 4, dft 4 S α * dft 4 S α) = 0 ∧
    (∑ α ∈ freqSet 4, dft 4 S α * (starRingEnd ℂ) (dft 4 S α)) = (1 / 4 : ℂ) := by
  intro S
  have hper : IsPeriodicSeq 4 S := fun i => by dsimp only [S]; rw [Nat.add_mod_right]
  have hl2 : (1 / (4 : ℝ)) * ∑ j ∈ Finset.range 4, (S j) ^ 2 = 1 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    dsimp [S]
    norm_num
  have hconj : ∑ α ∈ freqSet 4, dft 4 S α * (starRingEnd ℂ) (dft 4 S α) = (1 / 4 : ℂ) := by
    have h1 := parseval_l2_normSq (by norm_num : 1 ≤ 4) hper
    norm_num at h1
    rw [hl2] at h1
    have h2 : ∑ α ∈ freqSet 4, dft 4 S α * (starRingEnd ℂ) (dft 4 S α) =
        ((∑ α ∈ freqSet 4, Complex.normSq (dft 4 S α) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun α _ => Complex.mul_conj _
    rw [h2, h1]; norm_num
  have hunconj : ∑ α ∈ freqSet 4, dft 4 S α * dft 4 S α = 0 := by
    have hbij : ∑ α ∈ freqSet 4, dft 4 S α * dft 4 S α =
        ∑ r ∈ Finset.range 4, dft 4 S ((r : ℚ) / 4) * dft 4 S ((r : ℚ) / 4) := by
      unfold freqSet
      refine Finset.sum_image fun r₁ _ r₂ _ heq => ?_
      have hQ : (r₁ : ℚ) = (r₂ : ℚ) := (div_left_inj' (by norm_num : (4 : ℚ) ≠ 0)).mp heq
      exact_mod_cast hQ
    rw [hbij]
    have hdft_val : ∀ r ∈ Finset.range 4,
        dft 4 S ((r : ℚ) / 4) = (1 / 4 : ℂ) * eChar ((r : ℚ) / 4) := by
      intro r hr
      have hmem : (r : ℚ) / 4 ∈ freqSet 4 := Finset.mem_image.mpr ⟨r, hr, by norm_num⟩
      unfold dft
      rw [ite_eq_left hmem]
      simp [S, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl fun r hr => by rw [hdft_val r hr]]
    have hrew : ∀ r ∈ Finset.range 4,
        (1 / 4 : ℂ) * eChar ((r : ℚ) / 4) * ((1 / 4 : ℂ) * eChar ((r : ℚ) / 4)) =
          (1 / 16 : ℂ) * eChar (((r : ℚ) * (2 : ℤ)) / (4 : ℕ)) := fun r _ => by
      have he : eChar ((r : ℚ) / 4) * eChar ((r : ℚ) / 4) =
          eChar (((r : ℚ) * (2 : ℤ)) / (4 : ℕ)) := by
        rw [← eChar_add]; congr 1; push_cast; ring
      calc (1 / 4 : ℂ) * eChar ((r : ℚ) / 4) * ((1 / 4 : ℂ) * eChar ((r : ℚ) / 4))
          = (1 / 16 : ℂ) * (eChar ((r : ℚ) / 4) * eChar ((r : ℚ) / 4)) := by ring
        _ = (1 / 16 : ℂ) * eChar (((r : ℚ) * (2 : ℤ)) / (4 : ℕ)) := by rw [he]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have horth := eChar_orthog (by norm_num : 1 ≤ 4) (2 : ℤ)
    have hndvd : ¬ ((4 : ℕ) : ℤ) ∣ (2 : ℤ) := by norm_num
    rw [ite_eq_right hndvd] at horth
    rw [horth, mul_zero]
  exact ⟨hper, hl2, hunconj, hconj⟩

/-- **Formal Refutation of Paper's `Proposition 4.1` `P[S_d = 1]²` Type Error:**
For the deterministic `1`-periodic constant sequence `S_d ≡ 1/2 ∈ [-1, 1]`, `P[S_d = 1]² = 0`
whereas the true Fourier inner product `E[S_d]² = ⟨Ŝ, Ŝ⟩ = 1/4`. -/
theorem ggs23_prop_4_1_type_error_refuted :
    let S : ℕ → ℝ := fun _ => 1 / 2
    IsPeriodicSeq 1 S ∧
    (∀ d, |S d| ≤ 1) ∧
    (if S 0 = 1 then (1 : ℝ) else 0) ^ 2 = 0 ∧
    (S 0) ^ 2 = 1 / 4 ∧
    (∑ α ∈ freqSet 1, dft 1 S α * (starRingEnd ℂ) (dft 1 S α)).re = 1 / 4 := by
  intro S
  have hper : IsPeriodicSeq 1 S := fun _ => rfl
  have hp := congrArg Complex.re (parseval_conj_eq_4_4 (by norm_num : 1 ≤ 1) (by norm_num) hper hper)
  simp only [Complex.ofReal_re, mul_one, Finset.sum_range_one, Nat.cast_one, div_one, one_mul] at hp
  refine ⟨hper, fun _ => by dsimp [S]; norm_num, by dsimp [S]; norm_num, by dsimp [S]; norm_num, ?_⟩
  rw [hp]; dsimp [S]; norm_num

/-- **Formal Refutation of Paper's Unaveraged `Lemma 4.3` Quantifier Swap (`m' = 6`):**
With `μ(0) = 11/20` (`m = 2`, `S₀ = (1, -1)`) and `μ(1) = 9/20` (`m = 3`, `S₁ = (1, -1, 0)`):
1. Every prime `p` divides `m` with probability `≤ 11/20`,
2. Unaveraged at fixed `m' = 6`: `E_{S ~ μ}[‖Ŝ|_{Z_6^*}‖²] = 17/20 > 11/20`,
3. Repaired `(S, S')`-averaged: `E_{S, S' ~ μ}[‖Ŝ|_{Z_{m(S')}^*}‖²] = 7/16 ≤ 11/20`. -/
theorem ggs23_lemma_4_3_unaveraged_refuted :
    let μ : Fin 2 → ℝ := ![11 / 20, 9 / 20]
    let m : Fin 2 → ℕ := ![2, 3]
    let S : Fin 2 → ℕ → ℝ := fun i j =>
      if i = 0 then (if j % 2 = 0 then 1 else -1)
      else (if j % 3 = 0 then 1 else if j % 3 = 1 then -1 else 0)
    (∀ i, 0 ≤ μ i) ∧ (∑ i : Fin 2, μ i = 1) ∧
    (∀ p : ℕ, Nat.Prime p → ∑ i ∈ Finset.univ.filter (fun i => p ∣ m i), μ i ≤ 11 / 20) ∧
    (∑ i : Fin 2, μ i * ∑ α ∈ freqSetNonzero 6, Complex.normSq (dft (m i) (S i) α)) = 17 / 20 ∧
    (11 / 20 : ℝ) < 17 / 20 ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      μ i * μ j * ∑ α ∈ freqSetNonzero (m j), Complex.normSq (dft (m i) (S i) α)) = 7 / 16 := by
  intro μ m S
  have hper0 : IsPeriodicSeq 2 (S 0) := fun k => by dsimp only [S]; simp [Nat.add_mod_right]
  have hper1 : IsPeriodicSeq 3 (S 1) := fun k => by dsimp only [S]; simp [Nat.add_mod_right]
  have h0_zero : dft 2 (S 0) 0 = 0 := by
    rw [dft_zero (by norm_num)]; simp [S, Finset.sum_range_succ]
  have h1_zero : dft 3 (S 1) 0 = 0 := by
    rw [dft_zero (by norm_num)]; simp [S, Finset.sum_range_succ]
  have hl2_0 : ∑ α ∈ freqSetNonzero 2, Complex.normSq (dft 2 (S 0) α) = 1 := by
    have h0_mem : (0 : ℚ) ∈ freqSet 2 := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), by simp⟩
    have htot := parseval_l2_normSq (by norm_num : 1 ≤ 2) hper0
    rw [← Finset.add_sum_erase _ _ h0_mem, h0_zero, map_zero, zero_add] at htot
    rw [show (freqSet 2).erase 0 = freqSetNonzero 2 from rfl] at htot
    rw [htot]; simp [S]
  have hl2_1 : ∑ α ∈ freqSetNonzero 3, Complex.normSq (dft 3 (S 1) α) = 2 / 3 := by
    have h0_mem : (0 : ℚ) ∈ freqSet 3 := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), by simp⟩
    have htot := parseval_l2_normSq (by norm_num : 1 ≤ 3) hper1
    rw [← Finset.add_sum_erase _ _ h0_mem, h1_zero, map_zero, zero_add] at htot
    rw [show (freqSet 3).erase 0 = freqSetNonzero 3 from rfl] at htot
    rw [htot]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp [S]
    norm_num
  -- `freqSetNonzero 2` and `freqSetNonzero 3` are disjoint, and both sit inside `freqSetNonzero 6`.
  have hsub26 : freqSetNonzero 2 ⊆ freqSetNonzero 6 := by
    intro α hα
    have hne := Finset.ne_of_mem_erase hα
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hα) with ⟨r, hr, rfl⟩
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨3 * r, Finset.mem_range.mpr ?_, ?_⟩⟩
    · have := Finset.mem_range.mp hr; omega
    · push_cast; ring
  have hsub36 : freqSetNonzero 3 ⊆ freqSetNonzero 6 := by
    intro α hα
    have hne := Finset.ne_of_mem_erase hα
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hα) with ⟨r, hr, rfl⟩
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨2 * r, Finset.mem_range.mpr ?_, ?_⟩⟩
    · have := Finset.mem_range.mp hr; omega
    · push_cast; ring
  have h0_on6 : ∑ α ∈ freqSetNonzero 6, Complex.normSq (dft 2 (S 0) α) = 1 := by
    rw [← hl2_0]
    symm
    refine Finset.sum_subset hsub26 fun α hα hnot => ?_
    have hne := Finset.ne_of_mem_erase hα
    have hnot2 : α ∉ freqSet 2 := fun hm => hnot (Finset.mem_erase.mpr ⟨hne, hm⟩)
    unfold dft; rw [ite_eq_right hnot2, map_zero]
  have h1_on6 : ∑ α ∈ freqSetNonzero 6, Complex.normSq (dft 3 (S 1) α) = 2 / 3 := by
    rw [← hl2_1]
    symm
    refine Finset.sum_subset hsub36 fun α hα hnot => ?_
    have hne := Finset.ne_of_mem_erase hα
    have hnot3 : α ∉ freqSet 3 := fun hm => hnot (Finset.mem_erase.mpr ⟨hne, hm⟩)
    unfold dft; rw [ite_eq_right hnot3, map_zero]
  have h0_on3 : ∑ α ∈ freqSetNonzero 3, Complex.normSq (dft 2 (S 0) α) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hnot2 : α ∉ freqSet 2 := by
      intro hm2
      have hne := Finset.ne_of_mem_erase hα
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hα) with ⟨r₁, hr₁, h1⟩
      rcases Finset.mem_image.mp hm2 with ⟨r₂, hr₂, h2⟩
      have h1lt := Finset.mem_range.mp hr₁
      have h2lt := Finset.mem_range.mp hr₂
      have heq : (r₁ : ℚ) / 3 = (r₂ : ℚ) / 2 := by
        push_cast at h1 h2; rw [h1, ← h2]
      have hnat : 2 * r₁ = 3 * r₂ := by
        have hQ : (2 * r₁ : ℚ) = (3 * r₂ : ℚ) := by linarith
        exact_mod_cast hQ
      have hr2_0 : r₂ = 0 := by omega
      subst hr2_0; simp at h2; exact hne h2.symm
    unfold dft; rw [ite_eq_right hnot2, map_zero]
  have h1_on2 : ∑ α ∈ freqSetNonzero 2, Complex.normSq (dft 3 (S 1) α) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hnot3 : α ∉ freqSet 3 := by
      intro hm3
      have hne := Finset.ne_of_mem_erase hα
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hα) with ⟨r₁, hr₁, h1⟩
      rcases Finset.mem_image.mp hm3 with ⟨r₂, hr₂, h2⟩
      have h1lt := Finset.mem_range.mp hr₁
      have h2lt := Finset.mem_range.mp hr₂
      have heq : (r₁ : ℚ) / 2 = (r₂ : ℚ) / 3 := by
        push_cast at h1 h2; rw [h1, ← h2]
      have hnat : 3 * r₁ = 2 * r₂ := by
        have hQ : (3 * r₁ : ℚ) = (2 * r₂ : ℚ) := by linarith
        exact_mod_cast hQ
      have hr1_0 : r₁ = 0 := by omega
      subst hr1_0; simp at h1; exact hne h1.symm
    unfold dft; rw [ite_eq_right hnot3, map_zero]
  refine ⟨fun i => by fin_cases i <;> norm_num [μ], by rw [Fin.sum_univ_two]; norm_num [μ], ?_, ?_,
    by norm_num, ?_⟩
  · intro p hp
    rw [Finset.sum_filter, Fin.sum_univ_two]
    dsimp only [μ, m]
    have hnot_both : ¬ (p ∣ 2 ∧ p ∣ 3) := fun ⟨h2, h3⟩ => by
      have hdvd1 : p ∣ 1 := by
        have := Nat.dvd_sub h3 h2
        simpa using this
      exact hp.not_dvd_one hdvd1
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hnot_both
    · norm_num
    · norm_num
    · norm_num
  · rw [Fin.sum_univ_two]
    dsimp only [μ, m]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h0_on6, h1_on6]
    norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [μ, m]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hl2_0, h0_on3, h1_on2, hl2_1]
    norm_num

end PNP.GGS23PeriodicFourierCancelCore
