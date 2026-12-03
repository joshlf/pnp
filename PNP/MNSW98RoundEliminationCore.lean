/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MNSW98AsymmetricCommCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MNSW Round-Elimination Core: Sharp Pinsker Inequality, Chain Rule, & Block-Selection Elimination

This module formalizes the information-theoretic round-elimination engine of Peter Bro Miltersen,
Noam Nisan, Shmuel Safra, and Avi Wigderson, *"On Data Structures and Asymmetric Communication
Complexity"* (*Journal of Computer and System Sciences* **57**(1):37–49, 1998,
`doi:10.1006/jcss.1998.1577`; preliminary version *STOC 1995*, pp. 103–111):

1. **Finite Distributions, Total Variation, KL Divergence, Entropy, & Sharp Pinsker's Inequality:**
   - Elementary finite simplex distributions (`IsDist`), uniform and product distributions
     (`unifDist`, `prodDist`), total variation (`tvDist`), KL divergence (`klDiv`), and Shannon
     entropy (`entropy`) in natural logarithms.
   - Proves the sharp Pinsker inequality `2 * tvDist p q ^ 2 ≤ klDiv p q` (`pinsker_ineq`) via
     the elementary second-derivative lower bound `(3 / 2) * (t - 1)^2 / (t + 2) ≤ t log t - (t - 1)`
     and Cauchy–Schwarz, together with `entropy_le_log_card` and weighted Jensen (`weighted_sq_le`).
2. **Prefix-Conditioned Message Laws & Exact Telescoping Chain Rule:**
   - Represents length-`i` prefixes without dependent-type casts via `splice i p suf` and
     prefix-conditioned laws `condMsgDist μ msg i p`.
   - Proves the involution averaging identity `sum_splice_prodDist`, one-step averaging
     `sum_condMsgDist_succ`, one-step entropy drop `sum_kl_condMsgDist_eq_entropy_drop`, and the
     exact telescoping chain rule `sum_prefix_kl_le_log_card`:
     `∑_{i < k} I(M ; X_i | X_{<i}) = H(M) ≤ log |M|`.
3. **Block-Selection Operators & MNSW Round-Elimination Lemmas:**
   - Defines prefix-revealed block selection (`prefixOf`, `prefixDistErr`), Alice-vector block
     selection `blockSelectA f k` (Alice holds `x : Fin k → X`, Bob holds `(i, y) : Fin k × Y`),
     and Bob-vector dual `blockSelectB f k` (Alice holds `(i, x) : Fin k × X`, Bob holds
     `y : Fin k → Y`).
   - Proves `mnsw_round_elimination_prefix_alice_dist`: eliminating Alice's first `a`-bit round
     on prefix-revealed `k`-fold block selection increases distributional error by at most
     `√(a * ln 2 / (2 * k))` (and hence `≤ √(a / k)`).
   - Deduces Alice-first round elimination (`mnsw_round_elimination_alice_dist`), Bob-first round
     elimination (`mnsw_round_elimination_bob_dist`) via player swapping, deterministic
     specializations (`mnsw_round_elimination_det`, `mnsw_round_elimination_bob_det`), and Yao's
     minimax averaging (`randProto_to_det_distErr`).
4. **General Joint-Distribution Round Elimination & Pushforward Lifting:**
   - Extends prefix-revealed Alice-first and block-selected Bob-first round elimination to
     arbitrary (non-product) joint distributions `ν : X × Y → ℝ` (`jointDistErr`,
     `mnsw_round_elimination_joint_prefix_alice`, `mnsw_round_elimination_joint_block_bob`),
     together with pushforward distributions (`pushDist`, `jointDistErr_pushDist`) and Yao's
     minimax averaging (`randProto_to_det_jointDistErr`) required by the MNSW Predecessor Search
     reduction.

## References

- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *Journal of Computer and System Sciences*
  **57**(1):37–49, `doi:10.1006/jcss.1998.1577`.
- Mark S. Pinsker (1964), *Information and Information Stability of Random Variables and
  Processes*, Holden-Day.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MNSW98RoundEliminationCore

open Finset Real
open PNP.MNSW98AsymmetricCommCore

/-! ## Section 1: Finite Distributions, Total Variation, KL Divergence, & Sharp Pinsker's Inequality -/

/-- A finite probability distribution on `α`: nonnegative weights summing to `1`. -/
def IsDist {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Nonnegativity accessor for `IsDist`. -/
theorem IsDist.nonneg {α : Type} [Fintype α] {p : α → ℝ} (hp : IsDist p) (a : α) :
    0 ≤ p a :=
  hp.1 a

/-- Normalization accessor for `IsDist`. -/
theorem IsDist.sum_eq_one {α : Type} [Fintype α] {p : α → ℝ} (hp : IsDist p) :
    ∑ a, p a = 1 :=
  hp.2

/-- Every probability mass in a distribution is at most `1`. -/
theorem IsDist.le_one {α : Type} [Fintype α] {p : α → ℝ} (hp : IsDist p) (a : α) :
    p a ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun b _ => hp.nonneg b) (Finset.mem_univ a)

/-- Any type supporting a probability distribution is nonempty. -/
theorem IsDist.nonempty {α : Type} [Fintype α] {p : α → ℝ} (hp : IsDist p) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hp.sum_eq_one
  simp at h1

/-- Uniform distribution on a finite type `α`. -/
noncomputable def unifDist {α : Type} [Fintype α] : α → ℝ :=
  fun _ => (1 : ℝ) / Fintype.card α

/-- On a nonempty finite type, `unifDist` is a probability distribution. -/
theorem isDist_unifDist {α : Type} [Fintype α] [Nonempty α] : IsDist (@unifDist α _) := by
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => div_nonneg zero_le_one hpos.le, ?_⟩
  unfold unifDist
  simp [hpos.ne']

/-- Product distribution `μ^k` on `Fin k → X`. -/
noncomputable def prodDist {X : Type} [Fintype X] (μ : X → ℝ) (k : Nat) : (Fin k → X) → ℝ :=
  fun x => ∏ i : Fin k, μ (x i)

/-- The `k`-fold product of a distribution `μ` is a distribution on `Fin k → X`. -/
theorem isDist_prodDist {X : Type} [Fintype X] {μ : X → ℝ} (hμ : IsDist μ) (k : Nat) :
    IsDist (prodDist μ k) := by
  classical
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hμ.nonneg (x i), ?_⟩
  unfold prodDist
  rw [← Fintype.prod_sum (fun (_ : Fin k) (x : X) => μ x)]
  simp [hμ.sum_eq_one]

/-- Product of two distributions on `X` and `Y`. -/
noncomputable def pairDist {X Y : Type} [Fintype X] [Fintype Y]
    (μX : X → ℝ) (μY : Y → ℝ) : X × Y → ℝ :=
  fun xy => μX xy.1 * μY xy.2

/-- The product of two distributions is a distribution on `X × Y`. -/
theorem isDist_pairDist {X Y : Type} [Fintype X] [Fintype Y]
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY) :
    IsDist (pairDist μX μY) := by
  refine ⟨fun xy => mul_nonneg (hX.nonneg xy.1) (hY.nonneg xy.2), ?_⟩
  unfold pairDist
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hY.sum_eq_one, mul_one]
  exact hX.sum_eq_one

/-- Total variation distance `TV(p, q) = (1 / 2) * ∑_a |p a - q a|`. -/
noncomputable def tvDist {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ a, |p a - q a|

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑_a p a * log (p a / q a)` in nats. -/
noncomputable def klDiv {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Shannon entropy `H(p) = ∑_a -p a * log (p a)` in nats. -/
noncomputable def entropy {α : Type} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {α : Type} [Fintype α] (p q : α → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation distance is symmetric. -/
theorem tvDist_comm {α : Type} [Fintype α] (p q : α → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  simp_rw [abs_sub_comm]

/-- Positive-part characterization of total variation distance for probability distributions. -/
theorem tvDist_eq_sum_pos {α : Type} [Fintype α] {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q) :
    tvDist p q = ∑ a, max (p a - q a) 0 := by
  have hz : ∑ a, (p a - q a) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hpt : ∀ a, |p a - q a| = 2 * max (p a - q a) 0 - (p a - q a) := by
    intro a
    rcases le_total 0 (p a - q a) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  unfold tvDist
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, hz, ← Finset.mul_sum]
  ring

/-- Bounded test-function bound: for any `g : α → [0, 1]`,
`∑ a, (p a - q a) * g a ≤ tvDist p q`. -/
theorem sum_mul_sub_le_tvDist {α : Type} [Fintype α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q) (g : α → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    ∑ a, (p a - q a) * g a ≤ tvDist p q := by
  rw [tvDist_eq_sum_pos hp hq]
  apply Finset.sum_le_sum
  intro a _
  rcases le_total 0 (p a - q a) with h | h
  · rw [max_eq_left h]
    calc
      (p a - q a) * g a ≤ (p a - q a) * 1 := mul_le_mul_of_nonneg_left (hg1 a) h
      _ = p a - q a := mul_one _
  · rw [max_eq_right h]
    exact mul_nonpos_of_nonpos_of_nonneg h (hg0 a)

private theorem scalar_pinsker_bound {t : ℝ} (ht : 0 < t) :
    (3 / 2 : ℝ) * (t - 1) ^ 2 / (t + 2) ≤ t * Real.log t - (t - 1) := by
  let f : ℝ → ℝ := fun x => x * Real.log x - (x - 1) - (3 / 2) * (x - 1) ^ 2 / (x + 2)
  let f1 : ℝ → ℝ := fun x => Real.log x - (3 / 2) * (x - 1) * (x + 5) / (x + 2) ^ 2
  let f2 : ℝ → ℝ := fun x => 1 / x - 27 / (x + 2) ^ 3
  have hf1_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f1 (f2 x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx2 : x + 2 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hnum : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * (y - 1) * (y + 5))
        ((3 / 2) * (2 * x + 4)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2 : HasDerivAt (fun y : ℝ => y + 5) 1 x := (hasDerivAt_id x).add_const 5
      have h3 := (h1.const_mul (3 / 2 : ℝ)).mul h2
      convert h3 using 1
      ring
    have hden : HasDerivAt (fun y : ℝ => (y + 2) ^ 2) (2 * (x + 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y + 2) 1 x := (hasDerivAt_id x).add_const 2
      have h2 := h1.pow 2
      convert h2 using 1
      ring
    have hquot := hnum.div hden (pow_ne_zero 2 hx2)
    have hsub := hlog.sub hquot
    convert hsub using 1
    dsimp only [f2]
    field_simp [hx0, hx2]
    ring
  have hf2_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f2 x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hx2pos : 0 < x + 2 := by linarith
    have hden : 0 < x * (x + 2) ^ 3 := mul_pos hxpos (pow_pos hx2pos 3)
    have hnum : 0 ≤ (x - 1) ^ 2 * (x + 8) := mul_nonneg (sq_nonneg _) (by linarith)
    have heq : f2 x = (x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3) := by
      dsimp only [f2]
      field_simp [hxpos.ne', hx2pos.ne']
      ring
    rw [heq]
    exact div_nonneg hnum hden.le
  have hf1_mono : MonotoneOn f1 (Set.Ioi (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hf1_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf1_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hf1_deriv x (interior_subset hx)).deriv]
        exact hf2_nonneg x (interior_subset hx))
  have hf1_one : f1 1 = 0 := by simp [f1]
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f1 x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hx2 : x + 2 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hnum : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * (y - 1) ^ 2) (3 * (x - 1)) x := by
      have ha : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hb := (ha.pow 2).const_mul (3 / 2 : ℝ)
      convert hb using 1
      ring
    have hden : HasDerivAt (fun y : ℝ => y + 2) 1 x := (hasDerivAt_id x).add_const 2
    have hquot := hnum.div hden hx2
    have htot := (h1.sub h2).sub hquot
    convert htot using 1
    dsimp only [f1]
    field_simp [hx0, hx2]
    ring
  have hf_one : f 1 = 0 := by simp [f]
  have hf_nonneg : 0 ≤ f t := by
    rcases le_total t 1 with hle | hge
    · have hanti : AntitoneOn f (Set.Ioc (0 : ℝ) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun x hx => (hf_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hf_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hxI : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
            rw [(hf_deriv x hxI.1).deriv, ← hf1_one]
            exact hf1_mono hxI.1 (by norm_num) hxI.2)
      rw [← hf_one]
      exact hanti ⟨ht, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun x hx =>
            (hf_deriv x (Set.mem_Ioi.mpr
              (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)))).continuousAt.continuousWithinAt)
          (fun x hx =>
            (hf_deriv x (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one
              (Set.mem_Ici.mp (interior_subset hx))))).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hxI : (1 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
            have hx0 : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hxI)
            rw [(hf_deriv x hx0).deriv, ← hf1_one]
            exact hf1_mono (by norm_num) hx0 hxI)
      rw [← hf_one]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge
  dsimp only [f] at hf_nonneg
  linarith

private theorem pointwise_pinsker_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p → 0 < q) :
    (3 / 2 : ℝ) * (p - q) ^ 2 / (p + 2 * q) ≤ p * Real.log (p / q) - (p - q) := by
  rcases hp.eq_or_lt with rfl | hpp
  · rcases hq.eq_or_lt with rfl | hqp
    · simp
    · simp only [zero_mul, zero_sub, neg_sub]
      have heq : (3 / 2 : ℝ) * (-q) ^ 2 / (0 + 2 * q) = (3 / 4 : ℝ) * q := by
        field_simp [hqp.ne']
        ring
      rw [heq]
      linarith
  · have hqp : 0 < q := hpq hpp
    have hsc := scalar_pinsker_bound (div_pos hpp hqp)
    have hmul := mul_le_mul_of_nonneg_left hsc hqp.le
    have h1 : q * ((3 / 2 : ℝ) * (p / q - 1) ^ 2 / (p / q + 2)) =
        (3 / 2 : ℝ) * (p - q) ^ 2 / (p + 2 * q) := by
      have hp2q : p + 2 * q ≠ 0 := by linarith
      have hpq2 : p / q + 2 ≠ 0 := by
        have : 0 < p / q + 2 := by positivity
        exact this.ne'
      field_simp [hqp.ne', hp2q, hpq2]
    have h2 : q * (p / q * Real.log (p / q) - (p / q - 1)) = p * Real.log (p / q) - (p - q) := by
      field_simp [hqp.ne']
    linarith

/-- **Sharp Pinsker's Inequality:**
For any two finite probability distributions `p, q` with `p ≪ q` (`∀ a, 0 < p a → 0 < q a`),
`2 * tvDist p q ^ 2 ≤ klDiv p q` (optimal constant `2`). -/
theorem pinsker_ineq {α : Type} [Fintype α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q) (hpq : ∀ a, 0 < p a → 0 < q a) :
    2 * tvDist p q ^ 2 ≤ klDiv p q := by
  have hz : ∑ a, (p a - q a) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hsum_le : (3 / 2 : ℝ) * ∑ a, (p a - q a) ^ 2 / (p a + 2 * q a) ≤ klDiv p q := by
    rw [Finset.mul_sum]
    calc
      ∑ a, (3 / 2 : ℝ) * ((p a - q a) ^ 2 / (p a + 2 * q a))
          = ∑ a, (3 / 2 : ℝ) * (p a - q a) ^ 2 / (p a + 2 * q a) := by
            apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ ∑ a, (p a * Real.log (p a / q a) - (p a - q a)) :=
            Finset.sum_le_sum fun a _ => pointwise_pinsker_bound (hp.nonneg a) (hq.nonneg a) (hpq a)
      _ = klDiv p q - ∑ a, (p a - q a) := by rw [Finset.sum_sub_distrib]; rfl
      _ = klDiv p q := by rw [hz, sub_zero]
  -- Apply Cauchy–Schwarz to `|p a - q a| = (|p a - q a| / √(p a + 2 q a)) * √(p a + 2 q a)`.
  let u : α → ℝ := fun a => |p a - q a| / Real.sqrt (p a + 2 * q a)
  let v : α → ℝ := fun a => Real.sqrt (p a + 2 * q a)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have huv : ∀ a, u a * v a = |p a - q a| := by
    intro a
    have hnn : 0 ≤ p a + 2 * q a := by linarith [hp.nonneg a, hq.nonneg a]
    rcases hnn.eq_or_lt with h0 | hpos
    · have hp0 : p a = 0 := by linarith [hp.nonneg a, hq.nonneg a]
      have hq0 : q a = 0 := by linarith [hp.nonneg a, hq.nonneg a]
      simp [u, v, hp0, hq0]
    · dsimp only [u, v]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  have hu2 : ∀ a, u a ^ 2 = (p a - q a) ^ 2 / (p a + 2 * q a) := by
    intro a
    have hnn : 0 ≤ p a + 2 * q a := by linarith [hp.nonneg a, hq.nonneg a]
    dsimp only [u]
    rw [div_pow, sq_abs, Real.sq_sqrt hnn]
  have hv2 : ∑ a, v a ^ 2 = 3 := by
    have hpt : ∀ a, v a ^ 2 = p a + 2 * q a := fun a =>
      Real.sq_sqrt (by linarith [hp.nonneg a, hq.nonneg a])
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one]
    norm_num
  simp_rw [huv, hu2] at hcs
  rw [hv2] at hcs
  unfold tvDist
  nlinarith

/-- KL divergence is nonnegative for distributions with `p ≪ q`. -/
theorem klDiv_nonneg {α : Type} [Fintype α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q) (hpq : ∀ a, 0 < p a → 0 < q a) :
    0 ≤ klDiv p q := by
  have h := pinsker_ineq hp hq hpq
  nlinarith [sq_nonneg (tvDist p q)]

/-- Square-root form of sharp Pinsker's inequality: `tvDist p q ≤ √(klDiv p q / 2)`. -/
theorem tvDist_le_sqrt_half_klDiv {α : Type} [Fintype α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q) (hpq : ∀ a, 0 < p a → 0 < q a) :
    tvDist p q ≤ Real.sqrt (klDiv p q / 2) := by
  have h := pinsker_ineq hp hq hpq
  have hsq : tvDist p q ^ 2 ≤ klDiv p q / 2 := by linarith
  calc
    tvDist p q = Real.sqrt (tvDist p q ^ 2) := (Real.sqrt_sq (tvDist_nonneg p q)).symm
    _ ≤ Real.sqrt (klDiv p q / 2) := Real.sqrt_le_sqrt hsq

/-- Shannon entropy of any distribution on `α` is at most `Real.log (Fintype.card α)`. -/
theorem entropy_le_log_card {α : Type} [Fintype α] {q : α → ℝ} (hq : IsDist q) :
    entropy q ≤ Real.log (Fintype.card α) := by
  have : Nonempty α := hq.nonempty
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ a, Real.negMulLog (q a) - q a * Real.log (Fintype.card α) ≤
      1 / (Fintype.card α : ℝ) - q a := by
    intro a
    rcases (hq.nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hqN : 0 < q a * Fintype.card α := mul_pos hpos hN
      have hl := Real.one_sub_inv_le_log_of_pos hqN
      rw [Real.log_mul hpos.ne' hN.ne'] at hl
      rw [Real.negMulLog]
      have hlin : q a * (1 - (q a * Fintype.card α)⁻¹) = q a - 1 / (Fintype.card α : ℝ) := by
        field_simp [hpos.ne', hN.ne']
      nlinarith [mul_le_mul_of_nonneg_left hl hpos.le]
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [mul_one_div_cancel hN.ne'] at hs
  unfold entropy
  linarith

/-- Weighted Jensen inequality for squaring: if `w ≥ 0` and `∑ w = 1`, then
`(∑ w_i a_i)^2 ≤ ∑ w_i a_i^2`. -/
theorem weighted_sq_le {ι : Type} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * a i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = w i * a i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = w i * a i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    hsum, one_mul] at hcs
  exact hcs

/-- Averaging / pigeonhole principle for a convex combination: if `w ≥ 0`, `∑ w = 1`, and
`∑ w_i g_i ≤ B`, then there exists `i` with `g_i ≤ B`. -/
theorem exists_le_of_weighted_sum_le {ι : Type} [Fintype ι] {w g : ι → ℝ} {B : ℝ}
    (hw : IsDist w) (hle : ∑ i, w i * g i ≤ B) :
    ∃ i : ι, g i ≤ B := by
  by_contra h
  push Not at h
  have : Nonempty ι := hw.nonempty
  have hlt : B < ∑ i, w i * g i := by
    have hB : B = ∑ i, w i * B := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
    rw [hB]
    have hex : ∃ i ∈ Finset.univ, 0 < w i := by
      by_contra h0
      push Not at h0
      have hall : ∀ i, w i = 0 := fun i => le_antisymm (h0 i (Finset.mem_univ i)) (hw.nonneg i)
      have := hw.sum_eq_one
      simp [hall] at this
    obtain ⟨i0, hi0, hwi0⟩ := hex
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (h i)) (hw.nonneg i))
      ⟨i0, hi0, mul_lt_mul_of_pos_left (h i0) hwi0⟩
  linarith

/-! ## Section 2: Prefix Splicing, Conditional Message Laws, & Exact Telescoping Chain Rule -/

/-- Splice prefix coordinates `< i` from `p` with suffix coordinates `≥ i` from `suf`. -/
def splice {X : Type} {k : Nat} (i : Nat) (p suf : Fin k → X) : Fin k → X :=
  fun j => if j.val < i then p j else suf j

/-- Splicing with prefix length `0` returns `suf`. -/
@[simp]
theorem splice_zero {X : Type} {k : Nat} (p suf : Fin k → X) :
    splice 0 p suf = suf := by
  funext j
  simp [splice]

/-- Splicing with prefix length `k` returns `p`. -/
@[simp]
theorem splice_all {X : Type} {k : Nat} (p suf : Fin k → X) :
    splice k p suf = p := by
  funext j
  simp [splice, j.isLt]

/-- Splicing with prefix length `i.val + 1` after updating `p` at `i` with `x` fixes coordinate `i`
to `x` and leaves coordinates `< i` from `p` and coordinates `> i` from `suf`. -/
theorem splice_succ_update {X : Type} [DecidableEq X] {k : Nat} (i : Fin k)
    (p suf : Fin k → X) (x : X) :
    splice (i.val + 1) (Function.update p i x) suf =
      Function.update (splice i.val p suf) i x := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [splice]
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    dsimp only [splice]
    rw [Function.update_of_ne hji, Function.update_of_ne hji]
    dsimp only [splice]
    by_cases hlt : j.val < i.val
    · have hlt1 : j.val < i.val + 1 := by omega
      simp [hlt, hlt1]
    · have hge1 : ¬ (j.val < i.val + 1) := by omega
      simp [hlt, hge1]

/-- Coordinate `i` of `splice (i.val + 1) (Function.update p i x) suf` equals `x`. -/
@[simp]
theorem splice_succ_update_self {X : Type} {k : Nat} (i : Fin k)
    (p suf : Fin k → X) (x : X) :
    splice (i.val + 1) (Function.update p i x) suf i = x := by
  simp [splice]

private def spliceSwap {X : Type} {k : Nat} (i : Nat) :
    (Fin k → X) × (Fin k → X) → (Fin k → X) × (Fin k → X) :=
  fun ps => (splice i ps.1 ps.2, splice i ps.2 ps.1)

private theorem spliceSwap_involutive {X : Type} {k : Nat} (i : Nat) :
    Function.Involutive (@spliceSwap X k i) := by
  rintro ⟨p, suf⟩
  ext j <;> (dsimp only [spliceSwap, splice]; split_ifs <;> rfl)

private theorem prodDist_splice_mul {X : Type} [Fintype X] {k : Nat} (μ : X → ℝ) (i : Nat)
    (p suf : Fin k → X) :
    prodDist μ k (splice i p suf) * prodDist μ k (splice i suf p) =
      prodDist μ k p * prodDist μ k suf := by
  unfold prodDist
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [splice]
  split_ifs
  · rfl
  · ring

/-- **Involution Averaging Identity:** For independent `p, suf ∼ μ^k`, the spliced tuple
`splice i p suf` has exact law `μ^k`. -/
theorem sum_splice_prodDist {X : Type} [Fintype X] {k : Nat} {μ : X → ℝ} (hμ : IsDist μ)
    (i : Nat) (F : (Fin k → X) → ℝ) :
    ∑ p : Fin k → X, prodDist μ k p * ∑ suf : Fin k → X, prodDist μ k suf * F (splice i p suf) =
      ∑ z : Fin k → X, prodDist μ k z * F z := by
  let σ : Equiv.Perm ((Fin k → X) × (Fin k → X)) :=
    Function.Involutive.toPerm (spliceSwap i) (spliceSwap_involutive i)
  calc
    ∑ p : Fin k → X, prodDist μ k p * ∑ suf : Fin k → X, prodDist μ k suf * F (splice i p suf)
        = ∑ ps : (Fin k → X) × (Fin k → X),
            (prodDist μ k ps.1 * prodDist μ k ps.2) * F (splice i ps.1 ps.2) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro suf _; ring
    _ = ∑ ps : (Fin k → X) × (Fin k → X),
            (prodDist μ k (σ ps).1 * prodDist μ k (σ ps).2) * F (splice i (σ ps).1 (σ ps).2) :=
          (Equiv.sum_comp σ _).symm
    _ = ∑ ps : (Fin k → X) × (Fin k → X),
            (prodDist μ k ps.1 * prodDist μ k ps.2) * F ps.1 := by
          apply Finset.sum_congr rfl
          rintro ⟨p, suf⟩ _
          have hσ1 : (σ (p, suf)).1 = splice i p suf := rfl
          have hσ2 : (σ (p, suf)).2 = splice i suf p := rfl
          have hsp : splice i (splice i p suf) (splice i suf p) = p := by
            funext j; dsimp only [splice]; split_ifs <;> rfl
          rw [hσ1, hσ2, prodDist_splice_mul, hsp]
    _ = (∑ z : Fin k → X, prodDist μ k z * F z) * (∑ suf : Fin k → X, prodDist μ k suf) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro suf _; ring
    _ = ∑ z : Fin k → X, prodDist μ k z * F z := by
          rw [(isDist_prodDist hμ k).sum_eq_one, mul_one]

/-- Overwriting coordinate `i` of `p ∼ μ^k` with an independent draw `x ∼ μ` preserves the
product law `μ^k`. -/
theorem sum_update_prodDist {X : Type} [Fintype X] {k : Nat} {μ : X → ℝ} (hμ : IsDist μ)
    (i : Fin k) (F : (Fin k → X) → ℝ) :
    ∑ p : Fin k → X, prodDist μ k p * ∑ x : X, μ x * F (Function.update p i x) =
      ∑ z : Fin k → X, prodDist μ k z * F z := by
  classical
  let offW (p : Fin k → X) : ℝ := ∏ j ∈ Finset.univ.erase i, μ (p j)
  have hsplit : ∀ p : Fin k → X, prodDist μ k p = μ (p i) * offW p := fun p =>
    (Finset.mul_prod_erase Finset.univ (fun j => μ (p j)) (Finset.mem_univ i)).symm
  have hoff_upd : ∀ (p : Fin k → X) (x : X), offW (Function.update p i x) = offW p := by
    intro p x; apply Finset.prod_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  let swapC : (Fin k → X) × X → (Fin k → X) × X :=
    fun px => (Function.update px.1 i px.2, px.1 i)
  have hinv : Function.Involutive swapC := by
    rintro ⟨p, x⟩
    ext j
    · dsimp only [swapC]; by_cases hji : j = i <;> simp [hji]
    · simp [swapC]
  let σ : Equiv.Perm ((Fin k → X) × X) := Function.Involutive.toPerm swapC hinv
  calc
    ∑ p : Fin k → X, prodDist μ k p * ∑ x : X, μ x * F (Function.update p i x)
        = ∑ px : (Fin k → X) × X, (prodDist μ k px.1 * μ px.2) * F (Function.update px.1 i px.2) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    _ = ∑ px : (Fin k → X) × X,
          (prodDist μ k (σ px).1 * μ (σ px).2) * F (Function.update (σ px).1 i (σ px).2) :=
          (Equiv.sum_comp σ _).symm
    _ = ∑ px : (Fin k → X) × X, (prodDist μ k px.1 * μ px.2) * F px.1 := by
          apply Finset.sum_congr rfl
          rintro ⟨p, x⟩ _
          have hσ1 : (σ (p, x)).1 = Function.update p i x := rfl
          have hσ2 : (σ (p, x)).2 = p i := rfl
          have hupd : Function.update (Function.update p i x) i (p i) = p := by
            funext j; by_cases hji : j = i <;> simp [hji]
          have hw : prodDist μ k (Function.update p i x) * μ (p i) = prodDist μ k p * μ x := by
            rw [hsplit (Function.update p i x), hsplit p, Function.update_self, hoff_upd]
            ring
          rw [hσ1, hσ2, hupd, hw]
    _ = (∑ z : Fin k → X, prodDist μ k z * F z) * (∑ x : X, μ x) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro z _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    _ = ∑ z : Fin k → X, prodDist μ k z * F z := by rw [hμ.sum_eq_one, mul_one]

/-- Prefix-conditioned law of `msg (splice i p suf)` for `suf ∼ μ^k` given prefix coordinates `< i`
of `p`. -/
noncomputable def condMsgDist {X M : Type} [Fintype X] [DecidableEq M] {k : Nat}
    (μ : X → ℝ) (msg : (Fin k → X) → M) (i : Nat) (p : Fin k → X) : M → ℝ :=
  fun m => ∑ suf : Fin k → X, if msg (splice i p suf) = m then prodDist μ k suf else 0

/-- Every prefix-conditioned message law is a valid probability distribution. -/
theorem isDist_condMsgDist {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] {k : Nat}
    {μ : X → ℝ} (hμ : IsDist μ) (msg : (Fin k → X) → M) (i : Nat) (p : Fin k → X) :
    IsDist (condMsgDist μ msg i p) := by
  refine ⟨fun m => Finset.sum_nonneg fun suf _ => by
    split_ifs
    · exact (isDist_prodDist hμ k).nonneg suf
    · exact le_rfl, ?_⟩
  unfold condMsgDist
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (isDist_prodDist hμ k).sum_eq_one

/-- At prefix length `k`, `condMsgDist μ msg k p` is the Dirac mass at `msg p`, which has
zero Shannon entropy. -/
theorem entropy_condMsgDist_all {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] {k : Nat}
    {μ : X → ℝ} (hμ : IsDist μ) (msg : (Fin k → X) → M) (p : Fin k → X) :
    entropy (condMsgDist μ msg k p) = 0 := by
  have hval : ∀ m : M, condMsgDist μ msg k p m = if msg p = m then 1 else 0 := by
    intro m
    unfold condMsgDist
    simp only [splice_all]
    split_ifs
    · exact (isDist_prodDist hμ k).sum_eq_one
    · simp
  unfold entropy
  simp_rw [hval]
  apply Finset.sum_eq_zero
  intro m _
  split_ifs <;> simp

/-- **One-Step Averaging Identity:** Averaging `condMsgDist` at prefix length `i + 1` over the
`i`-th coordinate `x ∼ μ` recovers `condMsgDist` at prefix length `i`. -/
theorem sum_condMsgDist_succ {X M : Type} [Fintype X] [DecidableEq M] {k : Nat}
    {μ : X → ℝ} (hμ : IsDist μ) (msg : (Fin k → X) → M) (i : Fin k) (p : Fin k → X) (m : M) :
    ∑ x : X, μ x * condMsgDist μ msg (i.val + 1) (Function.update p i x) m =
      condMsgDist μ msg i.val p m := by
  classical
  unfold condMsgDist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ suf : Fin k → X,
      ∑ x : X, μ x * (if msg (splice (i.val + 1) (Function.update p i x) suf) = m then
          prodDist μ k suf else 0) =
      prodDist μ k suf *
        ∑ x : X, μ x * (if msg (Function.update (splice i.val p suf) i x) = m then 1 else 0) := by
    intro suf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [splice_succ_update]
    split_ifs <;> ring
  simp_rw [hterm]
  have hupd_eq : ∀ (suf : Fin k → X) (x : X),
      Function.update (splice i.val p suf) i x = splice i.val p (Function.update suf i x) := by
    intro suf x
    funext j
    by_cases hji : j = i
    · subst hji; simp [splice]
    · rw [Function.update_of_ne hji]
      dsimp only [splice]
      rw [Function.update_of_ne hji]
  simp_rw [hupd_eq]
  have hres := sum_update_prodDist hμ i (fun z => if msg (splice i.val p z) = m then (1 : ℝ) else 0)
  rw [hres]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> ring

/-- **Absolute Continuity Along One Step:** Whenever `μ x > 0` and the `(i + 1)`-conditioned law
assigns positive mass to `m`, the `i`-conditioned law also assigns positive mass to `m`. -/
theorem condMsgDist_pos_of_succ_pos {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] {k : Nat}
    {μ : X → ℝ} (hμ : IsDist μ) (msg : (Fin k → X) → M) (i : Fin k) (p : Fin k → X)
    {x : X} (hx : 0 < μ x) {m : M}
    (hm : 0 < condMsgDist μ msg (i.val + 1) (Function.update p i x) m) :
    0 < condMsgDist μ msg i.val p m := by
  rw [← sum_condMsgDist_succ hμ msg i p m]
  have hsingle : μ x * condMsgDist μ msg (i.val + 1) (Function.update p i x) m ≤
      ∑ x' : X, μ x' * condMsgDist μ msg (i.val + 1) (Function.update p i x') m :=
    Finset.single_le_sum
      (fun x' _ => mul_nonneg (hμ.nonneg x') ((isDist_condMsgDist hμ msg _ _).nonneg m))
      (Finset.mem_univ x)
  exact lt_of_lt_of_le (mul_pos hx hm) hsingle

/-- **One-Step Entropy Drop Identity:**
For fixed prefix `p`, the expected KL divergence from the `(i + 1)`-conditioned message law to
the `i`-conditioned message law equals the exact drop in conditional Shannon entropy. -/
theorem sum_kl_condMsgDist_eq_entropy_drop {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]
    {k : Nat} {μ : X → ℝ} (hμ : IsDist μ) (msg : (Fin k → X) → M) (i : Fin k) (p : Fin k → X) :
    ∑ x : X, μ x * klDiv (condMsgDist μ msg (i.val + 1) (Function.update p i x))
        (condMsgDist μ msg i.val p) =
      entropy (condMsgDist μ msg i.val p) -
        ∑ x : X, μ x * entropy (condMsgDist μ msg (i.val + 1) (Function.update p i x)) := by
  let q0 := condMsgDist μ msg i.val p
  let q1 (x : X) := condMsgDist μ msg (i.val + 1) (Function.update p i x)
  have hsplit : ∀ x : X, μ x * klDiv (q1 x) q0 =
      ∑ m : M, (-(μ x * Real.negMulLog (q1 x m)) - μ x * (q1 x m * Real.log (q0 m))) := by
    intro x
    unfold klDiv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rcases (hμ.nonneg x).eq_or_lt with hx0 | hxp
    · rw [← hx0]; simp
    · rcases ((isDist_condMsgDist hμ msg (i.val + 1) (Function.update p i x)).nonneg m).eq_or_lt with h10 | h1p
      · have h10' : q1 x m = 0 := h10.symm
        rw [h10']
        simp
      · have h0p : 0 < q0 m := condMsgDist_pos_of_succ_pos hμ msg i p hxp h1p
        rw [Real.log_div h1p.ne' h0p.ne', Real.negMulLog]
        ring
  change ∑ x : X, μ x * klDiv (q1 x) q0 = entropy q0 - ∑ x : X, μ x * entropy (q1 x)
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ x : X, ∑ m : M, μ x * Real.negMulLog (q1 x m) = ∑ x : X, μ x * entropy (q1 x) := by
    apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]; rfl
  have h2 : ∑ x : X, ∑ m : M, μ x * (q1 x m * Real.log (q0 m)) = -entropy q0 := by
    rw [Finset.sum_comm]
    unfold entropy
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have hfac : ∑ x : X, μ x * (q1 x m * Real.log (q0 m)) =
        (∑ x : X, μ x * q1 x m) * Real.log (q0 m) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hfac, sum_condMsgDist_succ hμ msg i p m, Real.negMulLog]
    ring
  rw [h1, h2]
  ring

/-- Average conditional entropy `H(M | X_0, …, X_{i-1})` of `msg (X_0, …, X_{k-1})` for `X ∼ μ^k`. -/
noncomputable def avgCondEntropy {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] {k : Nat}
    (μ : X → ℝ) (msg : (Fin k → X) → M) (i : Nat) : ℝ :=
  ∑ p : Fin k → X, prodDist μ k p * entropy (condMsgDist μ msg i p)

/-- **Exact Telescoping Chain Rule of Mutual Information:**
`∑_{i < k} I(M ; X_i | X_{<i}) = H(M) ≤ Real.log (Fintype.card M)`. -/
theorem sum_prefix_kl_le_log_card {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] {k : Nat}
    {μ : X → ℝ} (hμ : IsDist μ) (msg : (Fin k → X) → M) :
    ∑ i : Fin k, ∑ p : Fin k → X, prodDist μ k p *
        ∑ x : X, μ x * klDiv (condMsgDist μ msg (i.val + 1) (Function.update p i x))
          (condMsgDist μ msg i.val p) ≤
      Real.log (Fintype.card M) := by
  have hstep : ∀ i : Fin k,
      ∑ p : Fin k → X, prodDist μ k p *
          ∑ x : X, μ x * klDiv (condMsgDist μ msg (i.val + 1) (Function.update p i x))
            (condMsgDist μ msg i.val p) =
        avgCondEntropy μ msg i.val - avgCondEntropy μ msg (i.val + 1) := by
    intro i
    simp_rw [sum_kl_condMsgDist_eq_entropy_drop hμ msg i]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact sum_update_prodDist hμ i (fun z => entropy (condMsgDist μ msg (i.val + 1) z))
  simp_rw [hstep]
  have htele : ∀ n : Nat,
      ∑ i : Fin n, (avgCondEntropy μ msg i.val - avgCondEntropy μ msg (i.val + 1)) =
        avgCondEntropy μ msg 0 - avgCondEntropy μ msg n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        ring
  rw [htele k]
  have hEnd : avgCondEntropy μ msg k = 0 := by
    unfold avgCondEntropy
    apply Finset.sum_eq_zero
    intro p _
    rw [entropy_condMsgDist_all hμ msg p, mul_zero]
  rw [hEnd, sub_zero]
  have : Nonempty X := hμ.nonempty
  obtain ⟨p0⟩ : Nonempty (Fin k → X) := ⟨fun _ => Classical.arbitrary X⟩
  have h0_const : ∀ p : Fin k → X, condMsgDist μ msg 0 p = condMsgDist μ msg 0 p0 := by
    intro p; funext m; simp [condMsgDist]
  have h0_eq : avgCondEntropy μ msg 0 = entropy (condMsgDist μ msg 0 p0) := by
    unfold avgCondEntropy
    simp_rw [h0_const]
    rw [← Finset.sum_mul, (isDist_prodDist hμ k).sum_eq_one, one_mul]
  rw [h0_eq]
  exact entropy_le_log_card (isDist_condMsgDist hμ msg 0 p0)

/-! ## Section 3: Block-Selection Operators & MNSW Round-Elimination Lemmas -/

/-- Prefix reveal map: exposes coordinates `j < i` of `x : Fin k → X` as `some (x j)` and hides
coordinates `j ≥ i` as `none`. -/
def prefixOf {X : Type} {k : Nat} (i : Fin k) (x : Fin k → X) : Fin k → Option X :=
  fun j => if j.val < i.val then some (x j) else none

/-- Splicing with prefix length `i.val` or `i.val + 1` leaves `prefixOf i` unchanged. -/
theorem prefixOf_splice_succ_update {X : Type} {k : Nat} (i : Fin k)
    (p suf : Fin k → X) (x : X) :
    prefixOf i (splice (i.val + 1) (Function.update p i x) suf) = prefixOf i p := by
  funext j
  dsimp only [prefixOf, splice]
  by_cases hlt : j.val < i.val
  · have hlt1 : j.val < i.val + 1 := by omega
    have hne : j ≠ i := fun h => by subst h; omega
    simp [hlt, hlt1, Function.update_of_ne hne]
  · simp [hlt]

/-- Alice-vector `k`-fold block-selection operator `blockSelectA f k`:
Alice holds `x : Fin k → X`, Bob holds `(i, y) : Fin k × Y`, and the target is `f (x i) y`. -/
def blockSelectA {X Y α : Type} (f : X → Y → α) (k : Nat) :
    (Fin k → X) → (Fin k × Y) → α :=
  fun x iy => f (x iy.1) iy.2

/-- Bob-vector `k`-fold block-selection operator `blockSelectB f k` (exact dual of `blockSelectA`):
Alice holds `(i, x) : Fin k × X`, Bob holds `y : Fin k → Y`, and the target is `f x (y i)`. -/
def blockSelectB {X Y α : Type} (f : X → Y → α) (k : Nat) :
    (Fin k × X) → (Fin k → Y) → α :=
  fun ix y => f ix.2 (y ix.1)

/-- Distributional error of a deterministic `r`-round protocol `P` computing `f` on the product
distribution `μX × μY`. -/
noncomputable def distErr {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r : Nat} {t : Turn} (μX : X → ℝ) (μY : Y → ℝ)
    (P : AsymDetProto X Y α a b r t) (f : X → Y → α) : ℝ :=
  ∑ x : X, ∑ y : Y, μX x * μY y * (if P.eval x y = f x y then 0 else 1)

/-- Distributional error of a deterministic protocol `P` on the prefix-revealed `k`-fold
block-selection distribution: `i ∼ Unif(Fin k)`, `x ∼ μX^k`, `y ∼ μY`, Alice receives `x`, Bob
receives `(i, prefixOf i x, y)`, and the target is `f (x i) y`. -/
noncomputable def prefixDistErr {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r : Nat} {t : Turn} (k : Nat) (μX : X → ℝ) (μY : Y → ℝ)
    (P : AsymDetProto (Fin k → X) (Fin k × (Fin k → Option X) × Y) α a b r t)
    (f : X → Y → α) : ℝ :=
  ((1 : ℝ) / k) * ∑ i : Fin k, ∑ x : Fin k → X, ∑ y : Y,
    prodDist μX k x * μY y * (if P.eval x (i, prefixOf i x, y) = f (x i) y then 0 else 1)

/-- Swapping players leaves `distErr` invariant. -/
theorem distErr_swapPlayers {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r : Nat} {t : Turn} (μX : X → ℝ) (μY : Y → ℝ)
    (P : AsymDetProto X Y α a b r t) (f : X → Y → α) :
    distErr μY μX P.swapPlayers (fun y x => f x y) = distErr μX μY P f := by
  unfold distErr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  simp only [AsymDetProto.swapPlayers_eval]
  ring

/-- A deterministic protocol computing `f` everywhere has zero distributional error. -/
theorem distErr_eq_zero_of_computesFn {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r : Nat} {t : Turn} (μX : X → ℝ) (μY : Y → ℝ)
    {P : AsymDetProto X Y α a b r t} {f : X → Y → α} (hP : P.ComputesFn f) :
    distErr μX μY P f = 0 := by
  unfold distErr
  apply Finset.sum_eq_zero; intro x _
  apply Finset.sum_eq_zero; intro y _
  simp [hP x y]

/-- **Yao's Minimax Averaging (Product Distributions):**
Any public-coin randomized `r`-round protocol `P` with worst-case error `≤ p / q` has a
deterministic coin `c : Fin R` with distributional error `≤ p / q` on `μX × μY`. -/
theorem randProto_to_det_distErr {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r R p q : Nat} {t : Turn} (hq : 0 < q)
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY)
    (P : AsymRandProto X Y α a b r t R) {f : X → Y → α} (hP : P.HasErrorLe f p q) :
    ∃ c : Fin R, distErr μX μY (P.proto c) f ≤ (p : ℝ) / (q : ℝ) := by
  have : Nonempty (Fin R) := ⟨⟨0, P.hR⟩⟩
  have hRpos : (0 : ℝ) < R := by exact_mod_cast P.hR
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have havg : ∑ c : Fin R, unifDist c * distErr μX μY (P.proto c) f ≤ (p : ℝ) / (q : ℝ) := by
    unfold unifDist distErr
    simp only [Fintype.card_fin]
    rw [← Finset.mul_sum]
    have hswap : ∑ c : Fin R, ∑ x : X, ∑ y : Y,
        μX x * μY y * (if (P.proto c).eval x y = f x y then (0 : ℝ) else 1) =
        ∑ x : X, ∑ y : Y, μX x * μY y * (P.errCount f x y : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.mul_sum]
      congr 1
      unfold AsymRandProto.errCount
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro c _
      split_ifs <;> simp_all
    rw [hswap, Finset.mul_sum]
    calc
      ∑ x : X, (1 / (R : ℝ)) * ∑ y : Y, μX x * μY y * (P.errCount f x y : ℝ)
          ≤ ∑ x : X, ∑ y : Y, μX x * μY y * ((p : ℝ) / (q : ℝ)) := by
            apply Finset.sum_le_sum; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro y _
            have herr : (P.errCount f x y : ℝ) * (q : ℝ) ≤ (p : ℝ) * (R : ℝ) := by
              exact_mod_cast hP x y
            have hdiv : (1 / (R : ℝ)) * (P.errCount f x y : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
              rw [one_div_mul_eq_div, div_le_div_iff₀ hRpos hqpos]
              exact herr
            have hnn : 0 ≤ μX x * μY y := mul_nonneg (hX.nonneg x) (hY.nonneg y)
            calc
              (1 / (R : ℝ)) * (μX x * μY y * (P.errCount f x y : ℝ))
                  = μX x * μY y * ((1 / (R : ℝ)) * (P.errCount f x y : ℝ)) := by ring
              _ ≤ μX x * μY y * ((p : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hdiv hnn
      _ = (p : ℝ) / (q : ℝ) := by
            simp_rw [← Finset.sum_mul]
            have h1 : ∑ x : X, ∑ y : Y, μX x * μY y = 1 := by
              simp_rw [← Finset.mul_sum, hY.sum_eq_one, mul_one]; exact hX.sum_eq_one
            rw [h1, one_mul]
  exact exists_le_of_weighted_sum_le isDist_unifDist havg

/-- **MNSW Master Prefix-Revealed Round-Elimination Lemma (Alice Speaks First):**
Let `0 < k`, `hμX : IsDist μX`, `hμY : IsDist μY`. For ANY `(r + 1)`-round Alice-first protocol
`P : AsymDetProto (Fin k → X) (Fin k × (Fin k → Option X) × Y) α a b (r + 1) .alice`,
there exists a deterministic `r`-round Bob-first protocol `Q : AsymDetProto X Y α a b r .bob`
whose distributional error on `μX × μY` satisfies:
`distErr μX μY Q f ≤ prefixDistErr k μX μY P f + √(a * ln 2 / (2 * k))`. -/
theorem mnsw_round_elimination_prefix_alice_dist
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat} (hk : 0 < k)
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY)
    (P : AsymDetProto (Fin k → X) (Fin k × (Fin k → Option X) × Y) α a b (r + 1) .alice)
    (f : X → Y → α) :
    ∃ Q : AsymDetProto X Y α a b r .bob,
      distErr μX μY Q f ≤
        prefixDistErr k μX μY P f + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  classical
  cases P with
  | aliceSend msg next =>
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have : Nonempty X := hX.nonempty
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      let q0 (i : Fin k) (p : Fin k → X) : Fin (2 ^ a) → ℝ := condMsgDist μX msg i.val p
      let q1 (i : Fin k) (p : Fin k → X) (x : X) : Fin (2 ^ a) → ℝ :=
        condMsgDist μX msg (i.val + 1) (Function.update p i x)
      -- Per-input Bob-averaged error of continuation `next m` when Alice uses `z` and Bob sees `(i, prefixOf i p, y)`.
      let yErr (i : Fin k) (p z : Fin k → X) (m : Fin (2 ^ a)) : ℝ :=
        ∑ y : Y, μY y * (if (next m).eval z (i, prefixOf i p, y) = f (z i) y then 0 else 1)
      have hyErr_bounds : ∀ i p z m, 0 ≤ yErr i p z m ∧ yErr i p z m ≤ 1 := by
        intro i p z m
        constructor
        · apply Finset.sum_nonneg; intro y _
          apply mul_nonneg (hY.nonneg y); split_ifs <;> norm_num
        · calc
            yErr i p z m ≤ ∑ y : Y, μY y * 1 := by
              apply Finset.sum_le_sum; intro y _
              apply mul_le_mul_of_nonneg_left _ (hY.nonneg y); split_ifs <;> norm_num
            _ = 1 := by simp [hY.sum_eq_one]
      -- For each `(i, p, x, m)`, pick a deterministic suffix minimizing `yErr` among valid suffixes.
      let validSuf (i : Fin k) (p : Fin k → X) (x : X) (m : Fin (2 ^ a)) : Finset (Fin k → X) :=
        Finset.univ.filter fun suf =>
          msg (splice (i.val + 1) (Function.update p i x) suf) = m
      have hsufEx : ∀ (i : Fin k) (p : Fin k → X) (x : X) (m : Fin (2 ^ a)),
          ∃ sufStar : Fin k → X,
            ∀ suf ∈ validSuf i p x m,
              yErr i p (splice (i.val + 1) (Function.update p i x) sufStar) m ≤
                yErr i p (splice (i.val + 1) (Function.update p i x) suf) m := by
        intro i p x m
        by_cases hne : (validSuf i p x m).Nonempty
        · obtain ⟨s, _, hsmin⟩ := Finset.exists_min_image (validSuf i p x m)
            (fun suf => yErr i p (splice (i.val + 1) (Function.update p i x) suf) m) hne
          exact ⟨s, hsmin⟩
        · refine ⟨p, fun suf hsuf => False.elim (hne ⟨suf, hsuf⟩)⟩
      choose sufStar hsufMin using hsufEx
      let pad (i : Fin k) (p : Fin k → X) (m : Fin (2 ^ a)) (x : X) : Fin k → X :=
        splice (i.val + 1) (Function.update p i x) (sufStar i p x m)
      let eStar (i : Fin k) (p : Fin k → X) (x : X) (m : Fin (2 ^ a)) : ℝ :=
        yErr i p (pad i p m x) m
      let cand (i : Fin k) (p : Fin k → X) (m : Fin (2 ^ a)) : AsymDetProto X Y α a b r .bob :=
        (next m).mapInputs (pad i p m) (fun y => (i, prefixOf i p, y))
      have hcand_err : ∀ i p m,
          distErr μX μY (cand i p m) f = ∑ x : X, μX x * eStar i p x m := by
        intro i p m
        unfold distErr
        apply Finset.sum_congr rfl; intro x _
        dsimp only [eStar, yErr, cand]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        simp only [AsymDetProto.mapInputs_eval, pad, splice_succ_update_self]
        ring
      -- Pointwise inequality for each `(i, p, x)`:
      -- `∑ m, q0 i p m * eStar i p x m ≤ (real suffix-averaged error) + TV(q1 i p x, q0 i p)`.
      have hpt_err : ∀ i p x,
          ∑ m : Fin (2 ^ a), q0 i p m * eStar i p x m ≤
            (∑ suf : Fin k → X, prodDist μX k suf *
              yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                (msg (splice (i.val + 1) (Function.update p i x) suf))) +
            tvDist (q1 i p x) (q0 i p) := by
        intro i p x
        have htv : ∑ m : Fin (2 ^ a), (q0 i p m - q1 i p x m) * eStar i p x m ≤
            tvDist (q0 i p) (q1 i p x) :=
          sum_mul_sub_le_tvDist (isDist_condMsgDist hX msg _ _) (isDist_condMsgDist hX msg _ _)
            (fun m => eStar i p x m)
            (fun m => (hyErr_bounds i p (pad i p m x) m).1)
            (fun m => (hyErr_bounds i p (pad i p m x) m).2)
        have hq1_le : ∑ m : Fin (2 ^ a), q1 i p x m * eStar i p x m ≤
            ∑ suf : Fin k → X, prodDist μX k suf *
              yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                (msg (splice (i.val + 1) (Function.update p i x) suf)) := by
          have hterm : ∀ m : Fin (2 ^ a), q1 i p x m * eStar i p x m ≤
              ∑ suf : Fin k → X,
                if msg (splice (i.val + 1) (Function.update p i x) suf) = m then
                  prodDist μX k suf *
                    yErr i p (splice (i.val + 1) (Function.update p i x) suf) m
                else 0 := by
            intro m
            dsimp only [q1, condMsgDist]
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum; intro suf _
            split_ifs with hmsg
            · have hsuf : suf ∈ validSuf i p x m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmsg⟩
              exact mul_le_mul_of_nonneg_left (hsufMin i p x m suf hsuf)
                ((isDist_prodDist hX k).nonneg suf)
            · simp
          calc
            ∑ m : Fin (2 ^ a), q1 i p x m * eStar i p x m
                ≤ ∑ m : Fin (2 ^ a), ∑ suf : Fin k → X,
                    if msg (splice (i.val + 1) (Function.update p i x) suf) = m then
                      prodDist μX k suf *
                        yErr i p (splice (i.val + 1) (Function.update p i x) suf) m
                    else 0 := Finset.sum_le_sum (fun m _ => hterm m)
            _ = ∑ suf : Fin k → X, prodDist μX k suf *
                  yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                    (msg (splice (i.val + 1) (Function.update p i x) suf)) := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro suf _
                  rw [Finset.sum_ite_eq]
                  simp
        have hsub : ∑ m : Fin (2 ^ a), q0 i p m * eStar i p x m -
            ∑ m : Fin (2 ^ a), q1 i p x m * eStar i p x m =
            ∑ m : Fin (2 ^ a), (q0 i p m - q1 i p x m) * eStar i p x m := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        rw [tvDist_comm] at htv
        linarith
      -- Average `hpt_err` over `x ∼ μX`, `p ∼ μX^k`, `i ∼ Unif(Fin k)`.
      let realTerm : ℝ := ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
        ∑ x : X, μX x * ∑ suf : Fin k → X, prodDist μX k suf *
          yErr i p (splice (i.val + 1) (Function.update p i x) suf)
            (msg (splice (i.val + 1) (Function.update p i x) suf))
      let tvTerm : ℝ := ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
        ∑ x : X, μX x * tvDist (q1 i p x) (q0 i p)
      let candAvg : ℝ := ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
        ∑ m : Fin (2 ^ a), q0 i p m * distErr μX μY (cand i p m) f
      have hcandAvg_le : candAvg ≤ realTerm + tvTerm := by
        have hcand_rw : candAvg = ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
            ∑ x : X, μX x * ∑ m : Fin (2 ^ a), q0 i p m * eStar i p x m := by
          dsimp only [candAvg]
          congr 1; apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro p _; congr 1
          simp_rw [hcand_err, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro m _; ring
        rw [hcand_rw]
        have hrw : realTerm + tvTerm = ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X,
            prodDist μX k p * ∑ x : X, μX x *
              ((∑ suf : Fin k → X, prodDist μX k suf *
                yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                  (msg (splice (i.val + 1) (Function.update p i x) suf))) +
                tvDist (q1 i p x) (q0 i p)) := by
          dsimp only [realTerm, tvTerm]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
          rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
          apply Finset.sum_congr rfl; intro x _; ring
        rw [hrw]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro p _
        apply mul_le_mul_of_nonneg_left _ ((isDist_prodDist hX k).nonneg p)
        apply Finset.sum_le_sum; intro x _
        exact mul_le_mul_of_nonneg_left (hpt_err i p x) (hX.nonneg x)
      -- Step A: `realTerm = prefixDistErr k μX μY (.aliceSend msg next) f`.
      have hreal_eq : realTerm = prefixDistErr k μX μY (.aliceSend msg next) f := by
        dsimp only [realTerm, prefixDistErr]
        congr 1; apply Finset.sum_congr rfl; intro i _
        let errOf (z : Fin k → X) : ℝ :=
          ∑ y : Y, μY y * (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1)
        have hrew : ∀ (p : Fin k → X) (x : X) (suf : Fin k → X),
            yErr i p (splice (i.val + 1) (Function.update p i x) suf)
              (msg (splice (i.val + 1) (Function.update p i x) suf)) =
            errOf (splice (i.val + 1) (Function.update p i x) suf) := by
          intro p x suf
          dsimp only [yErr, errOf]
          rw [prefixOf_splice_succ_update]
        simp_rw [hrew]
        let F (p' : Fin k → X) : ℝ :=
          ∑ suf : Fin k → X, prodDist μX k suf * errOf (splice (i.val + 1) p' suf)
        have h1 : ∀ p : Fin k → X,
            ∑ x : X, μX x * ∑ suf : Fin k → X, prodDist μX k suf *
              errOf (splice (i.val + 1) (Function.update p i x) suf) =
            ∑ x : X, μX x * F (Function.update p i x) := fun _ => rfl
        simp_rw [h1]
        rw [sum_update_prodDist hX i F]
        dsimp only [F]
        rw [sum_splice_prodDist hX (i.val + 1)]
        apply Finset.sum_congr rfl; intro z _
        dsimp only [errOf, AsymDetProto.eval]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [← mul_assoc]
        by_cases h : (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y <;> simp [h]
      -- Step B: Bound `tvTerm ≤ √(a * ln 2 / (2 * k))` by Jensen + sharp Pinsker + chain rule.
      have htv_le : tvTerm ≤ Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        let W : Fin k × (Fin k → X) × X → ℝ :=
          fun ipx => ((1 : ℝ) / k) * prodDist μX k ipx.2.1 * μX ipx.2.2
        let G : Fin k × (Fin k → X) × X → ℝ :=
          fun ipx => tvDist (q1 ipx.1 ipx.2.1 ipx.2.2) (q0 ipx.1 ipx.2.1)
        have hW_nn : ∀ ipx ∈ Finset.univ, 0 ≤ W ipx := fun ipx _ =>
          mul_nonneg (mul_nonneg (by positivity) ((isDist_prodDist hX k).nonneg _)) (hX.nonneg _)
        have hW_sum : ∑ ipx : Fin k × (Fin k → X) × X, W ipx = 1 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, W]
          have hinner : ∑ p : Fin k → X, ∑ x : X,
              ((1 : ℝ) / k) * prodDist μX k p * μX x = (1 : ℝ) / k := by
            have h1 : ∀ p : Fin k → X, ∑ x : X, ((1 : ℝ) / k) * prodDist μX k p * μX x =
                ((1 : ℝ) / k) * prodDist μX k p := fun p => by
              rw [← Finset.mul_sum, hX.sum_eq_one, mul_one]
            simp_rw [h1]
            rw [← Finset.mul_sum, (isDist_prodDist hX k).sum_eq_one, mul_one]
          rw [Finset.sum_congr rfl (fun _ _ => hinner)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
        have htv_eq : tvTerm = ∑ ipx : Fin k × (Fin k → X) × X, W ipx * G ipx := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, W, G]
          dsimp only [tvTerm]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; ring
        have htv_nn : 0 ≤ tvTerm := by
          rw [htv_eq]
          exact Finset.sum_nonneg fun ipx _ =>
            mul_nonneg (hW_nn ipx (Finset.mem_univ _)) (tvDist_nonneg _ _)
        have hsq : tvTerm ^ 2 ≤ (a : ℝ) * Real.log 2 / (2 * (k : ℝ)) := by
          rw [htv_eq]
          calc
            (∑ ipx, W ipx * G ipx) ^ 2
                ≤ ∑ ipx, W ipx * G ipx ^ 2 := weighted_sq_le Finset.univ W G hW_nn hW_sum
            _ ≤ ∑ ipx, W ipx * (klDiv (q1 ipx.1 ipx.2.1 ipx.2.2) (q0 ipx.1 ipx.2.1) / 2) := by
                  apply Finset.sum_le_sum; rintro ⟨i, p, x⟩ _
                  rcases (hX.nonneg x).eq_or_lt with hx0 | hxp
                  · simp [W, ← hx0]
                  · have hpin := pinsker_ineq (isDist_condMsgDist hX msg _ _)
                      (isDist_condMsgDist hX msg _ _)
                      (fun m hm => condMsgDist_pos_of_succ_pos hX msg i p hxp hm)
                    have hle : G (i, p, x) ^ 2 ≤ klDiv (q1 i p x) (q0 i p) / 2 := by
                      dsimp only [G]; linarith
                    exact mul_le_mul_of_nonneg_left hle (hW_nn (i, p, x) (Finset.mem_univ _))
            _ = (1 / (2 * (k : ℝ))) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
                  ∑ x : X, μX x * klDiv (q1 i p x) (q0 i p) := by
                  rw [Fintype.sum_prod_type]
                  simp_rw [Fintype.sum_prod_type, W]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro i _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro p _
                  rw [Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro x _; ring
            _ ≤ (1 / (2 * (k : ℝ))) * Real.log (Fintype.card (Fin (2 ^ a))) :=
                  mul_le_mul_of_nonneg_left (sum_prefix_kl_le_log_card hX msg) (by positivity)
            _ = (a : ℝ) * Real.log 2 / (2 * (k : ℝ)) := by
                  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
                  ring
        calc
          tvTerm = Real.sqrt (tvTerm ^ 2) := (Real.sqrt_sq htv_nn).symm
          _ ≤ Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := Real.sqrt_le_sqrt hsq
      -- Step C: Extract the minimizing triple `(i*, p*, m*)` from the convex combination `candAvg`.
      let Wc : Fin k × (Fin k → X) × Fin (2 ^ a) → ℝ :=
        fun ipm => ((1 : ℝ) / k) * prodDist μX k ipm.2.1 * q0 ipm.1 ipm.2.1 ipm.2.2
      have hWc_dist : IsDist Wc := by
        refine ⟨fun ipm => mul_nonneg (mul_nonneg (by positivity)
          ((isDist_prodDist hX k).nonneg _)) ((isDist_condMsgDist hX msg _ _).nonneg _), ?_⟩
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Wc]
        have hinner : ∀ i : Fin k, ∑ p : Fin k → X, ∑ m : Fin (2 ^ a),
            ((1 : ℝ) / k) * prodDist μX k p * q0 i p m = (1 : ℝ) / k := by
          intro i
          have h1 : ∀ p : Fin k → X, ∑ m : Fin (2 ^ a),
              ((1 : ℝ) / k) * prodDist μX k p * q0 i p m =
              ((1 : ℝ) / k) * prodDist μX k p := fun p => by
            rw [← Finset.mul_sum, (isDist_condMsgDist hX msg i.val p).sum_eq_one, mul_one]
          simp_rw [h1, ← Finset.mul_sum, (isDist_prodDist hX k).sum_eq_one, mul_one]
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hkpos.ne']
      have hWc_eq : ∑ ipm : Fin k × (Fin k → X) × Fin (2 ^ a),
          Wc ipm * distErr μX μY (cand ipm.1 ipm.2.1 ipm.2.2) f = candAvg := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Wc]
        dsimp only [candAvg]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
      have htot : ∑ ipm : Fin k × (Fin k → X) × Fin (2 ^ a),
          Wc ipm * distErr μX μY (cand ipm.1 ipm.2.1 ipm.2.2) f ≤
          prefixDistErr k μX μY (.aliceSend msg next) f +
            Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        rw [hWc_eq]
        linarith
      obtain ⟨⟨iStar, pStar, mStar⟩, hmin⟩ := exists_le_of_weighted_sum_le hWc_dist htot
      exact ⟨cand iStar pStar mStar, hmin⟩

/-- Elementary numerical bound: `Real.log 2 / 2 ≤ 1` (in fact `Real.log 2 < 1`), so
`√(a * ln 2 / (2 * k)) ≤ √(a / k)`. -/
theorem sqrt_mul_log_two_div_two_le (a k : Nat) :
    Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) ≤ Real.sqrt ((a : ℝ) / (k : ℝ)) := by
  apply Real.sqrt_le_sqrt
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases hk.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have h2k : 0 < 2 * (k : ℝ) := by linarith
    rw [div_le_div_iff₀ h2k hpos]
    have hak : 0 ≤ (a : ℝ) * (k : ℝ) := mul_nonneg ha hpos.le
    nlinarith

/-- **MNSW Round-Elimination Lemma (Alice-Vector Block Selection `blockSelectA`):**
If `blockSelectA f k` has an `(r + 1)`-round Alice-first protocol `P` with distributional error
`δ` on `μX^k × (Unif(Fin k) × μY)`, then `f` has a deterministic `r`-round Bob-first protocol `Q`
with distributional error at most `δ + √(a * ln 2 / (2 * k))`. -/
theorem mnsw_round_elimination_alice_dist
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat} (hk : 0 < k)
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY)
    (P : AsymDetProto (Fin k → X) (Fin k × Y) α a b (r + 1) .alice) (f : X → Y → α) :
    ∃ Q : AsymDetProto X Y α a b r .bob,
      distErr μX μY Q f ≤
        distErr (prodDist μX k) (pairDist (@unifDist (Fin k) _) μY) P (blockSelectA f k) +
          Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  let P' : AsymDetProto (Fin k → X) (Fin k × (Fin k → Option X) × Y) α a b (r + 1) .alice :=
    P.mapInputs id (fun ipy => (ipy.1, ipy.2.2))
  obtain ⟨Q, hQ⟩ := mnsw_round_elimination_prefix_alice_dist hk hX hY P' f
  have herr_eq : prefixDistErr k μX μY P' f =
      distErr (prodDist μX k) (pairDist (@unifDist (Fin k) _) μY) P (blockSelectA f k) := by
    unfold prefixDistErr distErr pairDist unifDist blockSelectA
    simp only [Fintype.card_fin, P', AsymDetProto.mapInputs_eval, id_eq]
    rw [Finset.mul_sum]
    have hpull : ∑ i : Fin k, (1 / (k : ℝ)) * ∑ x : Fin k → X, ∑ y : Y,
        prodDist μX k x * μY y * (if P.eval x (i, y) = f (x i) y then (0 : ℝ) else 1) =
        ∑ i : Fin k, ∑ x : Fin k → X, ∑ y : Y,
          prodDist μX k x * ((1 / (k : ℝ)) * μY y) *
            (if P.eval x (i, y) = f (x i) y then (0 : ℝ) else 1) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [hpull, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]
  rw [herr_eq] at hQ
  exact ⟨Q, hQ⟩

/-- **MNSW Round-Elimination Lemma (Bob-Vector Block Selection `blockSelectB`, Bob Speaks First):**
If `blockSelectB f k` has an `(r + 1)`-round Bob-first protocol `P` with distributional error `δ`
on `(Unif(Fin k) × μX) × μY^k`, then `f` has a deterministic `r`-round Alice-first protocol `Q`
with distributional error at most `δ + √(b * ln 2 / (2 * k))`. -/
theorem mnsw_round_elimination_bob_dist
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat} (hk : 0 < k)
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY)
    (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) (f : X → Y → α) :
    ∃ Q : AsymDetProto X Y α a b r .alice,
      distErr μX μY Q f ≤
        distErr (pairDist (@unifDist (Fin k) _) μX) (prodDist μY k) P (blockSelectB f k) +
          Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  let Pswap : AsymDetProto (Fin k → Y) (Fin k × X) α b a (r + 1) .alice := P.swapPlayers
  obtain ⟨Qswap, hQ⟩ := mnsw_round_elimination_alice_dist hk hY hX Pswap (fun y x => f x y)
  let Q : AsymDetProto X Y α a b r .alice := Qswap.swapPlayers
  refine ⟨Q, ?_⟩
  have hL : distErr μX μY Q f = distErr μY μX Qswap (fun y x => f x y) :=
    distErr_swapPlayers μY μX Qswap (fun y x => f x y)
  have hR : distErr (prodDist μY k) (pairDist (@unifDist (Fin k) _) μX) Pswap
      (blockSelectA (fun y x => f x y) k) =
      distErr (pairDist (@unifDist (Fin k) _) μX) (prodDist μY k) P (blockSelectB f k) :=
    distErr_swapPlayers (pairDist (@unifDist (Fin k) _) μX) (prodDist μY k) P (blockSelectB f k)
  rw [hL, ← hR]
  exact hQ

/-- **MNSW Deterministic Round-Elimination Lemma (`blockSelectA`):**
Any exact deterministic `(r + 1)`-round Alice-first protocol for `blockSelectA f k` yields a
deterministic `r`-round Bob-first protocol for `f` with distributional error at most
`√(a / k)` on every product distribution `μX × μY`. -/
theorem mnsw_round_elimination_det
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat} (hk : 0 < k)
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY)
    (P : AsymDetProto (Fin k → X) (Fin k × Y) α a b (r + 1) .alice) {f : X → Y → α}
    (hP : P.ComputesFn (blockSelectA f k)) :
    ∃ Q : AsymDetProto X Y α a b r .bob,
      distErr μX μY Q f ≤ Real.sqrt ((a : ℝ) / (k : ℝ)) := by
  obtain ⟨Q, hQ⟩ := mnsw_round_elimination_alice_dist hk hX hY P f
  rw [distErr_eq_zero_of_computesFn _ _ hP, zero_add] at hQ
  exact ⟨Q, le_trans hQ (sqrt_mul_log_two_div_two_le a k)⟩

/-- **MNSW Deterministic Round-Elimination Lemma (`blockSelectB`, Bob Speaks First):**
Any exact deterministic `(r + 1)`-round Bob-first protocol for `blockSelectB f k` yields a
deterministic `r`-round Alice-first protocol for `f` with distributional error at most
`√(b / k)` on every product distribution `μX × μY`. -/
theorem mnsw_round_elimination_bob_det
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat} (hk : 0 < k)
    {μX : X → ℝ} {μY : Y → ℝ} (hX : IsDist μX) (hY : IsDist μY)
    (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) {f : X → Y → α}
    (hP : P.ComputesFn (blockSelectB f k)) :
    ∃ Q : AsymDetProto X Y α a b r .alice,
      distErr μX μY Q f ≤ Real.sqrt ((b : ℝ) / (k : ℝ)) := by
  obtain ⟨Q, hQ⟩ := mnsw_round_elimination_bob_dist hk hX hY P f
  rw [distErr_eq_zero_of_computesFn _ _ hP, zero_add] at hQ
  exact ⟨Q, le_trans hQ (sqrt_mul_log_two_div_two_le b k)⟩

/-! ## Section 4: General Joint-Distribution Round Elimination & Pushforward Lifting -/

/-- Pushforward of a distribution `μ` along a map `g : α → β`. -/
noncomputable def pushDist {α β : Type} [Fintype α] [DecidableEq β]
    (g : α → β) (μ : α → ℝ) : β → ℝ :=
  fun b => ∑ a : α, if g a = b then μ a else 0

/-- Pushing forward a probability distribution produces a probability distribution. -/
theorem isDist_pushDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) {μ : α → ℝ} (hμ : IsDist μ) : IsDist (pushDist g μ) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => by split_ifs; exact hμ.nonneg a; exact le_rfl, ?_⟩
  unfold pushDist
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hμ.sum_eq_one

/-- Expectation against a pushforward distribution equals expectation of the pullback. -/
theorem sum_pushDist_mul {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (μ : α → ℝ) (F : β → ℝ) :
    ∑ b : β, pushDist g μ b * F b = ∑ a : α, μ a * F (g a) := by
  unfold pushDist
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Alice-side marginal `ν_X(x) = ∑ y, ν(x, y)` of a joint distribution `ν : X × Y → ℝ`. -/
noncomputable def margX {X Y : Type} [Fintype Y] (ν : X × Y → ℝ) : X → ℝ :=
  fun x => ∑ y : Y, ν (x, y)

/-- Bob-side marginal `ν_Y(y) = ∑ x, ν(x, y)` of a joint distribution `ν : X × Y → ℝ`. -/
noncomputable def margY {X Y : Type} [Fintype X] (ν : X × Y → ℝ) : Y → ℝ :=
  fun y => ∑ x : X, ν (x, y)

/-- The Alice-side marginal of a joint distribution is a distribution on `X`. -/
theorem isDist_margX {X Y : Type} [Fintype X] [Fintype Y] {ν : X × Y → ℝ} (hν : IsDist ν) :
    IsDist (margX ν) := by
  refine ⟨fun x => Finset.sum_nonneg fun y _ => hν.nonneg (x, y), ?_⟩
  unfold margX
  rw [← Fintype.sum_prod_type]
  exact hν.sum_eq_one

/-- The Bob-side marginal of a joint distribution is a distribution on `Y`. -/
theorem isDist_margY {X Y : Type} [Fintype X] [Fintype Y] {ν : X × Y → ℝ} (hν : IsDist ν) :
    IsDist (margY ν) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => hν.nonneg (x, y), ?_⟩
  unfold margY
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hν.sum_eq_one

/-- Conditional Bob law given `X = x`: `ν(x, y) / ν_X(x)` (or `0` when `ν_X(x) = 0`). -/
noncomputable def condY {X Y : Type} [Fintype Y] (ν : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  if margX ν x = 0 then 0 else ν (x, y) / margX ν x

/-- Conditional Alice law given `Y = y`: `ν(x, y) / ν_Y(y)` (or `0` when `ν_Y(y) = 0`). -/
noncomputable def condX {X Y : Type} [Fintype X] (ν : X × Y → ℝ) (y : Y) (x : X) : ℝ :=
  if margY ν y = 0 then 0 else ν (x, y) / margY ν y

/-- Exact factorization `margX ν x * condY ν x y = ν (x, y)` for every joint distribution `ν`. -/
theorem margX_mul_condY {X Y : Type} [Fintype X] [Fintype Y] {ν : X × Y → ℝ} (hν : IsDist ν)
    (x : X) (y : Y) : margX ν x * condY ν x y = ν (x, y) := by
  unfold condY
  split_ifs with h0
  · rw [mul_zero]
    have hle : ν (x, y) ≤ margX ν x :=
      Finset.single_le_sum (fun y' _ => hν.nonneg (x, y')) (Finset.mem_univ y)
    linarith [hν.nonneg (x, y)]
  · exact mul_div_cancel₀ _ h0

/-- Exact factorization `margY ν y * condX ν y x = ν (x, y)` for every joint distribution `ν`. -/
theorem margY_mul_condX {X Y : Type} [Fintype X] [Fintype Y] {ν : X × Y → ℝ} (hν : IsDist ν)
    (x : X) (y : Y) : margY ν y * condX ν y x = ν (x, y) := by
  unfold condX
  split_ifs with h0
  · rw [mul_zero]
    have hle : ν (x, y) ≤ margY ν y :=
      Finset.single_le_sum (fun x' _ => hν.nonneg (x', y)) (Finset.mem_univ x)
    linarith [hν.nonneg (x, y)]
  · exact mul_div_cancel₀ _ h0

/-- Nonnegativity of `condY`. -/
theorem condY_nonneg {X Y : Type} [Fintype X] [Fintype Y] {ν : X × Y → ℝ} (hν : IsDist ν)
    (x : X) (y : Y) : 0 ≤ condY ν x y := by
  unfold condY
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hν.nonneg (x, y)) ((isDist_margX hν).nonneg x)

/-- Normalization bound `∑ y, condY ν x y ≤ 1`. -/
theorem sum_condY_le_one {X Y : Type} [Fintype X] [Fintype Y] {ν : X × Y → ℝ} (_hν : IsDist ν)
    (x : X) : ∑ y : Y, condY ν x y ≤ 1 := by
  unfold condY
  split_ifs with h0
  · simp
  · rw [← Finset.sum_div]
    change margX ν x / margX ν x ≤ 1
    rw [div_self h0]

/-- Distributional error of a deterministic protocol `P` on an arbitrary joint distribution `ν`. -/
noncomputable def jointDistErr {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r : Nat} {t : Turn} (ν : X × Y → ℝ)
    (P : AsymDetProto X Y α a b r t) (f : X → Y → α) : ℝ :=
  ∑ xy : X × Y, ν xy * (if P.eval xy.1 xy.2 = f xy.1 xy.2 then 0 else 1)

/-- Swapping players transforms `jointDistErr` under the swapped joint distribution. -/
theorem jointDistErr_swap {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r : Nat} {t : Turn} (ν : X × Y → ℝ) (P : AsymDetProto X Y α a b r t) (f : X → Y → α) :
    jointDistErr (fun yx : Y × X => ν (yx.2, yx.1)) P.swapPlayers (fun y x => f x y) =
      jointDistErr ν P f := by
  unfold jointDistErr
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  simp [AsymDetProto.swapPlayers_eval]

/-- Joint distributional error under a pushforward `(gX, gY)` equals the pullback protocol error. -/
theorem jointDistErr_pushDist {X Y X' Y' α : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq X'] [DecidableEq Y'] [DecidableEq α] {a b r : Nat} {t : Turn}
    (gX : X → X') (gY : Y → Y') (ν : X × Y → ℝ) (P : AsymDetProto X' Y' α a b r t)
    (f' : X' → Y' → α) (f : X → Y → α)
    (hagree : ∀ x y, 0 < ν (x, y) → f' (gX x) (gY y) = f x y) (hν : IsDist ν) :
    jointDistErr (pushDist (fun xy : X × Y => (gX xy.1, gY xy.2)) ν) P f' =
      jointDistErr ν (P.mapInputs gX gY) f := by
  unfold jointDistErr
  rw [sum_pushDist_mul]
  apply Finset.sum_congr rfl; rintro ⟨x, y⟩ _
  rcases (hν.nonneg (x, y)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp only [AsymDetProto.mapInputs_eval, hagree x y hpos]

/-- **Yao's Minimax Averaging (Arbitrary Joint Distributions):**
Any public-coin randomized protocol `P` with worst-case error `≤ p / q` has a deterministic coin
`c : Fin R` with `jointDistErr ν (P.proto c) f ≤ p / q`. -/
theorem randProto_to_det_jointDistErr {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α]
    {a b r R p q : Nat} {t : Turn} (hq : 0 < q) {ν : X × Y → ℝ} (hν : IsDist ν)
    (P : AsymRandProto X Y α a b r t R) {f : X → Y → α} (hP : P.HasErrorLe f p q) :
    ∃ c : Fin R, jointDistErr ν (P.proto c) f ≤ (p : ℝ) / (q : ℝ) := by
  have : Nonempty (Fin R) := ⟨⟨0, P.hR⟩⟩
  have hRpos : (0 : ℝ) < R := by exact_mod_cast P.hR
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have havg : ∑ c : Fin R, unifDist c * jointDistErr ν (P.proto c) f ≤ (p : ℝ) / (q : ℝ) := by
    unfold unifDist jointDistErr
    simp only [Fintype.card_fin]
    rw [← Finset.mul_sum]
    have hswap : ∑ c : Fin R, ∑ xy : X × Y,
        ν xy * (if (P.proto c).eval xy.1 xy.2 = f xy.1 xy.2 then (0 : ℝ) else 1) =
        ∑ xy : X × Y, ν xy * (P.errCount f xy.1 xy.2 : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xy _
      rw [← Finset.mul_sum]; congr 1
      unfold AsymRandProto.errCount
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro c _
      split_ifs <;> simp_all
    rw [hswap, Finset.mul_sum]
    calc
      ∑ xy : X × Y, (1 / (R : ℝ)) * (ν xy * (P.errCount f xy.1 xy.2 : ℝ))
          ≤ ∑ xy : X × Y, ν xy * ((p : ℝ) / (q : ℝ)) := by
            apply Finset.sum_le_sum; intro xy _
            have herr : (P.errCount f xy.1 xy.2 : ℝ) * (q : ℝ) ≤ (p : ℝ) * (R : ℝ) := by
              exact_mod_cast hP xy.1 xy.2
            have hdiv : (1 / (R : ℝ)) * (P.errCount f xy.1 xy.2 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
              rw [one_div_mul_eq_div, div_le_div_iff₀ hRpos hqpos]; exact herr
            calc
              (1 / (R : ℝ)) * (ν xy * (P.errCount f xy.1 xy.2 : ℝ))
                  = ν xy * ((1 / (R : ℝ)) * (P.errCount f xy.1 xy.2 : ℝ)) := by ring
              _ ≤ ν xy * ((p : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hdiv (hν.nonneg xy)
      _ = (p : ℝ) / (q : ℝ) := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
  exact exists_le_of_weighted_sum_le isDist_unifDist havg

/-- Prefix-revealed Alice-lifted joint distribution on
`(Fin k → X) × (Fin k × (Fin k → Option X) × Y)` induced by an arbitrary joint distribution `ν`:
draw `i ∼ Unif(Fin k)`, `x ∼ ν_X^k`, and `y ∼ ν_{Y | X = x i}`, exposing `prefixOf i x` to Bob. -/
noncomputable def liftPrefixAliceDist {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (k : Nat) (ν : X × Y → ℝ) :
    (Fin k → X) × (Fin k × (Fin k → Option X) × Y) → ℝ :=
  fun xipy =>
    if xipy.2.2.1 = prefixOf xipy.2.1 xipy.1 then
      ((1 : ℝ) / k) * prodDist (margX ν) k xipy.1 * condY ν (xipy.1 xipy.2.1) xipy.2.2.2
    else 0

/-- `liftPrefixAliceDist k ν` is a valid probability distribution whenever `0 < k` and `IsDist ν`. -/
theorem isDist_liftPrefixAliceDist {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {k : Nat} (hk : 0 < k) {ν : X × Y → ℝ} (hν : IsDist ν) :
    IsDist (liftPrefixAliceDist k ν) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun xipy => by
    unfold liftPrefixAliceDist
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) ((isDist_prodDist (isDist_margX hν) k).nonneg _))
        (condY_nonneg hν _ _)
    · exact le_rfl, ?_⟩
  unfold liftPrefixAliceDist
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hmid : ∀ (x : Fin k → X) (i : Fin k),
      ∑ pref : Fin k → Option X, ∑ y : Y,
        (if pref = prefixOf i x then
          ((1 : ℝ) / k) * prodDist (margX ν) k x * condY ν (x i) y else 0) =
      ((1 : ℝ) / k) * prodDist (margX ν) k x := by
    intro x i
    rw [Finset.sum_comm]
    have h1 : ∀ y : Y, ∑ pref : Fin k → Option X,
        (if pref = prefixOf i x then
          ((1 : ℝ) / k) * prodDist (margX ν) k x * condY ν (x i) y else 0) =
        ((1 : ℝ) / k) * prodDist (margX ν) k x * condY ν (x i) y := fun y => by
      rw [Finset.sum_ite_eq']; simp
    simp_rw [h1, ← Finset.mul_sum]
    rcases ((isDist_margX hν).nonneg (x i)).eq_or_lt with hm0 | hmp
    · have hp0 : prodDist (margX ν) k x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hm0.symm
      simp [hp0]
    · have hsum1 : ∑ y : Y, condY ν (x i) y = 1 := by
        unfold condY
        simp only [hmp.ne', ↓reduceIte]
        rw [← Finset.sum_div]
        exact div_self hmp.ne'
      rw [hsum1, mul_one]
  simp_rw [hmid]
  rw [Finset.sum_comm]
  have h2 : ∑ x : Fin k → X, ((1 : ℝ) / k) * prodDist (margX ν) k x = (1 : ℝ) / k := by
    rw [← Finset.mul_sum, (isDist_prodDist (isDist_margX hν) k).sum_eq_one, mul_one]
  rw [Finset.sum_congr rfl (fun _ _ => h2)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkpos.ne']

/-- **MNSW Joint-Distribution Prefix-Revealed Round-Elimination Lemma (Alice Speaks First):**
For ANY joint distribution `ν : X × Y → ℝ` and ANY `(r + 1)`-round Alice-first protocol `P` on
`liftPrefixAliceDist k ν`, there exists a deterministic `r`-round Bob-first protocol `Q` with:
`jointDistErr ν Q f ≤ jointDistErr (liftPrefixAliceDist k ν) P (fun x ipy => f (x ipy.1) ipy.2.2)
  + √(a * ln 2 / (2 * k))`. -/
theorem mnsw_round_elimination_joint_prefix_alice
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq α] {a b r k : Nat}
    (hk : 0 < k) {ν : X × Y → ℝ} (hν : IsDist ν)
    (P : AsymDetProto (Fin k → X) (Fin k × (Fin k → Option X) × Y) α a b (r + 1) .alice)
    (f : X → Y → α) :
    ∃ Q : AsymDetProto X Y α a b r .bob,
      jointDistErr ν Q f ≤
        jointDistErr (liftPrefixAliceDist k ν) P (fun x ipy => f (x ipy.1) ipy.2.2) +
          Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  classical
  cases P with
  | aliceSend msg next =>
      let μX := margX ν
      have hX : IsDist μX := isDist_margX hν
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have : Nonempty X := hX.nonempty
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      let q0 (i : Fin k) (p : Fin k → X) : Fin (2 ^ a) → ℝ := condMsgDist μX msg i.val p
      let q1 (i : Fin k) (p : Fin k → X) (x : X) : Fin (2 ^ a) → ℝ :=
        condMsgDist μX msg (i.val + 1) (Function.update p i x)
      let yErr (i : Fin k) (p z : Fin k → X) (m : Fin (2 ^ a)) : ℝ :=
        ∑ y : Y, condY ν (z i) y * (if (next m).eval z (i, prefixOf i p, y) = f (z i) y then 0 else 1)
      have hyErr_bounds : ∀ i p z m, 0 ≤ yErr i p z m ∧ yErr i p z m ≤ 1 := by
        intro i p z m
        constructor
        · apply Finset.sum_nonneg; intro y _
          apply mul_nonneg (condY_nonneg hν _ _); split_ifs <;> norm_num
        · calc
            yErr i p z m ≤ ∑ y : Y, condY ν (z i) y * 1 := by
              apply Finset.sum_le_sum; intro y _
              apply mul_le_mul_of_nonneg_left _ (condY_nonneg hν _ _); split_ifs <;> norm_num
            _ = ∑ y : Y, condY ν (z i) y := by simp
            _ ≤ 1 := sum_condY_le_one hν (z i)
      let validSuf (i : Fin k) (p : Fin k → X) (x : X) (m : Fin (2 ^ a)) : Finset (Fin k → X) :=
        Finset.univ.filter fun suf =>
          msg (splice (i.val + 1) (Function.update p i x) suf) = m
      have hsufEx : ∀ (i : Fin k) (p : Fin k → X) (x : X) (m : Fin (2 ^ a)),
          ∃ sufStar : Fin k → X,
            ∀ suf ∈ validSuf i p x m,
              yErr i p (splice (i.val + 1) (Function.update p i x) sufStar) m ≤
                yErr i p (splice (i.val + 1) (Function.update p i x) suf) m := by
        intro i p x m
        by_cases hne : (validSuf i p x m).Nonempty
        · obtain ⟨s, _, hsmin⟩ := Finset.exists_min_image (validSuf i p x m)
            (fun suf => yErr i p (splice (i.val + 1) (Function.update p i x) suf) m) hne
          exact ⟨s, hsmin⟩
        · exact ⟨p, fun suf hsuf => False.elim (hne ⟨suf, hsuf⟩)⟩
      choose sufStar hsufMin using hsufEx
      let pad (i : Fin k) (p : Fin k → X) (m : Fin (2 ^ a)) (x : X) : Fin k → X :=
        splice (i.val + 1) (Function.update p i x) (sufStar i p x m)
      let eStar (i : Fin k) (p : Fin k → X) (x : X) (m : Fin (2 ^ a)) : ℝ :=
        yErr i p (pad i p m x) m
      let cand (i : Fin k) (p : Fin k → X) (m : Fin (2 ^ a)) : AsymDetProto X Y α a b r .bob :=
        (next m).mapInputs (pad i p m) (fun y => (i, prefixOf i p, y))
      have hcand_err : ∀ i p m,
          jointDistErr ν (cand i p m) f = ∑ x : X, μX x * eStar i p x m := by
        intro i p m
        unfold jointDistErr
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro x _
        dsimp only [eStar, yErr, cand]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        simp only [AsymDetProto.mapInputs_eval, pad, splice_succ_update_self]
        rw [← mul_assoc, margX_mul_condY hν x y]
      have hpt_err : ∀ i p x,
          ∑ m : Fin (2 ^ a), q0 i p m * eStar i p x m ≤
            (∑ suf : Fin k → X, prodDist μX k suf *
              yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                (msg (splice (i.val + 1) (Function.update p i x) suf))) +
            tvDist (q1 i p x) (q0 i p) := by
        intro i p x
        have htv : ∑ m : Fin (2 ^ a), (q0 i p m - q1 i p x m) * eStar i p x m ≤
            tvDist (q0 i p) (q1 i p x) :=
          sum_mul_sub_le_tvDist (isDist_condMsgDist hX msg i.val p)
            (isDist_condMsgDist hX msg (i.val + 1) (Function.update p i x))
            (fun m => eStar i p x m)
            (fun m => (hyErr_bounds i p (pad i p m x) m).1)
            (fun m => (hyErr_bounds i p (pad i p m x) m).2)
        have hq1_le : ∑ m : Fin (2 ^ a), q1 i p x m * eStar i p x m ≤
            ∑ suf : Fin k → X, prodDist μX k suf *
              yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                (msg (splice (i.val + 1) (Function.update p i x) suf)) := by
          have hterm : ∀ m : Fin (2 ^ a), q1 i p x m * eStar i p x m ≤
              ∑ suf : Fin k → X,
                if msg (splice (i.val + 1) (Function.update p i x) suf) = m then
                  prodDist μX k suf *
                    yErr i p (splice (i.val + 1) (Function.update p i x) suf) m
                else 0 := by
            intro m
            dsimp only [q1, condMsgDist]
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum; intro suf _
            split_ifs with hmsg
            · exact mul_le_mul_of_nonneg_left
                (hsufMin i p x m suf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmsg⟩))
                ((isDist_prodDist hX k).nonneg suf)
            · simp
          calc
            ∑ m : Fin (2 ^ a), q1 i p x m * eStar i p x m
                ≤ ∑ m : Fin (2 ^ a), ∑ suf : Fin k → X,
                    if msg (splice (i.val + 1) (Function.update p i x) suf) = m then
                      prodDist μX k suf *
                        yErr i p (splice (i.val + 1) (Function.update p i x) suf) m
                    else 0 := Finset.sum_le_sum (fun m _ => hterm m)
            _ = ∑ suf : Fin k → X, prodDist μX k suf *
                  yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                    (msg (splice (i.val + 1) (Function.update p i x) suf)) := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro suf _
                  rw [Finset.sum_ite_eq]; simp
        have hsub : ∑ m : Fin (2 ^ a), q0 i p m * eStar i p x m -
            ∑ m : Fin (2 ^ a), q1 i p x m * eStar i p x m =
            ∑ m : Fin (2 ^ a), (q0 i p m - q1 i p x m) * eStar i p x m := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        rw [tvDist_comm] at htv
        linarith
      let realTerm : ℝ := ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
        ∑ x : X, μX x * ∑ suf : Fin k → X, prodDist μX k suf *
          yErr i p (splice (i.val + 1) (Function.update p i x) suf)
            (msg (splice (i.val + 1) (Function.update p i x) suf))
      let tvTerm : ℝ := ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
        ∑ x : X, μX x * tvDist (q1 i p x) (q0 i p)
      let candAvg : ℝ := ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
        ∑ m : Fin (2 ^ a), q0 i p m * jointDistErr ν (cand i p m) f
      have hcandAvg_le : candAvg ≤ realTerm + tvTerm := by
        have hcand_rw : candAvg = ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
            ∑ x : X, μX x * ∑ m : Fin (2 ^ a), q0 i p m * eStar i p x m := by
          dsimp only [candAvg]
          congr 1; apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro p _; congr 1
          simp_rw [hcand_err, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro m _; ring
        rw [hcand_rw]
        have hrw : realTerm + tvTerm = ((1 : ℝ) / k) * ∑ i : Fin k, ∑ p : Fin k → X,
            prodDist μX k p * ∑ x : X, μX x *
              ((∑ suf : Fin k → X, prodDist μX k suf *
                yErr i p (splice (i.val + 1) (Function.update p i x) suf)
                  (msg (splice (i.val + 1) (Function.update p i x) suf))) +
                tvDist (q1 i p x) (q0 i p)) := by
          dsimp only [realTerm, tvTerm]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
          rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
          apply Finset.sum_congr rfl; intro x _; ring
        rw [hrw]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro p _
        apply mul_le_mul_of_nonneg_left _ ((isDist_prodDist hX k).nonneg p)
        apply Finset.sum_le_sum; intro x _
        exact mul_le_mul_of_nonneg_left (hpt_err i p x) (hX.nonneg x)
      have hreal_eq : realTerm =
          jointDistErr (liftPrefixAliceDist k ν) (.aliceSend msg next)
            (fun x ipy => f (x ipy.1) ipy.2.2) := by
        have hrhs : jointDistErr (liftPrefixAliceDist k ν) (.aliceSend msg next)
            (fun x ipy => f (x ipy.1) ipy.2.2) =
            ((1 : ℝ) / k) * ∑ i : Fin k, ∑ z : Fin k → X, ∑ y : Y,
              prodDist μX k z * condY ν (z i) y *
                (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1) := by
          unfold jointDistErr liftPrefixAliceDist
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hcollapse : ∀ (z : Fin k → X) (i : Fin k),
              ∑ pref : Fin k → Option X, ∑ y : Y,
                (if pref = prefixOf i z then
                  ((1 : ℝ) / k) * prodDist μX k z * condY ν (z i) y else 0) *
                (if (next (msg z)).eval z (i, pref, y) = f (z i) y then 0 else 1) =
              ((1 : ℝ) / k) * ∑ y : Y, prodDist μX k z * condY ν (z i) y *
                (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1) := by
            intro z i
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            have hite : ∑ pref : Fin k → Option X,
                (if pref = prefixOf i z then
                  ((1 : ℝ) / k) * prodDist μX k z * condY ν (z i) y else 0) *
                (if (next (msg z)).eval z (i, pref, y) = f (z i) y then 0 else 1) =
                ((1 : ℝ) / k) * prodDist μX k z * condY ν (z i) y *
                (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1) := by
              have h1 : ∀ pref : Fin k → Option X,
                  (if pref = prefixOf i z then
                    ((1 : ℝ) / k) * prodDist μX k z * condY ν (z i) y else 0) *
                  (if (next (msg z)).eval z (i, pref, y) = f (z i) y then 0 else 1) =
                  if pref = prefixOf i z then
                    ((1 : ℝ) / k) * prodDist μX k z * condY ν (z i) y *
                    (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1)
                  else 0 := by
                intro pref; split_ifs with hp <;> simp_all
              simp_rw [h1]; rw [Finset.sum_ite_eq']; simp
            rw [hite]; ring
          have htop : ∀ (z : Fin k → X) (i : Fin k),
              ∑ pref : Fin k → Option X, ∑ y : Y,
                (if pref = prefixOf i z then
                  ((1 : ℝ) / k) * prodDist μX k z * condY ν (z i) y else 0) *
                (if (AsymDetProto.aliceSend msg next).eval z (i, pref, y) = f (z i) y then
                  (0 : ℝ) else 1) =
              ((1 : ℝ) / k) * ∑ y : Y, prodDist μX k z * condY ν (z i) y *
                (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1) := by
            intro z i
            rw [← hcollapse z i]
            apply Finset.sum_congr rfl; intro pref _
            apply Finset.sum_congr rfl; intro y _
            congr 1
          rw [Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => htop z i))]
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
        rw [hrhs]
        dsimp only [realTerm]
        congr 1; apply Finset.sum_congr rfl; intro i _
        let errOf (z : Fin k → X) : ℝ :=
          ∑ y : Y, condY ν (z i) y *
            (if (next (msg z)).eval z (i, prefixOf i z, y) = f (z i) y then 0 else 1)
        have hrew : ∀ (p : Fin k → X) (x : X) (suf : Fin k → X),
            yErr i p (splice (i.val + 1) (Function.update p i x) suf)
              (msg (splice (i.val + 1) (Function.update p i x) suf)) =
            errOf (splice (i.val + 1) (Function.update p i x) suf) := by
          intro p x suf; dsimp only [yErr, errOf]; rw [prefixOf_splice_succ_update]
        simp_rw [hrew]
        let F (p' : Fin k → X) : ℝ :=
          ∑ suf : Fin k → X, prodDist μX k suf * errOf (splice (i.val + 1) p' suf)
        have h1 : ∀ p : Fin k → X,
            ∑ x : X, μX x * ∑ suf : Fin k → X, prodDist μX k suf *
              errOf (splice (i.val + 1) (Function.update p i x) suf) =
            ∑ x : X, μX x * F (Function.update p i x) := fun _ => rfl
        simp_rw [h1]
        rw [sum_update_prodDist hX i F]
        dsimp only [F]
        rw [sum_splice_prodDist hX (i.val + 1)]
        apply Finset.sum_congr rfl; intro z _
        dsimp only [errOf]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [← mul_assoc]
      have htv_le : tvTerm ≤ Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        let W : Fin k × (Fin k → X) × X → ℝ :=
          fun ipx => ((1 : ℝ) / k) * prodDist μX k ipx.2.1 * μX ipx.2.2
        let G : Fin k × (Fin k → X) × X → ℝ :=
          fun ipx => tvDist (q1 ipx.1 ipx.2.1 ipx.2.2) (q0 ipx.1 ipx.2.1)
        have hW_nn : ∀ ipx ∈ Finset.univ, 0 ≤ W ipx := fun ipx _ =>
          mul_nonneg (mul_nonneg (by positivity) ((isDist_prodDist hX k).nonneg _)) (hX.nonneg _)
        have hW_sum : ∑ ipx : Fin k × (Fin k → X) × X, W ipx = 1 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, W]
          have hinner : ∑ p : Fin k → X, ∑ x : X,
              ((1 : ℝ) / k) * prodDist μX k p * μX x = (1 : ℝ) / k := by
            have h1 : ∀ p : Fin k → X, ∑ x : X, ((1 : ℝ) / k) * prodDist μX k p * μX x =
                ((1 : ℝ) / k) * prodDist μX k p := fun p => by
              rw [← Finset.mul_sum, hX.sum_eq_one, mul_one]
            simp_rw [h1]
            rw [← Finset.mul_sum, (isDist_prodDist hX k).sum_eq_one, mul_one]
          rw [Finset.sum_congr rfl (fun _ _ => hinner)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
        have htv_eq : tvTerm = ∑ ipx : Fin k × (Fin k → X) × X, W ipx * G ipx := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, W, G]
          dsimp only [tvTerm]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; ring
        have htv_nn : 0 ≤ tvTerm := by
          rw [htv_eq]
          exact Finset.sum_nonneg fun ipx _ =>
            mul_nonneg (hW_nn ipx (Finset.mem_univ _)) (tvDist_nonneg _ _)
        have hsq : tvTerm ^ 2 ≤ (a : ℝ) * Real.log 2 / (2 * (k : ℝ)) := by
          rw [htv_eq]
          calc
            (∑ ipx, W ipx * G ipx) ^ 2
                ≤ ∑ ipx, W ipx * G ipx ^ 2 := weighted_sq_le Finset.univ W G hW_nn hW_sum
            _ ≤ ∑ ipx, W ipx * (klDiv (q1 ipx.1 ipx.2.1 ipx.2.2) (q0 ipx.1 ipx.2.1) / 2) := by
                  apply Finset.sum_le_sum; rintro ⟨i, p, x⟩ _
                  rcases (hX.nonneg x).eq_or_lt with hx0 | hxp
                  · simp [W, ← hx0]
                  · have hpin := pinsker_ineq (isDist_condMsgDist hX msg _ _)
                      (isDist_condMsgDist hX msg _ _)
                      (fun m hm => condMsgDist_pos_of_succ_pos hX msg i p hxp hm)
                    have hle : G (i, p, x) ^ 2 ≤ klDiv (q1 i p x) (q0 i p) / 2 := by
                      dsimp only [G]; linarith
                    exact mul_le_mul_of_nonneg_left hle (hW_nn (i, p, x) (Finset.mem_univ _))
            _ = (1 / (2 * (k : ℝ))) * ∑ i : Fin k, ∑ p : Fin k → X, prodDist μX k p *
                  ∑ x : X, μX x * klDiv (q1 i p x) (q0 i p) := by
                  rw [Fintype.sum_prod_type]
                  simp_rw [Fintype.sum_prod_type, W]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro i _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro p _
                  rw [Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro x _; ring
            _ ≤ (1 / (2 * (k : ℝ))) * Real.log (Fintype.card (Fin (2 ^ a))) :=
                  mul_le_mul_of_nonneg_left (sum_prefix_kl_le_log_card hX msg) (by positivity)
            _ = (a : ℝ) * Real.log 2 / (2 * (k : ℝ)) := by
                  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring
        calc
          tvTerm = Real.sqrt (tvTerm ^ 2) := (Real.sqrt_sq htv_nn).symm
          _ ≤ Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := Real.sqrt_le_sqrt hsq
      let Wc : Fin k × (Fin k → X) × Fin (2 ^ a) → ℝ :=
        fun ipm => ((1 : ℝ) / k) * prodDist μX k ipm.2.1 * q0 ipm.1 ipm.2.1 ipm.2.2
      have hWc_dist : IsDist Wc := by
        refine ⟨fun ipm => mul_nonneg (mul_nonneg (by positivity)
          ((isDist_prodDist hX k).nonneg _)) ((isDist_condMsgDist hX msg _ _).nonneg _), ?_⟩
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Wc]
        have hinner : ∀ i : Fin k, ∑ p : Fin k → X, ∑ m : Fin (2 ^ a),
            ((1 : ℝ) / k) * prodDist μX k p * q0 i p m = (1 : ℝ) / k := by
          intro i
          have h1 : ∀ p : Fin k → X, ∑ m : Fin (2 ^ a),
              ((1 : ℝ) / k) * prodDist μX k p * q0 i p m =
              ((1 : ℝ) / k) * prodDist μX k p := fun p => by
            rw [← Finset.mul_sum, (isDist_condMsgDist hX msg i.val p).sum_eq_one, mul_one]
          simp_rw [h1]
          rw [← Finset.mul_sum, (isDist_prodDist hX k).sum_eq_one, mul_one]
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hkpos.ne']
      have hWc_eq : ∑ ipm : Fin k × (Fin k → X) × Fin (2 ^ a),
          Wc ipm * jointDistErr ν (cand ipm.1 ipm.2.1 ipm.2.2) f = candAvg := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Wc]
        dsimp only [candAvg]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
      have htot : ∑ ipm : Fin k × (Fin k → X) × Fin (2 ^ a),
          Wc ipm * jointDistErr ν (cand ipm.1 ipm.2.1 ipm.2.2) f ≤
          jointDistErr (liftPrefixAliceDist k ν) (.aliceSend msg next)
            (fun x ipy => f (x ipy.1) ipy.2.2) +
            Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        rw [hWc_eq]
        linarith
      obtain ⟨⟨iStar, pStar, mStar⟩, hmin⟩ := exists_le_of_weighted_sum_le hWc_dist htot
      exact ⟨cand iStar pStar mStar, hmin⟩

/-- Bob-lifted block-selection joint distribution on `(Fin k × X) × (Fin k → Y)` induced by an
arbitrary joint distribution `ν`: draw `i ∼ Unif(Fin k)`, `y ∼ ν_Y^k`, and `x ∼ ν_{X | Y = y i}`. -/
noncomputable def liftBlockBobDist {X Y : Type} [Fintype X] [Fintype Y]
    (k : Nat) (ν : X × Y → ℝ) : (Fin k × X) × (Fin k → Y) → ℝ :=
  fun ixy => ((1 : ℝ) / k) * prodDist (margY ν) k ixy.2 * condX ν (ixy.2 ixy.1.1) ixy.1.2

/-- `liftBlockBobDist k ν` is a valid probability distribution whenever `0 < k` and `IsDist ν`. -/
theorem isDist_liftBlockBobDist {X Y : Type} [Fintype X] [Fintype Y]
    {k : Nat} (hk : 0 < k) {ν : X × Y → ℝ} (hν : IsDist ν) :
    IsDist (liftBlockBobDist k ν) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcx_nn : ∀ y x, 0 ≤ condX ν y x := fun y x => by
    unfold condX; split_ifs
    · exact le_rfl
    · exact div_nonneg (hν.nonneg (x, y)) ((isDist_margY hν).nonneg y)
  refine ⟨fun ixy =>
    mul_nonneg (mul_nonneg (by positivity) ((isDist_prodDist (isDist_margY hν) k).nonneg _))
      (hcx_nn _ _), ?_⟩
  unfold liftBlockBobDist
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hmid : ∀ i : Fin k, ∑ y : Fin k → Y, ∑ x : X,
      ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x = (1 : ℝ) / k := by
    intro i
    have h1 : ∀ y : Fin k → Y, ∑ x : X,
        ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x =
        ((1 : ℝ) / k) * prodDist (margY ν) k y := by
      intro y
      rw [← Finset.mul_sum]
      rcases ((isDist_margY hν).nonneg (y i)).eq_or_lt with hm0 | hmp
      · have hp0 : prodDist (margY ν) k y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hm0.symm
        simp [hp0]
      · have hsum1 : ∑ x : X, condX ν (y i) x = 1 := by
          unfold condX; simp only [hmp.ne', ↓reduceIte]
          rw [← Finset.sum_div]; exact div_self hmp.ne'
        rw [hsum1, mul_one]
    simp_rw [h1]
    rw [← Finset.mul_sum, (isDist_prodDist (isDist_margY hν) k).sum_eq_one, mul_one]
  have hsw : ∀ i : Fin k, ∑ x : X, ∑ y : Fin k → Y,
      ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x = (1 : ℝ) / k := fun i => by
    rw [Finset.sum_comm]; exact hmid i
  rw [Finset.sum_congr rfl (fun i _ => hsw i)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkpos.ne']

/-- **MNSW Joint-Distribution Bob-First Block-Selection Round Elimination:**
For ANY joint distribution `ν : X × Y → ℝ` and ANY `(r + 1)`-round Bob-first protocol `P` on
`liftBlockBobDist k ν`, there exists a deterministic `r`-round Alice-first protocol `Q` with:
`jointDistErr ν Q f ≤ jointDistErr (liftBlockBobDist k ν) P (blockSelectB f k)
  + √(b * ln 2 / (2 * k))`. -/
theorem mnsw_round_elimination_joint_block_bob
    {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq α] {a b r k : Nat}
    (hk : 0 < k) {ν : X × Y → ℝ} (hν : IsDist ν)
    (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) (f : X → Y → α) :
    ∃ Q : AsymDetProto X Y α a b r .alice,
      jointDistErr ν Q f ≤
        jointDistErr (liftBlockBobDist k ν) P (blockSelectB f k) +
          Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  let νSwap : Y × X → ℝ := fun yx => ν (yx.2, yx.1)
  have hνSwap : IsDist νSwap := by
    refine ⟨fun yx => hν.nonneg (yx.2, yx.1), ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hν.sum_eq_one
  let Pswap : AsymDetProto (Fin k → Y) (Fin k × X) α b a (r + 1) .alice := P.swapPlayers
  let P' : AsymDetProto (Fin k → Y) (Fin k × (Fin k → Option Y) × X) α b a (r + 1) .alice :=
    Pswap.mapInputs id (fun ipx => (ipx.1, ipx.2.2))
  obtain ⟨Qswap, hQ⟩ :=
    mnsw_round_elimination_joint_prefix_alice hk hνSwap P' (fun y x => f x y)
  let Q : AsymDetProto X Y α a b r .alice := Qswap.swapPlayers
  refine ⟨Q, ?_⟩
  have hL : jointDistErr ν Q f = jointDistErr νSwap Qswap (fun y x => f x y) :=
    jointDistErr_swap νSwap Qswap (fun y x => f x y)
  have hR : jointDistErr (liftPrefixAliceDist k νSwap) P' (fun y ipx => f ipx.2.2 (y ipx.1)) =
      jointDistErr (liftBlockBobDist k ν) P (blockSelectB f k) := by
    have hPev : ∀ (y : Fin k → Y) (i : Fin k) (pref : Fin k → Option Y) (x : X),
        P'.eval y (i, pref, x) = P.eval (i, x) y := by
      intro y i pref x
      calc
        P'.eval y (i, pref, x) = Pswap.eval y (i, x) :=
          AsymDetProto.mapInputs_eval id (fun ipx => (ipx.1, ipx.2.2)) Pswap y (i, pref, x)
        _ = P.eval (i, x) y := AsymDetProto.swapPlayers_eval P (i, x) y
    unfold jointDistErr liftPrefixAliceDist liftBlockBobDist blockSelectB
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hPev]
    have hmarg : margX νSwap = margY ν := rfl
    have hcond : condY νSwap = condX ν := rfl
    rw [hmarg, hcond]
    have hcol : ∀ (y : Fin k → Y) (i : Fin k),
        ∑ pref : Fin k → Option Y, ∑ x : X,
          (if pref = prefixOf i y then
            ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x else 0) *
          (if P.eval (i, x) y = f x (y i) then 0 else 1) =
        ∑ x : X, ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x *
          (if P.eval (i, x) y = f x (y i) then 0 else 1) := by
      intro y i
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      have h1 : ∀ pref : Fin k → Option Y,
          (if pref = prefixOf i y then
            ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x else 0) *
          (if P.eval (i, x) y = f x (y i) then 0 else 1) =
          if pref = prefixOf i y then
            ((1 : ℝ) / k) * prodDist (margY ν) k y * condX ν (y i) x *
            (if P.eval (i, x) y = f x (y i) then 0 else 1) else 0 := by
        intro pref; split_ifs <;> simp
      simp_rw [h1]; rw [Finset.sum_ite_eq']; simp
    simp_rw [hcol]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  rw [hL, ← hR]
  exact hQ

end PNP.MNSW98RoundEliminationCore
