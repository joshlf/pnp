/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Drucker (2015) Statistical Concealing Core

This module formalizes the information-theoretic heart of Andrew Drucker's
*New Limits to Classical and Quantum Instance Compression* (SIAM J. Comput. 44(5), 2015,
doi:10.1137/130927115; preliminary version FOCS 2012): a compression map with few output
values cannot "notice" a single planted coordinate of a long independent input tuple.

All probability is finite and elementary: a distribution on a finite type `α` is a point of
the probability simplex (`IsDist`), and a randomized map is a row-stochastic matrix
(`IsChannel`). Deterministic maps are the Dirac special case (`diracChannel`).

Main contents:
1. **Finite distributions and channels (`Section 1`):** `IsDist`, `push`, `IsChannel`,
   `diracChannel`, product distributions `prodDist D t` on `Fin t → U`, the planted-coordinate
   output law `plantDist R D i u` (law of `R (X[i ← u])` for `X ∼ D^t`) and the uniformly
   planted channel `mixChannel R u` (plant `u` at a uniformly random coordinate).
2. **Distances (`Section 2`):** total variation `tv`, Kullback–Leibler divergence `kl`, Shannon
   entropy `entropy`; the event characterization of `tv` (`sum_sub_le_tv`, `tv_eq_sum_filter`),
   convexity in a uniform mixture (`tv_mix_le`), the Hellinger route `tv_sq_le_kl`
   (`TV² ≤ KL`, a Pinsker-type inequality with constant `1`), and `entropy_le_log_card`.
3. **Independence (`Section 3`):** the coordinate marginal of the joint law of `(X, R X)` at
   coordinate `i` factors as `D u · plantDist R D i u y` (`marg_eq_mul_plantDist`).
4. **Mutual-information budget (`Section 4`):** `sum_info_le_entropy`, i.e.
   `∑ᵢ I(Xᵢ; Y) ≤ H(Y)` for independent coordinates, proved by a single Gibbs-type estimate
   against a product of conditional marginals.
5. **Drucker's Concealing Lemma (`Section 5`):** `drucker_concealing_lemma`:
   `𝔼_{i ∼ Fin t, u ∼ D} TV(R(D^t), R(D^t[i ← u])) ≤ √(log |Y| / t)`, its `|Y| ≤ 2^m` form
   `drucker_concealing_lemma_pow`, the uniformly planted form `drucker_concealing_mix`, the
   deterministic specialization, and a Markov averaging corollary.
-/

set_option autoImplicit false

namespace PNP.DruckerStatisticalConcealingCore

open Finset Real

/-! ## Section 1: Finite Distributions, Channels, and Planted Coordinates -/

section Dist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A finite probability distribution: nonnegative weights summing to `1` (a point of the
probability simplex). -/
def IsDist (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Weights of a distribution are nonnegative. -/
theorem IsDist.nonneg {p : α → ℝ} (h : IsDist p) (a : α) : 0 ≤ p a :=
  h.1 a

/-- Weights of a distribution sum to `1`. -/
theorem IsDist.sum_eq_one {p : α → ℝ} (h : IsDist p) : ∑ a, p a = 1 :=
  h.2

/-- Introduction rule for `IsDist`. -/
theorem IsDist.mk {p : α → ℝ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) : IsDist p :=
  ⟨h0, h1⟩

/-- Each weight of a distribution is at most `1`. -/
theorem IsDist.le_one {p : α → ℝ} (h : IsDist p) (a : α) : p a ≤ 1 := by
  rw [← h.sum_eq_one]
  exact single_le_sum (fun b _ => h.nonneg b) (mem_univ a)

/-- A distribution lives on a nonempty type. -/
theorem IsDist.nonempty {p : α → ℝ} (h : IsDist p) : Nonempty α := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have := h.sum_eq_one
  simp at this

/-- A randomized map (channel) from `α` to `β`: every row `R a` is a distribution on `β`. -/
def IsChannel (R : α → β → ℝ) : Prop :=
  ∀ a, IsDist (R a)

/-- Output law of the channel `R` on input distribution `p`: `push R p b = ∑ₐ p a · R a b`. -/
noncomputable def push (R : α → β → ℝ) (p : α → ℝ) : β → ℝ :=
  fun b => ∑ a, p a * R a b

/-- Pushing a distribution through a channel yields a distribution. -/
theorem IsDist.push {R : α → β → ℝ} {p : α → ℝ} (hR : IsChannel R) (hp : IsDist p) :
    IsDist (push R p) := by
  refine IsDist.mk (fun b => sum_nonneg fun a _ => mul_nonneg (hp.nonneg a) ((hR a).nonneg b)) ?_
  unfold PNP.DruckerStatisticalConcealingCore.push
  rw [sum_comm]
  simp_rw [← mul_sum, (hR _).sum_eq_one, mul_one]
  exact hp.sum_eq_one

/-- The deterministic channel induced by a map `f : α → β` (Dirac rows). -/
noncomputable def diracChannel [DecidableEq β] (f : α → β) : α → β → ℝ :=
  fun a b => if f a = b then 1 else 0

omit [Fintype α] in
/-- Dirac rows are distributions, so every deterministic map is a channel. -/
theorem isChannel_diracChannel [DecidableEq β] (f : α → β) : IsChannel (diracChannel f) := by
  intro a
  refine IsDist.mk (fun b => by unfold diracChannel; split_ifs <;> norm_num) ?_
  unfold diracChannel
  simp

omit [Fintype β] in
/-- The push-forward of `p` under a deterministic map is the usual image law. -/
theorem push_diracChannel [DecidableEq β] (f : α → β) (p : α → ℝ) (b : β) :
    push (diracChannel f) p b = ∑ a ∈ univ.filter (fun a => f a = b), p a := by
  unfold PNP.DruckerStatisticalConcealingCore.push diracChannel
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

end Dist

section Product

variable {U Y : Type*} [Fintype U] [Fintype Y]

/-- The product distribution `D^t` on `t`-tuples `Fin t → U`. -/
noncomputable def prodDist (D : U → ℝ) (t : ℕ) : (Fin t → U) → ℝ :=
  fun x => ∏ i, D (x i)

/-- The product of distributions is a distribution. -/
theorem isDist_prodDist {D : U → ℝ} (hD : IsDist D) (t : ℕ) : IsDist (prodDist D t) := by
  classical
  refine IsDist.mk (fun x => prod_nonneg fun i _ => hD.nonneg (x i)) ?_
  unfold prodDist
  rw [← Fintype.prod_sum (fun (_ : Fin t) (u : U) => D u)]
  simp [hD.sum_eq_one]

/-- Output law of `R` when coordinate `i` of an `X ∼ D^t` tuple is overwritten by `u`:
the law of `R (X[i ← u])`. -/
noncomputable def plantDist {t : ℕ} (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (i : Fin t) (u : U) : Y → ℝ :=
  push (fun x => R (Function.update x i u)) (prodDist D t)

/-- The planted law is a distribution. -/
theorem isDist_plantDist {t : ℕ} {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R)
    (hD : IsDist D) (i : Fin t) (u : U) : IsDist (plantDist R D i u) :=
  IsDist.push (fun _ => hR _) (isDist_prodDist hD t)

/-- The channel that plants `u` at a uniformly random coordinate `I ∼ Fin t` before applying
`R`: `mixChannel R u x y = (1/t) ∑ᵢ R (x[i ← u]) y`. -/
noncomputable def mixChannel {t : ℕ} (R : (Fin t → U) → Y → ℝ) (u : U) : (Fin t → U) → Y → ℝ :=
  fun x y => (∑ i, R (Function.update x i u) y) / t

omit [Fintype U] in
/-- For `t > 0`, the uniformly planted map of a channel is again a channel. -/
theorem isChannel_mixChannel {t : ℕ} (ht : 0 < t) {R : (Fin t → U) → Y → ℝ}
    (hR : IsChannel R) (u : U) : IsChannel (mixChannel R u) := by
  intro x
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  refine IsDist.mk (fun y => div_nonneg (sum_nonneg fun i _ => (hR _).nonneg y) htR.le) ?_
  unfold mixChannel
  rw [← sum_div, sum_comm]
  simp_rw [(hR _).sum_eq_one]
  simp [htR.ne']

omit [Fintype Y] in
/-- Under `D^t`, the uniformly planted output law is the average of the coordinate-planted
laws: `push (mixChannel R u) (D^t) = (1/t) ∑ᵢ plantDist R D i u`. -/
theorem push_mixChannel_prodDist {t : ℕ} (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (u : U)
    (y : Y) :
    push (mixChannel R u) (prodDist D t) y = (∑ i, plantDist R D i u y) / t := by
  unfold PNP.DruckerStatisticalConcealingCore.push mixChannel plantDist
  unfold PNP.DruckerStatisticalConcealingCore.push
  rw [sum_div]
  simp_rw [mul_div_assoc', mul_sum, sum_div]
  rw [sum_comm]

end Product

/-! ## Section 2: Total Variation, KL Divergence, and Entropy -/

section Distances

variable {α : Type*} [Fintype α]

/-- Total variation distance `TV(p, q) = (1/2) ∑ₐ |p a - q a|`. -/
noncomputable def tv (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ a, |p a - q a|

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ₐ p a · log (p a / q a)` (natural logarithm). -/
noncomputable def kl (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Shannon entropy `H(p) = ∑ₐ -p a · log (p a)` (natural logarithm). -/
noncomputable def entropy (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- Total variation is nonnegative. -/
theorem tv_nonneg (p q : α → ℝ) : 0 ≤ tv p q :=
  mul_nonneg (by norm_num) (sum_nonneg fun a _ => abs_nonneg _)

/-- Total variation is symmetric. -/
theorem tv_comm (p q : α → ℝ) : tv p q = tv q p := by
  unfold tv
  simp_rw [abs_sub_comm]

/-- Positive-part form: for distributions, `TV(p, q) = ∑ₐ max (p a - q a) 0`. -/
theorem tv_eq_sum_pos {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q) :
    tv p q = ∑ a, max (p a - q a) 0 := by
  have hz : ∑ a, (p a - q a) = 0 := by
    rw [sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hpt : ∀ a, |p a - q a| = 2 * max (p a - q a) 0 - (p a - q a) := by
    intro a
    rcases le_total 0 (p a - q a) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  unfold tv
  simp_rw [hpt]
  rw [sum_sub_distrib, hz, ← mul_sum]
  ring

/-- Event bound: for distributions and every event `A`, `p(A) - q(A) ≤ TV(p, q)`. -/
theorem sum_sub_le_tv {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q) (A : Finset α) :
    ∑ a ∈ A, (p a - q a) ≤ tv p q := by
  rw [tv_eq_sum_pos hp hq]
  calc ∑ a ∈ A, (p a - q a) ≤ ∑ a ∈ A, max (p a - q a) 0 :=
        sum_le_sum fun a _ => le_max_left _ _
    _ ≤ ∑ a, max (p a - q a) 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun a _ _ => le_max_right _ _

/-- The event bound is attained by the event `{a | q a < p a}`. -/
theorem tv_eq_sum_filter [DecidableEq α] {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q) :
    tv p q = ∑ a ∈ univ.filter (fun a => q a < p a), (p a - q a) := by
  rw [tv_eq_sum_pos hp hq, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- Total variation of distributions is at most `1`. -/
theorem tv_le_one {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q) : tv p q ≤ 1 := by
  rw [tv_eq_sum_pos hp hq]
  calc ∑ a, max (p a - q a) 0 ≤ ∑ a, p a :=
        sum_le_sum fun a _ => max_le (by linarith [hq.nonneg a]) (hp.nonneg a)
    _ = 1 := hp.sum_eq_one

/-- Convexity of total variation in a uniform mixture of `t > 0` distributions:
`TV(p, (1/t) ∑ᵢ rᵢ) ≤ (1/t) ∑ᵢ TV(p, rᵢ)`. -/
theorem tv_mix_le {t : ℕ} (ht : 0 < t) (p : α → ℝ) (r : Fin t → α → ℝ) :
    tv p (fun a => (∑ i, r i a) / t) ≤ (∑ i, tv p (r i)) / t := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have key : ∀ a, |p a - (∑ i, r i a) / t| ≤ (∑ i, |p a - r i a|) / t := by
    intro a
    have h1 : p a - (∑ i, r i a) / t = (∑ i, (p a - r i a)) / t := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h1, abs_div, abs_of_pos htR]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) htR.le
  unfold tv
  rw [← mul_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm, sum_div]
  exact sum_le_sum fun a _ => key a

/-- Pointwise Hellinger estimate behind `TV² ≤ KL`:
`(√p - √q)² - (q - p) ≤ p · log (p / q)` whenever `p > 0 → q > 0`. -/
theorem hellinger_pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p → 0 < q) :
    (√p - √q) ^ 2 - (q - p) ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0
    simp [Real.sq_sqrt hq]
  · have hqpos := hpq hpos
    have hs : 0 < √p := Real.sqrt_pos.mpr hpos
    have hr : 0 < √q := Real.sqrt_pos.mpr hqpos
    have hsq : p / q = (√p / √q) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
    have hlog : Real.log (p / q) = 2 * Real.log (√p / √q) := by
      rw [hsq, Real.log_pow]; norm_num
    have hineq := Real.one_sub_inv_le_log_of_pos (div_pos hs hr)
    rw [inv_div] at hineq
    have hp' : p = √p ^ 2 := (Real.sq_sqrt hp).symm
    have hq' : q = √q ^ 2 := (Real.sq_sqrt hq).symm
    rw [hlog]
    have h2 : p * (1 - √q / √p) = √p ^ 2 - √p * √q := by
      rw [← Real.sq_sqrt hp] at *
      field_simp
      rw [Real.sq_sqrt hp]
    have h3 : (√p - √q) ^ 2 - (q - p) = 2 * (√p ^ 2 - √p * √q) := by
      nth_rewrite 2 [hq']
      nth_rewrite 2 [hp']
      ring
    rw [h3, ← h2]
    nlinarith [hineq]

/-- Squared Hellinger distance is bounded by KL divergence:
`∑ₐ (√p a - √q a)² ≤ KL(p ‖ q)` for distributions with `p ≪ q`. -/
theorem hellinger_le_kl {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q)
    (hpq : ∀ a, 0 < p a → 0 < q a) :
    ∑ a, (√(p a) - √(q a)) ^ 2 ≤ kl p q := by
  have hz : ∑ a, (q a - p a) = 0 := by
    rw [sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  calc ∑ a, (√(p a) - √(q a)) ^ 2 = ∑ a, ((√(p a) - √(q a)) ^ 2 - (q a - p a)) := by
        rw [sum_sub_distrib, hz, sub_zero]
    _ ≤ kl p q := sum_le_sum fun a _ =>
        hellinger_pointwise (hp.nonneg a) (hq.nonneg a) (hpq a)

/-- Total variation squared is bounded by squared Hellinger distance:
`TV(p, q)² ≤ ∑ₐ (√p a - √q a)²` (Cauchy–Schwarz). -/
theorem tv_sq_le_hellinger {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q) :
    tv p q ^ 2 ≤ ∑ a, (√(p a) - √(q a)) ^ 2 := by
  have hfac : ∀ a, |p a - q a| = |√(p a) - √(q a)| * (√(p a) + √(q a)) := by
    intro a
    have : p a - q a = (√(p a) - √(q a)) * (√(p a) + √(q a)) := by
      ring_nf; rw [Real.sq_sqrt (hp.nonneg a), Real.sq_sqrt (hq.nonneg a)]
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun a => |√(p a) - √(q a)|)
    (fun a => √(p a) + √(q a))
  have hsum : ∑ a, (√(p a) + √(q a)) ^ 2 ≤ 4 := by
    calc ∑ a, (√(p a) + √(q a)) ^ 2 ≤ ∑ a, 2 * (p a + q a) := by
          refine sum_le_sum fun a _ => ?_
          have h1 := Real.sq_sqrt (hp.nonneg a)
          have h2 := Real.sq_sqrt (hq.nonneg a)
          nlinarith [sq_nonneg (√(p a) - √(q a))]
      _ = 4 := by rw [← mul_sum, sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]; norm_num
  simp_rw [← hfac, sq_abs] at hcs
  have hH : 0 ≤ ∑ a, (√(p a) - √(q a)) ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  unfold tv
  calc (1 / 2 * ∑ a, |p a - q a|) ^ 2 = (1 / 4) * (∑ a, |p a - q a|) ^ 2 := by ring
    _ ≤ (1 / 4) * ((∑ a, (√(p a) - √(q a)) ^ 2) * 4) := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_left hsum hH)
    _ = ∑ a, (√(p a) - √(q a)) ^ 2 := by ring

/-- **Pinsker-type inequality** (constant `1`): `TV(p, q)² ≤ KL(p ‖ q)` for distributions with
`p ≪ q`. -/
theorem tv_sq_le_kl {p q : α → ℝ} (hp : IsDist p) (hq : IsDist q)
    (hpq : ∀ a, 0 < p a → 0 < q a) : tv p q ^ 2 ≤ kl p q :=
  (tv_sq_le_hellinger hp hq).trans (hellinger_le_kl hp hq hpq)

/-- Entropy of a distribution on `α` is at most `log |α|`. -/
theorem entropy_le_log_card {q : α → ℝ} (hq : IsDist q) :
    entropy q ≤ Real.log (Fintype.card α) := by
  have := hq.nonempty
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ a, Real.negMulLog (q a) - q a * Real.log (Fintype.card α) ≤
      1 / (Fintype.card α) - q a := by
    intro a
    rcases (hq.nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hqN : 0 < q a * Fintype.card α := mul_pos hpos hN
      have hl := Real.one_sub_inv_le_log_of_pos hqN
      rw [Real.log_mul hpos.ne' hN.ne'] at hl
      rw [Real.negMulLog]
      have : q a * (1 - (q a * Fintype.card α)⁻¹) = q a - 1 / (Fintype.card α) := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hpos.le]
  have hs := sum_le_sum fun a (_ : a ∈ univ) => hpt a
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hq.sum_eq_one] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  rw [mul_one_div_cancel hN.ne'] at hs
  unfold entropy
  linarith

/-- Jensen/Cauchy–Schwarz for weighted averages: if `w ≥ 0` and `∑ w = 1`, then
`(∑ wᵢ aᵢ)² ≤ ∑ wᵢ aᵢ²`. -/
theorem weighted_sq_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i) * a i)
  have e1 : ∀ i ∈ s, √(w i) * (√(w i) * a i) = w i * a i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, √(w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (√(w i) * a i) ^ 2 = w i * a i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, hsum, one_mul] at hcs
  exact hcs

end Distances

/-! ## Section 3: Independence of a Planted Coordinate -/

section Independence

variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] {t : ℕ}

/-- Weight of a tuple off coordinate `i`: `W i x = ∏_{j ≠ i} D (x j)`. -/
noncomputable def offWeight (D : U → ℝ) (i : Fin t) (x : Fin t → U) : ℝ :=
  ∏ j ∈ univ.erase i, D (x j)

omit [Fintype U] [DecidableEq U] in
/-- The product weight splits at coordinate `i`: `D^t x = D (x i) · W i x`. -/
theorem prodDist_eq_mul_offWeight (D : U → ℝ) (i : Fin t) (x : Fin t → U) :
    prodDist D t x = D (x i) * offWeight D i x := by
  unfold prodDist offWeight
  exact (mul_prod_erase univ (fun j => D (x j)) (mem_univ i)).symm

omit [Fintype U] [DecidableEq U] in
/-- The off-coordinate weight ignores coordinate `i`. -/
theorem offWeight_update (D : U → ℝ) (i : Fin t) (x : Fin t → U) (v : U) :
    offWeight D i (Function.update x i v) = offWeight D i x := by
  unfold offWeight
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The involution of tuples swapping the values `u` and `v` at coordinate `i`. -/
def swapAt (i : Fin t) (u v : U) (x : Fin t → U) : Fin t → U :=
  Function.update x i (Equiv.swap u v (x i))

omit [Fintype U] in
/-- `swapAt i u v` is an involution. -/
theorem swapAt_involutive (i : Fin t) (u v : U) : Function.Involutive (swapAt i u v) := by
  intro x
  unfold swapAt
  simp

/-- Reindexing a coordinate-restricted sum from value `v` to value `u`:
`∑ₓ [x i = v] F x = ∑ₓ [x i = u] F (x[i ← v])`. -/
theorem sum_ite_coord_eq (i : Fin t) (u v : U) (F : (Fin t → U) → ℝ) :
    ∑ x, (if x i = v then F x else 0) =
      ∑ x, (if x i = u then F (Function.update x i v) else 0) := by
  let σ : Equiv.Perm (Fin t → U) := Function.Involutive.toPerm _ (swapAt_involutive i u v)
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun x _ => ?_
  have hσ : σ x = swapAt i u v x := rfl
  rw [hσ]
  unfold swapAt
  simp only [Function.update_self]
  by_cases hx : x i = u
  · simp [hx]
  · have hne : Equiv.swap u v (x i) ≠ v := by
      intro h
      apply hx
      have := congrArg (Equiv.swap u v) h
      simpa using this
    simp [hx, hne]

/-- Coordinate marginal of the joint law of `(X, R X)` for `X ∼ D^t`:
`marg R D i u y = Pr[Xᵢ = u ∧ R X = y]`. -/
noncomputable def marg (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (i : Fin t) (u : U) (y : Y) : ℝ :=
  ∑ x, if x i = u then prodDist D t x * R x y else 0

omit [Fintype Y] in
/-- Summing a test function against the coordinate marginal is the same as summing it
against the full joint law. -/
theorem sum_marg_mul (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (i : Fin t) (y : Y)
    (G : U → ℝ) :
    ∑ u, marg R D i u y * G u = ∑ x, prodDist D t x * R x y * G (x i) := by
  unfold marg
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp

omit [Fintype Y] in
/-- The coordinate marginal sums (over `u`) to the output law `push R (D^t)`. -/
theorem sum_marg (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (i : Fin t) (y : Y) :
    ∑ u, marg R D i u y = push R (prodDist D t) y := by
  have := sum_marg_mul R D i y (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  rfl

/-- Coordinate marginals are nonnegative. -/
theorem marg_nonneg {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R) (hD : IsDist D)
    (i : Fin t) (u : U) (y : Y) : 0 ≤ marg R D i u y :=
  sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg ((isDist_prodDist hD t).nonneg x) ((hR x).nonneg y)
    · exact le_rfl

/-- A coordinate marginal is bounded by the output law. -/
theorem marg_le_push {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R) (hD : IsDist D)
    (i : Fin t) (u : U) (y : Y) : marg R D i u y ≤ push R (prodDist D t) y := by
  rw [← sum_marg R D i y]
  exact single_le_sum (fun v _ => marg_nonneg hR hD i v y) (mem_univ u)

/-- A joint weight is bounded by its coordinate marginal. -/
theorem joint_le_marg {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R) (hD : IsDist D)
    (i : Fin t) (x : Fin t → U) (y : Y) :
    prodDist D t x * R x y ≤ marg R D i (x i) y := by
  unfold marg
  have h := single_le_sum (f := fun z => if z i = x i then prodDist D t z * R z y else 0)
    (fun z _ => by
      split_ifs
      · exact mul_nonneg ((isDist_prodDist hD t).nonneg z) ((hR z).nonneg y)
      · exact le_rfl) (mem_univ x)
  simpa using h

omit [Fintype Y] in
/-- **Independence of a planted coordinate:** `Pr[Xᵢ = u ∧ R X = y] = D u · Pr[R (X[i ← u]) = y]`
for `X ∼ D^t` with `D` a distribution. -/
theorem marg_eq_mul_plantDist {D : U → ℝ} (hD : IsDist D) (R : (Fin t → U) → Y → ℝ)
    (i : Fin t) (u : U) (y : Y) : marg R D i u y = D u * plantDist R D i u y := by
  -- Both sides reduce to `D u · ∑ₓ [x i = u] W i x · R x y`.
  set S := ∑ x, (if x i = u then offWeight D i x * R x y else 0) with hS
  have hL : marg R D i u y = D u * S := by
    unfold marg
    rw [hS, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [prodDist_eq_mul_offWeight D i x, hx]; ring
    · simp
  have hR : plantDist R D i u y = S := by
    unfold plantDist PNP.DruckerStatisticalConcealingCore.push
    have e1 : ∀ x : Fin t → U, prodDist D t x * R (Function.update x i u) y =
        ∑ v, (if x i = v then D v * offWeight D i x * R (Function.update x i u) y else 0) := by
      intro x
      rw [sum_ite_eq]
      simp [prodDist_eq_mul_offWeight D i x, mul_assoc]
    simp_rw [e1]
    rw [sum_comm]
    have e2 : ∀ v, ∑ x, (if x i = v then D v * offWeight D i x * R (Function.update x i u) y
        else 0) = D v * S := by
      intro v
      rw [sum_ite_coord_eq i u v, hS, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [offWeight_update, Function.update_idem]
        rw [show Function.update x i u = x by rw [← hx]; exact Function.update_eq_self i x]
        ring
      · simp
    simp_rw [e2]
    rw [← sum_mul, hD.sum_eq_one, one_mul]
  rw [hL, hR]

end Independence

/-! ## Section 4: Mutual-Information Budget `∑ᵢ I(Xᵢ; Y) ≤ H(Y)` -/

section InfoBudget

variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] {t : ℕ}

/-- Mutual information `I(Xᵢ; Y)` between coordinate `i` of `X ∼ D^t` and `Y = R X`, written
through the coordinate marginal: `∑_{u,y} m · log (m / (D u · q y))`. -/
noncomputable def coordInfo (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (i : Fin t) : ℝ :=
  ∑ u, ∑ y, marg R D i u y *
    Real.log (marg R D i u y / (D u * push R (prodDist D t) y))

/-- The comparison weight `Q x y = q y · ∏ᵢ (marg i (x i) y / q y)` (product of conditional
coordinate marginals given `Y = y`). -/
noncomputable def condProdWeight (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) (x : Fin t → U) (y : Y) : ℝ :=
  push R (prodDist D t) y * ∏ i, (marg R D i (x i) y / push R (prodDist D t) y)

omit [Fintype Y] in
/-- The comparison weights over `x` sum to `q y`. -/
theorem sum_condProdWeight {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (y : Y) :
    ∑ x, condProdWeight R D x y = push R (prodDist D t) y := by
  classical
  unfold condProdWeight
  rw [← mul_sum, ← Fintype.prod_sum (fun i u => marg R D i u y / push R (prodDist D t) y)]
  simp_rw [← sum_div, sum_marg]
  by_cases hq : push R (prodDist D t) y = 0
  · rw [hq, zero_mul]
  · simp [hq]

/-- The comparison weights are nonnegative. -/
theorem condProdWeight_nonneg {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R)
    (hD : IsDist D) (x : Fin t → U) (y : Y) : 0 ≤ condProdWeight R D x y := by
  have hq := (IsDist.push hR (isDist_prodDist hD t)).nonneg y
  exact mul_nonneg hq (prod_nonneg fun i _ => div_nonneg (marg_nonneg hR hD i _ y) hq)

omit [DecidableEq U] in
/-- A joint weight is bounded by the output law. -/
theorem joint_le_push {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R)
    (hD : IsDist D) (x : Fin t → U) (y : Y) :
    prodDist D t x * R x y ≤ push R (prodDist D t) y := by
  unfold PNP.DruckerStatisticalConcealingCore.push
  exact single_le_sum (f := fun z => prodDist D t z * R z y)
    (fun z _ => mul_nonneg ((isDist_prodDist hD t).nonneg z) ((hR z).nonneg y)) (mem_univ x)

/-- Pointwise Gibbs estimate: `J · (∑ᵢ log (mᵢ / (D(xᵢ) q)) + log q) ≤ Q - J`, where
`J = D^t x · R x y` is the joint weight. -/
theorem joint_bracket_le {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R)
    (hD : IsDist D) (x : Fin t → U) (y : Y) :
    prodDist D t x * R x y *
        (∑ i, Real.log (marg R D i (x i) y / (D (x i) * push R (prodDist D t) y)) +
          Real.log (push R (prodDist D t) y)) ≤
      condProdWeight R D x y - prodDist D t x * R x y := by
  set q := push R (prodDist D t) y with hqdef
  set P := prodDist D t x with hPdef
  have hP0 : 0 ≤ P := (isDist_prodDist hD t).nonneg x
  have hR0 : 0 ≤ R x y := (hR x).nonneg y
  rcases (mul_nonneg hP0 hR0).eq_or_lt with hJ | hJ
  · rw [← hJ, zero_mul, sub_zero]
    exact condProdWeight_nonneg hR hD x y
  · have hPpos : 0 < P := pos_of_mul_pos_left hJ hR0
    have hRpos : 0 < R x y := pos_of_mul_pos_right hJ hP0
    have hDpos : ∀ i, 0 < D (x i) := by
      intro i
      rcases (hD.nonneg (x i)).eq_or_lt with h | h
      · exfalso
        have : P = 0 := prod_eq_zero (mem_univ i) h.symm
        linarith
      · exact h
    have hmpos : ∀ i, 0 < marg R D i (x i) y := fun i =>
      lt_of_lt_of_le hJ (joint_le_marg hR hD i x y)
    have hqpos : 0 < q := lt_of_lt_of_le hJ (joint_le_push hR hD x y)
    have hQpos : 0 < condProdWeight R D x y :=
      mul_pos hqpos (prod_pos fun i _ => div_pos (hmpos i) hqpos)
    have hRle : R x y ≤ 1 := (hR x).le_one y
    have hJle : P * R x y ≤ P := by nlinarith
    have hbr : ∑ i, Real.log (marg R D i (x i) y / (D (x i) * q)) + Real.log q =
        Real.log (condProdWeight R D x y / P) := by
      rw [← Real.log_prod (fun i _ => (div_pos (hmpos i) (mul_pos (hDpos i) hqpos)).ne')]
      rw [← Real.log_mul (prod_pos fun i _ => div_pos (hmpos i)
        (mul_pos (hDpos i) hqpos)).ne' hqpos.ne']
      congr 1
      have e : ∀ i, marg R D i (x i) y / (D (x i) * q) = (marg R D i (x i) y / q) / D (x i) := by
        intro i; rw [div_div, mul_comm q]
      simp_rw [e]
      rw [prod_div_distrib]
      unfold condProdWeight
      rw [← hqdef, hPdef]
      unfold prodDist
      ring
    rw [hbr]
    have hlog : Real.log (condProdWeight R D x y / P) ≤
        Real.log (condProdWeight R D x y / (P * R x y)) :=
      Real.log_le_log (div_pos hQpos hPpos) (div_le_div_of_nonneg_left hQpos.le hJ hJle)
    have hgibbs := Real.log_le_sub_one_of_pos (div_pos hQpos hJ)
    have e2 : P * R x y * (condProdWeight R D x y / (P * R x y) - 1) =
        condProdWeight R D x y - P * R x y := by
      field_simp
    calc P * R x y * Real.log (condProdWeight R D x y / P)
        ≤ P * R x y * Real.log (condProdWeight R D x y / (P * R x y)) :=
          mul_le_mul_of_nonneg_left hlog hJ.le
      _ ≤ P * R x y * (condProdWeight R D x y / (P * R x y) - 1) :=
          mul_le_mul_of_nonneg_left hgibbs hJ.le
      _ = condProdWeight R D x y - P * R x y := e2

/-- Expansion of the summed Gibbs bracket: it equals `∑ᵢ I(Xᵢ; Y) - H(Y)`. -/
theorem sum_joint_bracket_eq (R : (Fin t → U) → Y → ℝ) (D : U → ℝ) :
    ∑ y, ∑ x, prodDist D t x * R x y *
        (∑ i, Real.log (marg R D i (x i) y / (D (x i) * push R (prodDist D t) y)) +
          Real.log (push R (prodDist D t) y)) =
      ∑ i, coordInfo R D i - entropy (push R (prodDist D t)) := by
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  have h2 : ∀ y, ∑ x, prodDist D t x * R x y * Real.log (push R (prodDist D t) y) =
      -Real.negMulLog (push R (prodDist D t) y) := by
    intro y
    rw [← sum_mul]
    rw [Real.negMulLog]
    unfold PNP.DruckerStatisticalConcealingCore.push
    ring
  have h1 : ∀ y, ∑ x, ∑ i, prodDist D t x * R x y *
      Real.log (marg R D i (x i) y / (D (x i) * push R (prodDist D t) y)) =
      ∑ i, ∑ u, marg R D i u y *
        Real.log (marg R D i u y / (D u * push R (prodDist D t) y)) := by
    intro y
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_marg_mul R D i y
      (fun u => Real.log (marg R D i u y / (D u * push R (prodDist D t) y)))]
  simp_rw [h1, h2]
  rw [sum_comm, sum_neg_distrib, ← sub_eq_add_neg]
  unfold coordInfo entropy
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- **Mutual-information budget:** for `X ∼ D^t` with independent coordinates and any channel
`R`, `∑ᵢ I(Xᵢ; R X) ≤ H(R X)`. -/
theorem sum_info_le_entropy {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R)
    (hD : IsDist D) :
    ∑ i, coordInfo R D i ≤ entropy (push R (prodDist D t)) := by
  have h := sum_le_sum fun y (_ : y ∈ univ) =>
    sum_le_sum fun x (_ : x ∈ univ) => joint_bracket_le hR hD x y
  rw [sum_joint_bracket_eq] at h
  have h0 : ∑ y, ∑ x, (condProdWeight R D x y - prodDist D t x * R x y) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rw [sum_sub_distrib, sum_condProdWeight]
    unfold PNP.DruckerStatisticalConcealingCore.push
    ring
  linarith

/-- Coordinate information as an average of KL divergences:
`I(Xᵢ; Y) = 𝔼_{u ∼ D} KL(law of R (X[i ← u]) ‖ law of R X)`. -/
theorem coordInfo_eq_sum_kl {D : U → ℝ} (hD : IsDist D) (R : (Fin t → U) → Y → ℝ)
    (i : Fin t) :
    coordInfo R D i = ∑ u, D u * kl (plantDist R D i u) (push R (prodDist D t)) := by
  unfold coordInfo kl
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [marg_eq_mul_plantDist hD]
  by_cases hu : D u = 0
  · simp [hu]
  · rw [mul_div_mul_left _ _ hu]; ring

end InfoBudget

/-! ## Section 5: Drucker's Concealing Lemma -/

section Concealing

variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] {t : ℕ}

/-- Absolute continuity of each planted law with respect to the output law, for `D u > 0`. -/
theorem plantDist_pos_imp {R : (Fin t → U) → Y → ℝ} {D : U → ℝ} (hR : IsChannel R)
    (hD : IsDist D) (i : Fin t) {u : U} (hu : 0 < D u) (y : Y)
    (hy : 0 < plantDist R D i u y) : 0 < push R (prodDist D t) y := by
  have h1 : 0 < marg R D i u y := by
    rw [marg_eq_mul_plantDist hD]; exact mul_pos hu hy
  exact lt_of_lt_of_le h1 (marg_le_push hR hD i u y)

/-- **Drucker's Information-Theoretic Concealing Lemma** (Drucker 2015, Lemma 3.1 in our
finite-channel form): for every distribution `D` on `U`, every `t > 0`, and every channel
`R : U^t → Δ(Y)`,
`𝔼_{i ∼ Fin t} 𝔼_{u ∼ D} TV(R(D^t), R(D^t[i ← u])) ≤ √(log |Y| / t)`. -/
theorem drucker_concealing_lemma (ht : 0 < t) {R : (Fin t → U) → Y → ℝ} {D : U → ℝ}
    (hR : IsChannel R) (hD : IsDist D) :
    ∑ i, ∑ u, D u / t * tv (push R (prodDist D t)) (plantDist R D i u) ≤
      √(Real.log (Fintype.card Y) / t) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set q := push R (prodDist D t) with hq
  have hqd : IsDist q := IsDist.push hR (isDist_prodDist hD t)
  let w : Fin t × U → ℝ := fun p => D p.2 / t
  let a : Fin t × U → ℝ := fun p => tv q (plantDist R D p.1 p.2)
  have hw : ∀ p ∈ (univ : Finset (Fin t × U)), 0 ≤ w p := fun p _ =>
    div_nonneg (hD.nonneg _) htR.le
  have hwsum : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w]
    simp_rw [← sum_div, hD.sum_eq_one]
    simp [htR.ne']
  have hjensen := weighted_sq_le univ w a hw hwsum
  have hpt : ∀ p : Fin t × U, w p * a p ^ 2 ≤ w p * kl (plantDist R D p.1 p.2) q := by
    intro p
    rcases (hD.nonneg p.2).eq_or_lt with h0 | hpos
    · simp [w, ← h0]
    · refine mul_le_mul_of_nonneg_left ?_ (hw p (mem_univ p))
      simp only [a]
      rw [tv_comm]
      exact tv_sq_le_kl (isDist_plantDist hR hD p.1 p.2) hqd
        (fun y hy => plantDist_pos_imp hR hD p.1 hpos y hy)
  have hkl : ∑ p, w p * kl (plantDist R D p.1 p.2) q = (∑ i, coordInfo R D i) / t := by
    rw [Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [coordInfo_eq_sum_kl hD, sum_div]
    refine sum_congr rfl fun u _ => ?_
    simp only [w]
    ring
  have hbound : (∑ p, w p * a p) ^ 2 ≤ Real.log (Fintype.card Y) / t := by
    calc (∑ p, w p * a p) ^ 2 ≤ ∑ p, w p * a p ^ 2 := hjensen
      _ ≤ ∑ p, w p * kl (plantDist R D p.1 p.2) q := sum_le_sum fun p _ => hpt p
      _ = (∑ i, coordInfo R D i) / t := hkl
      _ ≤ entropy q / t := div_le_div_of_nonneg_right (sum_info_le_entropy hR hD) htR.le
      _ ≤ Real.log (Fintype.card Y) / t :=
          div_le_div_of_nonneg_right (entropy_le_log_card hqd) htR.le
  have hfin : ∑ i, ∑ u, D u / t * tv q (plantDist R D i u) = ∑ p, w p * a p := by
    rw [Fintype.sum_prod_type]
  rw [hfin]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hbound)

/-- `log |Y| ≤ m · log 2` whenever `0 < |Y| ≤ 2^m`. -/
theorem log_card_le_of_le_pow {m : ℕ} (hY : Fintype.card Y ≤ 2 ^ m) (hpos : 0 < Fintype.card Y) :
    Real.log (Fintype.card Y) ≤ m * Real.log 2 := by
  have h1 : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hY
  have h2 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hpos
  calc Real.log (Fintype.card Y) ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log h2 h1
    _ = m * Real.log 2 := by rw [Real.log_pow]

/-- **Concealing Lemma, `m`-bit form:** if the channel has at most `2^m` outputs, then
`𝔼_{i,u} TV(R(D^t), R(D^t[i ← u])) ≤ √(m · log 2 / t)`. -/
theorem drucker_concealing_lemma_pow (ht : 0 < t) {m : ℕ} {R : (Fin t → U) → Y → ℝ}
    {D : U → ℝ} (hR : IsChannel R) (hD : IsDist D) (hY : Fintype.card Y ≤ 2 ^ m) :
    ∑ i, ∑ u, D u / t * tv (push R (prodDist D t)) (plantDist R D i u) ≤
      √(m * Real.log 2 / t) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hpos : 0 < Fintype.card Y := by
    have := (IsDist.push hR (isDist_prodDist hD t)).nonempty
    exact Fintype.card_pos
  refine (drucker_concealing_lemma ht hR hD).trans (Real.sqrt_le_sqrt ?_)
  exact div_le_div_of_nonneg_right (log_card_le_of_le_pow hY hpos) htR.le

/-- **Uniformly planted concealing** (the form used by the minimax argument): with `I ∼ Fin t`
uniform, `𝔼_{u ∼ D} TV(R(D^t), R(D^t[I ← u])) ≤ √(log |Y| / t)`. -/
theorem drucker_concealing_mix (ht : 0 < t) {R : (Fin t → U) → Y → ℝ} {D : U → ℝ}
    (hR : IsChannel R) (hD : IsDist D) :
    ∑ u, D u * tv (push R (prodDist D t)) (push (mixChannel R u) (prodDist D t)) ≤
      √(Real.log (Fintype.card Y) / t) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  refine le_trans ?_ (drucker_concealing_lemma ht hR hD)
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  have hfun : push (mixChannel R u) (prodDist D t) =
      fun y => (∑ i, plantDist R D i u y) / t := funext (push_mixChannel_prodDist R D u)
  rw [hfun]
  have hmix := tv_mix_le ht (push R (prodDist D t)) (fun i => plantDist R D i u)
  calc D u * tv (push R (prodDist D t)) (fun y => (∑ i, plantDist R D i u y) / t)
      ≤ D u * ((∑ i, tv (push R (prodDist D t)) (plantDist R D i u)) / t) :=
        mul_le_mul_of_nonneg_left hmix (hD.nonneg u)
    _ = ∑ i, D u / t * tv (push R (prodDist D t)) (plantDist R D i u) := by
        rw [mul_div_assoc', mul_sum, sum_div]
        refine sum_congr rfl fun i _ => ?_
        ring

/-- **Deterministic special case:** for a map `f : U^t → Y`,
`𝔼_{i,u} TV(f(D^t), f(D^t[i ← u])) ≤ √(log |Y| / t)`. -/
theorem drucker_concealing_deterministic [DecidableEq Y] (ht : 0 < t) (f : (Fin t → U) → Y)
    {D : U → ℝ} (hD : IsDist D) :
    ∑ i, ∑ u, D u / t *
        tv (push (diracChannel f) (prodDist D t)) (plantDist (diracChannel f) D i u) ≤
      √(Real.log (Fintype.card Y) / t) :=
  drucker_concealing_lemma ht (isChannel_diracChannel f) hD

omit [DecidableEq U] in
/-- Markov averaging over a distribution: the `D`-mass of points where a nonnegative quantity
exceeds `c > 0` is at most its `D`-average divided by `c`. -/
theorem markov_mass_le {D : U → ℝ} (hD : IsDist D) (g : U → ℝ) (hg : ∀ u, 0 ≤ g u) {c : ℝ}
    (hc : 0 < c) [DecidablePred fun u => c < g u] :
    ∑ u ∈ univ.filter (fun u => c < g u), D u ≤ (∑ u, D u * g u) / c := by
  rw [le_div_iff₀ hc, sum_mul]
  calc ∑ u ∈ univ.filter (fun u => c < g u), D u * c
      ≤ ∑ u ∈ univ.filter (fun u => c < g u), D u * g u :=
        sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (mem_filter.mp hu).2.le (hD.nonneg u)
    _ ≤ ∑ u, D u * g u :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun u _ _ => mul_nonneg (hD.nonneg u) (hg u)

/-- **Concealing for most planted points (Markov form):** the `D`-mass of points `u` whose
uniformly planted output law is more than `c` away from `R(D^t)` is at most
`√(log |Y| / t) / c`. -/
theorem drucker_concealing_most (ht : 0 < t) {R : (Fin t → U) → Y → ℝ} {D : U → ℝ}
    (hR : IsChannel R) (hD : IsDist D) {c : ℝ} (hc : 0 < c)
    [DecidablePred fun u =>
      c < tv (push R (prodDist D t)) (push (mixChannel R u) (prodDist D t))] :
    ∑ u ∈ univ.filter
        (fun u => c < tv (push R (prodDist D t)) (push (mixChannel R u) (prodDist D t))), D u ≤
      √(Real.log (Fintype.card Y) / t) / c :=
  (markov_mass_le hD _ (fun _ => tv_nonneg _ _) hc).trans
    (div_le_div_of_nonneg_right (drucker_concealing_mix ht hR hD) hc.le)

end Concealing

end PNP.DruckerStatisticalConcealingCore
