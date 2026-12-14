/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Communication Complexity & Online Set Intersection (`AWY18`, Sections 2 & 4)

Formalizes the online communication model and the tight `Theta(k log log k)` communication
complexity bounds for Online Set Intersection (`OSI`) from Josh Alman, Joshua R. Wang, and
Huacheng Yu, *"Cell-Probe Lower Bounds from Online Communication Complexity"* (*STOC 2018*,
pp. 1003-1012, `https://doi.org/10.1145/3188745.3188862`; ECCC TR17-066,
`https://eccc.weizmann.ac.il/report/2017/066/`; `https://arxiv.org/abs/1704.06185`):

1. **Elementary Combinatorial, Log-Exp, AM-GM, & Finite Probability Helpers (`Section 1`):**
   - Tight rational bounds `2 / 3 < Real.log 2 < 3 / 4` derived from `Real.exp_bound` without
     pulling `MeasureTheory`, `x <= (2 : Real) ^ x` for `x >= 0`, `choose (a * b) b <= (3 * a) ^ b`,
     finite AM-GM via `Real.add_one_le_exp`, and uniform finite Markov bounds.
2. **Classical Two-Party, 2-Phase, & Online Communication Models (`Section 2`):**
   - Explicit deterministic protocol trees (`TwoPartyTree`, `OnePlusTwoPhaseProto`, and
     `OnlineProtoTree`) and public-coin randomized families (`RandTwoPartyProto`,
     `RandOnePlusTwoPhaseProto`, `RandOnlineProto`) with exact transcript lengths and Bob-simulation
     (`simulateBob`).
3. **Online Set Intersection Protocol & Symmetric Reduction (`Section 3`):**
   - Public-coin zero-error `OSI` protocol (`osiUpperProto`, `Lemma 4.2`) achieving expected cost
     `O(k log log k + |X cap Y| log n)` via two-level uniform hashing and zero-error equality.
   - Bidirectional equivalence (`Lemma 4.3`) between `k`-stage symmetric online communication and
     2-phase single-round protocols.
4. **Two-Phase Index Lower Bound & `OSI` `Omega(k log log k)` Lower Bound (`Section 4`):**
   - Column-monochromatic rectangle bound (`index_col_mono_rect_card_le`) via AM-GM.
   - Repaired `Lemma 4.4` (`TR17-066 Lemma 2.3`) enforcing `c0` (not `c0 * k`), `"at most 6/C"`,
     `12/13` (not `13/12`, with an explicit `k = 100, c0 = 1` refutation witness), and `cA = 0` /
     `c0 = 0` guards, valid for `k >= 2 ^ 35`.
   - Unconditional `Omega(k log log k)` public-coin zero-error lower bound for `OSI` (`Theorem 4.1`,
     `TR17-066 Theorem 2.1`).
-/

set_option autoImplicit false

namespace PNP.AWY18OnlineCommProtocolCore

open scoped BigOperators
open Finset

/-! ## Section 1: Elementary Combinatorial, Real, & Finite Probability Helpers -/

section ElemHelpers

/-- Tight lower and upper bounds on `Real.log 2`: `2 / 3 < Real.log 2 < 3 / 4`. -/
theorem log_two_bounds : (2 / 3 : ℝ) < Real.log 2 ∧ Real.log 2 < (3 / 4 : ℝ) := by
  have h1 := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (n := 4) (by norm_num)
  rw [show ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ) = (8 / 3 : ℝ) by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num,
      show |(1 : ℝ)| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = (5 / 96 : ℝ) by
        simp [Nat.factorial]; norm_num] at h1
  have hexp1_le : Real.exp 1 ≤ (87 / 32 : ℝ) := by have := (abs_sub_le_iff.mp h1).1; linarith
  have hexp2_lt : Real.exp 2 < (8 : ℝ) := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [(Real.exp_pos 1).le]
  have hlog_lb : (2 / 3 : ℝ) < Real.log 2 := by
    have hlt := Real.log_lt_log (Real.exp_pos 2) hexp2_lt
    rw [Real.log_exp, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at hlt; norm_num at hlt; linarith
  have h3 := Real.exp_bound (by norm_num : |(3 / 4 : ℝ)| ≤ 1) (n := 4) (by norm_num)
  rw [show ∑ m ∈ Finset.range 4, (3 / 4 : ℝ) ^ m / (m.factorial : ℝ) = (269 / 128 : ℝ) by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num,
      show |(3 / 4 : ℝ)| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = (135 / 8192 : ℝ) by
        norm_num [Nat.factorial]] at h3
  have hexp3_gt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by have := (abs_sub_le_iff.mp h3).2; linarith
  have hlog_ub : Real.log 2 < (3 / 4 : ℝ) := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hexp3_gt; rwa [Real.log_exp] at hlt
  exact ⟨hlog_lb, hlog_ub⟩

/-- For all `x >= 0`, `x <= (2 : Real) ^ x`. -/
theorem real_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ x := by
  have hlog : (2 / 3 : ℝ) < Real.log 2 := log_two_bounds.1
  have hrw : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hhalf : (2 : ℝ) ^ x = Real.exp ((x / 2) * Real.log 2) * Real.exp ((x / 2) * Real.log 2) := by
    rw [hrw, ← Real.exp_add]; congr 1; ring
  have hlin : 1 + x / 3 ≤ Real.exp ((x / 2) * Real.log 2) := by
    have hadd := Real.add_one_le_exp ((x / 2) * Real.log 2)
    have hmul : x / 3 ≤ (x / 2) * Real.log 2 := by nlinarith
    linarith
  have hnonneg : 0 ≤ 1 + x / 3 := by linarith
  have hsq : (1 + x / 3) * (1 + x / 3) ≤ (2 : ℝ) ^ x := by
    rw [hhalf]; exact mul_le_mul hlin hlin hnonneg (Real.exp_pos _).le
  have hquad : x ≤ (1 + x / 3) * (1 + x / 3) := by
    have : (1 + x / 3) * (1 + x / 3) - x = (x / 3 - 1 / 2) ^ 2 + 3 / 4 := by ring
    nlinarith [sq_nonneg (x / 3 - 1 / 2)]
  exact le_trans hquad hsq

/-- Consequently, for all `x >= 0`, `x <= 2 * (2 : Real) ^ (x / 2)`. -/
theorem real_le_two_mul_two_rpow_half {x : ℝ} (hx : 0 ≤ x) : x ≤ 2 * (2 : ℝ) ^ (x / 2) := by
  have h := real_le_two_rpow (x := x / 2) (by linarith); linarith

private theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by have := Real.add_one_le_exp (-1 / 6 : ℝ); linarith
  have hp : Real.exp (1 / 6) ≤ (6 / 5 : ℝ) := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hp 6; rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith

/-- Key factorial bound `(b + 1) ^ b <= 3 * b ^ b` for all `b : Nat`. -/
theorem succ_pow_le_three_mul_pow : ∀ b : ℕ, (b + 1) ^ b ≤ 3 * b ^ b
  | 0 => by simp
  | m + 1 => by
    set b := m + 1
    have hb : (0 : ℝ) < b := by positivity
    have h1 : ((b + 1 : ℕ) : ℝ) / (b : ℝ) ≤ Real.exp (1 / (b : ℝ)) := by
      rw [show ((b + 1 : ℕ) : ℝ) / (b : ℝ) = 1 / (b : ℝ) + 1 by push_cast; field_simp; ring]
      exact Real.add_one_le_exp _
    have hp := pow_le_pow_left₀ (by positivity) h1 b
    rw [div_pow, ← Real.exp_nat_mul, mul_one_div_cancel hb.ne', div_le_iff₀ (by positivity)] at hp
    have hfin : ((b + 1 : ℕ) : ℝ) ^ b ≤ 3 * (b : ℝ) ^ b :=
      le_trans hp (mul_le_mul_of_nonneg_right exp_one_lt_three.le (by positivity))
    exact_mod_cast hfin

/-- For all `b : Nat`, `b ^ b <= 3 ^ b * b !`. -/
theorem pow_le_three_pow_mul_factorial : ∀ b : ℕ, b ^ b ≤ 3 ^ b * Nat.factorial b
  | 0 => by simp
  | b + 1 => by
    have ih := pow_le_three_pow_mul_factorial b; have hsucc := succ_pow_le_three_mul_pow b
    calc (b + 1) ^ (b + 1)
        = (b + 1) * (b + 1) ^ b := by rw [pow_succ, mul_comm]
      _ ≤ (b + 1) * (3 * b ^ b) := Nat.mul_le_mul_left _ hsucc
      _ ≤ (b + 1) * (3 * (3 ^ b * Nat.factorial b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (b + 1) * Nat.factorial (b + 1) := by rw [pow_succ, Nat.factorial_succ]; ring

/-- Elementary binomial upper bound `Nat.choose (a * b) b <= (3 * a) ^ b`. -/
theorem choose_mul_le_three_mul_pow (a b : ℕ) : Nat.choose (a * b) b ≤ (3 * a) ^ b := by
  have hfac_pos : 0 < Nat.factorial b := Nat.factorial_pos b
  have h1 : Nat.choose (a * b) b * Nat.factorial b ≤ (a * b) ^ b := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow (a * b) b
  have h2 : (a * b) ^ b ≤ (3 * a) ^ b * Nat.factorial b := by
    calc (a * b) ^ b = a ^ b * b ^ b := mul_pow a b b
      _ ≤ a ^ b * (3 ^ b * Nat.factorial b) := Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial b)
      _ = (3 * a) ^ b * Nat.factorial b := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) hfac_pos

/-- Finite AM-GM inequality proved directly via `Real.add_one_le_exp`. -/
theorem prod_le_avg_pow {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i : Fin k, f i) ≤ ((∑ i : Fin k, f i) / (k : ℝ)) ^ k := by
  set S := ∑ i : Fin k, f i; have hkpos : (0 : ℝ) < k := by positivity
  by_cases hS : S = 0
  · have hzero : ∀ i : Fin k, f i = 0 := fun i => by
      have := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i); linarith [hf i]
    have hp : ∏ i : Fin k, f i = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (hzero ⟨0, hk⟩)
    rw [hp, hS, zero_div, zero_pow (Nat.ne_of_gt hk)]
  · have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hf i) (Ne.symm hS)
    set A := S / (k : ℝ); have hApos : 0 < A := div_pos hSpos hkpos
    have hprod_le : ∏ i : Fin k, (f i / A) ≤ ∏ i : Fin k, Real.exp (f i / A - 1) := by
      have hind : ∀ s : Finset (Fin k), ∏ i ∈ s, (f i / A) ≤ ∏ i ∈ s, Real.exp (f i / A - 1) := fun s =>
        Finset.induction_on s (by simp) fun a s ha ih => by
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (f a / A - 1)]) ih
            (Finset.prod_nonneg fun i _ => div_nonneg (hf i) hApos.le) (Real.exp_pos _).le
      exact hind Finset.univ
    have hsum_zero : ∑ i : Fin k, (f i / A - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have : S / A = (k : ℝ) := by dsimp only [A]; field_simp
      linarith
    rw [← Real.exp_sum, hsum_zero, Real.exp_zero, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      div_le_one (pow_pos hApos k)] at hprod_le
    exact hprod_le

/-- Uniform expectation of `f` over a nonempty finite type `Omega`. -/
noncomputable def unifExpect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x : Ω, f x) / (Fintype.card Ω : ℝ)

/-- Uniform probability of a decidable predicate `P` over a nonempty finite type `Omega`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Uniform probability is nonnegative and at most `1`. -/
theorem unifProb_bounds {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) [DecidablePred P] :
    0 ≤ unifProb P ∧ unifProb P ≤ 1 := by
  unfold unifProb
  have hcard : (0 : ℝ) < Fintype.card Ω := by positivity
  refine ⟨by positivity, (div_le_one hcard).mpr ?_⟩
  exact_mod_cast (Finset.card_filter_le Finset.univ P)

/-- Uniform Markov inequality: `t * unifProb (fun x => t <= f x) <= unifExpect f` for `f >= 0`. -/
theorem unifMarkov_mul_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (_ht : 0 ≤ t) :
    t * unifProb (fun x => t ≤ f x) ≤ unifExpect f := by
  unfold unifProb unifExpect
  have hcard : (0 : ℝ) < Fintype.card Ω := by positivity
  have hsum :
      t * ((Finset.univ.filter fun x => t ≤ f x).card : ℝ) ≤ ∑ x : Ω, f x := by
    calc t * ((Finset.univ.filter fun x => t ≤ f x).card : ℝ)
        = ∑ _x ∈ Finset.univ.filter (fun x => t ≤ f x), t := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => t ≤ f x), f x :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : Ω, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => hf x
  calc t * (((Finset.univ.filter fun x => t ≤ f x).card : ℝ) / (Fintype.card Ω : ℝ))
      = (t * ((Finset.univ.filter fun x => t ≤ f x).card : ℝ)) / (Fintype.card Ω : ℝ) := by ring
    _ ≤ (∑ x : Ω, f x) / (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hsum hcard.le

/-- Strict-threshold uniform Markov inequality: `unifProb (t < f) <= unifExpect f / t`. -/
theorem unifMarkov_lt_div {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    unifProb (fun x => t < f x) ≤ unifExpect f / t := by
  have hmono : unifProb (fun x => t < f x) ≤ unifProb (fun x => t ≤ f x) := by
    unfold unifProb
    have hcard : (0 : ℝ) < Fintype.card Ω := by positivity
    refine div_le_div_of_nonneg_right ?_ hcard.le
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact le_of_lt hx
  have hm := unifMarkov_mul_le f hf ht.le
  have hle : unifProb (fun x => t ≤ f x) ≤ unifExpect f / t := (le_div_iff₀ ht).mpr (by linarith)
  exact le_trans hmono hle

/-- Linearity of `unifExpect` over finite sums. -/
theorem unifExpect_sum {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset ι)
    (f : ι → Ω → ℝ) :
    unifExpect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, unifExpect (f i) := by
  unfold unifExpect; rw [Finset.sum_comm, Finset.sum_div]

/-- Uniform expectation over a product type factors into iterated sums. -/
theorem unifExpect_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (f : Ω₁ → Ω₂ → ℝ) :
    unifExpect (fun p : Ω₁ × Ω₂ => f p.1 p.2) = unifExpect (fun x : Ω₁ => unifExpect (fun y : Ω₂ => f x y)) := by
  unfold unifExpect; rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]; rw [← Finset.sum_div]
  ring

/-- Uniform expectation of a constant function equals that constant. -/
theorem unifExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    unifExpect (fun _ : Ω => c) = c := by
  unfold unifExpect; have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

/-- Linearity of uniform expectation under pointwise addition. -/
theorem unifExpect_add {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) :
    unifExpect (fun x => f x + g x) = unifExpect f + unifExpect g := by
  unfold unifExpect; rw [Finset.sum_add_distrib, add_div]

/-- Monotonicity of uniform expectation under pointwise inequality. -/
theorem unifExpect_le_of_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : unifExpect f ≤ unifExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Homogeneity of uniform expectation under scalar multiplication. -/
theorem unifExpect_const_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) (f : Ω → ℝ) :
    unifExpect (fun x => c * f x) = c * unifExpect f := by
  unfold unifExpect; rw [← Finset.mul_sum, mul_div_assoc']

/-- Uniform expectation of a constant indicator equals `c * unifProb P`. -/
theorem unifExpect_ite_prob {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    [DecidablePred P] (c : ℝ) :
    unifExpect (fun x => if P x then c else 0) = c * unifProb P := by
  unfold unifExpect unifProb
  have hsum : (∑ x : Ω, if P x then c else 0) = c * ((Finset.univ.filter P).card : ℝ) := by
    rw [← Finset.sum_filter (p := P) (f := fun _ => c)]; simp [mul_comm]
  rw [hsum, mul_div_assoc']

/-- Counting bitstrings `List Bool` of exact length `L`: at most `2 ^ L`. -/
theorem card_list_bool_length_eq (L : ℕ) (S : Finset (List Bool))
    (hS : ∀ m ∈ S, m.length = L) : S.card ≤ 2 ^ L := by
  have hinj : Set.InjOn (fun m : List Bool => fun i : Fin L => m[i.1]?.getD false) (S : Set (List Bool)) := by
    intro m₁ hm₁ m₂ hm₂ heq; have hl₁ : m₁.length = L := hS m₁ hm₁; have hl₂ : m₂.length = L := hS m₂ hm₂
    refine List.ext_getElem (by rw [hl₁, hl₂]) fun i hi₁ hi₂ => ?_
    have hiL : i < L := by omega
    have hfun := congrFun heq ⟨i, hiL⟩
    simpa [hi₁, hi₂] using hfun
  have hcard : S.card ≤ Fintype.card (Fin L → Bool) := by
    have h1 := Finset.card_le_card_of_injOn
      (fun m : List Bool => fun i : Fin L => m[i.1]?.getD false)
      (fun m _ => Finset.mem_univ _) hinj
    simpa using h1
  simpa using hcard

/-- Counting bitstrings `List Bool` of length at most `L`: strictly fewer than `2 ^ (L + 1)`. -/
theorem card_list_bool_length_le (L : ℕ) (S : Finset (List Bool))
    (hS : ∀ m ∈ S, m.length ≤ L) : S.card ≤ 2 ^ (L + 1) := by
  have hsub : S ⊆ (Finset.range (L + 1)).biUnion (fun l => S.filter (fun m => m.length = l)) := by
    intro m hm
    exact Finset.mem_biUnion.mpr ⟨m.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (hS m hm)),
      Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  have h1 : S.card ≤ ∑ l ∈ Finset.range (L + 1), (S.filter (fun m => m.length = l)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : ∑ l ∈ Finset.range (L + 1), (S.filter (fun m => m.length = l)).card ≤
      ∑ l ∈ Finset.range (L + 1), 2 ^ l := by
    refine Finset.sum_le_sum fun l _ => ?_
    exact card_list_bool_length_eq l _ (fun m hm => (Finset.mem_filter.mp hm).2)
  have h3 : ∑ l ∈ Finset.range (L + 1), 2 ^ l < 2 ^ (L + 1) := by
    clear S hS hsub h1 h2
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, pow_succ]; omega
  omega

end ElemHelpers

/-! ## Section 2: Two-Party, Two-Phase, & Online Communication Models -/

section CommModels

/-- Deterministic classical two-party protocol tree with Alice view `AView`, Bob view `BView`,
and Bob output `Out`. Every internal node uniquely determines which party sends the next bit. -/
inductive TwoPartyTree (AView BView Out : Type) : Type where
  | leaf (out : BView → Out) : TwoPartyTree AView BView Out
  | alice (msg : AView → Bool) (onFalse onTrue : TwoPartyTree AView BView Out) : TwoPartyTree AView BView Out
  | bob (msg : BView → Bool) (onFalse onTrue : TwoPartyTree AView BView Out) : TwoPartyTree AView BView Out

/-- Output computed by a deterministic `TwoPartyTree` on views `(a, b)`. -/
def TwoPartyTree.eval {AView BView Out : Type} :
    TwoPartyTree AView BView Out → AView → BView → Out
  | .leaf out, _, b => out b
  | .alice msg l r, a, b => if msg a then r.eval a b else l.eval a b
  | .bob msg l r, a, b => if msg b then r.eval a b else l.eval a b

/-- Number of bits sent by Alice along execution `(a, b)` in a `TwoPartyTree`. -/
def TwoPartyTree.aliceBits {AView BView Out : Type} :
    TwoPartyTree AView BView Out → AView → BView → ℕ
  | .leaf _, _, _ => 0
  | .alice msg l r, a, b => 1 + if msg a then r.aliceBits a b else l.aliceBits a b
  | .bob msg l r, a, b => if msg b then r.aliceBits a b else l.aliceBits a b

/-- Number of bits sent by Bob along execution `(a, b)` in a `TwoPartyTree`. -/
def TwoPartyTree.bobBits {AView BView Out : Type} :
    TwoPartyTree AView BView Out → AView → BView → ℕ
  | .leaf _, _, _ => 0
  | .alice msg l r, a, b => if msg a then r.bobBits a b else l.bobBits a b
  | .bob msg l r, a, b => 1 + if msg b then r.bobBits a b else l.bobBits a b

/-- Total communication cost `aliceBits + bobBits` on `(a, b)`. -/
def TwoPartyTree.totalBits {AView BView Out : Type} (tr : TwoPartyTree AView BView Out)
    (a : AView) (b : BView) : ℕ :=
  tr.aliceBits a b + tr.bobBits a b

/-- All bitstrings of exact length `n` in MSB-first order. -/
def allBoolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolWords n).map (false :: ·) ++ (allBoolWords n).map (true :: ·)

/-- Length of `allBoolWords n` is `2 ^ n`. -/
theorem allBoolWords_length : ∀ n : ℕ, (allBoolWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBoolWords, List.length_append, List.length_map, allBoolWords_length n, pow_succ, mul_two]

/-- Every string in `allBoolWords n` has length `n`. -/
theorem allBoolWords_mem_length :
    ∀ (n : ℕ) {s : List Bool}, s ∈ allBoolWords n → s.length = n
  | 0, s, hs => by simp [allBoolWords] at hs; simp [hs]
  | n + 1, s, hs => by
    simp only [allBoolWords, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      simp [allBoolWords_mem_length n ht]

/-- Pad or truncate `l` with `false` to exact length `n`. -/
def padBoolList (n : ℕ) (l : List Bool) : List Bool := (l ++ List.replicate n false).take n

/-- `padBoolList n l` always has length `n`. -/
theorem padBoolList_length (n : ℕ) (l : List Bool) : (padBoolList n l).length = n := by
  unfold padBoolList; rw [List.length_take, List.length_append, List.length_replicate]; omega

/-- When `l.length <= n`, `padBoolList n l` equals `l ++ replicate (n - l.length) false`. -/
theorem padBoolList_eq_append {n : ℕ} {l : List Bool} (hl : l.length ≤ n) :
    padBoolList n l = l ++ List.replicate (n - l.length) false := by
  unfold padBoolList
  have htake : (l ++ List.replicate n false).take n =
      l ++ (List.replicate n false).take (n - l.length) := by
    rw [List.take_append]; simp [List.take_of_length_le hl]
  rw [htake, List.take_replicate, Nat.min_eq_left (Nat.sub_le n l.length)]

/-- MSB-first integer value of a Boolean list. -/
def msbBitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 2 ^ rest.length else 0) + msbBitsToNat rest

/-- For `s` of length `n`, `msbBitsToNat s < 2 ^ n`. -/
theorem msbBitsToNat_lt : ∀ {s : List Bool} {n : ℕ}, s.length = n → msbBitsToNat s < 2 ^ n
  | [], 0, _ => by simp [msbBitsToNat]
  | [], n + 1, h => by simp at h
  | b :: rest, 0, h => by simp at h
  | b :: rest, n + 1, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h; have ih := msbBitsToNat_lt h
    simp only [msbBitsToNat, h, pow_succ, mul_comm _ 2]
    cases b <;> simp <;> omega

/-- Indexing into `allBoolWords n` at `msbBitsToNat s` recovers `s`. -/
theorem allBoolWords_get_msbBitsToNat :
    ∀ {n : ℕ} {s : List Bool} (hs : s.length = n),
      (allBoolWords n)[msbBitsToNat s]'(by rw [allBoolWords_length]; exact msbBitsToNat_lt hs) = s
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, b :: rest, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h; have ih := allBoolWords_get_msbBitsToNat h
    have hlt := msbBitsToNat_lt h; simp only [allBoolWords, msbBitsToNat, h]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [List.getElem_append_left (by simp [allBoolWords_length, hlt]), List.getElem_map, ih]
    · simp only [↓reduceIte]
      have hlen : ((allBoolWords n).map (false :: ·)).length = 2 ^ n := by simp [allBoolWords_length]
      have hge : 2 ^ n ≤ 2 ^ n + msbBitsToNat rest := by omega
      rw [List.getElem_append_right (by rw [hlen]; exact hge), List.getElem_map]
      simp only [hlen, Nat.add_sub_cancel_left]; rw [ih]

/-- Alice's simulated responses on `tr` given `x`, Bob guess string `s`, and budget `LA`. -/
def aliceSimForBob {X_t Y_t Out : Type} :
    TwoPartyTree X_t Y_t Out → X_t → List Bool → ℕ → List Bool
  | .leaf _, _, _, _ => []
  | .alice _ _ _, _, _, 0 => []
  | .alice msg l r, x, s, n + 1 =>
      if msg x then true :: aliceSimForBob r x s n
      else false :: aliceSimForBob l x s n
  | .bob _ _ _, _, [], _ => []
  | .bob _ l r, x, b :: rest, n =>
      if b then aliceSimForBob r x rest n else aliceSimForBob l x rest n

/-- Alice's concatenated simulation table across all `2 ^ LB` Bob transcripts, each padded to
`LA` bits (`total length = LA * 2 ^ LB`, using `LA` bits per `s`, NOT `LA * k`). -/
def aliceSimTable {X_t Y_t Out : Type} (tr : TwoPartyTree X_t Y_t Out) (x : X_t)
    (LA LB : ℕ) : List Bool :=
  ((allBoolWords LB).map fun s => padBoolList LA (aliceSimForBob tr x s LA)).flatten

/-- Exact bit length of `aliceSimTable` is `LA * 2 ^ LB`. -/
theorem aliceSimTable_length {X_t Y_t Out : Type} (tr : TwoPartyTree X_t Y_t Out) (x : X_t)
    (LA LB : ℕ) : (aliceSimTable tr x LA LB).length = LA * 2 ^ LB := by
  unfold aliceSimTable; rw [List.length_flatten, List.map_map]
  have hsum :
      (((allBoolWords LB).map
        (Function.comp List.length (fun s => padBoolList LA (aliceSimForBob tr x s LA)))).sum) =
      ((allBoolWords LB).length) * LA := by
    have hmap :
        (allBoolWords LB).map
          (Function.comp List.length (fun s => padBoolList LA (aliceSimForBob tr x s LA))) =
        List.replicate (allBoolWords LB).length LA := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [padBoolList_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsum, allBoolWords_length, mul_comm]

/-- Helper lookup into a flattened table of `LA`-bit blocks indexed by `i`. -/
private theorem getElem_flatten_uniform {α : Type*} (L : List (List α)) (LA : ℕ)
    (hL : ∀ x ∈ L, x.length = LA) {i j : ℕ} (hi : i < L.length) (hj : j < LA) :
    L.flatten[i * LA + j]'(by
      have hlen : L.flatten.length = L.length * LA := by
        rw [List.length_flatten]
        have hm : L.map List.length = List.replicate L.length LA := by
          refine List.ext_getElem (by simp) fun t ht _ => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          have htL : t < L.length := by simpa using ht
          exact hL L[t] (List.getElem_mem htL)
        rw [hm, List.sum_replicate, smul_eq_mul]
      rw [hlen]
      have hbound : i * LA + j < (i + 1) * LA := by rw [Nat.add_mul, one_mul]; omega
      exact lt_of_lt_of_le hbound (Nat.mul_le_mul_right LA hi)) =
      L[i][j]'(by rw [hL _ (List.getElem_mem hi)]; exact hj) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    have hhd : hd.length = LA := hL hd (by simp)
    have htl : ∀ x ∈ tl, x.length = LA := fun x hx => hL x (by simp [hx])
    cases i with
    | zero =>
      simp only [List.flatten_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ i' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hi' : i' < tl.length := by simpa using hi
      have hsub := ih htl hi'
      have hidx : (i' + 1) * LA + j = hd.length + (i' * LA + j) := by rw [hhd, Nat.add_mul, one_mul]; omega
      have hge : hd.length ≤ hd.length + (i' * LA + j) := by omega
      simp only [hidx]; rw [List.getElem_append_right hge]; simpa [Nat.add_sub_cancel_left] using hsub

/-- Look up bit `(bobPrefix, aIdx)` from `aliceSimTable`. -/
def decodeSimTableBit (msg : List Bool) (LA LB : ℕ) (bobPre : List Bool) (aIdx : ℕ) : Bool :=
  msg[msbBitsToNat (padBoolList LB bobPre) * LA + aIdx]?.getD false

/-- Reading `(bobPre, aIdx)` from `aliceSimTable trRoot x LA LB` matches `aliceSimForBob`. -/
theorem decodeSimTableBit_eq {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out)
    (x : X_t) {LA LB : ℕ} (bobPre : List Bool) {aIdx : ℕ} (ha : aIdx < LA) :
    decodeSimTableBit (aliceSimTable trRoot x LA LB) LA LB bobPre aIdx =
      (padBoolList LA (aliceSimForBob trRoot x (padBoolList LB bobPre) LA))[aIdx]'(by
        rw [padBoolList_length]; exact ha) := by
  unfold decodeSimTableBit aliceSimTable; set s := padBoolList LB bobPre
  have hs : s.length = LB := padBoolList_length LB bobPre
  have hL : ∀ z ∈ (allBoolWords LB).map
      (fun t => padBoolList LA (aliceSimForBob trRoot x t LA)), z.length = LA := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨t, _, rfl⟩; exact padBoolList_length LA _
  have hi : msbBitsToNat s < ((allBoolWords LB).map
      (fun t => padBoolList LA (aliceSimForBob trRoot x t LA))).length := by
    rw [List.length_map, allBoolWords_length]; exact msbBitsToNat_lt hs
  have hget := getElem_flatten_uniform _ LA hL hi ha
  have hidx_lt : msbBitsToNat s * LA + aIdx <
      ((allBoolWords LB).map
        (fun t => padBoolList LA (aliceSimForBob trRoot x t LA))).flatten.length := by
    rw [List.length_flatten]
    have hm :
        ((allBoolWords LB).map
          (fun t => padBoolList LA (aliceSimForBob trRoot x t LA))).map List.length =
        List.replicate (allBoolWords LB).length LA := by
      refine List.ext_getElem (by simp) fun t ht _ => by
        simp [padBoolList_length]
    rw [hm, List.sum_replicate, smul_eq_mul, allBoolWords_length]; have hlt := msbBitsToNat_lt hs
    have hbound : msbBitsToNat s * LA + aIdx < (msbBitsToNat s + 1) * LA := by rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le hbound (Nat.mul_le_mul_right LA hlt)
  rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some, hget]; simp only [List.getElem_map]
  have hword := allBoolWords_get_msbBitsToNat hs; congr 2; rw [hword]

/-- Path invariant stating `trCur` is reached from `trRoot` under Alice input `x`,
Bob prefix `bobPre`, emitting an `aIdx`-bit Alice prefix `alicePre`, such that for every
suffix `suf`, `aliceSimForBob trRoot x (bobPre ++ suf) LA` begins with `alicePre`
followed by `aliceSimForBob trCur x suf (LA - aIdx)`. -/
def ReachesSubtree {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out) (x : X_t)
    (trCur : TwoPartyTree X_t Y_t Out) (bobPre : List Bool) (aIdx : ℕ) : Prop :=
  ∀ (LA : ℕ) (suf : List Bool), aIdx ≤ LA →
    ∃ alicePre : List Bool, alicePre.length = aIdx ∧
      aliceSimForBob trRoot x (bobPre ++ suf) LA = alicePre ++ aliceSimForBob trCur x suf (LA - aIdx)

/-- Root tree satisfies `ReachesSubtree` with empty prefix and index `0`. -/
theorem reachesSubtree_root {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out) (x : X_t) :
    ReachesSubtree trRoot x trRoot [] 0 := by
  intro LA suf _; exact ⟨[], rfl, by simp⟩

/-- Extending `ReachesSubtree` along Alice's decision step. -/
theorem reachesSubtree_alice {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out) (x : X_t)
    {msg : X_t → Bool} {l r : TwoPartyTree X_t Y_t Out} {bobPre : List Bool} {aIdx : ℕ}
    (h : ReachesSubtree trRoot x (.alice msg l r) bobPre aIdx) :
    ReachesSubtree trRoot x (if msg x then r else l) bobPre (aIdx + 1) := by
  intro LA suf hLA
  obtain ⟨pre, hlen, hEq⟩ := h LA suf (by omega)
  have hsub : LA - aIdx = (LA - (aIdx + 1)) + 1 := by omega
  refine ⟨pre ++ [msg x], by simp [hlen], ?_⟩
  rw [hEq, hsub]
  cases hx : msg x <;> simp [aliceSimForBob, hx, List.append_assoc]

/-- Extending `ReachesSubtree` along Bob's decision step. -/
theorem reachesSubtree_bob {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out) (x : X_t)
    {msg : Y_t → Bool} {l r : TwoPartyTree X_t Y_t Out} {bobPre : List Bool} {aIdx : ℕ}
    (h : ReachesSubtree trRoot x (.bob msg l r) bobPre aIdx) (b : Bool) :
    ReachesSubtree trRoot x (if b then r else l) (bobPre ++ [b]) aIdx := by
  intro LA suf hLA; rw [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨pre, hlen, hEq⟩ := h LA (b :: suf) hLA
  refine ⟨pre, hlen, ?_⟩
  rw [hEq]
  cases b <;> simp [aliceSimForBob]

/-- Two-phase single-round protocol (`OnePlusTwoPhaseProto`): Alice first sends a message
`firstMsg x : List Bool`, and then Alice and Bob run a classical `TwoPartyTree` depending
on `firstMsg x`. -/
structure OnePlusTwoPhaseProto (X_t Y_t Out : Type) where
  -- Initial one-way message sent by Alice before phase 2.
  firstMsg : X_t → List Bool
  -- Phase-2 two-party communication protocol parameterized by Alice's initial message.
  round2 : List Bool → TwoPartyTree X_t Y_t Out

/-- Output of a `OnePlusTwoPhaseProto` on `(x, y)`. -/
def OnePlusTwoPhaseProto.eval {X_t Y_t Out : Type} (P : OnePlusTwoPhaseProto X_t Y_t Out)
    (x : X_t) (y : Y_t) : Out :=
  (P.round2 (P.firstMsg x)).eval x y

/-- Phase-1 bit length `c0(x)` of a `OnePlusTwoPhaseProto`. -/
def OnePlusTwoPhaseProto.c0 {X_t Y_t Out : Type} (P : OnePlusTwoPhaseProto X_t Y_t Out)
    (x : X_t) : ℕ :=
  (P.firstMsg x).length

/-- Phase-2 Alice bit count `cA(x, y)` of a `OnePlusTwoPhaseProto`. -/
def OnePlusTwoPhaseProto.cA {X_t Y_t Out : Type} (P : OnePlusTwoPhaseProto X_t Y_t Out)
    (x : X_t) (y : Y_t) : ℕ :=
  (P.round2 (P.firstMsg x)).aliceBits x y

/-- Phase-2 Bob bit count `cB(x, y)` of a `OnePlusTwoPhaseProto`. -/
def OnePlusTwoPhaseProto.cB {X_t Y_t Out : Type} (P : OnePlusTwoPhaseProto X_t Y_t Out)
    (x : X_t) (y : Y_t) : ℕ :=
  (P.round2 (P.firstMsg x)).bobBits x y

/-- Public-coin randomized `OnePlusTwoPhaseProto`. -/
abbrev RandOnePlusTwoPhaseProto (R X_t Y_t Out : Type) := R → OnePlusTwoPhaseProto X_t Y_t Out

/-- Deterministic `k`-stage online communication protocol tree (`AWY18` Section 2).
In stage `s` (`0 <= s < k`), Alice sees `(X, y_0, ..., y_{s-1})` and Bob sees
`(y_0, ..., y_s)`. Upon `.stageDone`, Bob outputs stage `s`'s answer and `y_s`
becomes revealed to Alice for stage `s + 1`. -/
inductive OnlineProtoTree (X_t Y_t Out : Type) : (stage rem : ℕ) → Type where
  | done {stage : ℕ} : OnlineProtoTree X_t Y_t Out stage 0
  | stageDone {stage rem : ℕ} (out : (Fin (stage + 1) → Y_t) → Out)
      (next : OnlineProtoTree X_t Y_t Out (stage + 1) rem) :
      OnlineProtoTree X_t Y_t Out stage (rem + 1)
  | alice {stage rem : ℕ} (msg : X_t → (Fin stage → Y_t) → Bool)
      (onFalse onTrue : OnlineProtoTree X_t Y_t Out stage (rem + 1)) :
      OnlineProtoTree X_t Y_t Out stage (rem + 1)
  | bob {stage rem : ℕ} (msg : (Fin (stage + 1) → Y_t) → Bool)
      (onFalse onTrue : OnlineProtoTree X_t Y_t Out stage (rem + 1)) :
      OnlineProtoTree X_t Y_t Out stage (rem + 1)

/-- Take the first `m` entries of `y : Fin total -> Y_t` when `m <= total`. -/
def takePrefix {Y_t : Type} {total : ℕ} (m : ℕ) (hm : m ≤ total) (y : Fin total → Y_t) :
    Fin m → Y_t :=
  fun i => y ⟨i.1, lt_of_lt_of_le i.isLt hm⟩

/-- Evaluate `OnlineProtoTree` starting at stage `s` with `r` remaining stages, returning
the list of `r` outputs. -/
def OnlineProtoTree.evalList {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → X_t → (Fin (s + r) → Y_t) → List Out
  | _, 0, .done, _, _ => []
  | s, r + 1, .stageDone out next, x, y =>
      out (takePrefix (s + 1) (by omega) y) ::
        next.evalList x (fun i => y ⟨i.1, by omega⟩)
  | s, r + 1, .alice msg l r', x, y =>
      if msg x (takePrefix s (by omega) y) then r'.evalList x y else l.evalList x y
  | s, r + 1, .bob msg l r', x, y =>
      if msg (takePrefix (s + 1) (by omega) y) then r'.evalList x y else l.evalList x y

/-- `OnlineProtoTree.evalList` always produces `r` outputs. -/
theorem OnlineProtoTree.evalList_length {X_t Y_t Out : Type} :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (x : X_t) (y : Fin (s + r) → Y_t), (t.evalList x y).length = r
  | _, 0, .done, _, _ => rfl
  | s, r + 1, .stageDone out next, x, y => by
    simp only [OnlineProtoTree.evalList, List.length_cons]; exact congrArg Nat.succ (next.evalList_length x _)
  | s, r + 1, .alice msg l r', x, y => by
    simp only [OnlineProtoTree.evalList]
    cases msg x (takePrefix s (by omega) y) <;> simp [OnlineProtoTree.evalList_length]
  | s, r + 1, .bob msg l r', x, y => by
    simp only [OnlineProtoTree.evalList]
    cases msg (takePrefix (s + 1) (by omega) y) <;> simp [OnlineProtoTree.evalList_length]

/-- Total bits communicated across all remaining stages. -/
def OnlineProtoTree.totalCost {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → X_t → (Fin (s + r) → Y_t) → ℕ
  | _, 0, .done, _, _ => 0
  | s, r + 1, .stageDone _ next, x, y =>
      next.totalCost x (fun i => y ⟨i.1, by omega⟩)
  | s, r + 1, .alice msg l r', x, y =>
      1 + if msg x (takePrefix s (by omega) y) then r'.totalCost x y else l.totalCost x y
  | s, r + 1, .bob msg l r', x, y =>
      1 + if msg (takePrefix (s + 1) (by omega) y) then r'.totalCost x y else l.totalCost x y

/-- Per-stage communication cost list `(length = r)`. -/
def OnlineProtoTree.stageCostList {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → X_t → (Fin (s + r) → Y_t) → List ℕ
  | _, 0, .done, _, _ => []
  | s, r + 1, .stageDone _ next, x, y =>
      0 :: next.stageCostList x (fun i => y ⟨i.1, by omega⟩)
  | s, r + 1, .alice msg l r', x, y =>
      let tail := if msg x (takePrefix s (by omega) y) then r'.stageCostList x y else l.stageCostList x y
      match tail with
      | [] => []
      | c :: cs => (c + 1) :: cs
  | s, r + 1, .bob msg l r', x, y =>
      let tail := if msg (takePrefix (s + 1) (by omega) y) then r'.stageCostList x y else l.stageCostList x y
      match tail with
      | [] => []
      | c :: cs => (c + 1) :: cs

/-- Length of `stageCostList` equals `r`. -/
theorem OnlineProtoTree.stageCostList_length {X_t Y_t Out : Type} :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (x : X_t) (y : Fin (s + r) → Y_t),
      (t.stageCostList x y).length = r
  | _, 0, .done, _, _ => rfl
  | s, r + 1, .stageDone _ next, x, y => by
    simp [OnlineProtoTree.stageCostList, OnlineProtoTree.stageCostList_length]
  | s, r + 1, .alice msg l r', x, y => by
    simp only [OnlineProtoTree.stageCostList]
    cases msg x (takePrefix s (by omega) y)
    · have hl := l.stageCostList_length x y
      cases h : l.stageCostList x y with
      | nil => simp [h] at hl
      | cons c cs => simp [h] at hl; simp [hl]
    · have hr := r'.stageCostList_length x y
      cases h : r'.stageCostList x y with
      | nil => simp [h] at hr
      | cons c cs => simp [h] at hr; simp [hr]
  | s, r + 1, .bob msg l r', x, y => by
    simp only [OnlineProtoTree.stageCostList]
    cases msg (takePrefix (s + 1) (by omega) y)
    · have hl := l.stageCostList_length x y
      cases h : l.stageCostList x y with
      | nil => simp [h] at hl
      | cons c cs => simp [h] at hl; simp [hl]
    · have hr := r'.stageCostList_length x y
      cases h : r'.stageCostList x y with
      | nil => simp [h] at hr
      | cons c cs => simp [h] at hr; simp [hr]

/-- Sum of `stageCostList` equals `totalCost`. -/
theorem OnlineProtoTree.stageCostList_sum {X_t Y_t Out : Type} :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (x : X_t) (y : Fin (s + r) → Y_t),
      (t.stageCostList x y).sum = t.totalCost x y
  | _, 0, .done, _, _ => rfl
  | s, r + 1, .stageDone _ next, x, y => by
    simp [OnlineProtoTree.stageCostList, OnlineProtoTree.totalCost, OnlineProtoTree.stageCostList_sum]
  | s, r + 1, .alice msg l r', x, y => by
    simp only [OnlineProtoTree.stageCostList, OnlineProtoTree.totalCost]
    cases hb : msg x (takePrefix s (by omega) y)
    · have hl := l.stageCostList_length x y; have hs := l.stageCostList_sum x y
      cases h : l.stageCostList x y with
      | nil => simp [h] at hl
      | cons c cs =>
        rw [h] at hs; simp at hs ⊢; omega
    · have hr := r'.stageCostList_length x y; have hs := r'.stageCostList_sum x y
      cases h : r'.stageCostList x y with
      | nil => simp [h] at hr
      | cons c cs =>
        rw [h] at hs; simp at hs ⊢; omega
  | s, r + 1, .bob msg l r', x, y => by
    simp only [OnlineProtoTree.stageCostList, OnlineProtoTree.totalCost]
    cases hb : msg (takePrefix (s + 1) (by omega) y)
    · have hl := l.stageCostList_length x y; have hs := l.stageCostList_sum x y
      cases h : l.stageCostList x y with
      | nil => simp [h] at hl
      | cons c cs =>
        rw [h] at hs; simp at hs ⊢; omega
    · have hr := r'.stageCostList_length x y; have hs := r'.stageCostList_sum x y
      cases h : r'.stageCostList x y with
      | nil => simp [h] at hr
      | cons c cs =>
        rw [h] at hs; simp at hs ⊢; omega

/-- Stage-`i` cost for a root `OnlineProtoTree X_t Y_t Out 0 k`. -/
def OnlineProtoTree.stageCostAt {X_t Y_t Out : Type} {k : ℕ}
    (t : OnlineProtoTree X_t Y_t Out 0 k) (x : X_t) (y : Fin k → Y_t) (i : Fin k) : ℕ :=
  (t.stageCostList x (fun j => y ⟨j.1, by simpa using j.isLt⟩))[i.1]'(by
    rw [t.stageCostList_length]; exact i.isLt)

/-- Sum of `stageCostAt` over all `i : Fin k` equals `totalCost`. -/
theorem OnlineProtoTree.sum_stageCostAt {X_t Y_t Out : Type} {k : ℕ}
    (t : OnlineProtoTree X_t Y_t Out 0 k) (x : X_t) (y : Fin k → Y_t) :
    (∑ i : Fin k, t.stageCostAt x y i) = t.totalCost x (fun j => y ⟨j.1, by simpa using j.isLt⟩) := by
  unfold OnlineProtoTree.stageCostAt
  set L := t.stageCostList x (fun j => y ⟨j.1, by simpa using j.isLt⟩)
  have hlen : L.length = k := t.stageCostList_length x _
  have hsum := t.stageCostList_sum x (fun j => y ⟨j.1, by simpa using j.isLt⟩); rw [← hsum]
  clear hsum
  have hfin : ∑ i : Fin L.length, L[i.1] = L.sum := Fin.sum_univ_getElem L
  have hcast :
      (∑ i : Fin k, L[i.1]'(by rw [hlen]; exact i.isLt)) =
      ∑ i : Fin L.length, L[i.1] := by
    refine Finset.sum_bij (fun i _ => ⟨i.1, by rw [hlen]; exact i.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by rw [← hlen]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hcast, hfin]

/-- Helper predicate: zero communication in all remaining stages. -/
def OnlineProtoTree.isNoComm {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → Prop
  | _, 0, .done => True
  | _, _, .stageDone _ next => next.isNoComm
  | _, _, .alice _ _ _ => False
  | _, _, .bob _ _ _ => False

/-- Predicate that Bob sends zero bits in an `OnlineProtoTree`. -/
def OnlineProtoTree.aliceOnly {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → Prop
  | _, 0, .done => True
  | _, _, .stageDone _ next => next.aliceOnly
  | _, _, .alice _ l r' => l.aliceOnly ∧ r'.aliceOnly
  | _, _, .bob _ _ _ => False

/-- Predicate that Alice speaks only before stage 0 completes (`monologue`). -/
def OnlineProtoTree.isMonologue {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → Prop
  | _, 0, .done => True
  | _, _, .stageDone _ next => next.aliceOnly ∧ next.isNoComm
  | _, _, .alice _ l r' => l.isMonologue ∧ r'.isMonologue
  | _, _, .bob _ _ _ => False

/-- Public-coin randomized `k`-stage online communication protocol. -/
abbrev RandOnlineProto (R X_t Y_t Out : Type) (k : ℕ) := R → OnlineProtoTree X_t Y_t Out 0 k

/-- Append one element `y` at the end of a `Fin s -> Y_t` prefix vector. -/
def snocVec {Y_t : Type} {s : ℕ} (pre : Fin s → Y_t) (y : Y_t) : Fin (s + 1) → Y_t :=
  fun j => if h : j.1 < s then pre ⟨j.1, h⟩ else y

/-- Transcript prefix simulated across stages `0 .. target - 1` using `(x, yPre)`. -/
def OnlineProtoTree.simPrefix {X_t Y_t Out : Type} :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → (target : ℕ) →
    X_t → (Fin (s + target) → Y_t) → List Bool
  | _, 0, .done, _, _, _ => []
  | _, _, .stageDone _ _, 0, _, _ => []
  | s, _, .stageDone _ next, t + 1, x, yPre =>
      next.simPrefix t x (fun j => yPre ⟨j.1, by omega⟩)
  | s, _, .alice msg l r', t, x, yPre =>
      if msg x (takePrefix s (by omega) yPre) then
        true :: r'.simPrefix t x yPre
      else
        false :: l.simPrefix t x yPre
  | s, _, .bob msg l r', 0, _, _ => []
  | s, _, .bob msg l r', t + 1, x, yPre =>
      if msg (takePrefix (s + 1) (by omega) yPre) then
        true :: r'.simPrefix (t + 1) x yPre
      else
        false :: l.simPrefix (t + 1) x yPre

/-- Extract the stage-`target` `TwoPartyTree` from an `OnlineProtoTree`, following `bits` across
earlier stages `0 .. target - 1` given public prefix `yPre : Fin (s + target) -> Y_t`. -/
def OnlineProtoTree.toStageTree {X_t Y_t Out : Type} [Inhabited Out] :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → (target : ℕ) →
    (Fin (s + target) → Y_t) → List Bool → TwoPartyTree X_t Y_t Out
  | _, 0, .done, _, _, _ => .leaf (fun _ => default)
  | s, _, .stageDone out _, 0, yPre, _ =>
      .leaf (fun y => out (snocVec (takePrefix s (by omega) yPre) y))
  | s, _, .stageDone _ next, t + 1, yPre, bits =>
      next.toStageTree t (fun j => yPre ⟨j.1, by omega⟩) bits
  | s, _, .alice msg l r', 0, yPre, bits =>
      .alice (fun x => msg x (takePrefix s (by omega) yPre))
        (l.toStageTree 0 yPre bits) (r'.toStageTree 0 yPre bits)
  | s, _, .bob msg l r', 0, yPre, bits =>
      .bob (fun y => msg (snocVec (takePrefix s (by omega) yPre) y))
        (l.toStageTree 0 yPre bits) (r'.toStageTree 0 yPre bits)
  | _, _, .alice _ l r', t + 1, yPre, [] =>
      .leaf (fun _ => default)
  | _, _, .alice _ l r', t + 1, yPre, b :: bs =>
      if b then r'.toStageTree (t + 1) yPre bs else l.toStageTree (t + 1) yPre bs
  | _, _, .bob _ l r', t + 1, yPre, [] =>
      .leaf (fun _ => default)
  | _, _, .bob _ l r', t + 1, yPre, b :: bs =>
      if b then r'.toStageTree (t + 1) yPre bs else l.toStageTree (t + 1) yPre bs

/-- When `target = 0`, `toStageTree` ignores any leftover prefix transcript `bits`. -/
theorem OnlineProtoTree.toStageTree_zero_congr {X_t Y_t Out : Type} [Inhabited Out] :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (yPre : Fin (s + 0) → Y_t)
      (b₁ b₂ : List Bool),
      t.toStageTree 0 yPre b₁ = t.toStageTree 0 yPre b₂
  | _, 0, .done, _, _, _ => rfl
  | _, _ + 1, .stageDone _ _, _, _, _ => rfl
  | _, _ + 1, .alice _ l r', yPre, b₁, b₂ => by
    simp only [OnlineProtoTree.toStageTree]
    rw [l.toStageTree_zero_congr yPre b₁ b₂, r'.toStageTree_zero_congr yPre b₁ b₂]
  | _, _ + 1, .bob _ l r', yPre, b₁, b₂ => by
    simp only [OnlineProtoTree.toStageTree]
    rw [l.toStageTree_zero_congr yPre b₁ b₂, r'.toStageTree_zero_congr yPre b₁ b₂]

/-- Length of `simPrefix` is bounded by `totalCost` on any extension `yAll` agreeing on `yPre`. -/
theorem OnlineProtoTree.simPrefix_length_le_totalCost {X_t Y_t Out : Type} :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (target : ℕ) (_ht : target < r)
      (x : X_t) (yPre : Fin (s + target) → Y_t) (yAll : Fin (s + r) → Y_t),
      (∀ j : Fin (s + target), yPre j = yAll ⟨j.1, by omega⟩) →
      (t.simPrefix target x yPre).length ≤ t.totalCost x yAll
  | _, 0, .done, target, ht, _, _, _, _ => by omega
  | s, r + 1, .stageDone _ next, 0, _, _, _, _, _ => by simp [OnlineProtoTree.simPrefix]
  | s, r + 1, .stageDone _ next, t + 1, ht, x, yPre, yAll, hagree => by
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.totalCost]
    exact next.simPrefix_length_le_totalCost t (by omega) x
      (fun j => yPre ⟨j.1, by omega⟩) (fun j => yAll ⟨j.1, by omega⟩)
      (fun j => hagree ⟨j.1, by omega⟩)
  | s, r + 1, .alice msg l r', t, ht, x, yPre, yAll, hagree => by
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.totalCost]
    have htp : takePrefix s (by omega) yPre = takePrefix s (by omega) yAll := by
      funext j
      exact hagree ⟨j.1, by omega⟩
    rw [htp]
    cases msg x (takePrefix s (by omega) yAll) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · have ih := l.simPrefix_length_le_totalCost t ht x yPre yAll hagree; omega
    · have ih := r'.simPrefix_length_le_totalCost t ht x yPre yAll hagree; omega
  | s, r + 1, .bob msg l r', 0, _, _, _, _, _ => by simp [OnlineProtoTree.simPrefix]
  | s, r + 1, .bob msg l r', t + 1, ht, x, yPre, yAll, hagree => by
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.totalCost]
    have htp : takePrefix (s + 1) (by omega) yPre = takePrefix (s + 1) (by omega) yAll := by
      funext j
      exact hagree ⟨j.1, by omega⟩
    rw [htp]
    cases msg (takePrefix (s + 1) (by omega) yAll) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · have ih := l.simPrefix_length_le_totalCost (t + 1) ht x yPre yAll hagree; omega
    · have ih := r'.simPrefix_length_le_totalCost (t + 1) ht x yPre yAll hagree; omega

private theorem getElem_incHead_zero {L : List ℕ} (hpos : 0 < L.length) :
    (match L with | [] => [] | c :: cs => (c + 1) :: cs)[0]'(by
      cases L with | nil => simp at hpos | cons _ _ => simp) =
      L[0]'hpos + 1 := by
  cases L with
  | nil => simp at hpos
  | cons _ _ => rfl

private theorem getElem_incHead_succ {L : List ℕ} {t : ℕ} (ht : t + 1 < L.length) :
    (match L with | [] => [] | c :: cs => (c + 1) :: cs)[t + 1]'(by
      cases L with | nil => simp at ht | cons _ _ => simpa using ht) =
      L[t + 1]'ht := by
  cases L with
  | nil => simp at ht
  | cons _ _ => rfl

/-- Exact correctness and stage-cost preservation of `toStageTree (simPrefix ...)`. -/
theorem OnlineProtoTree.toStageTree_simPrefix_spec {X_t Y_t Out : Type} [Inhabited Out] :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (target : ℕ) (ht : target < r)
      (x : X_t) (yPre : Fin (s + target) → Y_t) (yAll : Fin (s + r) → Y_t),
      (∀ j : Fin (s + target), yPre j = yAll ⟨j.1, by omega⟩) →
      let tr := t.toStageTree target yPre (t.simPrefix target x yPre)
      let yt := yAll ⟨s + target, by omega⟩
      tr.eval x yt = (t.evalList x yAll)[target]'(by rw [t.evalList_length]; exact ht) ∧
      tr.totalBits x yt = (t.stageCostList x yAll)[target]'(by rw [t.stageCostList_length]; exact ht)
  | _, 0, .done, _, ht, _, _, _, _ => by omega
  | s, r + 1, .stageDone out next, 0, _, x, yPre, yAll, hagree => by
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.toStageTree, OnlineProtoTree.evalList,
      OnlineProtoTree.stageCostList, TwoPartyTree.eval, TwoPartyTree.totalBits,
      TwoPartyTree.aliceBits, TwoPartyTree.bobBits, List.getElem_cons_zero]
    refine ⟨congrArg out (funext fun j => ?_), by simp⟩
    unfold snocVec takePrefix
    by_cases hj : j.1 < s
    · simp only [hj, ↓reduceDIte]; exact hagree ⟨j.1, by omega⟩
    · simp only [hj, ↓reduceDIte]; exact congrArg yAll (Fin.ext (by have := j.isLt; dsimp only; omega))
  | s, r + 1, .stageDone _ next, t + 1, ht, x, yPre, yAll, hagree => by
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.toStageTree, OnlineProtoTree.evalList,
      OnlineProtoTree.stageCostList, List.getElem_cons_succ]
    have ih := next.toStageTree_simPrefix_spec t (by omega) x
      (fun j => yPre ⟨j.1, by omega⟩) (fun j => yAll ⟨j.1, by omega⟩) (fun j => hagree ⟨j.1, by omega⟩)
    dsimp only at ih ⊢
    rwa [show (⟨(s + 1) + t, by omega⟩ : Fin (s + (r + 1))) = ⟨s + (t + 1), by omega⟩ from
      Fin.ext (Nat.succ_add s t)] at ih
  | s, r + 1, .alice msg l r', 0, ht, x, yPre, yAll, hagree => by
    have htp : takePrefix s (by omega) yPre = takePrefix s (by omega) yAll := funext fun j => hagree ⟨j.1, by omega⟩
    have ihl := l.toStageTree_simPrefix_spec 0 ht x yPre yAll hagree
    have ihr := r'.toStageTree_simPrefix_spec 0 ht x yPre yAll hagree; dsimp only [TwoPartyTree.totalBits] at ihl ihr
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.toStageTree, OnlineProtoTree.evalList,
      OnlineProtoTree.stageCostList, TwoPartyTree.eval, TwoPartyTree.totalBits,
      TwoPartyTree.aliceBits, TwoPartyTree.bobBits, htp]
    by_cases hb : msg x (takePrefix s (by omega) yAll) = true
    · simp only [hb, ↓reduceIte]
      rw [getElem_incHead_zero (by rw [r'.stageCostList_length]; exact ht),
        r'.toStageTree_zero_congr yPre (true :: r'.simPrefix 0 x yPre) (r'.simPrefix 0 x yPre)]
      exact ⟨ihr.1, by omega⟩
    · have hbf := Bool.eq_false_iff.mpr hb; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [getElem_incHead_zero (by rw [l.stageCostList_length]; exact ht),
        l.toStageTree_zero_congr yPre (false :: l.simPrefix 0 x yPre) (l.simPrefix 0 x yPre)]
      exact ⟨ihl.1, by omega⟩
  | s, r + 1, .alice msg l r', t + 1, ht, x, yPre, yAll, hagree => by
    have htp : takePrefix s (by omega) yPre = takePrefix s (by omega) yAll := funext fun j => hagree ⟨j.1, by omega⟩
    have ihl := l.toStageTree_simPrefix_spec (t + 1) ht x yPre yAll hagree
    have ihr := r'.toStageTree_simPrefix_spec (t + 1) ht x yPre yAll hagree; dsimp only at ihl ihr
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.evalList, OnlineProtoTree.stageCostList, htp]
    by_cases hb : msg x (takePrefix s (by omega) yAll) = true
    · simp only [hb, ↓reduceIte, OnlineProtoTree.toStageTree]
      rw [getElem_incHead_succ (by rw [r'.stageCostList_length]; exact ht)]; exact ihr
    · have hbf := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, OnlineProtoTree.toStageTree]
      rw [getElem_incHead_succ (by rw [l.stageCostList_length]; exact ht)]; exact ihl
  | s, r + 1, .bob msg l r', 0, ht, x, yPre, yAll, hagree => by
    have hsnoc : snocVec (takePrefix s (by omega) yPre) (yAll ⟨s + 0, by omega⟩) =
        takePrefix (s + 1) (by omega) yAll := funext fun j => by
      unfold snocVec takePrefix
      by_cases hj : j.1 < s
      · simp only [hj, ↓reduceDIte]; exact hagree ⟨j.1, by omega⟩
      · simp only [hj, ↓reduceDIte]; exact congrArg yAll (Fin.ext (by have := j.isLt; dsimp only; omega))
    have ihl := l.toStageTree_simPrefix_spec 0 ht x yPre yAll hagree
    have ihr := r'.toStageTree_simPrefix_spec 0 ht x yPre yAll hagree; dsimp only [TwoPartyTree.totalBits] at ihl ihr
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.toStageTree, OnlineProtoTree.evalList,
      OnlineProtoTree.stageCostList, TwoPartyTree.eval, TwoPartyTree.totalBits,
      TwoPartyTree.aliceBits, TwoPartyTree.bobBits, hsnoc]
    by_cases hb : msg (takePrefix (s + 1) (by omega) yAll) = true
    · simp only [hb, ↓reduceIte]
      rw [getElem_incHead_zero (by rw [r'.stageCostList_length]; exact ht),
        r'.toStageTree_zero_congr yPre [] (r'.simPrefix 0 x yPre)]
      exact ⟨ihr.1, by omega⟩
    · have hbf := Bool.eq_false_iff.mpr hb; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [getElem_incHead_zero (by rw [l.stageCostList_length]; exact ht),
        l.toStageTree_zero_congr yPre [] (l.simPrefix 0 x yPre)]
      exact ⟨ihl.1, by omega⟩
  | s, r + 1, .bob msg l r', t + 1, ht, x, yPre, yAll, hagree => by
    have htp : takePrefix (s + 1) (by omega) yPre = takePrefix (s + 1) (by omega) yAll :=
      funext fun j => hagree ⟨j.1, by omega⟩
    have ihl := l.toStageTree_simPrefix_spec (t + 1) ht x yPre yAll hagree
    have ihr := r'.toStageTree_simPrefix_spec (t + 1) ht x yPre yAll hagree; dsimp only at ihl ihr
    simp only [OnlineProtoTree.simPrefix, OnlineProtoTree.evalList, OnlineProtoTree.stageCostList, htp]
    by_cases hb : msg (takePrefix (s + 1) (by omega) yAll) = true
    · simp only [hb, ↓reduceIte, OnlineProtoTree.toStageTree]
      rw [getElem_incHead_succ (by rw [r'.stageCostList_length]; exact ht)]; exact ihr
    · have hbf := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, OnlineProtoTree.toStageTree]
      rw [getElem_incHead_succ (by rw [l.stageCostList_length]; exact ht)]; exact ihl

end CommModels

/-! ## Section 3: OSI Upper Bound (`Lemma 4.2`) & Online-to-Single-Round Reduction (`Lemma 4.3`) -/

section OSIAndReduction

/-- Helper to send a `nbits`-bit natural number from Alice in an `OnlineProtoTree`, MSB-first. -/
def aliceSendNat {X_t Y_t Out : Type} {s r : ℕ} :
    (nbits : ℕ) → ℕ → (X_t → (Fin s → Y_t) → ℕ) →
    (ℕ → OnlineProtoTree X_t Y_t Out s (r + 1)) →
    OnlineProtoTree X_t Y_t Out s (r + 1)
  | 0, acc, _, cont => cont acc
  | n + 1, acc, val, cont =>
      .alice (fun x ys => decide ((val x ys / 2 ^ n) % 2 = 1))
        (aliceSendNat n (2 * acc) val cont)
        (aliceSendNat n (2 * acc + 1) val cont)

/-- Helper to send a `nbits`-bit natural number from Bob in an `OnlineProtoTree`, MSB-first. -/
def bobSendNat {X_t Y_t Out : Type} {s r : ℕ} :
    (nbits : ℕ) → ℕ → ((Fin (s + 1) → Y_t) → ℕ) →
    (ℕ → OnlineProtoTree X_t Y_t Out s (r + 1)) →
    OnlineProtoTree X_t Y_t Out s (r + 1)
  | 0, acc, _, cont => cont acc
  | n + 1, acc, val, cont =>
      .bob (fun ys => decide ((val ys / 2 ^ n) % 2 = 1))
        (bobSendNat n (2 * acc) val cont)
        (bobSendNat n (2 * acc + 1) val cont)

/-- Exact evaluation and cost of `aliceSendNat` modulo `2 ^ nbits`. -/
private theorem aliceSendNat_spec_mod {X_t Y_t Out : Type} {s r : ℕ}
    (nbits acc : ℕ) (val : X_t → (Fin s → Y_t) → ℕ)
    (cont : ℕ → OnlineProtoTree X_t Y_t Out s (r + 1))
    (x : X_t) (y : Fin (s + (r + 1)) → Y_t) :
    let t := aliceSendNat nbits acc val cont
    let cnext := cont (acc * 2 ^ nbits + val x (takePrefix s (by omega) y) % 2 ^ nbits)
    t.evalList x y = cnext.evalList x y ∧ t.totalCost x y = nbits + cnext.totalCost x y := by
  induction nbits generalizing acc with
  | zero => dsimp only; simp [aliceSendNat, Nat.mod_one]
  | succ n ih =>
    have ih0 := ih (2 * acc); have ih1 := ih (2 * acc + 1); dsimp only at ih0 ih1
    have hsplit : val x (takePrefix s (by omega) y) % 2 ^ (n + 1) =
        (val x (takePrefix s (by omega) y) / 2 ^ n) % 2 * 2 ^ n +
          val x (takePrefix s (by omega) y) % 2 ^ n := by rw [pow_succ, Nat.mod_mul]; ring
    simp only [aliceSendNat, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    rcases Nat.mod_two_eq_zero_or_one (val x (takePrefix s (by omega) y) / 2 ^ n) with h0 | h1
    · have hidx : (2 * acc) * 2 ^ n + val x (takePrefix s (by omega) y) % 2 ^ n =
          acc * 2 ^ (n + 1) + val x (takePrefix s (by omega) y) % 2 ^ (n + 1) := by
        rw [hsplit, h0, zero_mul, zero_add, pow_succ]; ring
      rw [hidx] at ih0; simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih0.1, by omega⟩
    · have hidx : (2 * acc + 1) * 2 ^ n + val x (takePrefix s (by omega) y) % 2 ^ n =
          acc * 2 ^ (n + 1) + val x (takePrefix s (by omega) y) % 2 ^ (n + 1) := by
        rw [hsplit, h1, one_mul, pow_succ]; ring
      rw [hidx] at ih1; simp only [h1, decide_true, ↓reduceIte]; exact ⟨ih1.1, by omega⟩

/-- Exact specification of `aliceSendNat` when `val < 2 ^ nbits`. -/
theorem aliceSendNat_spec {X_t Y_t Out : Type} {s r : ℕ}
    (nbits : ℕ) (val : X_t → (Fin s → Y_t) → ℕ)
    (cont : ℕ → OnlineProtoTree X_t Y_t Out s (r + 1))
    (x : X_t) (y : Fin (s + (r + 1)) → Y_t)
    (hbound : val x (takePrefix s (by omega) y) < 2 ^ nbits) :
    let t := aliceSendNat nbits 0 val cont
    let v := val x (takePrefix s (by omega) y)
    t.evalList x y = (cont v).evalList x y ∧ t.totalCost x y = nbits + (cont v).totalCost x y := by
  have h := aliceSendNat_spec_mod nbits 0 val cont x y
  dsimp only at h; rwa [zero_mul, zero_add, Nat.mod_eq_of_lt hbound] at h

/-- Exact evaluation and cost of `bobSendNat` modulo `2 ^ nbits`. -/
private theorem bobSendNat_spec_mod {X_t Y_t Out : Type} {s r : ℕ}
    (nbits acc : ℕ) (val : (Fin (s + 1) → Y_t) → ℕ)
    (cont : ℕ → OnlineProtoTree X_t Y_t Out s (r + 1))
    (x : X_t) (y : Fin (s + (r + 1)) → Y_t) :
    let t := bobSendNat nbits acc val cont
    let cnext := cont (acc * 2 ^ nbits + val (takePrefix (s + 1) (by omega) y) % 2 ^ nbits)
    t.evalList x y = cnext.evalList x y ∧ t.totalCost x y = nbits + cnext.totalCost x y := by
  induction nbits generalizing acc with
  | zero => dsimp only; simp [bobSendNat, Nat.mod_one]
  | succ n ih =>
    have ih0 := ih (2 * acc); have ih1 := ih (2 * acc + 1); dsimp only at ih0 ih1
    have hsplit : val (takePrefix (s + 1) (by omega) y) % 2 ^ (n + 1) =
        (val (takePrefix (s + 1) (by omega) y) / 2 ^ n) % 2 * 2 ^ n +
          val (takePrefix (s + 1) (by omega) y) % 2 ^ n := by rw [pow_succ, Nat.mod_mul]; ring
    simp only [bobSendNat, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    rcases Nat.mod_two_eq_zero_or_one (val (takePrefix (s + 1) (by omega) y) / 2 ^ n) with h0 | h1
    · have hidx : (2 * acc) * 2 ^ n + val (takePrefix (s + 1) (by omega) y) % 2 ^ n =
          acc * 2 ^ (n + 1) + val (takePrefix (s + 1) (by omega) y) % 2 ^ (n + 1) := by
        rw [hsplit, h0, zero_mul, zero_add, pow_succ]; ring
      rw [hidx] at ih0; simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih0.1, by omega⟩
    · have hidx : (2 * acc + 1) * 2 ^ n + val (takePrefix (s + 1) (by omega) y) % 2 ^ n =
          acc * 2 ^ (n + 1) + val (takePrefix (s + 1) (by omega) y) % 2 ^ (n + 1) := by
        rw [hsplit, h1, one_mul, pow_succ]; ring
      rw [hidx] at ih1; simp only [h1, decide_true, ↓reduceIte]; exact ⟨ih1.1, by omega⟩

/-- Exact specification of `bobSendNat` when `val < 2 ^ nbits`. -/
theorem bobSendNat_spec {X_t Y_t Out : Type} {s r : ℕ}
    (nbits : ℕ) (val : (Fin (s + 1) → Y_t) → ℕ)
    (cont : ℕ → OnlineProtoTree X_t Y_t Out s (r + 1))
    (x : X_t) (y : Fin (s + (r + 1)) → Y_t)
    (hbound : val (takePrefix (s + 1) (by omega) y) < 2 ^ nbits) :
    let t := bobSendNat nbits 0 val cont
    let v := val (takePrefix (s + 1) (by omega) y)
    t.evalList x y = (cont v).evalList x y ∧
    t.totalCost x y = nbits + (cont v).totalCost x y := by
  have h := bobSendNat_spec_mod nbits 0 val cont x y; dsimp only at h
  rw [zero_mul, zero_add, Nat.mod_eq_of_lt hbound] at h; exact h

/-- `k`-element subset type for Online Set Intersection (`OSI`). -/
abbrev OSISubset (n k : ℕ) := { S : Finset (Fin n) // S.card = k }

/-- Ground-truth membership query for `OSI`: is `y in X`? -/
def osiPred {n k : ℕ} (X : OSISubset n k) (y : Fin n) : Bool := decide (y ∈ X.1)

/-- Zero-error randomized equality sub-protocol between Alice's `x_cand : Fin n` and Bob's `y_s : Fin n`
using `B = Nat.clog 2 n` independent public random predicates `r : Fin B -> Fin n -> Bool`. -/
def eqTestOnline {X_t Y_t Out : Type} {s r : ℕ} (n : ℕ) (B : ℕ)
    (rHash : Fin B → Fin n → Bool)
    (xCand : X_t → (Fin s → Y_t) → Fin n)
    (yElem : (Fin (s + 1) → Y_t) → Fin n)
    (cont : Bool → OnlineProtoTree X_t Y_t Out s (r + 1)) :
    (t : ℕ) → OnlineProtoTree X_t Y_t Out s (r + 1)
  | 0 =>
      aliceSendNat B 0 (fun x ys => (xCand x ys).1) fun xVal =>
        .bob (fun ys => decide (xVal = (yElem ys).1))
          (cont false) (cont true)
  | rem + 1 =>
      if ht : rem < B then
        let idx : Fin B := ⟨B - 1 - rem, by omega⟩
        .alice (fun x ys => rHash idx (xCand x ys))
          (.bob (fun ys => rHash idx (yElem ys))
            (eqTestOnline n B rHash xCand yElem cont rem)
            (cont false))
          (.bob (fun ys => rHash idx (yElem ys))
            (cont false)
            (eqTestOnline n B rHash xCand yElem cont rem))
      else
        eqTestOnline n B rHash xCand yElem cont rem

/-- Exact number of bits spent by `eqTestOnline` on `(a, b)` with hash `rHash`. -/
def eqTestCost (n B : ℕ) (rHash : Fin B → Fin n → Bool) (a b : Fin n) : ℕ → ℕ
  | 0 => B + 1
  | rem + 1 =>
      if ht : rem < B then
        let idx : Fin B := ⟨B - 1 - rem, by omega⟩
        if rHash idx a = rHash idx b then 2 + eqTestCost n B rHash a b rem else 2
      else
        eqTestCost n B rHash a b rem

/-- Exact correctness and cost of `eqTestOnline`. -/
theorem eqTestOnline_spec {X_t Y_t Out : Type} {s r : ℕ} (n B : ℕ) (hn : n ≤ 2 ^ B)
    (rHash : Fin B → Fin n → Bool)
    (xCand : X_t → (Fin s → Y_t) → Fin n)
    (yElem : (Fin (s + 1) → Y_t) → Fin n)
    (cont : Bool → OnlineProtoTree X_t Y_t Out s (r + 1))
    (x : X_t) (y : Fin (s + (r + 1)) → Y_t) :
    ∀ rem : ℕ,
      let a := xCand x (takePrefix s (by omega) y)
      let b := yElem (takePrefix (s + 1) (by omega) y)
      (eqTestOnline n B rHash xCand yElem cont rem).evalList x y = (cont (decide (a = b))).evalList x y ∧
      (eqTestOnline n B rHash xCand yElem cont rem).totalCost x y =
        eqTestCost n B rHash a b rem + (cont (decide (a = b))).totalCost x y := by
  intro rem
  induction rem with
  | zero =>
    set a := xCand x (takePrefix s (by omega) y)
    set b := yElem (takePrefix (s + 1) (by omega) y); have hlt : a.1 < 2 ^ B := lt_of_lt_of_le a.isLt hn
    have hsend := aliceSendNat_spec B (fun x' ys' => (xCand x' ys').1)
      (fun xVal => .bob (fun ys => decide (xVal = (yElem ys).1)) (cont false) (cont true))
      x y hlt
    dsimp only at hsend; simp only [eqTestOnline, eqTestCost]; rw [hsend.1, hsend.2]
    by_cases hab : a = b
    · have hval : (xCand x (takePrefix s (by omega) y)).1 =
          (yElem (takePrefix (s + 1) (by omega) y)).1 := congrArg Fin.val hab
      simp only [OnlineProtoTree.evalList, OnlineProtoTree.totalCost, hab, decide_true, hval, ↓reduceIte]
      exact ⟨trivial, by omega⟩
    · have hval : (xCand x (takePrefix s (by omega) y)).1 ≠
          (yElem (takePrefix (s + 1) (by omega) y)).1 := fun h => hab (Fin.ext h)
      simp only [OnlineProtoTree.evalList, OnlineProtoTree.totalCost, hab, decide_false,
        Bool.false_eq_true, hval, ↓reduceIte]
      exact ⟨trivial, by omega⟩
  | succ rem ih =>
    set a := xCand x (takePrefix s (by omega) y)
    set b := yElem (takePrefix (s + 1) (by omega) y)
    by_cases ht : rem < B
    · simp only [eqTestOnline, eqTestCost, ht, ↓reduceDIte, OnlineProtoTree.evalList,
        OnlineProtoTree.totalCost]
      cases ha : rHash ⟨B - 1 - rem, by omega⟩ a <;>
        cases hb : rHash ⟨B - 1 - rem, by omega⟩ b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
      · exact ⟨ih.1, by omega⟩
      · have hab : a ≠ b := fun h => by rw [h, hb] at ha; cases ha
        simp only [hab, decide_false]; exact ⟨trivial, by omega⟩
      · have hab : a ≠ b := fun h => by rw [h, hb] at ha; cases ha
        simp only [hab, decide_false]; exact ⟨trivial, by omega⟩
      · exact ⟨ih.1, by omega⟩
    · simp only [eqTestOnline, eqTestCost, ht, ↓reduceDIte]; exact ih

/-- Expected cost of `eqTestCost` when `a != b` under uniform random `rHash : Fin B -> Fin n -> Bool`:
at most `5` bits (since each round mismatches with probability `1/2`, stopping in `<= 2` rounds
in expectation plus `2^{-B} * (B + 1) <= 2`). -/
theorem eqTestCost_expect_ne {n B : ℕ} (hn : 0 < n) {a b : Fin n} (hab : a ≠ b) :
    unifExpect (fun rHash : Fin B → Fin n → Bool => (eqTestCost n B rHash a b B : ℝ)) ≤ 5 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hgen : ∀ m ≤ B,
      unifExpect (fun rHash : Fin B → Fin n → Bool => (eqTestCost n B rHash a b m : ℝ)) ≤
        4 - 4 * (1 / 2 : ℝ) ^ m + ((B + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m hm; induction m with
    | zero => simp only [eqTestCost, pow_zero, mul_one, sub_self, zero_add, unifExpect_const]; exact le_rfl
    | succ m ih =>
      have ihm := ih (by omega)
      set idx : Fin B := ⟨B - 1 - m, by omega⟩
      let flip : (Fin B → Fin n → Bool) ≃ (Fin B → Fin n → Bool) :=
        { toFun := fun r j v => if j = idx ∧ v = a then !(r j v) else r j v
          invFun := fun r j v => if j = idx ∧ v = a then !(r j v) else r j v
          left_inv := fun r => funext fun j => funext fun v => by by_cases h : j = idx ∧ v = a <;> simp [h]
          right_inv := fun r => funext fun j => funext fun v => by by_cases h : j = idx ∧ v = a <;> simp [h] }
      have hcost_inv : ∀ r, ∀ t ≤ m, eqTestCost n B (flip r) a b t = eqTestCost n B r a b t := by
        intro r t ht; induction t with
        | zero => rfl
        | succ t' iht =>
          have hne : (⟨B - 1 - t', by omega⟩ : Fin B) ≠ idx := fun h => by
            have := congrArg Fin.val h; dsimp only [idx] at this; omega
          have hfl : ∀ v, flip r ⟨B - 1 - t', by omega⟩ v = r ⟨B - 1 - t', by omega⟩ v :=
            fun v => by simp [flip, hne]
          simp only [eqTestCost, show t' < B by omega, ↓reduceDIte, hfl]
          by_cases he : r ⟨B - 1 - t', by omega⟩ a = r ⟨B - 1 - t', by omega⟩ b
          · simp only [he, ↓reduceIte, iht (by omega)]
          · simp only [he, ↓reduceIte]
      have hpair : ∀ r : Fin B → Fin n → Bool,
          (eqTestCost n B r a b (m + 1) : ℝ) + (eqTestCost n B (flip r) a b (m + 1) : ℝ) =
            4 + (eqTestCost n B r a b m : ℝ) := fun r => by
        simp only [eqTestCost, show m < B by omega, ↓reduceDIte, hcost_inv r m le_rfl]
        have hfl_a : flip r idx a = !(r idx a) := by simp [flip]
        have hfl_b : flip r idx b = r idx b := by simp [flip, hab.symm]
        dsimp only [idx] at hfl_a hfl_b; rw [hfl_a, hfl_b]
        cases r ⟨B - 1 - m, by omega⟩ a <;> cases r ⟨B - 1 - m, by omega⟩ b <;> simp <;> ring
      have hstep : unifExpect (fun r => (eqTestCost n B r a b (m + 1) : ℝ)) =
          2 + (1 / 2 : ℝ) * unifExpect (fun r => (eqTestCost n B r a b m : ℝ)) := by
        have h2 : 2 * unifExpect (fun r => (eqTestCost n B r a b (m + 1) : ℝ)) =
            4 + unifExpect (fun r => (eqTestCost n B r a b m : ℝ)) := by
          have hbij : unifExpect (fun r => (eqTestCost n B (flip r) a b (m + 1) : ℝ)) =
              unifExpect (fun r => (eqTestCost n B r a b (m + 1) : ℝ)) := by
            unfold unifExpect; exact congrArg (· / _) (Fintype.sum_equiv flip _ _ fun _ => rfl)
          have hadd := unifExpect_add (fun r => (eqTestCost n B r a b (m + 1) : ℝ))
            (fun r => (eqTestCost n B (flip r) a b (m + 1) : ℝ))
          simp_rw [hpair] at hadd; rw [hbij, unifExpect_add, unifExpect_const] at hadd; linarith
        linarith
      rw [hstep, pow_succ]; linarith
  have hB := hgen B le_rfl
  have hnat : B ≤ 2 ^ B := by exact_mod_cast real_le_two_rpow (x := (B : ℝ)) (by positivity)
  have hreal : ((B + 1 : ℕ) : ℝ) - 4 ≤ (2 : ℝ) ^ B := by
    have : (B : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hnat
    push_cast; linarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hle : ((B + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B - 4 * (1 / 2 : ℝ) ^ B ≤ 1 := by
    rw [show ((B + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ B - 4 * (1 / 2 : ℝ) ^ B =
      (((B + 1 : ℕ) : ℝ) - 4) / (2 : ℝ) ^ B by rw [one_div, inv_pow]; ring]
    exact (div_le_one hpow).mpr hreal
  linarith

/-- Subsets of `Fin M` of cardinality at most `k`. -/
abbrev SmallFinset (M k : ℕ) := { S : Finset (Fin M) // S.card ≤ k }

/-- Monotonicity of `Nat.choose M j` for `j <= k` when `2 * k <= M`. -/
theorem choose_le_choose_of_le_half {M j k : ℕ} (hjk : j ≤ k) (hkM : 2 * k ≤ M) :
    Nat.choose M j ≤ Nat.choose M k := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk; subst hj; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hkM' : 2 * k ≤ M := by omega
      have h1 := ih hjk' hkM'
      have hstep : Nat.choose M k ≤ Nat.choose M (k + 1) := by
        have hid : (k + 1) * Nat.choose M (k + 1) = (M - k) * Nat.choose M k := by
          rw [Nat.mul_comm, Nat.choose_succ_right_eq, Nat.mul_comm]
        have hk_le : k + 1 ≤ M - k := by omega
        have hmul : (k + 1) * Nat.choose M k ≤ (k + 1) * Nat.choose M (k + 1) := by
          rw [hid]; exact Nat.mul_le_mul_right _ hk_le
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
      exact le_trans h1 hstep

/-- Cardinality of `SmallFinset (k * L) k` is at most `(k + 1) * (3 * L) ^ k` when `2 <= L`. -/
theorem card_smallFinset_le (k L : ℕ) (hL : 2 ≤ L) :
    Fintype.card (SmallFinset (k * L) k) ≤ (k + 1) * (3 * L) ^ k := by
  have hdec :
      Fintype.card (SmallFinset (k * L) k) = ∑ j ∈ Finset.range (k + 1), Nat.choose (k * L) j := by
    have heq :
        Fintype.card (SmallFinset (k * L) k) =
          (Finset.univ.filter (fun S : Finset (Fin (k * L)) => S.card ≤ k)).card := by
      rw [Fintype.card_subtype]
    rw [heq]
    have hpart :
        Finset.univ.filter (fun S : Finset (Fin (k * L)) => S.card ≤ k) =
          (Finset.range (k + 1)).biUnion
            (fun j => Finset.univ.powersetCard j) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp
    · intro a _ b _ hab; dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro S ha hb; rw [Finset.mem_powersetCard] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hdec]
  have hkM : 2 * k ≤ k * L := by nlinarith
  calc ∑ j ∈ Finset.range (k + 1), Nat.choose (k * L) j
      ≤ ∑ _j ∈ Finset.range (k + 1), Nat.choose (k * L) k := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkM
    _ = (k + 1) * Nat.choose (k * L) k := by simp [mul_comm]
    _ ≤ (k + 1) * (3 * L) ^ k := by rw [mul_comm k L]; exact Nat.mul_le_mul_left _ (choose_mul_le_three_mul_pow L k)

/-- Uniform collision probability for a uniformly random hash `h : Fin n -> Fin M`:
for `a != b`, `Pr[h a = h b] = 1 / M`. -/
theorem unifProb_hash_eq {n M : ℕ} [NeZero M] {a b : Fin n} (hab : a ≠ b) :
    unifProb (fun h : Fin n → Fin M => h a = h b) = (1 : ℝ) / (M : ℝ) := by
  have hM : 0 < M := NeZero.pos M; unfold unifProb
  let e : (Fin n → Fin M) ≃ (Fin M × Fin M × ({x : Fin n // x ≠ a ∧ x ≠ b} → Fin M)) :=
    { toFun := fun h => (h a, h b, fun x => h x.1)
      invFun := fun p x => if hx : x = a then p.1 else if hy : x = b then p.2.1 else p.2.2 ⟨x, hx, hy⟩
      left_inv := fun h => funext fun x => by
        by_cases hx : x = a
        · simp [hx]
        · by_cases hy : x = b
          · subst hy; simp [hx]
          · simp [hx, hy]
      right_inv := fun p =>
        Prod.ext (by simp) (Prod.ext (by simp [hab.symm]) (funext fun x => by simp [x.2.1, x.2.2])) }
  have hcard_eq : (Finset.univ.filter (fun h : Fin n → Fin M => h a = h b)).card =
      M * Fintype.card ({x : Fin n // x ≠ a ∧ x ≠ b} → Fin M) := by
    have hMcard : M * Fintype.card ({x : Fin n // x ≠ a ∧ x ≠ b} → Fin M) =
        Fintype.card (Fin M × ({x : Fin n // x ≠ a ∧ x ≠ b} → Fin M)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [hMcard]
    refine Finset.card_bij (fun h _ => (h a, fun x => h x.1)) (fun _ _ => Finset.mem_univ _)
      (fun h₁ h1 h₂ h2 heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases Prod.ext_iff.mp heq with ⟨ha, hr⟩
        exact e.injective (Prod.ext ha (Prod.ext (by simp only [e, Equiv.coe_fn_mk]; rw [← h1, ← h2]; exact ha) hr)))
      (fun q _ => ⟨e.symm (q.1, q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e, hab.symm]⟩,
        Prod.ext (by simp [e]) (funext fun x => by simp [e, x.2.1, x.2.2])⟩)
  have hcard_tot : Fintype.card (Fin n → Fin M) =
      M * (M * Fintype.card ({x : Fin n // x ≠ a ∧ x ≠ b} → Fin M)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hreal : ((Finset.univ.filter (fun h : Fin n → Fin M => h a = h b)).card : ℝ) * (M : ℝ) =
      (Fintype.card (Fin n → Fin M) : ℝ) := by exact_mod_cast (by rw [hcard_eq, hcard_tot]; ring : _ = _)
  have hMpos : (M : ℝ) ≠ 0 := by positivity
  have hcp : (Fintype.card (Fin n → Fin M) : ℝ) ≠ 0 := by positivity
  field_simp; linarith

private theorem unifProb_image_hit {n M : ℕ} [NeZero M] (X : Finset (Fin n)) (y : Fin n) (hy : y ∉ X) :
    unifProb (fun h : Fin n → Fin M => h y ∈ X.image h) ≤ (X.card : ℝ) / (M : ℝ) := by
  have hun : Finset.univ.filter (fun h : Fin n → Fin M => h y ∈ X.image h) ⊆
      X.biUnion (fun x => Finset.univ.filter (fun h : Fin n → Fin M => h x = h y)) := by
    intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hh
    rcases hh with ⟨x, hx, hxy⟩; exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
  have hcard : ((Finset.univ.filter (fun h : Fin n → Fin M => h y ∈ X.image h)).card : ℝ) ≤
      ∑ x ∈ X, ((Finset.univ.filter (fun h : Fin n → Fin M => h x = h y)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hun) Finset.card_biUnion_le
  calc unifProb (fun h : Fin n → Fin M => h y ∈ X.image h)
      ≤ ∑ x ∈ X, unifProb (fun h : Fin n → Fin M => h x = h y) := by
        unfold unifProb; rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ _x ∈ X, (1 : ℝ) / (M : ℝ) := Finset.sum_congr rfl fun x hx => unifProb_hash_eq (fun heq => hy (heq ▸ hx))
    _ = (X.card : ℝ) / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Uniform probability that `h2(h1(y)) in h2(h1(X))` when `y not in X` is at most
`|X| / M1 + |X| / M2`. -/
theorem unifProb_twoLevel_hash_hit {n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (X : Finset (Fin n)) (y : Fin n) (hy : y ∉ X) :
    unifProb (fun p : (Fin n → Fin M₁) × (Fin M₁ → Fin M₂) =>
      p.2 (p.1 y) ∈ X.image (fun x => p.2 (p.1 x))) ≤
      (X.card : ℝ) / (M₁ : ℝ) + (X.card : ℝ) / (M₂ : ℝ) := by
  have heq : unifProb (fun p : (Fin n → Fin M₁) × (Fin M₁ → Fin M₂) =>
        p.2 (p.1 y) ∈ X.image (fun x => p.2 (p.1 x))) =
      unifExpect (fun h₁ : Fin n → Fin M₁ =>
        unifProb (fun h₂ : Fin M₁ → Fin M₂ => h₂ (h₁ y) ∈ (X.image h₁).image h₂)) := by
    unfold unifProb unifExpect
    rw [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin M₁ → Fin M₂) : ℝ)]
    congr 1; rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    have hiff : (h₂ (h₁ y) ∈ X.image (fun x => h₂ (h₁ x))) ↔ (h₂ (h₁ y) ∈ (X.image h₁).image h₂) := by
      simp [Finset.image_image]
    by_cases h : h₂ (h₁ y) ∈ X.image (fun x => h₂ (h₁ x))
    · simp only [h, hiff.mp h, ↓reduceIte]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]
  rw [heq]
  have hpw : ∀ h₁ : Fin n → Fin M₁,
      unifProb (fun h₂ : Fin M₁ → Fin M₂ => h₂ (h₁ y) ∈ (X.image h₁).image h₂) ≤
        (if h₁ y ∈ X.image h₁ then (1 : ℝ) else 0) + (X.card : ℝ) / (M₂ : ℝ) := fun h₁ => by
    by_cases h1 : h₁ y ∈ X.image h₁
    · simp only [h1, ↓reduceIte]; exact le_add_of_le_of_nonneg (unifProb_bounds _).2 (by positivity)
    · simp only [h1, ↓reduceIte, zero_add]
      refine le_trans (unifProb_image_hit (M := M₂) (X.image h₁) (h₁ y) h1) ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_image_le) (by positivity)
  calc unifExpect (fun h₁ : Fin n → Fin M₁ =>
          unifProb (fun h₂ : Fin M₁ → Fin M₂ => h₂ (h₁ y) ∈ (X.image h₁).image h₂))
      ≤ unifExpect (fun h₁ : Fin n → Fin M₁ =>
          (if h₁ y ∈ X.image h₁ then (1 : ℝ) else 0) + (X.card : ℝ) / (M₂ : ℝ)) :=
        unifExpect_le_of_le hpw
    _ = unifProb (fun h₁ : Fin n → Fin M₁ => h₁ y ∈ X.image h₁) + (X.card : ℝ) / (M₂ : ℝ) := by
        rw [unifExpect_add, unifExpect_ite_prob (fun h₁ : Fin n → Fin M₁ => h₁ y ∈ X.image h₁) 1,
          one_mul, unifExpect_const]
    _ ≤ (X.card : ℝ) / (M₁ : ℝ) + (X.card : ℝ) / (M₂ : ℝ) := add_le_add (unifProb_image_hit (M := M₁) X y hy) le_rfl

/-- Marginal expectation over a single coordinate of a finite function space `iota -> Omega`. -/
theorem unifExpect_coord {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (i₀ : ι) (f : Ω → ℝ) :
    unifExpect (fun g : ι → Ω => f (g i₀)) = unifExpect f := by
  let rest := { i : ι // i ≠ i₀ } → Ω
  let e : (ι → Ω) ≃ Ω × rest :=
    { toFun := fun g => (g i₀, fun i => g i.1)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun g => by
        funext i
        by_cases h : i = i₀
        · simp [h]
        · simp [h]
      right_inv := fun p => Prod.ext (by simp) (by
        funext i
        simp [i.2]) }
  unfold unifExpect
  have hsum :
      ∑ g : ι → Ω, f (g i₀) = (∑ x : Ω, f x) * (Fintype.card rest : ℝ) := by
    have h1 : ∑ g : ι → Ω, f (g i₀) = ∑ p : Ω × rest, f p.1 := Fintype.sum_equiv e _ (fun p => f p.1) fun g => rfl
    rw [h1, Fintype.sum_prod_type]; simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [← Finset.sum_mul]
  have hcard : (Fintype.card (ι → Ω) : ℝ) = (Fintype.card Ω : ℝ) * (Fintype.card rest : ℝ) := by
    have hc := Fintype.card_congr e; rw [hc, Fintype.card_prod, Nat.cast_mul]
  rw [hsum, hcard]
  have hcr : (Fintype.card rest : ℝ) ≠ 0 := by positivity
  field_simp

/-- Worst-case equality test cost when both inputs agree (`a = b`): at most `3 * B + 1`. -/
theorem eqTestCost_eq_le (n B : ℕ) (rHash : Fin B → Fin n → Bool) (a : Fin n) :
    ∀ m : ℕ, m ≤ B → eqTestCost n B rHash a a m ≤ 2 * m + (B + 1)
  | 0, _ => by simp [eqTestCost]
  | m + 1, hm => by
      have hlt : m < B := by omega
      have ih := eqTestCost_eq_le n B rHash a m (by omega); simp only [eqTestCost, hlt, ↓reduceDIte, ↓reduceIte]
      omega

/-- Explicit cast wrapper on the remaining-stages index of `OnlineProtoTree`. -/
def OnlineProtoTree.castRem {X_t Y_t Out : Type} {s r₁ r₂ : ℕ} (h : r₁ = r₂)
    (t : OnlineProtoTree X_t Y_t Out s r₁) : OnlineProtoTree X_t Y_t Out s r₂ := h ▸ t
/-- `evalList` is invariant under casting the remaining-stage index. -/
theorem OnlineProtoTree.evalList_castRem {X_t Y_t Out : Type} {s r₁ r₂ : ℕ} (h : r₁ = r₂)
    (t : OnlineProtoTree X_t Y_t Out s r₁) (x : X_t) (y : Fin (s + r₂) → Y_t) :
    (t.castRem h).evalList x y = t.evalList x (fun i => y ⟨i.1, by omega⟩) := by subst h; rfl
/-- `totalCost` is invariant under casting the remaining-stage index. -/
theorem OnlineProtoTree.totalCost_castRem {X_t Y_t Out : Type} {s r₁ r₂ : ℕ} (h : r₁ = r₂)
    (t : OnlineProtoTree X_t Y_t Out s r₁) (x : X_t) (y : Fin (s + r₂) → Y_t) :
    (t.castRem h).totalCost x y = t.totalCost x (fun i => y ⟨i.1, by omega⟩) := by subst h; rfl

/-- Public coin type for the `OSI` protocol (`Lemma 4.2`). -/
abbrev OSIRandCoin (n k : ℕ) :=
  (Fin n → Fin (k * k)) ×
  (Fin (k * k) → Fin (k * Nat.clog 2 k)) ×
  (Fin k → Fin k → Fin (Nat.clog 2 n) → Fin n → Bool)

/-- Multiplicity count of stage hits `{ s : Fin k | y s in X }`. -/
def osiHits {n k : ℕ} (X : OSISubset n k) (y : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter fun s : Fin k => y s ∈ X.1).card

/-- When `y : Fin k -> Fin n` is injective, `osiHits X y = |(X cap image y)|`. -/
theorem osiHits_eq_card_inter_of_injective {n k : ℕ} (X : OSISubset n k) {y : Fin k → Fin n}
    (hinj : Function.Injective y) :
    osiHits X y = (X.1 ∩ Finset.univ.image y).card := by
  unfold osiHits
  refine Finset.card_bij (fun s _ => y s)
    (fun _ hs => Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hs).2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (fun _ _ _ _ h => hinj h) ?_
  intro z hz
  rcases Finset.mem_inter.mp hz with ⟨hzX, hzim⟩
  rcases Finset.mem_image.mp hzim with ⟨s, _, rfl⟩; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩, rfl⟩

/-- Helper stage-loop inside `osiUpperProto` scanning matching `X` candidates in `idx .. k - 1`. -/
noncomputable def osiStageLoop {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k)
    (r : OSIRandCoin n k) (s rem : ℕ) (hs : s < k) (b₁ : ℕ)
    (next : OnlineProtoTree (OSISubset n k) (Fin n) Bool (s + 1) rem) :
    (idx remLoop : ℕ) → OnlineProtoTree (OSISubset n k) (Fin n) Bool s (rem + 1)
  | _, 0 => .stageDone (fun _ => false) next
  | idx, remLoop + 1 =>
      if hidx : idx < k then
        let matchesFn : OSISubset n k → List (Fin n) := fun X =>
          ((X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·))
        .alice (fun X _ => decide (idx < (matchesFn X).length))
          (.stageDone (fun _ => false) next)
          (eqTestOnline n (Nat.clog 2 n) (r.2.2 ⟨s, hs⟩ ⟨idx, hidx⟩)
            (fun X _ => (matchesFn X).getD idx ⟨0, hn⟩)
            (fun ys => ys ⟨s, Nat.lt_succ_self s⟩)
            (fun eqRes =>
              if eqRes then .stageDone (fun _ => true) next
              else osiStageLoop hn hk r s rem hs b₁ next (idx + 1) remLoop)
            (Nat.clog 2 n))
      else .stageDone (fun _ => false) next

/-- Recursive stage builder for `osiUpperProto` over stages `s .. k - 1`. -/
noncomputable def osiStagesFrom {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k)
    (r : OSIRandCoin n k) (Sdec : Finset (Fin (k * Nat.clog 2 k))) :
    (s rem : ℕ) → s + rem = k → OnlineProtoTree (OSISubset n k) (Fin n) Bool s rem
  | _, 0, _ => .done
  | s, rem + 1, hsum =>
      let hs : s < k := by omega
      let next := osiStagesFrom hn hk r Sdec (s + 1) rem (by omega)
      .bob (fun ys => decide (r.2.1 (r.1 (ys ⟨s, Nat.lt_succ_self s⟩)) ∈ Sdec))
        (.stageDone (fun _ => false) next)
        (bobSendNat (Nat.clog 2 (k * k)) 0
          (fun ys => (r.1 (ys ⟨s, Nat.lt_succ_self s⟩)).1)
          fun b₁ => osiStageLoop hn hk r s rem hs b₁ next 0 k)

/-- Explicit zero-error `OSI` protocol (`Lemma 4.2`) achieving expected cost
`O(k log log k + |X cap Y| log n)`. -/
noncomputable def osiUpperProto (n k : ℕ) (hk : 3 ≤ k) (hn : k * k ≤ n) :
    RandOnlineProto (OSIRandCoin n k) (OSISubset n k) (Fin n) Bool k := fun r =>
  let M₂ := k * Nat.clog 2 k
  let L_hash := Nat.clog 2 (Fintype.card (SmallFinset M₂ k))
  let eSub := Fintype.equivFin (SmallFinset M₂ k)
  have hn_pos : 0 < n := by nlinarith
  have hk_eq : (k - 1) + 1 = k := by omega
  OnlineProtoTree.castRem hk_eq
    (aliceSendNat L_hash 0
      (fun X _ =>
        let S : Finset (Fin M₂) := X.1.image (fun x => r.2.1 (r.1 x))
        (eSub ⟨S, le_trans Finset.card_image_le (le_of_eq X.2)⟩).1)
      fun code =>
        let Sdec : Finset (Fin M₂) :=
          if hc : code < Fintype.card (SmallFinset M₂ k) then (eSub.symm ⟨code, hc⟩).1 else ∅
        osiStagesFrom hn_pos hk r Sdec 0 ((k - 1) + 1) (by omega))

/-- Explicit deterministic cost upper bound on `osiStageLoop` from index `idx`. -/
noncomputable def osiLoopCostBound {n k : ℕ} (r : OSIRandCoin n k)
    (s : ℕ) (hs : s < k) (b₁ : ℕ) (X : OSISubset n k) (y_s : Fin n) (idx : ℕ) : ℕ :=
  let L := (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)
  have hlen : L.length ≤ k := by
    calc L.length = (X.1.filter (fun x => (r.1 x).1 = b₁)).card := Finset.length_sort _
      _ ≤ X.1.card := Finset.card_filter_le _ _
      _ = k := X.2
  1 + ∑ j ∈ Finset.univ.filter (fun j : Fin L.length => idx ≤ j.1),
    (1 + if L[j.1] = y_s then 3 * Nat.clog 2 n + 1
      else eqTestCost n (Nat.clog 2 n) (r.2.2 ⟨s, hs⟩ ⟨j.1, lt_of_lt_of_le j.isLt hlen⟩)
        L[j.1] y_s (Nat.clog 2 n))

/-- Splitting `osiLoopCostBound` at index `idx < L.length`. -/
theorem osiLoopCostBound_step {n k : ℕ} (r : OSIRandCoin n k)
    (s : ℕ) (hs : s < k) (b₁ : ℕ) (X : OSISubset n k) (y_s : Fin n) (idx : ℕ)
    (hidxL : idx < ((X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)).length) :
    let L := (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)
    have hlen : L.length ≤ k := by
      calc L.length = (X.1.filter (fun x => (r.1 x).1 = b₁)).card := Finset.length_sort _
        _ ≤ X.1.card := Finset.card_filter_le _ _
        _ = k := X.2
    osiLoopCostBound r s hs b₁ X y_s idx =
      (1 + if L[idx] = y_s then 3 * Nat.clog 2 n + 1
        else eqTestCost n (Nat.clog 2 n) (r.2.2 ⟨s, hs⟩ ⟨idx, lt_of_lt_of_le hidxL hlen⟩)
          L[idx] y_s (Nat.clog 2 n)) +
      osiLoopCostBound r s hs b₁ X y_s (idx + 1) := by
  dsimp only [osiLoopCostBound]; set L := (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)
  have hpart :
      Finset.univ.filter (fun j : Fin L.length => idx ≤ j.1) =
        insert ⟨idx, hidxL⟩ (Finset.univ.filter (fun j : Fin L.length => idx + 1 ≤ j.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hpart, Finset.sum_insert (by simp)]; dsimp only; ring

/-- Exact evaluation and cost bound for `osiStageLoop`. -/
theorem osiStageLoop_eval_and_cost {n k : ℕ} (hn : 0 < n) (hn_pow : n ≤ 2 ^ Nat.clog 2 n)
    (hk : 3 ≤ k) (r : OSIRandCoin n k) (s rem : ℕ) (hs : s < k) (b₁ : ℕ)
    (next : OnlineProtoTree (OSISubset n k) (Fin n) Bool (s + 1) rem)
    (X : OSISubset n k) (y : Fin (s + (rem + 1)) → Fin n) :
    ∀ idx remLoop : ℕ, idx + remLoop = k →
      (∀ j < idx, ∀ hx : j < ((X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)).length,
        ((X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·))[j] ≠ y ⟨s, by omega⟩) →
      (osiStageLoop hn hk r s rem hs b₁ next idx remLoop).evalList X y =
        decide (y ⟨s, by omega⟩ ∈ X.1.filter (fun x => (r.1 x).1 = b₁)) ::
          next.evalList X (fun i => y ⟨i.1, by omega⟩) ∧
      (osiStageLoop hn hk r s rem hs b₁ next idx remLoop).totalCost X y ≤
        osiLoopCostBound r s hs b₁ X (y ⟨s, by omega⟩) idx + next.totalCost X (fun i => y ⟨i.1, by omega⟩) := by
  intro idx remLoop hrem hbefore
  induction remLoop generalizing idx with
  | zero =>
    have hidx_eq : idx = k := by omega
    subst idx; set L := (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)
    have hlen : L.length ≤ k := by
      calc L.length = (X.1.filter (fun x => (r.1 x).1 = b₁)).card := Finset.length_sort _
        _ ≤ X.1.card := Finset.card_filter_le _ _
        _ = k := X.2
    have hnotin : y ⟨s, by omega⟩ ∉ X.1.filter (fun x => (r.1 x).1 = b₁) := fun hm => by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hm)
      exact hbefore j (lt_of_lt_of_le hj hlen) hj hget
    simp only [osiStageLoop, OnlineProtoTree.evalList, OnlineProtoTree.totalCost, decide_eq_false hnotin]
    refine ⟨trivial, ?_⟩
    unfold osiLoopCostBound; omega
  | succ remLoop ih =>
    have hidx_k : idx < k := by omega
    set L := (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)
    have hlen : L.length ≤ k := by
      calc L.length = (X.1.filter (fun x => (r.1 x).1 = b₁)).card := Finset.length_sort _
        _ ≤ X.1.card := Finset.card_filter_le _ _
        _ = k := X.2
    simp only [osiStageLoop, hidx_k, ↓reduceDIte, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    by_cases hidxL : idx < L.length
    · have hdec : decide (idx < L.length) = true := decide_eq_true hidxL
      have hLdef : (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·) = L := rfl; simp only [hLdef, hdec, ↓reduceIte]
      have hspec := eqTestOnline_spec n (Nat.clog 2 n) hn_pow (r.2.2 ⟨s, hs⟩ ⟨idx, hidx_k⟩)
        (fun X' _ => ((X'.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·)).getD idx ⟨0, hn⟩)
        (fun ys => ys ⟨s, Nat.lt_succ_self s⟩)
        (fun eqRes => if eqRes then .stageDone (fun _ => true) next
          else osiStageLoop hn hk r s rem hs b₁ next (idx + 1) remLoop)
        X y (Nat.clog 2 n)
      dsimp only at hspec
      have hget : L.getD idx ⟨0, hn⟩ = L[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxL, Option.getD_some]
      have hy_eq : (takePrefix (s + 1) (by omega) y) ⟨s, Nat.lt_succ_self s⟩ = y ⟨s, by omega⟩ := rfl
      rw [hget, hy_eq] at hspec; rw [hspec.1, hspec.2]
      have hsplit := osiLoopCostBound_step r s hs b₁ X (y ⟨s, by omega⟩) idx hidxL; dsimp only at hsplit
      by_cases hhit : L[idx] = y ⟨s, by omega⟩
      · have hmem : y ⟨s, by omega⟩ ∈ X.1.filter (fun x => (r.1 x).1 = b₁) := by
          rw [← Finset.mem_sort (· ≤ ·), ← hhit]; exact List.getElem_mem hidxL
        have heq_le := eqTestCost_eq_le n (Nat.clog 2 n) (r.2.2 ⟨s, hs⟩ ⟨idx, hidx_k⟩)
          (y ⟨s, by omega⟩) (Nat.clog 2 n) le_rfl
        simp only [decide_eq_true hmem, hhit]
        refine ⟨rfl, ?_⟩
        simp only [decide_true, ↓reduceIte, OnlineProtoTree.totalCost]
        rw [hsplit]; simp only [hLdef, hhit, ↓reduceIte]; omega
      · have hbefore' : ∀ j < idx + 1, ∀ hx : j < L.length, L[j] ≠ y ⟨s, by omega⟩ := by
          intro j hj hx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · exact hbefore j hjlt hx
          · exact hhit
        obtain ⟨ih_eval, ih_cost⟩ := ih (idx + 1) (by omega) hbefore'
        simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih_eval, ?_⟩
        rw [hsplit]; simp only [hLdef, hhit, ↓reduceIte]; omega
    · have hnotin : y ⟨s, by omega⟩ ∉ X.1.filter (fun x => (r.1 x).1 = b₁) := fun hm => by
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hm)
        exact hbefore j (lt_of_lt_of_le hj (Nat.le_of_not_lt hidxL)) hj hget
      have hLdef : (X.1.filter (fun x => (r.1 x).1 = b₁)).sort (· ≤ ·) = L := rfl
      simp only [hLdef, decide_eq_false hidxL, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnotin]
      refine ⟨trivial, ?_⟩
      have h1 : 1 ≤ osiLoopCostBound r s hs b₁ X (y ⟨s, by omega⟩) idx := by
        unfold osiLoopCostBound; exact Nat.le_add_right 1 _
      exact Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_refl _)

/-- Exact stage-sum helper for `osiStagesFrom` cost bounds. -/
noncomputable def osiStagesCostSum {n k : ℕ} (r : OSIRandCoin n k)
    (Sdec : Finset (Fin (k * Nat.clog 2 k))) (X : OSISubset n k)
    (s rem : ℕ) (hsum : s + rem = k) (y : Fin (s + rem) → Fin n) : ℕ :=
  ∑ i : Fin rem,
    let y_i := y ⟨s + i.1, by omega⟩
    let hlt : s + i.1 < k := by omega
    1 + if r.2.1 (r.1 y_i) ∈ Sdec then
      Nat.clog 2 (k * k) + osiLoopCostBound r (s + i.1) hlt (r.1 y_i).1 X y_i 0
    else 0

/-- Peel off the first stage from `osiStagesCostSum`. -/
theorem osiStagesCostSum_succ {n k : ℕ} (r : OSIRandCoin n k)
    (Sdec : Finset (Fin (k * Nat.clog 2 k))) (X : OSISubset n k)
    (s rem : ℕ) (hsum : s + (rem + 1) = k) (y : Fin (s + (rem + 1)) → Fin n) :
    osiStagesCostSum r Sdec X s (rem + 1) hsum y =
      (1 + if r.2.1 (r.1 (y ⟨s, by omega⟩)) ∈ Sdec then
        Nat.clog 2 (k * k) + osiLoopCostBound r s (by omega) (r.1 (y ⟨s, by omega⟩)).1 X (y ⟨s, by omega⟩) 0
      else 0) +
      osiStagesCostSum r Sdec X (s + 1) rem (by omega) (fun i => y ⟨i.1, by omega⟩) := by
  unfold osiStagesCostSum; rw [Fin.sum_univ_succ]
  have hhead :
      (1 + if r.2.1 (r.1 (y ⟨s + (0 : Fin (rem + 1)).1, by omega⟩)) ∈ Sdec then
        Nat.clog 2 (k * k) + osiLoopCostBound r (s + (0 : Fin (rem + 1)).1) (by omega)
          (r.1 (y ⟨s + (0 : Fin (rem + 1)).1, by omega⟩)).1 X
          (y ⟨s + (0 : Fin (rem + 1)).1, by omega⟩) 0
      else 0) =
      (1 + if r.2.1 (r.1 (y ⟨s, by omega⟩)) ∈ Sdec then
        Nat.clog 2 (k * k) + osiLoopCostBound r s (by omega)
          (r.1 (y ⟨s, by omega⟩)).1 X (y ⟨s, by omega⟩) 0
      else 0) := by
    have hidx0 : (⟨s + (0 : Fin (rem + 1)).1, by omega⟩ : Fin (s + (rem + 1))) = ⟨s, by omega⟩ := Fin.ext (by simp)
    have hs0 : s + (0 : Fin (rem + 1)).1 = s := by simp
    simp only [hs0]
  refine congrArg₂ (· + ·) hhead (Finset.sum_congr rfl fun i _ => ?_)
  have hidx : (⟨s + (Fin.succ i).1, by omega⟩ : Fin (s + (rem + 1))) = ⟨s + 1 + i.1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_succ]; omega)
  have hs' : s + (Fin.succ i).1 = s + 1 + i.1 := by simp [Fin.val_succ]; omega
  simp only [hidx]; congr 1; simp_rw [hs']

/-- Exact zero-error correctness and per-stage cost bound for `osiStagesFrom`
when `Sdec = X.1.image (fun x => r.2.1 (r.1 x))`. -/
theorem osiStagesFrom_eval_and_cost {n k : ℕ} (hn : 0 < n) (hn_pow : n ≤ 2 ^ Nat.clog 2 n)
    (hk : 3 ≤ k) (hk2_pow : k * k ≤ 2 ^ Nat.clog 2 (k * k))
    (r : OSIRandCoin n k) (X : OSISubset n k) (Sdec : Finset (Fin (k * Nat.clog 2 k)))
    (hS : Sdec = X.1.image (fun x => r.2.1 (r.1 x))) :
    ∀ (s rem : ℕ) (hsum : s + rem = k) (y : Fin (s + rem) → Fin n),
      (osiStagesFrom hn hk r Sdec s rem hsum).evalList X y =
        List.ofFn (fun i : Fin rem => decide (y ⟨s + i.1, by omega⟩ ∈ X.1)) ∧
      (osiStagesFrom hn hk r Sdec s rem hsum).totalCost X y ≤ osiStagesCostSum r Sdec X s rem hsum y := by
  intro s rem
  induction rem generalizing s with
  | zero => intro hsum y; simp [osiStagesFrom, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
  | succ rem ih =>
    intro hsum y
    have hs : s < k := by omega
    set y_s := y ⟨s, by omega⟩
    have ihNext := ih (s + 1) (by omega) (fun i => y ⟨i.1, by omega⟩)
    simp only [osiStagesFrom, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    have hys_tp : (takePrefix (s + 1) (by omega) y) ⟨s, Nat.lt_succ_self s⟩ = y_s := rfl; rw [hys_tp]
    rw [osiStagesCostSum_succ]
    by_cases hhit : r.2.1 (r.1 y_s) ∈ Sdec
    · simp only [decide_eq_true hhit, ↓reduceIte]
      have hsend := bobSendNat_spec (Nat.clog 2 (k * k))
        (fun ys => (r.1 (ys ⟨s, Nat.lt_succ_self s⟩)).1)
        (fun b₁ => osiStageLoop hn hk r s rem hs b₁ (osiStagesFrom hn hk r Sdec (s + 1) rem (by omega)) 0 k)
        X y (lt_of_lt_of_le (r.1 y_s).isLt hk2_pow)
      dsimp only at hsend; rw [hys_tp] at hsend; rw [hsend.1, hsend.2]
      have hloop := osiStageLoop_eval_and_cost hn hn_pow hk r s rem hs (r.1 y_s).1
        (osiStagesFrom hn hk r Sdec (s + 1) rem (by omega)) X y 0 k (zero_add k)
        (fun j hj => False.elim (Nat.not_lt_zero j hj))
      have hmem_iff : (y_s ∈ X.1.filter (fun x => (r.1 x).1 = (r.1 y_s).1)) ↔ y_s ∈ X.1 := by simp [Finset.mem_filter]
      rw [hloop.1, ihNext.1]
      refine ⟨?_, ?_⟩
      · rw [List.ofFn_succ]; congr 1
        · simp [y_s, hmem_iff]
        · refine List.ext_getElem (by simp) fun i _ _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
      · have hcost0 := hloop.2; have hcostN := ihNext.2; dsimp only [y_s] at hcost0 hhit
        simp only [hhit, ↓reduceIte]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hcost0 _) 1)
          (by have := Nat.add_le_add_left hcostN (1 + (Nat.clog 2 (k * k) +
            osiLoopCostBound r s hs (r.1 (y ⟨s, by omega⟩)).1 X (y ⟨s, by omega⟩) 0)); omega)
    · have hnotin : y_s ∉ X.1 := fun hm => hhit (hS ▸ Finset.mem_image_of_mem _ hm)
      simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte, ihNext.1]
      refine ⟨?_, ?_⟩
      · rw [List.ofFn_succ]; congr 1
        · simp [y_s, hnotin]
        · refine List.ext_getElem (by simp) fun i _ _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
      · have hcostN := ihNext.2; dsimp only [y_s] at hhit
        simp only [hhit, ↓reduceIte, add_zero]; exact Nat.add_le_add_left hcostN 1

/-- **Exact zero-error correctness of `osiUpperProto` (`Lemma 4.2`).** -/
theorem osiUpperProto_correct {n k : ℕ} (hk : 3 ≤ k) (hn : k * k ≤ n)
    (r : OSIRandCoin n k) (X : OSISubset n k) (y : Fin k → Fin n) :
    (osiUpperProto n k hk hn r).evalList X (fun i => y ⟨i.1, by omega⟩) =
      List.ofFn (fun s : Fin k => decide (y s ∈ X.1)) := by
  have hn_pos : 0 < n := by nlinarith
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hk2_pow : k * k ≤ 2 ^ Nat.clog 2 (k * k) := Nat.le_pow_clog (by decide) (k * k)
  unfold osiUpperProto; dsimp only; set M₂ := k * Nat.clog 2 k
  set L_hash := Nat.clog 2 (Fintype.card (SmallFinset M₂ k)); set eSub := Fintype.equivFin (SmallFinset M₂ k)
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [OnlineProtoTree.evalList_castRem]; set S : Finset (Fin M₂) := X.1.image (fun x => r.2.1 (r.1 x))
  have hcard : S.card ≤ k := le_trans Finset.card_image_le (le_of_eq X.2)
  have hsend := aliceSendNat_spec L_hash
    (fun X' _ => (eSub ⟨X'.1.image (fun x => r.2.1 (r.1 x)), le_trans Finset.card_image_le (le_of_eq X'.2)⟩).1)
    (fun code => osiStagesFrom hn_pos hk r
      (if hc : code < Fintype.card (SmallFinset M₂ k) then (eSub.symm ⟨code, hc⟩).1 else ∅)
      0 ((k - 1) + 1) (by omega))
    X (fun i => y ⟨i.1, by omega⟩)
    (lt_of_lt_of_le (eSub ⟨S, hcard⟩).isLt (Nat.le_pow_clog (by decide) _))
  dsimp only at hsend; rw [hsend.1]
  have hlt_c : (eSub ⟨S, hcard⟩).1 < Fintype.card (SmallFinset M₂ k) := (eSub ⟨S, hcard⟩).isLt
  have hSdec :
      (if hc : (eSub ⟨S, hcard⟩).1 < Fintype.card (SmallFinset M₂ k) then
        (eSub.symm ⟨(eSub ⟨S, hcard⟩).1, hc⟩).1 else ∅) = S := by
    simp only [hlt_c, ↓reduceDIte]
    have hfin : (⟨(eSub ⟨S, hcard⟩).1, hlt_c⟩ : Fin (Fintype.card (SmallFinset M₂ k))) =
        eSub ⟨S, hcard⟩ := Fin.ext rfl
    rw [hfin, eSub.symm_apply_apply]
  have hstages := osiStagesFrom_eval_and_cost hn_pos hn_pow hk hk2_pow r X S rfl
    0 ((k - 1) + 1) (by omega) (fun i => y ⟨i.1, by omega⟩)
  dsimp only at hstages; rw [hSdec, hstages.1]
  refine List.ext_getElem (by simp; exact hk_eq) fun i hi _ => ?_
  simp only [List.getElem_ofFn, Nat.zero_add]

/-- Bound on `L_hash = Nat.clog 2 |SmallFinset (k * clog 2 k) k|` for `3 <= k`:
at most `4 * k * Nat.clog 2 (Nat.clog 2 k)`. -/
theorem osi_hash_bits_le {k : ℕ} (hk : 3 ≤ k) :
    Nat.clog 2 (Fintype.card (SmallFinset (k * Nat.clog 2 k) k)) ≤ 4 * k * Nat.clog 2 (Nat.clog 2 k) := by
  have hc1 : 2 ≤ Nat.clog 2 k := by
    by_contra hlt
    have hp := Nat.le_pow_clog (b := 2) (by decide) k
    have h2 : 2 ^ Nat.clog 2 k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega); norm_num at h2; omega
  have hc2 : 1 ≤ Nat.clog 2 (Nat.clog 2 k) := by
    by_contra h0
    have hp := Nat.le_pow_clog (b := 2) (by decide) (Nat.clog 2 k)
    have h2 : Nat.clog 2 (Nat.clog 2 k) = 0 := by omega
    rw [h2, pow_zero] at hp; omega
  have hcard := card_smallFinset_le k (Nat.clog 2 k) hc1
  have h3c : 3 * Nat.clog 2 k ≤ 2 ^ (Nat.clog 2 (Nat.clog 2 k) + 2) := by
    have hp := Nat.le_pow_clog (b := 2) (by decide) (Nat.clog 2 k)
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]; nlinarith
  have hk1 : k + 1 ≤ 2 ^ k := by
    have hr := real_le_two_rpow (x := ((k - 1 : ℕ) : ℝ)) (by positivity); rw [Real.rpow_natCast] at hr
    have hnat : k - 1 ≤ 2 ^ (k - 1) := by exact_mod_cast hr
    have h2 : 2 * (k - 1) ≤ 2 ^ k := by
      calc 2 * (k - 1) ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 hnat
        _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ, Nat.mul_comm]
        _ = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hpow_tot : (k + 1) * (3 * Nat.clog 2 k) ^ k ≤ 2 ^ (k * (Nat.clog 2 (Nat.clog 2 k) + 3)) := by
    calc (k + 1) * (3 * Nat.clog 2 k) ^ k
        ≤ 2 ^ k * (2 ^ (Nat.clog 2 (Nat.clog 2 k) + 2)) ^ k := Nat.mul_le_mul hk1 (Nat.pow_le_pow_left h3c k)
      _ = 2 ^ (k * (Nat.clog 2 (Nat.clog 2 k) + 3)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hclog_le : Nat.clog 2 (Fintype.card (SmallFinset (k * Nat.clog 2 k) k)) ≤
      (Nat.clog 2 (Nat.clog 2 k) + 3) * k := by
    rw [Nat.mul_comm _ k]; exact Nat.clog_le_of_le_pow (le_trans hcard hpow_tot)
  have h4 : (Nat.clog 2 (Nat.clog 2 k) + 3) * k ≤ 4 * k * Nat.clog 2 (Nat.clog 2 k) := by
    calc (Nat.clog 2 (Nat.clog 2 k) + 3) * k ≤ (4 * Nat.clog 2 (Nat.clog 2 k)) * k :=
          Nat.mul_le_mul_right k (by omega)
      _ = 4 * k * Nat.clog 2 (Nat.clog 2 k) := by ring
  exact le_trans hclog_le h4

/-- Real upper bound on `Nat.clog 2 m`: `Nat.clog 2 m <= (3 / 2) * Real.log m + 1` for `1 <= m`. -/
theorem nat_clog_two_le_real_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ (3 / 2 : ℝ) * Real.log (m : ℝ) + 1 := by
  by_cases hm1 : m = 1
  · subst hm1; simp [Real.log_one]
  · have hm2 : 2 ≤ m := by omega
    have hc_pos : 1 ≤ Nat.clog 2 m := by
      by_contra h0
      have hp := Nat.le_pow_clog (b := 2) (by decide) m
      have hz : Nat.clog 2 m = 0 := by omega
      rw [hz, pow_zero] at hp; omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle
      have hclog : Nat.clog 2 m ≤ Nat.clog 2 m - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_not_lt hle)
      omega
    have hreal : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (m : ℝ) := by
      have hlog := Real.log_lt_log (by positivity) (by exact_mod_cast hlt : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < m)
      push_cast at hlog; rwa [Real.log_pow] at hlog
    rw [Nat.cast_sub hc_pos, Nat.cast_one] at hreal; have hlog2 := log_two_bounds.1
    have hm_pos : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm); nlinarith

/-- Deterministic bound on `osiLoopCostBound ... 0` averaged over `r.2.2`. -/
theorem osiStageLoop_expect_r3 {n k : ℕ} (hk : 3 ≤ k) (hn : k * k ≤ n)
    (r12 : (Fin n → Fin (k * k)) × (Fin (k * k) → Fin (k * Nat.clog 2 k)))
    (s : Fin k) (X : OSISubset n k) (y_s : Fin n) :
    unifExpect (fun r3 : Fin k → Fin k → Fin (Nat.clog 2 n) → Fin n → Bool =>
      (osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0 : ℝ)) ≤
      1 + (if y_s ∈ X.1 then (3 * (Nat.clog 2 n : ℝ) + 2) else 0) +
        6 * ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ) := by
  have hn_pos : 0 < n := by nlinarith
  set L := (X.1.filter (fun x => (r12.1 x).1 = (r12.1 y_s).1)).sort (· ≤ ·)
  have hlen : L.length ≤ k := by
    calc L.length = (X.1.filter (fun x => (r12.1 x).1 = (r12.1 y_s).1)).card := Finset.length_sort _
      _ ≤ X.1.card := Finset.card_filter_le _ _
      _ = k := X.2
  have hfn_eq : ∀ r3 : Fin k → Fin k → Fin (Nat.clog 2 n) → Fin n → Bool,
      (osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0 : ℝ) =
      1 + ∑ j : Fin L.length,
        (1 + if L[j.1] = y_s then (3 * (Nat.clog 2 n : ℝ) + 1)
          else (eqTestCost n (Nat.clog 2 n) (r3 s ⟨j.1, lt_of_lt_of_le j.isLt hlen⟩)
            L[j.1] y_s (Nat.clog 2 n) : ℝ)) := by
    intro r3; dsimp only [osiLoopCostBound]
    have hfilt : Finset.univ.filter (fun j : Fin L.length => 0 ≤ j.1) = Finset.univ := by ext j; simp
    rw [hfilt]; push_cast; rfl
  simp_rw [hfn_eq]; rw [unifExpect_add, unifExpect_const, unifExpect_sum]
  have hterm : ∀ j : Fin L.length,
      unifExpect (fun r3 : Fin k → Fin k → Fin (Nat.clog 2 n) → Fin n → Bool =>
        (1 : ℝ) + if L[j.1] = y_s then 3 * (Nat.clog 2 n : ℝ) + 1
          else (eqTestCost n (Nat.clog 2 n) (r3 s ⟨j.1, lt_of_lt_of_le j.isLt hlen⟩)
            L[j.1] y_s (Nat.clog 2 n) : ℝ)) ≤
        if L[j.1] = y_s then 3 * (Nat.clog 2 n : ℝ) + 2 else 6 := by
    intro j; by_cases hhit : L[j.1] = y_s
    · simp only [hhit, ↓reduceIte]; rw [unifExpect_const]; linarith
    · simp only [hhit, ↓reduceIte]; rw [unifExpect_add, unifExpect_const]
      rw [unifExpect_coord (ι := Fin k) s (fun rS : Fin k → Fin (Nat.clog 2 n) → Fin n → Bool =>
        (eqTestCost n (Nat.clog 2 n) (rS ⟨j.1, lt_of_lt_of_le j.isLt hlen⟩) L[j.1] y_s (Nat.clog 2 n) : ℝ))]
      rw [unifExpect_coord (ι := Fin k) ⟨j.1, lt_of_lt_of_le j.isLt hlen⟩
        (fun hHash : Fin (Nat.clog 2 n) → Fin n → Bool =>
          (eqTestCost n (Nat.clog 2 n) hHash L[j.1] y_s (Nat.clog 2 n) : ℝ))]
      have hb := eqTestCost_expect_ne (B := Nat.clog 2 n) hn_pos hhit; linarith
  have hsum_le :
      (∑ j : Fin L.length, unifExpect (fun r3 : Fin k → Fin k → Fin (Nat.clog 2 n) → Fin n → Bool =>
        (1 : ℝ) + if L[j.1] = y_s then 3 * (Nat.clog 2 n : ℝ) + 1
          else (eqTestCost n (Nat.clog 2 n) (r3 s ⟨j.1, lt_of_lt_of_le j.isLt hlen⟩)
            L[j.1] y_s (Nat.clog 2 n) : ℝ))) ≤
      (∑ j : Fin L.length, if L[j.1] = y_s then 3 * (Nat.clog 2 n : ℝ) + 2 else 0) +
      (∑ j : Fin L.length, if L[j.1] = y_s then (0 : ℝ) else 6) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => le_trans (hterm j) (by split_ifs <;> linarith)
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hhit_sum :
      (∑ j : Fin L.length, if L[j.1] = y_s then 3 * (Nat.clog 2 n : ℝ) + 2 else 0) ≤
        if y_s ∈ X.1 then 3 * (Nat.clog 2 n : ℝ) + 2 else 0 := by
    by_cases hym : y_s ∈ X.1
    · simp only [hym, ↓reduceIte]
      have hcard_eq : (Finset.univ.filter fun j : Fin L.length => L[j.1] = y_s).card ≤ 1 := by
        rw [Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (hnodup.getElem_inj_iff.mp (hj₁.trans hj₂.symm))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcr : ((Finset.univ.filter fun j : Fin L.length => L[j.1] = y_s).card : ℝ) ≤ 1 := by exact_mod_cast hcard_eq
      nlinarith
    · simp only [hym, ↓reduceIte]
      exact Finset.sum_nonpos fun j _ => by
        split_ifs with heq
        · exfalso
          exact hym (Finset.mem_filter.mp ((Finset.mem_sort _).mp (heq ▸ List.getElem_mem j.isLt))).1
        · exact le_rfl
  have hne_sum :
      (∑ j : Fin L.length, if L[j.1] = y_s then (0 : ℝ) else 6) ≤
        6 * ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ) := by
    have hsub : (Finset.univ.filter fun j : Fin L.length => L[j.1] ≠ y_s).card ≤
        (X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card := by
      refine Finset.card_le_card_of_injOn (fun j => L[j.1]) (fun j hj => ?_)
        (fun j₁ _ j₂ _ heq => Fin.ext (hnodup.getElem_inj_iff.mp heq))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.getElem_mem j.isLt)) with ⟨hxX, hh⟩
      exact ⟨hxX, hj, Fin.ext hh⟩
    have hconv : (∑ j : Fin L.length, if L[j.1] = y_s then (0 : ℝ) else (6 : ℝ)) =
        6 * ((Finset.univ.filter fun j : Fin L.length => L[j.1] ≠ y_s).card : ℝ) := by
      have hite : ∀ j : Fin L.length,
          (if L[j.1] = y_s then (0 : ℝ) else 6) = if L[j.1] ≠ y_s then 6 else 0 :=
        fun j => by by_cases h : L[j.1] = y_s <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter (p := fun j : Fin L.length => L[j.1] ≠ y_s)
        (f := fun _ => (6 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconv]
    have hsubR : ((Finset.univ.filter fun j : Fin L.length => L[j.1] ≠ y_s).card : ℝ) ≤
        ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ) := by exact_mod_cast hsub
    linarith
  linarith

/-- Per-stage expected cost of `osiUpperProto`: `<= 4 * clog 2 n + 6` when `y_s in X`,
and `<= 9` when `y_s not in X`. -/
theorem osiStage_expect_cost {n k : ℕ} (hk : 3 ≤ k) (hn : k * k ≤ n)
    (s : Fin k) (X : OSISubset n k) (y_s : Fin n)
    [NeZero (k * k)] [NeZero (k * Nat.clog 2 k)] :
    unifExpect (fun r : OSIRandCoin n k =>
      ((1 + if r.2.1 (r.1 y_s) ∈ X.1.image (fun x => r.2.1 (r.1 x)) then
          Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 y_s).1 X y_s 0
        else 0 : ℕ) : ℝ)) ≤
      if y_s ∈ X.1 then 4 * (Nat.clog 2 n : ℝ) + 6 else 9 := by
  have hc1_pos : 1 ≤ Nat.clog 2 k := by
    by_contra h0; have hp := Nat.le_pow_clog (b := 2) (by decide) k
    rw [show Nat.clog 2 k = 0 by omega, pow_zero] at hp; omega
  let R12 := (Fin n → Fin (k * k)) × (Fin (k * k) → Fin (k * Nat.clog 2 k))
  let R3 := Fin k → Fin k → Fin (Nat.clog 2 n) → Fin n → Bool
  let e : OSIRandCoin n k ≃ R12 × R3 :=
    ⟨fun r => ((r.1, r.2.1), r.2.2), fun p => (p.1.1, p.1.2, p.2), fun _ => rfl, fun _ => rfl⟩
  have hexp_eq : unifExpect (fun r : OSIRandCoin n k =>
        ((1 + if r.2.1 (r.1 y_s) ∈ X.1.image (fun x => r.2.1 (r.1 x)) then
            Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 y_s).1 X y_s 0 else 0 : ℕ) : ℝ)) =
      unifExpect (fun r12 : R12 => unifExpect (fun r3 : R3 =>
        ((1 + if r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x)) then
            Nat.clog 2 (k * k) + osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0
          else 0 : ℕ) : ℝ))) := by
    rw [← unifExpect_prod (f := fun (r12 : R12) (r3 : R3) =>
      ((1 + if r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x)) then
        Nat.clog 2 (k * k) + osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0
      else 0 : ℕ) : ℝ))]
    unfold unifExpect; rw [Fintype.card_congr e]; exact congrArg (· / _) (Fintype.sum_equiv e _ _ fun _ => rfl)
  rw [hexp_eq]
  have hcoll : unifExpect (fun r12 : R12 =>
      ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ)) ≤ 1 / (k : ℝ) := by
    have hrw : ∀ r12 : R12, ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ) =
        ∑ x ∈ X.1, if x ≠ y_s ∧ r12.1 x = r12.1 y_s then (1 : ℝ) else 0 := fun r12 => by
      rw [← Finset.sum_filter (p := fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)]; simp
    simp_rw [hrw]; rw [unifExpect_sum]
    have htx : ∀ x ∈ X.1, unifExpect (fun r12 : R12 =>
        if x ≠ y_s ∧ r12.1 x = r12.1 y_s then (1 : ℝ) else 0) ≤ 1 / ((k * k : ℕ) : ℝ) := fun x _ => by
      by_cases hxy : x = y_s
      · subst hxy
        rw [show (fun _ : R12 => if x ≠ x ∧ _ then (1 : ℝ) else 0) = fun _ => 0 from funext fun _ => by simp]
        rw [unifExpect_const]; positivity
      · dsimp only [R12]
        rw [show (fun p : (Fin n → Fin (k * k)) × (Fin (k * k) → Fin (k * Nat.clog 2 k)) =>
            if x ≠ y_s ∧ p.1 x = p.1 y_s then (1 : ℝ) else 0) =
          fun p => if p.1 x = p.1 y_s then (1 : ℝ) else 0 from funext fun _ => by simp [hxy],
          unifExpect_prod (fun (h₁ : Fin n → Fin (k * k)) (_ : Fin (k * k) → Fin (k * Nat.clog 2 k)) =>
            if h₁ x = h₁ y_s then (1 : ℝ) else 0)]
        simp_rw [unifExpect_const]; rw [unifExpect_ite_prob _ 1, one_mul, unifProb_hash_eq hxy]
    calc ∑ x ∈ X.1, unifExpect (fun r12 : R12 => if x ≠ y_s ∧ r12.1 x = r12.1 y_s then (1 : ℝ) else 0)
        ≤ ∑ _x ∈ X.1, 1 / ((k * k : ℕ) : ℝ) := Finset.sum_le_sum htx
      _ = 1 / (k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, X.2]; push_cast
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp
  have hk_le : 6 * (1 / (k : ℝ)) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  by_cases hym : y_s ∈ X.1
  · simp only [hym, ↓reduceIte]
    have hinner : ∀ r12 : R12, unifExpect (fun r3 : R3 =>
        ((1 + if r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x)) then
            Nat.clog 2 (k * k) + osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0
          else 0 : ℕ) : ℝ)) ≤ 1 + (Nat.clog 2 (k * k) : ℝ) + (1 + (3 * (Nat.clog 2 n : ℝ) + 2) +
          6 * ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ)) := fun r12 => by
      refine le_trans (unifExpect_le_of_le (g := fun r3 => 1 + (Nat.clog 2 (k * k) : ℝ) +
          (osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0 : ℝ))
          fun r3 => by split_ifs <;> push_cast <;> linarith) ?_
      rw [unifExpect_add, unifExpect_const]; have hloop := osiStageLoop_expect_r3 hk hn r12 s X y_s
      simp only [hym, ↓reduceIte] at hloop; linarith
    have houter := unifExpect_le_of_le hinner
    rw [unifExpect_add, unifExpect_const, unifExpect_add, unifExpect_const, unifExpect_const_mul] at houter
    have hclog_le : (Nat.clog 2 (k * k) : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast Nat.clog_mono_right (b := 2) hn
    linarith
  · simp only [hym, ↓reduceIte]
    have hinner : ∀ r12 : R12, unifExpect (fun r3 : R3 =>
        ((1 + if r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x)) then
            Nat.clog 2 (k * k) + osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0
          else 0 : ℕ) : ℝ)) ≤
        1 + (if r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x)) then
          (Nat.clog 2 (k * k) : ℝ) + 1 else 0) +
        6 * ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ) := fun r12 => by
      by_cases hhit : r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x))
      · simp only [hhit, ↓reduceIte]
        have hpw : ∀ r3 : R3, ((1 + (Nat.clog 2 (k * k) + osiLoopCostBound (r12.1, r12.2, r3)
            s.1 s.isLt (r12.1 y_s).1 X y_s 0) : ℕ) : ℝ) = 1 + (Nat.clog 2 (k * k) : ℝ) +
            (osiLoopCostBound (r12.1, r12.2, r3) s.1 s.isLt (r12.1 y_s).1 X y_s 0 : ℝ) := fun _ => by
          push_cast; ring
        simp_rw [hpw]; rw [unifExpect_add, unifExpect_const]; have hloop := osiStageLoop_expect_r3 hk hn r12 s X y_s
        simp only [hym, ↓reduceIte, add_zero] at hloop; linarith
      · simp only [hhit, ↓reduceIte, add_zero, Nat.cast_one]; rw [unifExpect_const]
        have hnn : 0 ≤ 6 * ((X.1.filter (fun x => x ≠ y_s ∧ r12.1 x = r12.1 y_s)).card : ℝ) := by positivity
        linarith
    have houter := unifExpect_le_of_le hinner
    rw [unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_const_mul, unifExpect_ite_prob] at houter
    have hprob_hit := unifProb_twoLevel_hash_hit (M₁ := k * k) (M₂ := k * Nat.clog 2 k) X.1 y_s hym
    have hprob_le : unifProb (fun r12 : R12 =>
        r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x))) ≤ 1 / (k : ℝ) + 1 / (Nat.clog 2 k : ℝ) := by
      refine le_trans hprob_hit ?_
      rw [X.2]; push_cast
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hc0 : (Nat.clog 2 k : ℝ) ≠ 0 := by positivity
      rw [show (k : ℝ) / ((k : ℝ) * (k : ℝ)) = 1 / (k : ℝ) by field_simp,
        show (k : ℝ) / ((k : ℝ) * (Nat.clog 2 k : ℝ)) = 1 / (Nat.clog 2 k : ℝ) by field_simp]
    have hclog_k2 : Nat.clog 2 (k * k) ≤ 2 * Nat.clog 2 k := Nat.clog_le_of_le_pow (by
      have hp := Nat.le_pow_clog (b := 2) (by decide) k
      calc k * k ≤ 2 ^ Nat.clog 2 k * 2 ^ Nat.clog 2 k := Nat.mul_le_mul hp hp
        _ = 2 ^ (2 * Nat.clog 2 k) := by rw [← pow_add]; ring_nf)
    have hclog_le_k : Nat.clog 2 k ≤ k :=
      Nat.clog_le_of_le_pow (by exact_mod_cast real_le_two_rpow (x := (k : ℝ)) (by positivity))
    have hc_le : (Nat.clog 2 k : ℝ) ≤ (k : ℝ) := by exact_mod_cast hclog_le_k
    have hc_pos_r : (1 : ℝ) ≤ (Nat.clog 2 k : ℝ) := by exact_mod_cast hc1_pos
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hterm_hit : ((Nat.clog 2 (k * k) : ℝ) + 1) *
        unifProb (fun r12 : R12 => r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x))) ≤ 6 := by
      have h1 : (Nat.clog 2 (k * k) : ℝ) + 1 ≤ 2 * (Nat.clog 2 k : ℝ) + 1 := by
        have : (Nat.clog 2 (k * k) : ℝ) ≤ 2 * (Nat.clog 2 k : ℝ) := by exact_mod_cast hclog_k2
        linarith
      calc ((Nat.clog 2 (k * k) : ℝ) + 1) *
              unifProb (fun r12 : R12 => r12.2 (r12.1 y_s) ∈ X.1.image (fun x => r12.2 (r12.1 x)))
          ≤ (2 * (Nat.clog 2 k : ℝ) + 1) * (1 / (k : ℝ) + 1 / (Nat.clog 2 k : ℝ)) :=
            mul_le_mul h1 hprob_le (unifProb_bounds _).1 (by positivity)
        _ = 2 * ((Nat.clog 2 k : ℝ) / (k : ℝ)) + 1 / (k : ℝ) + 2 + 1 / (Nat.clog 2 k : ℝ) := by
            have hc0 : (Nat.clog 2 k : ℝ) ≠ 0 := by positivity
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp; ring
        _ ≤ 6 := by
            have hd1 : (Nat.clog 2 k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hc_le
            have hd2 : 1 / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have hd3 : 1 / (Nat.clog 2 k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hc_pos_r; linarith
    linarith

/-- **Expected communication cost upper bound for `osiUpperProto` (`Lemma 4.2`):**
`O(k log log k + |X cap Y| log n)`. -/
theorem osiUpperProto_expect_cost {n k : ℕ} (hk : 3 ≤ k) (hn : k * k ≤ n)
    (X : OSISubset n k) (y : Fin k → Fin n)
    [NeZero (k * k)] [NeZero (k * Nat.clog 2 k)] :
    unifExpect (fun r : OSIRandCoin n k =>
      ((osiUpperProto n k hk hn r).totalCost X (fun i => y ⟨i.1, by omega⟩) : ℝ)) ≤
      24 * (k : ℝ) * (Real.log (Real.log (k : ℝ)) + 1) + 16 * (osiHits X y : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : 0 < n := by nlinarith
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hk2_pow : k * k ≤ 2 ^ Nat.clog 2 (k * k) := Nat.le_pow_clog (by decide) (k * k)
  have hc1_pos : 1 ≤ Nat.clog 2 k := by
    by_contra h0
    have hp := Nat.le_pow_clog (b := 2) (by decide) k
    have hz : Nat.clog 2 k = 0 := by omega
    rw [hz, pow_zero] at hp; omega
  let L_hash := Nat.clog 2 (Fintype.card (SmallFinset (k * Nat.clog 2 k) k))
  have hdet : ∀ r : OSIRandCoin n k,
      ((osiUpperProto n k hk hn r).totalCost X (fun i => y ⟨i.1, by omega⟩) : ℝ) ≤
        (L_hash : ℝ) + ∑ s : Fin k,
          ((1 + if r.2.1 (r.1 (y s)) ∈ X.1.image (fun x => r.2.1 (r.1 x)) then
              Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 (y s)).1 X (y s) 0
            else 0 : ℕ) : ℝ) := by
    intro r; unfold osiUpperProto; dsimp only
    set M₂ := k * Nat.clog 2 k; set eSub := Fintype.equivFin (SmallFinset M₂ k)
    rw [OnlineProtoTree.totalCost_castRem]; dsimp only; set S : Finset (Fin M₂) := X.1.image (fun x => r.2.1 (r.1 x))
    have hcard : S.card ≤ k := le_trans Finset.card_image_le (le_of_eq X.2)
    have hsend := aliceSendNat_spec L_hash
      (fun X' _ => (eSub ⟨X'.1.image (fun x => r.2.1 (r.1 x)), le_trans Finset.card_image_le (le_of_eq X'.2)⟩).1)
      (fun code => osiStagesFrom hn_pos hk r
        (if hc : code < Fintype.card (SmallFinset M₂ k) then (eSub.symm ⟨code, hc⟩).1 else ∅)
        0 ((k - 1) + 1) (by omega))
      X (fun i => y ⟨i.1, by omega⟩)
      (lt_of_lt_of_le (eSub ⟨S, hcard⟩).isLt (Nat.le_pow_clog (by decide) _))
    dsimp only at hsend; have hlt_c : (eSub ⟨S, hcard⟩).1 < Fintype.card (SmallFinset M₂ k) := (eSub ⟨S, hcard⟩).isLt
    have hSdec :
        (if hc : (eSub ⟨S, hcard⟩).1 < Fintype.card (SmallFinset M₂ k) then
          (eSub.symm ⟨(eSub ⟨S, hcard⟩).1, hc⟩).1 else ∅) = S := by
      simp only [hlt_c, ↓reduceDIte]
      have hfin : (⟨(eSub ⟨S, hcard⟩).1, hlt_c⟩ : Fin (Fintype.card (SmallFinset M₂ k))) =
          eSub ⟨S, hcard⟩ := Fin.ext rfl
      rw [hfin, eSub.symm_apply_apply]
    have hstages := osiStagesFrom_eval_and_cost hn_pos hn_pow hk hk2_pow r X S rfl
      0 ((k - 1) + 1) (by omega) (fun i => y ⟨i.1, by omega⟩)
    dsimp only [osiStagesCostSum] at hstages; rw [hSdec] at hsend; rw [hsend.2]
    have hsum_cast :
        (∑ i : Fin ((k - 1) + 1),
          (1 + if r.2.1 (r.1 (y ⟨0 + i.1, by omega⟩)) ∈ S then
            Nat.clog 2 (k * k) + osiLoopCostBound r (0 + i.1) (by omega)
              (r.1 (y ⟨0 + i.1, by omega⟩)).1 X (y ⟨0 + i.1, by omega⟩) 0
          else 0)) =
        ∑ s : Fin k, (1 + if r.2.1 (r.1 (y s)) ∈ S then
          Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 (y s)).1 X (y s) 0 else 0) := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun s _ => ⟨⟨s.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp only [Nat.zero_add])
    have hs_cost := hstages.2; rw [hsum_cast] at hs_cost
    calc ((L_hash + (osiStagesFrom hn_pos hk r S 0 ((k - 1) + 1) (by omega)).totalCost X
        (fun i => y ⟨i.1, by omega⟩) : ℕ) : ℝ)
        ≤ ((L_hash + ∑ s : Fin k, (1 + if r.2.1 (r.1 (y s)) ∈ S then
            Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 (y s)).1 X (y s) 0 else 0) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.add_le_add_left hs_cost L_hash)
      _ = (L_hash : ℝ) + ∑ s : Fin k, ((1 + if r.2.1 (r.1 (y s)) ∈ S then
            Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 (y s)).1 X (y s) 0 else 0 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sum]
  have hexp_le := unifExpect_le_of_le hdet; rw [unifExpect_add, unifExpect_const, unifExpect_sum] at hexp_le
  have hsum_stages :
      (∑ s : Fin k, unifExpect (fun r : OSIRandCoin n k =>
        ((1 + if r.2.1 (r.1 (y s)) ∈ X.1.image (fun x => r.2.1 (r.1 x)) then
            Nat.clog 2 (k * k) + osiLoopCostBound r s.1 s.isLt (r.1 (y s)).1 X (y s) 0
          else 0 : ℕ) : ℝ))) ≤
        ∑ s : Fin k, if y s ∈ X.1 then 4 * (Nat.clog 2 n : ℝ) + 6 else 9 :=
    Finset.sum_le_sum fun s _ => osiStage_expect_cost hk hn s X (y s)
  have hsum_split :
      (∑ s : Fin k, if y s ∈ X.1 then 4 * (Nat.clog 2 n : ℝ) + 6 else 9) ≤
        9 * (k : ℝ) + (osiHits X y : ℝ) * (4 * (Nat.clog 2 n : ℝ) + 6) := by
    calc ∑ s : Fin k, (if y s ∈ X.1 then 4 * (Nat.clog 2 n : ℝ) + 6 else 9)
        ≤ ∑ s : Fin k, (9 + if y s ∈ X.1 then 4 * (Nat.clog 2 n : ℝ) + 6 else 0) :=
          Finset.sum_le_sum fun s _ => by split_ifs <;> linarith
      _ = 9 * (k : ℝ) + (osiHits X y : ℝ) * (4 * (Nat.clog 2 n : ℝ) + 6) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm (k : ℝ) 9]
          congr 1; rw [← Finset.sum_filter (p := fun s => y s ∈ X.1)]
          simp [osiHits, Finset.sum_const, nsmul_eq_mul, mul_comm]; ring
  have hlog3 : (1 : ℝ) < Real.log (3 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three; rwa [Real.log_exp] at h
  have hlogk_ge : 1 < Real.log (k : ℝ) := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hllk : 0 ≤ Real.log (Real.log (k : ℝ)) := Real.log_nonneg hlogk_ge.le
  have hc1_log : (Nat.clog 2 k : ℝ) ≤ 3 * Real.log (k : ℝ) := by
    have h := nat_clog_two_le_real_log (by omega : 1 ≤ k); linarith
  have hc2_log : (Nat.clog 2 (Nat.clog 2 k) : ℝ) ≤ 3 * (Real.log (Real.log (k : ℝ)) + 1) := by
    have h := nat_clog_two_le_real_log hc1_pos
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < Nat.clog 2 k) hc1_log
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog_le
    have hlog3_le : Real.log (3 : ℝ) < 5 / 4 := by
      have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 3) (by norm_num : (3 : ℝ) ^ 3 < 2 ^ 5)
      rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; have := log_two_bounds.2; linarith
    linarith
  have hLhash_le : (L_hash : ℝ) ≤ 12 * (k : ℝ) * (Real.log (Real.log (k : ℝ)) + 1) := by
    have hnat : (L_hash : ℝ) ≤ 4 * (k : ℝ) * (Nat.clog 2 (Nat.clog 2 k) : ℝ) := by exact_mod_cast osi_hash_bits_le hk
    calc (L_hash : ℝ) ≤ 4 * (k : ℝ) * (Nat.clog 2 (Nat.clog 2 k) : ℝ) := hnat
      _ ≤ 4 * (k : ℝ) * (3 * (Real.log (Real.log (k : ℝ)) + 1)) := mul_le_mul_of_nonneg_left hc2_log (by positivity)
      _ = 12 * (k : ℝ) * (Real.log (Real.log (k : ℝ)) + 1) := by ring
  have h9k : 9 * (k : ℝ) ≤ 9 * (k : ℝ) * (Real.log (Real.log (k : ℝ)) + 1) := by nlinarith
  have hlogn_le : 4 * (Nat.clog 2 n : ℝ) + 6 ≤ 16 * Real.log (n : ℝ) := by
    have h := nat_clog_two_le_real_log (by omega : 1 ≤ n)
    have hn_ge : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 9 ≤ n)
    have hlogn_ge : 2 < Real.log (n : ℝ) := by
      have hpow : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1, exp_one_lt_three]
      have hl := Real.log_lt_log (by positivity) (lt_of_lt_of_le hpow hn_ge)
      rw [Real.log_pow, Real.log_exp] at hl; push_cast at hl; linarith
    linarith
  have hhits_term : (osiHits X y : ℝ) * (4 * (Nat.clog 2 n : ℝ) + 6) ≤ 16 * (osiHits X y : ℝ) * Real.log (n : ℝ) := by
    calc (osiHits X y : ℝ) * (4 * (Nat.clog 2 n : ℝ) + 6) ≤ (osiHits X y : ℝ) * (16 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogn_le (by positivity)
      _ = 16 * (osiHits X y : ℝ) * Real.log (n : ℝ) := by ring
  linarith

/-- Splice a single input `y` at coordinate `i0` into a vector `yPre : Fin k -> Y_t`. -/
def spliceAt {Y_t : Type} {k : ℕ} (i₀ : Fin k) (yPre : Fin k → Y_t) (y : Y_t) : Fin k → Y_t :=
  fun j => if j = i₀ then y else yPre j
/-- Shared expectation reindexing lemma for `spliceAt`: averaging over `(i0, yPre, y)`
equals averaging `i0` over `Fin k` and `yAll` over `Fin k -> Y_t`. -/
theorem unifExpect_spliceAt {R Y_t : Type} {k : ℕ} [Fintype R] [Nonempty R]
    [Fintype Y_t] [Nonempty Y_t] [NeZero k]
    (g : R → Fin k → (Fin k → Y_t) → ℝ) :
    unifExpect (fun p : (R × Fin k × (Fin k → Y_t)) × Y_t =>
      g p.1.1 p.1.2.1 (spliceAt p.1.2.1 p.1.2.2 p.2)) =
      unifExpect (fun i₀ : Fin k => unifExpect (fun p : R × (Fin k → Y_t) => g p.1 i₀ p.2)) := by
  let permE : ((R × Fin k × (Fin k → Y_t)) × Y_t) ≃ (Fin k × (R × ((Fin k → Y_t) × Y_t))) :=
    ⟨fun ⟨⟨r, i₀, yPre⟩, y⟩ => (i₀, (r, (yPre, y))),
      fun ⟨i₀, ⟨r, ⟨yPre, y⟩⟩⟩ => ((r, i₀, yPre), y),
      fun ⟨⟨_, _, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl⟩
  let spliceEquiv (i₀ : Fin k) : ((Fin k → Y_t) × Y_t) ≃ ((Fin k → Y_t) × Y_t) :=
    ⟨fun q => (spliceAt i₀ q.1 q.2, q.1 i₀), fun q => (spliceAt i₀ q.1 q.2, q.1 i₀),
      fun ⟨_, _⟩ => Prod.ext (funext fun j => by by_cases h : j = i₀ <;> simp [spliceAt, h]) (by simp [spliceAt]),
      fun ⟨_, _⟩ => Prod.ext (funext fun j => by by_cases h : j = i₀ <;> simp [spliceAt, h]) (by simp [spliceAt])⟩
  have h1 :
      unifExpect (fun p : (R × Fin k × (Fin k → Y_t)) × Y_t =>
        g p.1.1 p.1.2.1 (spliceAt p.1.2.1 p.1.2.2 p.2)) =
      unifExpect (fun i₀ : Fin k => unifExpect (fun p : R × ((Fin k → Y_t) × Y_t) =>
        g p.1 i₀ (spliceAt i₀ p.2.1 p.2.2))) := by
    rw [← unifExpect_prod (f := fun i₀ (p : R × ((Fin k → Y_t) × Y_t)) => g p.1 i₀ (spliceAt i₀ p.2.1 p.2.2))]
    unfold unifExpect; rw [Fintype.card_congr permE]
    exact congrArg (· / _) (Fintype.sum_equiv permE _ _ fun ⟨⟨_, _, _⟩, _⟩ => rfl)
  rw [h1]
  refine congrArg unifExpect (funext fun i₀ => ?_)
  rw [unifExpect_prod (f := fun r (q : (Fin k → Y_t) × Y_t) => g r i₀ (spliceAt i₀ q.1 q.2)),
    unifExpect_prod (f := fun r yAll => g r i₀ yAll)]
  refine congrArg unifExpect (funext fun r => ?_)
  have hs : unifExpect (fun q : (Fin k → Y_t) × Y_t => g r i₀ (spliceAt i₀ q.1 q.2)) =
      unifExpect (fun q : (Fin k → Y_t) × Y_t => g r i₀ q.1) := by
    unfold unifExpect; rw [Fintype.card_congr (spliceEquiv i₀)]
    exact congrArg (· / _) (Fintype.sum_equiv (spliceEquiv i₀) _ _ fun _ => rfl)
  rw [hs, unifExpect_prod (f := fun yAll (_ : Y_t) => g r i₀ yAll)]
  exact congrArg unifExpect (funext fun yAll => unifExpect_const _)

/-- Forward `Lemma 4.3` construction: convert a `k`-stage `RandOnlineProto` into a
`(1 + 2)`-phase protocol by sampling `(i0, yPre)` via public randomness. -/
def toTwoPhaseProto {R X_t Y_t Out : Type} {k : ℕ} [Inhabited Out]
    (P : RandOnlineProto R X_t Y_t Out k) :
    RandOnePlusTwoPhaseProto (R × Fin k × (Fin k → Y_t)) X_t Y_t Out :=
  fun ⟨r, i₀, yPre⟩ =>
    { firstMsg := fun x => (P r).simPrefix i₀.1 x (fun j => yPre ⟨j.1, by omega⟩)
      round2 := fun bits => (P r).toStageTree i₀.1 (fun j => yPre ⟨j.1, by omega⟩) bits }

/-- Exact evaluation and cost preservation for `toTwoPhaseProto` (`Lemma 4.3`, forward). -/
theorem online_to_twoPhase_of_iid {R X_t Y_t Out : Type} {k : ℕ}
    [Fintype R] [Nonempty R] [Fintype Y_t] [Nonempty Y_t] [NeZero k] [Inhabited Out]
    (P : RandOnlineProto R X_t Y_t Out k) (x : X_t) :
    (∀ (r : R) (i₀ : Fin k) (yPre : Fin k → Y_t) (y : Y_t),
      let yAll := spliceAt i₀ yPre y
      (toTwoPhaseProto P (r, i₀, yPre)).eval x y =
        ((P r).evalList x (fun j => yAll ⟨j.1, by omega⟩))[i₀.1]'(by
          rw [(P r).evalList_length]; exact i₀.isLt) ∧
      ((toTwoPhaseProto P (r, i₀, yPre)).c0 x ≤ (P r).totalCost x (fun j => yAll ⟨j.1, by omega⟩)) ∧
      (toTwoPhaseProto P (r, i₀, yPre)).cA x y + (toTwoPhaseProto P (r, i₀, yPre)).cB x y =
        (P r).stageCostAt x yAll i₀) ∧
    unifExpect (fun r' : R × Fin k × (Fin k → Y_t) => ((toTwoPhaseProto P r').c0 x : ℝ)) ≤
      unifExpect (fun p : R × (Fin k → Y_t) =>
        ((P p.1).totalCost x (fun j => p.2 ⟨j.1, by omega⟩) : ℝ)) ∧
    unifExpect (fun p : (R × Fin k × (Fin k → Y_t)) × Y_t =>
      ((toTwoPhaseProto P p.1).cA x p.2 + (toTwoPhaseProto P p.1).cB x p.2 : ℝ)) =
      unifExpect (fun p : R × (Fin k → Y_t) =>
        ((P p.1).totalCost x (fun j => p.2 ⟨j.1, by omega⟩) : ℝ)) / (k : ℝ) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hpoint :
      ∀ (r : R) (i₀ : Fin k) (yPre : Fin k → Y_t) (y : Y_t),
        let yAll := spliceAt i₀ yPre y
        (toTwoPhaseProto P (r, i₀, yPre)).eval x y =
          ((P r).evalList x (fun j => yAll ⟨j.1, by omega⟩))[i₀.1]'(by
            rw [(P r).evalList_length]; exact i₀.isLt) ∧
        ((toTwoPhaseProto P (r, i₀, yPre)).c0 x ≤ (P r).totalCost x (fun j => yAll ⟨j.1, by omega⟩)) ∧
        (toTwoPhaseProto P (r, i₀, yPre)).cA x y + (toTwoPhaseProto P (r, i₀, yPre)).cB x y =
          (P r).stageCostAt x yAll i₀ := by
    intro r i₀ yPre y
    dsimp only [toTwoPhaseProto, OnePlusTwoPhaseProto.eval, OnePlusTwoPhaseProto.c0,
      OnePlusTwoPhaseProto.cA, OnePlusTwoPhaseProto.cB, OnlineProtoTree.stageCostAt]
    have hagree : ∀ j : Fin (0 + i₀.1),
        yPre ⟨j.1, by omega⟩ = spliceAt i₀ yPre y ⟨j.1, by omega⟩ := fun j => by
      have hjne : (⟨j.1, by omega⟩ : Fin k) ≠ i₀ := fun heq => by
        simp only [Fin.ext_iff] at heq; have hj := j.isLt; omega
      simp [spliceAt, hjne]
    have hspec := (P r).toStageTree_simPrefix_spec i₀.1 i₀.isLt x
      (fun j => yPre ⟨j.1, by omega⟩) (fun j => spliceAt i₀ yPre y ⟨j.1, by omega⟩) hagree
    dsimp only at hspec
    have hys : spliceAt i₀ yPre y ⟨0 + i₀.1, by omega⟩ = y := by
      have hidx : (⟨0 + i₀.1, by omega⟩ : Fin k) = i₀ := Fin.ext (zero_add i₀.1); rw [hidx]; simp [spliceAt]
    rw [hys] at hspec
    have hc0 := (P r).simPrefix_length_le_totalCost i₀.1 i₀.isLt x
      (fun j => yPre ⟨j.1, by omega⟩) (fun j => spliceAt i₀ yPre y ⟨j.1, by omega⟩) hagree
    exact ⟨hspec.1, hc0, hspec.2⟩
  refine ⟨hpoint, ?_, ?_⟩
  · have heq_y :
        unifExpect (fun r' : R × Fin k × (Fin k → Y_t) => ((toTwoPhaseProto P r').c0 x : ℝ)) =
        unifExpect (fun p : (R × Fin k × (Fin k → Y_t)) × Y_t =>
          ((toTwoPhaseProto P p.1).c0 x : ℝ)) := by
      rw [unifExpect_prod (f := fun r' (_ : Y_t) => ((toTwoPhaseProto P r').c0 x : ℝ))]
      exact congrArg unifExpect (funext fun _ => (unifExpect_const _).symm)
    rw [heq_y]
    refine le_trans (unifExpect_le_of_le fun p =>
      Nat.cast_le.mpr (hpoint p.1.1 p.1.2.1 p.1.2.2 p.2).2.1) ?_
    rw [unifExpect_spliceAt (fun r (_ : Fin k) yAll =>
      ((P r).totalCost x (fun j => yAll ⟨j.1, by omega⟩) : ℝ)), unifExpect_const]
  · have hpt_sum : ∀ p : (R × Fin k × (Fin k → Y_t)) × Y_t,
        ((toTwoPhaseProto P p.1).cA x p.2 + (toTwoPhaseProto P p.1).cB x p.2 : ℝ) =
        ((P p.1.1).stageCostAt x (spliceAt p.1.2.1 p.1.2.2 p.2) p.1.2.1 : ℝ) :=
      fun ⟨⟨r, i₀, yPre⟩, y⟩ => by exact_mod_cast (hpoint r i₀ yPre y).2.2
    simp_rw [hpt_sum]; rw [unifExpect_spliceAt (fun r i₀ yAll => ((P r).stageCostAt x yAll i₀ : ℝ))]
    unfold unifExpect; rw [Fintype.card_fin, ← Finset.sum_div, Finset.sum_comm]
    have hsum_s : ∀ p : R × (Fin k → Y_t),
        (∑ i₀ : Fin k, ((P p.1).stageCostAt x p.2 i₀ : ℝ)) =
          ((P p.1).totalCost x (fun j => p.2 ⟨j.1, by omega⟩) : ℝ) :=
      fun p => by exact_mod_cast (P p.1).sum_stageCostAt x p.2
    simp_rw [hsum_s]

/-- Prefix-free encoding helper for Alice to transmit variable-length `msgFn x : List Bool`. -/
def aliceSendListPF {X_t Y_t Out : Type} {s r : ℕ}
    (msgFn : X_t → List Bool) (acc : List Bool) :
    (idx fuel : ℕ) → (List Bool → OnlineProtoTree X_t Y_t Out s (r + 1)) →
    OnlineProtoTree X_t Y_t Out s (r + 1)
  | _, 0, cont => cont acc.reverse
  | idx, fuel + 1, cont =>
      .alice (fun x _ => decide (idx < (msgFn x).length))
        (cont acc.reverse)
        (.alice (fun x _ => (msgFn x).getD idx false)
          (aliceSendListPF msgFn (false :: acc) (idx + 1) fuel cont)
          (aliceSendListPF msgFn (true :: acc) (idx + 1) fuel cont))

/-- Correctness and `2 * len + 1` bit cost of prefix-free Alice transmission `aliceSendListPF`. -/
theorem aliceSendListPF_spec {X_t Y_t Out : Type} {s r : ℕ}
    (msgFn : X_t → List Bool) (cont : List Bool → OnlineProtoTree X_t Y_t Out s (r + 1))
    (x : X_t) (y : Fin (s + (r + 1)) → Y_t) :
    ∀ (idx fuel : ℕ) (acc : List Bool),
      acc.reverse = (msgFn x).take idx → idx ≤ (msgFn x).length →
      (msgFn x).length ≤ idx + fuel →
      (aliceSendListPF msgFn acc idx fuel cont).evalList x y = (cont (msgFn x)).evalList x y ∧
      (aliceSendListPF msgFn acc idx fuel cont).totalCost x y ≤
        2 * ((msgFn x).length - idx) + 1 + (cont (msgFn x)).totalCost x y := by
  intro idx fuel
  induction fuel generalizing idx with
  | zero =>
    intro acc hacc _ _; have heq : idx = (msgFn x).length := by omega
    subst heq; rw [List.take_length] at hacc; simp [aliceSendListPF, hacc]
  | succ fuel ih =>
    intro acc hacc _ _; simp only [aliceSendListPF, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    by_cases hlt : idx < (msgFn x).length
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hget : (msgFn x).getD idx false = (msgFn x)[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have htake : (msgFn x).take (idx + 1) = (msgFn x).take idx ++ [(msgFn x)[idx]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      cases hb : (msgFn x).getD idx false
      · have ih0 := ih (idx + 1) (false :: acc) (by
            rw [List.reverse_cons, hacc, htake, ← hget, hb]) (by omega) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ih0.1, by omega⟩
      · have ih1 := ih (idx + 1) (true :: acc) (by
            rw [List.reverse_cons, hacc, htake, ← hget, hb]) (by omega) (by omega)
        simp only [↓reduceIte]; exact ⟨ih1.1, by omega⟩
    · have heq : idx = (msgFn x).length := by omega
      subst heq; rw [List.take_length] at hacc
      simp only [decide_eq_false (Nat.lt_irrefl _), Bool.false_eq_true, ↓reduceIte, hacc]; exact ⟨trivial, by omega⟩

/-- Embed a single `TwoPartyTree` into stage `s` of an `OnlineProtoTree`. -/
def TwoPartyTree.toStage {X_t Y_t Out : Type} :
    TwoPartyTree X_t Y_t Out → (s rem : ℕ) →
    OnlineProtoTree X_t Y_t Out (s + 1) rem →
    OnlineProtoTree X_t Y_t Out s (rem + 1)
  | .leaf out, _, _, next => .stageDone (fun ys => out (ys ⟨_, Nat.lt_succ_self _⟩)) next
  | .alice msg l r, s, rem, next =>
      .alice (fun x _ => msg x) (l.toStage s rem next) (r.toStage s rem next)
  | .bob msg l r, s, rem, next =>
      .bob (fun ys => msg (ys ⟨s, Nat.lt_succ_self s⟩)) (l.toStage s rem next) (r.toStage s rem next)

/-- Evaluation and cost preservation for embedding `TwoPartyTree` into one online stage. -/
theorem TwoPartyTree.toStage_spec {X_t Y_t Out : Type} :
    ∀ (tr : TwoPartyTree X_t Y_t Out) (s rem : ℕ)
      (next : OnlineProtoTree X_t Y_t Out (s + 1) rem) (x : X_t) (y : Fin (s + (rem + 1)) → Y_t),
      (tr.toStage s rem next).evalList x y =
        tr.eval x (y ⟨s, by omega⟩) :: next.evalList x (fun i => y ⟨i.1, by omega⟩) ∧
      (tr.toStage s rem next).totalCost x y =
        tr.totalBits x (y ⟨s, by omega⟩) + next.totalCost x (fun i => y ⟨i.1, by omega⟩)
  | .leaf out, s, _, next, x, y => by
    simp [TwoPartyTree.toStage, OnlineProtoTree.evalList, OnlineProtoTree.totalCost,
      TwoPartyTree.eval, TwoPartyTree.totalBits, TwoPartyTree.aliceBits, TwoPartyTree.bobBits, takePrefix]
  | .alice msg l r, s, rem, next, x, y => by
    simp only [TwoPartyTree.toStage, OnlineProtoTree.evalList, OnlineProtoTree.totalCost,
      TwoPartyTree.eval, TwoPartyTree.totalBits, TwoPartyTree.aliceBits, TwoPartyTree.bobBits]
    cases msg x
    · have ih := l.toStage_spec s rem next x y; simp only [TwoPartyTree.totalBits] at ih
      simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ih.1, by omega⟩
    · have ih := r.toStage_spec s rem next x y; simp only [TwoPartyTree.totalBits] at ih
      simp only [↓reduceIte]; exact ⟨ih.1, by omega⟩
  | .bob msg l r, s, rem, next, x, y => by
    simp only [TwoPartyTree.toStage, OnlineProtoTree.evalList, OnlineProtoTree.totalCost,
      TwoPartyTree.eval, TwoPartyTree.totalBits, TwoPartyTree.aliceBits, TwoPartyTree.bobBits]
    have hys : (takePrefix (s + 1) (by omega) y) ⟨s, Nat.lt_succ_self s⟩ = y ⟨s, by omega⟩ := rfl; rw [hys]
    cases msg (y ⟨s, by omega⟩)
    · have ih := l.toStage_spec s rem next x y; simp only [TwoPartyTree.totalBits] at ih
      simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ih.1, by omega⟩
    · have ih := r.toStage_spec s rem next x y; simp only [TwoPartyTree.totalBits] at ih
      simp only [↓reduceIte]; exact ⟨ih.1, by omega⟩

/-- Repeat `P.round2 msgDec` across stages `s .. s + rem - 1`. -/
def TwoPartyTree.toOnlineStages {X_t Y_t Out : Type}
    (tr : TwoPartyTree X_t Y_t Out) : (s rem : ℕ) → OnlineProtoTree X_t Y_t Out s rem
  | _, 0 => .done
  | s, rem + 1 => tr.toStage s rem (tr.toOnlineStages (s + 1) rem)
/-- Evaluation and cost preservation for repeating `TwoPartyTree` across `rem` online stages. -/
theorem TwoPartyTree.toOnlineStages_spec {X_t Y_t Out : Type} (tr : TwoPartyTree X_t Y_t Out) :
    ∀ (s rem : ℕ) (x : X_t) (y : Fin (s + rem) → Y_t),
      (tr.toOnlineStages s rem).evalList x y = List.ofFn (fun i : Fin rem => tr.eval x (y ⟨s + i.1, by omega⟩)) ∧
      (tr.toOnlineStages s rem).totalCost x y = ∑ i : Fin rem, tr.totalBits x (y ⟨s + i.1, by omega⟩)
  | _, 0, _, _ => by simp [TwoPartyTree.toOnlineStages, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
  | s, rem + 1, x, y => by
    have ih := tr.toOnlineStages_spec (s + 1) rem x (fun i => y ⟨i.1, by omega⟩)
    have hsp := tr.toStage_spec s rem (tr.toOnlineStages (s + 1) rem) x y; simp only [TwoPartyTree.toOnlineStages]
    rw [hsp.1, hsp.2, ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · rw [List.ofFn_succ]; congr 1
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp only [List.getElem_ofFn]
      exact congrArg (tr.eval x) (congrArg y (Fin.ext (by simp only [Fin.val_succ]; omega)))
    · rw [Fin.sum_univ_succ]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (tr.totalBits x) (congrArg y (Fin.ext (by simp only [Fin.val_succ]; omega)))

/-- Reverse `Lemma 4.3` construction: convert a `OnePlusTwoPhaseProto` (with bounded
`firstMsg` length `maxLen`) into a `k`-stage `OnlineProtoTree`. -/
def fromTwoPhaseProto {X_t Y_t Out : Type} {k : ℕ} (hk : 0 < k)
    (P : OnePlusTwoPhaseProto X_t Y_t Out) (maxLen : ℕ) :
    OnlineProtoTree X_t Y_t Out 0 k :=
  have hk_eq : (k - 1) + 1 = k := by omega
  OnlineProtoTree.castRem hk_eq
    (aliceSendListPF P.firstMsg [] 0 maxLen fun msgDec =>
      (P.round2 msgDec).toOnlineStages 0 ((k - 1) + 1))

/-- Reverse `Lemma 4.3` exact correctness and cost bound (`twoPhase_to_online_of_ident`). -/
theorem twoPhase_to_online_of_ident {X_t Y_t Out : Type} {k : ℕ} (hk : 0 < k)
    (P : OnePlusTwoPhaseProto X_t Y_t Out) (maxLen : ℕ)
    (hlen : ∀ x, P.c0 x ≤ maxLen) (x : X_t) (y : Fin k → Y_t) :
    (fromTwoPhaseProto hk P maxLen).evalList x (fun i => y ⟨i.1, by omega⟩) =
      List.ofFn (fun i : Fin k => P.eval x (y i)) ∧
    (fromTwoPhaseProto hk P maxLen).totalCost x (fun i => y ⟨i.1, by omega⟩) ≤
      2 * P.c0 x + 1 + ∑ i : Fin k, (P.cA x (y i) + P.cB x (y i)) := by
  unfold fromTwoPhaseProto; dsimp only; rw [OnlineProtoTree.evalList_castRem, OnlineProtoTree.totalCost_castRem]
  have hpf := aliceSendListPF_spec P.firstMsg
    (fun msgDec => (P.round2 msgDec).toOnlineStages 0 ((k - 1) + 1))
    x (fun i => y ⟨i.1, by omega⟩) 0 maxLen [] rfl (Nat.zero_le _) (by rw [Nat.zero_add]; exact hlen x)
  have hst := (P.round2 (P.firstMsg x)).toOnlineStages_spec 0 ((k - 1) + 1) x (fun i => y ⟨i.1, by omega⟩)
  rw [hst.1, hst.2] at hpf
  refine ⟨?_, ?_⟩
  · rw [hpf.1]
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.getElem_ofFn, OnePlusTwoPhaseProto.eval, Nat.zero_add]
  · refine le_trans hpf.2 ?_
    have hsum_eq :
        (∑ i : Fin ((k - 1) + 1), (P.round2 (P.firstMsg x)).totalBits x (y ⟨0 + i.1, by omega⟩)) =
        ∑ i : Fin k, (P.cA x (y i) + P.cB x (y i)) := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [OnePlusTwoPhaseProto.cA, OnePlusTwoPhaseProto.cB, TwoPartyTree.totalBits])
    rw [hsum_eq]; dsimp only [OnePlusTwoPhaseProto.c0]; omega

end OSIAndReduction

/-! ## Section 4: Two-Phase Index Lower Bound (`Lemma 4.4`) & `OSI` Lower Bound (`Theorem 4.1`) -/

section IndexTwoPhaseAndOSILowerBound

/-- Bounded-budget Bob simulator returning `none` if Alice exceeds `LA` bits or Bob exceeds
`LB` bits along the simulated path, so any `some out` answer is sound uniformly across all
Alice inputs sharing the simulation table `table`. -/
def bobSimEvalOpt {X_t Y_t Out : Type} (table : List Bool) (LA LB : ℕ) (y : Y_t) :
    TwoPartyTree X_t Y_t Out → List Bool → ℕ → Option Out
  | .leaf out, _, _ => some (out y)
  | .alice _ l r, bobPre, aIdx =>
      if aIdx < LA then
        if decodeSimTableBit table LA LB bobPre aIdx then
          bobSimEvalOpt table LA LB y r bobPre (aIdx + 1)
        else
          bobSimEvalOpt table LA LB y l bobPre (aIdx + 1)
      else none
  | .bob msg l r, bobPre, aIdx =>
      if bobPre.length < LB then
        if msg y then
          bobSimEvalOpt table LA LB y r (bobPre ++ [true]) aIdx
        else
          bobSimEvalOpt table LA LB y l (bobPre ++ [false]) aIdx
      else none

/-- Helper: reading `(bobPre, aIdx)` from `aliceSimTable trRoot x LA LB` at an Alice node
reached under `ReachesSubtree` recovers `msg x`. -/
private theorem decodeSimTableBit_alice_eq {X_t Y_t Out : Type}
    (trRoot : TwoPartyTree X_t Y_t Out) (x : X_t) {LA LB : ℕ}
    {msg : X_t → Bool} {l r : TwoPartyTree X_t Y_t Out} {bobPre : List Bool} {aIdx : ℕ}
    (hreach : ReachesSubtree trRoot x (.alice msg l r) bobPre aIdx)
    (haIdx : aIdx < LA) (hpre_le : bobPre.length ≤ LB) :
    decodeSimTableBit (aliceSimTable trRoot x LA LB) LA LB bobPre aIdx = msg x := by
  have hdec := decodeSimTableBit_eq (LB := LB) trRoot x bobPre haIdx; rw [padBoolList_eq_append hpre_le] at hdec
  obtain ⟨pre, hlen, hsim⟩ := hreach LA (List.replicate (LB - bobPre.length) false) (by omega)
  rw [hsim, show LA - aIdx = (LA - (aIdx + 1)) + 1 by omega] at hdec; rw [hdec]; unfold padBoolList
  cases hx : msg x
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, aliceSimForBob]
    have hb : aIdx < (pre ++ false :: aliceSimForBob l x
        (List.replicate (LB - bobPre.length) false) (LA - (aIdx + 1))).length := by simp [hlen]
    rw [List.getElem_take, List.getElem_append_left hb, List.getElem_append_right (by omega)]; simp [hlen]
  · simp only [hx, ↓reduceIte, aliceSimForBob]
    have hb : aIdx < (pre ++ true :: aliceSimForBob r x
        (List.replicate (LB - bobPre.length) false) (LA - (aIdx + 1))).length := by simp [hlen]
    rw [List.getElem_take, List.getElem_append_left hb, List.getElem_append_right (by omega)]; simp [hlen]

/-- Completeness of `bobSimEvalOpt`: whenever `trCur` uses at most `LA - aIdx` Alice bits and
`LB - bobPre.length` Bob bits on `(x, y)`, `bobSimEvalOpt` returns `some (trCur.eval x y)`. -/
theorem bobSimEvalOpt_eq_some {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out)
    (x : X_t) (y : Y_t) {LA LB : ℕ}
    (trCur : TwoPartyTree X_t Y_t Out) (bobPre : List Bool) (aIdx : ℕ)
    (hreach : ReachesSubtree trRoot x trCur bobPre aIdx)
    (hA : aIdx + trCur.aliceBits x y ≤ LA) (hB : bobPre.length + trCur.bobBits x y ≤ LB) :
    bobSimEvalOpt (aliceSimTable trRoot x LA LB) LA LB y trCur bobPre aIdx = some (trCur.eval x y) := by
  induction trCur generalizing bobPre aIdx with
  | leaf out => rfl
  | alice msg l r ihl ihr =>
    dsimp only [TwoPartyTree.aliceBits, TwoPartyTree.bobBits, TwoPartyTree.eval] at hA hB ⊢
    have haIdx : aIdx < LA := by omega
    have hbit := decodeSimTableBit_alice_eq trRoot x hreach haIdx (Nat.le_trans (Nat.le_add_right _ _) hB)
    have hnext := reachesSubtree_alice trRoot x hreach; simp only [bobSimEvalOpt, haIdx, ↓reduceIte, hbit]
    cases hx : msg x <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at hA hB hnext ⊢
    · exact ihl bobPre (aIdx + 1) hnext (by omega) hB
    · exact ihr bobPre (aIdx + 1) hnext (by omega) hB
  | bob msg l r ihl ihr =>
    dsimp only [TwoPartyTree.aliceBits, TwoPartyTree.bobBits, TwoPartyTree.eval] at hA hB ⊢
    have hblt : bobPre.length < LB := by omega
    have hnext := reachesSubtree_bob trRoot x hreach (msg y); simp only [bobSimEvalOpt, hblt, ↓reduceIte]
    cases hy : msg y <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at hA hB hnext ⊢
    · exact ihl (bobPre ++ [false]) aIdx hnext hA (by simp; omega)
    · exact ihr (bobPre ++ [true]) aIdx hnext hA (by simp; omega)

/-- Soundness of `bobSimEvalOpt`: if `bobSimEvalOpt` using `aliceSimTable trRoot x LA LB`
succeeds with `some out`, then `trCur.eval x y = out`. -/
theorem bobSimEvalOpt_sound {X_t Y_t Out : Type} (trRoot : TwoPartyTree X_t Y_t Out)
    (x : X_t) (y : Y_t) {LA LB : ℕ}
    (trCur : TwoPartyTree X_t Y_t Out) (bobPre : List Bool) (aIdx : ℕ) (out : Out)
    (hreach : ReachesSubtree trRoot x trCur bobPre aIdx) (hpre : bobPre.length ≤ LB)
    (hsome : bobSimEvalOpt (aliceSimTable trRoot x LA LB) LA LB y trCur bobPre aIdx = some out) :
    trCur.eval x y = out := by
  induction trCur generalizing bobPre aIdx with
  | leaf f => simpa [bobSimEvalOpt, TwoPartyTree.eval] using hsome
  | alice msg l r ihl ihr =>
    dsimp only [bobSimEvalOpt] at hsome
    by_cases haIdx : aIdx < LA
    · simp only [haIdx, ↓reduceIte] at hsome; have hbit := decodeSimTableBit_alice_eq trRoot x hreach haIdx hpre
      have hnext := reachesSubtree_alice trRoot x hreach; rw [hbit] at hsome; dsimp only [TwoPartyTree.eval]
      cases hx : msg x <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at hsome hnext ⊢
      · exact ihl bobPre (aIdx + 1) hnext hpre hsome
      · exact ihr bobPre (aIdx + 1) hnext hpre hsome
    · simp only [haIdx, ↓reduceIte] at hsome; cases hsome
  | bob msg l r ihl ihr =>
    dsimp only [bobSimEvalOpt] at hsome
    by_cases hblt : bobPre.length < LB
    · simp only [hblt, ↓reduceIte] at hsome; have hnext := reachesSubtree_bob trRoot x hreach (msg y)
      dsimp only [TwoPartyTree.eval]
      cases hy : msg y <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at hsome hnext ⊢
      · exact ihl (bobPre ++ [false]) aIdx hnext (by simp; omega) hsome
      · exact ihr (bobPre ++ [true]) aIdx hnext (by simp; omega) hsome
    · simp only [hblt, ↓reduceIte] at hsome; cases hsome

/-- Alice's input space `IndexX k = (Fin k -> Fin k)` for the `k`-block Index problem. -/
abbrev IndexX (k : ℕ) := Fin k → Fin k

/-- Bob's query space `IndexY k = Fin k x Fin k` (`(block, value)`) for the Index problem. -/
abbrev IndexY (k : ℕ) := Fin k × Fin k

/-- Truth predicate of the `k`-block Index problem: `decide (x y.1 = y.2)`. -/
def indexTruth {k : ℕ} (x : IndexX k) (y : IndexY k) : Bool := decide (x y.1 = y.2)

/-- Existence of an element at or below the uniform average `unifExpect f`. -/
theorem exists_le_unifExpect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ ω : Ω, f ω ≤ unifExpect f := by
  by_contra h; push Not at h
  have hsum : ∑ _ω : Ω, unifExpect f < ∑ ω : Ω, f ω :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => h ω
  unfold unifExpect at hsum
  have hc : (0 : ℝ) < Fintype.card Ω := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at hsum; exact lt_irrefl _ hsum

/-- Quantitative pigeonhole over a finite map `f : alpha -> beta`: some fiber has size at least
`|A| / B` whenever `|(A.image f)| <= B`. -/
theorem finset_pigeonhole_card {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β)
    {B : ℝ} (hB : ((A.image f).card : ℝ) ≤ B) (hA : A.Nonempty) :
    ∃ b ∈ A.image f, (A.card : ℝ) ≤ B * ((A.filter (fun a => f a = b)).card : ℝ) := by
  have himg_ne : (A.image f).Nonempty := hA.image f
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (A.image f)
    (fun b => (A.filter (fun a => f a = b)).card) himg_ne
  refine ⟨b, hb, ?_⟩
  have hpart : A.card = ∑ c ∈ A.image f, (A.filter (fun a => f a = c)).card :=
    Finset.card_eq_sum_card_fiberwise fun a ha => Finset.mem_image_of_mem f ha
  have hle : (A.card : ℝ) ≤ ((A.image f).card : ℝ) * ((A.filter (fun a => f a = b)).card : ℝ) := by
    have hnat : A.card ≤ (A.image f).card * (A.filter (fun a => f a = b)).card := by
      rw [hpart]; exact le_trans (Finset.sum_le_sum fun c hc => hmax c hc) (by rw [Finset.sum_const, smul_eq_mul])
    exact_mod_cast hnat
  exact le_trans hle (mul_le_mul_of_nonneg_right hB (by positivity))

private theorem card_compl_filter {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by ext x; by_cases h : p x <;> simp [h]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), hu]

/-- **Column-Monochromatic Rectangle Bound for `Index`:**
In any column-monochromatic rectangle `X_sub x Y_M` for `indexTruth` with `X_sub` nonempty,
`|Y_M| <= k + k^2 - k * |X_sub|^{1/k}` (AM-GM over the `k` blocks). -/
theorem index_col_mono_rect_card_le {k : ℕ} (hk : 0 < k)
    (X_sub : Finset (IndexX k)) (Y_M : Finset (IndexY k))
    (hXne : X_sub.Nonempty)
    (hmono : ∀ y ∈ Y_M, ∀ x₁ ∈ X_sub, ∀ x₂ ∈ X_sub, indexTruth x₁ y = indexTruth x₂ y) :
    (Y_M.card : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ 2 - (k : ℝ) * (X_sub.card : ℝ) ^ (1 / (k : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hXne
  let Y_yes := Y_M.filter (fun y => indexTruth x₀ y = true)
  let Y_no := Y_M.filter (fun y => indexTruth x₀ y = false)
  have hsplit : Y_M.card = Y_yes.card + Y_no.card := by
    have hu : Y_M = Y_yes ∪ Y_no := by
      ext y; simp only [Y_yes, Y_no, Finset.mem_union, Finset.mem_filter]
      cases indexTruth x₀ y <;> simp
    have hd : Disjoint Y_yes Y_no := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    rw [hu, Finset.card_union_of_disjoint hd]
  have hyes : Y_yes.card ≤ k := by
    have hle : Y_yes.card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) fun y₁ h1 y₂ h2 heq => by
        have h1' : x₀ y₁.1 = y₁.2 := of_decide_eq_true (Finset.mem_filter.mp h1).2
        have h2' : x₀ y₂.1 = y₂.2 := of_decide_eq_true (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (by rw [← h1', ← h2', heq])
    simpa using hle
  let S : Fin k → Finset (Fin k) := fun i => Finset.univ.filter (fun v : Fin k => (i, v) ∉ Y_no)
  have hXsub : X_sub ⊆ Fintype.piFinset S := fun x hx => Fintype.mem_piFinset.mpr fun i => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; intro hmem
    have hyM : (i, x i) ∈ Y_M := (Finset.mem_filter.mp hmem).1
    have hfalse : indexTruth x₀ (i, x i) = false := (Finset.mem_filter.mp hmem).2
    have heq := hmono (i, x i) hyM x hx x₀ hx₀; rw [hfalse] at heq; simp [indexTruth] at heq
  have hXcard : (X_sub.card : ℝ) ≤ ∏ i : Fin k, ((S i).card : ℝ) := by
    have hnat : X_sub.card ≤ ∏ i : Fin k, (S i).card := by
      rw [← Fintype.card_piFinset]; exact Finset.card_le_card hXsub
    exact_mod_cast hnat
  have hsumS : ∑ i : Fin k, ((S i).card : ℝ) = (k : ℝ) ^ 2 - (Y_no.card : ℝ) := by
    have hcomp : ∀ i : Fin k, (S i).card + (Finset.univ.filter (fun v : Fin k => (i, v) ∈ Y_no)).card = k :=
      fun i => by
        have := card_compl_filter (Finset.univ : Finset (Fin k)) (fun v => (i, v) ∈ Y_no)
        simpa [S, add_comm] using this
    have hno_sum : ∑ i : Fin k, (Finset.univ.filter (fun v : Fin k => (i, v) ∈ Y_no)).card = Y_no.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => (q.1, q.2))
        (fun q hq => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq; exact hq)
        (fun q₁ _ q₂ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
        (fun y hy => ⟨⟨y.1, y.2⟩, by simp [hy], rfl⟩)
    have htot : (∑ i : Fin k, (S i).card) + Y_no.card = k * k := by
      rw [← hno_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hcomp i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have htotR : (∑ i : Fin k, ((S i).card : ℝ)) + (Y_no.card : ℝ) = (k : ℝ) ^ 2 := by rw [sq]; exact_mod_cast htot
    linarith
  have hamgm : (X_sub.card : ℝ) ≤ (((k : ℝ) ^ 2 - (Y_no.card : ℝ)) / (k : ℝ)) ^ k := by
    have h := prod_le_avg_pow hk (fun i => ((S i).card : ℝ)) (fun _ => by positivity)
    rw [hsumS] at h; exact le_trans hXcard h
  have hnonneg : 0 ≤ ((k : ℝ) ^ 2 - (Y_no.card : ℝ)) / (k : ℝ) := by
    rw [← hsumS]; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hroot : (X_sub.card : ℝ) ^ (1 / (k : ℝ)) ≤ ((k : ℝ) ^ 2 - (Y_no.card : ℝ)) / (k : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hamgm (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast (((k : ℝ) ^ 2 - (Y_no.card : ℝ)) / (k : ℝ)) k, ← Real.rpow_mul hnonneg,
      mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at h
    exact h
  have hk_pos : (0 : ℝ) < k := by positivity
  have hno_le : (Y_no.card : ℝ) ≤ (k : ℝ) ^ 2 - (k : ℝ) * (X_sub.card : ℝ) ^ (1 / (k : ℝ)) := by
    rw [le_div_iff₀ hk_pos] at hroot; linarith
  have hsplitR : (Y_M.card : ℝ) = (Y_yes.card : ℝ) + (Y_no.card : ℝ) := by exact_mod_cast hsplit
  have hyesR : (Y_yes.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hyes
  linarith

/-- **`[AWY18-E1]` STOC '18 `13/12` Typo Refutation:**
The STOC '18 proceedings print `2^{-6 c0 / k} * 3^{-1/k} - 1/k > (13/12) * 2^{-6 c0 / k}`,
which is strictly false for every `k >= 1` and `c0 >= 0` (the ECCC TR17-066 ratio `12/13`
is the true bound). -/
theorem awy18_lem23_13_12_counterexample {k : ℕ} (hk : 1 ≤ k) {c₀ : ℝ} :
    (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (3 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ) <
      (13 / 12 : ℝ) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have h3le : (3 : ℝ) ^ (-(1 / (k : ℝ))) ≤ 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (by positivity))
  have hinv : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  nlinarith

/-- **`[AWY18-E1]` Verified `12/13` Arithmetic Bound:**
For `2 ^ 35 <= k` and `0 <= c0 < (1 / 7) * k * log_2 k`, the ECCC TR17-066 `12/13` lower
bound holds even with the extra `+1` variable-length message bit (`6^{-1/k}` in place of
`3^{-1/k}`). -/
theorem awy18_lem23_12_13_arith {k : ℕ} (hk : 2 ^ 35 ≤ k) {c₀ : ℝ}
    (hc0_lt : c₀ < (1 / 7 : ℝ) * (k : ℝ) * (Real.log (k : ℝ) / Real.log 2)) :
    (12 / 13 : ℝ) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) <
      (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (6 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge : ((2 : ℝ) ^ (35 : ℕ)) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_1000 : (1000 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk_ge
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [log_two_bounds.1]
  have h6_lb : (99 / 100 : ℝ) < (6 : ℝ) ^ (-(1 / (k : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hlog6 : Real.log 6 < 3 := by
      have h1 : Real.log 6 < Real.log (2 ^ 3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1; norm_num at h1; linarith [log_two_bounds.2]
    have hdiv : Real.log 6 / (k : ℝ) < 3 / 1000 := by rw [div_lt_iff₀ hk_pos]; nlinarith
    have hexp := Real.add_one_le_exp (Real.log 6 * -(1 / (k : ℝ)))
    have hsimp : Real.log 6 * -(1 / (k : ℝ)) = -(Real.log 6 / (k : ℝ)) := by ring
    linarith
  have hpow_ub : (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) / (k : ℝ) < 1 / 32 := by
    have hexp_lt : 6 * c₀ / (k : ℝ) < (6 / 7 : ℝ) * (Real.log (k : ℝ) / Real.log 2) := by
      rw [div_lt_iff₀ hk_pos]; nlinarith
    have hrpow : (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) < (k : ℝ) ^ (6 / 7 : ℝ) := by
      calc (2 : ℝ) ^ (6 * c₀ / (k : ℝ))
          < (2 : ℝ) ^ ((6 / 7 : ℝ) * (Real.log (k : ℝ) / Real.log 2)) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
        _ = (k : ℝ) ^ (6 / 7 : ℝ) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_pos]; congr 1; field_simp
    have hk_pow : (k : ℝ) ^ (6 / 7 : ℝ) / (k : ℝ) ≤ 1 / 32 := by
      have h1 : (k : ℝ) ^ (6 / 7 : ℝ) / (k : ℝ) = (k : ℝ) ^ (-(1 / 7 : ℝ)) := by
        calc (k : ℝ) ^ (6 / 7 : ℝ) / (k : ℝ)
            = (k : ℝ) ^ (6 / 7 : ℝ) / (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (k : ℝ) ^ ((6 / 7 : ℝ) - 1) := (Real.rpow_sub hk_pos _ _).symm
          _ = (k : ℝ) ^ (-(1 / 7 : ℝ)) := by norm_num
      rw [h1]
      calc (k : ℝ) ^ (-(1 / 7 : ℝ))
          ≤ ((2 : ℝ) ^ (35 : ℕ)) ^ (-(1 / 7 : ℝ)) := by
            rw [Real.rpow_neg hk_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hk_ge (by norm_num))
        _ = 1 / 32 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact lt_of_lt_of_le (div_lt_div_of_pos_right hrpow hk_pos) hk_pow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have h1 : (12 / 13 : ℝ) < (6 : ℝ) ^ (-(1 / (k : ℝ))) - (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) / (k : ℝ) := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hpos
  have hsimp : (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) *
      ((6 : ℝ) ^ (-(1 / (k : ℝ))) - (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) / (k : ℝ)) =
      (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (6 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ) := by
    rw [mul_sub, mul_div_assoc', hmul]
  linarith

/-- **Two-Phase Index Lower Bound (`Lemma 4.4`, ECCC TR17-066 `Lemma 2.3`, `[AWY18-E1]`):**
Every deterministic zero-error `OnePlusTwoPhaseProto` solving `k`-block Index (`k >= 2 ^ 35`)
with expected Phase-1 length `<= c0` and expected Phase-2 Alice/Bob bits `<= cA, cB` satisfies
either `c0 >= (1/7) k log_2 k` or `cA >= c0 * 2 ^ (-13 * max cB 1 * 2 ^ (6 c0 / k))`. -/
theorem awy18_index_two_phase_lb {k : ℕ} [NeZero k] (hk : 2 ^ 35 ≤ k)
    (P : OnePlusTwoPhaseProto (IndexX k) (IndexY k) Bool)
    (hcorr : ∀ x y, P.eval x y = indexTruth x y)
    {c₀ cA cB : ℝ}
    (hc0 : unifExpect (fun x : IndexX k => (P.c0 x : ℝ)) ≤ c₀)
    (hcA : unifExpect (fun p : IndexX k × IndexY k => (P.cA p.1 p.2 : ℝ)) ≤ cA)
    (hcB : unifExpect (fun p : IndexX k × IndexY k => (P.cB p.1 p.2 : ℝ)) ≤ cB) :
    (1 / 7 : ℝ) * (k : ℝ) * (Real.log (k : ℝ) / Real.log 2) ≤ c₀ ∨
      c₀ * (2 : ℝ) ^ (-13 * max cB 1 * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) ≤ cA := by
  have hk_pos : 0 < k := NeZero.pos k
  have hk_r : (0 : ℝ) < k := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [log_two_bounds.1]
  have hc0_nn : 0 ≤ c₀ := le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hc0
  have hcA_nn : 0 ≤ cA := le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hcA
  have hcardX : Fintype.card (IndexX k) = k ^ k := by simp [IndexX]
  have hcardY : Fintype.card (IndexY k) = k * k := by simp [IndexY]
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hc0_lt, hcA_lt⟩
  have hc0_pos : 0 < c₀ := lt_of_le_of_ne hc0_nn fun heq => by rw [← heq, zero_mul] at hcA_lt; linarith
  -- Case `cA = 0`: every `(x, y)` has `P.cA x y = 0`, so `firstMsg` alone determines `x`.
  by_cases hcA0 : cA = 0
  · have hA_zero : ∀ x y, P.cA x y = 0 := fun x y => by
      by_contra hne
      have hpos : (0 : ℝ) < unifExpect (fun p : IndexX k × IndexY k => (P.cA p.1 p.2 : ℝ)) := by
        unfold unifExpect
        refine div_pos (Finset.sum_pos' (fun _ _ => by positivity) ⟨(x, y), Finset.mem_univ _, ?_⟩) (by positivity)
        exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    let Xg := Finset.univ.filter (fun x : IndexX k => P.c0 x ≤ ⌊5 * c₀⌋₊)
    have hbad : unifProb (fun x : IndexX k => 5 * c₀ < (P.c0 x : ℝ)) ≤ 1 / 5 := by
      have hm := unifMarkov_lt_div (fun x : IndexX k => (P.c0 x : ℝ)) (fun _ => by positivity)
        (by positivity : (0 : ℝ) < 5 * c₀)
      calc _ ≤ c₀ / (5 * c₀) := le_trans hm (div_le_div_of_nonneg_right hc0 (by positivity))
        _ = 1 / 5 := by field_simp
    have hXg_card : (4 / 5 : ℝ) * (k : ℝ) ^ k ≤ (Xg.card : ℝ) := by
      have hcompl : Xg.card + (Finset.univ.filter fun x : IndexX k => 5 * c₀ < (P.c0 x : ℝ)).card =
          Fintype.card (IndexX k) := by
        have := card_compl_filter (Finset.univ : Finset (IndexX k))
          (fun x => 5 * c₀ < (P.c0 x : ℝ))
        have heq : Finset.univ.filter (fun x : IndexX k => ¬ (5 * c₀ < (P.c0 x : ℝ))) = Xg := by
          ext x
          simp only [Xg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_floor_iff (show (0 : ℝ) ≤ 5 * c₀ by positivity)]
        rw [heq, add_comm] at this; simpa using this
      unfold unifProb at hbad; rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (IndexX k))] at hbad
      have hcardXR : (Fintype.card (IndexX k) : ℝ) = (k : ℝ) ^ k := by exact_mod_cast hcardX
      have htotR : (Xg.card : ℝ) + ((Finset.univ.filter fun x : IndexX k => 5 * c₀ < (P.c0 x : ℝ)).card : ℝ) =
          (k : ℝ) ^ k := by rw [← hcardXR]; exact_mod_cast hcompl
      linarith
    have hXg_ne : Xg.Nonempty := Finset.card_pos.mp (by
      have hpos : (0 : ℝ) < (Xg.card : ℝ) := lt_of_lt_of_le (by positivity) hXg_card
      exact_mod_cast hpos)
    have himg : ((Xg.image P.firstMsg).card : ℝ) ≤ 2 * (2 : ℝ) ^ (5 * c₀) := by
      have h1 := card_list_bool_length_le ⌊5 * c₀⌋₊ (Xg.image P.firstMsg) fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      have h2 : ((Xg.image P.firstMsg).card : ℝ) ≤ (2 : ℝ) ^ (⌊5 * c₀⌋₊ + 1) := by exact_mod_cast h1
      calc _ ≤ (2 : ℝ) ^ (⌊5 * c₀⌋₊ + 1) := h2
        _ = 2 * (2 : ℝ) ^ (⌊5 * c₀⌋₊ : ℝ) := by rw [pow_succ, Real.rpow_natCast]; ring
        _ ≤ 2 * (2 : ℝ) ^ (5 * c₀) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity)))
              (by norm_num)
    obtain ⟨m₀, _, hpig⟩ := finset_pigeonhole_card Xg P.firstMsg himg hXg_ne
    let Xsub := Xg.filter (fun x => P.firstMsg x = m₀)
    have hXsub_gt1 : (1 : ℝ) < (Xsub.card : ℝ) := by
      have hpow5 : (2 : ℝ) ^ (5 * c₀) < (k : ℝ) ^ ((5 / 7 : ℝ) * (k : ℝ)) := by
        have hex : 5 * c₀ < (5 / 7 : ℝ) * (k : ℝ) * (Real.log (k : ℝ) / Real.log 2) := by nlinarith
        calc (2 : ℝ) ^ (5 * c₀)
            < (2 : ℝ) ^ ((5 / 7 : ℝ) * (k : ℝ) * (Real.log (k : ℝ) / Real.log 2)) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hex
          _ = (k : ℝ) ^ ((5 / 7 : ℝ) * (k : ℝ)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_r]; congr 1; field_simp
      have hk27 : (5 : ℝ) < (k : ℝ) ^ ((2 / 7 : ℝ) * (k : ℝ)) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by have : 2 ≤ k := le_trans (by norm_num : 2 ≤ 2 ^ 35) hk; exact_mod_cast this
        have hex : (3 : ℝ) ≤ (2 / 7 : ℝ) * (k : ℝ) := by
          have : (21 : ℝ) ≤ (k : ℝ) := by
            have : 21 ≤ k := le_trans (by norm_num : 21 ≤ 2 ^ 35) hk; exact_mod_cast this
          linarith
        calc (5 : ℝ) < (2 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((2 / 7 : ℝ) * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hex
          _ ≤ (k : ℝ) ^ ((2 / 7 : ℝ) * (k : ℝ)) := Real.rpow_le_rpow (by norm_num) hk2 (by positivity)
      have hprod : (5 : ℝ) * (2 : ℝ) ^ (5 * c₀) < (k : ℝ) ^ k := by
        have hkk : (k : ℝ) ^ ((2 / 7 : ℝ) * (k : ℝ)) * (k : ℝ) ^ ((5 / 7 : ℝ) * (k : ℝ)) = (k : ℝ) ^ k := by
          rw [← Real.rpow_add hk_r, show (2 / 7 : ℝ) * k + (5 / 7 : ℝ) * k = (k : ℝ) by ring, Real.rpow_natCast]
        calc (5 : ℝ) * (2 : ℝ) ^ (5 * c₀)
            < (k : ℝ) ^ ((2 / 7 : ℝ) * (k : ℝ)) * (k : ℝ) ^ ((5 / 7 : ℝ) * (k : ℝ)) :=
              mul_lt_mul'' hk27 hpow5 (by positivity) (by positivity)
          _ = (k : ℝ) ^ k := hkk
      have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (5 * c₀) := by positivity
      nlinarith
    have hXsub_ne : Xsub.Nonempty := Finset.card_pos.mp (by exact_mod_cast lt_trans zero_lt_one hXsub_gt1)
    obtain ⟨x₀, hx₀⟩ := hXsub_ne
    let LB := Finset.univ.sup (fun y : IndexY k => P.cB x₀ y)
    have hsub1 : Xsub ⊆ {x₀} := fun x hx => Finset.mem_singleton.mpr (funext fun i => by
      have hm0 : P.firstMsg x = m₀ := (Finset.mem_filter.mp hx).2
      have hm0' : P.firstMsg x₀ = m₀ := (Finset.mem_filter.mp hx₀).2
      have htab_eq : aliceSimTable (P.round2 m₀) x 0 LB = aliceSimTable (P.round2 m₀) x₀ 0 LB := by
        have hl1 : (aliceSimTable (P.round2 m₀) x 0 LB).length = 0 := by rw [aliceSimTable_length]; simp
        have hl2 : (aliceSimTable (P.round2 m₀) x₀ 0 LB).length = 0 := by rw [aliceSimTable_length]; simp
        rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
      have hsome := bobSimEvalOpt_eq_some (LA := 0) (LB := LB) (P.round2 m₀) x₀ (i, x₀ i)
        (P.round2 m₀) [] 0 (reachesSubtree_root _ _)
        (by rw [zero_add, ← hm0']; exact le_of_eq (hA_zero x₀ _))
        (by rw [List.length_nil, zero_add, ← hm0']; exact Finset.le_sup (Finset.mem_univ (i, x₀ i)))
      rw [← htab_eq] at hsome
      have hsound := bobSimEvalOpt_sound (P.round2 m₀) x (i, x₀ i) (P.round2 m₀) [] 0 _
        (reachesSubtree_root _ _) (by simp) hsome
      have hc1 := hcorr x (i, x₀ i); have hc2 := hcorr x₀ (i, x₀ i)
      unfold OnePlusTwoPhaseProto.eval at hc1 hc2; rw [hm0] at hc1; rw [hm0'] at hc2
      rw [hc1, hc2] at hsound; simpa [indexTruth] using hsound)
    have hle1 : (Xsub.card : ℝ) ≤ 1 := by exact_mod_cast le_trans (Finset.card_le_card hsub1) (by simp)
    linarith
  -- Main case: `c0 > 0` and `cA > 0`
  have hcA_pos : 0 < cA := lt_of_le_of_ne hcA_nn (Ne.symm hcA0); set cB' : ℝ := max cB 1
  have hcB'_ge1 : 1 ≤ cB' := le_max_right cB 1; have hcB_le : cB ≤ cB' := le_max_left cB 1
  have hcB'_pos : 0 < cB' := by linarith
  set C : ℝ := Real.log (c₀ / cA) / (Real.log 2 * (2 * cB'))
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hC2 : C < 2
  · have hlog_lt : Real.log (c₀ / cA) < Real.log 2 * (4 * cB') := by
      rw [div_lt_iff₀ (by positivity)] at hC2; linarith
    have hdiv_lt : c₀ / cA < (2 : ℝ) ^ (4 * cB') := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (div_pos hc0_pos hcA_pos)]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hle_exp : (2 : ℝ) ^ (4 * cB') ≤ (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hlt2 : c₀ / cA < (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) := lt_of_lt_of_le hdiv_lt hle_exp
    rw [div_lt_iff₀ hcA_pos] at hlt2
    have hneg : (2 : ℝ) ^ (-13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) *
        (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) + 13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) = 0 by ring,
        Real.rpow_zero]
    have hmul := mul_lt_mul_of_pos_right hcA_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))))
    have hrhs : c₀ * (2 : ℝ) ^ (-13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) *
        (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) = c₀ := by
      rw [mul_assoc, hneg, mul_one]
    linarith only [hmul, hrhs, hlt2]
  · push Not at hC2
    have hC_pos : 0 < C := by linarith
    have hlog_pos : 0 < Real.log (c₀ / cA) := by
      have : 0 < Real.log (c₀ / cA) / (Real.log 2 * (2 * cB')) := hC_pos
      exact (div_pos_iff_of_pos_right (by positivity)).mp this
    have htable_le : C * cA * (2 : ℝ) ^ (C * cB') ≤ c₀ := by
      set L := Real.log (c₀ / cA) / Real.log 2
      have hL_nn : 0 ≤ L := by positivity
      have hCcB : C * cB' = L / 2 := by dsimp only [C, L]; field_simp
      have h2half : (2 : ℝ) ^ (L / 2) = (c₀ / cA) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (div_pos hc0_pos hcA_pos)]
        congr 1; dsimp only [L]; field_simp
      have hC_le : C ≤ L / 2 := by have : C * cB' = L / 2 := hCcB; nlinarith
      have hLhalf : L / 2 ≤ (2 : ℝ) ^ (L / 2) := by have := real_le_two_mul_two_rpow_half hL_nn; linarith
      calc C * cA * (2 : ℝ) ^ (C * cB')
          = C * (2 : ℝ) ^ (L / 2) * cA := by rw [hCcB]; ring
        _ ≤ (2 : ℝ) ^ (L / 2) * (2 : ℝ) ^ (L / 2) * cA :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans hC_le hLhalf) (by positivity)) hcA_nn
        _ = (c₀ / cA) * cA := by rw [h2half, ← Real.rpow_add (div_pos hc0_pos hcA_pos)]; norm_num
        _ = c₀ := div_mul_cancel₀ c₀ hcA_pos.ne'
    let LA := ⌊C * cA⌋₊
    let LB := ⌊C * cB'⌋₊
    have htab_bits : (LA * 2 ^ LB : ℝ) ≤ c₀ := by
      have hLA : (LA : ℝ) ≤ C * cA := Nat.floor_le (by positivity)
      have hLB : (2 : ℝ) ^ LB ≤ (2 : ℝ) ^ (C * cB') := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      exact le_trans (mul_le_mul hLA hLB (by positivity) (by positivity)) htable_le
    -- Markov over `(x, y)` for `P.cA x y > LA or P.cB x y > LB`
    have hbad_pair : unifProb (fun p : IndexX k × IndexY k => ¬ (P.cA p.1 p.2 ≤ LA ∧ P.cB p.1 p.2 ≤ LB)) ≤
        2 / C := by
      have hA_m := unifMarkov_lt_div (fun p : IndexX k × IndexY k => (P.cA p.1 p.2 : ℝ))
        (fun _ => by positivity) (mul_pos hC_pos hcA_pos)
      have hB_m := unifMarkov_lt_div (fun p : IndexX k × IndexY k => (P.cB p.1 p.2 : ℝ))
        (fun _ => by positivity) (mul_pos hC_pos hcB'_pos)
      have hA_le : unifProb (fun p : IndexX k × IndexY k => C * cA < (P.cA p.1 p.2 : ℝ)) ≤ 1 / C :=
        le_trans hA_m (by calc _ ≤ cA / (C * cA) := div_le_div_of_nonneg_right hcA (by positivity)
          _ = 1 / C := by field_simp)
      have hB_le : unifProb (fun p : IndexX k × IndexY k => C * cB' < (P.cB p.1 p.2 : ℝ)) ≤ 1 / C :=
        le_trans hB_m (by calc _ ≤ cB / (C * cB') := div_le_div_of_nonneg_right hcB (by positivity)
          _ ≤ cB' / (C * cB') := div_le_div_of_nonneg_right hcB_le (by positivity)
          _ = 1 / C := by field_simp)
      have hun : Finset.univ.filter (fun p : IndexX k × IndexY k => ¬ (P.cA p.1 p.2 ≤ LA ∧ P.cB p.1 p.2 ≤ LB)) ⊆
          Finset.univ.filter (fun p : IndexX k × IndexY k => C * cA < (P.cA p.1 p.2 : ℝ)) ∪
          Finset.univ.filter (fun p : IndexX k × IndexY k => C * cB' < (P.cB p.1 p.2 : ℝ)) := by
        intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_and_or,
          not_le] at hp ⊢
        rcases hp with h | h
        · exact Or.inl ((Nat.floor_lt (by positivity)).mp h)
        · exact Or.inr ((Nat.floor_lt (by positivity)).mp h)
      have hcard : ((Finset.univ.filter (fun p : IndexX k × IndexY k =>
            ¬ (P.cA p.1 p.2 ≤ LA ∧ P.cB p.1 p.2 ≤ LB))).card : ℝ) ≤
          ((Finset.univ.filter (fun p : IndexX k × IndexY k => C * cA < (P.cA p.1 p.2 : ℝ))).card : ℝ) +
          ((Finset.univ.filter (fun p : IndexX k × IndexY k => C * cB' < (P.cB p.1 p.2 : ℝ))).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hun) (Finset.card_union_le _ _)
      have hu : unifProb (fun p : IndexX k × IndexY k => ¬ (P.cA p.1 p.2 ≤ LA ∧ P.cB p.1 p.2 ≤ LB)) ≤
          unifProb (fun p : IndexX k × IndexY k => C * cA < (P.cA p.1 p.2 : ℝ)) +
          unifProb (fun p : IndexX k × IndexY k => C * cB' < (P.cB p.1 p.2 : ℝ)) := by
        unfold unifProb; rw [← add_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
      linarith [show 1 / C + 1 / C = 2 / C by ring]
    -- Factor `hbad_pair` as `E_x [Pr_y [bad(x, y)]]` and apply Markov at `6 / C`
    let badY : IndexX k → ℝ := fun x =>
      unifProb (fun y : IndexY k => ¬ (P.cA x y ≤ LA ∧ P.cB x y ≤ LB))
    have hbadY_exp : unifExpect badY ≤ 2 / C := by
      have heq : unifExpect badY =
          unifProb (fun p : IndexX k × IndexY k => ¬ (P.cA p.1 p.2 ≤ LA ∧ P.cB p.1 p.2 ≤ LB)) := by
        unfold unifExpect badY unifProb
        rw [Fintype.card_prod (IndexX k) (IndexY k), Nat.cast_mul, ← Finset.sum_div, div_div,
          mul_comm (Fintype.card (IndexY k) : ℝ)]
        congr 1; rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter, Nat.cast_sum]
      rw [heq]; exact hbad_pair
    have hbadX_y : unifProb (fun x : IndexX k => 6 / C < badY x) ≤ 1 / 3 := by
      have hm := unifMarkov_lt_div badY (fun x => (unifProb_bounds _).1) (by positivity : (0 : ℝ) < 6 / C)
      calc _ ≤ (2 / C) / (6 / C) := le_trans hm (div_le_div_of_nonneg_right hbadY_exp (by positivity))
        _ = 1 / 3 := by field_simp; ring
    have hbadX_c0 : unifProb (fun x : IndexX k => 5 * c₀ < (P.c0 x : ℝ)) ≤ 1 / 5 := by
      have hm := unifMarkov_lt_div (fun x : IndexX k => (P.c0 x : ℝ)) (fun _ => by positivity)
        (by positivity : (0 : ℝ) < 5 * c₀)
      calc _ ≤ c₀ / (5 * c₀) := le_trans hm (div_le_div_of_nonneg_right hc0 (by positivity))
        _ = 1 / 5 := by field_simp
    let Xg := Finset.univ.filter (fun x : IndexX k => P.c0 x ≤ ⌊5 * c₀⌋₊ ∧ badY x ≤ 6 / C)
    have hXg_card : (7 / 15 : ℝ) * (k : ℝ) ^ k ≤ (Xg.card : ℝ) := by
      have hun : Finset.univ ⊆ Xg ∪
          Finset.univ.filter (fun x : IndexX k => 5 * c₀ < (P.c0 x : ℝ)) ∪
          Finset.univ.filter (fun x : IndexX k => 6 / C < badY x) := fun x _ => by
        simp only [Xg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : 5 * c₀ < (P.c0 x : ℝ)
        · exact Or.inl (Or.inr h1)
        · by_cases h2 : 6 / C < badY x
          · exact Or.inr h2
          · exact Or.inl (Or.inl ⟨(Nat.le_floor_iff (by positivity)).mpr (not_lt.mp h1), not_lt.mp h2⟩)
      have hcard : (k : ℝ) ^ k ≤ (Xg.card : ℝ) +
          ((Finset.univ.filter (fun x : IndexX k => 5 * c₀ < (P.c0 x : ℝ))).card : ℝ) +
          ((Finset.univ.filter (fun x : IndexX k => 6 / C < badY x)).card : ℝ) := by
        have hnat := le_trans (Finset.card_le_card hun)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        rw [Finset.card_univ, hcardX] at hnat; exact_mod_cast hnat
      unfold unifProb at hbadX_c0 hbadX_y
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (IndexX k))] at hbadX_c0 hbadX_y
      have hcardXR : (Fintype.card (IndexX k) : ℝ) = (k : ℝ) ^ k := by exact_mod_cast hcardX
      linarith
    have hXg_ne : Xg.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (Xg.card : ℝ) := lt_of_lt_of_le (by positivity) hXg_card
      exact_mod_cast this)
    -- Pigeonhole over `(firstMsg, aliceSimTable)`
    let key : IndexX k → List Bool × List Bool :=
      fun x => (P.firstMsg x, aliceSimTable (P.round2 (P.firstMsg x)) x LA LB)
    have himg : ((Xg.image key).card : ℝ) ≤ 2 * (2 : ℝ) ^ (6 * c₀) := by
      have hsub : Xg.image key ⊆
          (Xg.image P.firstMsg) ×ˢ (Xg.image fun x => aliceSimTable (P.round2 (P.firstMsg x)) x LA LB) :=
        fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
      have hc1 : ((Xg.image P.firstMsg).card : ℝ) ≤ (2 : ℝ) ^ (⌊5 * c₀⌋₊ + 1) := by
        exact_mod_cast card_list_bool_length_le ⌊5 * c₀⌋₊ (Xg.image P.firstMsg) fun m hm => by
          rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2.1
      have hc2 : ((Xg.image fun x => aliceSimTable (P.round2 (P.firstMsg x)) x LA LB).card : ℝ) ≤
          (2 : ℝ) ^ (LA * 2 ^ LB) := by
        exact_mod_cast card_list_bool_length_eq (LA * 2 ^ LB) _ fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨x, _, rfl⟩; exact aliceSimTable_length _ _ _ _
      have hprod : ((Xg.image key).card : ℝ) ≤
          ((Xg.image P.firstMsg).card : ℝ) *
            ((Xg.image fun x => aliceSimTable (P.round2 (P.firstMsg x)) x LA LB).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (by rw [Finset.card_product])
      calc ((Xg.image key).card : ℝ)
          ≤ (2 : ℝ) ^ (⌊5 * c₀⌋₊ + 1) * (2 : ℝ) ^ (LA * 2 ^ LB) :=
            le_trans hprod (mul_le_mul hc1 hc2 (by positivity) (by positivity))
        _ = 2 * (2 : ℝ) ^ ((⌊5 * c₀⌋₊ : ℝ) + ((LA * 2 ^ LB : ℕ) : ℝ)) := by
            rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) ⌊5 * c₀⌋₊,
              ← Real.rpow_natCast (2 : ℝ) (LA * 2 ^ LB),
              Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ 2 * (2 : ℝ) ^ (6 * c₀) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
            have hf : (⌊5 * c₀⌋₊ : ℝ) ≤ 5 * c₀ := Nat.floor_le (by positivity)
            have htab' : ((LA * 2 ^ LB : ℕ) : ℝ) ≤ c₀ := by push_cast; exact htab_bits
            linarith
    obtain ⟨p₀, _, hpig⟩ := finset_pigeonhole_card Xg key himg hXg_ne
    let Xsub := Xg.filter (fun x => key x = p₀)
    have hXsub_lb : (1 / 6 : ℝ) * (k : ℝ) ^ k * (2 : ℝ) ^ (-(6 * c₀)) ≤ (Xsub.card : ℝ) := by
      have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (6 * c₀) := by positivity
      have hmul : (2 : ℝ) ^ (-(6 * c₀)) * (2 : ℝ) ^ (6 * c₀) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      have h1 : (7 / 15 : ℝ) * (k : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ (6 * c₀) * (Xsub.card : ℝ) := le_trans hXg_card hpig
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(6 * c₀))).le
      have hrhs : 2 * (2 : ℝ) ^ (6 * c₀) * (Xsub.card : ℝ) * (2 : ℝ) ^ (-(6 * c₀)) = 2 * (Xsub.card : ℝ) := by
        calc _ = 2 * (Xsub.card : ℝ) * ((2 : ℝ) ^ (-(6 * c₀)) * (2 : ℝ) ^ (6 * c₀)) := by ring
          _ = 2 * (Xsub.card : ℝ) := by rw [hmul, mul_one]
      rw [hrhs] at h2
      have hpos_k : (0 : ℝ) < (k : ℝ) ^ k * (2 : ℝ) ^ (-(6 * c₀)) := by positivity
      nlinarith
    have hXsub_ne : Xsub.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (Xsub.card : ℝ) := lt_of_lt_of_le (by positivity) hXsub_lb
      exact_mod_cast this)
    obtain ⟨x₀, hx₀⟩ := hXsub_ne
    let Y_M := Finset.univ.filter (fun y : IndexY k =>
      (bobSimEvalOpt p₀.2 LA LB y (P.round2 p₀.1) [] 0).isSome)
    have hYM_lb : (1 - 6 / C) * (k : ℝ) ^ 2 ≤ (Y_M.card : ℝ) := by
      have hsub : Finset.univ.filter (fun y : IndexY k => P.cA x₀ y ≤ LA ∧ P.cB x₀ y ≤ LB) ⊆ Y_M :=
        fun y hy => by
          simp only [Y_M, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hk0 : key x₀ = p₀ := (Finset.mem_filter.mp hx₀).2
          have hm0 : P.firstMsg x₀ = p₀.1 := congrArg Prod.fst hk0
          have ht0 : aliceSimTable (P.round2 p₀.1) x₀ LA LB = p₀.2 := by
            have := congrArg Prod.snd hk0; dsimp only [key] at this; rwa [hm0] at this
          rw [← ht0]
          have hsome := bobSimEvalOpt_eq_some (LA := LA) (LB := LB) (P.round2 p₀.1) x₀ y
            (P.round2 p₀.1) [] 0 (reachesSubtree_root _ _) (by rw [zero_add, ← hm0]; exact hy.1)
            (by rw [List.length_nil, zero_add, ← hm0]; exact hy.2)
          rw [hsome]; rfl
      have hbad0 : badY x₀ ≤ 6 / C := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).2.2
      unfold badY unifProb at hbad0; rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (IndexY k))] at hbad0
      have hcompl := card_compl_filter (Finset.univ : Finset (IndexY k))
        (fun y => P.cA x₀ y ≤ LA ∧ P.cB x₀ y ≤ LB)
      have hcardYR : (Fintype.card (IndexY k) : ℝ) = (k : ℝ) ^ 2 := by rw [hcardY, sq]; push_cast; rfl
      have hcomplR : ((Finset.univ.filter (fun y : IndexY k => P.cA x₀ y ≤ LA ∧ P.cB x₀ y ≤ LB)).card : ℝ) +
          ((Finset.univ.filter (fun y : IndexY k => ¬ (P.cA x₀ y ≤ LA ∧ P.cB x₀ y ≤ LB))).card : ℝ) =
          (k : ℝ) ^ 2 := by rw [← hcardYR]; exact_mod_cast (by simpa using hcompl : _ = Fintype.card (IndexY k))
      have hle_YM : ((Finset.univ.filter (fun y : IndexY k => P.cA x₀ y ≤ LA ∧ P.cB x₀ y ≤ LB)).card : ℝ) ≤
          (Y_M.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      rw [hcardYR] at hbad0
      linarith only [hbad0, hcomplR, hle_YM,
        show (1 - 6 / C) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 - 6 / C * (k : ℝ) ^ 2 by ring]
    have hYM_mono : ∀ y ∈ Y_M, ∀ x₁ ∈ Xsub, ∀ x₂ ∈ Xsub, indexTruth x₁ y = indexTruth x₂ y := by
      intro y hy x₁ hx₁ x₂ hx₂
      obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hy).2
      have hval : ∀ x ∈ Xsub, indexTruth x y = out := fun x hx => by
        have hkx : key x = p₀ := (Finset.mem_filter.mp hx).2; have hmx : P.firstMsg x = p₀.1 := congrArg Prod.fst hkx
        have htx : aliceSimTable (P.round2 p₀.1) x LA LB = p₀.2 := by
          have := congrArg Prod.snd hkx; dsimp only [key] at this; rwa [hmx] at this
        have hsound := bobSimEvalOpt_sound (P.round2 p₀.1) x y (P.round2 p₀.1) [] 0 out
          (reachesSubtree_root _ _) (by simp) (by rwa [htx])
        have hc := hcorr x y; unfold OnePlusTwoPhaseProto.eval at hc; rw [hmx] at hc; rw [← hc, hsound]
      rw [hval x₁ hx₁, hval x₂ hx₂]
    have hrect := index_col_mono_rect_card_le hk_pos Xsub Y_M ⟨x₀, hx₀⟩ hYM_mono
    have hroot_lb : (k : ℝ) * (6 : ℝ) ^ (-(1 / (k : ℝ))) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) ≤
        (Xsub.card : ℝ) ^ (1 / (k : ℝ)) := by
      have h := Real.rpow_le_rpow (by positivity) hXsub_lb (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      refine le_trans (le_of_eq ?_) h
      have h6eq : (1 / 6 : ℝ) ^ (1 / (k : ℝ)) = (6 : ℝ) ^ (-(1 / (k : ℝ))) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        h6eq, ← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_mul hk_r.le,
        mul_one_div_cancel hk_r.ne', Real.rpow_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -(6 * c₀) * (1 / (k : ℝ)) = -(6 * c₀ / (k : ℝ)) by ring]
      ring
    have h6C_ge : (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (6 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ) ≤ 6 / C := by
      have hmul_k := mul_le_mul_of_nonneg_left hroot_lb hk_r.le
      have h1 : (1 - 6 / C) * (k : ℝ) ^ 2 ≤
          (k : ℝ) + (k : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) * (6 : ℝ) ^ (-(1 / (k : ℝ))) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ)))) :=
        le_trans hYM_lb (le_trans hrect (by linarith only [hmul_k]))
      have hk0 : (k : ℝ) ≠ 0 := hk_r.ne'
      have h1' : (k : ℝ) ^ 2 * ((2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (6 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ)) =
          (k : ℝ) * ((k : ℝ) * (6 : ℝ) ^ (-(1 / (k : ℝ))) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ)))) - (k : ℝ) := by
        field_simp
      have h2' : (1 - 6 / C) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 - (k : ℝ) ^ 2 * (6 / C) := by ring
      have h2 : (k : ℝ) ^ 2 * ((2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (6 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ)) ≤
          (k : ℝ) ^ 2 * (6 / C) := by linarith only [h1, h1', h2']
      exact le_of_mul_le_mul_left h2 (by positivity)
    have harith := awy18_lem23_12_13_arith hk hc0_lt
    have hC_lt : C < (13 / 2 : ℝ) * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) := by
      have h1 : (12 / 13 : ℝ) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) < 6 / C := lt_of_lt_of_le harith h6C_ge
      rw [lt_div_iff₀ hC_pos] at h1
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have hmul : (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      have h2 := mul_lt_mul_of_pos_right h1 hpos2
      have hlhs : (12 / 13 : ℝ) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * C * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) =
          (12 / 13 : ℝ) * C := by
        calc _ = (12 / 13 : ℝ) * C * ((2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) := by ring
          _ = (12 / 13 : ℝ) * C := by rw [hmul, mul_one]
      rw [hlhs] at h2; linarith
    have hlog_lt : Real.log (c₀ / cA) < Real.log 2 * (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) := by
      dsimp only [C] at hC_lt; rw [div_lt_iff₀ (by positivity)] at hC_lt; linarith
    have hdiv_lt : c₀ / cA < (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (div_pos hc0_pos hcA_pos)]
      exact Real.exp_lt_exp.mpr hlog_lt
    rw [div_lt_iff₀ hcA_pos] at hdiv_lt
    have hneg : (2 : ℝ) ^ (-13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) *
        (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) + 13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ)) = 0 by ring,
        Real.rpow_zero]
    have hmul := mul_lt_mul_of_pos_right hcA_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))))
    have hrhs : c₀ * (2 : ℝ) ^ (-13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) *
        (2 : ℝ) ^ (13 * cB' * (2 : ℝ) ^ (6 * c₀ / (k : ℝ))) = c₀ := by
      rw [mul_assoc, hneg, mul_one]
    linarith only [hmul, hrhs, hdiv_lt]

/-- **Randomized Two-Phase Index Lower Bound:**
Any zero-error randomized `OnePlusTwoPhaseProto` solving `k`-block Index (`2 ^ 256 <= k`)
with expected Phase-1 cost `<= C` and expected Phase-2 cost `<= C / k` satisfies
`C >= (1 / 24) * k * log_2 (log_2 k)`. -/
theorem awy18_index_two_phase_rand_lb {R : Type} [Fintype R] [Nonempty R]
    {k : ℕ} [NeZero k] (hk : 2 ^ 256 ≤ k)
    (P : RandOnePlusTwoPhaseProto R (IndexX k) (IndexY k) Bool)
    (hcorr : ∀ r x y, (P r).eval x y = indexTruth x y)
    {C : ℝ}
    (hC0 : unifExpect (fun p : R × IndexX k => ((P p.1).c0 p.2 : ℝ)) ≤ C)
    (hC2 : unifExpect (fun p : R × IndexX k × IndexY k =>
      ((P p.1).cA p.2.1 p.2.2 + (P p.1).cB p.2.1 p.2.2 : ℝ)) ≤ C / (k : ℝ)) :
    (1 / 24 : ℝ) * (k : ℝ) * (Real.log (Real.log (k : ℝ) / Real.log 2) / Real.log 2) ≤ C := by
  have hk35 : 2 ^ 35 ≤ k := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hk
  have hk_pos : 0 < k := NeZero.pos k
  have hk_r : (0 : ℝ) < k := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [log_two_bounds.1]
  set L : ℝ := Real.log (k : ℝ) / Real.log 2
  have hL_ge : (256 : ℝ) ≤ L := by
    have hk256 : ((2 : ℝ) ^ (256 : ℕ)) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog := Real.log_le_log (by positivity) hk256; rw [Real.log_pow] at hlog; norm_num at hlog
    exact (le_div_iff₀ hlog2).mpr (by linarith)
  set t : ℝ := Real.log L / Real.log 2
  have ht_ge : (8 : ℝ) ≤ t := by
    have h28 : ((2 : ℝ) ^ (8 : ℕ)) ≤ L := by norm_num; linarith
    have hlog := Real.log_le_log (by positivity) h28; rw [Real.log_pow] at hlog; norm_num at hlog
    exact (le_div_iff₀ hlog2).mpr (by linarith)
  by_contra hlt; push Not at hlt
  set C' : ℝ := max C 1; have hC'_ge1 : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := by linarith
  have hC'_lt : C' < (1 / 24 : ℝ) * (k : ℝ) * t := max_lt hlt (by
    have hk_ge : (256 : ℝ) ≤ (k : ℝ) := by
      have : 256 ≤ k := le_trans (by norm_num : 256 ≤ 2 ^ 256) hk; exact_mod_cast this
    nlinarith)
  -- Collapse randomness via weighted average `Z(r) = E_x[c0]/C' + E_{x,y}[cA]/(C'/k) + E_{x,y}[cB]/(C'/k)`
  let Z : R → ℝ := fun r =>
    unifExpect (fun x : IndexX k => ((P r).c0 x : ℝ)) / C' +
    unifExpect (fun p : IndexX k × IndexY k => ((P r).cA p.1 p.2 : ℝ)) / (C' / (k : ℝ)) +
    unifExpect (fun p : IndexX k × IndexY k => ((P r).cB p.1 p.2 : ℝ)) / (C' / (k : ℝ))
  have hZ_exp : unifExpect Z ≤ 2 := by
    have h0 : unifExpect (fun r => unifExpect (fun x : IndexX k => ((P r).c0 x : ℝ))) ≤ C' := by
      rw [← unifExpect_prod]; exact le_trans hC0 (le_max_left C 1)
    have hAB : unifExpect (fun r =>
        unifExpect (fun p : IndexX k × IndexY k => ((P r).cA p.1 p.2 : ℝ)) +
        unifExpect (fun p : IndexX k × IndexY k => ((P r).cB p.1 p.2 : ℝ))) ≤ C' / (k : ℝ) := by
      have hadd : ∀ r, unifExpect (fun p : IndexX k × IndexY k => ((P r).cA p.1 p.2 : ℝ)) +
          unifExpect (fun p : IndexX k × IndexY k => ((P r).cB p.1 p.2 : ℝ)) =
          unifExpect (fun p : IndexX k × IndexY k =>
            ((P r).cA p.1 p.2 + (P r).cB p.1 p.2 : ℝ)) := fun r => by
        rw [← unifExpect_add]
      simp_rw [hadd]; rw [← unifExpect_prod]
      exact le_trans hC2 (div_le_div_of_nonneg_right (le_max_left C 1) hk_r.le)
    have hZ_eq : unifExpect Z =
        unifExpect (fun r => unifExpect (fun x : IndexX k => ((P r).c0 x : ℝ))) / C' +
        unifExpect (fun r =>
          unifExpect (fun p : IndexX k × IndexY k => ((P r).cA p.1 p.2 : ℝ)) +
          unifExpect (fun p : IndexX k × IndexY k => ((P r).cB p.1 p.2 : ℝ))) / (C' / (k : ℝ)) := by
      have hpt : Z = fun r => (1 / C') * unifExpect (fun x : IndexX k => ((P r).c0 x : ℝ)) +
          (1 / (C' / (k : ℝ))) * (unifExpect (fun p : IndexX k × IndexY k => ((P r).cA p.1 p.2 : ℝ)) +
          unifExpect (fun p : IndexX k × IndexY k => ((P r).cB p.1 p.2 : ℝ))) :=
        funext fun r => by dsimp only [Z]; ring
      rw [hpt, unifExpect_add, unifExpect_const_mul, unifExpect_const_mul]; ring
    rw [hZ_eq]
    have h1 : unifExpect (fun r => unifExpect (fun x : IndexX k => ((P r).c0 x : ℝ))) / C' ≤ 1 :=
      (div_le_one hC'_pos).mpr h0
    have h2 : unifExpect (fun r =>
        unifExpect (fun p : IndexX k × IndexY k => ((P r).cA p.1 p.2 : ℝ)) +
        unifExpect (fun p : IndexX k × IndexY k => ((P r).cB p.1 p.2 : ℝ))) / (C' / (k : ℝ)) ≤ 1 :=
      (div_le_one (div_pos hC'_pos hk_r)).mpr hAB
    linarith
  obtain ⟨r₀, hr₀⟩ := exists_le_unifExpect Z; have hZr₀ : Z r₀ ≤ 2 := le_trans hr₀ hZ_exp
  have hnn0 : 0 ≤ unifExpect (fun x : IndexX k => ((P r₀).c0 x : ℝ)) / C' := by
    unfold unifExpect
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hC'_pos.le
  have hnnA : 0 ≤ unifExpect (fun p : IndexX k × IndexY k => ((P r₀).cA p.1 p.2 : ℝ)) / (C' / (k : ℝ)) := by
    unfold unifExpect
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
  have hnnB : 0 ≤ unifExpect (fun p : IndexX k × IndexY k => ((P r₀).cB p.1 p.2 : ℝ)) / (C' / (k : ℝ)) := by
    unfold unifExpect
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
  have hc0_r₀ : unifExpect (fun x : IndexX k => ((P r₀).c0 x : ℝ)) ≤ 2 * C' :=
    (div_le_iff₀ hC'_pos).mp (by dsimp only [Z] at hZr₀; linarith)
  have hcA_r₀ : unifExpect (fun p : IndexX k × IndexY k => ((P r₀).cA p.1 p.2 : ℝ)) ≤ 2 * C' / (k : ℝ) := by
    have h1 : unifExpect (fun p : IndexX k × IndexY k => ((P r₀).cA p.1 p.2 : ℝ)) / (C' / (k : ℝ)) ≤ 2 := by
      dsimp only [Z] at hZr₀; linarith only [hZr₀, hnn0, hnnB]
    have h2 := (div_le_iff₀ (div_pos hC'_pos hk_r)).mp h1
    linarith only [h2, show 2 * (C' / (k : ℝ)) = 2 * C' / (k : ℝ) by ring]
  have hcB_r₀ : unifExpect (fun p : IndexX k × IndexY k => ((P r₀).cB p.1 p.2 : ℝ)) ≤ 2 * C' / (k : ℝ) := by
    have h1 : unifExpect (fun p : IndexX k × IndexY k => ((P r₀).cB p.1 p.2 : ℝ)) / (C' / (k : ℝ)) ≤ 2 := by
      dsimp only [Z] at hZr₀; linarith only [hZr₀, hnn0, hnnA]
    have h2 := (div_le_iff₀ (div_pos hC'_pos hk_r)).mp h1
    linarith only [h2, show 2 * (C' / (k : ℝ)) = 2 * C' / (k : ℝ) by ring]
  have hlb := awy18_index_two_phase_lb hk35 (P r₀) (hcorr r₀) hc0_r₀ hcA_r₀ hcB_r₀
  have h2t : (2 : ℝ) ^ t = L := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * t = Real.log L := by dsimp only [t]; field_simp
    rw [this, Real.exp_log (by linarith)]
  have ht_lt_L : t < L := by
    have h1 := real_le_two_rpow (x := t / 2) (by linarith)
    have h2 : (2 : ℝ) ^ (t / 2) ≥ 16 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show (4 : ℝ) ≤ t / 2 by linarith)
      norm_num at this; exact this
    have hsq : (2 : ℝ) ^ (t / 2) * (2 : ℝ) ^ (t / 2) = L := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show t / 2 + t / 2 = t by ring, h2t]
    nlinarith
  rcases hlb with h1 | h2
  · have h1' : (1 / 7 : ℝ) * (k : ℝ) * L ≤ 2 * C' := h1; nlinarith
  · have h6c : 6 * (2 * C') / (k : ℝ) < t / 2 := by
      rw [div_lt_iff₀ hk_r]; nlinarith
    have h2_6c : (2 : ℝ) ^ (6 * (2 * C') / (k : ℝ)) < (2 : ℝ) ^ (t / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h6c
    have h13_lt : 13 * max (2 * C' / (k : ℝ)) 1 < (2 : ℝ) ^ (t / 2) := by
      have hu : 0 ≤ t / 2 - 4 := by linarith
      have hexp : 16 * (1 + (2 / 3 : ℝ) * (t / 2 - 4)) ≤ (2 : ℝ) ^ (t / 2) := by
        have h1 : 1 + (2 / 3 : ℝ) * (t / 2 - 4) ≤ (2 : ℝ) ^ (t / 2 - 4) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := Real.add_one_le_exp (Real.log 2 * (t / 2 - 4)); have hlb2 := log_two_bounds.1; nlinarith
        have h2 : (2 : ℝ) ^ (t / 2) = 16 * (2 : ℝ) ^ (t / 2 - 4) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
        rw [h2]; linarith
      have hcB_lt : 2 * C' / (k : ℝ) < t / 12 := by rw [div_lt_iff₀ hk_r]; nlinarith
      have hmax : max (2 * C' / (k : ℝ)) 1 ≤ max (t / 12) 1 := max_le_max hcB_lt.le le_rfl
      rcases le_total (t / 12) 1 with hle | hle <;> [rw [max_eq_right hle] at hmax; rw [max_eq_left hle] at hmax] <;>
        nlinarith
    have hexp_lt_L : 13 * max (2 * C' / (k : ℝ)) 1 * (2 : ℝ) ^ (6 * (2 * C') / (k : ℝ)) < L := by
      calc _ < (2 : ℝ) ^ (t / 2) * (2 : ℝ) ^ (t / 2) :=
            mul_lt_mul'' h13_lt h2_6c (by positivity) (by positivity)
        _ = L := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show t / 2 + t / 2 = t by ring, h2t]
    have hpow_gt : (1 / (k : ℝ)) < (2 : ℝ) ^ (-13 * max (2 * C' / (k : ℝ)) 1 * (2 : ℝ) ^ (6 * (2 * C') / (k : ℝ))) := by
      have h1k : (1 / (k : ℝ)) = (2 : ℝ) ^ (-L) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * -L = -Real.log (k : ℝ) := by dsimp only [L]; field_simp
        rw [this, Real.exp_neg, Real.exp_log hk_r, one_div]
      rw [h1k]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hmul := mul_lt_mul_of_pos_left hpow_gt (by positivity : (0 : ℝ) < 2 * C'); rw [mul_one_div] at hmul; linarith

/-- Embed `IndexX k` into `OSISubset n k` for `k * k <= n` via block-offset encoding
`i |-> i * k + x i`. -/
def indexToOSI {n k : ℕ} (hn : k * k ≤ n) (x : IndexX k) : OSISubset n k :=
  ⟨Finset.univ.image (fun i : Fin k => ⟨i.1 * k + (x i).1, by nlinarith [i.isLt, (x i).isLt]⟩), by
    rw [Finset.card_image_of_injective _ fun i₁ i₂ heq => by
      have hv := congrArg Fin.val heq; dsimp only at hv; have h1 := (x i₁).isLt; have h2 := (x i₂).isLt
      exact Fin.ext (by nlinarith)]
    simp⟩

/-- Embed `IndexY k = Fin k x Fin k` into `Fin n` for `k * k <= n` via `(i, v) |-> i * k + v`. -/
def indexYToFin {n k : ℕ} (hn : k * k ≤ n) (y : IndexY k) : Fin n :=
  ⟨y.1.1 * k + y.2.1, by nlinarith [y.1.isLt, y.2.isLt]⟩

/-- Membership in `indexToOSI hn x` matches `indexTruth x y` exactly. -/
theorem mem_indexToOSI_iff {n k : ℕ} (hn : k * k ≤ n) (x : IndexX k) (y : IndexY k) :
    decide (indexYToFin hn y ∈ (indexToOSI hn x).1) = indexTruth x y := by
  simp only [indexToOSI, indexYToFin, indexTruth, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, hi⟩
    have h1 := (x i).isLt; have h2 := y.2.isLt
    have hi_eq : i = y.1 := Fin.ext (by nlinarith); subst hi_eq; exact Nat.add_left_cancel hi
  · intro heq; exact ⟨y.1, by rw [heq]⟩

/-- Pull back an `OnlineProtoTree` along input maps `fX : X' -> X` and `fY : Y' -> Y`. -/
def OnlineProtoTree.pullback {X_t X' Y_t Y' Out : Type} (fX : X' → X_t) (fY : Y' → Y_t) :
    {s r : ℕ} → OnlineProtoTree X_t Y_t Out s r → OnlineProtoTree X' Y' Out s r
  | _, _, .done => .done
  | _, _, .stageDone out next =>
      .stageDone (fun ys => out (fun j => fY (ys j))) (next.pullback fX fY)
  | _, _, .alice msg l r =>
      .alice (fun x ys => msg (fX x) (fun j => fY (ys j))) (l.pullback fX fY) (r.pullback fX fY)
  | _, _, .bob msg l r =>
      .bob (fun ys => msg (fun j => fY (ys j))) (l.pullback fX fY) (r.pullback fX fY)

/-- Exact evaluation and cost preservation under `OnlineProtoTree.pullback`. -/
theorem OnlineProtoTree.pullback_spec {X_t X' Y_t Y' Out : Type} (fX : X' → X_t) (fY : Y' → Y_t) :
    ∀ {s r : ℕ} (t : OnlineProtoTree X_t Y_t Out s r) (x : X') (y : Fin (s + r) → Y'),
      (t.pullback fX fY).evalList x y = t.evalList (fX x) (fun j => fY (y j)) ∧
      (t.pullback fX fY).totalCost x y = t.totalCost (fX x) (fun j => fY (y j))
  | _, _, .done, _, _ => ⟨rfl, rfl⟩
  | _, _, .stageDone out next, x, y => by
    have ih := next.pullback_spec fX fY x (fun i => y ⟨i.1, by omega⟩)
    simp only [OnlineProtoTree.pullback, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    exact ⟨congrArg₂ List.cons rfl ih.1, ih.2⟩
  | s, _, .alice msg l r, x, y => by
    have ihl := l.pullback_spec fX fY x y; have ihr := r.pullback_spec fX fY x y
    simp only [OnlineProtoTree.pullback, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    rw [show takePrefix s (by omega) (fun j => fY (y j)) = fun j => fY (takePrefix s (by omega) y j) from rfl]
    by_cases hb : msg (fX x) (fun j => fY (takePrefix s (by omega) y j)) = true
    · simp only [hb, ↓reduceIte]; exact ⟨ihr.1, congrArg (1 + ·) ihr.2⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨ihl.1, congrArg (1 + ·) ihl.2⟩
  | s, _, .bob msg l r, x, y => by
    have ihl := l.pullback_spec fX fY x y; have ihr := r.pullback_spec fX fY x y
    simp only [OnlineProtoTree.pullback, OnlineProtoTree.evalList, OnlineProtoTree.totalCost]
    rw [show takePrefix (s + 1) (by omega) (fun j => fY (y j)) =
      fun j => fY (takePrefix (s + 1) (by omega) y j) from rfl]
    by_cases hb : msg (fun j => fY (takePrefix (s + 1) (by omega) y j)) = true
    · simp only [hb, ↓reduceIte]; exact ⟨ihr.1, congrArg (1 + ·) ihr.2⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨ihl.1, congrArg (1 + ·) ihl.2⟩

/-- **`Theorem 4.1` (ECCC TR17-066 `Theorem 2.1`): `Omega(k log log k)` Lower Bound for `OSI`:**
Every zero-error randomized `k`-stage online protocol for Online Set Intersection (`OSI`)
over universe `n >= k ^ 2` with `k >= 2 ^ 256` incurs expected communication cost at least
`(1 / 24) * k * log_2 (log_2 k)` on the uniform `Index`-embedded distribution, and hence
admits a worst-case input `(X, y)` with expected cost at least `(1 / 24) * k * log_2 (log_2 k)`. -/
theorem awy18_osi_omega_k_loglog_k_lb {R : Type} [Fintype R] [Nonempty R]
    {n k : ℕ} [NeZero k] (hk : 2 ^ 256 ≤ k) (hn : k * k ≤ n)
    (P : RandOnlineProto R (OSISubset n k) (Fin n) Bool k)
    (hcorr : ∀ (r : R) (X : OSISubset n k) (y : Fin k → Fin n),
      (P r).evalList X (fun i => y ⟨i.1, by omega⟩) = List.ofFn (fun i : Fin k => decide (y i ∈ X.1))) :
    (1 / 24 : ℝ) * (k : ℝ) * (Real.log (Real.log (k : ℝ) / Real.log 2) / Real.log 2) ≤
      unifExpect (fun p : R × IndexX k × (Fin k → IndexY k) =>
        ((P p.1).totalCost (indexToOSI hn p.2.1) (fun j => indexYToFin hn (p.2.2 ⟨j.1, by omega⟩)) : ℝ)) ∧
    ∃ (X : OSISubset n k) (y : Fin k → Fin n),
      (1 / 24 : ℝ) * (k : ℝ) * (Real.log (Real.log (k : ℝ) / Real.log 2) / Real.log 2) ≤
        unifExpect (fun r : R => ((P r).totalCost X (fun j => y ⟨j.1, by omega⟩) : ℝ)) := by
  let Pidx : RandOnlineProto R (IndexX k) (IndexY k) Bool k :=
    fun r => (P r).pullback (indexToOSI hn) (indexYToFin hn)
  let Q : RandOnePlusTwoPhaseProto (R × Fin k × (Fin k → IndexY k)) (IndexX k) (IndexY k) Bool := toTwoPhaseProto Pidx
  have hQ_corr : ∀ r' x y, (Q r').eval x y = indexTruth x y := by
    rintro ⟨r, i₀, yPre⟩ x y
    have hsp := (online_to_twoPhase_of_iid Pidx x).1 r i₀ yPre y; dsimp only [Q]; rw [hsp.1]
    have hpb := (P r).pullback_spec (indexToOSI hn) (indexYToFin hn) x
      (fun j => spliceAt i₀ yPre y ⟨j.1, by omega⟩)
    have hco := hcorr r (indexToOSI hn x) (fun j => indexYToFin hn (spliceAt i₀ yPre y j))
    have hget : ∀ (L₁ L₂ : List Bool) (h : L₁ = L₂) (h1 : i₀.1 < L₁.length),
        L₁[i₀.1]'h1 = L₂[i₀.1]'(h ▸ h1) := by rintro _ _ rfl _; rfl
    rw [hget _ _ (hpb.1.trans hco)]; simp only [List.getElem_ofFn, spliceAt, ↓reduceIte, mem_indexToOSI_iff]
  set Ecost : ℝ := unifExpect (fun p : R × IndexX k × (Fin k → IndexY k) =>
    ((P p.1).totalCost (indexToOSI hn p.2.1) (fun j => indexYToFin hn (p.2.2 ⟨j.1, by omega⟩)) : ℝ))
  have hE_eq : Ecost = unifExpect (fun x : IndexX k =>
      unifExpect (fun p : R × (Fin k → IndexY k) =>
        ((Pidx p.1).totalCost x (fun j => p.2 ⟨j.1, by omega⟩) : ℝ))) := by
    let e : (R × IndexX k × (Fin k → IndexY k)) ≃ IndexX k × (R × (Fin k → IndexY k)) :=
      ⟨fun p => (p.2.1, p.1, p.2.2), fun q => (q.2.1, q.1, q.2.2), fun _ => rfl, fun _ => rfl⟩
    rw [← unifExpect_prod]; dsimp only [Ecost]; unfold unifExpect; rw [Fintype.card_congr e]
    refine congrArg (· / _) (Fintype.sum_equiv e _ _ fun p => ?_)
    have hpb := (P p.1).pullback_spec (indexToOSI hn) (indexYToFin hn) p.2.1
      (fun j => p.2.2 ⟨j.1, by omega⟩)
    simp only [e, Equiv.coe_fn_mk, Pidx]; rw [hpb.2]
  have hQ0 : unifExpect (fun p : (R × Fin k × (Fin k → IndexY k)) × IndexX k =>
      ((Q p.1).c0 p.2 : ℝ)) ≤ Ecost := by
    let e : ((R × Fin k × (Fin k → IndexY k)) × IndexX k) ≃
        IndexX k × (R × Fin k × (Fin k → IndexY k)) := Equiv.prodComm _ _
    have hswap : unifExpect (fun p : (R × Fin k × (Fin k → IndexY k)) × IndexX k => ((Q p.1).c0 p.2 : ℝ)) =
        unifExpect (fun x : IndexX k => unifExpect (fun r' => ((Q r').c0 x : ℝ))) := by
      rw [← unifExpect_prod]; unfold unifExpect; rw [Fintype.card_congr e]
      exact congrArg (· / _) (Fintype.sum_equiv e _ _ fun _ => rfl)
    rw [hswap, hE_eq]; exact unifExpect_le_of_le fun x => (online_to_twoPhase_of_iid Pidx x).2.1
  have hQ2 : unifExpect (fun p : (R × Fin k × (Fin k → IndexY k)) × IndexX k × IndexY k =>
      ((Q p.1).cA p.2.1 p.2.2 + (Q p.1).cB p.2.1 p.2.2 : ℝ)) ≤ Ecost / (k : ℝ) := by
    let e : ((R × Fin k × (Fin k → IndexY k)) × IndexX k × IndexY k) ≃
        IndexX k × ((R × Fin k × (Fin k → IndexY k)) × IndexY k) :=
      ⟨fun p => (p.2.1, p.1, p.2.2), fun q => (q.2.1, q.1, q.2.2), fun _ => rfl, fun _ => rfl⟩
    have hswap : unifExpect (fun p : (R × Fin k × (Fin k → IndexY k)) × IndexX k × IndexY k =>
          ((Q p.1).cA p.2.1 p.2.2 + (Q p.1).cB p.2.1 p.2.2 : ℝ)) =
        unifExpect (fun x : IndexX k => unifExpect (fun p : (R × Fin k × (Fin k → IndexY k)) × IndexY k =>
          ((Q p.1).cA x p.2 + (Q p.1).cB x p.2 : ℝ))) := by
      rw [← unifExpect_prod]; unfold unifExpect; rw [Fintype.card_congr e]
      exact congrArg (· / _) (Fintype.sum_equiv e _ _ fun _ => rfl)
    rw [hswap, hE_eq]
    have hpt : ∀ x : IndexX k,
        unifExpect (fun p : (R × Fin k × (Fin k → IndexY k)) × IndexY k =>
          ((Q p.1).cA x p.2 + (Q p.1).cB x p.2 : ℝ)) =
        (1 / (k : ℝ)) * unifExpect (fun p : R × (Fin k → IndexY k) =>
          ((Pidx p.1).totalCost x (fun j => p.2 ⟨j.1, by omega⟩) : ℝ)) := fun x => by
      rw [(online_to_twoPhase_of_iid Pidx x).2.2, one_div_mul_eq_div]
    simp_rw [hpt]; rw [unifExpect_const_mul, one_div_mul_eq_div]
  have havg := awy18_index_two_phase_rand_lb hk Q hQ_corr hQ0 hQ2
  refine ⟨havg, ?_⟩
  let costAt : IndexX k × (Fin k → IndexY k) → ℝ := fun q =>
    unifExpect (fun r : R =>
      ((P r).totalCost (indexToOSI hn q.1) (fun j => indexYToFin hn (q.2 ⟨j.1, by omega⟩)) : ℝ))
  have hE_avg : unifExpect costAt = Ecost := by
    let e : (IndexX k × (Fin k → IndexY k)) × R ≃ R × IndexX k × (Fin k → IndexY k) := Equiv.prodComm _ _
    rw [show unifExpect costAt = unifExpect (fun p : (IndexX k × (Fin k → IndexY k)) × R =>
      ((P p.2).totalCost (indexToOSI hn p.1.1) (fun j => indexYToFin hn (p.1.2 ⟨j.1, by omega⟩)) : ℝ))
      from (unifExpect_prod _).symm]
    dsimp only [Ecost]; unfold unifExpect; rw [Fintype.card_congr e]
    exact congrArg (· / _) (Fintype.sum_equiv e _ _ fun _ => rfl)
  obtain ⟨q₀, hq₀⟩ := exists_le_unifExpect (fun q => -costAt q)
  have hneg_exp : unifExpect (fun q => -costAt q) = -unifExpect costAt := by
    have := unifExpect_const_mul (-1 : ℝ) costAt; simpa [neg_one_mul] using this
  rw [hneg_exp, hE_avg] at hq₀; exact ⟨indexToOSI hn q₀.1, fun i => indexYToFin hn (q₀.2 i), by linarith⟩

end IndexTwoPhaseAndOSILowerBound



