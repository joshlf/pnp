/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import PNP.Hastad14CommonDecisionTreeCore

/-!
# Håstad (2014) Iterative Circuit Collapse, Exact Restriction Composition, & Shallow-DT Parity Orthogonality

This module builds on `PNP.Hastad14CommonDecisionTreeCore` to establish the three structural
engines needed for Håstad's (2014 *SICOMP*) optimal `AC⁰` parity-correlation lower bound:

1. **Exact Restriction Composition & Rational Chernoff Binomial Lower Tail (`Section 1`):**
   - `compRestr_weight_eq` and `iterCompRestr_weight_eq`: proves that composing independent random
     restrictions `ρ₁ ~ R_{p₁}`, `ρ₂ ~ R_{p₂}` yields the exact product distribution `R_{p₁ · p₂}`
     (and inductively `R_{∏ p_j}` across arbitrary lists of probabilities).
   - `mgf_liveOn_eq`, `binomial_liveOn_lower_tail`, `binomial_stars_lower_tail`, and
     `binomial_stars_lower_tail_half`: pure rational moment-generating-function Chernoff tail bounds
     proving that at least `⌊|U| / (4 q)⌋` (and `⌊|U| / (2 q)⌋`) coordinates of any subset `U`
     remain live under `R_{1/q}` with probability `≥ 1 - 2^{-Ω(|U| / q)}`.
2. **Exact Zero-Correlation of Shallow Decision Trees with `PARITY` (`Section 2`):**
   - `parityOn`, `parityFn`, `chi`, `corrSumInt`, `corr`, Law of Total Expectation over `R_p`
     (`corr_eq_sum_restrWeight`), and leaf-wise correlation convexity (`abs_corr_le_of_allLive`).
   - `dt_parityOn_corr_zero`, `dt_parity_corrSumInt_zero`, and `dt_parity_corr_zero`: proves
     unconditionally that ANY Boolean decision tree of depth strictly less than `|U|` (resp. `n`)
     has **exact zero correlation** with `PARITY_U` (resp. `PARITY_n`).
3. **Layered/DAG `AC⁰` Circuits & Iterative Multi-Switching Collapse (`Section 3`):**
   - Models general acyclic unbounded fan-in `AC⁰` DAG circuits (`AC0Dag n`) with exact depth
     convention (`d = 0` literals/constants, `d = 1` terms/clauses, `d = 2` DNFs/CNFs, `d ≥ 2`
     general depth-`d` circuits) and generalized bottom-`k` DAG circuits (`KBottomDag n`).
   - Proves `kBottomDag_collapse_layer` (one round of Håstad multi-switching collapses depth `h + 1`
     to depth `≤ h` with bottom width `≤ s` and unchanged gate count `≤ S` at every leaf of the
     common PDT) and `hastad14_depth_d_collapse` (full iterative depth-`d` collapse yielding the
     sharp `n / (1536 · (log₂ S + 1))^{d - 1}` exponent).
-/

set_option maxHeartbeats 1600000

namespace PNP.Hastad14CircuitCollapseCore

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore

/-! ## Section 1: Exact Restriction Composition & Rational Chernoff Lower Tail -/

/-- Single-coordinate composition on `Option Bool`. -/
def compCoord (o₁ o₂ : Option Bool) : Option Bool :=
  match o₁ with
  | some b => some b
  | none => o₂

/-- Exact single-coordinate marginal identity for composing `R_{p₁}` and `R_{p₂}`. -/
theorem sum_compCoord_weight (p₁ p₂ : ℚ) (o : Option Bool) :
    ∑ a : Option Bool × Option Bool,
      (if compCoord a.1 a.2 = o then coordWeight p₁ a.1 * coordWeight p₂ a.2 else 0) =
      coordWeight (p₁ * p₂) o := by
  rw [Fintype.sum_prod_type]
  cases o with
  | none =>
      simp only [Fintype.sum_option, Fintype.sum_bool, compCoord, coordWeight]
      simp only [↓reduceIte, reduceCtorEq]
      ring
  | some b =>
      cases b <;>
      · simp only [Fintype.sum_option, Fintype.sum_bool, compCoord, coordWeight]
        simp only [↓reduceIte, reduceCtorEq, Option.some.injEq, Bool.true_eq_false,
          Bool.false_eq_true]
        ring

/-- Exact marginal weight of a target restriction `ρ` under independent composition
`ρ₁ ∘ ρ₂` with `ρ₁ ~ R_{p₁}` and `ρ₂ ~ R_{p₂}`. -/
theorem compRestr_marginal_eq {n : Nat} (p₁ p₂ : ℚ) (ρ : Restr n) :
    ∑ ρ₁ : Restr n, ∑ ρ₂ : Restr n,
      (if compRestr ρ₁ ρ₂ = ρ then restrWeight p₁ ρ₁ * restrWeight p₂ ρ₂ else 0) =
      restrWeight (p₁ * p₂) ρ := by
  let e : (Restr n × Restr n) ≃ (Fin n → Option Bool × Option Bool) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hrew :
      (∑ ρ₁ : Restr n, ∑ ρ₂ : Restr n,
        if compRestr ρ₁ ρ₂ = ρ then restrWeight p₁ ρ₁ * restrWeight p₂ ρ₂ else 0) =
      ∑ f : Fin n → Option Bool × Option Bool,
        ∏ i : Fin n,
          (if compCoord (f i).1 (f i).2 = ρ i then
            coordWeight p₁ (f i).1 * coordWeight p₂ (f i).2
          else 0) := by
    rw [← Fintype.sum_prod_type (f := fun p : Restr n × Restr n =>
      if compRestr p.1 p.2 = ρ then restrWeight p₁ p.1 * restrWeight p₂ p.2 else 0)]
    rw [← Fintype.sum_equiv e _ _ (fun p => ?_)]
    simp only [e, Equiv.coe_fn_mk]
    by_cases hcomp : compRestr p.1 p.2 = ρ
    · simp only [hcomp, ↓reduceIte, restrWeight_eq_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hi : compCoord (p.1 i) (p.2 i) = ρ i := congrFun hcomp i
      simp only [hi, ↓reduceIte]
    · simp only [hcomp, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      have hex : ∃ i : Fin n, compCoord (p.1 i) (p.2 i) ≠ ρ i := by
        by_contra hall
        push Not at hall
        apply hcomp
        funext i
        exact hall i
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, by simp only [hi, ↓reduceIte]⟩
  have hps := Fintype.prod_sum (fun (i : Fin n) (a : Option Bool × Option Bool) =>
    if compCoord a.1 a.2 = ρ i then coordWeight p₁ a.1 * coordWeight p₂ a.2 else 0)
  rw [hrew, ← hps]
  rw [restrWeight_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact sum_compCoord_weight p₁ p₂ (ρ i)

/-- **Exact Composition of Independent Random Restrictions (`compRestr_weight_eq`)**:
For any `p₁, p₂ : ℚ` and any observable `f : Restr n → ℚ`, taking expectation over independent
`ρ₁ ~ R_{p₁}` and `ρ₂ ~ R_{p₂}` evaluated at `compRestr ρ₁ ρ₂` equals taking expectation over
a single `ρ ~ R_{p₁ · p₂}`. -/
theorem compRestr_weight_eq {n : Nat} (p₁ p₂ : ℚ) (f : Restr n → ℚ) :
    ∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ *
      (∑ ρ₂ : Restr n, restrWeight p₂ ρ₂ * f (compRestr ρ₁ ρ₂)) =
    ∑ ρ : Restr n, restrWeight (p₁ * p₂) ρ * f ρ := by
  have h1 :
      (∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ *
        (∑ ρ₂ : Restr n, restrWeight p₂ ρ₂ * f (compRestr ρ₁ ρ₂))) =
      ∑ ρ₁ : Restr n, ∑ ρ₂ : Restr n,
        (restrWeight p₁ ρ₁ * restrWeight p₂ ρ₂) * f (compRestr ρ₁ ρ₂) := by
    apply Finset.sum_congr rfl; intro ρ₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ρ₂ _; ring
  rw [h1]
  have h2 :
      (∑ ρ : Restr n, restrWeight (p₁ * p₂) ρ * f ρ) =
      ∑ ρ : Restr n, ∑ ρ₁ : Restr n, ∑ ρ₂ : Restr n,
        (if compRestr ρ₁ ρ₂ = ρ then restrWeight p₁ ρ₁ * restrWeight p₂ ρ₂ * f ρ else 0) := by
    apply Finset.sum_congr rfl; intro ρ _
    rw [← compRestr_marginal_eq p₁ p₂ ρ, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ρ₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ρ₂ _
    split_ifs <;> ring
  rw [h2]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ρ₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ρ₂ _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Iterated expectation under a list of independent random restrictions with survival
probabilities `ps : List ℚ`. -/
def iterRestrExp {n : Nat} : List ℚ → (Restr n → ℚ) → ℚ
  | [], f => f (emptyRestr n)
  | p :: ps, f => ∑ ρ : Restr n, restrWeight p ρ * iterRestrExp ps (fun ρ' => f (compRestr ρ ρ'))

/-- **Exact Iterated Restriction Composition (`iterCompRestr_weight_eq`)**:
Composing independent random restrictions with survival probabilities `ps = [p₁, …, p_r]` yields
the exact product distribution `R_{ps.prod}`! -/
theorem iterCompRestr_weight_eq {n : Nat} :
    ∀ (ps : List ℚ) (f : Restr n → ℚ),
      iterRestrExp ps f = ∑ ρ : Restr n, restrWeight ps.prod ρ * f ρ
  | [], f => by
      simp only [iterRestrExp, List.prod_nil]
      symm
      rw [Finset.sum_eq_single (emptyRestr n)]
      · have hst : stars (emptyRestr n) = n := by
          simp [stars, liveVars, emptyRestr]
        simp [restrWeight, hst]
      · intro ρ _ hne
        have hlt : stars ρ < n := by
          have hle := stars_le ρ
          by_contra hge
          have heq : stars ρ = n := by omega
          apply hne
          funext i
          have hall : liveVars ρ = Finset.univ :=
            Finset.eq_univ_of_card (liveVars ρ) (by simpa [stars] using heq)
          have hmem : i ∈ liveVars ρ := hall ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2
        have hsub : 0 < n - stars ρ := by omega
        simp [restrWeight, zero_pow (Nat.ne_of_gt hsub)]
      · intro h; exact absurd (Finset.mem_univ _) h
  | p :: ps, f => by
      simp only [iterRestrExp, List.prod_cons]
      have hcongr :
          (∑ ρ : Restr n, restrWeight p ρ * iterRestrExp ps (fun ρ' => f (compRestr ρ ρ'))) =
          ∑ ρ : Restr n, restrWeight p ρ *
            (∑ ρ' : Restr n, restrWeight ps.prod ρ' * f (compRestr ρ ρ')) := by
        apply Finset.sum_congr rfl; intro ρ _
        rw [iterCompRestr_weight_eq ps]
      rw [hcongr, compRestr_weight_eq]

/-- Number of live (`none`) coordinates of `ρ` inside a target subset `U ⊆ Fin n`. -/
def liveOn {n : Nat} (U : Finset (Fin n)) (ρ : Restr n) : Nat :=
  (U.filter (fun i => ρ i = none)).card

/-- `liveOn Finset.univ ρ = stars ρ`. -/
@[simp] theorem liveOn_univ {n : Nat} (ρ : Restr n) :
    liveOn (Finset.univ : Finset (Fin n)) ρ = stars ρ := rfl

/-- Exact moment generating function of `liveOn U ρ` under `R_p`:
`𝔼_{ρ ~ R_p}[c^{liveOn U ρ}] = (p * c + (1 - p)) ^ U.card`. -/
theorem mgf_liveOn_eq {n : Nat} (U : Finset (Fin n)) (p c : ℚ) :
    ∑ ρ : Restr n, restrWeight p ρ * c ^ liveOn U ρ = (p * c + (1 - p)) ^ U.card := by
  have hterm : ∀ ρ : Restr n,
      restrWeight p ρ * c ^ liveOn U ρ =
        ∏ i : Fin n, coordWeight p (ρ i) * (if i ∈ U ∧ ρ i = none then c else 1) := by
    intro ρ
    rw [restrWeight_eq_prod, Finset.prod_mul_distrib]
    congr 1
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => i ∈ U ∧ ρ i = none)
      (f := fun i => if i ∈ U ∧ ρ i = none then c else 1)).symm
    rw [hsplit]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∈ U ∧ ρ i = none),
        (if i ∈ U ∧ ρ i = none then c else 1) = c ^ liveOn U ρ := by
      trans (∏ _i ∈ Finset.univ.filter (fun i => i ∈ U ∧ ρ i = none), c)
      · apply Finset.prod_congr rfl; intro i hi
        have h := (Finset.mem_filter.mp hi).2; simp [h]
      · rw [Finset.prod_const]
        congr 1
        unfold liveOn
        congr 1
        ext i
        simp [Finset.mem_filter]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ (i ∈ U ∧ ρ i = none)),
        (if i ∈ U ∧ ρ i = none then c else 1) = 1 := by
      trans (∏ _i ∈ Finset.univ.filter (fun i => ¬ (i ∈ U ∧ ρ i = none)), (1 : ℚ))
      · apply Finset.prod_congr rfl; intro i hi
        have h := (Finset.mem_filter.mp hi).2; simp [h]
      · exact Finset.prod_const_one
    rw [h1, h2, mul_one]
  simp_rw [hterm]
  have hps := Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
    coordWeight p o * (if i ∈ U ∧ o = none then c else 1))
  rw [← hps]
  have hsplitU := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => i ∈ U)
    (f := fun i => ∑ o : Option Bool, coordWeight p o * (if i ∈ U ∧ o = none then c else 1))).symm
  rw [hsplitU]
  have hU : ∏ i ∈ Finset.univ.filter (fun i => i ∈ U),
      (∑ o : Option Bool, coordWeight p o * (if i ∈ U ∧ o = none then c else 1)) =
      (p * c + (1 - p)) ^ U.card := by
    trans (∏ _i ∈ Finset.univ.filter (fun i => i ∈ U), (p * c + (1 - p)))
    · apply Finset.prod_congr rfl; intro i hi
      have hiU : i ∈ U := (Finset.mem_filter.mp hi).2
      simp only [hiU, true_and, Fintype.sum_option, Fintype.sum_bool, coordWeight, ↓reduceIte,
        reduceCtorEq]
      ring
    · rw [Finset.prod_const]
      congr 1
      have : Finset.univ.filter (fun i : Fin n => i ∈ U) = U := by ext i; simp
      rw [this]
  have hnotU : ∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ U),
      (∑ o : Option Bool, coordWeight p o * (if i ∈ U ∧ o = none then c else 1)) = 1 := by
    trans (∏ _i ∈ Finset.univ.filter (fun i => ¬ i ∈ U), (1 : ℚ))
    · apply Finset.prod_congr rfl; intro i hi
      have hniU : i ∉ U := (Finset.mem_filter.mp hi).2
      simp only [hniU, false_and, ↓reduceIte, mul_one, sum_coordWeight]
    · exact Finset.prod_const_one
  rw [hU, hnotU, mul_one]

/-- Elementary rational Bernoulli inequality: `(1 + x) ^ m ≥ 1 + m * x` for `x ≥ 0`. -/
theorem bernoulli_ge {x : ℚ} (hx : 0 ≤ x) : ∀ m : Nat, 1 + (m : ℚ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_ge hx m
      rw [pow_succ]
      push_cast
      have hmx : 0 ≤ (m : ℚ) * x * x := by positivity
      nlinarith

/-- Elementary rational upper bound: `(1 - 1 / (2 * q)) ^ q ≤ 2 / 3` for every `q ≥ 1`. -/
theorem one_sub_half_div_pow_le {q : Nat} (hq : 1 ≤ q) :
    (1 - 1 / (2 * (q : ℚ))) ^ q ≤ 2 / 3 := by
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  have hx0 : (0 : ℚ) ≤ 1 / (2 * (q : ℚ)) := by positivity
  have hbern : (3 / 2 : ℚ) ≤ (1 + 1 / (2 * (q : ℚ))) ^ q := by
    have hb := bernoulli_ge hx0 q
    have hmul : (q : ℚ) * (1 / (2 * (q : ℚ))) = 1 / 2 := by field_simp
    linarith
  have hprod : (1 - 1 / (2 * (q : ℚ))) * (1 + 1 / (2 * (q : ℚ))) ≤ 1 := by
    have hsq : 0 ≤ (1 / (2 * (q : ℚ))) ^ 2 := sq_nonneg _
    nlinarith
  have h1m_nn : (0 : ℚ) ≤ 1 - 1 / (2 * (q : ℚ)) := by
    have h1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hle : 1 / (2 * (q : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hpow_le : (1 - 1 / (2 * (q : ℚ))) ^ q * (1 + 1 / (2 * (q : ℚ))) ^ q ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg h1m_nn (by linarith)) hprod
  have hpow_nn : 0 ≤ (1 - 1 / (2 * (q : ℚ))) ^ q := pow_nonneg h1m_nn q
  nlinarith

/-- **Rational Chernoff Lower Tail on any Subset `U` (`binomial_liveOn_lower_tail`)**:
For any `U : Finset (Fin n)`, `1 ≤ q`, and `4 * k * q ≤ U.card`,
`Pr_{ρ ~ R_{1/q}}[liveOn U ρ ≤ k] ≤ (1 / 2) ^ k`. -/
theorem binomial_liveOn_lower_tail {n q k : Nat} (U : Finset (Fin n)) (hq : 1 ≤ q)
    (hk : 4 * k * q ≤ U.card) :
    restrProb (1 / (q : ℚ)) (fun ρ => liveOn U ρ ≤ k) ≤ (1 / 2 : ℚ) ^ k := by
  let p : ℚ := 1 / (q : ℚ)
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hq_pos]
    exact_mod_cast hq
  have hmarkov : restrProb p (fun ρ => liveOn U ρ ≤ k) ≤
      (2 : ℚ) ^ k * ∑ ρ : Restr n, restrWeight p ρ * (1 / 2 : ℚ) ^ liveOn U ρ := by
    unfold restrProb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    have hw := restrWeight_nonneg hp0 hp1 ρ
    by_cases hle : liveOn U ρ ≤ k
    · simp only [hle, ↓reduceIte]
      have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ liveOn U ρ := by
        have hpow : (2 : ℚ) ^ liveOn U ρ ≤ (2 : ℚ) ^ k :=
          pow_le_pow_right₀ (by norm_num) hle
        have hinv : (2 : ℚ) ^ liveOn U ρ * (1 / 2 : ℚ) ^ liveOn U ρ = 1 := by
          rw [← mul_pow]; norm_num
        have hnn : 0 ≤ (1 / 2 : ℚ) ^ liveOn U ρ := pow_nonneg (by norm_num) _
        nlinarith
      calc
        restrWeight p ρ = 1 * restrWeight p ρ := (one_mul _).symm
        _ ≤ ((2 : ℚ) ^ k * (1 / 2 : ℚ) ^ liveOn U ρ) * restrWeight p ρ :=
              mul_le_mul_of_nonneg_right hge1 hw
        _ = (2 : ℚ) ^ k * (restrWeight p ρ * (1 / 2 : ℚ) ^ liveOn U ρ) := by ring
    · simp only [hle, ↓reduceIte]
      positivity
  rw [mgf_liveOn_eq U p (1 / 2)] at hmarkov
  have hbase : p * (1 / 2 : ℚ) + (1 - p) = 1 - 1 / (2 * (q : ℚ)) := by
    dsimp only [p]; field_simp; ring
  rw [hbase] at hmarkov
  have h1m_nn : (0 : ℚ) ≤ 1 - 1 / (2 * (q : ℚ)) := by
    have h1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hle : 1 / (2 * (q : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1m_le1 : 1 - 1 / (2 * (q : ℚ)) ≤ 1 := by
    have : (0 : ℚ) ≤ 1 / (2 * (q : ℚ)) := by positivity
    linarith
  have hpow_mono : (1 - 1 / (2 * (q : ℚ))) ^ U.card ≤
      (1 - 1 / (2 * (q : ℚ))) ^ (4 * k * q) :=
    pow_le_pow_of_le_one h1m_nn h1m_le1 hk
  have hpow_red : (1 - 1 / (2 * (q : ℚ))) ^ (4 * k * q) ≤ (16 / 81 : ℚ) ^ k := by
    rw [show 4 * k * q = q * (4 * k) by ring, pow_mul]
    have h1 := pow_le_pow_left₀ (pow_nonneg h1m_nn q) (one_sub_half_div_pow_le hq) (4 * k)
    calc
      ((1 - 1 / (2 * (q : ℚ))) ^ q) ^ (4 * k) ≤ (2 / 3 : ℚ) ^ (4 * k) := h1
      _ = ((2 / 3 : ℚ) ^ 4) ^ k := by rw [pow_mul]
      _ = (16 / 81 : ℚ) ^ k := by norm_num
  calc
    restrProb p (fun ρ => liveOn U ρ ≤ k)
        ≤ (2 : ℚ) ^ k * (1 - 1 / (2 * (q : ℚ))) ^ U.card := hmarkov
    _ ≤ (2 : ℚ) ^ k * (16 / 81 : ℚ) ^ k := by
          apply mul_le_mul_of_nonneg_left (le_trans hpow_mono hpow_red) (by positivity)
    _ = (32 / 81 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℚ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- `restrProb` is independent of the choice of `DecidablePred` instance. -/
theorem restrProb_congr_decidable {n : Nat} (p : ℚ) (P : Restr n → Prop)
    (d₁ d₂ : DecidablePred P) :
    @restrProb n p P d₁ = @restrProb n p P d₂ := by
  unfold restrProb
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : P ρ <;> simp [h]

/-- Specialization of `binomial_liveOn_lower_tail` to all coordinates (`stars ρ ≤ k` when
`4 * k * q ≤ n`). -/
theorem binomial_stars_lower_tail {n q k : Nat} (hq : 1 ≤ q) (hk : 4 * k * q ≤ n) :
    restrProb (1 / (q : ℚ)) (fun ρ : Restr n => stars ρ ≤ k) ≤ (1 / 2 : ℚ) ^ k := by
  have h := binomial_liveOn_lower_tail (Finset.univ : Finset (Fin n)) hq
    (by simpa [Fintype.card_fin] using hk)
  rwa [restrProb_congr_decidable _ _ _ (fun ρ => inferInstance)] at h

/-- Half-mean rational Chernoff tail: for `1 ≤ q` and `2 * k * q ≤ n`,
`Pr_{ρ ~ R_{1/q}}[stars ρ ≤ k] ≤ (8 / 9) ^ k ≤ (1 / 2) ^ (k / 6)`. -/
theorem binomial_stars_lower_tail_half {n q k : Nat} (hq : 1 ≤ q) (hk : 2 * k * q ≤ n) :
    restrProb (1 / (q : ℚ)) (fun ρ : Restr n => stars ρ ≤ k) ≤ (1 / 2 : ℚ) ^ (k / 6) := by
  let p : ℚ := 1 / (q : ℚ)
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hq_pos]; exact_mod_cast hq
  have hmarkov : restrProb p (fun ρ : Restr n => stars ρ ≤ k) ≤
      (2 : ℚ) ^ k * ∑ ρ : Restr n, restrWeight p ρ * (1 / 2 : ℚ) ^ liveOn Finset.univ ρ := by
    unfold restrProb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    have hw := restrWeight_nonneg hp0 hp1 ρ
    by_cases hle : stars ρ ≤ k
    · simp only [hle, ↓reduceIte, liveOn_univ]
      have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ stars ρ := by
        have hpow : (2 : ℚ) ^ stars ρ ≤ (2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) hle
        have hinv : (2 : ℚ) ^ stars ρ * (1 / 2 : ℚ) ^ stars ρ = 1 := by
          rw [← mul_pow]; norm_num
        have hnn : 0 ≤ (1 / 2 : ℚ) ^ stars ρ := pow_nonneg (by norm_num) _
        nlinarith
      calc
        restrWeight p ρ = 1 * restrWeight p ρ := (one_mul _).symm
        _ ≤ ((2 : ℚ) ^ k * (1 / 2 : ℚ) ^ stars ρ) * restrWeight p ρ :=
              mul_le_mul_of_nonneg_right hge1 hw
        _ = (2 : ℚ) ^ k * (restrWeight p ρ * (1 / 2 : ℚ) ^ stars ρ) := by ring
    · simp only [hle, ↓reduceIte]; positivity
  rw [mgf_liveOn_eq Finset.univ p (1 / 2)] at hmarkov
  simp only [Finset.card_univ, Fintype.card_fin] at hmarkov
  have hbase : p * (1 / 2 : ℚ) + (1 - p) = 1 - 1 / (2 * (q : ℚ)) := by
    dsimp only [p]; field_simp; ring
  rw [hbase] at hmarkov
  have h1m_nn : (0 : ℚ) ≤ 1 - 1 / (2 * (q : ℚ)) := by
    have h1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hle : 1 / (2 * (q : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1m_le1 : 1 - 1 / (2 * (q : ℚ)) ≤ 1 := by
    have : (0 : ℚ) ≤ 1 / (2 * (q : ℚ)) := by positivity
    linarith
  have hpow_mono : (1 - 1 / (2 * (q : ℚ))) ^ n ≤ (1 - 1 / (2 * (q : ℚ))) ^ (2 * k * q) :=
    pow_le_pow_of_le_one h1m_nn h1m_le1 hk
  have hpow_red : (1 - 1 / (2 * (q : ℚ))) ^ (2 * k * q) ≤ (4 / 9 : ℚ) ^ k := by
    rw [show 2 * k * q = q * (2 * k) by ring, pow_mul]
    have h1 := pow_le_pow_left₀ (pow_nonneg h1m_nn q) (one_sub_half_div_pow_le hq) (2 * k)
    calc
      ((1 - 1 / (2 * (q : ℚ))) ^ q) ^ (2 * k) ≤ (2 / 3 : ℚ) ^ (2 * k) := h1
      _ = ((2 / 3 : ℚ) ^ 2) ^ k := by rw [pow_mul]
      _ = (4 / 9 : ℚ) ^ k := by norm_num
  have h89 : (8 / 9 : ℚ) ^ k ≤ (1 / 2 : ℚ) ^ (k / 6) := by
    have hle6 : 6 * (k / 6) ≤ k := Nat.mul_div_le k 6
    calc
      (8 / 9 : ℚ) ^ k ≤ (8 / 9 : ℚ) ^ (6 * (k / 6)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle6
      _ = ((8 / 9 : ℚ) ^ 6) ^ (k / 6) := by rw [pow_mul]
      _ ≤ (1 / 2 : ℚ) ^ (k / 6) := pow_le_pow_left₀ (by norm_num) (by norm_num) (k / 6)
  calc
    restrProb p (fun ρ => stars ρ ≤ k)
        ≤ (2 : ℚ) ^ k * (1 - 1 / (2 * (q : ℚ))) ^ n := hmarkov
    _ ≤ (2 : ℚ) ^ k * (4 / 9 : ℚ) ^ k :=
          mul_le_mul_of_nonneg_left (le_trans hpow_mono hpow_red) (by positivity)
    _ = (8 / 9 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℚ) ^ (k / 6) := h89

/-! ## Section 2: `PARITY`, Correlation, Law of Total Expectation, & Shallow-DT Zero Correlation -/

/-- Exact parity function on a subset `U : Finset (Fin n)` of input bits. -/
def parityOn {n : Nat} (U : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => if i ∈ U then xor acc (x i) else acc) false

/-- Full `n`-bit parity function `PARITY_n(x) = ⨁_{i : Fin n} x i`. -/
def parityFn {n : Nat} (x : Fin n → Bool) : Bool :=
  parityOn Finset.univ x

private theorem foldl_xor_shift {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init =
      xor init (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a ls ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

/-- Flipping any bit `v ∈ U` negates `parityOn U x`. -/
theorem parityOn_update_not {n : Nat} (U : Finset (Fin n)) (x : Fin n → Bool) {v : Fin n}
    (hv : v ∈ U) :
    parityOn U (Function.update x v (!x v)) = !(parityOn U x) := by
  have hgen : ∀ (l : List (Fin n)) (init : Bool), l.Nodup →
      l.foldl (fun acc i => if i ∈ U then xor acc (Function.update x v (!x v) i) else acc) init =
      if v ∈ l then
        !(l.foldl (fun acc i => if i ∈ U then xor acc (x i) else acc) init)
      else
        l.foldl (fun acc i => if i ∈ U then xor acc (x i) else acc) init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a ls ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hva : v = a
        · subst hva
          simp only [hv, ↓reduceIte, Function.update_self, true_or]
          rw [ih _ hnd.2]
          simp only [hnd.1, ↓reduceIte]
          have hsh1 := foldl_xor_shift ls (fun i => if i ∈ U then x i else false)
            (xor init (!x v))
          have hsh2 := foldl_xor_shift ls (fun i => if i ∈ U then x i else false)
            (xor init (x v))
          have heq_f : ∀ init',
              ls.foldl (fun acc i => if i ∈ U then xor acc (x i) else acc) init' =
              ls.foldl (fun acc i => xor acc (if i ∈ U then x i else false)) init' := by
            intro init'
            congr 1; funext acc i; split_ifs <;> simp
          rw [heq_f, heq_f, hsh1, hsh2]
          cases init <;> cases x v <;>
            cases (ls.foldl (fun acc i => xor acc (if i ∈ U then x i else false)) false) <;> rfl
        · have hne : a ≠ v := fun h => hva h.symm
          simp only [hva, false_or, Function.update_of_ne hne]
          exact ih _ hnd.2
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  simpa only [parityOn, hmem, ↓reduceIte] using hgen (List.finRange n) false hnd

/-- Flipping any bit `v` negates `parityFn x`. -/
theorem parityFn_update_not {n : Nat} (x : Fin n → Bool) (v : Fin n) :
    parityFn (Function.update x v (!x v)) = !(parityFn x) :=
  parityOn_update_not Finset.univ x (Finset.mem_univ v)

/-- Restricting `parityOn U` by `ρ` splits into a constant sign bit `c` XORed with
`parityOn (U.filter (fun i => ρ i = none))`. -/
theorem parityOn_applyRestr {n : Nat} (U : Finset (Fin n)) (ρ : Restr n) :
    ∃ c : Bool, ∀ x : Fin n → Bool,
      parityOn U (applyRestr ρ x) = xor c (parityOn (U.filter (fun i => ρ i = none)) x) := by
  have hgen : ∀ (l : List (Fin n)),
      ∃ c : Bool, ∀ (init : Bool) (x : Fin n → Bool),
        l.foldl (fun acc i => if i ∈ U then xor acc (applyRestr ρ x i) else acc) init =
        xor c (l.foldl (fun acc i =>
          if i ∈ U.filter (fun j => ρ j = none) then xor acc (x i) else acc) init) := by
    intro l
    induction l with
    | nil => exact ⟨false, fun init _ => by simp⟩
    | cons a ls ih =>
        rcases ih with ⟨c, hc⟩
        by_cases haU : a ∈ U
        · cases hρ : ρ a with
          | none =>
              refine ⟨c, fun init x => ?_⟩
              have haF : a ∈ U.filter (fun j => ρ j = none) :=
                Finset.mem_filter.mpr ⟨haU, hρ⟩
              have happ_a : applyRestr ρ x a = x a := by
                simp [applyRestr, hρ]
              simp only [List.foldl_cons, haU, haF, ↓reduceIte, happ_a]
              exact hc (xor init (x a)) x
          | some b =>
              refine ⟨xor b c, fun init x => ?_⟩
              have haF : a ∉ U.filter (fun j => ρ j = none) := by
                simp [Finset.mem_filter, hρ]
              have happ_a : applyRestr ρ x a = b := by
                simp [applyRestr, hρ]
              simp only [List.foldl_cons, haU, haF, ↓reduceIte, happ_a]
              rw [hc (xor init b) x]
              have hrew : ∀ init',
                  ls.foldl (fun acc i =>
                    if i ∈ U.filter (fun j => ρ j = none) then xor acc (x i) else acc) init' =
                  ls.foldl (fun acc i =>
                    xor acc (if i ∈ U.filter (fun j => ρ j = none) then x i else false)) init' := by
                intro init'; congr 1; funext acc i; split_ifs <;> simp
              rw [hrew (xor init b), hrew init, foldl_xor_shift ls _ (xor init b),
                foldl_xor_shift ls _ init]
              cases b <;> cases c <;> cases init <;>
                cases (ls.foldl (fun acc i =>
                  xor acc (if i ∈ U.filter (fun j => ρ j = none) then x i else false)) false) <;>
                rfl
        · refine ⟨c, fun init x => ?_⟩
          have haF : a ∉ U.filter (fun j => ρ j = none) := by
            simp [Finset.mem_filter, haU]
          simp only [List.foldl_cons, haU, haF, ↓reduceIte]
          exact hc init x
  rcases hgen (List.finRange n) with ⟨c, hc⟩
  exact ⟨c, fun x => hc false x⟩

/-- Signed `{+1, -1}` character in `ℚ`: `false ↦ +1`, `true ↦ -1`. -/
def chi (b : Bool) : ℚ := if b then -1 else 1

/-- Signed `{+1, -1}` character in `ℤ`: `false ↦ +1`, `true ↦ -1`. -/
def chiInt (b : Bool) : ℤ := if b then -1 else 1

/-- Negating the Boolean argument negates `chi`. -/
@[simp] theorem chi_not (b : Bool) : chi (!b) = -(chi b) := by
  cases b <;> rfl

/-- Negating the Boolean argument negates `chiInt`. -/
@[simp] theorem chiInt_not (b : Bool) : chiInt (!b) = -(chiInt b) := by
  cases b <;> rfl

/-- `|chi b| = 1`. -/
@[simp] theorem abs_chi (b : Bool) : |chi b| = 1 := by
  cases b <;> norm_num [chi]

/-- Unnormalized integer correlation sum `∑_{x ∈ {0,1}^n} (-1)^{f(x) ⊕ g(x)}`. -/
def corrSumInt {n : Nat} (f g : (Fin n → Bool) → Bool) : ℤ :=
  ∑ x : Fin n → Bool, chiInt (xor (f x) (g x))

/-- Exact normalized rational correlation `𝔼_{x ∈ {0,1}^n}[(-1)^{f(x) ⊕ g(x)}]`. -/
def corr {n : Nat} (f g : (Fin n → Bool) → Bool) : ℚ :=
  (∑ x : Fin n → Bool, chi (xor (f x) (g x))) / (2 : ℚ) ^ n

/-- `corr f g = (corrSumInt f g : ℚ) / 2 ^ n`. -/
theorem corr_eq_corrSumInt {n : Nat} (f g : (Fin n → Bool) → Bool) :
    corr f g = (corrSumInt f g : ℚ) / (2 : ℚ) ^ n := by
  unfold corr corrSumInt
  congr 1
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  cases xor (f x) (g x) <;> rfl

/-- `|corr f g| ≤ 1` for all Boolean functions `f, g`. -/
theorem abs_corr_le_one {n : Nat} (f g : (Fin n → Bool) → Bool) : |corr f g| ≤ 1 := by
  unfold corr
  have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [abs_div, abs_of_pos h2, div_le_one h2]
  calc
    |∑ x : Fin n → Bool, chi (xor (f x) (g x))|
        ≤ ∑ x : Fin n → Bool, |chi (xor (f x) (g x))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x : Fin n → Bool, (1 : ℚ) := by
          apply Finset.sum_congr rfl; intro x _; exact abs_chi _
    _ = (2 : ℚ) ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
          push_cast; rfl

/-- Flipping `g` by a constant bit `c` preserves `|corr f g|`. -/
theorem abs_corr_xor_const {n : Nat} (f g : (Fin n → Bool) → Bool) (c : Bool) :
    |corr f (fun x => xor c (g x))| = |corr f g| := by
  cases c with
  | false =>
      have : (fun x => xor false (g x)) = g := by funext x; simp
      rw [this]
  | true =>
      have hneg : corr f (fun x => xor true (g x)) = -(corr f g) := by
        unfold corr
        rw [← neg_div]
        congr 1
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro x _
        dsimp only
        cases f x <;> cases g x <;> rfl
      rw [hneg, abs_neg]

/-- Flipping `f` by negation preserves `|corr f g|`. -/
theorem abs_corr_not_left {n : Nat} (f g : (Fin n → Bool) → Bool) :
    |corr (fun x => !(f x)) g| = |corr f g| := by
  have hneg : corr (fun x => !(f x)) g = -(corr f g) := by
    unfold corr
    rw [← neg_div]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _
    dsimp only
    cases f x <;> cases g x <;> rfl
  rw [hneg, abs_neg]

/-- **Law of Total Expectation for Random Restrictions (`corr_eq_sum_restrWeight`)**:
For any `p : ℚ` and any Boolean functions `f, g`,
`corr f g = ∑ ρ, restrWeight p ρ * corr (f ∘ applyRestr ρ) (g ∘ applyRestr ρ)`. -/
theorem corr_eq_sum_restrWeight {n : Nat} (p : ℚ) (f g : (Fin n → Bool) → Bool) :
    corr f g =
      ∑ ρ : Restr n, restrWeight p ρ *
        corr (fun x => f (applyRestr ρ x)) (fun x => g (applyRestr ρ x)) := by
  let h : (Fin n → Bool) → ℚ := fun y => chi (xor (f y) (g y))
  have hsum :
      ∑ ρ : Restr n, restrWeight p ρ * (∑ x : Fin n → Bool, h (applyRestr ρ x)) =
      ∑ y : Fin n → Bool, h y := by
    have hmarg : ∀ y : Fin n → Bool,
        (∑ ρ : Restr n, ∑ x : Fin n → Bool,
          if applyRestr ρ x = y then restrWeight p ρ else 0) = 1 := by
      intro y
      let e : (Restr n × (Fin n → Bool)) ≃ (Fin n → Option Bool × Bool) :=
        { toFun := fun q i => (q.1 i, q.2 i)
          invFun := fun r => (fun i => (r i).1, fun i => (r i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type (f := fun q : Restr n × (Fin n → Bool) =>
        if applyRestr q.1 q.2 = y then restrWeight p q.1 else 0)]
      have heq_e :
          (∑ q : Restr n × (Fin n → Bool),
            if applyRestr q.1 q.2 = y then restrWeight p q.1 else 0) =
          ∑ r : Fin n → Option Bool × Bool,
            ∏ i : Fin n, if (r i).1.getD (r i).2 = y i then coordWeight p (r i).1 else 0 := by
        apply Fintype.sum_equiv e
        intro q
        simp only [e, Equiv.coe_fn_mk]
        by_cases happ : applyRestr q.1 q.2 = y
        · simp only [happ, ↓reduceIte, restrWeight_eq_prod]
          apply Finset.prod_congr rfl
          intro i _
          have hi : (q.1 i).getD (q.2 i) = y i := congrFun happ i
          simp only [hi, ↓reduceIte]
        · simp only [happ, ↓reduceIte]
          symm
          apply Finset.prod_eq_zero_iff.mpr
          have hex : ∃ i : Fin n, (q.1 i).getD (q.2 i) ≠ y i := by
            by_contra hall; push Not at hall; apply happ; funext i; exact hall i
          rcases hex with ⟨i, hi⟩
          exact ⟨i, Finset.mem_univ i, by simp only [hi, ↓reduceIte]⟩
      have hps := Fintype.prod_sum (fun (i : Fin n) (a : Option Bool × Bool) =>
        if a.1.getD a.2 = y i then coordWeight p a.1 else 0)
      rw [heq_e, ← hps]
      have hone : ∀ i : Fin n,
          (∑ a : Option Bool × Bool,
            if a.1.getD a.2 = y i then coordWeight p a.1 else 0) = 1 := by
        intro i
        rw [Fintype.sum_prod_type]
        cases hy : y i <;>
        · simp only [Fintype.sum_option, Fintype.sum_bool, Option.getD_none, Option.getD_some,
            coordWeight, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
          ring
      simp only [hone, Finset.prod_const_one]
    calc
      ∑ ρ : Restr n, restrWeight p ρ * (∑ x : Fin n → Bool, h (applyRestr ρ x))
          = ∑ ρ : Restr n, ∑ x : Fin n → Bool, restrWeight p ρ * h (applyRestr ρ x) := by
            apply Finset.sum_congr rfl; intro ρ _; rw [Finset.mul_sum]
      _ = ∑ ρ : Restr n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if applyRestr ρ x = y then restrWeight p ρ * h y else 0) := by
            apply Finset.sum_congr rfl; intro ρ _
            apply Finset.sum_congr rfl; intro x _
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ y : Fin n → Bool,
            (∑ ρ : Restr n, ∑ x : Fin n → Bool,
              if applyRestr ρ x = y then restrWeight p ρ else 0) * h y := by
            have hsw : ∀ ρ : Restr n,
                (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                  if applyRestr ρ x = y then restrWeight p ρ * h y else 0) =
                ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
                  if applyRestr ρ x = y then restrWeight p ρ * h y else 0 :=
              fun _ => Finset.sum_comm
            simp_rw [hsw]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro ρ _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _
            split_ifs <;> ring
      _ = ∑ y : Fin n → Bool, h y := by
            apply Finset.sum_congr rfl; intro y _; rw [hmarg y, one_mul]
  unfold corr
  rw [← hsum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro ρ _
  rw [mul_div_assoc]

/-- Splitting a single coordinate `v` averages correlation over `x v = false` and `x v = true`. -/
theorem corr_split_var {n : Nat} (f g : (Fin n → Bool) → Bool) (ρ : Restr n) {v : Fin n}
    (hv : ρ v = none) :
    corr (fun x => f (applyRestr ρ x)) (fun x => g (applyRestr ρ x)) =
      (1 / 2 : ℚ) *
        corr (fun x => f (applyRestr (Function.update ρ v (some false)) x))
             (fun x => g (applyRestr (Function.update ρ v (some false)) x)) +
      (1 / 2 : ℚ) *
        corr (fun x => f (applyRestr (Function.update ρ v (some true)) x))
             (fun x => g (applyRestr (Function.update ρ v (some true)) x)) := by
  let h : (Fin n → Bool) → ℚ := fun y => chi (xor (f y) (g y))
  have hbranch : ∀ b : Bool,
      ∑ x : Fin n → Bool, h (applyRestr (Function.update ρ v (some b)) x) =
      2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b), h (applyRestr ρ x) := by
    intro b
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun x => x v = b)
      (f := fun x => h (applyRestr (Function.update ρ v (some b)) x))).symm
    rw [hsplit]
    have hsame : ∀ x : Fin n → Bool, x v = b →
        applyRestr (Function.update ρ v (some b)) x = applyRestr ρ x := by
      intro x hxb; funext i
      by_cases hiv : i = v
      · subst hiv; simp [applyRestr, Function.update_self, hv, hxb]
      · simp [applyRestr, Function.update_of_ne hiv]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
          h (applyRestr (Function.update ρ v (some b)) x) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b), h (applyRestr ρ x) := by
      apply Finset.sum_congr rfl; intro x hx
      rw [hsame x (Finset.mem_filter.mp hx).2]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x v = b),
          h (applyRestr (Function.update ρ v (some b)) x) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b), h (applyRestr ρ x) := by
      apply Finset.sum_bij (fun x _ => Function.update x v b)
      · intro x _; simp [Finset.mem_filter, Function.update_self]
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1ne : x₁ v ≠ b := (Finset.mem_filter.mp hx₁).2
        have h2ne : x₂ v ≠ b := (Finset.mem_filter.mp hx₂).2
        funext i
        by_cases hiv : i = v
        · subst i; cases hx1 : x₁ v <;> cases hx2 : x₂ v <;> cases b <;> simp_all
        · have hi := congrFun heq i
          simpa [Function.update_of_ne hiv] using hi
      · intro y hy
        refine ⟨Function.update y v (!b), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
          cases b <;> simp
        · have hyb : y v = b := (Finset.mem_filter.mp hy).2
          funext i
          by_cases hiv : i = v
          · subst hiv; simp [Function.update_self, hyb]
          · simp [Function.update_of_ne hiv]
      · intro x _
        congr 1; funext i
        by_cases hiv : i = v
        · subst hiv; simp [applyRestr, Function.update_self, hv]
        · simp [applyRestr, Function.update_of_ne hiv]
    rw [h1, h2]; ring
  unfold corr
  have htotal :
      ∑ x : Fin n → Bool, h (applyRestr ρ x) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false), h (applyRestr ρ x)) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true), h (applyRestr ρ x)) := by
    have hs := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun x => x v = false) (f := fun x => h (applyRestr ρ x))).symm
    rw [hs]
    congr 1
    apply Finset.sum_congr
    · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases x v <;> simp
    · intro _ _; rfl
  change (∑ x : Fin n → Bool, h (applyRestr ρ x)) / (2 : ℚ) ^ n =
    (1 / 2 : ℚ) *
      ((∑ x : Fin n → Bool, h (applyRestr (Function.update ρ v (some false)) x)) / (2 : ℚ) ^ n) +
    (1 / 2 : ℚ) *
      ((∑ x : Fin n → Bool, h (applyRestr (Function.update ρ v (some true)) x)) / (2 : ℚ) ^ n)
  rw [hbranch false, hbranch true, htotal]
  ring

/-- Predicate asserting that every internal node of decision tree `T` queries a variable that is
currently live (`none`) along the path from the root starting at `ρ`. -/
def DT.AllLive {n : Nat} {α : Type} : Restr n → DT n α → Prop
  | _, .leaf _ => True
  | ρ, .branch v lo hi =>
      ρ v = none ∧
      DT.AllLive (Function.update ρ v (some false)) lo ∧
      DT.AllLive (Function.update ρ v (some true)) hi

/-- Leaf-wise correlation convexity: if `T` only queries live variables of `ρ` and every leaf path
of `T` has correlation magnitude `≤ B`, then `|corr (f|_ρ) (g|_ρ)| ≤ B`. -/
theorem abs_corr_le_of_allLive {n : Nat} {α : Type} (f g : (Fin n → Bool) → Bool) (B : ℚ) :
    ∀ (ρ : Restr n) (T : DT n α), DT.AllLive ρ T →
      (∀ p ∈ T.leafPaths,
        |corr (fun x => f (applyRestr (setVars ρ p.1) x))
              (fun x => g (applyRestr (setVars ρ p.1) x))| ≤ B) →
      |corr (fun x => f (applyRestr ρ x)) (fun x => g (applyRestr ρ x))| ≤ B
  | ρ, .leaf v, _, hleaves => by
      simpa [DT.leafPaths] using hleaves ([], v) List.mem_cons_self
  | ρ, .branch v lo hi, ⟨hv, hlo, hhi⟩, hleaves => by
      have hB0 :
          |corr (fun x => f (applyRestr (Function.update ρ v (some false)) x))
                (fun x => g (applyRestr (Function.update ρ v (some false)) x))| ≤ B := by
        apply abs_corr_le_of_allLive f g B _ lo hlo
        intro p hp
        have hmem : ((v, false) :: p.1, p.2) ∈ (DT.branch v lo hi).leafPaths := by
          simp only [DT.leafPaths, List.mem_append, List.mem_map]
          exact Or.inl ⟨p, hp, rfl⟩
        simpa only [setVars_cons] using hleaves _ hmem
      have hB1 :
          |corr (fun x => f (applyRestr (Function.update ρ v (some true)) x))
                (fun x => g (applyRestr (Function.update ρ v (some true)) x))| ≤ B := by
        apply abs_corr_le_of_allLive f g B _ hi hhi
        intro p hp
        have hmem : ((v, true) :: p.1, p.2) ∈ (DT.branch v lo hi).leafPaths := by
          simp only [DT.leafPaths, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hp, rfl⟩
        simpa only [setVars_cons] using hleaves _ hmem
      rw [corr_split_var f g ρ hv]
      calc
        |(1 / 2 : ℚ) *
            corr (fun x => f (applyRestr (Function.update ρ v (some false)) x))
                 (fun x => g (applyRestr (Function.update ρ v (some false)) x)) +
          (1 / 2 : ℚ) *
            corr (fun x => f (applyRestr (Function.update ρ v (some true)) x))
                 (fun x => g (applyRestr (Function.update ρ v (some true)) x))|
            ≤ |(1 / 2 : ℚ) *
                corr (fun x => f (applyRestr (Function.update ρ v (some false)) x))
                     (fun x => g (applyRestr (Function.update ρ v (some false)) x))| +
              |(1 / 2 : ℚ) *
                corr (fun x => f (applyRestr (Function.update ρ v (some true)) x))
                     (fun x => g (applyRestr (Function.update ρ v (some true)) x))| :=
              abs_add_le _ _
        _ = (1 / 2 : ℚ) *
              |corr (fun x => f (applyRestr (Function.update ρ v (some false)) x))
                    (fun x => g (applyRestr (Function.update ρ v (some false)) x))| +
            (1 / 2 : ℚ) *
              |corr (fun x => f (applyRestr (Function.update ρ v (some true)) x))
                    (fun x => g (applyRestr (Function.update ρ v (some true)) x))| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
        _ ≤ (1 / 2 : ℚ) * B + (1 / 2 : ℚ) * B := by linarith
        _ = B := by ring

/-- `branchAll` satisfies `DT.AllLive` whenever `vars` are distinct live coordinates and `cont`
satisfies `DT.AllLive` on every branch. -/
theorem branchAll_allLive {n : Nat} {α : Type} :
    ∀ (vars : List (Fin n)) (cont : Restr n → DT n α) (ρ : Restr n),
      vars.Nodup → (∀ v ∈ vars, ρ v = none) →
      (∀ vals : List (Fin n × Bool), vals.map Prod.fst = vars →
        DT.AllLive (setVars ρ vals) (cont (setVars ρ vals))) →
      DT.AllLive ρ (branchAll vars cont ρ)
  | [], cont, ρ, _, _, hcont => hcont [] rfl
  | v :: vs, cont, ρ, hnd, hnone, hcont => by
      rw [List.nodup_cons] at hnd
      refine ⟨hnone v List.mem_cons_self, ?_, ?_⟩
      · apply branchAll_allLive vs cont (Function.update ρ v (some false)) hnd.2
        · intro w hw
          have hne : w ≠ v := fun h => hnd.1 (h ▸ hw)
          rw [Function.update_of_ne hne]
          exact hnone w (List.mem_cons_of_mem _ hw)
        · intro vals hv
          simpa only [setVars_cons] using hcont ((v, false) :: vals) (by simp [hv])
      · apply branchAll_allLive vs cont (Function.update ρ v (some true)) hnd.2
        · intro w hw
          have hne : w ≠ v := fun h => hnd.1 (h ▸ hw)
          rw [Function.update_of_ne hne]
          exact hnone w (List.mem_cons_of_mem _ hw)
        · intro vals hv
          simpa only [setVars_cons] using hcont ((v, true) :: vals) (by simp [hv])

/-- `canonCommonPDT ℱ s ρ` only ever queries live coordinates along every path. -/
theorem canonCommonPDT_allLive {n k : Nat} {ℱ : List (DNF n)}
    (hℱ : ∀ F ∈ ℱ, F.IsKDNF k) (s : Nat) (ρ : Restr n) :
    DT.AllLive ρ (canonCommonPDT ℱ s ρ) := by
  have hgen : ∀ (fuel : Nat) (ρ : Restr n), stars ρ + 1 ≤ fuel →
      DT.AllLive ρ (canonCommonPDTFuel ℱ s ρ fuel) := by
    intro fuel
    induction fuel with
    | zero => intro ρ h; omega
    | succ fuel ih =>
        intro ρ hfuel
        simp only [canonCommonPDTFuel]
        cases hfind : findFirstDeepDNF ℱ s ρ with
        | none => trivial
        | some idx =>
            dsimp only
            rcases (findFirstDeepDNF_spec ℱ s ρ).2 idx hfind with ⟨hidx, _⟩
            have hget : ℱ[idx]? = some ℱ[idx] := List.getElem?_eq_getElem hidx
            rw [hget]; dsimp only
            have hFi : ℱ[idx].IsKDNF k := hℱ ℱ[idx] (List.getElem_mem hidx)
            cases hblk : extractBlock ℱ[idx] ρ s with
            | none => trivial
            | some blk =>
                dsimp only
                rcases (extractBlockFuel_spec hFi (stars ρ + 1) s ρ (le_refl _)).2 blk hblk with
                  ⟨hval, hlo, _⟩
                rcases BlockWitness.valid_vars_spec hFi hval with ⟨hnd, hnone⟩
                apply branchAll_allLive blk.vars (fun ρ' => canonCommonPDTFuel ℱ s ρ' fuel) ρ
                  hnd hnone
                intro vals hvals
                cases hvs : blk.vars with
                | nil => rw [hvs] at hlo; simp at hlo
                | cons v vs =>
                    have hv_none : ρ v = none := hnone v (hvs ▸ List.mem_cons_self)
                    have hlt : stars (setVars ρ vals) < stars ρ := by
                      have hst := stars_setVars_of_nodup_none ρ vals (hvals ▸ hnd) (fun p hp =>
                        hnone p.1 (hvals ▸ List.mem_map_of_mem hp))
                      have hlen : 1 ≤ vals.length := by
                        have := congrArg List.length hvals
                        simp [hvs] at this; omega
                      omega
                    exact ih (setVars ρ vals) (by omega)
  exact hgen (stars ρ + 1) ρ (le_refl _)

/-- Auxiliary zero-correlation theorem on any subcube fixing coordinates `fixed` to `a`:
if `T.depth + (fixed ∩ U).card < U.card`, then `T` has exact zero correlation with `parityOn U`
on the subcube `{x | ∀ i ∈ fixed, x i = a i}`. -/
private theorem dt_parityOn_subcube_zero {n : Nat} (U : Finset (Fin n)) (c : Bool) :
    ∀ (T : DT n Bool) (fixed : Finset (Fin n)) (a : Fin n → Bool),
      T.depth + (fixed ∩ U).card < U.card →
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ fixed, x i = a i),
        chi (xor (T.eval x) (xor c (parityOn U x))) = 0
  | .leaf b, fixed, a, hlt => by
      have hex : ∃ v ∈ U, v ∉ fixed := by
        by_contra hall
        push Not at hall
        have hsub : U ⊆ fixed ∩ U := fun v hv => Finset.mem_inter.mpr ⟨hall v hv, hv⟩
        have hcard := Finset.card_le_card hsub
        simp only [DT.depth] at hlt
        omega
      rcases hex with ⟨v, hvU, hvnot⟩
      let S := Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ fixed, x i = a i)
      let f : (Fin n → Bool) → ℚ := fun x => chi (xor b (xor c (parityOn U x)))
      have hbij : ∑ x ∈ S, f x = ∑ x ∈ S, -(f x) := by
        apply Finset.sum_bij (fun x _ => Function.update x v (!x v))
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro i hi
          have hne : i ≠ v := fun h => hvnot (h ▸ hi)
          rw [Function.update_of_ne hne]
          exact hx i hi
        · intro x₁ _ x₂ _ heq
          funext i
          by_cases hiv : i = v
          · subst i
            have h := congrFun heq v
            simp only [Function.update_self] at h
            cases hx1 : x₁ v <;> cases hx2 : x₂ v <;> simp_all
          · have h := congrFun heq i
            simpa [Function.update_of_ne hiv] using h
        · intro y hy
          refine ⟨Function.update y v (!y v), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            intro i hi
            have hne : i ≠ v := fun h => hvnot (h ▸ hi)
            rw [Function.update_of_ne hne]
            exact hy i hi
          · funext i
            by_cases hiv : i = v
            · subst hiv; simp [Function.update_self]
            · simp [Function.update_of_ne hiv]
        · intro x _
          dsimp only [f]
          rw [parityOn_update_not U x hvU]
          cases b <;> cases c <;> cases parityOn U x <;> rfl
      rw [Finset.sum_neg_distrib] at hbij
      change ∑ x ∈ S, f x = 0
      linarith
  | .branch v lo hi, fixed, a, hlt => by
      let S := Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ fixed, x i = a i)
      by_cases hvf : v ∈ fixed
      · cases hav : a v with
        | false =>
            have hcongr :
                ∑ x ∈ S, chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))) =
                ∑ x ∈ S, chi (xor (lo.eval x) (xor c (parityOn U x))) := by
              apply Finset.sum_congr rfl; intro x hx
              have hxv : x v = false := by
                rw [← hav]; exact (Finset.mem_filter.mp hx).2 v hvf
              simp [DT.eval, hxv]
            rw [hcongr]
            exact dt_parityOn_subcube_zero U c lo fixed a (by simp [DT.depth] at hlt; omega)
        | true =>
            have hcongr :
                ∑ x ∈ S, chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))) =
                ∑ x ∈ S, chi (xor (hi.eval x) (xor c (parityOn U x))) := by
              apply Finset.sum_congr rfl; intro x hx
              have hxv : x v = true := by
                rw [← hav]; exact (Finset.mem_filter.mp hx).2 v hvf
              simp [DT.eval, hxv]
            rw [hcongr]
            exact dt_parityOn_subcube_zero U c hi fixed a (by simp [DT.depth] at hlt; omega)
      · have hsplit := (Finset.sum_filter_add_sum_filter_not (s := S) (p := fun x => x v = false)
          (f := fun x => chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))))).symm
        rw [hsplit]
        have hcard_le : ((insert v fixed) ∩ U).card ≤ (fixed ∩ U).card + 1 := by
          have hsub : (insert v fixed) ∩ U ⊆ insert v (fixed ∩ U) := by
            intro w hw
            simp only [Finset.mem_inter, Finset.mem_insert] at hw ⊢
            rcases hw.1 with rfl | hwf
            · exact Or.inl rfl
            · exact Or.inr ⟨hwf, hw.2⟩
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le v (fixed ∩ U))
        have hlo_lt : lo.depth + ((insert v fixed) ∩ U).card < U.card := by
          simp only [DT.depth] at hlt; omega
        have hhi_lt : hi.depth + ((insert v fixed) ∩ U).card < U.card := by
          simp only [DT.depth] at hlt; omega
        have hS0 : S.filter (fun x => x v = false) =
            Finset.univ.filter (fun x => ∀ i ∈ insert v fixed, x i = Function.update a v false i) := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hfix, hxv⟩ i (rfl | hif)
            · simpa [Function.update_self] using hxv
            · have hne : i ≠ v := fun h => hvf (h ▸ hif)
              rw [Function.update_of_ne hne]; exact hfix i hif
          · intro hall
            refine ⟨fun i hif => ?_, ?_⟩
            · have hne : i ≠ v := fun h => hvf (h ▸ hif)
              simpa [Function.update_of_ne hne] using hall i (Or.inr hif)
            · simpa [Function.update_self] using hall v (Or.inl rfl)
        have hS1 : S.filter (fun x => ¬ x v = false) =
            Finset.univ.filter (fun x => ∀ i ∈ insert v fixed, x i = Function.update a v true i) := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hfix, hxv⟩ i (rfl | hif)
            · rw [Function.update_self]; cases hx : x i <;> simp_all
            · have hne : i ≠ v := fun h => hvf (h ▸ hif)
              rw [Function.update_of_ne hne]; exact hfix i hif
          · intro hall
            refine ⟨fun i hif => ?_, ?_⟩
            · have hne : i ≠ v := fun h => hvf (h ▸ hif)
              simpa [Function.update_of_ne hne] using hall i (Or.inr hif)
            · have htr := hall v (Or.inl rfl)
              simp only [Function.update_self] at htr; simp [htr]
        have h0 :
            ∑ x ∈ S.filter (fun x => x v = false),
              chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))) = 0 := by
          have hc0 :
              ∑ x ∈ S.filter (fun x => x v = false),
                chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))) =
              ∑ x ∈ S.filter (fun x => x v = false),
                chi (xor (lo.eval x) (xor c (parityOn U x))) := by
            apply Finset.sum_congr rfl; intro x hx
            have hxv : x v = false := (Finset.mem_filter.mp hx).2
            simp [DT.eval, hxv]
          rw [hc0, hS0]
          exact dt_parityOn_subcube_zero U c lo (insert v fixed) (Function.update a v false) hlo_lt
        have h1 :
            ∑ x ∈ S.filter (fun x => ¬ x v = false),
              chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))) = 0 := by
          have hc1 :
              ∑ x ∈ S.filter (fun x => ¬ x v = false),
                chi (xor ((DT.branch v lo hi).eval x) (xor c (parityOn U x))) =
              ∑ x ∈ S.filter (fun x => ¬ x v = false),
                chi (xor (hi.eval x) (xor c (parityOn U x))) := by
            apply Finset.sum_congr rfl; intro x hx
            have hxv : x v = true := by
              have hne := (Finset.mem_filter.mp hx).2
              cases hx' : x v <;> simp_all
            simp [DT.eval, hxv]
          rw [hc1, hS1]
          exact dt_parityOn_subcube_zero U c hi (insert v fixed) (Function.update a v true) hhi_lt
        rw [h0, h1, add_zero]

/-- **Exact Zero-Correlation of Shallow Decision Trees with `PARITY_U` (`dt_parityOn_corr_zero`)**:
Any Boolean decision tree `T : DT n Bool` of depth `< U.card` has exact zero correlation with
`parityOn U`. -/
theorem dt_parityOn_corr_zero {n : Nat} (U : Finset (Fin n)) (T : DT n Bool)
    (hdep : T.depth < U.card) :
    corr T.eval (parityOn U) = 0 := by
  unfold corr
  have hz := dt_parityOn_subcube_zero U false T ∅ (fun _ => false) (by simpa using hdep)
  have huniv : Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ (∅ : Finset (Fin n)), x i = false) =
      Finset.univ := by ext x; simp
  rw [huniv] at hz
  simp only [Bool.false_xor] at hz
  rw [hz, zero_div]

/-- **Exact Zero-Correlation of Shallow Decision Trees with `PARITY_n` (`dt_parity_corr_zero`)**:
Any Boolean decision tree `T : DT n Bool` of depth `< n` has exact zero correlation with
`PARITY_n`. -/
theorem dt_parity_corr_zero {n : Nat} (T : DT n Bool) (hdep : T.depth < n) :
    corr T.eval parityFn = 0 :=
  dt_parityOn_corr_zero Finset.univ T (by simpa [Fintype.card_fin] using hdep)

/-- Exact integer sum version: `∑_{x ∈ {0,1}^n} (-1)^{T(x) ⊕ PARITY_n(x)} = 0` whenever
`T.depth < n`. -/
theorem dt_parity_corrSumInt_zero {n : Nat} (T : DT n Bool) (hdep : T.depth < n) :
    corrSumInt T.eval parityFn = 0 := by
  have hz := dt_parity_corr_zero T hdep
  rw [corr_eq_corrSumInt] at hz
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
  have hq : (corrSumInt T.eval parityFn : ℚ) = 0 := by
    exact (div_eq_zero_iff.mp hz).resolve_right h2
  exact_mod_cast hq

/-! ## Section 3: Layered/DAG `AC⁰` Circuits & Iterative Multi-Switching Collapse -/

/-- Unbounded fan-in gate type: conjunction (`and`) or disjunction (`or`). -/
inductive GateKind where
  -- Unbounded fan-in conjunction.
  | and
  -- Unbounded fan-in disjunction.
  | or
  deriving DecidableEq, Repr

/-- Input wire to a circuit gate: constant, literal, or reference to an earlier gate index. -/
inductive Wire (n : Nat) where
  -- Constant Boolean wire.
  | const (b : Bool)
  -- Literal wire (`x_i` or `¬x_i`).
  | lit (l : Lit n)
  -- Reference to an earlier gate at index `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Evaluates a wire given input `x` and previously evaluated gate values `vals`. -/
def Wire.eval {n : Nat} (x : Fin n → Bool) (vals : List Bool) : Wire n → Bool
  | .const b => b
  | .lit l => l.eval x
  | .gate idx => vals.getD idx false

/-- Restricts a wire under `ρ` by substituting any literal fixed by `ρ` with a constant wire. -/
def Wire.restrict {n : Nat} (ρ : Restr n) : Wire n → Wire n
  | .const b => .const b
  | .lit l =>
      match l.restrict ρ with
      | some b => .const b
      | none => .lit l
  | .gate idx => .gate idx

/-- Evaluating `w.restrict ρ` on `x` agrees with evaluating `w` on `applyRestr ρ x`. -/
theorem Wire.eval_restrict {n : Nat} (ρ : Restr n) (w : Wire n) (x : Fin n → Bool)
    (vals : List Bool) :
    (w.restrict ρ).eval x vals = w.eval (applyRestr ρ x) vals := by
  cases w with
  | const b => rfl
  | gate idx => rfl
  | lit l =>
      simp only [Wire.restrict, Lit.restrict]
      cases hρ : ρ l.var with
      | none =>
          simp only [Wire.eval, Lit.eval, applyRestr, hρ, Option.getD_none]
      | some b =>
          simp only [Wire.eval, Lit.eval, applyRestr, hρ, Option.getD_some]

/-- Depth of a wire given prior gate depths `ds` (`const`/`lit` have depth `0`). -/
def Wire.depth {n : Nat} (ds : List Nat) : Wire n → Nat
  | .const _ | .lit _ => 0
  | .gate idx => ds.getD idx 0

/-- Restricting a wire preserves its depth (non-increasing). -/
theorem Wire.depth_restrict_le {n : Nat} (ρ : Restr n) (ds : List Nat) (w : Wire n) :
    (w.restrict ρ).depth ds ≤ w.depth ds := by
  cases w with
  | const _ => exact le_refl 0
  | gate _ => exact le_refl _
  | lit l =>
      simp only [Wire.restrict]
      cases l.restrict ρ <;> exact le_refl 0

/-- Acyclicity check for a wire at gate position `prev`. -/
def Wire.valid {n : Nat} (prev : Nat) : Wire n → Bool
  | .const _ | .lit _ => true
  | .gate idx => decide (idx < prev)

/-- A single gate in a standard `AC⁰` DAG circuit. -/
structure DagGate (n : Nat) where
  -- Gate operation (`and` or `or`).
  kind : GateKind
  -- Input wires to the gate.
  inputs : List (Wire n)
  deriving DecidableEq, Repr

/-- Evaluates a `DagGate` given input `x` and prior gate values `vals`. -/
def DagGate.eval {n : Nat} (x : Fin n → Bool) (vals : List Bool) (g : DagGate n) : Bool :=
  match g.kind with
  | .and => g.inputs.all (fun w => w.eval x vals)
  | .or => g.inputs.any (fun w => w.eval x vals)

/-- Depth of a `DagGate` given prior gate depths `ds`. -/
def DagGate.depth {n : Nat} (ds : List Nat) (g : DagGate n) : Nat :=
  1 + g.inputs.foldl (fun acc w => max acc (w.depth ds)) 0

/-- An unbounded fan-in `AC⁰` DAG circuit on `n` variables with negations at the input literals.
Depth convention: `d = 0` for literals/constants, `d = 1` for single terms/clauses, `d = 2` for
DNFs/CNFs, and `d` for `d`-layer `AND`/`OR` circuits. -/
structure AC0Dag (n : Nat) where
  -- Topologically ordered list of `AND`/`OR` gates.
  gates : List (DagGate n)
  -- Output wire of the circuit.
  output : Wire n
  deriving DecidableEq, Repr

/-- Number of gates (`size`) of an `AC0Dag`. -/
def AC0Dag.size {n : Nat} (C : AC0Dag n) : Nat := C.gates.length

/-- Evaluates a list of `DagGate`s in topological order, appending outputs to `vals`. -/
def AC0Dag.evalGates {n : Nat} (x : Fin n → Bool) (gs : List (DagGate n))
    (vals : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) vals

/-- Evaluates an `AC0Dag` circuit on input `x`. -/
def AC0Dag.eval {n : Nat} (C : AC0Dag n) (x : Fin n → Bool) : Bool :=
  C.output.eval x (AC0Dag.evalGates x C.gates [])

/-- Computes gate depths in topological order for an `AC0Dag`. -/
def AC0Dag.depths {n : Nat} (gs : List (DagGate n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.depth ds]) []

/-- Overall depth of an `AC0Dag` (maximum gate depth). -/
def AC0Dag.depth {n : Nat} (C : AC0Dag n) : Nat :=
  (AC0Dag.depths C.gates).foldl max 0

/-- Acyclicity / well-formedness of an `AC0Dag`. -/
def AC0Dag.WellFormed {n : Nat} (C : AC0Dag n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ i : Fin C.gates.length, ∀ w ∈ C.gates[i.val].inputs, w.valid i.val = true

/-- Gate of a generalized bottom-`k` `AC⁰` DAG circuit (`KBottomDag`): depth-`1` gates may be
arbitrary `k`-DNFs or `k`-CNFs, while higher gates are unbounded fan-in `AND`/`OR` combiners. -/
inductive KGate (n : Nat) where
  -- Bottom DNF gate (depth `1`).
  | dnf (F : DNF n)
  -- Bottom CNF gate (depth `1`).
  | cnf (F : CNF n)
  -- Unbounded fan-in `AND`/`OR` gate over wires.
  | comb (kind : GateKind) (inputs : List (Wire n))
  deriving DecidableEq, Repr

/-- Evaluates a `KGate` on input `x` and prior gate values `vals`. -/
def KGate.eval {n : Nat} (x : Fin n → Bool) (vals : List Bool) : KGate n → Bool
  | .dnf F => DNF.eval F x
  | .cnf F => CNF.eval F x
  | .comb .and inputs => inputs.all (fun w => w.eval x vals)
  | .comb .or inputs => inputs.any (fun w => w.eval x vals)

/-- Depth of a `KGate` given prior gate depths `ds`. -/
def KGate.depth {n : Nat} (ds : List Nat) : KGate n → Nat
  | .dnf _ | .cnf _ => 1
  | .comb _ inputs => 1 + inputs.foldl (fun acc w => max acc (w.depth ds)) 0

/-- Acyclicity and non-bottom-combiner check for a `KGate` at position `prev`: every `comb` gate
must reference at least one prior gate (so every `comb` gate has depth `≥ 2`). -/
def KGate.valid {n : Nat} (prev : Nat) : KGate n → Bool
  | .dnf _ | .cnf _ => true
  | .comb _ inputs =>
      inputs.all (fun w => w.valid prev) &&
      inputs.any (fun w => match w with | .gate _ => true | _ => false)

/-- Bottom-width bound `≤ k` for a single `KGate`. -/
def KGate.HasWidth {n : Nat} (k : Nat) : KGate n → Prop
  | .dnf F => ∀ t ∈ F, t.length ≤ k
  | .cnf F => F.IsKCNF k
  | .comb _ _ => True

/-- A generalized bottom-`k` `AC⁰` DAG circuit on `n` variables. -/
structure KBottomDag (n : Nat) where
  -- Topologically ordered list of `KGate`s.
  gates : List (KGate n)
  -- Output wire of the circuit.
  output : Wire n
  deriving DecidableEq, Repr

/-- Evaluates a list of `KGate`s in topological order. -/
def KBottomDag.evalGates {n : Nat} (x : Fin n → Bool) (gs : List (KGate n))
    (vals : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) vals

/-- Evaluates a `KBottomDag` on input `x`. -/
def KBottomDag.eval {n : Nat} (C : KBottomDag n) (x : Fin n → Bool) : Bool :=
  C.output.eval x (KBottomDag.evalGates x C.gates [])

/-- Computes gate depths in topological order for a `KBottomDag`. -/
def KBottomDag.depths {n : Nat} (gs : List (KGate n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [g.depth ds]) []

/-- Overall depth of a `KBottomDag` (maximum gate depth). -/
def KBottomDag.depth {n : Nat} (C : KBottomDag n) : Nat :=
  (KBottomDag.depths C.gates).foldl max 0

/-- Acyclicity / well-formedness of a `KBottomDag`. -/
def KBottomDag.WellFormed {n : Nat} (C : KBottomDag n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ i : Fin C.gates.length, C.gates[i.val].valid i.val = true

/-- Bottom-width predicate for a `KBottomDag`: every `dnf`/`cnf` gate has width `≤ k`. -/
def KBottomDag.HasBottomWidth {n : Nat} (k : Nat) (C : KBottomDag n) : Prop :=
  ∀ g ∈ C.gates, g.HasWidth k

/-! ### Helper Lemmas on `foldl` Append Lists (`evalGates` and `depths`) -/

private theorem foldl_append_length {α β : Type} (f : List β → α → β) :
    ∀ (l : List α) (acc : List β),
      (l.foldl (fun a x => a ++ [f a x]) acc).length = acc.length + l.length
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_append_length f xs (acc ++ [f acc x]), List.length_append, List.length_singleton]
      omega

private theorem foldl_append_prefix {α β : Type} (f : List β → α → β) :
    ∀ (l : List α) (acc : List β) (i : Nat), i < acc.length →
      (l.foldl (fun a x => a ++ [f a x]) acc).getD i = acc.getD i
  | [], _, _, _ => rfl
  | x :: xs, acc, i, hi => by
      simp only [List.foldl_cons]
      have hi' : i < (acc ++ [f acc x]).length := by simp; omega
      rw [foldl_append_prefix f xs (acc ++ [f acc x]) i hi']
      funext d
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem foldl_append_getD {α β : Type} (f : List β → α → β) (d : β) :
    ∀ (l : List α) (acc : List β) (i : Nat) (hi : i < l.length),
      (l.foldl (fun a x => a ++ [f a x]) acc).getD (acc.length + i) d =
        f ((l.take i).foldl (fun a x => a ++ [f a x]) acc) l[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, acc, 0, _ => by
      simp only [Nat.add_zero, List.foldl_cons, List.take_zero, List.foldl_nil,
        List.getElem_cons_zero]
      have hlen : acc.length < (acc ++ [f acc x]).length := by simp
      have hp := congrFun (foldl_append_prefix f xs (acc ++ [f acc x]) acc.length hlen) d
      rw [hp]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  | x :: xs, acc, i + 1, hi => by
      simp only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ]
      have hlen : (acc ++ [f acc x]).length = acc.length + 1 := by simp
      have heq : acc.length + (i + 1) = (acc ++ [f acc x]).length + i := by omega
      rw [heq]
      exact foldl_append_getD f d xs (acc ++ [f acc x]) i (Nat.lt_of_succ_lt_succ hi)

private theorem kdag_foldl_max_le_iff :
    ∀ (l : List Nat) (init M : Nat),
      l.foldl max init ≤ M ↔ init ≤ M ∧ ∀ x ∈ l, x ≤ M
  | [], init, M => by simp
  | x :: xs, init, M => by
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [kdag_foldl_max_le_iff xs (max init x) M]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
      · intro ⟨h1, h2, h3⟩; exact ⟨max_le h1 h2, h3⟩

private theorem kdag_foldl_max_wire_le {n : Nat} (ds : List Nat) :
    ∀ (ws : List (Wire n)) (init M : Nat),
      ws.foldl (fun acc w => max acc (w.depth ds)) init ≤ M ↔
      init ≤ M ∧ ∀ w ∈ ws, w.depth ds ≤ M
  | [], init, M => by simp
  | w :: ws, init, M => by
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [kdag_foldl_max_wire_le ds ws (max init (w.depth ds)) M]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
      · intro ⟨h1, h2, h3⟩; exact ⟨max_le h1 h2, h3⟩

private theorem kdag_foldl_max_wire_mono {n : Nat} (ds₁ ds₂ : List Nat)
    (hds : ∀ w : Wire n, w.depth ds₁ ≤ w.depth ds₂) :
    ∀ (ws : List (Wire n)) (a₁ a₂ : Nat), a₁ ≤ a₂ →
      ws.foldl (fun acc w => max acc (w.depth ds₁)) a₁ ≤
      ws.foldl (fun acc w => max acc (w.depth ds₂)) a₂
  | [], _, _, ha => ha
  | w :: ws, a₁, a₂, ha => by
      simp only [List.foldl_cons]
      exact kdag_foldl_max_wire_mono ds₁ ds₂ hds ws _ _ (max_le_max ha (hds w))

/-- Converts a depth-`1` list of depth-`0` wires under an `OR` gate into a `1`-DNF. -/
def wiresTo1DNF {n : Nat} : List (Wire n) → DNF n
  | [] => []
  | .const false :: ws => wiresTo1DNF ws
  | .const true :: ws => [] :: wiresTo1DNF ws
  | .lit l :: ws => [l] :: wiresTo1DNF ws
  | .gate _ :: ws => wiresTo1DNF ws

/-- Converts a depth-`1` list of depth-`0` wires under an `AND` gate into a `1`-CNF. -/
def wiresTo1CNF {n : Nat} : List (Wire n) → CNF n
  | [] => []
  | .const true :: ws => wiresTo1CNF ws
  | .const false :: ws => [] :: wiresTo1CNF ws
  | .lit l :: ws => [l] :: wiresTo1CNF ws
  | .gate _ :: ws => wiresTo1CNF ws

private theorem wiresTo1DNF_eval {n : Nat} (x : Fin n → Bool) (vals : List Bool) :
    ∀ (ws : List (Wire n)), (∀ w ∈ ws, ∀ idx, w ≠ .gate idx) →
      DNF.eval (wiresTo1DNF ws) x = ws.any (fun w => w.eval x vals)
  | [], _ => rfl
  | .const false :: ws, h => by
      simp only [wiresTo1DNF, List.any_cons, Wire.eval, Bool.false_or]
      exact wiresTo1DNF_eval x vals ws (fun w hw => h w (List.mem_cons_of_mem _ hw))
  | .const true :: ws, _ => by
      simp [wiresTo1DNF, DNF.eval, Term.eval, Wire.eval]
  | .lit l :: ws, h => by
      simp only [wiresTo1DNF, DNF.eval, List.any_cons, Term.eval, List.all_cons, List.all_nil,
        Bool.and_true, Wire.eval]
      exact congrArg (l.eval x || ·)
        (wiresTo1DNF_eval x vals ws (fun w hw => h w (List.mem_cons_of_mem _ hw)))
  | .gate idx :: _, h => absurd rfl (h (.gate idx) List.mem_cons_self idx)

private theorem wiresTo1DNF_width {n : Nat} :
    ∀ (ws : List (Wire n)) (t : Term n), t ∈ wiresTo1DNF ws → t.length ≤ 1
  | [], _, ht => by cases ht
  | .const false :: ws, t, ht => wiresTo1DNF_width ws t ht
  | .const true :: ws, t, ht => by
      rcases List.mem_cons.mp ht with rfl | hrest
      · simp
      · exact wiresTo1DNF_width ws t hrest
  | .lit l :: ws, t, ht => by
      rcases List.mem_cons.mp ht with rfl | hrest
      · simp
      · exact wiresTo1DNF_width ws t hrest
  | .gate _ :: ws, t, ht => wiresTo1DNF_width ws t ht

private theorem wiresTo1CNF_eval {n : Nat} (x : Fin n → Bool) (vals : List Bool) :
    ∀ (ws : List (Wire n)), (∀ w ∈ ws, ∀ idx, w ≠ .gate idx) →
      CNF.eval (wiresTo1CNF ws) x = ws.all (fun w => w.eval x vals)
  | [], _ => rfl
  | .const true :: ws, h => by
      simp only [wiresTo1CNF, List.all_cons, Wire.eval, Bool.true_and]
      exact wiresTo1CNF_eval x vals ws (fun w hw => h w (List.mem_cons_of_mem _ hw))
  | .const false :: ws, _ => by
      simp [wiresTo1CNF, CNF.eval, Clause.eval, Wire.eval]
  | .lit l :: ws, h => by
      simp only [wiresTo1CNF, CNF.eval, List.all_cons, Clause.eval, List.any_cons, List.any_nil,
        Bool.or_false, Wire.eval]
      exact congrArg (l.eval x && ·)
        (wiresTo1CNF_eval x vals ws (fun w hw => h w (List.mem_cons_of_mem _ hw)))
  | .gate idx :: _, h => absurd rfl (h (.gate idx) List.mem_cons_self idx)

private theorem wiresTo1CNF_width {n : Nat} :
    ∀ (ws : List (Wire n)) (c : Clause n), c ∈ wiresTo1CNF ws → c.length ≤ 1
  | [], _, hc => by cases hc
  | .const true :: ws, c, hc => wiresTo1CNF_width ws c hc
  | .const false :: ws, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hrest
      · simp
      · exact wiresTo1CNF_width ws c hrest
  | .lit l :: ws, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hrest
      · simp
      · exact wiresTo1CNF_width ws c hrest
  | .gate _ :: ws, c, hc => wiresTo1CNF_width ws c hc

/-- Converts a single `DagGate` into a `KGate`, turning depth-`1` gates (those with no `Wire.gate`
inputs) into width-`1` `dnf`/`cnf` gates and preserving higher gates as `comb`. -/
def dagGateToKGate {n : Nat} (g : DagGate n) : KGate n :=
  if g.inputs.all (fun w => match w with | .gate _ => false | _ => true) then
    match g.kind with
    | .or => KGate.dnf (wiresTo1DNF g.inputs)
    | .and => KGate.cnf (wiresTo1CNF g.inputs)
  else
    KGate.comb g.kind g.inputs

/-- Embeds any `AC0Dag n` into a `KBottomDag n` with bottom width `1`, identical size, identical
depth, and identical evaluation on all inputs. -/
def ac0DagToKBottom {n : Nat} (C : AC0Dag n) : KBottomDag n :=
  { gates := C.gates.map dagGateToKGate, output := C.output }

/-- `ac0DagToKBottom` preserves circuit evaluation on every input `x`. -/
theorem ac0DagToKBottom_eval {n : Nat} (C : AC0Dag n) (x : Fin n → Bool) :
    (ac0DagToKBottom C).eval x = C.eval x := by
  have hgen : ∀ (gs : List (DagGate n)) (vals : List Bool),
      KBottomDag.evalGates x (gs.map dagGateToKGate) vals = AC0Dag.evalGates x gs vals := by
    intro gs
    induction gs with
    | nil => intro vals; rfl
    | cons g gs ih =>
        intro vals
        simp only [List.map_cons, KBottomDag.evalGates, AC0Dag.evalGates, List.foldl_cons]
        have hge : (dagGateToKGate g).eval x vals = g.eval x vals := by
          unfold dagGateToKGate
          split_ifs with hall
          · have hnogate : ∀ w ∈ g.inputs, ∀ idx, w ≠ .gate idx := by
              intro w hw idx heq
              have ht := List.all_eq_true.mp hall w hw
              rw [heq] at ht; cases ht
            cases hk : g.kind with
            | or =>
                simp only [KGate.eval, DagGate.eval, hk]
                exact wiresTo1DNF_eval x vals g.inputs hnogate
            | and =>
                simp only [KGate.eval, DagGate.eval, hk]
                exact wiresTo1CNF_eval x vals g.inputs hnogate
          · cases hk : g.kind <;> simp [DagGate.eval, KGate.eval, hk]
        rw [hge]
        exact ih (vals ++ [g.eval x vals])
  simp only [KBottomDag.eval, AC0Dag.eval, ac0DagToKBottom, hgen]

/-- `ac0DagToKBottom` preserves gate count, well-formedness, bottom width `1`, and depth (when
every gate has depth `≥ 1`). -/
theorem ac0DagToKBottom_spec {n : Nat} (C : AC0Dag n) (hwf : C.WellFormed) :
    (ac0DagToKBottom C).gates.length = C.gates.length ∧
    (ac0DagToKBottom C).WellFormed ∧
    (ac0DagToKBottom C).HasBottomWidth 1 ∧
    (ac0DagToKBottom C).depth ≤ C.depth := by
  refine ⟨List.length_map _, ?_, ?_, ?_⟩
  · refine ⟨by simpa [ac0DagToKBottom] using hwf.1, fun i => ?_⟩
    have hi : i.val < C.gates.length := by simpa [ac0DagToKBottom] using i.isLt
    simp only [ac0DagToKBottom, List.getElem_map]
    unfold dagGateToKGate
    split_ifs with hall
    · cases C.gates[i.val].kind <;> rfl
    · simp only [KGate.valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨fun w hw => hwf.2 ⟨i.val, hi⟩ w hw, ?_⟩
      have hnot : ∃ w ∈ C.gates[i.val].inputs, (match w with | .gate _ => false | _ => true) = false := by
        by_contra hnone
        push Not at hnone
        apply hall
        apply List.all_eq_true.mpr
        intro w hw
        have := hnone w hw
        cases h : (match w with | .gate _ => false | _ => true) <;> simp_all
      rcases hnot with ⟨w, hw, hwf'⟩
      refine ⟨w, hw, ?_⟩
      cases w with
      | gate _ => rfl
      | const _ => cases hwf'
      | lit _ => cases hwf'
  · intro g hg
    rcases List.mem_map.mp hg with ⟨dg, _, rfl⟩
    unfold dagGateToKGate
    split_ifs
    · cases dg.kind
      · exact wiresTo1CNF_width dg.inputs
      · exact wiresTo1DNF_width dg.inputs
    · trivial
  · have hdep_le : ∀ (gs : List (DagGate n)) (ds₁ ds₂ : List Nat),
        ds₁.length = ds₂.length →
        (∀ j, ds₁.getD j 0 ≤ ds₂.getD j 0) →
        ∀ j, (gs.map dagGateToKGate |>.foldl (fun ds g => ds ++ [g.depth ds]) ds₁).getD j 0 ≤
             (gs.foldl (fun ds g => ds ++ [g.depth ds]) ds₂).getD j 0 := by
      intro gs
      induction gs with
      | nil => intro ds₁ ds₂ _ hle j; exact hle j
      | cons g gs ih =>
          intro ds₁ ds₂ hlen hle j
          simp only [List.map_cons, List.foldl_cons]
          apply ih (ds₁ ++ [(dagGateToKGate g).depth ds₁]) (ds₂ ++ [g.depth ds₂])
          · simp [hlen]
          · intro k
            by_cases hk : k < ds₁.length
            · have hk2 : k < ds₂.length := hlen ▸ hk
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
                List.getElem?_append_left hk2]
              simpa [List.getD_eq_getElem?_getD] using hle k
            · by_cases hkeq : k = ds₁.length
              · subst hkeq
                have hget1 : (ds₁ ++ [(dagGateToKGate g).depth ds₁]).getD ds₁.length 0 =
                    (dagGateToKGate g).depth ds₁ := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                have hget2 : (ds₂ ++ [g.depth ds₂]).getD ds₁.length 0 = g.depth ds₂ := by
                  rw [hlen]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                rw [hget1, hget2]
                unfold dagGateToKGate
                split_ifs
                · cases g.kind <;> simp [KGate.depth, DagGate.depth]
                · simp only [KGate.depth, DagGate.depth]
                  have hm := kdag_foldl_max_wire_mono ds₁ ds₂ (fun w => by
                    cases w with
                    | const _ | lit _ => exact le_refl 0
                    | gate idx => exact hle idx) g.inputs 0 0 (le_refl 0)
                  omega
              · have hgt1 : ds₁.length + 1 ≤ k := by omega
                have hgt2 : ds₂.length + 1 ≤ k := by omega
                have hnone1 : (ds₁ ++ [(dagGateToKGate g).depth ds₁])[k]? = none :=
                  List.getElem?_eq_none (by simp; omega)
                have hnone2 : (ds₂ ++ [g.depth ds₂])[k]? = none :=
                  List.getElem?_eq_none (by simp; omega)
                simp [List.getD_eq_getElem?_getD, hnone1, hnone2]
    have hall := hdep_le C.gates [] [] rfl (fun _ => le_refl 0)
    unfold KBottomDag.depth AC0Dag.depth KBottomDag.depths AC0Dag.depths ac0DagToKBottom
    dsimp only
    rw [kdag_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hlen_eq :
        ((C.gates.map dagGateToKGate).foldl (fun ds g => ds ++ [g.depth ds]) []).length =
        (C.gates.foldl (fun ds g => ds ++ [g.depth ds]) []).length := by
      rw [foldl_append_length, foldl_append_length, List.length_map]
    have hj2 : j < (C.gates.foldl (fun ds g => ds ++ [g.depth ds]) []).length := hlen_eq ▸ hj
    have hgj := hall j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj2, Option.getD_some] at hgj
    have hmem2 : (C.gates.foldl (fun ds g => ds ++ [g.depth ds]) [])[j] ∈
        C.gates.foldl (fun ds g => ds ++ [g.depth ds]) [] := List.getElem_mem hj2
    have hle_max := (kdag_foldl_max_le_iff
      (C.gates.foldl (fun ds g => ds ++ [g.depth ds]) []) 0
      ((C.gates.foldl (fun ds g => ds ++ [g.depth ds]) []).foldl max 0)).mp (le_refl _)
    exact le_trans hgj (hle_max.2 _ hmem2)

/-- Extracts the family of clean `k`-DNFs representing every bottom (`dnf`/`cnf`) gate in a
`KBottomDag`. For a `cnf F`, we include `F.negateToDNF.normalize`. -/
def bottomDNFFamily {n : Nat} (C : KBottomDag n) : List (DNF n) :=
  C.gates.filterMap fun g =>
    match g with
    | .dnf F => some F.normalize
    | .cnf F => some F.negateToDNF.normalize
    | .comb _ _ => none

/-- `bottomDNFFamily C` has length at most `C.gates.length`, and every DNF in it is a clean
`k`-DNF when `C.HasBottomWidth k`. -/
theorem bottomDNFFamily_spec {n k : Nat} {C : KBottomDag n} (hbw : C.HasBottomWidth k) :
    (bottomDNFFamily C).length ≤ C.gates.length ∧
    ∀ G ∈ bottomDNFFamily C, G.IsKDNF k := by
  refine ⟨List.length_filterMap_le _ _, fun G hG => ?_⟩
  rcases List.mem_filterMap.mp hG with ⟨g, hgmem, hgf⟩
  have hgw := hbw g hgmem
  cases g with
  | dnf F =>
      simp only [Option.some.injEq] at hgf; subst hgf
      exact DNF.isKDNF_normalize hgw
  | cnf F =>
      simp only [Option.some.injEq] at hgf; subst hgf
      exact DNF.isKDNF_normalize (CNF.negateToDNF_width hgw)
  | comb _ _ => cases hgf

/-- Decision tree of depth `≤ 1` computing a literal restricted by `ρ`. -/
def litDT {n : Nat} (l : Lit n) (ρ : Restr n) : DT n Bool :=
  match l.restrict ρ with
  | some b => DT.leaf b
  | none => DT.branch l.var (DT.leaf l.neg) (DT.leaf (!l.neg))

/-- `litDT l ρ` has depth `≤ 1` and evaluates to `l.eval (applyRestr ρ x)`. -/
theorem litDT_spec {n : Nat} (l : Lit n) (ρ : Restr n) :
    (litDT l ρ).depth ≤ 1 ∧ ∀ x, (litDT l ρ).eval x = l.eval (applyRestr ρ x) := by
  unfold litDT
  cases h : l.restrict ρ with
  | some b =>
      refine ⟨by simp [DT.depth], fun x => ?_⟩
      simp only [Lit.restrict] at h
      cases hρ : ρ l.var with
      | none => rw [hρ] at h; cases h
      | some c =>
          rw [hρ, Option.some.injEq] at h
          simp [DT.eval, Lit.eval, applyRestr, hρ, h]
  | none =>
      refine ⟨by simp [DT.depth], fun x => ?_⟩
      simp only [Lit.restrict] at h
      cases hρ : ρ l.var with
      | some c => rw [hρ] at h; cases h
      | none =>
          simp only [DT.eval, Lit.eval, applyRestr, hρ, Option.getD_none]
          cases x l.var <;> cases l.neg <;> rfl

/-- Builds a decision tree for a single depth-`≤ 1` wire under restriction `ρ`, given the table
`dts` of collapsed decision trees for prior gates. -/
def wireCollapsedDT {n : Nat} (ρ : Restr n) (dts : List (Option (DT n Bool))) :
    Wire n → DT n Bool
  | .const b => DT.leaf b
  | .lit l => litDT l ρ
  | .gate idx => (dts.getD idx none).getD (DT.leaf false)

/-- Builds `(newGates, collapsedDTs)` by collapsing all depth-`1` gates of `C` to decision trees
under `ρ` and merging depth-`2` `comb` gates into depth-`1` `dnf`/`cnf` gates. -/
def collapseGatesAux {n : Nat} (ρ : Restr n) :
    List (KGate n) → List Nat → List (Option (DT n Bool)) → List (KGate n)
  | [], _, _ => []
  | g :: gs, ds, dts =>
      let gd := g.depth ds
      let (g', dtOpt) : KGate n × Option (DT n Bool) :=
        match g with
        | .dnf F =>
            let T := canonDT F.normalize ρ
            (KGate.dnf (dtToDNF T), some T)
        | .cnf F =>
            let T := (canonDT F.negateToDNF.normalize ρ).map (! ·)
            (KGate.cnf (dtToCNF T), some T)
        | .comb kind inputs =>
            if gd ≤ 2 then
              match kind with
              | .or =>
                  (KGate.dnf (inputs.flatMap (fun w => dtToDNF (wireCollapsedDT ρ dts w))), none)
              | .and =>
                  (KGate.cnf (inputs.flatMap (fun w => dtToCNF (wireCollapsedDT ρ dts w))), none)
            else
              (KGate.comb kind (inputs.map (Wire.restrict ρ)), none)
      g' :: collapseGatesAux ρ gs (ds ++ [gd]) (dts ++ [dtOpt])

/-- One-layer collapse of a `KBottomDag` under restriction `ρ`. -/
def collapseKBottomDag {n : Nat} (C : KBottomDag n) (ρ : Restr n) : KBottomDag n :=
  { gates := collapseGatesAux ρ C.gates [] []
    output := C.output.restrict ρ }

private theorem kGate_depth_ge_one {n : Nat} (ds : List Nat) (g : KGate n) :
    1 ≤ g.depth ds := by
  cases g with
  | dnf _ | cnf _ => exact le_refl 1
  | comb _ inputs => simp [KGate.depth]

private theorem kGate_comb_depth_ge_two {n : Nat} (ds : List Nat) (kind : GateKind)
    (inputs : List (Wire n))
    (hval : (KGate.comb kind inputs).valid ds.length = true)
    (hds1 : ∀ j, j < ds.length → 1 ≤ ds.getD j 0) :
    2 ≤ (KGate.comb kind inputs).depth ds := by
  simp only [KGate.valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hval
  rcases hval.2 with ⟨w, hwmem, hwgate⟩
  cases w with
  | const _ => cases hwgate
  | lit _ => cases hwgate
  | gate idx =>
      have hidx : idx < ds.length := of_decide_eq_true (hval.1 (.gate idx) hwmem)
      have h1 : 1 ≤ ds.getD idx 0 := hds1 idx hidx
      have hle : ds.getD idx 0 ≤ inputs.foldl (fun acc w => max acc (w.depth ds)) 0 := by
        have hm := (kdag_foldl_max_wire_le ds inputs 0
          (inputs.foldl (fun acc w => max acc (w.depth ds)) 0)).mp (le_refl _)
        exact hm.2 (.gate idx) hwmem
      simp only [KGate.depth]
      omega

private theorem list_any_congr {α : Type} :
    ∀ (l : List α) (p q : α → Bool), (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _, _, _ => rfl
  | a :: l, p, q, h => by
      simp only [List.any_cons, h a List.mem_cons_self]
      exact congrArg (q a || ·) (list_any_congr l p q (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem list_all_congr {α : Type} :
    ∀ (l : List α) (p q : α → Bool), (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _, _, _ => rfl
  | a :: l, p, q, h => by
      simp only [List.all_cons, h a List.mem_cons_self]
      exact congrArg (q a && ·) (list_all_congr l p q (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Key invariant of `collapseGatesAux`: preserves evaluation under `applyRestr ρ x`, preserves
gate count and well-formedness, reduces depth from `h + 1` to `≤ h`, and produces bottom width
`≤ s` whenever every bottom DNF in `C` has canonical DT depth `≤ s` under `ρ`. -/
theorem collapseKBottomDag_spec {n s : Nat} (hs : 1 ≤ s) (C : KBottomDag n) (ρ : Restr n)
    (hwf : C.WellFormed)
    (hdt : ∀ G ∈ bottomDNFFamily C, (canonDT G ρ).depth ≤ s) :
    (collapseKBottomDag C ρ).gates.length = C.gates.length ∧
    (collapseKBottomDag C ρ).WellFormed ∧
    (collapseKBottomDag C ρ).HasBottomWidth s ∧
    (∀ x : Fin n → Bool, (collapseKBottomDag C ρ).eval x = C.eval (applyRestr ρ x)) ∧
    (∀ h : Nat, 1 ≤ h → C.depth ≤ h + 1 → (collapseKBottomDag C ρ).depth ≤ h) := by
  have hlen_aux : ∀ (gs : List (KGate n)) (ds : List Nat) (dts : List (Option (DT n Bool))),
      (collapseGatesAux ρ gs ds dts).length = gs.length := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih => intro ds dts; simp [collapseGatesAux, ih]
  have hmem_dnf : ∀ (F : DNF n), KGate.dnf F ∈ C.gates → (canonDT F.normalize ρ).depth ≤ s := by
    intro F hF
    apply hdt F.normalize
    exact List.mem_filterMap.mpr ⟨.dnf F, hF, rfl⟩
  have hmem_cnf : ∀ (F : CNF n), KGate.cnf F ∈ C.gates →
      (canonDT F.negateToDNF.normalize ρ).depth ≤ s := by
    intro F hF
    apply hdt F.negateToDNF.normalize
    exact List.mem_filterMap.mpr ⟨.cnf F, hF, rfl⟩
  have hmain : ∀ (gs : List (KGate n)) (ds oldDs : List Nat) (dts : List (Option (DT n Bool)))
      (oldVals newVals : List Bool) (x : Fin n → Bool),
      ds.length = oldDs.length →
      dts.length = ds.length →
      oldVals.length = ds.length →
      newVals.length = ds.length →
      (∀ g ∈ gs, g ∈ C.gates) →
      (∀ i : Nat, ∀ hi : i < gs.length, gs[i].valid (ds.length + i) = true) →
      (∀ j, j < ds.length → 1 ≤ ds.getD j 0) →
      (∀ j, j < ds.length → oldVals.getD j false = newVals.getD j false) →
      (∀ j, j < ds.length → oldDs.getD j 0 ≤ max 1 (ds.getD j 0 - 1)) →
      (∀ j, j < ds.length → ds.getD j 0 ≤ 1 →
        ∃ T : DT n Bool, dts.getD j none = some T ∧ T.depth ≤ s ∧
          T.eval x = oldVals.getD j false) →
      (∀ g' ∈ collapseGatesAux ρ gs ds dts, g'.HasWidth s) ∧
      (∀ i : Nat, ∀ hi : i < (collapseGatesAux ρ gs ds dts).length,
        (collapseGatesAux ρ gs ds dts)[i].valid (ds.length + i) = true) ∧
      (∀ j, j < ds.length + gs.length →
        (KBottomDag.evalGates (applyRestr ρ x) gs oldVals).getD j false =
        (KBottomDag.evalGates x (collapseGatesAux ρ gs ds dts) newVals).getD j false) ∧
      (∀ j, j < ds.length + gs.length →
        ((collapseGatesAux ρ gs ds dts).foldl (fun a g => a ++ [g.depth a]) oldDs).getD j 0 ≤
        max 1 ((gs.foldl (fun a g => a ++ [g.depth a]) ds).getD j 0 - 1)) := by
    intro gs
    induction gs with
    | nil =>
        intro ds oldDs dts oldVals newVals x _ _ _ _ _ _ _ hev hdep _
        refine ⟨fun _ h => (by cases h), fun _ hi => (by simp [collapseGatesAux] at hi),
          fun j hj => hev j (by simpa using hj), fun j hj => hdep j (by simpa using hj)⟩
    | cons g gs ih =>
        intro ds oldDs dts oldVals newVals x hlen1 hlen2 hlen3 hlen4 hsub hval hds1 hev hdep hdts
        have hgC : g ∈ C.gates := hsub g List.mem_cons_self
        have hgval : g.valid ds.length = true := by simpa using hval 0 (Nat.zero_lt_succ _)
        let gd := g.depth ds
        have hwire_dt : ∀ w : Wire n, w.valid ds.length = true → w.depth ds ≤ 1 →
            (wireCollapsedDT ρ dts w).depth ≤ s ∧
            (wireCollapsedDT ρ dts w).eval x = w.eval (applyRestr ρ x) oldVals := by
          intro w hwv hwd
          cases w with
          | const b => exact ⟨by simp [wireCollapsedDT, DT.depth], rfl⟩
          | lit l =>
              have hl := litDT_spec l ρ
              exact ⟨le_trans hl.1 hs, hl.2 x⟩
          | gate idx =>
              have hidx : idx < ds.length := of_decide_eq_true hwv
              rcases hdts idx hidx hwd with ⟨T, hT, hTdep, hTev⟩
              simp only [wireCollapsedDT, hT, Option.getD_some]
              exact ⟨hTdep, hTev⟩
        let g' : KGate n :=
          match g with
          | .dnf F => KGate.dnf (dtToDNF (canonDT F.normalize ρ))
          | .cnf F => KGate.cnf (dtToCNF ((canonDT F.negateToDNF.normalize ρ).map (! ·)))
          | .comb kind inputs =>
              if gd ≤ 2 then
                match kind with
                | .or => KGate.dnf (inputs.flatMap (fun w => dtToDNF (wireCollapsedDT ρ dts w)))
                | .and => KGate.cnf (inputs.flatMap (fun w => dtToCNF (wireCollapsedDT ρ dts w)))
              else KGate.comb kind (inputs.map (Wire.restrict ρ))
        let dtOpt : Option (DT n Bool) :=
          match g with
          | .dnf F => some (canonDT F.normalize ρ)
          | .cnf F => some ((canonDT F.negateToDNF.normalize ρ).map (! ·))
          | .comb _ _ => none
        have hstep_eq : collapseGatesAux ρ (g :: gs) ds dts =
            g' :: collapseGatesAux ρ gs (ds ++ [gd]) (dts ++ [dtOpt]) := by
          cases g with
          | dnf F => rfl
          | cnf F => rfl
          | comb kind inputs =>
              simp only [collapseGatesAux, g', dtOpt, gd]
              split_ifs <;> cases kind <;> rfl
        have hg'_width : g'.HasWidth s := by
          cases hg : g with
          | dnf F =>
              subst hg
              intro t ht
              exact le_trans (dtToDNF_width _ t ht) (hmem_dnf F hgC)
          | cnf F =>
              subst hg
              intro c hc
              have hdepT : ((canonDT F.negateToDNF.normalize ρ).map (! ·)).depth ≤ s := by
                rw [DT.depth_map]; exact hmem_cnf F hgC
              exact le_trans (dtToCNF_width _ c hc) hdepT
          | comb kind inputs =>
              subst hg
              simp only [g']
              split_ifs with hgd2
              · have hwd_all : ∀ w ∈ inputs, w.depth ds ≤ 1 := by
                  have hle : inputs.foldl (fun acc w => max acc (w.depth ds)) 0 ≤ 1 := by
                    dsimp only [gd, KGate.depth] at hgd2; omega
                  exact ((kdag_foldl_max_wire_le ds inputs 0 1).mp hle).2
                have hwv_all : ∀ w ∈ inputs, w.valid ds.length = true :=
                  List.all_eq_true.mp (Bool.and_eq_true_iff.mp hgval).1
                cases kind with
                | or =>
                    intro t ht
                    rcases List.mem_flatMap.mp ht with ⟨w, hw, htw⟩
                    exact le_trans (dtToDNF_width _ t htw)
                      (hwire_dt w (hwv_all w hw) (hwd_all w hw)).1
                | and =>
                    intro c hc
                    rcases List.mem_flatMap.mp hc with ⟨w, hw, hcw⟩
                    exact le_trans (dtToCNF_width _ c hcw)
                      (hwire_dt w (hwv_all w hw) (hwd_all w hw)).1
              · trivial
        have hg'_val : g'.valid ds.length = true := by
          cases hg : g with
          | dnf _ => subst hg; rfl
          | cnf _ => subst hg; rfl
          | comb kind inputs =>
              subst hg
              simp only [g']
              split_ifs
              · cases kind <;> rfl
              · simp only [KGate.valid, Bool.and_eq_true, List.all_map, List.all_eq_true,
                  List.any_map, List.any_eq_true]
                have hgv := Bool.and_eq_true_iff.mp hgval
                refine ⟨fun w hw => ?_, ?_⟩
                · have hwv := List.all_eq_true.mp hgv.1 w hw
                  cases w with
                  | const _ => rfl
                  | gate _ => exact hwv
                  | lit l =>
                      simp only [Function.comp_apply, Wire.restrict]
                      cases l.restrict ρ <;> rfl
                · rcases List.any_eq_true.mp hgv.2 with ⟨w, hw, hwg⟩
                  refine ⟨w, hw, ?_⟩
                  cases w with
                  | gate _ => rfl
                  | const _ => cases hwg
                  | lit _ => cases hwg
        have hg'_ev : g.eval (applyRestr ρ x) oldVals = g'.eval x newVals := by
          cases hg : g with
          | dnf F =>
              subst hg
              simp only [KGate.eval, g', dtToDNF_eval, canonDT_eval, DNF.eval_normalize]
          | cnf F =>
              subst hg
              simp only [KGate.eval, g', dtToCNF_eval, DT.eval_map, canonDT_eval,
                DNF.eval_normalize, CNF.eval_negateToDNF, Bool.not_not]
          | comb kind inputs =>
              subst hg
              simp only [g']
              have hwv_all : ∀ w ∈ inputs, w.valid ds.length = true :=
                List.all_eq_true.mp (Bool.and_eq_true_iff.mp hgval).1
              split_ifs with hgd2
              · have hwd_all : ∀ w ∈ inputs, w.depth ds ≤ 1 := by
                  have hle : inputs.foldl (fun acc w => max acc (w.depth ds)) 0 ≤ 1 := by
                    dsimp only [gd, KGate.depth] at hgd2; omega
                  exact ((kdag_foldl_max_wire_le ds inputs 0 1).mp hle).2
                cases kind with
                | or =>
                    simp only [KGate.eval, DNF.eval, List.any_flatMap]
                    apply list_any_congr
                    intro w hw
                    have hsub := (hwire_dt w (hwv_all w hw) (hwd_all w hw)).2
                    have hdnf : (dtToDNF (wireCollapsedDT ρ dts w)).any
                        (fun t => Term.eval t x) = (wireCollapsedDT ρ dts w).eval x :=
                      dtToDNF_eval _ x
                    rw [hdnf, hsub]
                | and =>
                    simp only [KGate.eval, CNF.eval, List.all_flatMap]
                    apply list_all_congr
                    intro w hw
                    have hsub := (hwire_dt w (hwv_all w hw) (hwd_all w hw)).2
                    have hcnf : (dtToCNF (wireCollapsedDT ρ dts w)).all
                        (fun c => Clause.eval c x) = (wireCollapsedDT ρ dts w).eval x :=
                      dtToCNF_eval _ x
                    rw [hcnf, hsub]
              · cases kind with
                | or =>
                    simp only [KGate.eval, List.any_map]
                    apply list_any_congr
                    intro w hw
                    simp only [Function.comp_apply, Wire.eval_restrict]
                    cases w with
                    | const _ | lit _ => rfl
                    | gate idx =>
                        have hidx : idx < ds.length := of_decide_eq_true (hwv_all _ hw)
                        exact hev idx hidx
                | and =>
                    simp only [KGate.eval, List.all_map]
                    apply list_all_congr
                    intro w hw
                    simp only [Function.comp_apply, Wire.eval_restrict]
                    cases w with
                    | const _ | lit _ => rfl
                    | gate idx =>
                        have hidx : idx < ds.length := of_decide_eq_true (hwv_all _ hw)
                        exact hev idx hidx
        have hg'_dep : g'.depth oldDs ≤ max 1 (gd - 1) := by
          cases hg : g with
          | dnf _ => subst hg; simp [g', KGate.depth]
          | cnf _ => subst hg; simp [g', KGate.depth]
          | comb kind inputs =>
              subst hg
              simp only [g']
              split_ifs with hgd2
              · cases kind <;> simp [KGate.depth]
              · have hgd3 : 3 ≤ gd := by omega
                have hwv_all : ∀ w ∈ inputs, w.valid ds.length = true :=
                  List.all_eq_true.mp (Bool.and_eq_true_iff.mp hgval).1
                have hm : inputs.foldl (fun acc w => max acc (w.depth ds)) 0 = gd - 1 := by
                  dsimp only [gd, KGate.depth]; omega
                have hle_new : (inputs.map (Wire.restrict ρ)).foldl
                    (fun acc w => max acc (w.depth oldDs)) 0 ≤ max 1 (gd - 2) := by
                  rw [kdag_foldl_max_wire_le]
                  refine ⟨Nat.zero_le _, fun w' hw' => ?_⟩
                  rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
                  have h1 := Wire.depth_restrict_le ρ oldDs w
                  have h2 : w.depth oldDs ≤ max 1 (w.depth ds - 1) := by
                    cases w with
                    | const _ | lit _ => simp [Wire.depth]
                    | gate idx =>
                        have hidx : idx < ds.length := of_decide_eq_true (hwv_all _ hw)
                        exact hdep idx hidx
                  have h3 : w.depth ds ≤ gd - 1 :=
                    ((kdag_foldl_max_wire_le ds inputs 0 (gd - 1)).mp (le_of_eq hm)).2 w hw
                  omega
                simp only [KGate.depth]
                omega
        have hdt_new : gd ≤ 1 →
            ∃ T : DT n Bool, dtOpt = some T ∧ T.depth ≤ s ∧
              T.eval x = g.eval (applyRestr ρ x) oldVals := by
          intro hgd1
          cases hg : g with
          | dnf F =>
              subst hg
              refine ⟨canonDT F.normalize ρ, rfl, hmem_dnf F hgC, ?_⟩
              simp [KGate.eval, canonDT_eval, DNF.eval_normalize]
          | cnf F =>
              subst hg
              refine ⟨(canonDT F.negateToDNF.normalize ρ).map (! ·), rfl,
                by rw [DT.depth_map]; exact hmem_cnf F hgC, ?_⟩
              simp [KGate.eval, DT.eval_map, canonDT_eval, DNF.eval_normalize, CNF.eval_negateToDNF]
          | comb kind inputs =>
              subst hg
              have hge2 := kGate_comb_depth_ge_two ds kind inputs hgval hds1
              dsimp only [gd] at hgd1
              omega
        have hih := ih (ds ++ [gd]) (oldDs ++ [g'.depth oldDs]) (dts ++ [dtOpt])
          (oldVals ++ [g.eval (applyRestr ρ x) oldVals]) (newVals ++ [g'.eval x newVals]) x
          (by simp [hlen1]) (by simp [hlen2]) (by simp [hlen3]) (by simp [hlen4])
          (fun g₀ hg₀ => hsub g₀ (List.mem_cons_of_mem _ hg₀))
          (fun i hi => by
            have := hval (i + 1) (Nat.succ_lt_succ hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
          (fun j hj => by
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < ds.length
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              simpa [List.getD_eq_getElem?_getD] using hds1 j hlt
            · have hjeq : j = ds.length := by omega
              subst hjeq
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              exact kGate_depth_ge_one ds g)
          (fun j hj => by
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < ds.length
            · simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (hlt.trans_eq hlen3.symm),
                List.getElem?_append_left (hlt.trans_eq hlen4.symm)]
              simpa [List.getD_eq_getElem?_getD] using hev j hlt
            · have hjeq : j = ds.length := by omega
              subst hjeq
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_of_eq hlen3),
                List.getElem?_append_right (le_of_eq hlen4),
                hlen3, hlen4, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              exact hg'_ev)
          (fun j hj => by
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < ds.length
            · simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (hlt.trans_eq hlen1),
                List.getElem?_append_left hlt]
              simpa [List.getD_eq_getElem?_getD] using hdep j hlt
            · have hjeq : j = ds.length := by omega
              subst hjeq
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_of_eq hlen1.symm),
                List.getElem?_append_right (le_refl _),
                ← hlen1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              exact hg'_dep)
          (fun j hj hjd => by
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < ds.length
            · simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (hlt.trans_eq hlen2.symm),
                List.getElem?_append_left (hlt.trans_eq hlen3.symm),
                List.getElem?_append_left hlt] at hjd ⊢
              simpa [List.getD_eq_getElem?_getD] using hdts j hlt hjd
            · have hjeq : j = ds.length := by omega
              subst hjeq
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_of_eq hlen2),
                List.getElem?_append_right (le_of_eq hlen3),
                List.getElem?_append_right (le_refl _),
                hlen2, hlen3, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hjd ⊢
              exact hdt_new hjd)
        rw [hstep_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro g₀ hg₀
          rcases List.mem_cons.mp hg₀ with rfl | hrest
          · exact hg'_width
          · exact hih.1 g₀ hrest
        · intro i hi
          cases i with
          | zero => simpa using hg'_val
          | succ i' =>
              have hi' : i' < (collapseGatesAux ρ gs (ds ++ [gd]) (dts ++ [dtOpt])).length := by
                simp at hi; omega
              have := hih.2.1 i' hi'
              simpa [Nat.add_assoc, Nat.add_comm 1 i'] using this
        · intro j hj
          have hj' : j < (ds ++ [gd]).length + gs.length := by simp at hj ⊢; omega
          simpa [KBottomDag.evalGates, List.foldl_cons] using hih.2.2.1 j hj'
        · intro j hj
          have hj' : j < (ds ++ [gd]).length + gs.length := by simp at hj ⊢; omega
          simpa [List.foldl_cons] using hih.2.2.2 j hj'
  have h0 := fun x => hmain C.gates [] [] [] [] [] x rfl rfl rfl rfl
    (fun g hg => hg) (fun i hi => by simpa using hwf.2 ⟨i, hi⟩)
    (fun _ hj => by simp at hj) (fun _ hj => by simp at hj)
    (fun _ hj => by simp at hj) (fun _ hj => by simp at hj)
  have h0_def := h0 (fun _ => false)
  refine ⟨hlen_aux C.gates [] [], ?_, h0_def.1, ?_, ?_⟩
  · refine ⟨?_, fun i => ?_⟩
    · simp only [collapseKBottomDag, hlen_aux]
      cases hco : C.output with
      | const _ => rfl
      | lit l => simp [Wire.restrict]; cases l.restrict ρ <;> rfl
      | gate idx => simpa [Wire.restrict, hco] using hwf.1
    · have hvalid := h0_def.2.1 i.val i.isLt
      simp only [List.length_nil, Nat.zero_add] at hvalid
      exact hvalid
  · intro x
    have hx := h0 x
    unfold KBottomDag.eval collapseKBottomDag
    dsimp only
    rw [Wire.eval_restrict]
    cases hco : C.output with
    | const _ | lit _ => rfl
    | gate idx =>
        have hwv : Wire.valid C.gates.length (.gate idx) = true := hco ▸ hwf.1
        have hidx : idx < C.gates.length := of_decide_eq_true hwv
        exact (hx.2.2.1 idx (by simpa using hidx)).symm
  · intro h hh hCdep
    unfold KBottomDag.depth KBottomDag.depths at hCdep ⊢
    unfold collapseKBottomDag
    dsimp only
    rw [kdag_foldl_max_le_iff]
    refine ⟨Nat.zero_le _, fun d' hd' => ?_⟩
    rcases List.mem_iff_getElem.mp hd' with ⟨j, hj, rfl⟩
    have hj_len : j < C.gates.length := by
      have hl : ((collapseGatesAux ρ C.gates [] []).foldl (fun a g => a ++ [g.depth a]) []).length =
          C.gates.length := by
        rw [foldl_append_length, hlen_aux]; simp
      omega
    have hj_old : j < (C.gates.foldl (fun a g => a ++ [g.depth a]) []).length := by
      rw [foldl_append_length]; simpa using hj_len
    have hstep := h0_def.2.2.2 j (by simpa using hj_len)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj_old, Option.getD_some] at hstep
    have hCmem : (C.gates.foldl (fun a g => a ++ [g.depth a]) [])[j] ∈
        C.gates.foldl (fun a g => a ++ [g.depth a]) [] :=
      List.getElem_mem hj_old
    have hCle : (C.gates.foldl (fun a g => a ++ [g.depth a]) [])[j] ≤ h + 1 :=
      ((kdag_foldl_max_le_iff _ 0 (h + 1)).mp hCdep).2 _ hCmem
    omega

/-- Any well-formed `KBottomDag` of depth `≤ 1` and bottom width `≤ k` is computed by a constant,
literal, single clean `k`-DNF, or negated single clean `k`-DNF. -/
theorem kBottomDag_depth_le_1_rep {n k : Nat} (C : KBottomDag n) (hwf : C.WellFormed)
    (hbw : C.HasBottomWidth k) (hdep : C.depth ≤ 1) :
    (∃ b : Bool, ∀ x, C.eval x = b) ∨
    (∃ l : Lit n, ∀ x, C.eval x = l.eval x) ∨
    (∃ F : DNF n, F.IsKDNF k ∧ ∀ x, C.eval x = DNF.eval F x) ∨
    (∃ F : DNF n, F.IsKDNF k ∧ ∀ x, C.eval x = !(DNF.eval F x)) := by
  cases hco : C.output with
  | const b => exact Or.inl ⟨b, fun x => by simp [KBottomDag.eval, hco, Wire.eval]⟩
  | lit l => exact Or.inr (Or.inl ⟨l, fun x => by simp [KBottomDag.eval, hco, Wire.eval]⟩)
  | gate idx =>
      have hwv : Wire.valid C.gates.length (.gate idx) = true := hco ▸ hwf.1
      have hidx : idx < C.gates.length := of_decide_eq_true hwv
      have hval_eval : ∀ x : Fin n → Bool,
          C.eval x = C.gates[idx].eval x
            ((C.gates.take idx).foldl (fun acc g => acc ++ [g.eval x acc]) []) := by
        intro x
        unfold KBottomDag.eval KBottomDag.evalGates
        rw [hco]
        simp only [Wire.eval]
        have hg := foldl_append_getD (fun acc (g : KGate n) => g.eval x acc) false C.gates []
          idx hidx
        simpa using hg
      have hdep_idx : C.gates[idx].depth
          ((C.gates.take idx).foldl (fun ds g => ds ++ [g.depth ds]) []) ≤ 1 := by
        have hg := foldl_append_getD (fun ds (g : KGate n) => g.depth ds) 0 C.gates [] idx hidx
        have hlen_d : idx < (KBottomDag.depths C.gates).length := by
          unfold KBottomDag.depths; rw [foldl_append_length]; simpa using hidx
        have hmem : (KBottomDag.depths C.gates)[idx] ∈ KBottomDag.depths C.gates :=
          List.getElem_mem hlen_d
        have hle := ((kdag_foldl_max_le_iff (KBottomDag.depths C.gates) 0 1).mp hdep).2 _ hmem
        simp only [KBottomDag.depths] at hlen_d hmem hle
        simp only [List.length_nil, Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlen_d, Option.getD_some] at hg
        omega
      have hds_ge1 : ∀ (gs : List (KGate n)) (ds : List Nat),
          (∀ j, j < ds.length → 1 ≤ ds.getD j 0) →
          ∀ j, j < (gs.foldl (fun a g => a ++ [g.depth a]) ds).length →
            1 ≤ (gs.foldl (fun a g => a ++ [g.depth a]) ds).getD j 0 := by
        intro gs
        induction gs with
        | nil => intro ds h j hj; exact h j hj
        | cons g gs ih =>
            intro ds h j hj
            simp only [List.foldl_cons] at hj ⊢
            apply ih (ds ++ [g.depth ds]) _ j hj
            intro j' hj'
            simp only [List.length_append, List.length_singleton] at hj'
            by_cases hlt : j' < ds.length
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              simpa [List.getD_eq_getElem?_getD] using h j' hlt
            · have hjeq : j' = ds.length := by omega
              subst hjeq
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              exact kGate_depth_ge_one ds g
      cases hg : C.gates[idx] with
      | dnf F =>
          refine Or.inr (Or.inr (Or.inl ⟨F.normalize, ?_, fun x => ?_⟩))
          · have hw := hbw (.dnf F) (hg ▸ List.getElem_mem hidx)
            exact DNF.isKDNF_normalize hw
          · rw [hval_eval x, hg, KGate.eval, DNF.eval_normalize]
      | cnf F =>
          refine Or.inr (Or.inr (Or.inr ⟨F.negateToDNF.normalize, ?_, fun x => ?_⟩))
          · have hw := hbw (.cnf F) (hg ▸ List.getElem_mem hidx)
            exact DNF.isKDNF_normalize (CNF.negateToDNF_width hw)
          · rw [hval_eval x, hg, KGate.eval, DNF.eval_normalize, CNF.eval_negateToDNF,
              Bool.not_not]
      | comb kind inputs =>
          exfalso
          have hgv : (KGate.comb kind inputs).valid idx = true := by
            have := hwf.2 ⟨idx, hidx⟩; rwa [hg] at this
          let ds_pre := (C.gates.take idx).foldl (fun ds g => ds ++ [g.depth ds]) []
          have hds_len : ds_pre.length = idx := by
            dsimp only [ds_pre]; rw [foldl_append_length, List.length_take]; simp; omega
          have hge2 := kGate_comb_depth_ge_two ds_pre kind inputs (hds_len.symm ▸ hgv)
            (hds_ge1 (C.gates.take idx) [] (fun _ h => by simp at h))
          dsimp only [ds_pre] at hge2
          rw [hg] at hdep_idx
          omega

/-- Decision tree composition under a second restriction `ρ₂`: prunes branches of `T` fixed by
`ρ₂` and substitutes `f path val` at each reached leaf. -/
def DT.bindRestrict {n : Nat} {α β : Type} (ρ₂ : Restr n) :
    DT n α → List (Fin n × Bool) → (List (Fin n × Bool) → α → DT n β) → DT n β
  | .leaf v, acc, f => f acc v
  | .branch v lo hi, acc, f =>
      match ρ₂ v with
      | some false => DT.bindRestrict ρ₂ lo (acc ++ [(v, false)]) f
      | some true => DT.bindRestrict ρ₂ hi (acc ++ [(v, true)]) f
      | none =>
          DT.branch v
            (DT.bindRestrict ρ₂ lo (acc ++ [(v, false)]) f)
            (DT.bindRestrict ρ₂ hi (acc ++ [(v, true)]) f)

/-- Depth bound for `DT.bindRestrict`. -/
theorem DT.depth_bindRestrict_le {n : Nat} {α β : Type} (ρ₂ : Restr n) (d₂ : Nat) :
    ∀ (T : DT n α) (acc : List (Fin n × Bool)) (f : List (Fin n × Bool) → α → DT n β),
      (∀ q ∈ T.leafPaths, (f (acc ++ q.1) q.2).depth ≤ d₂) →
      (DT.bindRestrict ρ₂ T acc f).depth ≤ T.depth + d₂
  | .leaf v, acc, f, h => by
      simpa [DT.bindRestrict, DT.depth, DT.leafPaths] using h ([], v) List.mem_cons_self
  | .branch v lo hi, acc, f, h => by
      have hlo : ∀ q ∈ lo.leafPaths, (f ((acc ++ [(v, false)]) ++ q.1) q.2).depth ≤ d₂ := by
        intro q hq
        have hmem : ((v, false) :: q.1, q.2) ∈ (DT.branch v lo hi).leafPaths := by
          simp only [DT.leafPaths, List.mem_append, List.mem_map]; exact Or.inl ⟨q, hq, rfl⟩
        simpa [List.append_assoc] using h _ hmem
      have hhi : ∀ q ∈ hi.leafPaths, (f ((acc ++ [(v, true)]) ++ q.1) q.2).depth ≤ d₂ := by
        intro q hq
        have hmem : ((v, true) :: q.1, q.2) ∈ (DT.branch v lo hi).leafPaths := by
          simp only [DT.leafPaths, List.mem_append, List.mem_map]; exact Or.inr ⟨q, hq, rfl⟩
        simpa [List.append_assoc] using h _ hmem
      have hd0 := DT.depth_bindRestrict_le ρ₂ d₂ lo (acc ++ [(v, false)]) f hlo
      have hd1 := DT.depth_bindRestrict_le ρ₂ d₂ hi (acc ++ [(v, true)]) f hhi
      simp only [DT.bindRestrict, DT.depth]
      cases ρ₂ v with
      | some b =>
          cases b
          · dsimp only; omega
          · dsimp only; omega
      | none => simp only [DT.depth]; omega

/-- Evaluation soundness of `DT.bindRestrict`: if `T` is `AllLive` under `ρ₁` and at every leaf `q`
of `T`, `f q.1 q.2` computes `g` under `compRestr (setVars ρ₁ q.1) ρ₂`, then `T.bindRestrict ρ₂ [] f`
computes `g` under `compRestr ρ₁ ρ₂`! -/
theorem DT.eval_bindRestrict {n : Nat} {α β : Type} (g : (Fin n → Bool) → β)
    (ρ₁ ρ₂ : Restr n) (f : List (Fin n × Bool) → α → DT n β) :
    ∀ (T : DT n α) (acc : List (Fin n × Bool)) (x : Fin n → Bool),
      DT.AllLive (setVars ρ₁ acc) T →
      (∀ p ∈ acc, applyRestr (compRestr ρ₁ ρ₂) x p.1 = p.2) →
      (acc.map Prod.fst).Nodup →
      (∀ q ∈ T.leafPaths,
        (f (acc ++ q.1) q.2).eval x =
          g (applyRestr (compRestr (setVars ρ₁ (acc ++ q.1)) ρ₂) x)) →
      (DT.bindRestrict ρ₂ T acc f).eval x = g (applyRestr (compRestr ρ₁ ρ₂) x)
  | .leaf v, acc, x, _, hinv, hnd, hleaves => by
      have hleaf := hleaves ([], v) (by simp [DT.leafPaths])
      simp only [DT.bindRestrict, List.append_nil] at hleaf ⊢
      rw [hleaf]
      congr 1
      funext i
      by_cases hi : i ∈ acc.map Prod.fst
      · rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
        have hset := setVars_apply_of_mem_nodup ρ₁ acc hnd hp
        simp only [applyRestr, compRestr, hset, Option.getD_some]
        exact (hinv p hp).symm
      · simp only [applyRestr, compRestr, setVars_apply_of_not_mem ρ₁ acc i hi]
  | .branch v lo hi, acc, x, ⟨hv, hlo_live, hhi_live⟩, hinv, hnd, hleaves => by
      have hv_not : v ∉ acc.map Prod.fst := by
        intro hm
        rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        have hset := setVars_apply_of_mem_nodup ρ₁ acc hnd hp
        rw [hset] at hv; cases hv
      have hρ₁v : ρ₁ v = none := by rwa [setVars_apply_of_not_mem ρ₁ acc v hv_not] at hv
      have hnd_next : ∀ b : Bool, ((acc ++ [(v, b)]).map Prod.fst).Nodup := by
        intro b
        simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, ?_⟩
        intro a ha c hc heq
        rw [List.mem_singleton.mp hc] at heq
        subst heq
        exact hv_not ha
      have hset_next : ∀ b : Bool, setVars ρ₁ (acc ++ [(v, b)]) =
          Function.update (setVars ρ₁ acc) v (some b) := by
        intro b; simp [setVars_append]
      have hleaves_lo : ∀ q ∈ lo.leafPaths,
          (f ((acc ++ [(v, false)]) ++ q.1) q.2).eval x =
            g (applyRestr (compRestr (setVars ρ₁ ((acc ++ [(v, false)]) ++ q.1)) ρ₂) x) := by
        intro q hq
        have hmem : ((v, false) :: q.1, q.2) ∈ (DT.branch v lo hi).leafPaths := by
          simp only [DT.leafPaths, List.mem_append, List.mem_map]; exact Or.inl ⟨q, hq, rfl⟩
        simpa [List.append_assoc] using hleaves _ hmem
      have hleaves_hi : ∀ q ∈ hi.leafPaths,
          (f ((acc ++ [(v, true)]) ++ q.1) q.2).eval x =
            g (applyRestr (compRestr (setVars ρ₁ ((acc ++ [(v, true)]) ++ q.1)) ρ₂) x) := by
        intro q hq
        have hmem : ((v, true) :: q.1, q.2) ∈ (DT.branch v lo hi).leafPaths := by
          simp only [DT.leafPaths, List.mem_append, List.mem_map]; exact Or.inr ⟨q, hq, rfl⟩
        simpa [List.append_assoc] using hleaves _ hmem
      simp only [DT.bindRestrict]
      cases hρ₂v : ρ₂ v with
      | some b =>
          cases b with
          | false =>
              apply DT.eval_bindRestrict g ρ₁ ρ₂ f lo (acc ++ [(v, false)]) x
                (hset_next false ▸ hlo_live) _ (hnd_next false) hleaves_lo
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact hinv p hp1
              · simp only [List.mem_singleton] at hp2; subst hp2
                simp [applyRestr, compRestr, hρ₁v, hρ₂v]
          | true =>
              apply DT.eval_bindRestrict g ρ₁ ρ₂ f hi (acc ++ [(v, true)]) x
                (hset_next true ▸ hhi_live) _ (hnd_next true) hleaves_hi
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact hinv p hp1
              · simp only [List.mem_singleton] at hp2; subst hp2
                simp [applyRestr, compRestr, hρ₁v, hρ₂v]
      | none =>
          simp only [DT.eval]
          cases hxv : x v with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              apply DT.eval_bindRestrict g ρ₁ ρ₂ f lo (acc ++ [(v, false)]) x
                (hset_next false ▸ hlo_live) _ (hnd_next false) hleaves_lo
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact hinv p hp1
              · simp only [List.mem_singleton] at hp2; subst hp2
                simp [applyRestr, compRestr, hρ₁v, hρ₂v, hxv]
          | true =>
              simp only [↓reduceIte]
              apply DT.eval_bindRestrict g ρ₁ ρ₂ f hi (acc ++ [(v, true)]) x
                (hset_next true ▸ hhi_live) _ (hnd_next true) hleaves_hi
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact hinv p hp1
              · simp only [List.mem_singleton] at hp2; subst hp2
                simp [applyRestr, compRestr, hρ₁v, hρ₂v, hxv]

/-- Number of leaves of a decision tree is at most `2 ^ T.depth`. -/
theorem DT.leafPaths_length_le_pow {n : Nat} {α : Type} :
    ∀ T : DT n α, T.leafPaths.length ≤ 2 ^ T.depth
  | .leaf _ => by simp [DT.leafPaths, DT.depth]
  | .branch _ lo hi => by
      simp only [DT.leafPaths, DT.depth, List.length_append, List.length_map]
      have h0 := DT.leafPaths_length_le_pow lo
      have h1 := DT.leafPaths_length_le_pow hi
      have hm0 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hm1 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

/-- Predicate asserting that `f` collapses under restriction `ρ` to a Boolean decision tree of
depth at most `t`. -/
def HasDTDepth {n : Nat} (f : (Fin n → Bool) → Bool) (ρ : Restr n) (t : Nat) : Prop :=
  ∃ T : DT n Bool, T.depth ≤ t ∧ ∀ x : Fin n → Bool, T.eval x = f (applyRestr ρ x)

/-- Union bound over a finite list of events for `restrProb`. -/
theorem restrProb_exists_mem_le {n : Nat} {α : Type} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (l : List α) (P : α → Restr n → Prop) [∀ a, DecidablePred (P a)]
    (B : ℚ) (hB : ∀ a ∈ l, restrProb p (P a) ≤ B) :
    restrProb p (fun ρ => ∃ a ∈ l, P a ρ) ≤ (l.length : ℚ) * B := by
  induction l with
  | nil =>
      simp only [List.length_nil, Nat.cast_zero, zero_mul]
      have hz : restrProb p (fun ρ : Restr n => ∃ a ∈ ([] : List α), P a ρ) = 0 := by
        unfold restrProb
        apply Finset.sum_eq_zero; intro ρ _; simp
      exact le_of_eq hz
  | cons a rest ih =>
      have himp : ∀ ρ : Restr n, (∃ b ∈ a :: rest, P b ρ) →
          P a ρ ∨ ∃ b ∈ rest, P b ρ := by
        intro ρ ⟨b, hb, hP⟩
        rcases List.mem_cons.mp hb with rfl | hrest
        · exact Or.inl hP
        · exact Or.inr ⟨b, hrest, hP⟩
      have h1 := restrProb_mono hp0 hp1 himp
      have h2 := restrProb_union_le hp0 hp1 (P a) (fun ρ => ∃ b ∈ rest, P b ρ)
      have h3 := hB a List.mem_cons_self
      have h4 := ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Iterative Multi-Switching Collapse for `KBottomDag` (`kBottomDag_depth_d_collapse`)**:
For any `d ≥ 1`, `1 ≤ k ≤ s`, well-formed `C : KBottomDag n` with `C.gates.length ≤ 2 ^ s`,
`C.HasBottomWidth k`, and `C.depth ≤ d`, under the exact composed random restriction
`ρ ~ R_p` with `p = (1 / (192 * k)) * (1 / (192 * s)) ^ (d - 1)`:
`Pr_{ρ ~ R_p}[¬ HasDTDepth C.eval ρ t] ≤ d * (1 / 2) ^ (t / 8 ^ (d - 1))`
(using classical decidability for the existential event). -/
theorem kBottomDag_depth_d_collapse {n : Nat} :
    ∀ (d : Nat), 1 ≤ d →
      ∀ (k s t : Nat) (C : KBottomDag n),
        1 ≤ k → k ≤ s →
        C.WellFormed → C.gates.length ≤ 2 ^ s → C.HasBottomWidth k → C.depth ≤ d →
        @restrProb n ((1 / (192 * (k : ℚ))) * (1 / (192 * (s : ℚ))) ^ (d - 1))
          (fun ρ => ¬ HasDTDepth C.eval ρ t) (fun _ => Classical.propDecidable _) ≤
          (d : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ (d - 1))
  | 0, hd, _, _, _, _, _, _, _, _, _, _ => absurd hd (by omega)
  | 1, _, k, s, t, C, hk, _, hwf, _, hbw, hdep => by
      classical
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul, Nat.div_one]
      let p : ℚ := 1 / (192 * (k : ℚ))
      have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := by
        dsimp only [p]; rw [div_le_one (by positivity)]
        have : (1 : ℚ) ≤ k := by exact_mod_cast hk
        linarith
      rw [restrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _]
      rcases kBottomDag_depth_le_1_rep C hwf hbw hdep with
        ⟨b, hb⟩ | ⟨l, hl⟩ | ⟨F, hF, hev⟩ | ⟨F, hF, hev⟩
      · have hz : restrProb p (fun ρ => ¬ HasDTDepth C.eval ρ t) = 0 := by
          unfold restrProb; apply Finset.sum_eq_zero; intro ρ _
          have hhas : HasDTDepth C.eval ρ t :=
            ⟨DT.leaf b, Nat.zero_le t, fun x => (hb (applyRestr ρ x)).symm⟩
          simp [hhas]
        rw [hz]; positivity
      · cases t with
        | zero =>
            simp only [pow_zero]
            unfold restrProb
            calc
              ∑ ρ : Restr n, (if ¬ HasDTDepth C.eval ρ 0 then restrWeight p ρ else 0)
                  ≤ ∑ ρ : Restr n, restrWeight p ρ := by
                    apply Finset.sum_le_sum; intro ρ _
                    by_cases h : ¬ HasDTDepth C.eval ρ 0 <;>
                      simp [h, restrWeight_nonneg hp0 hp1 ρ]
              _ = 1 := sum_restrWeight p
        | succ t' =>
            have hz : restrProb p (fun ρ => ¬ HasDTDepth C.eval ρ (t' + 1)) = 0 := by
              unfold restrProb; apply Finset.sum_eq_zero; intro ρ _
              have hlt := litDT_spec l ρ
              have hhas : HasDTDepth C.eval ρ (t' + 1) :=
                ⟨litDT l ρ, le_trans hlt.1 (Nat.succ_le_succ (Nat.zero_le t')),
                  fun x => by rw [hlt.2 x, hl (applyRestr ρ x)]⟩
              simp [hhas]
            rw [hz]; positivity
      · have himp : ∀ ρ : Restr n, ¬ HasDTDepth C.eval ρ t → t + 1 ≤ (canonDT F ρ).depth := by
          intro ρ hnot
          by_contra hle
          apply hnot
          refine ⟨canonDT F ρ, by omega, fun x => by rw [canonDT_eval, hev]⟩
        have h1 := restrProb_mono hp0 hp1 himp
        have h2 := hastad14_single_switching_exp_bound hk hF (Nat.succ_pos t)
        have hpow : (1 / 2 : ℚ) ^ (t + 1) ≤ (1 / 2 : ℚ) ^ t :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t)
        exact le_trans h1 (le_trans h2 hpow)
      · have himp : ∀ ρ : Restr n, ¬ HasDTDepth C.eval ρ t → t + 1 ≤ (canonDT F ρ).depth := by
          intro ρ hnot
          by_contra hle
          apply hnot
          refine ⟨(canonDT F ρ).map (! ·), by rw [DT.depth_map]; omega,
            fun x => by rw [DT.eval_map, canonDT_eval, hev]⟩
        have h1 := restrProb_mono hp0 hp1 himp
        have h2 := hastad14_single_switching_exp_bound hk hF (Nat.succ_pos t)
        have hpow : (1 / 2 : ℚ) ^ (t + 1) ≤ (1 / 2 : ℚ) ^ t :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t)
        exact le_trans h1 (le_trans h2 hpow)
  | d + 2, _, k, s, t, C, hk, hks, hwf, hM, hbw, hdep => by
      classical
      let d' := d + 1
      let p₁ : ℚ := 1 / (192 * (k : ℚ))
      let p₂ : ℚ := (1 / (192 * (s : ℚ))) ^ d'
      have hs : 1 ≤ s := le_trans hk hks
      have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℚ) < s := Nat.cast_pos.mpr (by omega)
      have hp₁0 : 0 ≤ p₁ := by positivity
      have hp₁1 : p₁ ≤ 1 := by
        dsimp only [p₁]; rw [div_le_one (by positivity)]
        have : (1 : ℚ) ≤ k := by exact_mod_cast hk
        linarith
      have hp₂0 : 0 ≤ p₂ := by positivity
      have hp₂1 : p₂ ≤ 1 := by
        dsimp only [p₂]
        apply pow_le_one₀ (by positivity)
        rw [div_le_one (by positivity)]
        have : (1 : ℚ) ≤ s := by exact_mod_cast hs
        linarith
      let t_next : Nat := t / 2
      let R : Nat := 8 ^ d
      let lim : Nat := t_next / (2 * R)
      let b₁ : Nat := lim / (s + k) + 1
      let D₁ : Nat := (b₁ - 1) * (s + k)
      have hD₁_le_lim : D₁ ≤ lim := by
        dsimp only [D₁, b₁]
        rw [Nat.add_sub_cancel]
        exact Nat.div_mul_le_self lim (s + k)
      have hD₁_add : D₁ + t_next ≤ t := by
        have hR1 : 1 ≤ R := Nat.one_le_pow d 8 (by omega)
        have hlim_le : lim ≤ t_next / 2 := Nat.div_le_div_left (by omega) (by omega)
        dsimp only [t_next] at hlim_le ⊢
        omega
      have hlim_le_b : lim / 2 ≤ b₁ * (s + 1) := by
        have hsk_pos : 0 < s + k := by omega
        have hlt : lim < b₁ * (s + k) := by
          dsimp only [b₁]
          have := Nat.lt_div_mul_add (a := lim) hsk_pos
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hle2 : s + k ≤ 2 * (s + 1) := by omega
        have hlt2 : lim < 2 * (b₁ * (s + 1)) := by
          have := Nat.mul_le_mul_left b₁ hle2
          have hcomm : b₁ * (2 * (s + 1)) = 2 * (b₁ * (s + 1)) := by ring
          omega
        omega
      have hlim2_eq : lim / 2 = t / 8 ^ d' := by
        dsimp only [lim, t_next, R, d']
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        congr 1
        rw [Nat.pow_succ]
        ring
      have hℱ_spec := bottomDNFFamily_spec hbw
      let ℱ := bottomDNFFamily C
      have hℱ_len : ℱ.length ≤ 2 ^ s := le_trans hℱ_spec.1 hM
      -- Express target probability via `compRestr_weight_eq`
      have hrew_prob :
          restrProb (p₁ * p₂) (fun ρ => ¬ HasDTDepth C.eval ρ t) =
          ∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ *
            restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t) := by
        unfold restrProb
        have h1 :
            (∑ ρ : Restr n, if ¬ HasDTDepth C.eval ρ t then restrWeight (p₁ * p₂) ρ else 0) =
            ∑ ρ : Restr n, restrWeight (p₁ * p₂) ρ *
              (if ¬ HasDTDepth C.eval ρ t then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> ring
        rw [h1, ← compRestr_weight_eq p₁ p₂]
        apply Finset.sum_congr rfl; intro ρ₁ _
        congr 1
        apply Finset.sum_congr rfl; intro ρ₂ _
        by_cases h : ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t <;> simp [h]
      have hgood_bound : ∀ ρ₁ : Restr n, (canonCommonPDT ℱ s ρ₁).depth ≤ D₁ →
          restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t) ≤
            (d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
        intro ρ₁ hT₁_dep
        let T₁ := canonCommonPDT ℱ s ρ₁
        let leaves := T₁.leafPaths
        have hleaf_len : leaves.length ≤ 2 ^ D₁ :=
          le_trans (DT.leafPaths_length_le_pow T₁) (Nat.pow_le_pow_right (by omega) hT₁_dep)
        let P_leaf : (List (Fin n × Bool) × Unit) → Restr n → Prop := fun q ρ₂ =>
          ¬ HasDTDepth (collapseKBottomDag C (setVars ρ₁ q.1)).eval ρ₂ t_next
        have himp : ∀ ρ₂ : Restr n, ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t →
            ∃ q ∈ leaves, P_leaf q ρ₂ := by
          intro ρ₂ hnot
          by_contra hall
          push Not at hall
          apply hnot
          have hpick : ∀ q : List (Fin n × Bool) × Unit,
              ∃ T₂ : DT n Bool, q ∈ leaves →
                T₂.depth ≤ t_next ∧
                ∀ x, T₂.eval x =
                  (collapseKBottomDag C (setVars ρ₁ q.1)).eval (applyRestr ρ₂ x) := by
            intro q
            by_cases hq : q ∈ leaves
            · have hhas : HasDTDepth (collapseKBottomDag C (setVars ρ₁ q.1)).eval ρ₂ t_next := by
                have := hall q hq; dsimp only [P_leaf] at this; push Not at this; exact this
              rcases hhas with ⟨T₂, hT₂d, hT₂e⟩
              exact ⟨T₂, fun _ => ⟨hT₂d, hT₂e⟩⟩
            · exact ⟨DT.leaf false, fun h => absurd h hq⟩
          let fDT : List (Fin n × Bool) → Unit → DT n Bool := fun acc u =>
            Classical.choose (hpick (acc, u))
          let T_all := DT.bindRestrict ρ₂ T₁ [] fDT
          refine ⟨T_all, ?_, ?_⟩
          · have hd_le := DT.depth_bindRestrict_le ρ₂ t_next T₁ [] fDT (fun q hq => by
              simp only [List.nil_append]
              exact (Classical.choose_spec (hpick q) hq).1)
            dsimp only [T_all, T₁] at hd_le ⊢
            omega
          · intro x
            apply DT.eval_bindRestrict C.eval ρ₁ ρ₂ fDT T₁ [] x
              (by simpa using canonCommonPDT_allLive hℱ_spec.2 s ρ₁)
              (fun _ hp => by cases hp) List.nodup_nil
            intro q hq
            simp only [List.nil_append]
            have hspec_q := Classical.choose_spec (hpick q) hq
            have hcol := collapseKBottomDag_spec hs C (setVars ρ₁ q.1) hwf
              (canonCommonPDT_leaf_sound hℱ_spec.2 s ρ₁ q hq)
            rw [hspec_q.2 x, hcol.2.2.2.1 (applyRestr ρ₂ x), applyRestr_compRestr]
        have hmono := restrProb_mono hp₂0 hp₂1 himp
        have hunion := restrProb_exists_mem_le hp₂0 hp₂1 leaves P_leaf
          ((d' : ℚ) * (1 / 2 : ℚ) ^ (t_next / R)) (fun q hq => by
            have hcol := collapseKBottomDag_spec hs C (setVars ρ₁ q.1) hwf
              (canonCommonPDT_leaf_sound hℱ_spec.2 s ρ₁ q hq)
            have hih := kBottomDag_depth_d_collapse d' (Nat.succ_pos d) s s t_next
              (collapseKBottomDag C (setVars ρ₁ q.1)) hs (le_refl s)
              hcol.2.1 (hcol.1 ▸ hM) hcol.2.2.1 (hcol.2.2.2.2 d' (Nat.succ_pos d) hdep)
            have hp₂_eq : (1 / (192 * (s : ℚ))) * (1 / (192 * (s : ℚ))) ^ (d' - 1) = p₂ := by
              dsimp only [p₂, d']; rw [Nat.add_sub_cancel, pow_succ']
            rw [hp₂_eq, show d' - 1 = d by rfl] at hih
            rw [restrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _] at hih
            exact hih)
        have h2pow : (leaves.length : ℚ) * ((d' : ℚ) * (1 / 2 : ℚ) ^ (t_next / R)) ≤
            (d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
          have hll_q : (leaves.length : ℚ) ≤ (2 : ℚ) ^ D₁ := by exact_mod_cast hleaf_len
          have hle_exp : D₁ + t / 8 ^ d' ≤ t_next / R := by
            have h2lim : 2 * lim ≤ t_next / R := by
              have hdiv2 : lim = (t_next / R) / 2 := by
                dsimp only [lim]
                rw [Nat.mul_comm 2 R, ← Nat.div_div_eq_div_mul]
              rw [hdiv2]
              exact Nat.mul_div_le (t_next / R) 2
            have hhalf : lim / 2 ≤ lim := Nat.div_le_self lim 2
            omega
          have hpow_le : (1 / 2 : ℚ) ^ (t_next / R) ≤ (1 / 2 : ℚ) ^ (D₁ + t / 8 ^ d') :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
          have hcancel : (2 : ℚ) ^ D₁ * (1 / 2 : ℚ) ^ (D₁ + t / 8 ^ d') =
              (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
            rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
          have hnn_d : (0 : ℚ) ≤ d' := Nat.cast_nonneg _
          have hnn_p : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (t_next / R) := pow_nonneg (by norm_num) _
          calc
            (leaves.length : ℚ) * ((d' : ℚ) * (1 / 2 : ℚ) ^ (t_next / R))
                ≤ (2 : ℚ) ^ D₁ * ((d' : ℚ) * (1 / 2 : ℚ) ^ (t_next / R)) := by
                  exact mul_le_mul_of_nonneg_right hll_q (mul_nonneg hnn_d hnn_p)
            _ = (d' : ℚ) * ((2 : ℚ) ^ D₁ * (1 / 2 : ℚ) ^ (t_next / R)) := by ring
            _ ≤ (d' : ℚ) * ((2 : ℚ) ^ D₁ * (1 / 2 : ℚ) ^ (D₁ + t / 8 ^ d')) := by
                  apply mul_le_mul_of_nonneg_left _ hnn_d
                  exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = (d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') := by rw [hcancel]
        exact le_trans hmono (le_trans hunion h2pow)
      -- Split outer sum over `ρ₁` into bad (`D₁ < (canonCommonPDT ℱ s ρ₁).depth`) and good
      have hbad_prob : restrProb p₁ (fun ρ₁ => D₁ < (canonCommonPDT ℱ s ρ₁).depth) ≤
          (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
        have hmsl := hastad14_multi_switching_exp_bound hk hℱ_spec.2 (b := b₁)
          (Nat.succ_pos _) hℱ_len
        have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
          (hlim2_eq ▸ hlim_le_b)
        exact le_trans hmsl hpow
      have houter :
          ∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ *
            restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t) ≤
          restrProb p₁ (fun ρ₁ => D₁ < (canonCommonPDT ℱ s ρ₁).depth) +
            (d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
        have hterm_le : ∀ ρ₁ : Restr n,
            restrWeight p₁ ρ₁ *
              restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t) ≤
            (if D₁ < (canonCommonPDT ℱ s ρ₁).depth then restrWeight p₁ ρ₁ else 0) +
              restrWeight p₁ ρ₁ * ((d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d')) := by
          intro ρ₁
          have hw := restrWeight_nonneg hp₁0 hp₁1 ρ₁
          by_cases hbad : D₁ < (canonCommonPDT ℱ s ρ₁).depth
          · simp only [hbad, ↓reduceIte]
            have hle1 : restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t) ≤ 1 := by
              unfold restrProb
              calc
                ∑ ρ₂ : Restr n,
                    (if ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t then restrWeight p₂ ρ₂ else 0)
                    ≤ ∑ ρ₂ : Restr n, restrWeight p₂ ρ₂ := by
                      apply Finset.sum_le_sum; intro ρ₂ _
                      by_cases h : ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t <;>
                        simp [h, restrWeight_nonneg hp₂0 hp₂1 ρ₂]
                _ = 1 := sum_restrWeight p₂
            have h1 : restrWeight p₁ ρ₁ *
                restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t) ≤
                restrWeight p₁ ρ₁ := by nlinarith
            have h2 : 0 ≤ restrWeight p₁ ρ₁ * ((d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d')) := by
              positivity
            linarith
          · simp only [hbad, ↓reduceIte, zero_add]
            have hle_D₁ : (canonCommonPDT ℱ s ρ₁).depth ≤ D₁ := by omega
            exact mul_le_mul_of_nonneg_left (hgood_bound ρ₁ hle_D₁) hw
        calc
          ∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ *
              restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) t)
              ≤ ∑ ρ₁ : Restr n,
                  ((if D₁ < (canonCommonPDT ℱ s ρ₁).depth then restrWeight p₁ ρ₁ else 0) +
                    restrWeight p₁ ρ₁ * ((d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d'))) :=
                Finset.sum_le_sum (fun ρ₁ _ => hterm_le ρ₁)
          _ = restrProb p₁ (fun ρ₁ => D₁ < (canonCommonPDT ℱ s ρ₁).depth) +
                (∑ ρ₁ : Restr n, restrWeight p₁ ρ₁) *
                  ((d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d')) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
          _ = restrProb p₁ (fun ρ₁ => D₁ < (canonCommonPDT ℱ s ρ₁).depth) +
                (d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
                rw [sum_restrWeight, one_mul]
      have hcomb : (1 / 2 : ℚ) ^ (t / 8 ^ d') + (d' : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') =
          ((d + 2 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ d') := by
        dsimp only [d']; push_cast; ring
      have hp_eq : (1 / (192 * (k : ℚ))) * (1 / (192 * (s : ℚ))) ^ (d + 2 - 1) = p₁ * p₂ := rfl
      rw [hp_eq, show d + 2 - 1 = d' by rfl]
      rw [restrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _]
      rw [hrew_prob]
      linarith

/-- **Håstad (2014) Depth-`d` `AC⁰` Iterative Multi-Switching Collapse (`hastad14_depth_d_collapse`)**:
For any well-formed depth-`d` (`d ≥ 2`) `AC⁰` DAG circuit `C : AC0Dag n` of size `S` (`C.size ≤ S`),
letting `s := Nat.log 2 S + 1` (so `S ≤ 2 ^ s`) and `q := 192 * (192 * s) ^ (d - 1)`, under the
exact composed random restriction `ρ ~ R_{1/q}`:
`Pr_{ρ ~ R_{1/q}}[¬ HasDTDepth C.eval ρ t] ≤ d * (1 / 2) ^ (t / 8 ^ (d - 1))`. -/
theorem hastad14_depth_d_collapse {n d S t : Nat} (hd : 2 ≤ d) (C : AC0Dag n)
    (hwf : C.WellFormed) (hS : C.size ≤ S) (hdep : C.depth ≤ d) :
    let s := Nat.log 2 S + 1
    let p : ℚ := 1 / (192 * (192 * (s : ℚ)) ^ (d - 1))
    @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ t) (fun _ => Classical.propDecidable _) ≤
      (d : ℚ) * (1 / 2 : ℚ) ^ (t / 8 ^ (d - 1)) := by
  classical
  intro s p
  have hspec := ac0DagToKBottom_spec C hwf
  have hs : 1 ≤ s := Nat.succ_pos _
  have hS_pow : S ≤ 2 ^ s := by
    by_cases hS0 : S = 0
    · subst hS0; exact Nat.zero_le _
    · exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) S)
  have hM : (ac0DagToKBottom C).gates.length ≤ 2 ^ s := by
    rw [hspec.1]; exact le_trans hS hS_pow
  have hcol := kBottomDag_depth_d_collapse d (by omega) 1 s t (ac0DagToKBottom C)
    (le_refl 1) hs hspec.2.1 hM hspec.2.2.1 (le_trans hspec.2.2.2 hdep)
  have hp_eq : (1 / (192 * ((1 : Nat) : ℚ))) * (1 / (192 * (s : ℚ))) ^ (d - 1) = p := by
    dsimp only [p]
    rw [Nat.cast_one, mul_one, one_div_pow, one_div_mul_one_div]
  have hev_eq : (ac0DagToKBottom C).eval = C.eval := by
    funext x; exact ac0DagToKBottom_eval C x
  rw [hp_eq, hev_eq] at hcol
  exact hcol

end PNP.Hastad14CircuitCollapseCore


