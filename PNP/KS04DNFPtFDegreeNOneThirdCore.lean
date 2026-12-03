/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS04ChebyshevAndDecisionListPTFCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Klivans–Servedio: Every `s`-Term DNF Has a PTF of Degree `O(n^{1/3} log s)`

This module proves the main structural theorem of Adam R. Klivans and Rocco A. Servedio,
*"Learning DNF in time `2^{Õ(n^{1/3})}`"*, *Journal of Computer and System Sciences*
**68**(2):303–318, 2004 (`doi:10.1016/j.jcss.2003.07.007`): every DNF with `s` terms over `n`
Boolean variables is sign-represented by a real polynomial of degree `O(n^{1/3} log s)`.

## Proof outline

The paper splits the terms of `f` into *long* terms (width `> t`) and *short* terms (width
`≤ t`). While long terms remain, some literal occurs in at least a `(t + 1)/(2n)` fraction of
them (an averaging argument over the `2n` literals, `exists_frequent_literal`). Branching on the
variable `v` of that literal gives two restrictions:

* on the branch that falsifies the literal, all long terms containing it disappear, so the
  number of long terms drops by a factor `1 - (t + 1)/(2n)`;
* on the other branch the number of long terms does not grow and `v` disappears.

This is the rank argument of the paper (a decision tree of rank `O((n/t) log s)` whose leaves are
width-`≤ t` DNFs). Instead of converting the tree to a decision list, we build the PTF directly
along the recursion (`ptf_of_long_budget`) using the dominance lemma `ptf_ite` of the companion
module: the branch whose long-term budget drops costs one extra degree, the other branch costs
none. At the leaves, the Chebyshev bound gives degree `O(√t log s)`. With `t = a²` where
`a³ ≥ n`, the recursion contributes `2a(⌊log₂ s⌋ + 1)` and the leaves contribute
`2(⌊log₂ s⌋ + 1)(2a + 1)`, for a total of at most `8a(⌊log₂ s⌋ + 1)`
(`ks04_dnf_ptf_degree_cube_root`).

## Main results

* `ks04_dnf_ptf_degree_cube_root`: for every `a ≥ 1` with `n ≤ a³`, every DNF with at most `s`
  terms has a PTF of degree at most `8a(⌊log₂ s⌋ + 1)`.
* `ks04_dnf_ptf_degree_one_third`: the same bound in real form,
  `deg ≤ 8 (n^{1/3} + 1)(log₂ s + 1)`.
* `ks04_polysize_dnf_ptf_degree`: for `s ≤ n^c`, degree at most `8a(c(⌊log₂ n⌋ + 1) + 1)`,
  i.e. `O(n^{1/3} log n)`.
* `ks04_dnf_ptf_degree_regimes`: the minimum of the `n^{1/3}`, Chebyshev `√w log s`, and trivial
  width-`w` bounds.
-/

set_option autoImplicit false

namespace PNP.KS04DNFPtFDegreeNOneThirdCore

open scoped BigOperators
open PNP.SherstovApproxDegreeDualCore
open PNP.KS04ChebyshevAndDecisionListPTFCore

/-! ## Section 1: Restrictions of Terms and DNFs -/

/-- Restrict a term by setting `x v := c`: the result is `none` when the term is falsified
(it requires `x v = !c`), and otherwise the term with the constraint on `v` removed. -/
def termRestrict {n : ℕ} (T : Term n) (v : Fin n) (c : Bool) : Option (Term n) :=
  if T v = some (!c) then none else some (Function.update T v none)

/-- Restrict a DNF by setting `x v := c`: restrict every term and drop the falsified ones. -/
def dnfRestrict {n : ℕ} (f : DNF n) (v : Fin n) (c : Bool) : DNF n :=
  f.filterMap fun T => termRestrict T v c

/-- A falsified restriction means the term is false whenever `x v = c`. -/
theorem termRestrict_eq_none {n : ℕ} {T : Term n} {v : Fin n} {c : Bool}
    (h : termRestrict T v c = none) (x : Fin n → Bool) :
    T.eval (Function.update x v c) = false := by
  unfold termRestrict at h
  split_ifs at h with hv
  have : ¬ ∀ i : Fin n, ∀ b : Bool, T i = some b → Function.update x v c i = b := by
    intro hall
    have := hall v (!c) hv
    simp at this
  simpa [Term.eval] using this

/-- A surviving restriction evaluates like the original term at `x[v := c]`. -/
theorem termRestrict_eq_some {n : ℕ} {T T' : Term n} {v : Fin n} {c : Bool}
    (h : termRestrict T v c = some T') (x : Fin n → Bool) :
    T'.eval x = T.eval (Function.update x v c) := by
  unfold termRestrict at h
  split_ifs at h with hv
  cases h
  apply Bool.eq_iff_iff.mpr
  simp only [Term.eval, decide_eq_true_eq]
  constructor
  · intro hall i b hib
    by_cases hi : i = v
    · subst hi
      have hb : b = c := by
        cases b <;> cases c <;> simp_all
      simp [hb]
    · rw [Function.update_of_ne hi]
      exact hall i b (by rw [Function.update_of_ne hi]; exact hib)
  · intro hall i b hib
    by_cases hi : i = v
    · subst hi
      simp at hib
    · rw [Function.update_of_ne hi] at hib
      have := hall i b hib
      rwa [Function.update_of_ne hi] at this

/-- **Restriction semantics.** `(f|_{v := c})(x) = f(x[v := c])`. -/
theorem dnfRestrict_eval {n : ℕ} (f : DNF n) (v : Fin n) (c : Bool) (x : Fin n → Bool) :
    (dnfRestrict f v c).eval x = f.eval (Function.update x v c) := by
  induction f with
  | nil => rfl
  | cons T f ih =>
    unfold dnfRestrict at ih ⊢
    rw [List.filterMap_cons]
    cases hT : termRestrict T v c with
    | none =>
      simp only [DNF.eval, List.any_cons] at ih ⊢
      rw [ih, termRestrict_eq_none hT x, Bool.false_or]
    | some T' =>
      simp only [DNF.eval, List.any_cons] at ih ⊢
      rw [ih, termRestrict_eq_some hT x]

/-- Restriction does not increase the number of terms. -/
theorem dnfRestrict_length_le {n : ℕ} (f : DNF n) (v : Fin n) (c : Bool) :
    (dnfRestrict f v c).length ≤ f.length :=
  List.length_filterMap_le _ _

/-- Removing a constraint does not increase the width. -/
theorem width_update_none_le {n : ℕ} (T : Term n) (v : Fin n) :
    Term.width (Function.update T v none) ≤ T.width := by
  unfold Term.width Term.support
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_cases h : i = v
  · subst h
    simp at hi
  · rwa [Function.update_of_ne h] at hi

/-- The set of variables mentioned by some term of `f`. -/
def dnfVars {n : ℕ} (f : DNF n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ T ∈ f, (T i).isSome

/-- Restricting `v` removes `v` from the variable set and adds nothing. -/
theorem dnfVars_restrict_subset {n : ℕ} (f : DNF n) (v : Fin n) (c : Bool) :
    dnfVars (dnfRestrict f v c) ⊆ (dnfVars f).erase v := by
  intro i hi
  simp only [dnfVars, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨T', hT', hsome⟩ := hi
  obtain ⟨T, hT, hTT'⟩ := List.mem_filterMap.1 hT'
  unfold termRestrict at hTT'
  split_ifs at hTT' with hv
  cases hTT'
  by_cases h : i = v
  · subst h
    simp at hsome
  · rw [Function.update_of_ne h] at hsome
    simp only [Finset.mem_erase, dnfVars, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, T, hT, hsome⟩

/-! ## Section 2: Long Terms and the Averaging Argument -/

/-- The number of terms of `f` of width greater than `t`. -/
def longCount {n : ℕ} (t : ℕ) (f : DNF n) : ℕ :=
  f.countP fun T => decide (t < T.width)

/-- The number of long terms of `f` containing the literal "`x v = b`". -/
def hitCount {n : ℕ} (t : ℕ) (v : Fin n) (b : Bool) (f : DNF n) : ℕ :=
  f.countP fun T => decide (t < T.width ∧ T v = some b)

/-- Restricting `v := c` kills every long term containing the literal "`x v = !c`" and does not
create new long terms. -/
theorem longCount_restrict_add_hitCount {n : ℕ} (t : ℕ) (f : DNF n) (v : Fin n) (c : Bool) :
    longCount t (dnfRestrict f v c) + hitCount t v (!c) f ≤ longCount t f := by
  induction f with
  | nil => simp [longCount, hitCount, dnfRestrict]
  | cons T f ih =>
    unfold longCount hitCount dnfRestrict at ih ⊢
    rw [List.filterMap_cons]
    by_cases hv : T v = some (!c)
    · have hr : termRestrict T v c = none := by simp [termRestrict, hv]
      rw [hr]
      simp only [List.countP_cons, hv, and_true, decide_eq_true_eq]
      split_ifs <;> omega
    · have hr : termRestrict T v c = some (Function.update T v none) := by
        simp [termRestrict, hv]
      rw [hr]
      simp only [List.countP_cons, hv, and_false, decide_eq_true_eq, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hw := width_update_none_le T v
      split_ifs with h1 h2 <;> omega

/-- Restriction does not increase the number of long terms. -/
theorem longCount_restrict_le {n : ℕ} (t : ℕ) (f : DNF n) (v : Fin n) (c : Bool) :
    longCount t (dnfRestrict f v c) ≤ longCount t f :=
  (Nat.le_add_right _ _).trans (longCount_restrict_add_hitCount t f v c)

/-- Summing the literal indicators of a term over all `2n` literals gives its width. -/
theorem sum_literals_eq_width {n : ℕ} (T : Term n) :
    ∑ p : Fin n × Bool, (if T p.1 = some p.2 then 1 else 0) = T.width := by
  rw [Fintype.sum_prod_type]
  have h : ∀ i : Fin n, (∑ b : Bool, (if T i = some b then 1 else 0)) =
      if (T i).isSome then 1 else 0 := by
    intro i
    rcases hT : T i with _ | b
    · simp
    · cases b <;> simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_boole]
  simp [Term.width, Term.support]

/-- **Literal counting.** The total number of (long term, literal) incidences is at least
`(t + 1)` times the number of long terms. -/
theorem long_mul_le_sum_hit {n : ℕ} (t : ℕ) (f : DNF n) :
    (t + 1) * longCount t f ≤ ∑ p : Fin n × Bool, hitCount t p.1 p.2 f := by
  induction f with
  | nil => simp [longCount, hitCount]
  | cons T f ih =>
    unfold longCount hitCount at ih ⊢
    simp only [List.countP_cons, decide_eq_true_eq]
    rw [Finset.sum_add_distrib]
    by_cases hT : t < T.width
    · have hs : ∑ p : Fin n × Bool, (if t < T.width ∧ T p.1 = some p.2 then 1 else 0) =
          ∑ p : Fin n × Bool, (if T p.1 = some p.2 then 1 else 0) :=
        Finset.sum_congr rfl fun p _ => by simp only [hT, true_and]
      rw [hs, sum_literals_eq_width T]
      simp only [hT, ↓reduceIte]
      nlinarith
    · have hs : ∑ p : Fin n × Bool, (if t < T.width ∧ T p.1 = some p.2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [hT]
      rw [hs]
      simp only [hT, ↓reduceIte]
      omega

/-- **Averaging (`exists_frequent_literal`).** If `n ≥ 1`, some literal occurs in at least a
`(t + 1)/(2n)` fraction of the long terms: `(t + 1) · L ≤ 2n · hit(v, b)`. -/
theorem exists_frequent_literal {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (f : DNF n) :
    ∃ v : Fin n, ∃ b : Bool, (t + 1) * longCount t f ≤ 2 * n * hitCount t v b f := by
  have hne : (Finset.univ : Finset (Fin n × Bool)).Nonempty :=
    ⟨(⟨0, hn⟩, true), Finset.mem_univ _⟩
  have hsum := long_mul_le_sum_hit t f
  have hle : ∑ _p : Fin n × Bool, (t + 1) * longCount t f ≤
      ∑ p : Fin n × Bool, 2 * n * hitCount t p.1 p.2 f := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, ← Finset.mul_sum]
    calc n * 2 * ((t + 1) * longCount t f) = 2 * n * ((t + 1) * longCount t f) := by ring
      _ ≤ 2 * n * ∑ p : Fin n × Bool, hitCount t p.1 p.2 f := Nat.mul_le_mul_left _ hsum
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨p.1, p.2, hp⟩

/-! ## Section 3: The Rank Recursion -/

/-- The selector `x ↦ [x v ≠ b]` has degree one. -/
theorem bit_ne_mem {n : ℕ} (v : Fin n) (b : Bool) :
    (fun x : Fin n → Bool => bit (x v != b)) ∈ polySubmodule n 1 := by
  cases b
  · have heq : (fun x : Fin n → Bool => bit (x v != false)) = fun x => bit (x v) := by
      funext x; cases x v <;> rfl
    rw [heq]; exact var_mem v
  · have heq : (fun x : Fin n → Bool => bit (x v != true)) = fun x => 1 - bit (x v) := by
      funext x; cases x v <;> simp [bit]
    rw [heq]; exact sub_mem' (const_mem n 1 1) (var_mem v)

/-- Branching identity: `f(x) = if x v ≠ b then f|_{v := !b}(x) else f|_{v := b}(x)`. -/
theorem dnf_eval_branch {n : ℕ} (f : DNF n) (v : Fin n) (b : Bool) (x : Fin n → Bool) :
    (if (x v != b) then (dnfRestrict f v (!b)).eval x else (dnfRestrict f v b).eval x) =
      f.eval x := by
  rw [dnfRestrict_eval, dnfRestrict_eval]
  have h1 : Function.update x v (x v) = x := Function.update_eq_self v x
  cases b <;> cases hx : x v <;> simp only [hx] at h1 <;> simp [h1]

/-- **The rank recursion (`ptf_of_long_budget`).** Suppose every DNF with at most `s` terms of
width at most `t` has a PTF of degree `D`. Let `q = (t + 1)/(2n)`. Then every DNF `f` with at
most `s` terms whose number `L` of long terms satisfies `L (1 - q)^K < 1` has a PTF of degree
at most `K + D`. The proof is by induction on `K` and, for fixed `K`, on the number of variables
of `f`: branching on a frequent literal (`exists_frequent_literal`) sends one branch to budget
`K - 1` and the other branch to fewer variables, and `ptf_ite` combines the two PTFs. -/
theorem ptf_of_long_budget {n t s D : ℕ}
    (hD : ∀ g : DNF n, g.length ≤ s → g.WidthLe t → IsPTF g.eval D) (K : ℕ) :
    ∀ f : DNF n, f.length ≤ s →
      (longCount t f : ℝ) * (1 - ((t : ℝ) + 1) / (2 * n)) ^ K < 1 → IsPTF f.eval (K + D) := by
  -- The short case, shared by every step.
  have hshort : ∀ (K : ℕ) (f : DNF n), f.length ≤ s → longCount t f = 0 →
      IsPTF f.eval (K + D) := by
    intro K f hs hL
    refine (hD f hs fun T hT => ?_).mono (Nat.le_add_left D K)
    by_contra hlt
    push Not at hlt
    have : 0 < longCount t f := List.countP_pos_iff.2 ⟨T, hT, by simpa using hlt⟩
    omega
  induction K with
  | zero =>
    intro f hs hb
    simp only [pow_zero, mul_one] at hb
    have : longCount t f = 0 := by exact_mod_cast (Nat.lt_one_iff.1 (by exact_mod_cast hb))
    exact hshort 0 f hs this
  | succ K ih =>
    suffices H : ∀ m : ℕ, ∀ f : DNF n, (dnfVars f).card = m → f.length ≤ s →
        (longCount t f : ℝ) * (1 - ((t : ℝ) + 1) / (2 * n)) ^ (K + 1) < 1 →
          IsPTF f.eval (K + 1 + D) from fun f => H _ f rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro f hm hs hb
    by_cases hL0 : longCount t f = 0
    · exact hshort (K + 1) f hs hL0
    -- A long term exists, so `n ≥ t + 1`.
    obtain ⟨T, hT, hTlong⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hL0)
    have hTlong' : t < T.width := by simpa using hTlong
    have hnt : t + 1 ≤ n := hTlong'.trans_le T.width_le
    have hn1 : 1 ≤ n := by omega
    obtain ⟨v, b, hvb⟩ := exists_frequent_literal hn1 t f
    set q : ℝ := ((t : ℝ) + 1) / (2 * n) with hq
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hq_le : q ≤ 1 / 2 := by
      rw [hq, div_le_iff₀ (by positivity)]
      have : ((t : ℝ) + 1) ≤ n := by exact_mod_cast hnt
      linarith
    have h1q : 0 ≤ 1 - q := by linarith
    -- The falsifying branch: the long-term count shrinks by the factor `1 - q`.
    set f₀ := dnfRestrict f v (!b) with hf₀
    have hL₀ : (longCount t f₀ : ℝ) ≤ (longCount t f : ℝ) * (1 - q) := by
      have h1 := longCount_restrict_add_hitCount t f v (!b)
      rw [Bool.not_not] at h1
      have h1' : (longCount t f₀ : ℝ) + hitCount t v b f ≤ longCount t f := by
        exact_mod_cast h1
      have h2 : ((t : ℝ) + 1) * longCount t f ≤ 2 * n * hitCount t v b f := by
        exact_mod_cast hvb
      have h3 : q * longCount t f ≤ hitCount t v b f := by
        rw [hq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      nlinarith
    have hP₀ : IsPTF f₀.eval (K + D) := by
      refine ih f₀ ((dnfRestrict_length_le f v _).trans hs) ?_
      calc (longCount t f₀ : ℝ) * (1 - q) ^ K ≤ (longCount t f : ℝ) * (1 - q) * (1 - q) ^ K :=
            mul_le_mul_of_nonneg_right hL₀ (pow_nonneg h1q K)
        _ = (longCount t f : ℝ) * (1 - q) ^ (K + 1) := by ring
        _ < 1 := hb
    -- The satisfying branch: no more long terms, and one fewer variable.
    set f₁ := dnfRestrict f v b with hf₁
    have hvmem : v ∈ dnfVars f := by
      have hpos : 0 < hitCount t v b f := by
        have : 0 < (t + 1) * longCount t f := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hL0)
        have := this.trans_le hvb
        exact Nat.pos_of_mul_pos_left this
      obtain ⟨T', hT', hT'v⟩ := List.countP_pos_iff.1 hpos
      simp only [decide_eq_true_eq] at hT'v
      simp only [dnfVars, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨T', hT', by rw [hT'v.2]; rfl⟩
    have hcard : (dnfVars f₁).card < m := by
      rw [← hm]
      calc (dnfVars f₁).card ≤ ((dnfVars f).erase v).card :=
            Finset.card_le_card (dnfVars_restrict_subset f v b)
        _ < (dnfVars f).card := Finset.card_erase_lt_of_mem hvmem
    have hP₁ : IsPTF f₁.eval (K + 1 + D) := by
      refine ihm _ hcard f₁ rfl ((dnfRestrict_length_le f v _).trans hs) ?_
      have hle : (longCount t f₁ : ℝ) ≤ longCount t f := by
        exact_mod_cast longCount_restrict_le t f v b
      calc (longCount t f₁ : ℝ) * (1 - q) ^ (K + 1) ≤ (longCount t f : ℝ) * (1 - q) ^ (K + 1) :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg h1q _)
        _ < 1 := hb
    -- Combine the two branches.
    have hcomb := ptf_ite (bit_ne_mem v b) hP₀ hP₁
    have hdeg : max (1 + (K + D)) (K + 1 + D) = K + 1 + D := by omega
    rw [hdeg] at hcomb
    exact hcomb.congr fun x => dnf_eval_branch f v b x

/-! ## Section 4: The `O(n^{1/3} log s)` Degree Theorem -/

/-- `exp(-1) ≤ 1/2`. -/
theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp 1
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num
  linarith

/-- `(1 - q)^K ≤ (1/2)^ℓ` whenever `q ≤ 1` and `ℓ ≤ q K`. -/
theorem one_sub_pow_le_half_pow {q : ℝ} (hq1 : q ≤ 1) {K ℓ : ℕ}
    (hK : (ℓ : ℝ) ≤ q * K) : (1 - q) ^ K ≤ (1 / 2 : ℝ) ^ ℓ := by
  have h1 : (1 - q) ^ K ≤ Real.exp (-q) ^ K := by
    refine pow_le_pow_left₀ (by linarith) ?_ K
    linarith [Real.add_one_le_exp (-q)]
  have h2 : Real.exp (-q) ^ K = Real.exp (-(q * K)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have h3 : Real.exp (-(q * K)) ≤ Real.exp (-(ℓ : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(ℓ : ℝ)) = Real.exp (-1) ^ ℓ := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have h5 : Real.exp (-1) ^ ℓ ≤ (1 / 2 : ℝ) ^ ℓ :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half ℓ
  calc (1 - q) ^ K ≤ Real.exp (-q) ^ K := h1
    _ = Real.exp (-(q * K)) := h2
    _ ≤ Real.exp (-(ℓ : ℝ)) := h3
    _ = Real.exp (-1) ^ ℓ := h4
    _ ≤ (1 / 2 : ℝ) ^ ℓ := h5

/-- `⌊√(2a²)⌋ ≤ 2a`. -/
theorem sqrt_two_mul_sq_le (a : ℕ) : Nat.sqrt (2 * a ^ 2) ≤ 2 * a := by
  have h : Nat.sqrt (2 * a ^ 2) ≤ Nat.sqrt ((2 * a) * (2 * a)) :=
    Nat.sqrt_le_sqrt (by nlinarith)
  rwa [Nat.sqrt_eq] at h

/-- **Klivans–Servedio main theorem, natural-number form (`ks04_dnf_ptf_degree_cube_root`).**
For every `a ≥ 1` with `n ≤ a³`, every DNF over `n` variables with at most `s` terms has a PTF
of degree at most `8a(⌊log₂ s⌋ + 1)`. -/
theorem ks04_dnf_ptf_degree_cube_root {n s a : ℕ} (ha : 1 ≤ a) (hna : n ≤ a ^ 3) (f : DNF n)
    (hs : f.length ≤ s) : IsPTF f.eval (8 * a * (Nat.log 2 s + 1)) := by
  set ℓ := Nat.log 2 s + 1 with hℓ
  set t := a ^ 2 with ht
  set K := 2 * a * ℓ with hK
  set D := 2 * ℓ * (2 * a + 1) with hDdef
  have hw1 : 1 ≤ t := by rw [ht]; exact Nat.one_le_pow _ _ ha
  have hD : ∀ g : DNF n, g.length ≤ s → g.WidthLe t → IsPTF g.eval D := by
    intro g hgs hgw
    refine (chebyshev_bounded_width_dnf_ptf g hw1 hgw hgs).mono ?_
    rw [hDdef]
    have := sqrt_two_mul_sq_le a
    rw [← ht] at this
    exact Nat.mul_le_mul_left _ (by omega)
  have hbudget : (longCount t f : ℝ) * (1 - ((t : ℝ) + 1) / (2 * n)) ^ K < 1 := by
    by_cases hL0 : longCount t f = 0
    · rw [hL0]; norm_num
    obtain ⟨T, hT, hTlong⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hL0)
    have hTlong' : t < T.width := by simpa using hTlong
    have hnt : t + 1 ≤ n := hTlong'.trans_le T.width_le
    have hn1 : 1 ≤ n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set q : ℝ := ((t : ℝ) + 1) / (2 * n) with hq
    have hq1 : q ≤ 1 := by
      rw [hq, div_le_iff₀ (by positivity)]
      have : ((t : ℝ) + 1) ≤ n := by exact_mod_cast hnt
      linarith
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hnaR : (n : ℝ) ≤ (a : ℝ) ^ 3 := by exact_mod_cast hna
    have hqK : (ℓ : ℝ) ≤ q * K := by
      rw [hq, hK]
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ht]
      push_cast
      have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hnaR hℓ0]
    have hpow := one_sub_pow_le_half_pow hq1 hqK
    have hLs : (longCount t f : ℝ) ≤ s := by
      have : longCount t f ≤ s := (List.countP_le_length).trans hs
      exact_mod_cast this
    have hs2 : (s : ℝ) < 2 ^ ℓ := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
      exact_mod_cast this
    have h2pos : (0 : ℝ) < 2 ^ ℓ := by positivity
    calc (longCount t f : ℝ) * (1 - q) ^ K ≤ s * (1 / 2 : ℝ) ^ ℓ :=
          mul_le_mul hLs hpow (pow_nonneg (by linarith) K) (Nat.cast_nonneg s)
      _ = s / 2 ^ ℓ := by rw [one_div_pow, mul_one_div]
      _ < 1 := by rw [div_lt_one h2pos]; exact hs2
  refine (ptf_of_long_budget hD K f hs hbudget).mono ?_
  rw [hK, hDdef]
  nlinarith

/-- The least `a` with `n ≤ a³` (a natural-number ceiling of the cube root). -/
def cubeRootCeil (n : ℕ) : ℕ :=
  Nat.find (⟨n, Nat.le_self_pow (by norm_num) n⟩ : ∃ a : ℕ, n ≤ a ^ 3)

/-- `n ≤ (cubeRootCeil n)³`. -/
theorem le_cubeRootCeil_pow (n : ℕ) : n ≤ cubeRootCeil n ^ 3 :=
  Nat.find_spec (⟨n, Nat.le_self_pow (by norm_num) n⟩ : ∃ a : ℕ, n ≤ a ^ 3)

/-- Minimality: `(cubeRootCeil n - 1)³ < n` when `cubeRootCeil n ≥ 1`. -/
theorem pred_cubeRootCeil_pow_lt (n : ℕ) (h : 1 ≤ cubeRootCeil n) :
    (cubeRootCeil n - 1) ^ 3 < n := by
  have := Nat.find_min (⟨n, Nat.le_self_pow (by norm_num) n⟩ : ∃ a : ℕ, n ≤ a ^ 3)
    (m := cubeRootCeil n - 1) (by unfold cubeRootCeil at h ⊢; omega)
  omega

/-- `max (cubeRootCeil n) 1 ≤ n^{1/3} + 1` over the reals. -/
theorem cubeRootCeil_le_rpow (n : ℕ) :
    ((max (cubeRootCeil n) 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rcases Nat.eq_zero_or_pos (cubeRootCeil n) with h0 | hpos
  · rw [h0]; simp; linarith
  · rw [max_eq_left hpos]
    have hlt := pred_cubeRootCeil_pow_lt n hpos
    have hcube : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    by_contra hcon
    push Not at hcon
    have hlt' : (n : ℝ) ^ ((1 : ℝ) / 3) < ((cubeRootCeil n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hpos]
      linarith
    have := pow_lt_pow_left₀ hlt' hr0 (by norm_num : (3 : ℕ) ≠ 0)
    rw [hcube] at this
    have : (n : ℝ) < ((cubeRootCeil n - 1) ^ 3 : ℕ) := by push_cast; exact_mod_cast this
    have : n < (cubeRootCeil n - 1) ^ 3 := by exact_mod_cast this
    omega

/-- `⌊log₂ s⌋ ≤ log₂ s` for `s ≥ 1`. -/
theorem natLog_le_logb {s : ℕ} (hs : 1 ≤ s) : (Nat.log 2 s : ℝ) ≤ Real.logb 2 s := by
  have hpow : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 s ≤ s := by exact_mod_cast hpow
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpowR
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- **Klivans–Servedio main theorem (`ks04_dnf_ptf_degree_one_third`).** Every DNF over `n`
variables with at most `s ≥ 1` terms has a PTF of degree `d` with
`d ≤ 8 (n^{1/3} + 1)(log₂ s + 1) = O(n^{1/3} log s)`. -/
theorem ks04_dnf_ptf_degree_one_third {n s : ℕ} (hs1 : 1 ≤ s) (f : DNF n) (hs : f.length ≤ s) :
    ∃ d : ℕ, IsPTF f.eval d ∧
      (d : ℝ) ≤ 8 * ((n : ℝ) ^ ((1 : ℝ) / 3) + 1) * (Real.logb 2 s + 1) := by
  set a := max (cubeRootCeil n) 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have hna : n ≤ a ^ 3 :=
    (le_cubeRootCeil_pow n).trans (Nat.pow_le_pow_left (le_max_left _ _) 3)
  refine ⟨8 * a * (Nat.log 2 s + 1), ks04_dnf_ptf_degree_cube_root ha1 hna f hs, ?_⟩
  have h1 := cubeRootCeil_le_rpow n
  rw [← ha] at h1
  have h2 := natLog_le_logb hs1
  have hl0 : (0 : ℝ) ≤ Nat.log 2 s := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  push_cast
  have : (a : ℝ) * ((Nat.log 2 s : ℝ) + 1) ≤
      ((n : ℝ) ^ ((1 : ℝ) / 3) + 1) * (Real.logb 2 s + 1) :=
    mul_le_mul h1 (by linarith) (by positivity) (by linarith)
  linarith

/-- `⌊log₂ (n^c)⌋ ≤ c (⌊log₂ n⌋ + 1)` for `n ≥ 1`. -/
theorem natLog_pow_le {n c : ℕ} (hn : 1 ≤ n) : Nat.log 2 (n ^ c) ≤ c * (Nat.log 2 n + 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n ^ c < 2 ^ (c * (Nat.log 2 n + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left h1 (by omega)
    exact (Nat.log_lt_of_lt_pow (by positivity) h2).le

/-- **Polynomial-size DNFs (`ks04_polysize_dnf_ptf_degree`).** If `s ≤ n^c`, every `s`-term DNF
over `n ≥ 1` variables has a PTF of degree at most `8a(c(⌊log₂ n⌋ + 1) + 1)` for any `a ≥ 1`
with `n ≤ a³`, i.e. `O(n^{1/3} log n)`. -/
theorem ks04_polysize_dnf_ptf_degree {n s c a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hna : n ≤ a ^ 3)
    (hsc : s ≤ n ^ c) (f : DNF n) (hs : f.length ≤ s) :
    IsPTF f.eval (8 * a * (c * (Nat.log 2 n + 1) + 1)) := by
  refine (ks04_dnf_ptf_degree_cube_root ha hna f hs).mono ?_
  have h1 : Nat.log 2 s ≤ Nat.log 2 (n ^ c) := Nat.log_mono_right hsc
  have h2 := natLog_pow_le (c := c) hn
  exact Nat.mul_le_mul_left _ (by omega)

/-- PTF degree bounds can be combined by taking the minimum. -/
theorem IsPTF.min {n d₁ d₂ : ℕ} {f : (Fin n → Bool) → Bool} (h₁ : IsPTF f d₁)
    (h₂ : IsPTF f d₂) : IsPTF f (min d₁ d₂) := by
  rcases le_total d₁ d₂ with h | h
  · rw [min_eq_left h]; exact h₁
  · rw [min_eq_right h]; exact h₂

/-- **All three regimes (`ks04_dnf_ptf_degree_regimes`).** A DNF with at most `s` terms of
width at most `w ≥ 1` over `n ≤ a³` variables (`a ≥ 1`) has a PTF of degree at most
`min (8a(⌊log₂ s⌋ + 1)) (min w (2(⌊log₂ s⌋ + 1)(⌊√(2w)⌋ + 1)))`: the Klivans–Servedio
`O(n^{1/3} log s)` bound, the trivial width bound, and the Chebyshev `O(√w log s)` bound. -/
theorem ks04_dnf_ptf_degree_regimes {n s w a : ℕ} (ha : 1 ≤ a) (hna : n ≤ a ^ 3) (hw : 1 ≤ w)
    (f : DNF n) (hwidth : f.WidthLe w) (hs : f.length ≤ s) :
    IsPTF f.eval (min (8 * a * (Nat.log 2 s + 1))
      (min w (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1)))) :=
  IsPTF.min (ks04_dnf_ptf_degree_cube_root ha hna f hs) (dnf_ptf_min_width_chebyshev f hw hwidth hs)

end PNP.KS04DNFPtFDegreeNOneThirdCore
