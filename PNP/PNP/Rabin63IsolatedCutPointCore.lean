/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Rabin63ProbAutomataCore

/-!
# Rabin's Isolated Cut-Point Reduction Theorem (Rabin 1963, Theorem 3)

This module proves Michael O. Rabin's isolated cut-point reduction theorem (*"Probabilistic
automata"*, *Information and Control* **6**(3):230–245, September 1963,
`doi:10.1016/s0019-9958(63)90290-0`, Theorem 3): every `δ`-isolated cut-point language `T(A, λ)`
of an `n`-state probabilistic finite automaton `A` is regular, with an explicit quantitative state
bound via simplex `L₁`-packing and Myhill–Nerode equivalence.

1. **Discrete Integer Simplex Grid (`simplexGrid`):** exact stars-and-bars cardinality
   `|(simplexGrid (m + 1) K)| = Nat.choose (K + m) m` and pointwise binomial ratio bound
   `Nat.choose (R + A + m) m ≤ Nat.choose (R + m) m · (1 + A / R)^m`.
2. **Simplex `L₁`-Packing Lemma (`rabin63_simplex_l1_packing`):** any finite set `S ⊆ Δ_{n-1}`
   of probability vectors with pairwise `L₁` distance `≥ c > 0` satisfies the sharp packing bound
   `|S| ≤ (1 + 2 / c)^{n - 1}` (proved via integer-simplex disjoint shifted-cone packing without
   measure-theoretic dependencies).
3. **Myhill–Nerode Separation & Reduction (`rabin63_isolated_cutpoint_regular`):** any two
   Myhill–Nerode inequivalent prefixes under a `δ`-isolated cut-point satisfy
   `l1Dist (A.dist u) (A.dist v) ≥ 4 * δ`, yielding a finite Myhill–Nerode quotient DFA recognizing
   `cutPointLang A lam` with state count bounded both by `(1 + 1 / (2 * δ))^{n - 1}` and by
   Rabin's classic bound `(1 + |F| / δ)^{n - 1}`.
-/

namespace PNP.Rabin63IsolatedCutPointCore

open scoped BigOperators
open PNP.Rabin63ProbAutomataCore

/-! ## Section 1: Discrete Integer Simplex Grid and Binomial Ratio Bound -/

/-- The finite set of nonnegative integer tuples `k : Fin n → ℕ` summing to `K`. -/
def simplexGrid (n K : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (K + 1)).filter (fun k => ∑ i, k i = K)

/-- A tuple `k : Fin n → ℕ` belongs to `simplexGrid n K` iff its entries sum to `K`. -/
theorem mem_simplexGrid {n K : ℕ} {k : Fin n → ℕ} :
    k ∈ simplexGrid n K ↔ ∑ i, k i = K := by
  simp only [simplexGrid, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hle : k i ≤ ∑ j, k j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private theorem sum_range_choose_add (m K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), Nat.choose (j + m) m = Nat.choose (K + m + 1) (m + 1) := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : K + 1 + m + 1 = (K + m + 1) + 1 := by omega
      have h2 : K + 1 + m = K + m + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (K + m + 1) m, add_comm]

/-- Stars-and-bars cardinality of `simplexGrid (m + 1) K`: exactly `Nat.choose (K + m) m`. -/
theorem simplexGrid_card (m K : ℕ) :
    (simplexGrid (m + 1) K).card = Nat.choose (K + m) m := by
  induction m generalizing K with
  | zero =>
      have hset : simplexGrid 1 K = {fun _ : Fin 1 => K} := by
        ext k
        rw [mem_simplexGrid, Finset.mem_singleton, Fin.sum_univ_one]
        constructor
        · intro hk
          funext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          exact hk
        · rintro rfl
          rfl
      rw [hset, Finset.card_singleton]
      simp
  | succ m ih =>
      let T : Finset (Σ _ : ℕ, Fin (m + 1) → ℕ) :=
        (Finset.range (K + 1)).sigma fun j => simplexGrid (m + 1) (K - j)
      have hcard : (simplexGrid (m + 2) K).card = T.card := by
        refine Finset.card_bij
          (fun k _ => (⟨k 0, fun i : Fin (m + 1) => k i.succ⟩ : Σ _ : ℕ, Fin (m + 1) → ℕ))
          ?_ ?_ ?_
        · intro k hk
          rw [mem_simplexGrid, Fin.sum_univ_succ] at hk
          simp only [T, Finset.mem_sigma, Finset.mem_range, mem_simplexGrid]
          omega
        · intro k₁ _ k₂ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨h0, htail⟩ := heq
          funext i
          refine Fin.cases h0 (fun j => ?_) i
          exact congrFun htail j
        · intro p hp
          simp only [T, Finset.mem_sigma, Finset.mem_range, mem_simplexGrid] at hp
          obtain ⟨hj, hsum⟩ := hp
          refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
          · rw [mem_simplexGrid, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hcard, Finset.card_sigma]
      simp_rw [ih]
      have hrefl : ∑ j ∈ Finset.range (K + 1), Nat.choose (K - j + m) m =
          ∑ j ∈ Finset.range (K + 1), Nat.choose (j + m) m := by
        refine Finset.sum_bij (fun j _ => K - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨K - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hrefl, sum_range_choose_add]
      have hrew : K + m + 1 = K + (m + 1) := by omega
      rw [hrew]

/-- Pointwise binomial ratio inequality: for all `m, A : ℕ` and `R > 0`,
`Nat.choose (R + A + m) m ≤ Nat.choose (R + m) m * (1 + A / R) ^ m`. -/
theorem choose_add_div_le (m R A : ℕ) (hR : 0 < R) :
    (Nat.choose (R + A + m) m : ℝ) ≤
      (Nat.choose (R + m) m : ℝ) * (1 + (A : ℝ) / (R : ℝ)) ^ m := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hL_nat : Nat.choose (R + A + (m + 1)) (m + 1) * (m + 1) =
          (R + A + m + 1) * Nat.choose (R + A + m) m := by
        have h := Nat.add_one_mul_choose_eq (R + A + m) m
        have hrew : R + A + (m + 1) = R + A + m + 1 := by omega
        rw [hrew]
        linarith
      have hR_nat : Nat.choose (R + (m + 1)) (m + 1) * (m + 1) =
          (R + m + 1) * Nat.choose (R + m) m := by
        have h := Nat.add_one_mul_choose_eq (R + m) m
        have hrew : R + (m + 1) = R + m + 1 := by omega
        rw [hrew]
        linarith
      have hL : (Nat.choose (R + A + (m + 1)) (m + 1) : ℝ) * ((m : ℝ) + 1) =
          ((R : ℝ) + (A : ℝ) + (m : ℝ) + 1) * (Nat.choose (R + A + m) m : ℝ) := by
        exact_mod_cast hL_nat
      have hR_eq : (Nat.choose (R + (m + 1)) (m + 1) : ℝ) * ((m : ℝ) + 1) =
          ((R : ℝ) + (m : ℝ) + 1) * (Nat.choose (R + m) m : ℝ) := by
        exact_mod_cast hR_nat
      have hstep : (R : ℝ) + (A : ℝ) + (m : ℝ) + 1 ≤
          ((R : ℝ) + (m : ℝ) + 1) * (1 + (A : ℝ) / (R : ℝ)) := by
        have hmul : ((R : ℝ) + (m : ℝ) + 1) * (1 + (A : ℝ) / (R : ℝ)) =
            (R : ℝ) + (A : ℝ) + (m : ℝ) + 1 + ((m : ℝ) + 1) * (A : ℝ) / (R : ℝ) := by
          field_simp
          ring
        rw [hmul]
        have hnonneg : 0 ≤ ((m : ℝ) + 1) * (A : ℝ) / (R : ℝ) := by positivity
        linarith
      have hprod :
          ((R : ℝ) + (A : ℝ) + (m : ℝ) + 1) * (Nat.choose (R + A + m) m : ℝ) ≤
            (((R : ℝ) + (m : ℝ) + 1) * (1 + (A : ℝ) / (R : ℝ))) *
              ((Nat.choose (R + m) m : ℝ) * (1 + (A : ℝ) / (R : ℝ)) ^ m) :=
        mul_le_mul hstep ih (Nat.cast_nonneg _) (by positivity)
      have hgoal_mul :
          (Nat.choose (R + A + (m + 1)) (m + 1) : ℝ) * ((m : ℝ) + 1) ≤
            ((Nat.choose (R + (m + 1)) (m + 1) : ℝ) * (1 + (A : ℝ) / (R : ℝ)) ^ (m + 1)) *
              ((m : ℝ) + 1) := by
        rw [hL]
        calc
          ((R : ℝ) + (A : ℝ) + (m : ℝ) + 1) * (Nat.choose (R + A + m) m : ℝ)
              ≤ (((R : ℝ) + (m : ℝ) + 1) * (1 + (A : ℝ) / (R : ℝ))) *
                  ((Nat.choose (R + m) m : ℝ) * (1 + (A : ℝ) / (R : ℝ)) ^ m) := hprod
          _ = (((R : ℝ) + (m : ℝ) + 1) * (Nat.choose (R + m) m : ℝ)) *
                  (1 + (A : ℝ) / (R : ℝ)) ^ (m + 1) := by
                rw [pow_succ]; ring
          _ = ((Nat.choose (R + (m + 1)) (m + 1) : ℝ) * ((m : ℝ) + 1)) *
                  (1 + (A : ℝ) / (R : ℝ)) ^ (m + 1) := by rw [← hR_eq]
          _ = ((Nat.choose (R + (m + 1)) (m + 1) : ℝ) * (1 + (A : ℝ) / (R : ℝ)) ^ (m + 1)) *
                  ((m : ℝ) + 1) := by ring
      exact le_of_mul_le_mul_right hgoal_mul (by positivity)

/-! ## Section 2: Simplex `L₁`-Packing Lemma -/

private theorem pow_add_le_pow_add_mul {B η : ℝ} (hB : 1 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ m : ℕ, (B + η) ^ m ≤ B ^ m + η * (B + 1) ^ m
  | 0 => by simp [hη0]
  | m + 1 => by
      have ih := pow_add_le_pow_add_mul hB hη0 hη1 m
      have hpow_le : (B + η) ^ m ≤ (B + 1) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith) m
      calc
        (B + η) ^ (m + 1) = (B + η) ^ m * B + (B + η) ^ m * η := by
          rw [pow_succ]; ring
        _ ≤ (B ^ m + η * (B + 1) ^ m) * B + (B + 1) ^ m * η := by
          gcongr
        _ = B ^ (m + 1) + η * (B + 1) ^ (m + 1) := by
          rw [pow_succ, pow_succ]; ring

private theorem le_pow_of_forall_add {A B : ℝ} (hB : 1 ≤ B) (m : ℕ)
    (h : ∀ η : ℝ, 0 < η → A ≤ (B + η) ^ m) :
    A ≤ B ^ m := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < A - B ^ m := by linarith
  have hden : 0 < 2 * (B + 1) ^ m := by positivity
  let η : ℝ := min 1 ((A - B ^ m) / (2 * (B + 1) ^ m))
  have hη0 : 0 < η := lt_min zero_lt_one (div_pos hdiff hden)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ (A - B ^ m) / (2 * (B + 1) ^ m) := min_le_right _ _
  have hbound : A ≤ (B + η) ^ m := h η hη0
  have hpoly : (B + η) ^ m ≤ B ^ m + η * (B + 1) ^ m :=
    pow_add_le_pow_add_mul hB (le_of_lt hη0) hη1 m
  have hmul : η * (B + 1) ^ m ≤ (A - B ^ m) / 2 := by
    have hpos : 0 < (B + 1) ^ m := by positivity
    have := mul_le_mul_of_nonneg_right hη2 (le_of_lt hpos)
    have hcancel : (A - B ^ m) / (2 * (B + 1) ^ m) * (B + 1) ^ m = (A - B ^ m) / 2 := by
      field_simp
    linarith
  linarith

private theorem sum_max_eq_half_l1 {n : ℕ} {x y : Fin n → ℝ}
    (hx : IsStochasticVec x) (hy : IsStochasticVec y) :
    ∑ i, max (x i) (y i) = 1 + (1 / 2 : ℝ) * l1Dist x y := by
  have hpt : ∀ i : Fin n, max (x i) (y i) = (x i + y i + |x i - y i|) / 2 := by
    intro i
    rw [max_def]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, hx.2, hy.2]
  simp only [l1Dist]
  ring

private theorem rabin63_simplex_l1_packing_approx {m : ℕ} {c : ℝ}
    {S : Finset (Fin (m + 1) → ℝ)}
    (hstoch : ∀ x ∈ S, IsStochasticVec x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ l1Dist x y)
    {M R : ℕ} (hR : 0 < R) (hgap : ((m + 1 + R : ℕ) : ℝ) < (M : ℝ) * (c / 2)) :
    (S.card : ℝ) ≤ (1 + ((M + m + 1 : ℕ) : ℝ) / (R : ℝ)) ^ m := by
  classical
  let ceilVec : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℕ) :=
    fun x i => Nat.ceil ((M : ℝ) * x i)
  have hceil_sum : ∀ x ∈ S, ∑ i, ceilVec x i ≤ M + m + 1 := by
    intro x hx
    have hxst := hstoch x hx
    have hlt : ((∑ i, ceilVec x i : ℕ) : ℝ) < ((M + m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ i : Fin (m + 1), (ceilVec x i : ℝ)
            < ∑ i : Fin (m + 1), ((M : ℝ) * x i + 1) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
              exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg M) (hxst.1 i))
        _ = (M : ℝ) * (∑ i, x i) + (m + 1 : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp
        _ = ((M + m + 1 : ℕ) : ℝ) := by
              rw [hxst.2]; push_cast; ring
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
  let shiftFun : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℕ) :=
    fun x d i => ceilVec x i + d i + if i = 0 then (M + m + 1 - ∑ j, ceilVec x j) else 0
  let ball : (Fin (m + 1) → ℝ) → Finset (Fin (m + 1) → ℕ) :=
    fun x => (simplexGrid (m + 1) R).image (shiftFun x)
  have hball_card : ∀ x ∈ S, (ball x).card = Nat.choose (R + m) m := by
    intro x _
    rw [Finset.card_image_of_injective]
    · exact simplexGrid_card m R
    · intro d₁ d₂ hEq
      funext i
      have hi := congrFun hEq i
      simp only [shiftFun] at hi
      omega
  have hball_sub : ∀ x ∈ S, ball x ⊆ simplexGrid (m + 1) (M + m + 1 + R) := by
    intro x hx k hk
    simp only [ball, Finset.mem_image] at hk
    obtain ⟨d, hd, rfl⟩ := hk
    rw [mem_simplexGrid] at hd ⊢
    have hcs := hceil_sum x hx
    simp only [shiftFun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hd]
    omega
  have hball_disj : Set.PairwiseDisjoint (S : Set (Fin (m + 1) → ℝ)) ball := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hkx hky
    have hk_grid : k ∈ simplexGrid (m + 1) (M + m + 1 + R) := hball_sub x hx hkx
    rw [mem_simplexGrid] at hk_grid
    simp only [ball, Finset.mem_image] at hkx hky
    obtain ⟨dx, _, rfl⟩ := hkx
    obtain ⟨dy, _, hkeq⟩ := hky
    have hge : ∀ i : Fin (m + 1), (M : ℝ) * max (x i) (y i) ≤ (shiftFun x dx i : ℝ) := by
      intro i
      have hge_x : (M : ℝ) * x i ≤ (shiftFun x dx i : ℝ) := by
        have h1 : (M : ℝ) * x i ≤ (ceilVec x i : ℝ) := Nat.le_ceil _
        have h2 : ceilVec x i ≤ shiftFun x dx i := by simp only [shiftFun]; omega
        exact h1.trans (Nat.cast_le.mpr h2)
      have hge_y : (M : ℝ) * y i ≤ (shiftFun x dx i : ℝ) := by
        have h1 : (M : ℝ) * y i ≤ (ceilVec y i : ℝ) := Nat.le_ceil _
        have h2 : ceilVec y i ≤ shiftFun y dy i := by simp only [shiftFun]; omega
        have h3 : shiftFun y dy i = shiftFun x dx i := congrFun hkeq i
        rw [← h3]
        exact h1.trans (Nat.cast_le.mpr h2)
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg M)]
      exact max_le hge_x hge_y
    have hsum_ge : (M : ℝ) * (1 + (1 / 2 : ℝ) * l1Dist x y) ≤ ((M + m + 1 + R : ℕ) : ℝ) := by
      rw [← sum_max_eq_half_l1 (hstoch x hx) (hstoch y hy), Finset.mul_sum]
      calc
        ∑ i : Fin (m + 1), (M : ℝ) * max (x i) (y i)
            ≤ ∑ i : Fin (m + 1), (shiftFun x dx i : ℝ) :=
              Finset.sum_le_sum fun i _ => hge i
        _ = ((∑ i : Fin (m + 1), shiftFun x dx i : ℕ) : ℝ) := (Nat.cast_sum ..).symm
        _ = ((M + m + 1 + R : ℕ) : ℝ) := by rw [hk_grid]
    have hdist : c ≤ l1Dist x y := hsep x hx y hy hxy
    have hM_mul : (M : ℝ) * (1 + c / 2) ≤ (M : ℝ) * (1 + (1 / 2 : ℝ) * l1Dist x y) := by
      have : 1 + c / 2 ≤ 1 + (1 / 2 : ℝ) * l1Dist x y := by linarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg M)
    have hcast : ((M + m + 1 + R : ℕ) : ℝ) = (M : ℝ) + ((m + 1 + R : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  have hunion_sub : S.biUnion ball ⊆ simplexGrid (m + 1) (M + m + 1 + R) :=
    Finset.biUnion_subset.mpr hball_sub
  have hcard_le : S.card * Nat.choose (R + m) m ≤ Nat.choose (R + (M + m + 1) + m) m := by
    calc
      S.card * Nat.choose (R + m) m
          = ∑ _x ∈ S, Nat.choose (R + m) m := by simp
      _ = ∑ x ∈ S, (ball x).card := (Finset.sum_congr rfl hball_card).symm
      _ = (S.biUnion ball).card := (Finset.card_biUnion hball_disj).symm
      _ ≤ (simplexGrid (m + 1) (M + m + 1 + R)).card := Finset.card_le_card hunion_sub
      _ = Nat.choose (M + m + 1 + R + m) m := simplexGrid_card m (M + m + 1 + R)
      _ = Nat.choose (R + (M + m + 1) + m) m := by congr 1; omega
  have hreal : (S.card : ℝ) * (Nat.choose (R + m) m : ℝ) ≤
      (Nat.choose (R + m) m : ℝ) * (1 + ((M + m + 1 : ℕ) : ℝ) / (R : ℝ)) ^ m := by
    calc
      (S.card : ℝ) * (Nat.choose (R + m) m : ℝ)
          ≤ (Nat.choose (R + (M + m + 1) + m) m : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (Nat.choose (R + m) m : ℝ) * (1 + ((M + m + 1 : ℕ) : ℝ) / (R : ℝ)) ^ m :=
            choose_add_div_le m R (M + m + 1) hR
  have hchoose_pos : (0 : ℝ) < (Nat.choose (R + m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m R))
  nlinarith

/-- **Simplex `L₁`-Packing Lemma (`rabin63_simplex_l1_packing`):**
Any finite set `S` of probability distributions in the `(n - 1)`-simplex `Δ_{n-1}` (`n ≥ 1`)
with pairwise `L₁` distance at least `c > 0` has cardinality at most `(1 + 2 / c) ^ (n - 1)`. -/
theorem rabin63_simplex_l1_packing {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {S : Finset (Fin n → ℝ)}
    (hstoch : ∀ x ∈ S, IsStochasticVec x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ l1Dist x y) :
    (S.card : ℝ) ≤ (1 + 2 / c) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one]
  have hB : (1 : ℝ) ≤ 1 + 2 / c := by
    have : 0 < 2 / c := by positivity
    linarith
  refine le_pow_of_forall_add hB m fun η hη => ?_
  -- Choose `M : ℕ` sufficiently large so that `R = ⌊M * (c / 2)⌋ - (m + 2)` satisfies
  -- `R ≥ 1`, `m + 1 + R < M * (c / 2)`, and `(M + m + 1) / R ≤ 2 / c + η`.
  let K : ℝ := max (((m + 3 : ℕ) : ℝ) * (2 / c))
    ((((m + 1 : ℕ) : ℝ) + (2 / c + η) * ((m + 3 : ℕ) : ℝ)) / (η * (c / 2)))
  obtain ⟨M, hM⟩ := exists_nat_gt K
  have hM1 : (((m + 3 : ℕ) : ℝ) * (2 / c)) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hM2 : (((m + 1 : ℕ) : ℝ) + (2 / c + η) * ((m + 3 : ℕ) : ℝ)) / (η * (c / 2)) < (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hM
  have hMc_gt : ((m + 3 : ℕ) : ℝ) < (M : ℝ) * (c / 2) := by
    have hmul := mul_lt_mul_of_pos_right hM1 (by positivity : (0 : ℝ) < c / 2)
    have hsimp : ((m + 3 : ℕ) : ℝ) * (2 / c) * (c / 2) = ((m + 3 : ℕ) : ℝ) := by
      field_simp
    linarith
  let F : ℕ := Nat.floor ((M : ℝ) * (c / 2))
  have hF_le : (F : ℝ) ≤ (M : ℝ) * (c / 2) := Nat.floor_le (by positivity)
  have hF_gt : (M : ℝ) * (c / 2) - 1 < (F : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) * (c / 2))
    linarith
  have hF_ge : m + 3 ≤ F := by
    have : (m + 3 : ℕ) ≤ F :=
      Nat.le_floor (by exact_mod_cast le_of_lt hMc_gt)
    exact this
  let R : ℕ := F - (m + 2)
  have hR_pos : 0 < R := by omega
  have hR_cast : (R : ℝ) = (F : ℝ) - ((m + 2 : ℕ) : ℝ) := by
    have hle : m + 2 ≤ F := by omega
    rw [Nat.cast_sub hle]
  have hgap : ((m + 1 + R : ℕ) : ℝ) < (M : ℝ) * (c / 2) := by
    have hnat : m + 1 + R < F := by omega
    have h1 : ((m + 1 + R : ℕ) : ℝ) < (F : ℝ) := Nat.cast_lt.mpr hnat
    linarith
  have hR_lb : (M : ℝ) * (c / 2) - ((m + 3 : ℕ) : ℝ) < (R : ℝ) := by
    rw [hR_cast]
    push_cast
    linarith
  have hratio : ((M + m + 1 : ℕ) : ℝ) / (R : ℝ) ≤ 2 / c + η := by
    have hRpos_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
    rw [div_le_iff₀ hRpos_r]
    have hmul2 := mul_lt_mul_of_pos_right hM2 (by positivity : (0 : ℝ) < η * (c / 2))
    have hcancel :
        (((m + 1 : ℕ) : ℝ) + (2 / c + η) * ((m + 3 : ℕ) : ℝ)) / (η * (c / 2)) * (η * (c / 2)) =
          ((m + 1 : ℕ) : ℝ) + (2 / c + η) * ((m + 3 : ℕ) : ℝ) := by
      have hne : η * (c / 2) ≠ 0 := by positivity
      exact div_mul_cancel₀ _ hne
    have hlin : ((m + 1 : ℕ) : ℝ) + (2 / c + η) * ((m + 3 : ℕ) : ℝ) <
        (M : ℝ) * (η * (c / 2)) := by linarith
    have hpos_coeff : 0 < 2 / c + η := by positivity
    have hR_mul : (2 / c + η) * ((M : ℝ) * (c / 2) - ((m + 3 : ℕ) : ℝ)) <
        (2 / c + η) * (R : ℝ) :=
      mul_lt_mul_of_pos_left hR_lb hpos_coeff
    have hexpand : (2 / c + η) * ((M : ℝ) * (c / 2) - ((m + 3 : ℕ) : ℝ)) =
        (M : ℝ) + (M : ℝ) * (η * (c / 2)) - (2 / c + η) * ((m + 3 : ℕ) : ℝ) := by
      field_simp
    have hcastM : ((M + m + 1 : ℕ) : ℝ) = (M : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  have happrox := rabin63_simplex_l1_packing_approx hstoch hsep hR_pos hgap
  have hbase : 1 + ((M + m + 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 + 2 / c + η := by linarith
  exact happrox.trans (pow_le_pow_left₀ (by positivity) hbase m)

/-! ## Section 3: Myhill–Nerode Separation and Rabin's Reduction Theorem (Theorem 3) -/

/-- The Myhill–Nerode right-congruence equivalence relation of a language `L : Language α`:
two prefixes `u, v` are equivalent iff they agree on every suffix `z`. -/
def mnEquiv {α : Type} (L : Language α) (u v : List α) : Prop :=
  ∀ z : List α, (u ++ z ∈ L) ↔ (v ++ z ∈ L)

/-- `mnEquiv L` is an equivalence relation on `List α`. -/
theorem mnEquiv_equivalence {α : Type} (L : Language α) : Equivalence (mnEquiv L) where
  refl _ _ := Iff.rfl
  symm h z := (h z).symm
  trans h₁ h₂ z := (h₁ z).trans (h₂ z)

/-- The Myhill–Nerode setoid on `List α` induced by `L`. -/
def mnSetoid {α : Type} (L : Language α) : Setoid (List α) where
  r := mnEquiv L
  iseqv := mnEquiv_equivalence L

/-- `mnEquiv L` is a right congruence with respect to appending any suffix `w`. -/
theorem mnEquiv_append_right {α : Type} (L : Language α) {u v : List α}
    (h : mnEquiv L u v) (w : List α) :
    mnEquiv L (u ++ w) (v ++ w) := by
  intro z
  simpa only [List.append_assoc] using h (w ++ z)

/-- **Myhill–Nerode `L₁` Separation Lemma (`rabin63_mn_inequiv_l1_sep`):**
If `λ` is a `δ`-isolated cut-point for `A` and prefixes `u, v` are Myhill–Nerode inequivalent
for `T(A, λ)`, then their state distributions are separated by at least `4 * δ` in `L₁`. -/
theorem rabin63_mn_inequiv_l1_sep {n : ℕ} {α : Type} (A : PFA n α) {lam δ : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ) {u v : List α}
    (hne : ¬ mnEquiv (cutPointLang A lam) u v) :
    4 * δ ≤ l1Dist (A.dist u) (A.dist v) := by
  unfold mnEquiv at hne
  push Not at hne
  obtain ⟨z, hz⟩ := hne
  have hdiff : 2 * δ ≤ |A.acceptProb (u ++ z) - A.acceptProb (v ++ z)| := by
    have hu_iso := hiso.2 (u ++ z)
    have hv_iso := hiso.2 (v ++ z)
    rcases hz with ⟨hu_in, hv_out⟩ | ⟨hv_in, hu_out⟩
    · simp only [mem_cutPointLang] at hu_in hv_out
      have h1 : δ ≤ A.acceptProb (u ++ z) - lam := by
        rwa [abs_of_pos (by linarith)] at hu_iso
      have h2 : δ ≤ lam - A.acceptProb (v ++ z) := by
        rw [abs_of_nonpos (by linarith)] at hv_iso
        linarith
      have hpos : 0 ≤ A.acceptProb (u ++ z) - A.acceptProb (v ++ z) := by linarith [hiso.1]
      rw [abs_of_nonneg hpos]
      linarith
    · simp only [mem_cutPointLang] at hv_in hu_out
      have h1 : δ ≤ A.acceptProb (v ++ z) - lam := by
        rwa [abs_of_pos (by linarith)] at hv_iso
      have h2 : δ ≤ lam - A.acceptProb (u ++ z) := by
        rw [abs_of_nonpos (by linarith)] at hu_iso
        linarith
      have hneg : A.acceptProb (u ++ z) - A.acceptProb (v ++ z) ≤ 0 := by linarith [hiso.1]
      rw [abs_of_nonpos hneg]
      linarith
  have htv := abs_acceptProb_append_sub_le A u v z
  linarith

/-- Every finite subset of the Myhill–Nerode quotient of a `δ`-isolated cut-point language has
cardinality at most `(1 + 1 / (2 * δ)) ^ (n - 1)`. -/
theorem rabin63_mn_quotient_finset_bound {n : ℕ} {α : Type} (A : PFA n α) {lam δ : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ)
    (T : Finset (Quotient (mnSetoid (cutPointLang A lam)))) :
    (T.card : ℝ) ≤ (1 + 1 / (2 * δ)) ^ (n - 1) := by
  classical
  let f : Quotient (mnSetoid (cutPointLang A lam)) → (Fin n → ℝ) :=
    fun q => A.dist (Quotient.out q)
  have hf_inj : Set.InjOn f (T : Set (Quotient (mnSetoid (cutPointLang A lam)))) := by
    intro q₁ _ q₂ _ heq
    by_contra hne
    have hmn : ¬ mnEquiv (cutPointLang A lam) (Quotient.out q₁) (Quotient.out q₂) := by
      intro hrel
      apply hne
      have hq₁ : ⟦Quotient.out q₁⟧ = q₁ := Quotient.out_eq q₁
      have hq₂ : ⟦Quotient.out q₂⟧ = q₂ := Quotient.out_eq q₂
      rw [← hq₁, ← hq₂]
      exact Quotient.sound hrel
    have hsep := rabin63_mn_inequiv_l1_sep A hiso hmn
    have hzero : l1Dist (f q₁) (f q₂) = 0 := by rw [heq, l1Dist_self]
    have hδ := hiso.1
    change l1Dist (f q₁) (f q₂) = 0 at hzero
    dsimp only [f] at hzero
    linarith
  let S : Finset (Fin n → ℝ) := T.image f
  have hcard : S.card = T.card := Finset.card_image_of_injOn hf_inj
  have hstoch : ∀ x ∈ S, IsStochasticVec x := by
    intro x hx
    simp only [S, Finset.mem_image] at hx
    obtain ⟨q, _, rfl⟩ := hx
    exact A.dist_stoch (Quotient.out q)
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 * δ ≤ l1Dist x y := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_image] at hx hy
    obtain ⟨q₁, _, rfl⟩ := hx
    obtain ⟨q₂, _, rfl⟩ := hy
    have hqne : q₁ ≠ q₂ := fun h => hxy (congrArg f h)
    have hmn : ¬ mnEquiv (cutPointLang A lam) (Quotient.out q₁) (Quotient.out q₂) := by
      intro hrel
      apply hqne
      have hq₁ : ⟦Quotient.out q₁⟧ = q₁ := Quotient.out_eq q₁
      have hq₂ : ⟦Quotient.out q₂⟧ = q₂ := Quotient.out_eq q₂
      rw [← hq₁, ← hq₂]
      exact Quotient.sound hrel
    exact rabin63_mn_inequiv_l1_sep A hiso hmn
  have hpack := rabin63_simplex_l1_packing A.states_pos (by linarith [hiso.1]) hstoch hsep
  have hsimp : (2 : ℝ) / (4 * δ) = 1 / (2 * δ) := by
    have hne : δ ≠ 0 := ne_of_gt hiso.1
    field_simp
    ring
  rw [hcard, hsimp] at hpack
  exact hpack

/-- The Myhill–Nerode quotient of a `δ`-isolated cut-point language is finite. -/
theorem rabin63_mn_quotient_finite {n : ℕ} {α : Type} (A : PFA n α) {lam δ : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ) :
    Finite (Quotient (mnSetoid (cutPointLang A lam))) := by
  classical
  by_contra hnotfin
  have _ : Infinite (Quotient (mnSetoid (cutPointLang A lam))) :=
    not_finite_iff_infinite.mp hnotfin
  let B : ℝ := (1 + 1 / (2 * δ)) ^ (n - 1)
  obtain ⟨K, hK⟩ := exists_nat_gt B
  let emb := Infinite.natEmbedding (Quotient (mnSetoid (cutPointLang A lam)))
  let T : Finset (Quotient (mnSetoid (cutPointLang A lam))) :=
    (Finset.range K).image emb
  have hTcard : T.card = K := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_range]
  have hbound := rabin63_mn_quotient_finset_bound A hiso T
  rw [hTcard] at hbound
  linarith

/-- The canonical Myhill–Nerode quotient DFA for an arbitrary language `L : Language α`. -/
def myhillNerodeDFA {α : Type} (L : Language α) :
    DFA α (Quotient (mnSetoid L)) where
  start := ⟦[]⟧
  step := fun q a =>
    Quotient.liftOn q (fun u => ⟦u ++ [a]⟧) (fun _ _ h =>
      Quotient.sound (mnEquiv_append_right L h [a]))
  accept := { q | Quotient.liftOn q (fun u => u ∈ L) (fun u v h => by
    have h0 := h []
    simp only [List.append_nil] at h0
    exact propext h0) }

/-- Multi-step evaluation of `myhillNerodeDFA L` from `⟦u⟧` along `v` lands in `⟦u ++ v⟧`. -/
theorem myhillNerodeDFA_evalFrom {α : Type} (L : Language α) (u v : List α) :
    (myhillNerodeDFA L).evalFrom ⟦u⟧ v = ⟦u ++ v⟧ := by
  induction v generalizing u with
  | nil => simp
  | cons a v ih =>
      rw [DFA.evalFrom_cons]
      change (myhillNerodeDFA L).evalFrom ⟦u ++ [a]⟧ v = ⟦u ++ a :: v⟧
      rw [ih (u ++ [a]), List.append_assoc]
      rfl

/-- `myhillNerodeDFA L` recognizes `L` verbatim. -/
theorem myhillNerodeDFA_accepts {α : Type} (L : Language α) :
    (myhillNerodeDFA L).accepts = L := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  change (myhillNerodeDFA L).evalFrom ⟦[]⟧ w ∈ (myhillNerodeDFA L).accept ↔ w ∈ L
  rw [myhillNerodeDFA_evalFrom, List.nil_append]
  rfl

/-- **Rabin's Reduction Theorem (Rabin 1963, Theorem 3):**
If `λ` is a `δ`-isolated cut-point for an `n`-state probabilistic automaton `A`, then `T(A, λ)`
is recognized by a finite deterministic automaton `D` whose state count satisfies:
1. `|Q| ≤ (1 + 1 / (2 * δ)) ^ (n - 1)` (sharp `L₁`/total-variation simplex packing bound),
2. `|Q| ≤ (1 + 1 / δ) ^ (n - 1)`, and
3. `|Q| ≤ (1 + |A.accept| / δ) ^ (n - 1)` (Rabin's classic stated bound, holding for all
   `|A.accept| ≥ 0` including the degenerate `|A.accept| = 0` case). -/
theorem rabin63_isolated_cutpoint_regular {n : ℕ} {α : Type} (A : PFA n α) {lam δ : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q),
      D.accepts = cutPointLang A lam ∧
      (Fintype.card Q : ℝ) ≤ (1 + 1 / (2 * δ)) ^ (n - 1) ∧
      (Fintype.card Q : ℝ) ≤ (1 + 1 / δ) ^ (n - 1) ∧
      (Fintype.card Q : ℝ) ≤ (1 + (A.accept.card : ℝ) / δ) ^ (n - 1) := by
  have _ : Finite (Quotient (mnSetoid (cutPointLang A lam))) :=
    rabin63_mn_quotient_finite A hiso
  let hfin : Fintype (Quotient (mnSetoid (cutPointLang A lam))) := Fintype.ofFinite _
  refine ⟨Quotient (mnSetoid (cutPointLang A lam)), hfin, myhillNerodeDFA (cutPointLang A lam),
    myhillNerodeDFA_accepts (cutPointLang A lam), ?_, ?_, ?_⟩
  · have h := rabin63_mn_quotient_finset_bound A hiso Finset.univ
    simpa [Finset.card_univ] using h
  · have h := rabin63_mn_quotient_finset_bound A hiso Finset.univ
    simp only [Finset.card_univ] at h
    have hδ : 0 < δ := hiso.1
    have hbase : 1 + 1 / (2 * δ) ≤ 1 + 1 / δ := by
      have h1 : 1 / (2 * δ) ≤ 1 / δ := by
        rw [div_le_div_iff₀ (by linarith) hδ]
        linarith
      linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) hbase (n - 1))
  · by_cases hr : A.accept.card = 0
    · have hempty : A.accept = ∅ := Finset.card_eq_zero.mp hr
      have hconst : ∀ w : List α, A.acceptProb w = 0 := by
        intro w
        simp [PFA.acceptProb, hempty]
      have hsub : Subsingleton (Quotient (mnSetoid (cutPointLang A lam))) := by
        refine ⟨fun q₁ q₂ => ?_⟩
        refine Quotient.inductionOn₂ q₁ q₂ fun u v => Quotient.sound fun z => ?_
        simp only [mem_cutPointLang, hconst]
      have hle1 : Fintype.card (Quotient (mnSetoid (cutPointLang A lam))) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr hsub
      have hcast : (Fintype.card (Quotient (mnSetoid (cutPointLang A lam))) : ℝ) ≤ 1 := by
        exact_mod_cast hle1
      rw [hr]
      simpa using hcast
    · have hr1 : (1 : ℝ) ≤ (A.accept.card : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
      have h := rabin63_mn_quotient_finset_bound A hiso Finset.univ
      simp only [Finset.card_univ] at h
      have hδ : 0 < δ := hiso.1
      have hbase : 1 + 1 / (2 * δ) ≤ 1 + (A.accept.card : ℝ) / δ := by
        have h1 : 1 / (2 * δ) ≤ 1 / δ := by
          rw [div_le_div_iff₀ (by linarith) hδ]
          linarith
        have h2 : 1 / δ ≤ (A.accept.card : ℝ) / δ :=
          div_le_div_of_nonneg_right hr1 (le_of_lt hδ)
        linarith
      exact h.trans (pow_le_pow_left₀ (by positivity) hbase (n - 1))

/-- Every `δ`-isolated cut-point language of a `PFA` is regular in `Mathlib.Computability.Language`. -/
theorem rabin63_isolated_cutpoint_isRegular {n : ℕ} {α : Type} (A : PFA n α) {lam δ : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ) :
    (cutPointLang A lam).IsRegular := by
  obtain ⟨Q, hfin, D, hacc, _⟩ := rabin63_isolated_cutpoint_regular A hiso
  exact ⟨Q, hfin, D, hacc⟩

end PNP.Rabin63IsolatedCutPointCore
