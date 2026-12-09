/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.CH23NonCommWeightedChainRuleCore
import PNP.CH23BivariateAndMultivarCircuitLBCore

/-!
# Ordered Set-Splitting Lower Bounds & Subquadratic Karatsuba / Vandermonde Upper Bounds

This module proves the Chatterjee–Hrubeš (*CCC '23*) tight separation between homogeneous and
non-homogeneous non-commutative arithmetic circuits for the ordered symmetric polynomials `OS_n^d`:

1. **Ordered Symmetric Polynomials `OS_n^d` & Prefix Recurrence `OS_m^d`:**
   - `orderedSymPoly F n d` (`∑_{i_0 < … < i_{d-1}} x_{i_0} … x_{i_{d-1}}`) and prefix
     restriction `orderedSymPrefix F n m d`.
   - `orderedSymPrefix_succ` (`OS_{m+1}^{d+1} = OS_m^d * x_m + OS_m^{d+1}`), `orderedSymPoly_deg2_eq_orderedSym2`,
     and exact derivative coefficients `ncCoeff_firstDeriv_orderedSymPoly`.

2. **Homogeneous Quadratic Lower Bounds (`Remark 13`, `Theorem 14 [CH23-E4]`, `Theorem 3`):**
   - **Remark 13** (`remark13_orderedSymPoly_deg2_lb`): `n - 1 ≤ s_×` at `d = 2`.
   - **Theorem 14 (`[CH23-E4]`)** (`thm14_orderedSymPoly_lb`): for every field `F` (including
     characteristic `2`) and `1 < k < n`, any homogeneous DAG computing `OS_n^{k+1}` satisfies
     `(n - k) * (k - 1) ≤ 2 * s_×`.
   - **Theorem 3** (`thm3_orderedSymPoly_lb` & `thm3_central_orderedSymPoly_quadratic_lb`): at
     `d = n / 2` (`n ≥ 4`), `n * n ≤ 20 * s_×` (`Ω(n^2)`), together with live `HWY.HomogNCCircuit`
     bridges.

3. **Homogeneous Quadratic DP (`Proposition 4a`) & Homogenization Gap (`Remark 5`):**
   - `prop4a_orderedSymPoly_homog_ub`: simultaneous computation of all `OS_n^d` (`0 ≤ d ≤ n`) by
     a single homogeneous DAG of `nonInputSize ≤ 2 * n * n` and `nonScalarSize ≤ n * n`.
   - `remark5_homogenization_gap`: `O(n)` (`nonInputSize ≤ 2 * n`) non-homogeneous DAG for
     `∑_{d=0}^n OS_n^d` vs `Θ(n^2)` homogeneous optimum vs `HWY.NCCircuit.homogenize_spec` `Ω(n^3)`
     generic homogenization blowup at `d = n / 2`.

4. **Subquadratic Karatsuba & `O(n log n)` Non-Scalar Upper Bounds (`Proposition 4b [CH23-E5]`):**
   - Pure wire-vector Karatsuba convolution `appendKaratsuba` over **every** field `F` (including
     `ZMod 2`, without dividing by `2`): `prop4b_karatsuba_ub` builds ONE non-homogeneous DAG
     simultaneously computing all `OS_n^d` (`0 ≤ d ≤ n`) with
     `nonInputSize ≤ 117 * (n : ℝ) ^ Real.logb 2 3`, plus exact integer separation `3^5 = 243 < 256`
     witnessing `s_nonhomog < s_homog` at `n = 2 ^ (5 * s)` for all `s ≥ 5`.
   - `Matrix.vandermonde` Lagrange interpolation (`prop4b_vandermonde_nonscalar_ub`): whenever `F`
     admits `n + 1` distinct points (`Fin (n + 1) ↪ F`), ONE non-homogeneous DAG simultaneously
     computes all `OS_n^d` with `nonScalarSize ≤ n * Nat.clog 2 n + 2 * n` (`O(n log n)`).
-/

set_option autoImplicit false

namespace PNP.CH23OrderedSetSplittingAndKaratsubaTheorem

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.CH23NonCommWeightedChainRuleCore
open PNP.CH23BivariateAndMultivarCircuitLBCore

/-! ## Section 1: Ordered Symmetric Polynomials `OS_n^d` & Prefix Recurrence `OS_m^d` -/

/-- The ordered symmetric polynomial `OS_n^d = ∑_{i_0 < … < i_{d-1}} x_{i_0} … x_{i_{d-1}}`. -/
noncomputable def orderedSymPoly (F : Type*) [Semiring F] (n d : Nat) : NCPoly F n := by
  classical
  exact ∑ s : Fin d → Fin n, if StrictMono s then ncMonomial (List.ofFn s) 1 else 0

/-- Prefix restriction `OS_m^d = ∑_{i_0 < … < i_{d-1} < m} x_{i_0} … x_{i_{d-1}}`. -/
noncomputable def orderedSymPrefix (F : Type*) [Semiring F] (n m d : Nat) : NCPoly F n := by
  classical
  exact ∑ s : Fin d → Fin n,
    if StrictMono s ∧ (∀ a : Fin d, (s a).val < m) then ncMonomial (List.ofFn s) 1 else 0

/-- `orderedSymPrefix F n m d` is homogeneous of degree `d`. -/
theorem orderedSymPrefix_isHomog (F : Type*) [Semiring F] (n m d : Nat) :
    IsHomogNCPoly d (orderedSymPrefix F n m d) := by
  classical
  unfold orderedSymPrefix
  refine isHomogNCPoly_sum _ _ fun s _ => ?_
  split_ifs
  · simpa using isHomogNCPoly_ncMonomial (F := F) (List.ofFn s) 1
  · exact isHomogNCPoly_zero d

/-- `orderedSymPoly F n d` is homogeneous of degree `d`. -/
theorem orderedSymPoly_isHomog (F : Type*) [Semiring F] (n d : Nat) :
    IsHomogNCPoly d (orderedSymPoly F n d) := by
  classical
  unfold orderedSymPoly
  refine isHomogNCPoly_sum _ _ fun s _ => ?_
  split_ifs
  · simpa using isHomogNCPoly_ncMonomial (F := F) (List.ofFn s) 1
  · exact isHomogNCPoly_zero d

/-- `orderedSymPrefix F n n d` equals `orderedSymPoly F n d`. -/
theorem orderedSymPrefix_eq_orderedSymPoly (F : Type*) [Semiring F] (n d : Nat) :
    orderedSymPrefix F n n d = orderedSymPoly F n d := by
  classical
  unfold orderedSymPrefix orderedSymPoly
  refine Finset.sum_congr rfl fun s _ => ?_
  have hlt : ∀ a : Fin d, (s a).val < n := fun a => (s a).isLt
  simp [hlt]

/-- Exact monomial coefficient formula for `orderedSymPrefix F n m d`. -/
theorem ncCoeff_orderedSymPrefix {F : Type*} [Semiring F] (n m d : Nat) (w : List (Fin n)) :
    ncCoeff w (orderedSymPrefix F n m d) =
      if w.length = d ∧ w.Pairwise (· < ·) ∧ (∀ x ∈ w, x.val < m) then 1 else 0 := by
  classical
  unfold orderedSymPrefix
  rw [ncCoeff_sum]
  by_cases hw : w.length = d ∧ w.Pairwise (· < ·) ∧ (∀ x ∈ w, x.val < m)
  · rw [ite_eq_left_iff.mpr fun h => absurd hw h]
    let s₀ : Fin d → Fin n := fun i => w[i.val]'(by rw [hw.1]; exact i.isLt)
    have hof : List.ofFn s₀ = w := List.ext_getElem (by simp [hw.1]) fun i hi1 hi2 => by simp [s₀]
    have hs1 : StrictMono s₀ := fun a b hab => by
      have hp := List.pairwise_iff_getElem.mp hw.2.1 a.val b.val
        (by rw [hw.1]; exact a.isLt) (by rw [hw.1]; exact b.isLt) hab
      exact hp
    have hs2 : ∀ a : Fin d, (s₀ a).val < m := fun a => hw.2.2 _ (List.getElem_mem _)
    have hs₀ : StrictMono s₀ ∧ ∀ a : Fin d, (s₀ a).val < m := ⟨hs1, hs2⟩
    rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left_iff.mpr fun h => absurd hs₀ h, hof, ncCoeff_ncMonomial]
      exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · intro s _ hs
      split_ifs with hcond
      · rw [ncCoeff_ncMonomial]
        exact ite_eq_right_iff.mpr fun hof_eq =>
          absurd (List.ofFn_inj.mp (hof_eq.trans hof.symm)) hs
      · exact ncCoeff_zero _
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hw, ↓reduceIte]
    apply Finset.sum_eq_zero; intro s _
    split_ifs with hcond
    · rw [ncCoeff_ncMonomial]
      refine ite_eq_right_iff.mpr fun hof_eq => ?_
      exfalso; apply hw
      refine ⟨by rw [← hof_eq, List.length_ofFn], ?_, ?_⟩
      · rw [← hof_eq, List.pairwise_ofFn]; exact hcond.1
      · intro x hx
        rw [← hof_eq, List.mem_ofFn] at hx
        rcases hx with ⟨a, rfl⟩
        exact hcond.2 a
    · exact ncCoeff_zero _

/-- Exact monomial coefficient formula for `orderedSymPoly F n d`. -/
theorem ncCoeff_orderedSymPoly {F : Type*} [Semiring F] (n d : Nat) (w : List (Fin n)) :
    ncCoeff w (orderedSymPoly F n d) =
      if w.length = d ∧ w.Pairwise (· < ·) then 1 else 0 := by
  rw [← orderedSymPrefix_eq_orderedSymPoly F n d, ncCoeff_orderedSymPrefix]
  simp

/-- `orderedSymPrefix F n m 0 = 1`. -/
theorem orderedSymPrefix_zero_deg (F : Type*) [Semiring F] (n m : Nat) :
    orderedSymPrefix F n m 0 = 1 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_orderedSymPrefix, ← ncConst_one, ncCoeff_ncConst]
  cases w with
  | nil => simp
  | cons a t => simp

/-- `orderedSymPrefix F n 0 d = 0` whenever `0 < d`. -/
theorem orderedSymPrefix_zero_var (F : Type*) [Semiring F] (n : Nat) {d : Nat} (hd : 0 < d) :
    orderedSymPrefix F n 0 d = 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_orderedSymPrefix, ncCoeff_zero]
  refine ite_eq_right_iff.mpr fun ⟨hlen, _, hlt⟩ => ?_
  have hne : w ≠ [] := fun h => by subst h; simp at hlen; omega
  rcases List.exists_cons_of_ne_nil hne with ⟨a, _, rfl⟩
  have h0 := hlt a (by simp)
  omega

/-- Right-append coefficient rule for `f * ncVar F v`: empty word gives `0`. -/
private theorem ncCoeff_mul_ncVar_nil {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (v : Fin n) :
    ncCoeff [] (f * ncVar F v) = 0 := by
  rw [ncCoeff_mul]
  simp [ncCoeff_ncVar]

/-- Right-append coefficient rule for `f * ncVar F v`: non-empty word `u ++ [a]`. -/
private theorem ncCoeff_mul_ncVar_append {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (v a : Fin n) (u : List (Fin n)) :
    ncCoeff (u ++ [a]) (f * ncVar F v) = if a = v then ncCoeff u f else 0 := by
  rw [ncCoeff_mul]
  have hlen : (u ++ [a]).length = u.length + 1 := by simp
  rw [Finset.sum_eq_single ⟨u.length, by rw [hlen]; omega⟩]
  · simp only [List.take_left, List.drop_left, ncCoeff_ncVar]
    by_cases hav : a = v
    · subst hav; simp
    · simp [hav]
  · intro j _ hj
    have hj_ne : j.val ≠ u.length := fun h => hj (Fin.ext h)
    have hdrop : (u ++ [a]).drop j.val ≠ [v] := by
      intro hd
      have hl := congrArg List.length hd
      simp only [List.length_drop, List.length_append, List.length_singleton] at hl
      have hjlt : j.val < u.length + 2 := Nat.lt_of_lt_of_eq j.isLt (by rw [hlen])
      omega
    simp [ncCoeff_ncVar, hdrop]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Pascal recurrence for ordered symmetric polynomials:
`OS_{m+1}^{d+1} = OS_m^d * x_m + OS_m^{d+1}` whenever `m < n`. -/
theorem orderedSymPrefix_succ (F : Type*) [Semiring F] {n m d : Nat} (hm : m < n) :
    orderedSymPrefix F n (m + 1) (d + 1) =
      orderedSymPrefix F n m d * ncVar F ⟨m, hm⟩ + orderedSymPrefix F n m (d + 1) := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_add, ncCoeff_orderedSymPrefix, ncCoeff_orderedSymPrefix]
  induction w using List.reverseRecOn with
  | nil =>
      rw [ncCoeff_mul_ncVar_nil]
      simp
  | append_singleton u a _ =>
      rw [ncCoeff_mul_ncVar_append, ncCoeff_orderedSymPrefix]
      have hlen_u : (u ++ [a]).length = u.length + 1 := by simp
      have hpair_u : (u ++ [a]).Pairwise (· < ·) ↔ u.Pairwise (· < ·) ∧ ∀ x ∈ u, x < a := by
        rw [List.pairwise_append]
        simp
      by_cases ham : a.val = m
      · have ha_eq : a = ⟨m, hm⟩ := Fin.ext ham
        have hn_lt : ¬ (∀ x ∈ u ++ [a], x.val < m) := fun h => by
          have := h a (by simp)
          omega
        have hr0 : ¬ ((u ++ [a]).length = d + 1 ∧
            (u ++ [a]).Pairwise (· < ·) ∧ ∀ x ∈ u ++ [a], x.val < m) := fun ⟨_, _, h⟩ => hn_lt h
        rw [ite_eq_left_iff.mpr (fun h => absurd ha_eq h)]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr0), add_zero]
        by_cases hcond : u.length = d ∧ u.Pairwise (· < ·) ∧ ∀ x ∈ u, x.val < m
        · have hleft : (u ++ [a]).length = d + 1 ∧
              (u ++ [a]).Pairwise (· < ·) ∧ ∀ x ∈ u ++ [a], x.val < m + 1 := by
            refine ⟨by simp [hcond.1], hpair_u.mpr ⟨hcond.2.1, fun x hx => ?_⟩, ?_⟩
            · show x.val < a.val; rw [ham]; exact hcond.2.2 x hx
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact Nat.lt_trans (hcond.2.2 x hx) (Nat.lt_succ_self m)
              · omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hleft h),
            ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        · have hnot : ¬ ((u ++ [a]).length = d + 1 ∧
              (u ++ [a]).Pairwise (· < ·) ∧ ∀ x ∈ u ++ [a], x.val < m + 1) := by
            intro ⟨h1, h2, _⟩
            apply hcond
            have h2' := hpair_u.mp h2
            refine ⟨by simp at h1; omega, h2'.1, fun x hx => ?_⟩
            have hlt_a : x.val < a.val := h2'.2 x hx
            omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
            ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      · have ha_ne : a ≠ ⟨m, hm⟩ := fun h => ham (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h ha_ne), zero_add]
        by_cases halt : a.val < m
        · have hiff : ((u ++ [a]).length = d + 1 ∧ (u ++ [a]).Pairwise (· < ·) ∧
              ∀ x ∈ u ++ [a], x.val < m + 1) ↔
              ((u ++ [a]).length = d + 1 ∧ (u ++ [a]).Pairwise (· < ·) ∧
              ∀ x ∈ u ++ [a], x.val < m) := by
            constructor
            · intro ⟨h1, h2, _⟩
              refine ⟨h1, h2, fun x hx => ?_⟩
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · have hlt_a : x.val < a.val := (hpair_u.mp h2).2 x hx
                omega
              · exact halt
            · intro ⟨h1, h2, h3⟩
              exact ⟨h1, h2, fun x hx => Nat.lt_trans (h3 x hx) (Nat.lt_succ_self m)⟩
          by_cases hR : (u ++ [a]).length = d + 1 ∧ (u ++ [a]).Pairwise (· < ·) ∧
              ∀ x ∈ u ++ [a], x.val < m
          · have hL := hiff.mpr hR
            rw [ite_eq_left_iff.mpr (fun h => absurd hL h),
              ite_eq_left_iff.mpr (fun h => absurd hR h)]
          · have hL : ¬ ((u ++ [a]).length = d + 1 ∧ (u ++ [a]).Pairwise (· < ·) ∧
                ∀ x ∈ u ++ [a], x.val < m + 1) := fun h => hR (hiff.mp h)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hL),
              ite_eq_right_iff.mpr (fun h => absurd h hR)]
        · have hn1 : ¬ ((u ++ [a]).length = d + 1 ∧ (u ++ [a]).Pairwise (· < ·) ∧
              ∀ x ∈ u ++ [a], x.val < m + 1) := fun ⟨_, _, h⟩ => by
            have := h a (by simp); omega
          have hn2 : ¬ ((u ++ [a]).length = d + 1 ∧ (u ++ [a]).Pairwise (· < ·) ∧
              ∀ x ∈ u ++ [a], x.val < m) := fun ⟨_, _, h⟩ => by
            have := h a (by simp); omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hn1),
            ite_eq_right_iff.mpr (fun h => absurd h hn2)]

/-- At degree `d = 2`, `orderedSymPoly F n 2` agrees with `orderedSym2 F n`. -/
theorem orderedSymPoly_deg2_eq_orderedSym2 (F : Type*) [Semiring F] (n : Nat) :
    orderedSymPoly F n 2 = orderedSym2 F n := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_orderedSymPoly]
  unfold orderedSym2
  rw [ncCoeff_sum]
  simp_rw [ncCoeff_sum]
  by_cases hw : w.length = 2 ∧ w.Pairwise (· < ·)
  · simp only [hw]
    have ha : 0 < w.length := by omega
    have hb : 1 < w.length := by omega
    let a := w[0]'ha
    let b := w[1]'hb
    have hw_eq : w = [a, b] := List.ext_getElem (by simp [hw.1]) fun t ht1 ht2 => by
      have ht' : t < 2 := by simpa using ht2
      cases t with
      | zero => rfl
      | succ t =>
          have ht0 : t = 0 := by omega
          subst ht0; rfl
    have hab : a.val < b.val := by
      have hp := List.pairwise_iff_getElem.mp hw.2 0 1 ha hb (by omega)
      exact hp
    rw [eq_comm]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [hab, ↓reduceIte]
        change ncCoeff w (ncMonomial [a] 1 * ncMonomial [b] 1) = 1
        rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, ← hw_eq, ncCoeff_ncMonomial]
        simp
      · intro j _ hjb
        split_ifs
        · change ncCoeff w (ncMonomial [a] 1 * ncMonomial [j] 1) = 0
          rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, hw_eq, ncCoeff_ncMonomial]
          exact ite_eq_right_iff.mpr fun h =>
            absurd (Fin.ext (congrArg Fin.val (List.cons.inj (List.cons.inj h).2).1.symm)) hjb.symm
        · exact ncCoeff_zero _
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hia
      apply Finset.sum_eq_zero; intro j _
      split_ifs
      · change ncCoeff w (ncMonomial [i] 1 * ncMonomial [j] 1) = 0
        rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, hw_eq, ncCoeff_ncMonomial]
        exact ite_eq_right_iff.mpr fun h =>
          absurd (Fin.ext (congrArg Fin.val (List.cons.inj h).1.symm)) hia.symm
      · exact ncCoeff_zero _
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hw]
    symm
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    split_ifs with hij
    · change ncCoeff w (ncMonomial [i] 1 * ncMonomial [j] 1) = 0
      rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, ncCoeff_ncMonomial]
      exact ite_eq_right_iff.mpr fun h => by
        exfalso; apply hw
        rw [← h]
        refine ⟨rfl, List.pairwise_cons.mpr ⟨fun x hx => by
          simp at hx; subst hx; exact hij, List.pairwise_singleton _ _⟩⟩
    · exact ncCoeff_zero _

/-- Exact monomial coefficient formula for the first-position derivative `∂_u (OS_n^{k+1})`. -/
theorem ncCoeff_firstDeriv_orderedSymPoly {F : Type*} [Semiring F] (n k : Nat)
    (u : Fin n) (w : List (Fin n)) :
    ncCoeff w (firstDeriv u (orderedSymPoly F n (k + 1))) =
      if w.length = k ∧ w.Pairwise (· < ·) ∧ (∀ x ∈ w, u < x) then 1 else 0 := by
  rw [ncCoeff_firstDeriv, ncCoeff_orderedSymPoly]
  have hlen : (u :: w).length = k + 1 ↔ w.length = k := by simp
  have hpair : (u :: w).Pairwise (· < ·) ↔ (∀ x ∈ w, u < x) ∧ w.Pairwise (· < ·) :=
    List.pairwise_cons
  by_cases h1 : w.length = k ∧ w.Pairwise (· < ·) ∧ ∀ x ∈ w, u < x
  · have h2 : (u :: w).length = k + 1 ∧ (u :: w).Pairwise (· < ·) :=
      ⟨hlen.mpr h1.1, hpair.mpr ⟨h1.2.2, h1.2.1⟩⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
  · have h2 : ¬ ((u :: w).length = k + 1 ∧ (u :: w).Pairwise (· < ·)) := fun ⟨hl, hp⟩ => by
      have hp' := hpair.mp hp
      exact h1 ⟨hlen.mp hl, hp'.2, hp'.1⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2)]

/-- `firstDeriv u (orderedSymPoly F n (k + 1))` is homogeneous of degree `k`. -/
theorem firstDeriv_orderedSymPoly_isHomog {F : Type*} [Semiring F] (n k : Nat) (u : Fin n) :
    IsHomogNCPoly k (firstDeriv u (orderedSymPoly F n (k + 1))) := by
  intro w hw
  rw [ncCoeff_firstDeriv_orderedSymPoly] at hw
  by_cases h : w.length = k ∧ w.Pairwise (· < ·) ∧ ∀ x ∈ w, u < x
  · exact h.1
  · simp [h] at hw

/-! ## Section 2: Homogeneous Quadratic Lower Bounds (`Remark 13`, `Theorem 14`, `Theorem 3`) -/

/-- **CH '23 Remark 13 (`remark13_orderedSymPoly_deg2_lb`):**
Over every field `F` and `n ≥ 2`, any homogeneous DAG computing `OS_n^2` satisfies
`n - 1 ≤ C.nonScalarSize`. -/
theorem remark13_orderedSymPoly_deg2_lb {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n)
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (orderedSymPoly F n 2)) :
    n - 1 ≤ C.nonScalarSize := by
  rw [orderedSymPoly_deg2_eq_orderedSym2] at hcomp
  exact orderedSym2_nonScalarSize_lb hn C hWF hHom hcomp

/-- Direct bridge of Remark 13 to live `HWY.HomogNCCircuit` circuits. -/
theorem remark13_orderedSymPoly_homogNCCircuit_lb {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n)
    (C : HomogNCCircuit F n 2) (hev : C.toNCCircuit.evalOut = orderedSymPoly F n 2) :
    n - 1 ≤ NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit := by
  have hcomp : (NCArithDAG.ofNCCircuit C.toNCCircuit).Computes (orderedSymPoly F n 2) := by
    simpa [hev] using NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit
  exact remark13_orderedSymPoly_deg2_lb hn (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit)
    (ofNCCircuit_homog_isHomogCircuit C) hcomp

/-- Pigeonhole gap lemma along any strictly increasing `Fin n` word:
if `w.Pairwise (· < ·)` and `p ≤ q < w.length`, then `w[p].val + (q - p) ≤ w[q].val`. -/
private theorem pairwise_lt_idx_le {n : Nat} :
    ∀ (w : List (Fin n)), w.Pairwise (· < ·) →
      ∀ (p q : Nat) (hpq : p ≤ q) (hq : q < w.length),
        (w[p]'(Nat.lt_of_le_of_lt hpq hq)).val + (q - p) ≤ (w[q]'hq).val := by
  intro w hw p q
  induction q with
  | zero =>
      intro hpq hq
      have hp0 : p = 0 := by omega
      subst hp0
      simp
  | succ q ih =>
      intro hpq hq
      by_cases hp_eq : p = q + 1
      · subst hp_eq; simp
      · have hpq' : p ≤ q := by omega
        have hq' : q < w.length := by omega
        have hIH := ih hpq' hq'
        have hstep : w[q]'hq' < w[q + 1]'hq :=
          List.pairwise_iff_getElem.mp hw q (q + 1) hq' hq (Nat.lt_succ_self q)
        have hstep' : (w[q]'hq').val < (w[q + 1]'hq).val := hstep
        omega

/-- **CH '23 Theorem 14 (`thm14_orderedSymPoly_lb`, `[CH23-E4]`):**
Over **every** field `F` (arbitrary characteristic, including `𝔽₂`) and any `1 < k < n`, every
homogeneous DAG computing `OS_n^{k+1}` satisfies `(n - k) * (k - 1) ≤ 2 * C.nonScalarSize`. -/
theorem thm14_orderedSymPoly_lb {F : Type*} [Field F] {n k : Nat}
    (hk1 : 1 < k) (hkn : k < n)
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (orderedSymPoly F n (k + 1))) :
    (n - k) * (k - 1) ≤ 2 * C.nonScalarSize := by
  classical
  obtain ⟨v₀, hv₀, hfv₀⟩ := hcomp
  obtain ⟨C', outs, hWF', hHom', _, hns', hderiv⟩ :=
    lemma11_homog_firstDeriv C hWF hHom v₀ hv₀
  rw [hfv₀] at hderiv
  let q (u : Fin n) : NCPoly F n := firstDeriv u (orderedSymPoly F n (k + 1))
  have hq_hom : ∀ u : Fin n, IsHomogNCPoly k (q u) := firstDeriv_orderedSymPoly_isHomog n k
  have hcomp' : C'.ComputesFamily q := fun u => ⟨outs u, (hderiv u).1, (hderiv u).2⟩
  have h6 := lemma6_homog_mu_le 2 (le_refl 2) C' hWF' hHom' (fun _ => k) q hq_hom hcomp'
  simp only [Nat.reduceSub, Nat.one_mul] at h6
  let mcnt := (n - k) * (k - 1)
  have hnk_pos : 0 < n - k := by omega
  have hkm1_pos : 0 < k - 1 := by omega
  let decJ (p : Fin mcnt) : Nat := (k - 2) - p.val / (n - k)
  let decI (p : Fin mcnt) : Nat := p.val % (n - k)
  have hdiv_lt : ∀ p : Fin mcnt, p.val / (n - k) < k - 1 := fun p =>
    Nat.div_lt_of_lt_mul p.isLt
  have hj_le : ∀ p : Fin mcnt, decJ p + 2 ≤ k := fun p => by
    dsimp only [decJ]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) 2) (by omega)
  have hj_lt : ∀ p : Fin mcnt, decJ p < k - 1 := fun p => by
    dsimp only [decJ]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have hi_lt : ∀ p : Fin mcnt, decI p < n - k := fun p => by
    dsimp only [decI]; exact Nat.mod_lt _ hnk_pos
  let uFin (p : Fin mcnt) : Fin n := ⟨decI p, by have := hi_lt p; omega⟩
  let g (p : Fin mcnt) : NCPoly F n :=
    intervalProj (decJ p) (decJ p + 2) (q (uFin p))
  let w (p : Fin mcnt) : List (Fin n) :=
    [⟨decI p + decJ p + 1, by have := hi_lt p; have := hj_le p; omega⟩,
     ⟨(n - k) + decJ p + 1, by have := hj_le p; omega⟩]
  have hcoeff_eval : ∀ (p p₀ : Fin mcnt),
      ncCoeff (w p₀) (g p) =
        ∑ m ∈ (q (uFin p)).coeff.support,
          if ((FreeMonoid.toList m).drop (decJ p)).take 2 = w p₀ then 1 else 0 := by
    intro p p₀
    dsimp only [g]
    unfold intervalProj
    change ncCoeff (w p₀) (∑ m ∈ (q (uFin p)).coeff.support,
      ncMonomial (((FreeMonoid.toList m).drop (decJ p)).take ((decJ p + 2) - decJ p))
        ((q (uFin p)).coeff m)) = _
    rw [ncCoeff_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.add_sub_cancel_left, ncCoeff_ncMonomial]
    have hcoeff1 : (q (uFin p)).coeff m = 1 := by
      have hm_supp := Finsupp.mem_support_iff.mp hm
      change ncCoeff (FreeMonoid.toList m) (q (uFin p)) ≠ 0 at hm_supp
      dsimp only [q] at hm_supp ⊢
      change ncCoeff (FreeMonoid.toList m) (firstDeriv (uFin p) (orderedSymPoly F n (k + 1))) = 1
      rw [ncCoeff_firstDeriv_orderedSymPoly] at hm_supp ⊢
      exact ite_eq_left_iff.mpr fun h => False.elim (hm_supp (by simp [h]))
    rw [hcoeff1]
  have hm_prop : ∀ (p : Fin mcnt) (m : FreeMonoid (Fin n)),
      m ∈ (q (uFin p)).coeff.support →
      (FreeMonoid.toList m).length = k ∧ (FreeMonoid.toList m).Pairwise (· < ·) ∧
        ∀ x ∈ FreeMonoid.toList m, decI p < x.val := by
    intro p m hm
    have hm_supp := Finsupp.mem_support_iff.mp hm
    change ncCoeff (FreeMonoid.toList m) (q (uFin p)) ≠ 0 at hm_supp
    dsimp only [q] at hm_supp
    rw [ncCoeff_firstDeriv_orderedSymPoly] at hm_supp
    split_ifs at hm_supp with hcond
    · exact ⟨hcond.1, hcond.2.1, fun x hx => hcond.2.2 x hx⟩
    · exact absurd rfl hm_supp
  have hmatch_entries : ∀ (p p₀ : Fin mcnt) (u : List (Fin n)) (hulen : u.length = k),
      (u.drop (decJ p)).take 2 = w p₀ →
      (u[decJ p]'(by have := hj_le p; omega)).val = decI p₀ + decJ p₀ + 1 ∧
      (u[decJ p + 1]'(by have := hj_le p; omega)).val = (n - k) + decJ p₀ + 1 := by
    intro p p₀ u hulen htake
    have hj := hj_le p
    have hu0 : decJ p + 0 < u.length := by omega
    have hu1 : decJ p + 1 < u.length := by omega
    have h0 := congrArg (fun l => l[0]?) htake
    have h1 := congrArg (fun l => l[1]?) htake
    rw [List.getElem?_take] at h0 h1
    rw [List.getElem?_drop, List.getElem?_eq_getElem hu0] at h0
    rw [List.getElem?_drop, List.getElem?_eq_getElem hu1] at h1
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero] at h0
    simp only [show 1 < 2 by decide, ↓reduceIte] at h1
    dsimp only [w] at h0 h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    exact ⟨congrArg Fin.val h0, congrArg Fin.val h1⟩
  have hind : LinearIndependent F g := by
    refine linearIndependent_of_triangularWord g w ?_ ?_
    · intro p
      rw [hcoeff_eval p p]
      have hip := hi_lt p
      have hjp := hj_le p
      let mVal (r : Nat) : Nat :=
        if r < decJ p then decI p + 1 + r
        else if r = decJ p then decI p + decJ p + 1
        else (n - k) + r
      have hmVal_lt : ∀ r : Fin k, mVal r.val < n := fun r => by
        dsimp only [mVal]
        split_ifs <;> have := r.isLt <;> omega
      let mList : List (Fin n) := List.ofFn fun r : Fin k => ⟨mVal r.val, hmVal_lt r⟩
      let m₀ : FreeMonoid (Fin n) := FreeMonoid.ofList mList
      have hm₀_supp : m₀ ∈ (q (uFin p)).coeff.support := by
        rw [Finsupp.mem_support_iff]
        change ncCoeff mList (q (uFin p)) ≠ 0
        dsimp only [q]
        rw [ncCoeff_firstDeriv_orderedSymPoly]
        have hlen : mList.length = k := by simp [mList]
        have hpair : mList.Pairwise (· < ·) := by
          rw [List.pairwise_ofFn]
          intro r₁ r₂ hr
          show mVal r₁.val < mVal r₂.val
          dsimp only [mVal]
          split_ifs <;> omega
        have hgt : ∀ x ∈ mList, uFin p < x := by
          intro x hx
          rw [List.mem_ofFn] at hx
          rcases hx with ⟨r, rfl⟩
          show decI p < mVal r.val
          dsimp only [mVal]
          split_ifs <;> omega
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hlen, hpair, hgt⟩ h]
        exact one_ne_zero
      have hm₀_take : ((FreeMonoid.toList m₀).drop (decJ p)).take 2 = w p := by
        change (mList.drop (decJ p)).take 2 = w p
        apply List.ext_getElem
        · simp [mList, w]; omega
        · intro t ht1 ht2
          have ht' : t < 2 := by simpa [w] using ht2
          rw [List.getElem_take, List.getElem_drop]
          simp only [mList, List.getElem_ofFn, w]
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · apply Fin.ext; dsimp [mVal]; split_ifs <;> omega
          · apply Fin.ext; dsimp [mVal]; split_ifs <;> omega
      rw [Finset.sum_eq_single m₀]
      · simp [hm₀_take]
      · intro m hm hmne
        refine ite_eq_right_iff.mpr fun hmtake => by
          exfalso; apply hmne
          obtain ⟨hmlen, hmpair, hmgt⟩ := hm_prop p m hm
          obtain ⟨hm_j, hm_j1⟩ := hmatch_entries p p (FreeMonoid.toList m) hmlen hmtake
          apply FreeMonoid.toList.injective
          change FreeMonoid.toList m = mList
          apply List.ext_getElem (by rw [hmlen]; simp [mList])
          intro r hr1 hr2
          apply Fin.ext
          simp only [mList, List.getElem_ofFn]
          by_cases hr_lt : r < decJ p
          · have hlow := pairwise_lt_idx_le _ hmpair 0 r (Nat.zero_le r) hr1
            have h0gt : decI p < ((FreeMonoid.toList m)[0]'(by omega)).val :=
              hmgt _ (List.getElem_mem _)
            have hhi := pairwise_lt_idx_le _ hmpair r (decJ p) (by omega) (by omega)
            dsimp only [mVal]
            simp only [hr_lt, ↓reduceIte]
            omega
          · by_cases hr_eq : r = decJ p
            · subst hr_eq
              dsimp only [mVal]
              simp only [Nat.lt_irrefl, ↓reduceIte]
              omega
            · by_cases hr_j1 : r = decJ p + 1
              · subst hr_j1
                dsimp only [mVal]
                simp only [show ¬ (decJ p + 1 < decJ p) by omega,
                  show ¬ (decJ p + 1 = decJ p) by omega, ↓reduceIte]
                omega
              · have hlow := pairwise_lt_idx_le _ hmpair (decJ p + 1) r (by omega) hr1
                have hhi := pairwise_lt_idx_le _ hmpair r (k - 1) (by omega) (by omega)
                have hklt : ((FreeMonoid.toList m)[k - 1]'(by omega)).val < n :=
                  (FreeMonoid.toList m)[k - 1].isLt
                dsimp only [mVal]
                simp only [hr_lt, hr_eq, ↓reduceIte]
                omega
      · intro hnot; exact absurd hm₀_supp hnot
    · intro p₀ p hp
      rw [hcoeff_eval p p₀]
      apply Finset.sum_eq_zero; intro m hm
      refine ite_eq_right_iff.mpr fun hmtake => by
        exfalso
        obtain ⟨hmlen, hmpair, hmgt⟩ := hm_prop p m hm
        obtain ⟨hm_j, hm_j1⟩ := hmatch_entries p p₀ (FreeMonoid.toList m) hmlen hmtake
        have hp_lt : p₀.val < p.val := hp
        have hdiv_le : p₀.val / (n - k) ≤ p.val / (n - k) :=
          Nat.div_le_div_right (Nat.le_of_lt hp_lt)
        by_cases hdiv_eq : p₀.val / (n - k) = p.val / (n - k)
        · have hj_eq : decJ p = decJ p₀ := by simp [decJ, hdiv_eq]
          have hi_lt_i : decI p₀ < decI p := by
            dsimp only [decI]
            have h1 := Nat.div_add_mod p₀.val (n - k)
            have h2 := Nat.div_add_mod p.val (n - k)
            rw [hdiv_eq] at h1
            omega
          have hlow := pairwise_lt_idx_le _ hmpair 0 (decJ p) (Nat.zero_le _) (by have := hj_le p; omega)
          have h0gt : decI p < ((FreeMonoid.toList m)[0]'(by omega)).val :=
            hmgt _ (List.getElem_mem _)
          omega
        · have hj_lt_j0 : decJ p < decJ p₀ := by
            have := hdiv_lt p
            have := hdiv_lt p₀
            dsimp only [decJ]
            omega
          have hhi := pairwise_lt_idx_le _ hmpair (decJ p + 1) (k - 1)
            (by have := hj_le p; omega) (by omega)
          have hklt : ((FreeMonoid.toList m)[k - 1]'(by omega)).val < n :=
            (FreeMonoid.toList m)[k - 1].isLt
          omega
  have hsub : ∀ p : Fin mcnt,
      g p ∈ ((⨆ u : Fin n, polyIntervalSpan 2 k (q u) : Submodule F (NCPoly F n)) :
        Set (NCPoly F n)) := by
    intro p
    refine SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem ⟨decI p, by have := hi_lt p; omega⟩ ?_)
    apply Submodule.subset_span
    unfold polyIntervalSet
    have h2k : 2 ≤ k := by omega
    simp only [h2k, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    exact ⟨decJ p, by have := hj_lt p; omega, rfl⟩
  have hspan : mcnt ≤ muFamily 2 (fun _ => k) q := by
    unfold muFamily
    let allS : Set (NCPoly F n) :=
      ⋃ u : Fin n, (polyIntervalSet 2 k (q u) : Set (NCPoly F n))
    have hall_eq : (⨆ u : Fin n, polyIntervalSpan 2 k (q u)) = Submodule.span F allS := by
      unfold polyIntervalSpan
      rw [Submodule.span_iUnion]
    rw [hall_eq]
    have hsub_sp : Submodule.span F (Set.range g) ≤ Submodule.span F allS := by
      rw [← hall_eq, Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hsub p
    have hfin : Module.Finite F ↥(Submodule.span F allS) :=
      Module.Finite.span_of_finite F
        (Set.finite_iUnion fun u => (polyIntervalSet 2 k (q u)).finite_toSet)
    have hcard := (finrank_span_eq_card hind).symm
    rw [Fintype.card_fin] at hcard
    exact le_trans hcard.le (Submodule.finrank_mono hsub_sp)
  exact le_trans (le_trans hspan h6) hns'

/-- Direct bridge of Theorem 14 to live `HWY.HomogNCCircuit` circuits. -/
theorem thm14_orderedSymPoly_homogNCCircuit_lb {F : Type*} [Field F] {n k : Nat}
    (hk1 : 1 < k) (hkn : k < n) (C : HomogNCCircuit F n (k + 1))
    (hev : C.toNCCircuit.evalOut = orderedSymPoly F n (k + 1)) :
    (n - k) * (k - 1) ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit := by
  have hcomp : (NCArithDAG.ofNCCircuit C.toNCCircuit).Computes (orderedSymPoly F n (k + 1)) := by
    simpa [hev] using NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit
  exact thm14_orderedSymPoly_lb hk1 hkn (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit)
    (ofNCCircuit_homog_isHomogCircuit C) hcomp

/-- **CH '23 Theorem 3 (`thm3_orderedSymPoly_lb`):**
For every field `F`, `2 ≤ d`, and `2 * d ≤ n`, any homogeneous DAG computing `OS_n^d` satisfies:
- at `d = 2`: `n - 1 ≤ C.nonScalarSize`;
- at `3 ≤ d`: `(n - (d - 1)) * (d - 2) ≤ 2 * C.nonScalarSize`. -/
theorem thm3_orderedSymPoly_lb {F : Type*} [Field F] {n d : Nat}
    (hd : 2 ≤ d) (hdn : 2 * d ≤ n)
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (orderedSymPoly F n d)) :
    (d = 2 → n - 1 ≤ C.nonScalarSize) ∧
    (3 ≤ d → (n - (d - 1)) * (d - 2) ≤ 2 * C.nonScalarSize) := by
  refine ⟨fun hd2 => ?_, fun hd3 => ?_⟩
  · subst hd2
    exact remark13_orderedSymPoly_deg2_lb (by omega) C hWF hHom hcomp
  · have hcomp' : C.Computes (orderedSymPoly F n ((d - 1) + 1)) := by
      simpa [show (d - 1) + 1 = d by omega] using hcomp
    exact thm14_orderedSymPoly_lb (by omega) (by omega) C hWF hHom hcomp'

/-- **Central Ordered Symmetric Polynomial Quadratic Lower Bound (`thm3_central_orderedSymPoly_quadratic_lb`):**
For every field `F` and `n ≥ 4`, any homogeneous DAG computing `OS_n^{n / 2}` satisfies
`n * n ≤ 20 * C.nonScalarSize` (`Ω(n^2)`). -/
theorem thm3_central_orderedSymPoly_quadratic_lb {F : Type*} [Field F] {n : Nat} (hn : 4 ≤ n)
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (orderedSymPoly F n (n / 2))) :
    n * n ≤ 20 * C.nonScalarSize := by
  set d := n / 2
  have h2d : 2 * d ≤ n := Nat.mul_div_le n 2
  have hd2 : 2 ≤ d := by omega
  have h3 := thm3_orderedSymPoly_lb hd2 h2d C hWF hHom hcomp
  by_cases hd_eq2 : d = 2
  · have hns := h3.1 hd_eq2
    have hn_le5 : n ≤ 5 := by omega
    have hns_lb : 3 ≤ C.nonScalarSize := by omega
    have h25 : n * n ≤ 25 := by nlinarith
    omega
  · have hd3 : 3 ≤ d := by omega
    have hns := h3.2 hd3
    by_cases hd_eq3 : d = 3
    · rw [hd_eq3] at hns
      rcases (by omega : n = 6 ∨ n = 7) with rfl | rfl
      · have hns2 : 2 ≤ C.nonScalarSize := by omega
        omega
      · have hns3 : 3 ≤ C.nonScalarSize := by omega
        omega
    · have hd4 : 4 ≤ d := by omega
      have hn_le : n ≤ 2 * d + 1 := by omega
      have hmul_lb : (d + 1) * (d - 2) ≤ (n - (d - 1)) * (d - 2) :=
        Nat.mul_le_mul_right (d - 2) (by omega)
      have hprod : n * n ≤ 10 * ((d + 1) * (d - 2)) := by
        zify [show 2 ≤ d by omega]
        nlinarith
      omega

/-- Direct bridge of central Theorem 3 (`Ω(n^2)`) to live `HWY.HomogNCCircuit` circuits. -/
theorem thm3_central_orderedSymPoly_homogNCCircuit_lb {F : Type*} [Field F] {n : Nat}
    (hn : 4 ≤ n) (C : HomogNCCircuit F n (n / 2))
    (hev : C.toNCCircuit.evalOut = orderedSymPoly F n (n / 2)) :
    n * n ≤ 20 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit := by
  have hcomp : (NCArithDAG.ofNCCircuit C.toNCCircuit).Computes (orderedSymPoly F n (n / 2)) := by
    simpa [hev] using NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit
  exact thm3_central_orderedSymPoly_quadratic_lb hn (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit)
    (ofNCCircuit_homog_isHomogCircuit C) hcomp

/-! ## Section 3: Homogeneous Quadratic DP (`Proposition 4a`) & Homogenization Gap (`Remark 5`) -/

/-- Unified atomic DAG extension appending a single valid flat gate `g` to `D`. -/
private theorem dag_ext_gate {F : Type*} [Semiring F] {n : Nat}
    (D : NCArithDAG F n) (hWF : D.WellFormed = true) (g : NCFlatGate F n)
    (hg : g.valid D.gates.length = true) :
    let D' : NCArithDAG F n := ⟨D.gates ++ [g]⟩
    D'.WellFormed = true ∧
    D'.nonInputSize = D.nonInputSize + (if g.isNonInput then 1 else 0) ∧
    D'.nonScalarSize ≤ D.nonScalarSize + (if g.isNonInput then 1 else 0) ∧
    ((∀ a b, g = .mul a b →
      NCArithDAG.IsConstNCPoly (D.evalWire a) ∨ NCArithDAG.IsConstNCPoly (D.evalWire b)) →
      D'.nonScalarSize = D.nonScalarSize) ∧
    (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
    D.gates.length < D'.gates.length ∧
    D'.evalWire D.gates.length = (match g with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add a b => D.evalWire a + D.evalWire b
      | .mul a b => D.evalWire a * D.evalWire b) := by
  intro D'
  have hwf : D'.WellFormed = true := by
    unfold NCArithDAG.WellFormed at hWF ⊢
    rw [flatGatesValid_append, hWF, Bool.true_and, Nat.zero_add]
    simp [flatGatesValid, hg]
  have hpref : ∀ u < D.gates.length, D'.evalWire u = D.evalWire u :=
    fun u hu => NCArithDAG.evalWire_append_left D.gates [g] hu
  have hev : D'.evalWire D.gates.length = (match g with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add a b => D.evalWire a + D.evalWire b
      | .mul a b => D.evalWire a * D.evalWire b) := by
    have hg? : D'.gates[D.gates.length]? = some g := by simp [D']
    cases g with
    | const c => exact D'.evalWire_const c hg?
    | var i => exact D'.evalWire_var i hg?
    | add a b =>
        have hval : a < D.gates.length ∧ b < D.gates.length := by
          simpa [NCFlatGate.valid] using hg
        rw [D'.evalWire_add hwf hg?, hpref a hval.1, hpref b hval.2]
    | mul a b =>
        have hval : a < D.gates.length ∧ b < D.gates.length := by
          simpa [NCFlatGate.valid] using hg
        rw [D'.evalWire_mul hwf hg?, hpref a hval.1, hpref b hval.2]
  have hni : D'.nonInputSize = D.nonInputSize + (if g.isNonInput then 1 else 0) :=
    NCArithDAG.nonInputSize_append_singleton D g
  have hns_eq := NCArithDAG.nonScalarSize_append_singleton D hWF g hg
  have hns_le : D'.nonScalarSize ≤ D.nonScalarSize + (if g.isNonInput then 1 else 0) := by
    rw [hns_eq]
    cases g <;> by_cases hns : D'.isNonScalarAt D.gates.length
    · exfalso; rcases hns with ⟨_, _, hpq, _⟩; simp [D'] at hpq
    · simp [D', hns]
    · exfalso; rcases hns with ⟨_, _, hpq, _⟩; simp [D'] at hpq
    · simp [D', hns]
    · exfalso; rcases hns with ⟨_, _, hpq, _⟩; simp [D'] at hpq
    · simp [D', hns]
    · simp [D', hns, NCFlatGate.isNonInput]
    · simp [D', hns, NCFlatGate.isNonInput]
  have hns_const :
      ((∀ a b, g = .mul a b →
        NCArithDAG.IsConstNCPoly (D.evalWire a) ∨ NCArithDAG.IsConstNCPoly (D.evalWire b)) →
        D'.nonScalarSize = D.nonScalarSize) := by
    intro hconst
    rw [hns_eq]
    have hnot : ¬ D'.isNonScalarAt D.gates.length := by
      rintro ⟨p, q, hpq, hp, hq⟩
      simp only [D', List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hpq
      subst hpq
      have hval : p < D.gates.length ∧ q < D.gates.length := by
        simpa [NCFlatGate.valid] using hg
      rw [hpref p hval.1] at hp
      rw [hpref q hval.2] at hq
      rcases hconst p q rfl with ha_c | hb_c
      · exact hp ha_c
      · exact hq hb_c
    simp only [D'] at hnot
    simp [hnot]
  exact ⟨hwf, hni, hns_le, hns_const, hpref, by simp [D'], hev⟩

/-- Unified homogeneous preservation under appending a single gate `g`. -/
private theorem isHomog_append_gate {F : Type*} [Semiring F] {n : Nat}
    (D : NCArithDAG F n) (hHom : D.IsHomogCircuit) (g : NCFlatGate F n)
    (hpref : ∀ u < D.gates.length, (⟨D.gates ++ [g]⟩ : NCArithDAG F n).evalWire u =
      D.evalWire u)
    (hnew : IsWHomog (fun _ => 1) ((⟨D.gates ++ [g]⟩ : NCArithDAG F n).evalWire D.gates.length)) :
    (⟨D.gates ++ [g]⟩ : NCArithDAG F n).IsHomogCircuit := fun u hu => by
  simp only [List.length_append, List.length_singleton] at hu
  by_cases hlt : u < D.gates.length
  · rw [hpref u hlt]; exact hHom u hlt
  · have hueq : u = D.gates.length := by omega
    subst hueq; exact hnew

/-- Inner DP row builder computing `OS_{m+1}^d` for `0 ≤ d ≤ t` from `OS_m^0 .. OS_m^n`. -/
private theorem dpRow_exists {F : Type*} [Semiring F] {n m : Nat} (hm : m < n)
    (D : NCArithDAG F n) (hWF : D.WellFormed = true) (hHom : D.IsHomogCircuit)
    (vVar vOne : Nat) (hvVar : vVar < D.gates.length) (hvOne : vOne < D.gates.length)
    (heVar : D.evalWire vVar = ncVar F ⟨m, hm⟩) (heOne : D.evalWire vOne = 1)
    (prev : Fin (n + 1) → Nat)
    (hprev : ∀ d : Fin (n + 1), prev d < D.gates.length ∧ D.evalWire (prev d) = orderedSymPrefix F n m d.val) :
    ∀ t : Nat, t ≤ n →
      ∃ (D' : NCArithDAG F n) (w : Fin (n + 1) → Nat),
        D'.WellFormed = true ∧ D'.IsHomogCircuit ∧
        D'.nonInputSize ≤ D.nonInputSize + 2 * t ∧
        D'.nonScalarSize ≤ D.nonScalarSize + t ∧
        (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
        D.gates.length ≤ D'.gates.length ∧
        (∀ d : Fin (n + 1), d.val ≤ t →
          w d < D'.gates.length ∧ D'.evalWire (w d) = orderedSymPrefix F n (m + 1) d.val) := by
  intro t ht
  induction t with
  | zero =>
      refine ⟨D, fun _ => vOne, hWF, hHom, by simp, by simp, fun _ _ => rfl, le_refl _, fun d hd => ?_⟩
      have hd0 : d.val = 0 := by omega
      refine ⟨hvOne, ?_⟩
      rw [heOne, hd0, orderedSymPrefix_zero_deg]
  | succ t ih =>
      obtain ⟨D1, w1, hWF1, hHom1, hni1, hns1, hpref1, hlen1, hw1⟩ := ih (by omega)
      have hpt : prev ⟨t, by omega⟩ < D1.gates.length := lt_of_lt_of_le (hprev ⟨t, by omega⟩).1 hlen1
      have hpt1 : prev ⟨t + 1, by omega⟩ < D1.gates.length := lt_of_lt_of_le (hprev ⟨t + 1, by omega⟩).1 hlen1
      have hvV1 : vVar < D1.gates.length := lt_of_lt_of_le hvVar hlen1
      have hval2 : (NCFlatGate.mul (F := F) (n := n) (prev ⟨t, by omega⟩) vVar).valid
          D1.gates.length = true := by simp [NCFlatGate.valid, hpt, hvV1]
      obtain ⟨hWF2, hni2, hns2, _, hpref2, hlen2, hev2⟩ := dag_ext_gate D1 hWF1 _ hval2
      dsimp only at hev2
      let D2 : NCArithDAG F n := ⟨D1.gates ++ [.mul (prev ⟨t, by omega⟩) vVar]⟩
      have hHom2 := isHomog_append_gate D1 hHom1 (.mul (prev ⟨t, by omega⟩) vVar) hpref2 (by
        rw [hev2]
        obtain ⟨da, hda⟩ := hHom1 (prev ⟨t, by omega⟩) hpt
        obtain ⟨db, hdb⟩ := hHom1 vVar hvV1
        exact ⟨da + db, isWHomogDeg_mul hda hdb⟩)
      have hvMul : D1.gates.length < D2.gates.length := hlen2
      have hpt1_2 : prev ⟨t + 1, by omega⟩ < D2.gates.length := lt_trans hpt1 hlen2
      have hval3 : (NCFlatGate.add (F := F) (n := n) D1.gates.length
          (prev ⟨t + 1, by omega⟩)).valid D2.gates.length = true := by
        simp [NCFlatGate.valid, hvMul, hpt1_2]
      obtain ⟨hWF3, hni3, hns3, hns3_eq, hpref3, hlen3, hev3⟩ := dag_ext_gate D2 hWF2 _ hval3
      dsimp only at hev3
      have hns3_const : D2.nonScalarSize = D2.nonScalarSize := rfl
      have hns3' : (⟨D2.gates ++ [.add D1.gates.length (prev ⟨t + 1, by omega⟩)]⟩ :
          NCArithDAG F n).nonScalarSize = D2.nonScalarSize :=
        hns3_eq fun a b h => by cases h
      let D3 : NCArithDAG F n := ⟨D2.gates ++ [.add D1.gates.length (prev ⟨t + 1, by omega⟩)]⟩
      have hev_t : D3.evalWire D2.gates.length = orderedSymPrefix F n (m + 1) (t + 1) := by
        rw [hev3, hev2, hpref1 _ (hprev ⟨t, by omega⟩).1, hpref1 _ hvVar,
          (hprev ⟨t, by omega⟩).2, heVar, hpref2 _ hpt1, hpref1 _ (hprev ⟨t + 1, by omega⟩).1,
          (hprev ⟨t + 1, by omega⟩).2, ← orderedSymPrefix_succ F hm]
      have hsum_hom : IsWHomog (fun _ => 1) (D3.evalWire D2.gates.length) := by
        rw [hev_t]
        exact ⟨t + 1, (isWHomogDeg_ones_iff _ _).mpr (orderedSymPrefix_isHomog F n (m + 1) (t + 1))⟩
      have hHom3 := isHomog_append_gate D2 hHom2 _ hpref3 hsum_hom
      let w2 : Fin (n + 1) → Nat := fun d => if d.val = t + 1 then D2.gates.length else w1 d
      refine ⟨D3, w2, hWF3, hHom3, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [D3, D2] at hni2 hni3 ⊢
        simp only [NCFlatGate.isNonInput, ite_true] at hni2 hni3
        omega
      · simp only [D3, D2, NCFlatGate.isNonInput, ite_true] at hns2 hns3' ⊢
        omega
      · intro u hu
        have hu1 : u < D1.gates.length := lt_of_lt_of_le hu hlen1
        have hu2 : u < D2.gates.length := lt_trans hu1 hlen2
        rw [hpref3 u hu2, hpref2 u hu1, hpref1 u hu]
      · exact le_trans hlen1 (le_trans hlen2.le hlen3.le)
      · intro d hd
        dsimp only [w2]
        by_cases hdeq : d.val = t + 1
        · simp only [hdeq, ↓reduceIte]
          exact ⟨hlen3, by simpa [hdeq] using hev_t⟩
        · simp only [hdeq, ↓reduceIte]
          obtain ⟨hwd, hewd⟩ := hw1 d (by omega)
          exact ⟨lt_trans (lt_trans hwd hlen2) hlen3, by
            rw [hpref3 _ (lt_trans hwd hlen2), hpref2 _ hwd, hewd]⟩

/-- Outer DP stage builder computing `OS_m^d` for `0 ≤ d ≤ n`. -/
private theorem dpStage_exists {F : Type*} [Semiring F] (n : Nat) :
    ∀ m : Nat, m ≤ n →
      ∃ (D : NCArithDAG F n) (w : Fin (n + 1) → Nat),
        D.WellFormed = true ∧ D.IsHomogCircuit ∧
        D.nonInputSize ≤ 2 * m * n ∧ D.nonScalarSize ≤ m * n ∧
        (∀ d : Fin (n + 1), w d < D.gates.length ∧ D.evalWire (w d) = orderedSymPrefix F n m d.val) := by
  intro m hm
  induction m with
  | zero =>
      let D0 : NCArithDAG F n := ⟨[.const 1, .const 0]⟩
      have hWF0 : D0.WellFormed = true := rfl
      have hHom0 : D0.IsHomogCircuit := fun u hu => by
        have hu' : u = 0 ∨ u = 1 := by simp [D0] at hu; omega
        rcases hu' with rfl | rfl
        · rw [D0.evalWire_const 1 rfl]; exact ⟨0, isWHomogDeg_ncConst _ 1⟩
        · rw [D0.evalWire_const 0 rfl]; exact ⟨0, isWHomogDeg_ncConst _ 0⟩
      have hni0 : D0.nonInputSize = 0 := by simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput]
      have hns0 : D0.nonScalarSize = 0 := Nat.eq_zero_of_le_zero (hni0 ▸ D0.nonScalarSize_le_nonInputSize)
      let w0 : Fin (n + 1) → Nat := fun d => if d.val = 0 then 0 else 1
      refine ⟨D0, w0, hWF0, hHom0, by omega, by omega, fun d => ?_⟩
      dsimp only [w0]
      by_cases hd0 : d.val = 0
      · simp only [hd0, ↓reduceIte]
        refine ⟨by simp [D0], ?_⟩
        rw [D0.evalWire_const 1 rfl, ncConst_one, orderedSymPrefix_zero_deg]
      · simp only [hd0, ↓reduceIte]
        refine ⟨by simp [D0], ?_⟩
        rw [D0.evalWire_const 0 rfl, ncConst_zero, orderedSymPrefix_zero_var F n (by omega)]
  | succ m ih =>
      obtain ⟨D1, w1, hWF1, hHom1, hni1, hns1, hw1⟩ := ih (by omega)
      have hm_lt : m < n := by omega
      obtain ⟨hWF2, hni2, _, hns2_eq, hpref2, hlen2, hev2⟩ :=
        dag_ext_gate D1 hWF1 (.var ⟨m, hm_lt⟩) rfl
      dsimp only at hev2
      have hns2 : (⟨D1.gates ++ [.var ⟨m, hm_lt⟩]⟩ : NCArithDAG F n).nonScalarSize =
          D1.nonScalarSize := hns2_eq fun _ _ h => by cases h
      let D2 : NCArithDAG F n := ⟨D1.gates ++ [.var ⟨m, hm_lt⟩]⟩
      have hHom2 := isHomog_append_gate D1 hHom1 (.var ⟨m, hm_lt⟩) hpref2 (by
        rw [hev2]; exact ⟨1, isWHomogDeg_ncVar _ ⟨m, hm_lt⟩⟩)
      obtain ⟨hWF3, hni3, _, hns3_eq, hpref3, hlen3, hev3⟩ :=
        dag_ext_gate D2 hWF2 (.const 1) rfl
      dsimp only at hev3
      have hns3 : (⟨D2.gates ++ [.const 1]⟩ : NCArithDAG F n).nonScalarSize =
          D2.nonScalarSize := hns3_eq fun _ _ h => by cases h
      let D3 : NCArithDAG F n := ⟨D2.gates ++ [.const 1]⟩
      have hHom3 := isHomog_append_gate D2 hHom2 (.const 1) hpref3 (by
        rw [hev3]; exact ⟨0, isWHomogDeg_ncConst _ 1⟩)
      have hprev3 : ∀ d : Fin (n + 1), w1 d < D3.gates.length ∧
          D3.evalWire (w1 d) = orderedSymPrefix F n m d.val := fun d => by
        obtain ⟨hwd, hewd⟩ := hw1 d
        exact ⟨lt_trans (lt_trans hwd hlen2) hlen3, by
          rw [hpref3 _ (lt_trans hwd hlen2), hpref2 _ hwd, hewd]⟩
      have hvVar : D1.gates.length < D3.gates.length := lt_trans hlen2 hlen3
      have heVar : D3.evalWire D1.gates.length = ncVar F ⟨m, hm_lt⟩ := by
        rw [hpref3 _ hlen2, hev2]
      have hvOne : D2.gates.length < D3.gates.length := hlen3
      have heOne : D3.evalWire D2.gates.length = 1 := by rw [hev3, ncConst_one]
      obtain ⟨D4, w2, hWF4, hHom4, hni4, hns4, _, _, hw2⟩ :=
        dpRow_exists hm_lt D3 hWF3 hHom3 D1.gates.length D2.gates.length hvVar hvOne heVar heOne
          w1 hprev3 n (le_refl n)
      simp only [NCFlatGate.isNonInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hni2 hni3
      change D2.nonInputSize = D1.nonInputSize at hni2
      change D3.nonInputSize = D2.nonInputSize at hni3
      refine ⟨D4, w2, hWF4, hHom4, ?_, ?_, fun d => hw2 d (Nat.le_of_lt_succ d.isLt)⟩
      · calc D4.nonInputSize ≤ D3.nonInputSize + 2 * n := hni4
          _ = D1.nonInputSize + 2 * n := by rw [hni3, hni2]
          _ ≤ 2 * m * n + 2 * n := by omega
          _ = 2 * (m + 1) * n := by ring
      · calc D4.nonScalarSize ≤ D3.nonScalarSize + n := hns4
          _ = D1.nonScalarSize + n := by rw [hns3, hns2]
          _ ≤ m * n + n := by omega
          _ = (m + 1) * n := by ring

/-- **CH '23 Proposition 4a (`prop4a_orderedSymPoly_homog_ub`):**
Over **every** semiring/field `F` and any `n : Nat`, ONE homogeneous DAG `C : NCArithDAG F n` of
`C.nonInputSize ≤ 2 * n * n` and `C.nonScalarSize ≤ n * n` simultaneously computes
`orderedSymPoly F n d.val` for all `d : Fin (n + 1)` (`O(n^2)`). -/
theorem prop4a_orderedSymPoly_homog_ub (F : Type*) [Semiring F] (n : Nat) :
    ∃ C : NCArithDAG F n,
      C.WellFormed = true ∧ C.IsHomogCircuit ∧
      C.nonInputSize ≤ 2 * n * n ∧ C.nonScalarSize ≤ n * n ∧
      C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) := by
  obtain ⟨D, w, hWF, hHom, hni, hns, hw⟩ := dpStage_exists (F := F) n n (le_refl n)
  refine ⟨D, hWF, hHom, hni, hns, fun d => ⟨w d, (hw d).1, ?_⟩⟩
  rw [(hw d).2, orderedSymPrefix_eq_orderedSymPoly]

/-- Partial elementary product `∏_{i < m} (1 + x_i)` over `[n]`. -/
noncomputable def prodOnePlusVar (F : Type*) [Semiring F] (n : Nat) : Nat → NCPoly F n
  | 0 => 1
  | m + 1 => if hm : m < n then prodOnePlusVar F n m * (1 + ncVar F ⟨m, hm⟩) else 0

/-- `orderedSymPrefix F n m d = 0` whenever `m < d`. -/
theorem orderedSymPrefix_eq_zero_of_lt (F : Type*) [Semiring F] {n m d : Nat} (hmd : m < d) :
    orderedSymPrefix F n m d = 0 := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_orderedSymPrefix, ncCoeff_zero]
  refine ite_eq_right_iff.mpr fun ⟨hlen, hpair, hlt⟩ => ?_
  have hlow := pairwise_lt_idx_le w hpair 0 (d - 1) (Nat.zero_le _) (by omega)
  have hd_lt : (w[d - 1]'(by omega)).val < m := hlt _ (List.getElem_mem _)
  omega

/-- Recursive step lemma for `prodOnePlusVar`. -/
private theorem prodOnePlusVar_succ {F : Type*} [Semiring F] {n m : Nat} (hm : m < n) :
    prodOnePlusVar F n (m + 1) = prodOnePlusVar F n m * (1 + ncVar F ⟨m, hm⟩) := by
  rw [prodOnePlusVar.eq_2]
  simp only [hm, ↓reduceDIte]

/-- Expansion `∏_{i < m} (1 + x_i) = ∑_{d=0}^m OS_m^d` for every `m ≤ n`. -/
theorem prodOnePlusVar_eq_sum_orderedSymPrefix (F : Type*) [Semiring F] {n m : Nat}
    (hm : m ≤ n) :
    prodOnePlusVar F n m = ∑ d : Fin (m + 1), orderedSymPrefix F n m d.val := by
  induction m with
  | zero =>
      simp [prodOnePlusVar, orderedSymPrefix_zero_deg]
  | succ m ih =>
      have hm_lt : m < n := by omega
      rw [prodOnePlusVar_succ hm_lt]
      rw [ih (by omega), mul_add, mul_one, Finset.sum_mul]
      have hL : (∑ d : Fin (m + 1), orderedSymPrefix F n m d.val) =
          1 + ∑ d : Fin m, orderedSymPrefix F n m (d.val + 1) := by
        rw [Fin.sum_univ_succ, Fin.val_zero, orderedSymPrefix_zero_deg]
        rfl
      have hR : (∑ d : Fin (m + 2), orderedSymPrefix F n (m + 1) d.val) =
          (1 + ∑ d : Fin (m + 1), orderedSymPrefix F n m (d.val + 1)) +
            ∑ d : Fin (m + 1), orderedSymPrefix F n m d.val * ncVar F ⟨m, hm_lt⟩ := by
        rw [Fin.sum_univ_succ, Fin.val_zero, orderedSymPrefix_zero_deg]
        simp_rw [Fin.val_succ, orderedSymPrefix_succ F hm_lt, Finset.sum_add_distrib]
        rw [add_assoc]
        congr 1
        exact add_comm _ _
      have htop : (∑ d : Fin (m + 1), orderedSymPrefix F n m (d.val + 1)) =
          ∑ d : Fin m, orderedSymPrefix F n m (d.val + 1) := by
        rw [Fin.sum_univ_castSucc, Fin.val_last,
          orderedSymPrefix_eq_zero_of_lt F (Nat.lt_succ_self m), add_zero]
        rfl
      rw [hR, htop, hL]

/-- Helper: concrete linear-size non-homogeneous DAG for `prodOnePlusVar F n m` with `gates.length ≥ 1 + 4 * m`. -/
private theorem elemProdLinDAG_spec (F : Type*) [Semiring F] (n : Nat) :
    ∀ m : Nat, m ≤ n →
      ∃ (D : NCArithDAG F n) (vout : Nat),
        D.WellFormed = true ∧ D.nonInputSize ≤ 2 * m ∧ 1 + 4 * m ≤ D.gates.length ∧
        vout < D.gates.length ∧ D.evalWire vout = prodOnePlusVar F n m := by
  intro m hm
  induction m with
  | zero =>
      let D0 : NCArithDAG F n := ⟨[.const 1]⟩
      refine ⟨D0, 0, rfl, by simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput], by simp [D0],
        by simp [D0], ?_⟩
      rw [D0.evalWire_const 1 rfl, ncConst_one, prodOnePlusVar]
  | succ m ih =>
      obtain ⟨D1, v1, hWF1, hni1, hlen1, hv1, hev1⟩ := ih (by omega)
      have hm_lt : m < n := by omega
      obtain ⟨hWF2, hni2, _, _, hpref2, hlen2, hev2⟩ := dag_ext_gate D1 hWF1 (.var ⟨m, hm_lt⟩) rfl
      dsimp only at hev2
      let D2 : NCArithDAG F n := ⟨D1.gates ++ [.var ⟨m, hm_lt⟩]⟩
      obtain ⟨hWF3, hni3, _, _, hpref3, hlen3, hev3⟩ := dag_ext_gate D2 hWF2 (.const 1) rfl
      dsimp only at hev3
      let D3 : NCArithDAG F n := ⟨D2.gates ++ [.const 1]⟩
      have hvVar : D1.gates.length < D3.gates.length := lt_trans hlen2 hlen3
      have hvOne : D2.gates.length < D3.gates.length := hlen3
      have hval4 : (NCFlatGate.add (F := F) (n := n) D2.gates.length D1.gates.length).valid
          D3.gates.length = true := by simp [NCFlatGate.valid, hvOne, hvVar]
      obtain ⟨hWF4, hni4, _, _, hpref4, hlen4, hev4⟩ := dag_ext_gate D3 hWF3 _ hval4
      dsimp only at hev4
      let D4 : NCArithDAG F n := ⟨D3.gates ++ [.add D2.gates.length D1.gates.length]⟩
      have hv1_4 : v1 < D4.gates.length := lt_trans (lt_trans (lt_trans hv1 hlen2) hlen3) hlen4
      have hvSum : D3.gates.length < D4.gates.length := hlen4
      have hval5 : (NCFlatGate.mul (F := F) (n := n) v1 D3.gates.length).valid
          D4.gates.length = true := by simp [NCFlatGate.valid, hv1_4, hvSum]
      obtain ⟨hWF5, hni5, _, _, hpref5, hlen5, hev5⟩ := dag_ext_gate D4 hWF4 _ hval5
      dsimp only at hev5
      let D5 : NCArithDAG F n := ⟨D4.gates ++ [.mul v1 D3.gates.length]⟩
      simp only [NCFlatGate.isNonInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        at hni2 hni3 hni4 hni5
      change D2.nonInputSize = D1.nonInputSize at hni2
      change D3.nonInputSize = D2.nonInputSize at hni3
      change D4.nonInputSize = D3.nonInputSize + 1 at hni4
      change D5.nonInputSize = D4.nonInputSize + 1 at hni5
      refine ⟨D5, D4.gates.length, hWF5, by omega, ?_, hlen5, ?_⟩
      · dsimp only [D5]
        simp only [List.length_append, List.length_singleton]
        have hg2 : D2.gates.length = D1.gates.length + 1 := by simp [D2]
        have hg3 : D3.gates.length = D2.gates.length + 1 := by simp [D3]
        have hg4 : D4.gates.length = D3.gates.length + 1 := by simp [D4]
        omega
      · rw [hev5, hpref4 _ (lt_trans (lt_trans hv1 hlen2) hlen3),
          hpref3 _ (lt_trans hv1 hlen2), hpref2 _ hv1, hev1, hev4, hev3, ncConst_one,
          hpref3 _ hlen2, hev2, prodOnePlusVar_succ hm_lt]

/-- Degree-`d` homogeneous projection of `∑_{k=0}^n OS_n^k` equals `OS_n^d` when `d ≤ n`. -/
theorem homogPart_sum_orderedSymPoly (F : Type*) [Semiring F] {n d : Nat} (hd : d ≤ n) :
    homogPart d (∑ k : Fin (n + 1), orderedSymPoly F n k.val) = orderedSymPoly F n d := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_homogPart, ncCoeff_sum, ncCoeff_orderedSymPoly]
  by_cases hwd : w.length = d
  · simp only [hwd, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_of_le hd⟩]
    · rw [ncCoeff_orderedSymPoly]
      simp [hwd]
    · intro k _ hkd
      rw [ncCoeff_orderedSymPoly]
      refine ite_eq_right_iff.mpr fun ⟨hl, _⟩ =>
        absurd (Fin.ext (by dsimp; omega)) hkd
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h => absurd h hwd]
    symm
    exact ite_eq_right_iff.mpr fun ⟨hl, _⟩ => absurd hl hwd

/-- **CH '23 Remark 5 (`remark5_homogenization_gap`):**
For any field `F` and `n ≥ 4`, the polynomial `∑_{d=0}^n OS_n^d = ∏_{i < n} (1 + x_i)` admits a
linear-size (`nonInputSize ≤ 2 * n`) non-homogeneous circuit `C_lin : NCCircuit F n`, yet:
1. Standard `HWY.NCCircuit.homogenize` at `d = n / 2` computes `OS_n^{n/2}` with cubic size
   `n^3 ≤ 4 * C_hom.size` (`Ω(n^3)`),
2. Theorem 3 forces `n * n ≤ 20 * C_h.nonScalarSize` (`Ω(n^2)`) on every homogeneous circuit, and
3. Proposition 4a gives a tight `O(n^2)` (`nonInputSize ≤ 2 * n * n`, `nonScalarSize ≤ n * n`)
   homogeneous DP computing all `OS_n^d` (`0 ≤ d ≤ n`). -/
theorem remark5_homogenization_gap (F : Type*) [Field F] {n : Nat} (hn : 4 ≤ n) :
    (∃ C_lin : NCCircuit F n,
      C_lin.evalOut = ∑ d : Fin (n + 1), orderedSymPoly F n d.val ∧
      NCArithDAG.ncCircuitNonInputSize C_lin ≤ 2 * n ∧
      let d := n / 2
      let C_hom := C_lin.homogenize (by omega) d (by omega)
      C_hom.toNCCircuit.evalOut = orderedSymPoly F n d ∧
      C_hom.size = (d + 2) + C_lin.size * (d + 1) * (2 * d + 1) ∧
      n * n * n ≤ 4 * C_hom.size) ∧
    (∃ C_dp : NCArithDAG F n,
      C_dp.WellFormed = true ∧ C_dp.IsHomogCircuit ∧
      C_dp.nonInputSize ≤ 2 * n * n ∧ C_dp.nonScalarSize ≤ n * n ∧
      C_dp.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val)) ∧
    (∀ C_h : NCArithDAG F n, C_h.WellFormed = true → C_h.IsHomogCircuit →
      C_h.Computes (orderedSymPoly F n (n / 2)) → n * n ≤ 20 * C_h.nonScalarSize) := by
  refine ⟨?_, prop4a_orderedSymPoly_homog_ub F n, fun C hWF hHom hcomp =>
    thm3_central_orderedSymPoly_quadratic_lb hn C hWF hHom hcomp⟩
  obtain ⟨D, vout, hWF, hni, hlen, hvout, hev⟩ := elemProdLinDAG_spec F n n (le_refl n)
  let C_lin : NCCircuit F n := D.toNCCircuit hWF vout hvout
  have hsum_eq : prodOnePlusVar F n n = ∑ d : Fin (n + 1), orderedSymPoly F n d.val := by
    rw [prodOnePlusVar_eq_sum_orderedSymPrefix F (le_refl n)]
    refine Finset.sum_congr rfl fun d _ => orderedSymPrefix_eq_orderedSymPoly F n d.val
  have heval_lin : C_lin.evalOut = ∑ d : Fin (n + 1), orderedSymPoly F n d.val :=
    (D.toNCCircuit_evalOut hWF vout hvout).trans (hev.trans hsum_eq)
  have hni_lin : NCArithDAG.ncCircuitNonInputSize C_lin ≤ 2 * n := by
    rw [(D.toNCCircuit_sizes hWF vout hvout).1]; exact hni
  have hspec := C_lin.homogenize_spec (by omega) (n / 2) (by omega)
  have hhom_ev : (C_lin.homogenize (by omega) (n / 2) (by omega)).toNCCircuit.evalOut =
      orderedSymPoly F n (n / 2) := by
    rw [hspec.1, heval_lin]
    exact homogPart_sum_orderedSymPoly F (Nat.div_le_self n 2)
  have hsz_lin : n ≤ C_lin.size := by
    change n ≤ D.gates.length; omega
  have hcub : n * n * n ≤ 4 * (C_lin.homogenize (by omega) (n / 2) (by omega)).size := by
    rw [hspec.2]
    have hmul1 : n * (n / 2 + 1) * (2 * (n / 2) + 1) ≤
        C_lin.size * (n / 2 + 1) * (2 * (n / 2) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsz_lin)
    have h2 : n ≤ 2 * (n / 2 + 1) := by omega
    have h3 : n ≤ 2 * (2 * (n / 2) + 1) := by omega
    have hprod_lb : n * n * n ≤ 4 * (n * (n / 2 + 1) * (2 * (n / 2) + 1)) := by
      calc n * n * n = n * (n * n) := by ring
        _ ≤ n * ((2 * (n / 2 + 1)) * (2 * (2 * (n / 2) + 1))) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul h2 h3)
        _ = 4 * (n * (n / 2 + 1) * (2 * (n / 2) + 1)) := by ring
    omega
  exact ⟨C_lin, heval_lin, hni_lin, hhom_ev, hspec.2, hcub⟩

/-! ## Section 4: Karatsuba `O(n^{log₂ 3})` & Vandermonde `O(n log n)` Bounds (`[CH23-E5]`) -/

/-- Bounded polynomial convolution `(A * B)_r = ∑_{i+j=r, i,j < L} A_i * B_j` in `(NCPoly F n)[t]`. -/
noncomputable def polyConv {F : Type*} [Semiring F] {n : Nat}
    (L : Nat) (A B : Nat → NCPoly F n) (r : Nat) : NCPoly F n :=
  ∑ i : Fin L, ∑ j : Fin L, if i.val + j.val = r then A i.val * B j.val else 0

/-- Restricting `polyConv` summation bounds when `A` is supported on `< a` and `B` on `< b`. -/
private theorem polyConv_eq_of_support {F : Type*} [Semiring F] {n : Nat}
    {L a b : Nat} (haL : a ≤ L) (hbL : b ≤ L) (A B : Nat → NCPoly F n)
    (hA : ∀ i, a ≤ i → A i = 0) (hB : ∀ j, b ≤ j → B j = 0) (r : Nat) :
    polyConv L A B r =
      ∑ i : Fin a, ∑ j : Fin b, if i.val + j.val = r then A i.val * B j.val else 0 := by
  unfold polyConv
  have hL_a : L = a + (L - a) := (Nat.add_sub_cancel' haL).symm
  have hL_b : L = b + (L - b) := (Nat.add_sub_cancel' hbL).symm
  have hinner : ∀ i : Nat,
      (∑ j : Fin L, if i + j.val = r then A i * B j.val else 0) =
      (∑ j : Fin b, if i + j.val = r then A i * B j.val else 0) := by
    intro i
    rw [hL_b, Fin.sum_univ_add]
    have hhi : (∑ j : Fin (L - b), if i + (Fin.natAdd b j).val = r then
        A i * B (Fin.natAdd b j).val else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [Fin.val_natAdd, hB (b + j.val) (Nat.le_add_right b j.val), mul_zero]
      simp
    simp only [Fin.val_castAdd]
    rw [hhi, add_zero]
  simp_rw [hinner]
  rw [hL_a, Fin.sum_univ_add]
  have hhi : (∑ i : Fin (L - a), ∑ j : Fin b,
      if (Fin.natAdd a i).val + j.val = r then A (Fin.natAdd a i).val * B j.val else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [Fin.val_natAdd, hA (a + i.val) (Nat.le_add_right a i.val), zero_mul]
    simp
  simp only [Fin.val_castAdd]
  rw [hhi, add_zero]

/-- Associativity of bounded convolution under explicit degree bounds. -/
private theorem polyConv_assoc {F : Type*} [Semiring F] {n : Nat}
    {a b c L₁ L₂ L : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ha1 : a ≤ L₁) (hb1 : b ≤ L₁) (hb2 : b ≤ L₂) (hc2 : c ≤ L₂)
    (habL : a + b - 1 ≤ L) (hbcL : b + c - 1 ≤ L) (hcL : c ≤ L) (haL : a ≤ L)
    (A B C : Nat → NCPoly F n)
    (hA : ∀ i, a ≤ i → A i = 0) (hB : ∀ j, b ≤ j → B j = 0) (hC : ∀ u, c ≤ u → C u = 0)
    (r : Nat) :
    polyConv L (polyConv L₁ A B) C r = polyConv L A (polyConv L₂ B C) r := by
  have hAB_supp : ∀ s, a + b - 1 ≤ s → polyConv L₁ A B s = 0 := by
    intro s hs
    rw [polyConv_eq_of_support ha1 hb1 A B hA hB s]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    refine ite_eq_right_iff.mpr fun h => by
      exfalso; have := i.isLt; have := j.isLt; omega
  have hBC_supp : ∀ t, b + c - 1 ≤ t → polyConv L₂ B C t = 0 := by
    intro t ht
    rw [polyConv_eq_of_support hb2 hc2 B C hB hC t]
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro u _
    refine ite_eq_right_iff.mpr fun h => by
      exfalso; have := j.isLt; have := u.isLt; omega
  rw [polyConv_eq_of_support habL hcL _ C hAB_supp hC r]
  rw [polyConv_eq_of_support haL hbcL A _ hA hBC_supp r]
  have hL : ∀ s : Fin (a + b - 1),
      polyConv L₁ A B s.val =
        ∑ i : Fin a, ∑ j : Fin b, if i.val + j.val = s.val then A i.val * B j.val else 0 :=
    fun s => polyConv_eq_of_support ha1 hb1 A B hA hB s.val
  have hR : ∀ t : Fin (b + c - 1),
      polyConv L₂ B C t.val =
        ∑ j : Fin b, ∑ u : Fin c, if j.val + u.val = t.val then B j.val * C u.val else 0 :=
    fun t => polyConv_eq_of_support hb2 hc2 B C hB hC t.val
  simp_rw [hL, hR]
  have hsumL :
      (∑ s : Fin (a + b - 1), ∑ u : Fin c,
        if s.val + u.val = r then
          (∑ i : Fin a, ∑ j : Fin b, if i.val + j.val = s.val then A i.val * B j.val else 0) *
            C u.val
        else 0) =
      ∑ i : Fin a, ∑ j : Fin b, ∑ u : Fin c,
        if i.val + j.val + u.val = r then (A i.val * B j.val) * C u.val else 0 := by
    have h1 : ∀ (s : Fin (a + b - 1)) (u : Fin c),
        (if s.val + u.val = r then
          (∑ i : Fin a, ∑ j : Fin b, if i.val + j.val = s.val then A i.val * B j.val else 0) *
            C u.val
        else 0) =
        ∑ i : Fin a, ∑ j : Fin b,
          if s.val + u.val = r ∧ i.val + j.val = s.val then
            (A i.val * B j.val) * C u.val
          else 0 := by
      intro s u
      by_cases hsu : s.val + u.val = r
      · simp only [hsu, ↓reduceIte, true_and, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · simp [hsu]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∀ u : Fin c,
        (∑ s : Fin (a + b - 1), ∑ i : Fin a, ∑ j : Fin b,
          if s.val + u.val = r ∧ i.val + j.val = s.val then
            (A i.val * B j.val) * C u.val else 0) =
        ∑ i : Fin a, ∑ j : Fin b,
          if i.val + j.val + u.val = r then (A i.val * B j.val) * C u.val else 0 := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs_lt : i.val + j.val < a + b - 1 := by
        have := i.isLt; have := j.isLt; omega
      rw [Finset.sum_eq_single ⟨i.val + j.val, hs_lt⟩]
      · simp
      · intro s _ hs
        have hne : i.val + j.val ≠ s.val := fun h => hs (Fin.ext h.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hsumR :
      (∑ i : Fin a, ∑ t : Fin (b + c - 1),
        if i.val + t.val = r then
          A i.val * (∑ j : Fin b, ∑ u : Fin c,
            if j.val + u.val = t.val then B j.val * C u.val else 0)
        else 0) =
      ∑ i : Fin a, ∑ j : Fin b, ∑ u : Fin c,
        if i.val + (j.val + u.val) = r then A i.val * (B j.val * C u.val) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ t : Fin (b + c - 1),
        (if i.val + t.val = r then
          A i.val * (∑ j : Fin b, ∑ u : Fin c,
            if j.val + u.val = t.val then B j.val * C u.val else 0)
        else 0) =
        ∑ j : Fin b, ∑ u : Fin c,
          if i.val + t.val = r ∧ j.val + u.val = t.val then
            A i.val * (B j.val * C u.val) else 0 := by
      intro t
      by_cases hit : i.val + t.val = r
      · simp only [hit, ↓reduceIte, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp
      · simp [hit]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have ht_lt : j.val + u.val < b + c - 1 := by
      have := j.isLt; have := u.isLt; omega
    rw [Finset.sum_eq_single ⟨j.val + u.val, ht_lt⟩]
    · simp
    · intro t _ ht
      have hne : j.val + u.val ≠ t.val := fun h => ht (Fin.ext h.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsumL, hsumR]
  refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun u _ => by
        rw [Nat.add_assoc, mul_assoc]

/-- Coefficient vector of a single linear factor `(x_i + t)` (or `t` when `i ≥ n`). -/
noncomputable def factorPolyCoeffs (F : Type*) [Semiring F] (n i : Nat) : Nat → NCPoly F n
  | 0 => if h : i < n then ncVar F ⟨i, h⟩ else 0
  | 1 => 1
  | _ + 2 => 0

/-- Support bound for `factorPolyCoeffs`: vanishes for all `2 ≤ r`. -/
private theorem factorPolyCoeffs_support (F : Type*) [Semiring F] (n i r : Nat) (hr : 2 ≤ r) :
    factorPolyCoeffs F n i r = 0 := by
  rcases r with _ | _ | r
  · omega
  · omega
  · rfl

/-- Coefficient sequence of the product `∏_{i = l}^{l + N - 1} (factorPolyCoeffs i)` in `(NCPoly F n)[t]`. -/
noncomputable def prodRangeCoeffs (F : Type*) [Semiring F] (n l : Nat) : Nat → Nat → NCPoly F n
  | 0 => fun r => if r = 0 then 1 else 0
  | N + 1 => polyConv (N + 2) (prodRangeCoeffs F n l N) (factorPolyCoeffs F n (l + N))

/-- Recursive step equation for `prodRangeCoeffs`. -/
private theorem prodRangeCoeffs_succ (F : Type*) [Semiring F] (n l N : Nat) :
    prodRangeCoeffs F n l (N + 1) =
      polyConv (N + 2) (prodRangeCoeffs F n l N) (factorPolyCoeffs F n (l + N)) := by
  rw [prodRangeCoeffs.eq_2]

/-- Degree bound `prodRangeCoeffs F n l N r = 0` for all `N + 1 ≤ r`. -/
theorem prodRangeCoeffs_support (F : Type*) [Semiring F] (n l N r : Nat) (hr : N + 1 ≤ r) :
    prodRangeCoeffs F n l N r = 0 := by
  induction N generalizing r with
  | zero =>
      simp only [prodRangeCoeffs]
      exact ite_eq_right_iff.mpr fun h => by omega
  | succ N ih =>
      rw [prodRangeCoeffs_succ]
      unfold polyConv
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      refine ite_eq_right_iff.mpr fun hij => ?_
      by_cases hi : N + 1 ≤ i.val
      · rw [ih i.val hi, zero_mul]
      · have hj : 2 ≤ j.val := by omega
        rw [factorPolyCoeffs_support F n (l + N) j.val hj, mul_zero]

/-- Splitting identity for `prodRangeCoeffs` across `N₁ + N₂` factors for any convolution bound
`N₁ + N₂ + 1 ≤ L`. -/
theorem prodRangeCoeffs_split (F : Type*) [Semiring F] (n l N₁ N₂ L : Nat)
    (hL : N₁ + N₂ + 1 ≤ L) (r : Nat) :
    prodRangeCoeffs F n l (N₁ + N₂) r =
      polyConv L (prodRangeCoeffs F n l N₁) (prodRangeCoeffs F n (l + N₁) N₂) r := by
  induction N₂ generalizing L r with
  | zero =>
      rw [Nat.add_zero]
      rw [polyConv_eq_of_support (by omega : N₁ + 1 ≤ L) (by omega : 1 ≤ L) _ _
        (prodRangeCoeffs_support F n l N₁) (prodRangeCoeffs_support F n (l + N₁) 0)]
      by_cases hr : r < N₁ + 1
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp [prodRangeCoeffs]
        · intro i _ hir
          simp only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, prodRangeCoeffs, ite_true]
          exact ite_eq_right_iff.mpr fun heq => absurd (Fin.ext heq) hir
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [prodRangeCoeffs_support F n l N₁ r (by omega)]
        symm
        apply Finset.sum_eq_zero; intro i _
        simp only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero]
        exact ite_eq_right_iff.mpr fun heq => by exfalso; have := i.isLt; omega
  | succ N₂ ih =>
      rw [show N₁ + (N₂ + 1) = (N₁ + N₂) + 1 by omega]
      have hsub : L ≤ max L (N₁ + N₂ + 2) := le_max_left _ _
      have heqL := polyConv_eq_of_support (a := N₁ + 1) (b := N₂ + 2) (L := L)
        (by omega) (by omega) (prodRangeCoeffs F n l N₁) (prodRangeCoeffs F n (l + N₁) (N₂ + 1))
        (prodRangeCoeffs_support F n l N₁) (prodRangeCoeffs_support F n (l + N₁) (N₂ + 1)) r
      rw [heqL]
      symm
      rw [← polyConv_eq_of_support (a := N₁ + 1) (b := N₂ + 2) (L := N₁ + N₂ + 2)
        (by omega) (by omega) _ _
        (prodRangeCoeffs_support F n l N₁) (prodRangeCoeffs_support F n (l + N₁) (N₂ + 1)) r]
      symm
      rw [prodRangeCoeffs_succ]
      have hconv_step : ∀ s, s < N₁ + N₂ + 1 →
          prodRangeCoeffs F n l (N₁ + N₂) s =
          polyConv (N₁ + N₂ + 2) (prodRangeCoeffs F n l N₁) (prodRangeCoeffs F n (l + N₁) N₂) s :=
        fun s _ => ih (N₁ + N₂ + 2) (by omega) s
      have hL_eq : polyConv (N₁ + N₂ + 2) (prodRangeCoeffs F n l (N₁ + N₂))
          (factorPolyCoeffs F n (l + (N₁ + N₂))) r =
          polyConv (N₁ + N₂ + 2)
            (polyConv (N₁ + N₂ + 2) (prodRangeCoeffs F n l N₁) (prodRangeCoeffs F n (l + N₁) N₂))
            (factorPolyCoeffs F n (l + (N₁ + N₂))) r := by
        rw [polyConv_eq_of_support (by omega : N₁ + N₂ + 1 ≤ N₁ + N₂ + 2) (by omega : 2 ≤ N₁ + N₂ + 2)
          _ _ (prodRangeCoeffs_support F n l (N₁ + N₂)) (factorPolyCoeffs_support F n _) r]
        symm
        rw [polyConv_eq_of_support (by omega : N₁ + N₂ + 1 ≤ N₁ + N₂ + 2) (by omega : 2 ≤ N₁ + N₂ + 2)
          _ _ (fun s hs => by
            rw [← ih (N₁ + N₂ + 2) (by omega) s]
            exact prodRangeCoeffs_support F n l (N₁ + N₂) s hs)
          (factorPolyCoeffs_support F n _) r]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hconv_step s.val s.isLt]
      rw [hL_eq]
      rw [polyConv_assoc (a := N₁ + 1) (b := N₂ + 1) (c := 2)
        (L₁ := N₁ + N₂ + 2) (L₂ := N₂ + 2) (L := N₁ + N₂ + 2)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (prodRangeCoeffs F n l N₁) (prodRangeCoeffs F n (l + N₁) N₂)
        (factorPolyCoeffs F n (l + (N₁ + N₂)))
        (prodRangeCoeffs_support F n l N₁)
        (prodRangeCoeffs_support F n (l + N₁) N₂)
        (factorPolyCoeffs_support F n _) r]
      rw [show l + (N₁ + N₂) = l + N₁ + N₂ by omega, ← prodRangeCoeffs_succ]

/-- Exact prefix relation `prodRangeCoeffs F n 0 m r = OS_m^{m - r}` for `r ≤ m ≤ n`. -/
theorem prodRangeCoeffs_zero_le (F : Type*) [Semiring F] {n m r : Nat}
    (hm : m ≤ n) (hr : r ≤ m) :
    prodRangeCoeffs F n 0 m r = orderedSymPrefix F n m (m - r) := by
  induction m generalizing r with
  | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      simp [prodRangeCoeffs, orderedSymPrefix_zero_deg]
  | succ m ih =>
      have hm_lt : m < n := by omega
      rw [prodRangeCoeffs_succ]
      rw [polyConv_eq_of_support (by omega : m + 1 ≤ m + 2) (by omega : 2 ≤ m + 2) _ _
        (prodRangeCoeffs_support F n 0 m) (factorPolyCoeffs_support F n (0 + m)) r, Nat.zero_add]
      rw [Finset.sum_comm, Fin.sum_univ_two]
      have hval_j0 : ∀ i : Fin (m + 1),
          (if i.val + 0 = r then prodRangeCoeffs F n 0 m i.val * factorPolyCoeffs F n m 0
            else 0) =
          if i.val = r then prodRangeCoeffs F n 0 m r * ncVar F ⟨m, hm_lt⟩ else 0 := by
        intro i
        by_cases hi : i.val = r
        · subst hi; simp [factorPolyCoeffs, hm_lt]
        · simp [hi]
      have hval_j1 : ∀ i : Fin (m + 1),
          (if i.val + 1 = r then prodRangeCoeffs F n 0 m i.val * factorPolyCoeffs F n m 1
            else 0) =
          if i.val + 1 = r then prodRangeCoeffs F n 0 m (r - 1) else 0 := by
        intro i
        by_cases hi : i.val + 1 = r
        · have hir : i.val = r - 1 := by omega
          simp [hir, factorPolyCoeffs]
        · simp [hi]
      rw [Fin.val_zero, Fin.val_one]
      simp_rw [hval_j0, hval_j1]
      have hs0 : (∑ i : Fin (m + 1),
          if i.val = r then prodRangeCoeffs F n 0 m r * ncVar F ⟨m, hm_lt⟩ else 0) =
          if r ≤ m then prodRangeCoeffs F n 0 m r * ncVar F ⟨m, hm_lt⟩ else 0 := by
        by_cases hrm : r ≤ m
        · rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_of_le hrm⟩]
          · simp [hrm]
          · intro i _ hi
            have hne : i.val ≠ r := fun h => hi (Fin.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hrm, ↓reduceIte]
          apply Finset.sum_eq_zero; intro i _
          have hne : i.val ≠ r := fun h => hrm (by have := i.isLt; omega)
          simp [hne]
      have hs1 : (∑ i : Fin (m + 1),
          if i.val + 1 = r then prodRangeCoeffs F n 0 m (r - 1) else 0) =
          if 1 ≤ r then prodRangeCoeffs F n 0 m (r - 1) else 0 := by
        by_cases hr1 : 1 ≤ r
        · have hr1_lt : r - 1 < m + 1 := by omega
          rw [Finset.sum_eq_single ⟨r - 1, hr1_lt⟩]
          · have hsub : r - 1 + 1 = r := by omega
            simp [hsub, hr1]
          · intro i _ hi
            have hne : i.val + 1 ≠ r := fun h => hi (Fin.ext (by dsimp; omega))
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hr1, ↓reduceIte]
          apply Finset.sum_eq_zero; intro i _
          have hne : i.val + 1 ≠ r := by omega
          simp [hne]
      rw [hs0, hs1]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Nat.zero_le, ↓reduceIte, show ¬ 1 ≤ 0 by omega, Nat.sub_zero]
        rw [ih (by omega) (Nat.zero_le m), Nat.sub_zero, orderedSymPrefix_succ F hm_lt,
          orderedSymPrefix_eq_zero_of_lt F (Nat.lt_succ_self m), add_zero]
      · by_cases hrm : r ≤ m
        · have hr1 : 1 ≤ r := by omega
          simp only [hrm, ↓reduceIte, hr1]
          rw [ih (by omega) hrm, ih (by omega) (by omega : r - 1 ≤ m)]
          have hdeg : (m + 1) - r = (m - r) + 1 := by omega
          have hdeg1 : m - (r - 1) = (m - r) + 1 := by omega
          rw [hdeg, hdeg1, orderedSymPrefix_succ F hm_lt, add_comm]
        · have hreq : r = m + 1 := by omega
          subst hreq
          have hnot_le : ¬ m + 1 ≤ m := by omega
          have h1m : 1 ≤ m + 1 := by omega
          simp only [hnot_le, ↓reduceIte, h1m, zero_add]
          rw [Nat.add_sub_cancel, Nat.sub_self, ih (by omega) (le_refl m), Nat.sub_self,
            orderedSymPrefix_zero_deg, orderedSymPrefix_zero_deg]

/-- Zero-prefix relation beyond `n`: for `n ≤ m` and `d ≤ n`,
`prodRangeCoeffs F n 0 m (m - d) = orderedSymPoly F n d`. -/
theorem prodRangeCoeffs_zero_ge (F : Type*) [Semiring F] {n m d : Nat}
    (hm : n ≤ m) (hd : d ≤ n) :
    prodRangeCoeffs F n 0 m (m - d) = orderedSymPoly F n d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k generalizing d with
  | zero =>
      rw [Nat.add_zero, prodRangeCoeffs_zero_le F (le_refl n) (Nat.sub_le n d),
        Nat.sub_sub_self hd, orderedSymPrefix_eq_orderedSymPoly]
  | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, prodRangeCoeffs_succ]
      rw [polyConv_eq_of_support (by omega : n + k + 1 ≤ n + k + 2) (by omega : 2 ≤ n + k + 2) _ _
        (prodRangeCoeffs_support F n 0 (n + k)) (factorPolyCoeffs_support F n (0 + (n + k))) _,
        Nat.zero_add]
      rw [Finset.sum_comm, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      have hf0 : factorPolyCoeffs F n (n + k) 0 = 0 := by
        simp [factorPolyCoeffs, show ¬ n + k < n by omega]
      have hf1 : factorPolyCoeffs F n (n + k) 1 = 1 := rfl
      have hsum0 : (∑ i : Fin (n + k + 1),
          if i.val + 0 = (n + k + 1) - d then
            prodRangeCoeffs F n 0 (n + k) i.val * factorPolyCoeffs F n (n + k) 0
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        simp [hf0]
      rw [hsum0, zero_add]
      have hsub_lt : (n + k) - d < n + k + 1 := by omega
      rw [Finset.sum_eq_single ⟨(n + k) - d, hsub_lt⟩]
      · have heq : ((n + k) - d) + 1 = (n + k + 1) - d := by omega
        simp only [heq, ↓reduceIte, hf1, mul_one]
        exact ih hd (by omega)
      · intro i _ hi
        have hne : i.val + 1 ≠ (n + k + 1) - d := fun h => hi (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact single-level Karatsuba identity over **every** ring `F` (including `ZMod 2`, without
dividing by `2`): splitting `2 * M`-coefficient polynomials `A, B` into low/high halves of size
`M` and forming `P_lo = A_lo * B_lo`, `P_hi = A_hi * B_hi`, `P_mid = (A_lo + A_hi) * (B_lo + B_hi)`,
and `Q = P_mid - P_lo - P_hi` reconstructs `polyConv (4 * M) A B r` for all `r < 4 * M`. -/
theorem karatsuba_conv_identity {F : Type*} [Ring F] {n : Nat} (M : Nat)
    (A B : Nat → NCPoly F n)
    (hA : ∀ i, 2 * M ≤ i → A i = 0) (hB : ∀ j, 2 * M ≤ j → B j = 0) :
    let Alo : Nat → NCPoly F n := fun i => if i < M then A i else 0
    let Ahi : Nat → NCPoly F n := fun i => if i < M then A (M + i) else 0
    let Blo : Nat → NCPoly F n := fun j => if j < M then B j else 0
    let Bhi : Nat → NCPoly F n := fun j => if j < M then B (M + j) else 0
    let Plo := polyConv (2 * M) Alo Blo
    let Phi := polyConv (2 * M) Ahi Bhi
    let Pmid := polyConv (2 * M) (fun i => Alo i + Ahi i) (fun j => Blo j + Bhi j)
    let Q : Nat → NCPoly F n := fun s => (Pmid s - Plo s) - Phi s
    ∀ r : Nat, r < 4 * M →
      polyConv (4 * M) A B r =
        if r < M then Plo r
        else if r < 2 * M then Plo r + Q (r - M)
        else if r < 3 * M then Phi (r - 2 * M) + Q (r - M)
        else Phi (r - 2 * M) := by
  intro Alo Ahi Blo Bhi Plo Phi Pmid Q r hr
  have hAlo_s : ∀ i, M ≤ i → Alo i = 0 := fun i hi => by simp [Alo, show ¬ i < M by omega]
  have hAhi_s : ∀ i, M ≤ i → Ahi i = 0 := fun i hi => by simp [Ahi, show ¬ i < M by omega]
  have hBlo_s : ∀ j, M ≤ j → Blo j = 0 := fun j hj => by simp [Blo, show ¬ j < M by omega]
  have hBhi_s : ∀ j, M ≤ j → Bhi j = 0 := fun j hj => by simp [Bhi, show ¬ j < M by omega]
  have hAsum_s : ∀ i, M ≤ i → Alo i + Ahi i = 0 := fun i hi => by simp [hAlo_s i hi, hAhi_s i hi]
  have hBsum_s : ∀ j, M ≤ j → Blo j + Bhi j = 0 := fun j hj => by simp [hBlo_s j hj, hBhi_s j hj]
  have hQ_eq : ∀ s : Nat,
      Q s = polyConv (2 * M) Alo Bhi s + polyConv (2 * M) Ahi Blo s := by
    intro s
    dsimp only [Q, Pmid, Plo, Phi]
    rw [polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) _ _ hAsum_s hBsum_s s,
      polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Alo Blo hAlo_s hBlo_s s,
      polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Ahi Bhi hAhi_s hBhi_s s,
      polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Alo Bhi hAlo_s hBhi_s s,
      polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Ahi Blo hAhi_s hBlo_s s]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.val + j.val = s
    · simp only [hij, ↓reduceIte, mul_add, add_mul]
      abel
    · simp [hij]
  rw [polyConv_eq_of_support (by omega : 2 * M ≤ 4 * M) (by omega : 2 * M ≤ 4 * M) A B hA hB r]
  have hsplit_fn : ∀ (f : Nat → Nat → NCPoly F n),
      (∑ i : Fin (2 * M), ∑ j : Fin (2 * M), f i.val j.val) =
        (∑ i : Fin M, ∑ j : Fin M, f i.val j.val) +
        (∑ i : Fin M, ∑ j : Fin M, f i.val (M + j.val)) +
        (∑ i : Fin M, ∑ j : Fin M, f (M + i.val) j.val) +
        (∑ i : Fin M, ∑ j : Fin M, f (M + i.val) (M + j.val)) := by
    intro f
    have h1 : (∑ i : Fin (2 * M), ∑ j : Fin (2 * M), f i.val j.val) =
        (∑ i : Fin M, ∑ j : Fin (2 * M), f i.val j.val) +
        (∑ i : Fin M, ∑ j : Fin (2 * M), f (M + i.val) j.val) := by
      rw [show 2 * M = M + M by omega, Fin.sum_univ_add]
      rfl
    have h2 : ∀ g : Nat → NCPoly F n,
        (∑ j : Fin (2 * M), g j.val) =
          (∑ j : Fin M, g j.val) + (∑ j : Fin M, g (M + j.val)) := by
      intro g
      rw [show 2 * M = M + M by omega, Fin.sum_univ_add]
      rfl
    rw [h1]
    simp_rw [h2, Finset.sum_add_distrib]
    abel
  rw [hsplit_fn (fun i j => if i + j = r then A i * B j else 0)]
  have hLo : (∑ i : Fin M, ∑ j : Fin M, if i.val + j.val = r then A i.val * B j.val else 0) =
      if r < 2 * M then Plo r else 0 := by
    by_cases hr2 : r < 2 * M
    · simp only [hr2, ↓reduceIte, Plo]
      rw [polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Alo Blo hAlo_s hBlo_s r]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Alo, Blo, i.isLt, j.isLt]
    · simp only [hr2, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      have hi := i.isLt; have hj := j.isLt
      exact ite_eq_right_iff.mpr fun h => by omega
  have hHi : (∑ i : Fin M, ∑ j : Fin M,
      if (M + i.val) + (M + j.val) = r then A (M + i.val) * B (M + j.val) else 0) =
      if 2 * M ≤ r then Phi (r - 2 * M) else 0 := by
    by_cases hr2 : 2 * M ≤ r
    · simp only [hr2, ↓reduceIte, Phi]
      rw [polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Ahi Bhi hAhi_s hBhi_s]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Ahi, Bhi, i.isLt, j.isLt, ↓reduceIte]
      by_cases hij : i.val + j.val = r - 2 * M
      · have : (M + i.val) + (M + j.val) = r := by omega
        simp [hij, this]
      · have : (M + i.val) + (M + j.val) ≠ r := by omega
        simp [hij, this]
    · simp only [hr2, ↓reduceIte]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      exact ite_eq_right_iff.mpr fun h => by omega
  have hCross : (∑ i : Fin M, ∑ j : Fin M,
      if i.val + (M + j.val) = r then A i.val * B (M + j.val) else 0) +
      (∑ i : Fin M, ∑ j : Fin M,
        if (M + i.val) + j.val = r then A (M + i.val) * B j.val else 0) =
      if M ≤ r ∧ r < 3 * M then Q (r - M) else 0 := by
    by_cases hmid : M ≤ r ∧ r < 3 * M
    · simp only [hmid, hQ_eq]
      rw [polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Alo Bhi hAlo_s hBhi_s,
        polyConv_eq_of_support (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) Ahi Blo hAhi_s hBlo_s]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Alo, Bhi, i.isLt, j.isLt, ↓reduceIte]
        by_cases hij : i.val + j.val = r - M
        · have : i.val + (M + j.val) = r := by omega
          simp [hij, this]
        · have : i.val + (M + j.val) ≠ r := by omega
          simp [hij, this]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Ahi, Blo, i.isLt, j.isLt, ↓reduceIte]
        by_cases hij : i.val + j.val = r - M
        · have : (M + i.val) + j.val = r := by omega
          simp [hij, this]
        · have : (M + i.val) + j.val ≠ r := by omega
          simp [hij, this]
    · simp only [hmid, ↓reduceIte]
      have hz1 : (∑ i : Fin M, ∑ j : Fin M,
          if i.val + (M + j.val) = r then A i.val * B (M + j.val) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        have hi := i.isLt; have hj := j.isLt
        exact ite_eq_right_iff.mpr fun h => by omega
      have hz2 : (∑ i : Fin M, ∑ j : Fin M,
          if (M + i.val) + j.val = r then A (M + i.val) * B j.val else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        have hi := i.isLt; have hj := j.isLt
        exact ite_eq_right_iff.mpr fun h => by omega
      rw [hz1, hz2, add_zero]
  have hrearr :
      (∑ i : Fin M, ∑ j : Fin M, if i.val + j.val = r then A i.val * B j.val else 0) +
      (∑ i : Fin M, ∑ j : Fin M, if i.val + (M + j.val) = r then A i.val * B (M + j.val) else 0) +
      (∑ i : Fin M, ∑ j : Fin M, if (M + i.val) + j.val = r then A (M + i.val) * B j.val else 0) +
      (∑ i : Fin M, ∑ j : Fin M,
        if (M + i.val) + (M + j.val) = r then A (M + i.val) * B (M + j.val) else 0) =
      (if r < 2 * M then Plo r else 0) + (if M ≤ r ∧ r < 3 * M then Q (r - M) else 0) +
      (if 2 * M ≤ r then Phi (r - 2 * M) else 0) := by
    rw [← hLo, ← hCross, ← hHi]
    abel
  rw [hrearr]
  by_cases hr1 : r < M
  · simp [hr1, show r < 2 * M by omega, show ¬ M ≤ r by omega, show ¬ 2 * M ≤ r by omega]
  · by_cases hr2 : r < 2 * M
    · have hge1 : M ≤ r := by omega
      simp [hr1, hr2, hge1, show r < 3 * M by omega, show ¬ 2 * M ≤ r by omega]
    · by_cases hr3 : r < 3 * M
      · have hge1 : M ≤ r := by omega
        have hge2 : 2 * M ≤ r := by omega
        simp [hr1, hr2, hr3, hge1, hge2, add_comm]
      · have hge2 : 2 * M ≤ r := by omega
        simp [hr1, hr2, hr3, hge2]

/-- Vector pointwise sum or difference (`sub = false` adds `≤ t` non-input gates; `sub = true` adds
`≤ 2 * t` non-input gates and `0` non-scalar gates). -/
private theorem dag_vec_comb_exists {F : Type*} [Ring F] {n : Nat}
    (D : NCArithDAG F n) (hWF : D.WellFormed = true) (sub : Bool)
    (t : Nat) (va vb : Fin t → Nat)
    (hva : ∀ i : Fin t, va i < D.gates.length) (hvb : ∀ i : Fin t, vb i < D.gates.length) :
    ∃ (D' : NCArithDAG F n) (w : Fin t → Nat),
      D'.WellFormed = true ∧
      D'.nonInputSize ≤ D.nonInputSize + (if sub then 2 * t else t) ∧
      D'.nonScalarSize = D.nonScalarSize ∧
      (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
      D.gates.length ≤ D'.gates.length ∧
      (∀ i : Fin t, w i < D'.gates.length ∧
        D'.evalWire (w i) =
          if sub then D.evalWire (va i) - D.evalWire (vb i)
          else D.evalWire (va i) + D.evalWire (vb i)) := by
  let g0 : NCFlatGate F n := .const (if sub then (-1 : F) else 0)
  obtain ⟨hWF0, hni0, _, hns0_eq, hpref0, hlen0, hev0⟩ := dag_ext_gate D hWF g0 rfl
  let D0 : NCArithDAG F n := ⟨D.gates ++ [g0]⟩
  have hns0 : D0.nonScalarSize = D.nonScalarSize := hns0_eq fun _ _ h => by
    dsimp only [g0] at h
    cases sub <;> cases h
  simp only [g0, NCFlatGate.isNonInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hni0
  change D0.nonInputSize = D.nonInputSize at hni0
  have heNeg : sub = true → D0.evalWire D.gates.length = ncConst (-1) := fun h => by
    rw [hev0]; simp [g0, h]
  have hstep : ∀ m : Nat, m ≤ t →
      ∃ (D' : NCArithDAG F n) (w : Fin t → Nat),
        D'.WellFormed = true ∧
        D'.nonInputSize ≤ D0.nonInputSize + (if sub then 2 * m else m) ∧
        D'.nonScalarSize = D0.nonScalarSize ∧
        (∀ u < D0.gates.length, D'.evalWire u = D0.evalWire u) ∧
        D0.gates.length ≤ D'.gates.length ∧
        (∀ i : Fin t, i.val < m → w i < D'.gates.length ∧
          D'.evalWire (w i) =
            if sub then D0.evalWire (va i) - D0.evalWire (vb i)
            else D0.evalWire (va i) + D0.evalWire (vb i)) := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨D0, fun _ => 0, hWF0, by simp, rfl, fun _ _ => rfl, le_refl _, fun i hi => by omega⟩
    | succ m ih =>
        obtain ⟨D1, w1, hWF1, hni1, hns1, hpref1, hlen1, hw1⟩ := ih (by omega)
        let idx : Fin t := ⟨m, hm⟩
        have ha0 : va idx < D0.gates.length := lt_trans (hva idx) hlen0
        have hb0 : vb idx < D0.gates.length := lt_trans (hvb idx) hlen0
        have ha1 : va idx < D1.gates.length := lt_of_lt_of_le ha0 hlen1
        have hb1 : vb idx < D1.gates.length := lt_of_lt_of_le hb0 hlen1
        have hvN1 : D.gates.length < D1.gates.length := lt_of_lt_of_le hlen0 hlen1
        cases hsub : sub with
        | false =>
            have hval : (NCFlatGate.add (F := F) (n := n) (va idx) (vb idx)).valid
                D1.gates.length = true := by simp [NCFlatGate.valid, ha1, hb1]
            obtain ⟨hWF2, hni2, _, hns2_eq, hpref2, hlen2, hev2⟩ := dag_ext_gate D1 hWF1 _ hval
            dsimp only at hev2
            have hns2 : (⟨D1.gates ++ [.add (va idx) (vb idx)]⟩ : NCArithDAG F n).nonScalarSize =
                D1.nonScalarSize := hns2_eq fun _ _ h => by cases h
            let D2 : NCArithDAG F n := ⟨D1.gates ++ [.add (va idx) (vb idx)]⟩
            refine ⟨D2, fun i => if i.val = m then D1.gates.length else w1 i, hWF2, ?_, ?_, ?_, ?_, ?_⟩
            · change D2.nonInputSize =
                D1.nonInputSize + (if (NCFlatGate.add (va idx) (vb idx)).isNonInput then 1 else 0) at hni2
              simp only [hsub, Bool.false_eq_true, ↓reduceIte, NCFlatGate.isNonInput] at hni1 hni2 ⊢
              omega
            · exact hns2.trans hns1
            · intro u hu; exact (hpref2 u (lt_of_lt_of_le hu hlen1)).trans (hpref1 u hu)
            · exact le_trans hlen1 hlen2.le
            · intro i hi
              by_cases him : i.val = m
              · have hieq : i = idx := Fin.ext him
                subst hieq
                simp only [idx, ↓reduceIte, Bool.false_eq_true]
                exact ⟨hlen2, by rw [hev2, hpref1 _ ha0, hpref1 _ hb0]⟩
              · obtain ⟨hwi, hewi⟩ := hw1 i (by omega)
                simp only [him, ↓reduceIte]
                refine ⟨lt_trans hwi hlen2, ?_⟩
                rw [hpref2 _ hwi, hewi, hsub]
        | true =>
            have hvalM : (NCFlatGate.mul (F := F) (n := n) D.gates.length (vb idx)).valid
                D1.gates.length = true := by simp [NCFlatGate.valid, hvN1, hb1]
            obtain ⟨hWF2, hni2, _, hns2_eq, hpref2, hlen2, hev2⟩ := dag_ext_gate D1 hWF1 _ hvalM
            dsimp only at hev2
            have hns2 : (⟨D1.gates ++ [.mul D.gates.length (vb idx)]⟩ : NCArithDAG F n).nonScalarSize =
                D1.nonScalarSize := hns2_eq fun p q hpq => by
              cases hpq
              left
              rw [hpref1 D.gates.length hlen0, heNeg hsub]
              exact NCArithDAG.isConstNCPoly_ncConst (-1)
            let D2 : NCArithDAG F n := ⟨D1.gates ++ [.mul D.gates.length (vb idx)]⟩
            have ha2 : va idx < D2.gates.length := lt_trans ha1 hlen2
            have hm2 : D1.gates.length < D2.gates.length := hlen2
            have hvalA : (NCFlatGate.add (F := F) (n := n) (va idx) D1.gates.length).valid
                D2.gates.length = true := by simp [NCFlatGate.valid, ha2, hm2]
            obtain ⟨hWF3, hni3, _, hns3_eq, hpref3, hlen3, hev3⟩ := dag_ext_gate D2 hWF2 _ hvalA
            dsimp only at hev3
            have hns3 : (⟨D2.gates ++ [.add (va idx) D1.gates.length]⟩ :
                NCArithDAG F n).nonScalarSize = D2.nonScalarSize :=
              hns3_eq fun _ _ h => by cases h
            let D3 : NCArithDAG F n := ⟨D2.gates ++ [.add (va idx) D1.gates.length]⟩
            have hneg_mul : ncConst (-1 : F) * D0.evalWire (vb idx) = -D0.evalWire (vb idx) := by
              apply ncCoeff_ext; intro w
              rw [ncCoeff_neg, ncCoeff_mul, Finset.sum_eq_single ⟨0, by simp⟩]
              · simp [ncCoeff_ncConst]
              · intro j _ hj
                have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
                have htake : w.take j.val ≠ [] := fun h => by
                  have hl := congrArg List.length h
                  simp only [List.length_take, List.length_nil] at hl
                  have := j.isLt
                  omega
                simp [ncCoeff_ncConst, htake]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            refine ⟨D3, fun i => if i.val = m then D2.gates.length else w1 i, hWF3, ?_, ?_, ?_, ?_, ?_⟩
            · change D2.nonInputSize = D1.nonInputSize +
                (if (NCFlatGate.mul D.gates.length (vb idx)).isNonInput then 1 else 0) at hni2
              change D3.nonInputSize = D2.nonInputSize +
                (if (NCFlatGate.add (va idx) D1.gates.length).isNonInput then 1 else 0) at hni3
              simp only [hsub, ↓reduceIte, NCFlatGate.isNonInput] at hni1 hni2 hni3 ⊢
              omega
            · exact hns3.trans (hns2.trans hns1)
            · intro u hu
              have hu1 := lt_of_lt_of_le hu hlen1
              exact (hpref3 u (lt_trans hu1 hlen2)).trans ((hpref2 u hu1).trans (hpref1 u hu))
            · exact le_trans hlen1 (le_trans hlen2.le hlen3.le)
            · intro i hi
              by_cases him : i.val = m
              · have hieq : i = idx := Fin.ext him
                subst hieq
                simp only [idx, ↓reduceIte]
                refine ⟨hlen3, ?_⟩
                rw [hev3, hpref2 _ ha1, hev2, hpref1 _ ha0, hpref1 _ hlen0, hpref1 _ hb0,
                  heNeg hsub, hneg_mul, sub_eq_add_neg]
              · obtain ⟨hwi, hewi⟩ := hw1 i (by omega)
                simp only [him, ↓reduceIte]
                refine ⟨lt_trans (lt_trans hwi hlen2) hlen3, ?_⟩
                rw [hpref3 _ (lt_trans hwi hlen2), hpref2 _ hwi, hewi, hsub]
                simp
  obtain ⟨D', w, hWF', hni', hns', hpref', hlen', hw'⟩ := hstep t (le_refl t)
  refine ⟨D', w, hWF', hni0 ▸ hni', hns'.trans hns0, ?_, le_trans hlen0.le hlen', fun i => ?_⟩
  · intro u hu
    exact (hpref' u (lt_trans hu hlen0)).trans (hpref0 u hu)
  · obtain ⟨hwi, hewi⟩ := hw' i i.isLt
    refine ⟨hwi, ?_⟩
    rw [hewi, hpref0 _ (hva i), hpref0 _ (hvb i)]

/-- Recursive subquadratic Karatsuba convolution gadget multiplying two `2^k`-term coefficient
vectors into a `2^(k+1)`-term convolution vector with subtraction-free cost
`D'.nonInputSize + 12 * 2^k ≤ D.nonInputSize + 13 * 3^k` over every ring `F`. -/
private theorem appendKaratsuba_exists {F : Type*} [Ring F] {n : Nat} :
    ∀ k : Nat, ∀ (D : NCArithDAG F n) (_hWF : D.WellFormed = true)
      (va vb : Fin (2 ^ k) → Nat),
      (∀ i, va i < D.gates.length) → (∀ j, vb j < D.gates.length) →
      ∃ (D' : NCArithDAG F n) (w : Fin (2 ^ (k + 1)) → Nat),
        D'.WellFormed = true ∧
        D'.nonInputSize + 12 * 2 ^ k ≤ D.nonInputSize + 13 * 3 ^ k ∧
        (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
        D.gates.length ≤ D'.gates.length ∧
        (∀ r : Fin (2 ^ (k + 1)), w r < D'.gates.length ∧
          D'.evalWire (w r) = polyConv (2 ^ (k + 1))
            (fun i => if h : i < 2 ^ k then D.evalWire (va ⟨i, h⟩) else 0)
            (fun j => if h : j < 2 ^ k then D.evalWire (vb ⟨j, h⟩) else 0) r.val) := by
  intro k
  induction k with
  | zero =>
      intro D hWF va vb hva hvb
      have ha0 := hva 0
      have hb0 := hvb 0
      have hvalM : (NCFlatGate.mul (F := F) (n := n) (va 0) (vb 0)).valid
          D.gates.length = true := by
        simp [NCFlatGate.valid, ha0, hb0]
      obtain ⟨hWF1, hni1, _, _, hpref1, hlen1, hev1⟩ := dag_ext_gate D hWF _ hvalM
      dsimp only at hev1
      let D1 : NCArithDAG F n := ⟨D.gates ++ [.mul (va 0) (vb 0)]⟩
      obtain ⟨hWF2, hni2, _, _, hpref2, hlen2, hev2⟩ := dag_ext_gate D1 hWF1 (.const 0) rfl
      dsimp only at hev2
      let D2 : NCArithDAG F n := ⟨D1.gates ++ [.const 0]⟩
      let w : Fin (2 ^ 1) → Nat := fun r => if r.val = 0 then D.gates.length else D1.gates.length
      refine ⟨D2, w, hWF2, ?_, ?_, le_trans hlen1.le hlen2.le, fun r => ?_⟩
      · simp only [D1, NCFlatGate.isNonInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hni1 hni2
        change D1.nonInputSize = D.nonInputSize + 1 at hni1
        change D2.nonInputSize = D1.nonInputSize at hni2
        rw [hni2, hni1]
        norm_num
      · intro u hu; exact (hpref2 u (lt_trans hu hlen1)).trans (hpref1 u hu)
      · have he_base : ∀ r : Nat, r < 2 →
            polyConv (2 ^ 1)
              (fun i => if h : i < 2 ^ 0 then D.evalWire (va ⟨i, h⟩) else 0)
              (fun j => if h : j < 2 ^ 0 then D.evalWire (vb ⟨j, h⟩) else 0) r =
            if r = 0 then D.evalWire (va 0) * D.evalWire (vb 0) else 0 := by
          intro r hr
          rw [polyConv_eq_of_support (L := 2 ^ 1) (a := 1) (b := 1) (by decide) (by decide) _ _
            (fun i hi => by simp only [show ¬ i < 2 ^ 0 by omega, ↓reduceDIte])
            (fun j hj => by simp only [show ¬ j < 2 ^ 0 by omega, ↓reduceDIte])]
          simp only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero]
          by_cases hr0 : r = 0
          · subst hr0; rfl
          · simp [Ne.symm hr0, hr0]
        rw [he_base r.val r.isLt]
        fin_cases r
        · simp only [w, ↓reduceIte]
          exact ⟨lt_trans hlen1 hlen2, by rw [hpref2 _ hlen1, hev1]⟩
        · simp only [w, Nat.one_ne_zero, ↓reduceIte]
          exact ⟨hlen2, by rw [hev2, ncConst_zero]⟩
  | succ k ih =>
      intro D hWF va vb hva hvb
      let M : Nat := 2 ^ k
      have h2M : 2 ^ (k + 1) = 2 * M := by simp [M, Nat.pow_succ, Nat.mul_comm]
      have h4M : 2 ^ (k + 2) = 4 * M := by simp [M, Nat.pow_succ]; ring
      let vaLo : Fin M → Nat := fun i => va ⟨i.val, by have := i.isLt; rw [h2M]; omega⟩
      let vaHi : Fin M → Nat := fun i => va ⟨M + i.val, by have := i.isLt; rw [h2M]; omega⟩
      let vbLo : Fin M → Nat := fun j => vb ⟨j.val, by have := j.isLt; rw [h2M]; omega⟩
      let vbHi : Fin M → Nat := fun j => vb ⟨M + j.val, by have := j.isLt; rw [h2M]; omega⟩
      obtain ⟨D1, aSum, hWF1, hni1, _, hpref1, hlen1, haSum⟩ :=
        dag_vec_comb_exists D hWF false M vaLo vaHi (fun i => hva _) (fun i => hva _)
      obtain ⟨D2, bSum, hWF2, hni2, _, hpref2, hlen2, hbSum⟩ :=
        dag_vec_comb_exists D1 hWF1 false M vbLo vbHi
          (fun i => lt_of_lt_of_le (hvb _) hlen1)
          (fun i => lt_of_lt_of_le (hvb _) hlen1)
      have hpref20 : ∀ u < D.gates.length, D2.evalWire u = D.evalWire u := fun u hu =>
        (hpref2 u (lt_of_lt_of_le hu hlen1)).trans (hpref1 u hu)
      have hlen20 : D.gates.length ≤ D2.gates.length := le_trans hlen1 hlen2
      obtain ⟨D3, pLo, hWF3, hni3, hpref3, hlen3, hpLo⟩ :=
        ih D2 hWF2 vaLo vbLo (fun i => lt_of_lt_of_le (hva _) hlen20)
          (fun j => lt_of_lt_of_le (hvb _) hlen20)
      obtain ⟨D4, pHi, hWF4, hni4, hpref4, hlen4, hpHi⟩ :=
        ih D3 hWF3 vaHi vbHi (fun i => lt_of_lt_of_le (hva _) (le_trans hlen20 hlen3))
          (fun j => lt_of_lt_of_le (hvb _) (le_trans hlen20 hlen3))
      obtain ⟨D5, pMid, hWF5, hni5, hpref5, hlen5, hpMid⟩ :=
        ih D4 hWF4 aSum bSum
          (fun i => lt_of_lt_of_le (haSum i).1 (le_trans hlen2 (le_trans hlen3 hlen4)))
          (fun j => lt_of_lt_of_le (hbSum j).1 (le_trans hlen3 hlen4))
      have hpLo5 : ∀ r, pLo r < D5.gates.length := fun r =>
        lt_of_lt_of_le (hpLo r).1 (le_trans hlen4 hlen5)
      have hpHi5 : ∀ r, pHi r < D5.gates.length := fun r =>
        lt_of_lt_of_le (hpHi r).1 hlen5
      obtain ⟨D6, q1, hWF6, hni6, _, hpref6, hlen6, hq1⟩ :=
        dag_vec_comb_exists D5 hWF5 true (2 ^ (k + 1)) pMid pLo (fun r => (hpMid r).1) hpLo5
      obtain ⟨D7, q, hWF7, hni7, _, hpref7, hlen7, hq⟩ :=
        dag_vec_comb_exists D6 hWF6 true (2 ^ (k + 1)) q1 pHi
          (fun r => (hq1 r).1) (fun r => lt_of_lt_of_le (hpHi5 r) hlen6)
      have hpLo7 : ∀ r : Fin (2 ^ (k + 1)), pLo r < D7.gates.length := fun r =>
        lt_of_lt_of_le (hpLo5 r) (le_trans hlen6 hlen7)
      have hpHi7 : ∀ r : Fin (2 ^ (k + 1)), pHi r < D7.gates.length := fun r =>
        lt_of_lt_of_le (hpHi5 r) (le_trans hlen6 hlen7)
      let pLoTop : Fin M → Nat := fun i => pLo ⟨M + i.val, by rw [h2M]; omega⟩
      let qLoHalf : Fin M → Nat := fun i => q ⟨i.val, by rw [h2M]; omega⟩
      obtain ⟨D8, m1, hWF8, hni8, _, hpref8, hlen8, hm1⟩ :=
        dag_vec_comb_exists D7 hWF7 false M pLoTop qLoHalf
          (fun i => hpLo7 _) (fun i => (hq _).1)
      let pHiBot : Fin M → Nat := fun i => pHi ⟨i.val, by rw [h2M]; omega⟩
      let qHiHalf : Fin M → Nat := fun i => q ⟨M + i.val, by rw [h2M]; omega⟩
      obtain ⟨D9, m2, hWF9, hni9, _, hpref9, hlen9, hm2⟩ :=
        dag_vec_comb_exists D8 hWF8 false M pHiBot qHiHalf
          (fun i => lt_of_lt_of_le (hpHi7 _) hlen8)
          (fun i => lt_of_lt_of_le (hq _).1 hlen8)
      let w : Fin (2 ^ (k + 2)) → Nat := fun r =>
        if hr1 : r.val < M then pLo ⟨r.val, by rw [h2M]; omega⟩
        else if hr2 : r.val < 2 * M then m1 ⟨r.val - M, by omega⟩
        else if hr3 : r.val < 3 * M then m2 ⟨r.val - 2 * M, by omega⟩
        else pHi ⟨r.val - 2 * M, by have h4M' : r.val < 4 * M := h4M ▸ r.isLt; rw [h2M]; omega⟩
      have hlen50 : D.gates.length ≤ D5.gates.length :=
        le_trans hlen20 (le_trans hlen3 (le_trans hlen4 hlen5))
      have hlen97 : D7.gates.length ≤ D9.gates.length := le_trans hlen8 hlen9
      have hlen95 : D5.gates.length ≤ D9.gates.length := le_trans hlen6 (le_trans hlen7 hlen97)
      have hlen90 : D.gates.length ≤ D9.gates.length := le_trans hlen50 hlen95
      have hpref90 : ∀ u < D.gates.length, D9.evalWire u = D.evalWire u := fun u hu => by
        have h2 := hpref20 u hu
        have h3 := hpref3 u (lt_of_lt_of_le hu hlen20)
        have h4 := hpref4 u (lt_of_lt_of_le hu (le_trans hlen20 hlen3))
        have h5 := hpref5 u (lt_of_lt_of_le hu (le_trans hlen20 (le_trans hlen3 hlen4)))
        have h6 := hpref6 u (lt_of_lt_of_le hu hlen50)
        have h7 := hpref7 u (lt_of_lt_of_le hu (le_trans hlen50 hlen6))
        have h8 := hpref8 u (lt_of_lt_of_le hu (le_trans hlen50 (le_trans hlen6 hlen7)))
        have h9 := hpref9 u (lt_of_lt_of_le hu (le_trans hlen50 (le_trans hlen6 (le_trans hlen7 hlen8))))
        rw [h9, h8, h7, h6, h5, h4, h3, h2]
      refine ⟨D9, w, hWF9, ?_, hpref90, hlen90, fun r => ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hni1 hni2 hni6 hni7 hni8 hni9
        have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3k : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hM_eq : M = 2 ^ k := rfl
        rw [h2k] at hni6 hni7 ⊢
        rw [h3k, hM_eq] at *
        omega
      · let A : Nat → NCPoly F n := fun i => if h : i < 2 ^ (k + 1) then D.evalWire (va ⟨i, h⟩) else 0
        let B : Nat → NCPoly F n := fun j => if h : j < 2 ^ (k + 1) then D.evalWire (vb ⟨j, h⟩) else 0
        have hA_s : ∀ i, 2 * M ≤ i → A i = 0 := fun i hi => by simp [A, h2M, show ¬ i < 2 * M by omega]
        have hB_s : ∀ j, 2 * M ≤ j → B j = 0 := fun j hj => by simp [B, h2M, show ¬ j < 2 * M by omega]
        let Alo : Nat → NCPoly F n := fun i => if i < M then A i else 0
        let Ahi : Nat → NCPoly F n := fun i => if i < M then A (M + i) else 0
        let Blo : Nat → NCPoly F n := fun j => if j < M then B j else 0
        let Bhi : Nat → NCPoly F n := fun j => if j < M then B (M + j) else 0
        have hAlo_eq : (fun i => if h : i < M then D2.evalWire (vaLo ⟨i, h⟩) else 0) = Alo := by
          funext i; by_cases hi : i < M
          · simp [Alo, A, hi, h2M, show i < 2 * M by omega, hpref20 _ (hva _), vaLo]
          · simp [Alo, hi]
        have hBlo_eq : (fun j => if h : j < M then D2.evalWire (vbLo ⟨j, h⟩) else 0) = Blo := by
          funext j; by_cases hj : j < M
          · simp [Blo, B, hj, h2M, show j < 2 * M by omega, hpref20 _ (hvb _), vbLo]
          · simp [Blo, hj]
        have hAhi_eq : (fun i => if h : i < M then D3.evalWire (vaHi ⟨i, h⟩) else 0) = Ahi := by
          funext i; by_cases hi : i < M
          · simp [Ahi, A, hi, h2M, show M + i < 2 * M by omega,
              hpref3 _ (lt_of_lt_of_le (hva _) hlen20), hpref20 _ (hva _), vaHi]
          · simp [Ahi, hi]
        have hBhi_eq : (fun j => if h : j < M then D3.evalWire (vbHi ⟨j, h⟩) else 0) = Bhi := by
          funext j; by_cases hj : j < M
          · simp [Bhi, B, hj, h2M, show M + j < 2 * M by omega,
              hpref3 _ (lt_of_lt_of_le (hvb _) hlen20), hpref20 _ (hvb _), vbHi]
          · simp [Bhi, hj]
        have hAsum_eq : (fun i => if h : i < M then D4.evalWire (aSum ⟨i, h⟩) else 0) =
            (fun i => Alo i + Ahi i) := by
          funext i; by_cases hi : i < M
          · have ha4 := hpref4 _ (lt_of_lt_of_le (haSum ⟨i, hi⟩).1 (le_trans hlen2 hlen3))
            have ha3 := hpref3 _ (lt_of_lt_of_le (haSum ⟨i, hi⟩).1 hlen2)
            have ha2 := hpref2 _ (haSum ⟨i, hi⟩).1
            simp only [hi, ↓reduceDIte]
            rw [ha4, ha3, ha2, (haSum ⟨i, hi⟩).2]
            simp [Alo, Ahi, A, hi, h2M, show i < 2 * M by omega, show M + i < 2 * M by omega,
              vaLo, vaHi]
          · simp [Alo, Ahi, hi]
        have hBsum_eq : (fun j => if h : j < M then D4.evalWire (bSum ⟨j, h⟩) else 0) =
            (fun j => Blo j + Bhi j) := by
          funext j; by_cases hj : j < M
          · have hb4 := hpref4 _ (lt_of_lt_of_le (hbSum ⟨j, hj⟩).1 hlen3)
            have hb3 := hpref3 _ (hbSum ⟨j, hj⟩).1
            simp only [hj, ↓reduceDIte]
            rw [hb4, hb3, (hbSum ⟨j, hj⟩).2]
            simp [Blo, Bhi, B, hj, h2M, show j < 2 * M by omega, show M + j < 2 * M by omega,
              hpref1 _ (hvb _), vbLo, vbHi]
          · simp [Blo, Bhi, hj]
        have hpoly2M : ∀ X Y : Nat → NCPoly F n, ∀ n0 : Nat,
            polyConv (2 ^ (k + 1)) X Y n0 = polyConv (2 * M) X Y n0 := fun X Y n0 => by rw [h2M]
        have hpoly4M : ∀ X Y : Nat → NCPoly F n, ∀ n0 : Nat,
            polyConv (4 * M) X Y n0 = polyConv (2 ^ (k + 2)) X Y n0 := fun X Y n0 => by rw [h4M]
        have hpLo_ev : ∀ s : Fin (2 ^ (k + 1)),
            D9.evalWire (pLo s) = polyConv (2 * M) Alo Blo s.val := fun s => by
          have hs := hpLo s
          have h9 := hpref9 _ (lt_of_lt_of_le hs.1 (le_trans hlen4 (le_trans hlen5
            (le_trans hlen6 (le_trans hlen7 hlen8)))))
          have h8 := hpref8 _ (lt_of_lt_of_le hs.1 (le_trans hlen4 (le_trans hlen5 (le_trans hlen6 hlen7))))
          have h7 := hpref7 _ (lt_of_lt_of_le hs.1 (le_trans hlen4 (le_trans hlen5 hlen6)))
          have h6 := hpref6 _ (lt_of_lt_of_le hs.1 (le_trans hlen4 hlen5))
          have h5 := hpref5 _ (lt_of_lt_of_le hs.1 hlen4)
          have h4 := hpref4 _ hs.1
          rw [h9, h8, h7, h6, h5, h4, hs.2, hpoly2M, hAlo_eq, hBlo_eq]
        have hpHi_ev : ∀ s : Fin (2 ^ (k + 1)),
            D9.evalWire (pHi s) = polyConv (2 * M) Ahi Bhi s.val := fun s => by
          have hs := hpHi s
          have h9 := hpref9 _ (lt_of_lt_of_le hs.1 (le_trans hlen5
            (le_trans hlen6 (le_trans hlen7 hlen8))))
          have h8 := hpref8 _ (lt_of_lt_of_le hs.1 (le_trans hlen5 (le_trans hlen6 hlen7)))
          have h7 := hpref7 _ (lt_of_lt_of_le hs.1 (le_trans hlen5 hlen6))
          have h6 := hpref6 _ (lt_of_lt_of_le hs.1 hlen5)
          have h5 := hpref5 _ hs.1
          rw [h9, h8, h7, h6, h5, hs.2, hpoly2M, hAhi_eq, hBhi_eq]
        have hq_ev : ∀ s : Fin (2 ^ (k + 1)),
            D9.evalWire (q s) =
              (polyConv (2 * M) (fun i => Alo i + Ahi i) (fun j => Blo j + Bhi j) s.val -
                polyConv (2 * M) Alo Blo s.val) -
              polyConv (2 * M) Ahi Bhi s.val := fun s => by
          have hs := hq s
          have h9 := hpref9 _ (lt_of_lt_of_le hs.1 hlen8)
          have h8 := hpref8 _ hs.1
          rw [h9, h8, hs.2]
          simp only [ite_true]
          rw [(hq1 s).2]
          simp only [ite_true]
          rw [hpref6 _ (hpHi5 s), hpref5 _ (hpHi s).1, (hpHi s).2,
            hpref5 _ (lt_of_lt_of_le (hpLo s).1 hlen4), hpref4 _ (hpLo s).1, (hpLo s).2,
            (hpMid s).2, hpoly2M, hpoly2M, hpoly2M, hAlo_eq, hBlo_eq, hAhi_eq, hBhi_eq,
            hAsum_eq, hBsum_eq]
        have hid := karatsuba_conv_identity (F := F) M A B hA_s hB_s r.val (h4M ▸ r.isLt)
        by_cases hr1 : r.val < M
        · simp only [w, hr1, ↓reduceDIte]
          refine ⟨lt_of_lt_of_le (hpLo7 _) hlen97, ?_⟩
          rw [← hpoly4M A B r.val, hid]
          simp only [hr1, ↓reduceIte]
          exact hpLo_ev _
        · by_cases hr2 : r.val < 2 * M
          · simp only [w, hr1, hr2, ↓reduceDIte]
            have hm := hm1 ⟨r.val - M, by omega⟩
            refine ⟨lt_of_lt_of_le hm.1 hlen9, ?_⟩
            rw [← hpoly4M A B r.val, hid]
            simp only [hr1, hr2, ↓reduceIte]
            let rlo : Fin (2 ^ (k + 1)) := ⟨r.val, by rw [h2M]; exact hr2⟩
            let rsub : Fin (2 ^ (k + 1)) := ⟨r.val - M, by rw [h2M]; omega⟩
            have hpLo_eq : pLoTop ⟨r.val - M, by omega⟩ = pLo rlo := by
              dsimp only [pLoTop, rlo]; congr 1; apply Fin.ext; dsimp; omega
            have hq_eq : qLoHalf ⟨r.val - M, by omega⟩ = q rsub := rfl
            have h1 := hpref8 _ (hpLo7 rlo)
            have h2 := hpref8 _ (hq rsub).1
            have h1b := hpref9 _ (lt_of_lt_of_le (hpLo7 rlo) hlen8)
            have h2b := hpref9 _ (lt_of_lt_of_le (hq rsub).1 hlen8)
            rw [hpref9 _ hm.1, hm.2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hpLo_eq, hq_eq, ← h1, ← h2, ← h1b, ← h2b, hpLo_ev rlo, hq_ev rsub]
          · by_cases hr3 : r.val < 3 * M
            · simp only [w, hr1, hr2, hr3, ↓reduceDIte]
              have hm := hm2 ⟨r.val - 2 * M, by omega⟩
              refine ⟨hm.1, ?_⟩
              rw [← hpoly4M A B r.val, hid]
              simp only [hr1, hr2, hr3, ↓reduceIte]
              let rhi : Fin (2 ^ (k + 1)) := ⟨r.val - 2 * M, by rw [h2M]; omega⟩
              let rsub : Fin (2 ^ (k + 1)) := ⟨r.val - M, by rw [h2M]; omega⟩
              have hpHi_eq : pHiBot ⟨r.val - 2 * M, by omega⟩ = pHi rhi := rfl
              have hq_eq : qHiHalf ⟨r.val - 2 * M, by omega⟩ = q rsub := by
                dsimp only [qHiHalf, rsub]; congr 1; apply Fin.ext; dsimp; omega
              have h1 := hpref9 _ (lt_of_lt_of_le (hpHi7 rhi) hlen8)
              have h2 := hpref9 _ (lt_of_lt_of_le (hq rsub).1 hlen8)
              rw [hm.2]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hpHi_eq, hq_eq, ← h1, ← h2, hpHi_ev rhi, hq_ev rsub]
            · simp only [w, hr1, hr2, hr3, ↓reduceDIte]
              refine ⟨lt_of_lt_of_le (hpHi7 _) hlen97, ?_⟩
              rw [← hpoly4M A B r.val, hid]
              simp only [hr1, hr2, hr3, ↓reduceIte]
              exact hpHi_ev _

/-- Recursive product-tree builder computing all coefficients of `prodRangeCoeffs F n l (2^m)`
via Karatsuba multiplication, adding `≤ 39 * 3^m` non-input gates over every ring `F`. -/
private theorem karatsubaTree_exists {F : Type*} [Ring F] {n : Nat} (m : Nat) :
    ∀ l : Nat, ∀ (D : NCArithDAG F n) (_hWF : D.WellFormed = true)
      (vZero vOne : Nat) (_hvZero : vZero < D.gates.length) (_hvOne : vOne < D.gates.length)
      (_heZero : D.evalWire vZero = 0) (_heOne : D.evalWire vOne = 1),
      ∃ (D' : NCArithDAG F n) (w : Fin (2 ^ (m + 1)) → Nat),
        D'.WellFormed = true ∧
        D'.nonInputSize ≤ D.nonInputSize + 39 * 3 ^ m ∧
        (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
        D.gates.length ≤ D'.gates.length ∧
        (∀ r : Fin (2 ^ (m + 1)), w r < D'.gates.length ∧
          D'.evalWire (w r) = prodRangeCoeffs F n l (2 ^ m) r.val) := by
  induction m with
  | zero =>
      intro l D hWF vZero vOne hvZero hvOne heZero heOne
      have h1 : ∀ r : Fin (2 ^ 1), prodRangeCoeffs F n l (2 ^ 0) r.val =
          if r.val = 0 then (if h : l < n then ncVar F ⟨l, h⟩ else 0) else 1 := by
        intro r
        rw [show (2 ^ 0 : Nat) = 1 by decide, prodRangeCoeffs_succ]
        rw [polyConv_eq_of_support (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) _ _
          (prodRangeCoeffs_support F n l 0) (factorPolyCoeffs_support F n (l + 0))]
        fin_cases r <;> simp [prodRangeCoeffs, factorPolyCoeffs]
      by_cases hl : l < n
      · obtain ⟨hWF1, hni1, _, _, hpref1, hlen1, hev1⟩ := dag_ext_gate D hWF (.var ⟨l, hl⟩) rfl
        dsimp only at hev1
        let D1 : NCArithDAG F n := ⟨D.gates ++ [.var ⟨l, hl⟩]⟩
        simp only [NCFlatGate.isNonInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hni1
        change D1.nonInputSize = D.nonInputSize at hni1
        let w : Fin (2 ^ 1) → Nat := fun r => if r.val = 0 then D.gates.length else vOne
        refine ⟨D1, w, hWF1, by omega, hpref1, hlen1.le, fun r => ?_⟩
        rw [h1 r]
        fin_cases r
        · simp only [w, ↓reduceIte, hl, ↓reduceDIte]
          exact ⟨hlen1, hev1⟩
        · simp only [w, Nat.one_ne_zero, ↓reduceIte]
          exact ⟨lt_trans hvOne hlen1, by rw [hpref1 _ hvOne, heOne]⟩
      · let w : Fin (2 ^ 1) → Nat := fun r => if r.val = 0 then vZero else vOne
        refine ⟨D, w, hWF, by simp, fun _ _ => rfl, le_refl _, fun r => ?_⟩
        rw [h1 r]
        fin_cases r
        · simp only [w, ↓reduceIte, hl, ↓reduceDIte]
          exact ⟨hvZero, heZero⟩
        · simp only [w, Nat.one_ne_zero, ↓reduceIte]
          exact ⟨hvOne, heOne⟩
  | succ m ih =>
      intro l D hWF vZero vOne hvZero hvOne heZero heOne
      obtain ⟨D1, va, hWF1, hni1, hpref1, hlen1, hva⟩ :=
        ih l D hWF vZero vOne hvZero hvOne heZero heOne
      obtain ⟨D2, vb, hWF2, hni2, hpref2, hlen2, hvb⟩ :=
        ih (l + 2 ^ m) D1 hWF1 vZero vOne (lt_of_lt_of_le hvZero hlen1) (lt_of_lt_of_le hvOne hlen1)
          (by rw [hpref1 _ hvZero, heZero]) (by rw [hpref1 _ hvOne, heOne])
      obtain ⟨D3, w, hWF3, hni3, hpref3, hlen3, hw⟩ :=
        appendKaratsuba_exists (m + 1) D2 hWF2 va vb
          (fun i => lt_of_lt_of_le (hva i).1 hlen2) (fun j => (hvb j).1)
      refine ⟨D3, w, hWF3, ?_, ?_, le_trans hlen1 (le_trans hlen2 hlen3), fun r => ?_⟩
      · have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h3p]
        omega
      · intro u hu
        exact (hpref3 u (lt_of_lt_of_le (lt_of_lt_of_le hu hlen1) hlen2)).trans
          ((hpref2 u (lt_of_lt_of_le hu hlen1)).trans (hpref1 u hu))
      · obtain ⟨hwr, hewr⟩ := hw r
        refine ⟨hwr, ?_⟩
        rw [hewr]
        have hA : (fun i => if h : i < 2 ^ (m + 1) then D2.evalWire (va ⟨i, h⟩) else 0) =
            prodRangeCoeffs F n l (2 ^ m) := by
          funext i
          by_cases hi : i < 2 ^ (m + 1)
          · simp only [hi, ↓reduceDIte, hpref2 _ (hva _).1, (hva _).2]
          · have hpow : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
              have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
              rw [Nat.pow_succ]; omega
            simp only [hi, ↓reduceDIte]
            exact (prodRangeCoeffs_support F n l (2 ^ m) i (by omega)).symm
        have hB : (fun j => if h : j < 2 ^ (m + 1) then D2.evalWire (vb ⟨j, h⟩) else 0) =
            prodRangeCoeffs F n (l + 2 ^ m) (2 ^ m) := by
          funext j
          by_cases hj : j < 2 ^ (m + 1)
          · simp only [hj, ↓reduceDIte, (hvb _).2]
          · have hpow : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
              have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
              rw [Nat.pow_succ]; omega
            simp only [hj, ↓reduceDIte]
            exact (prodRangeCoeffs_support F n (l + 2 ^ m) (2 ^ m) j (by omega)).symm
        rw [hA, hB]
        have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        have hpowL : 2 ^ m + 2 ^ m + 1 ≤ 2 ^ (m + 2) := by
          have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        rw [hpow2, prodRangeCoeffs_split F n l (2 ^ m) (2 ^ m) (2 ^ (m + 2)) hpowL r.val]

/-- **CH '23 Proposition 4b — Subquadratic Karatsuba (`prop4b_karatsuba_ub`, `[CH23-E5]`):**
Over **every** ring `F` (including every field and `ZMod 2`, without dividing by `2`) and every `1 ≤ n`,
ONE (non-homogeneous) DAG `C : NCArithDAG F n` of size `(C.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3`
simultaneously computes all ordered symmetric polynomials `orderedSymPoly F n d.val` (`d : Fin (n + 1)`). -/
theorem prop4b_karatsuba_ub (F : Type*) [Ring F] {n : Nat} (hn : 1 ≤ n) :
    ∃ C : NCArithDAG F n,
      C.WellFormed = true ∧
      (C.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3 ∧
      C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) := by
  let D0 : NCArithDAG F n := ⟨[.const 0, .const 1]⟩
  let m : Nat := Nat.clog 2 n
  have hWF0 : D0.WellFormed = true := rfl
  have he0 : D0.evalWire 0 = 0 := by rw [D0.evalWire_const 0 rfl, ncConst_zero]
  have he1 : D0.evalWire 1 = 1 := by rw [D0.evalWire_const 1 rfl, ncConst_one]
  obtain ⟨D, w, hWF, hni, _, _, hw⟩ :=
    karatsubaTree_exists (F := F) (n := n) m 0 D0 hWF0 0 1 (by simp [D0]) (by simp [D0]) he0 he1
  have hni0 : D0.nonInputSize = 0 := by simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput]
  have hn_le : n ≤ 2 ^ m := Nat.le_pow_clog (by decide) n
  have hni_nat : D.nonInputSize ≤ 39 * 3 ^ m := by omega
  have h3pow : ((3 : ℝ) ^ m) ≤ 3 * (n : ℝ) ^ Real.logb 2 3 := by
    by_cases hm0 : m = 0
    · simp only [hm0, pow_zero]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.logb 2 3 := Real.logb_nonneg one_lt_two (by norm_num)
      have hp1 : 1 ≤ (n : ℝ) ^ Real.logb 2 3 := Real.one_le_rpow hn1 hlog_nn
      linarith
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn_gt1 : 1 < n := by
        by_contra hle
        have hn1 : n = 1 := by omega
        subst hn1
        simp [m] at hm0
      have hlt : 2 ^ (m - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn_gt1
      have hle_nat : 2 ^ (m - 1) ≤ n := le_of_lt hlt
      have hle_real : (2 : ℝ) ^ (m - 1) ≤ (n : ℝ) := by exact_mod_cast hle_nat
      have hlog_nn : 0 ≤ Real.logb 2 3 := Real.logb_nonneg one_lt_two (by norm_num)
      have hrpow_le : ((2 : ℝ) ^ (m - 1)) ^ Real.logb 2 3 ≤ (n : ℝ) ^ Real.logb 2 3 :=
        Real.rpow_le_rpow (by positivity) hle_real hlog_nn
      have h2_eq : ((2 : ℝ) ^ (m - 1)) ^ Real.logb 2 3 = (3 : ℝ) ^ (m - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (m - 1), ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
          Real.rpow_natCast]
      have h3m_eq : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [h3m_eq, ← h2_eq]
      nlinarith
  have hreal : (D.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3 := by
    have h1 : (D.nonInputSize : ℝ) ≤ 39 * (3 : ℝ) ^ m := by exact_mod_cast hni_nat
    linarith
  refine ⟨D, hWF, hreal, fun d => ?_⟩
  have hsub_lt : 2 ^ m - d.val < 2 ^ (m + 1) := by
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.pow_succ]; omega
  refine ⟨w ⟨2 ^ m - d.val, hsub_lt⟩, (hw _).1, ?_⟩
  rw [(hw _).2]
  exact prodRangeCoeffs_zero_ge F hn_le (Nat.le_of_lt_succ d.isLt)

/-- Explicit characteristic-`2` instantiation (`ZMod 2`, without dividing by `2`) of CH '23
Proposition 4b (`[CH23-E5]`). -/
theorem prop4b_karatsuba_char2_ub {n : Nat} (hn : 1 ≤ n) :
    ∃ C : NCArithDAG (ZMod 2) n,
      C.WellFormed = true ∧
      (C.nonInputSize : ℝ) ≤ 117 * (n : ℝ) ^ Real.logb 2 3 ∧
      C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly (ZMod 2) n d.val) :=
  prop4b_karatsuba_ub (ZMod 2) hn

/-- **CH '23 Central Homogeneous vs Non-Homogeneous Separation (`prop4b_karatsuba_separates_homog_centrally`):**
Since `3 ^ 5 < 2 ^ 8` (`log₂ 3 < 8/5 < 2`), over **every** field `F` (including `ZMod 2`) and for
every `s ≥ 5` with `n = 2 ^ (5 * s)`, the Karatsuba non-homogeneous DAG for `OS_n^{n/2}` is strictly
smaller than **every** homogeneous DAG computing `OS_n^{n/2}`. -/
theorem prop4b_karatsuba_separates_homog_centrally (F : Type*) [Field F] {s : Nat} (hs : 5 ≤ s) :
    3 ^ 5 < 2 ^ 8 ∧
    let n : Nat := 2 ^ (5 * s)
    ∃ C_nonhomog : NCArithDAG F n,
      C_nonhomog.WellFormed = true ∧
      C_nonhomog.nonInputSize ≤ 39 * 3 ^ (5 * s) ∧
      C_nonhomog.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) ∧
      ∀ C_homog : NCArithDAG F n,
        C_homog.WellFormed = true → C_homog.IsHomogCircuit →
        C_homog.Computes (orderedSymPoly F n (n / 2)) →
        C_nonhomog.nonInputSize < C_homog.nonScalarSize ∧
        C_nonhomog.nonInputSize < C_homog.nonInputSize := by
  refine ⟨by decide, ?_⟩
  intro n
  let D0 : NCArithDAG F n := ⟨[.const 0, .const 1]⟩
  have hWF0 : D0.WellFormed = true := rfl
  have he0 : D0.evalWire 0 = 0 := by rw [D0.evalWire_const 0 rfl, ncConst_zero]
  have he1 : D0.evalWire 1 = 1 := by rw [D0.evalWire_const 1 rfl, ncConst_one]
  obtain ⟨D, w, hWF, hni, _, _, hw⟩ :=
    karatsubaTree_exists (F := F) (n := n) (5 * s) 0 D0 hWF0 0 1 (by simp [D0]) (by simp [D0]) he0 he1
  have hni0 : D0.nonInputSize = 0 := by simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput]
  have hni_le : D.nonInputSize ≤ 39 * 3 ^ (5 * s) := by omega
  have hn_ge4 : 4 ≤ n := by
    have hp : 2 ^ 25 ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨D, hWF, hni_le, fun d => ?_, fun C_homog hWF_h hHom_h hComp_h => ?_⟩
  · have hsub_lt : 2 ^ (5 * s) - d.val < 2 ^ (5 * s + 1) := by
      have hp : 1 ≤ 2 ^ (5 * s) := Nat.one_le_pow _ 2 (by decide)
      rw [Nat.pow_succ]; omega
    refine ⟨w ⟨2 ^ (5 * s) - d.val, hsub_lt⟩, (hw _).1, ?_⟩
    rw [(hw _).2]
    exact prodRangeCoeffs_zero_ge F (le_refl n) (Nat.le_of_lt_succ d.isLt)
  · have hhom_lb := thm3_central_orderedSymPoly_quadratic_lb hn_ge4 C_homog hWF_h hHom_h hComp_h
    have hbase : 780 < 4 ^ s := by
      have h4_5 : 4 ^ 5 ≤ 4 ^ s := Nat.pow_le_pow_right (by decide) hs
      have hlt : 780 < 4 ^ 5 := by decide
      omega
    have hpow_le : (4 * 243) ^ s ≤ 1024 ^ s := Nat.pow_le_pow_left (by decide) s
    have h20_lt : 20 * D.nonInputSize < n * n := by
      calc 20 * D.nonInputSize
          ≤ 20 * (39 * 3 ^ (5 * s)) := Nat.mul_le_mul_left 20 hni_le
        _ = 780 * 243 ^ s := by rw [pow_mul]; norm_num [← mul_assoc]
        _ < 4 ^ s * 243 ^ s := Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide))
        _ = (4 * 243) ^ s := (Nat.mul_pow 4 243 s).symm
        _ ≤ 1024 ^ s := hpow_le
        _ = n * n := (by
            dsimp only [n]
            rw [← pow_add, show 5 * s + 5 * s = 10 * s by omega, pow_mul]
            norm_num : n * n = 1024 ^ s).symm
    have hlt_ns : D.nonInputSize < C_homog.nonScalarSize := by omega
    exact ⟨hlt_ns, lt_of_lt_of_le hlt_ns C_homog.nonScalarSize_le_nonInputSize⟩

/-- Appends an arbitrary `F`-linear combination `∑ (c, v)` using ONLY scalar-const gates and
additions, leaving `nonScalarSize` strictly unchanged (`0` new non-scalar gates). -/
private theorem dag_append_linComb {F : Type*} [Field F] {n : Nat}
    (D : NCArithDAG F n) (hWF : D.WellFormed = true) (vZero : Nat) (hvZero : vZero < D.gates.length)
    (heZero : D.evalWire vZero = 0) (terms : List (F × Nat))
    (hterms : ∀ p ∈ terms, p.2 < D.gates.length) :
    ∃ (D' : NCArithDAG F n) (wout : Nat),
      D'.WellFormed = true ∧ D'.nonScalarSize = D.nonScalarSize ∧
      (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
      D.gates.length ≤ D'.gates.length ∧ wout < D'.gates.length ∧
      D'.evalWire wout = (terms.map fun p => ncConst p.1 * D.evalWire p.2).sum := by
  induction terms with
  | nil =>
      refine ⟨D, vZero, hWF, rfl, fun _ _ => rfl, le_refl _, hvZero, by simp [heZero]⟩
  | cons hd tl ih =>
      obtain ⟨D1, wtl, hWF1, hns1, hpref1, hlen1, hwtl, hewtl⟩ :=
        ih fun p hp => hterms p (List.mem_cons_of_mem hd hp)
      have hhd_lt : hd.2 < D.gates.length := hterms hd (by simp)
      have hhd_1 : hd.2 < D1.gates.length := lt_of_lt_of_le hhd_lt hlen1
      obtain ⟨hWF2, _, _, hns2_eq, hpref2, hlen2, hev2⟩ := dag_ext_gate D1 hWF1 (.const hd.1) rfl
      dsimp only at hev2
      have hns2 : (⟨D1.gates ++ [.const hd.1]⟩ : NCArithDAG F n).nonScalarSize =
          D1.nonScalarSize := hns2_eq fun _ _ h => by cases h
      let D2 : NCArithDAG F n := ⟨D1.gates ++ [.const hd.1]⟩
      have hhd_2 : hd.2 < D2.gates.length := lt_trans hhd_1 hlen2
      have hvc_2 : D1.gates.length < D2.gates.length := hlen2
      have hvalM : (NCFlatGate.mul (F := F) (n := n) D1.gates.length hd.2).valid
          D2.gates.length = true := by simp [NCFlatGate.valid, hvc_2, hhd_2]
      obtain ⟨hWF3, _, _, hns3_eq, hpref3, hlen3, hev3⟩ := dag_ext_gate D2 hWF2 _ hvalM
      dsimp only at hev3
      have hns3 : (⟨D2.gates ++ [.mul D1.gates.length hd.2]⟩ : NCArithDAG F n).nonScalarSize =
          D2.nonScalarSize := hns3_eq fun p q hpq => by
        cases hpq
        left
        rw [hev2]
        exact NCArithDAG.isConstNCPoly_ncConst hd.1
      let D3 : NCArithDAG F n := ⟨D2.gates ++ [.mul D1.gates.length hd.2]⟩
      have hwtl_3 : wtl < D3.gates.length := lt_trans (lt_trans hwtl hlen2) hlen3
      have htm_3 : D2.gates.length < D3.gates.length := hlen3
      have hvalA : (NCFlatGate.add (F := F) (n := n) D2.gates.length wtl).valid
          D3.gates.length = true := by simp [NCFlatGate.valid, htm_3, hwtl_3]
      obtain ⟨hWF4, _, _, hns4_eq, hpref4, hlen4, hev4⟩ := dag_ext_gate D3 hWF3 _ hvalA
      dsimp only at hev4
      have hns4 : (⟨D3.gates ++ [.add D2.gates.length wtl]⟩ : NCArithDAG F n).nonScalarSize =
          D3.nonScalarSize := hns4_eq fun _ _ h => by cases h
      let D4 : NCArithDAG F n := ⟨D3.gates ++ [.add D2.gates.length wtl]⟩
      refine ⟨D4, D3.gates.length, hWF4, hns4.trans (hns3.trans (hns2.trans hns1)), ?_,
        le_trans hlen1 (le_trans hlen2.le (le_trans hlen3.le hlen4.le)), hlen4, ?_⟩
      · intro u hu
        have hu1 := lt_of_lt_of_le hu hlen1
        exact (hpref4 u (lt_trans (lt_trans hu1 hlen2) hlen3)).trans
          ((hpref3 u (lt_trans hu1 hlen2)).trans ((hpref2 u hu1).trans (hpref1 u hu)))
      · simp only [List.map_cons, List.sum_cons]
        rw [hev4, hev3, hev2, hpref2 _ hhd_1, hpref1 _ hhd_lt,
          hpref3 _ (lt_trans hwtl hlen2), hpref2 _ hwtl, hewtl]

/-- Batched `Fin M` linear-combination extension preserving `nonScalarSize`. -/
private theorem dag_append_linComb_fin {F : Type*} [Field F] {n M : Nat}
    (D : NCArithDAG F n) (hWF : D.WellFormed = true) (vZero : Nat) (hvZero : vZero < D.gates.length)
    (heZero : D.evalWire vZero = 0) (terms : Fin M → List (F × Nat))
    (hterms : ∀ k p, p ∈ terms k → p.2 < D.gates.length) :
    ∃ (D' : NCArithDAG F n) (wout : Fin M → Nat),
      D'.WellFormed = true ∧ D'.nonScalarSize = D.nonScalarSize ∧
      (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
      D.gates.length ≤ D'.gates.length ∧
      (∀ k : Fin M, wout k < D'.gates.length ∧
        D'.evalWire (wout k) = ((terms k).map fun p => ncConst p.1 * D.evalWire p.2).sum) := by
  have hloop : ∀ m : Nat, m ≤ M →
      ∃ (D' : NCArithDAG F n) (wout : Fin M → Nat),
        D'.WellFormed = true ∧ D'.nonScalarSize = D.nonScalarSize ∧
        (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
        D.gates.length ≤ D'.gates.length ∧
        (∀ k : Fin M, k.val < m → wout k < D'.gates.length ∧
          D'.evalWire (wout k) = ((terms k).map fun p => ncConst p.1 * D.evalWire p.2).sum) := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨D, fun _ => 0, hWF, rfl, fun _ _ => rfl, le_refl _, fun k hk => by omega⟩
    | succ m ih =>
        obtain ⟨D1, w1, hWF1, hns1, hpref1, hlen1, hw1⟩ := ih (by omega)
        let idx : Fin M := ⟨m, hm⟩
        obtain ⟨D2, widx, hWF2, hns2, hpref2, hlen2, hwidx, hewidx⟩ :=
          dag_append_linComb D1 hWF1 vZero (lt_of_lt_of_le hvZero hlen1)
            (by rw [hpref1 _ hvZero, heZero]) (terms idx)
            (fun p hp => lt_of_lt_of_le (hterms idx p hp) hlen1)
        refine ⟨D2, fun k => if k.val = m then widx else w1 k, hWF2, hns2.trans hns1,
          fun u hu => (hpref2 u (lt_of_lt_of_le hu hlen1)).trans (hpref1 u hu),
          le_trans hlen1 hlen2, fun k hk => ?_⟩
        by_cases hkm : k.val = m
        · have hkeq : k = idx := Fin.ext hkm
          subst hkeq
          simp only [idx, ↓reduceIte]
          refine ⟨hwidx, ?_⟩
          rw [hewidx]
          congr 1
          refine List.map_congr_left fun p hp => ?_
          rw [hpref1 p.2 (hterms idx p hp)]
        · obtain ⟨hwk, hewk⟩ := hw1 k (by omega)
          simp only [hkm, ↓reduceIte]
          refine ⟨lt_of_lt_of_le hwk hlen2, ?_⟩
          rw [hpref2 _ hwk, hewk]
  obtain ⟨D', wout, hWF', hns', hpref', hlen', hw'⟩ := hloop M (le_refl M)
  exact ⟨D', wout, hWF', hns', hpref', hlen', fun k => hw' k k.isLt⟩

/-- Vandermonde evaluation-interpolation convolution gadget over any field `F` with `n + 1` distinct
points: multiplies degree-`a` and degree-`b` wire vectors (`a + b ≤ n`) using at most `a + b + 1`
non-scalar multiplications via `Matrix.vandermonde` inversion. -/
private theorem vandermondeMul_exists {F : Type*} [Field F] {n : Nat}
    (pts : Fin (n + 1) ↪ F)
    (D : NCArithDAG F n) (hWF : D.WellFormed = true) (vZero : Nat) (hvZero : vZero < D.gates.length)
    (heZero : D.evalWire vZero = 0) {a b : Nat} (hab : a + b ≤ n)
    (va : Fin (a + 1) → Nat) (vb : Fin (b + 1) → Nat)
    (hva : ∀ i, va i < D.gates.length) (hvb : ∀ j, vb j < D.gates.length) :
    ∃ (D' : NCArithDAG F n) (vc : Fin (a + b + 1) → Nat),
      D'.WellFormed = true ∧
      D'.nonScalarSize ≤ D.nonScalarSize + (a + b + 1) ∧
      (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
      D.gates.length ≤ D'.gates.length ∧
      (∀ k : Fin (a + b + 1), vc k < D'.gates.length ∧
        D'.evalWire (vc k) = polyConv (a + b + 1)
          (fun i => if h : i < a + 1 then D.evalWire (va ⟨i, h⟩) else 0)
          (fun j => if h : j < b + 1 then D.evalWire (vb ⟨j, h⟩) else 0) k.val) := by
  let M : Nat := a + b + 1
  let α : Fin M → F := fun r => pts ⟨r.val, by omega⟩
  have hα_inj : Function.Injective α := fun r₁ r₂ h =>
    Fin.ext (congrArg (Fin.val (n := n + 1)) (pts.injective h))
  let V : Matrix (Fin M) (Fin M) F := Matrix.vandermonde α
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj)
  let termsA : Fin M → List (F × Nat) := fun r => List.ofFn fun i : Fin (a + 1) => (α r ^ i.val, va i)
  let termsB : Fin M → List (F × Nat) := fun r => List.ofFn fun j : Fin (b + 1) => (α r ^ j.val, vb j)
  obtain ⟨D1, ea, hWF1, hns1, hpref1, hlen1, hea⟩ :=
    dag_append_linComb_fin D hWF vZero hvZero heZero termsA (fun r p hp => by
      simp only [termsA, List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩
      exact hva i)
  obtain ⟨D2, eb, hWF2, hns2, hpref2, hlen2, heb⟩ :=
    dag_append_linComb_fin D1 hWF1 vZero (lt_of_lt_of_le hvZero hlen1)
      (by rw [hpref1 _ hvZero, heZero]) termsB (fun r p hp => by
      simp only [termsB, List.mem_ofFn] at hp
      rcases hp with ⟨j, rfl⟩
      exact lt_of_lt_of_le (hvb j) hlen1)
  have hmul_loop : ∀ m : Nat, m ≤ M →
      ∃ (D' : NCArithDAG F n) (ym : Fin M → Nat),
        D'.WellFormed = true ∧ D'.nonScalarSize ≤ D2.nonScalarSize + m ∧
        (∀ u < D2.gates.length, D'.evalWire u = D2.evalWire u) ∧
        D2.gates.length ≤ D'.gates.length ∧
        (∀ r : Fin M, r.val < m → ym r < D'.gates.length ∧
          D'.evalWire (ym r) = D2.evalWire (ea r) * D2.evalWire (eb r)) := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨D2, fun _ => 0, hWF2, by simp, fun _ _ => rfl, le_refl _, fun r hr => by omega⟩
    | succ m ih =>
        obtain ⟨D3, ym1, hWF3, hns3, hpref3, hlen3, hym1⟩ := ih (by omega)
        let idx : Fin M := ⟨m, hm⟩
        have hea3 : ea idx < D3.gates.length := lt_of_lt_of_le (lt_of_lt_of_le (hea idx).1 hlen2) hlen3
        have heb3 : eb idx < D3.gates.length := lt_of_lt_of_le (heb idx).1 hlen3
        have hval : (NCFlatGate.mul (F := F) (n := n) (ea idx) (eb idx)).valid
            D3.gates.length = true := by simp [NCFlatGate.valid, hea3, heb3]
        obtain ⟨hWF4, _, hns4, _, hpref4, hlen4, hev4⟩ := dag_ext_gate D3 hWF3 _ hval
        dsimp only at hev4
        let D4 : NCArithDAG F n := ⟨D3.gates ++ [.mul (ea idx) (eb idx)]⟩
        change D4.nonScalarSize ≤
          D3.nonScalarSize + (if (NCFlatGate.mul (ea idx) (eb idx)).isNonInput then 1 else 0) at hns4
        simp only [NCFlatGate.isNonInput, ite_true] at hns4
        refine ⟨D4, fun r => if r.val = m then D3.gates.length else ym1 r, hWF4, by omega,
          fun u hu => (hpref4 u (lt_of_lt_of_le hu hlen3)).trans (hpref3 u hu),
          le_trans hlen3 hlen4.le, fun r hr => ?_⟩
        by_cases hrm : r.val = m
        · have hreq : r = idx := Fin.ext hrm
          subst hreq
          simp only [idx, ↓reduceIte]
          refine ⟨hlen4, ?_⟩
          rw [hev4, hpref3 _ (lt_of_lt_of_le (hea idx).1 hlen2), hpref3 _ (heb idx).1]
        · obtain ⟨hymr, heymr⟩ := hym1 r (by omega)
          simp only [hrm, ↓reduceIte]
          exact ⟨lt_trans hymr hlen4, by rw [hpref4 _ hymr, heymr]⟩
  obtain ⟨D3, ym, hWF3, hns3, hpref3, hlen3, hym⟩ := hmul_loop M (le_refl M)
  let termsV : Fin M → List (F × Nat) := fun k => List.ofFn fun r : Fin M => ((V⁻¹) k r, ym r)
  obtain ⟨D4, vc, hWF4, hns4, hpref4, hlen4, hvc⟩ :=
    dag_append_linComb_fin D3 hWF3 vZero (lt_of_lt_of_le hvZero (le_trans hlen1 (le_trans hlen2 hlen3)))
      (by rw [hpref3 _ (lt_of_lt_of_le hvZero (le_trans hlen1 hlen2)),
        hpref2 _ (lt_of_lt_of_le hvZero hlen1), hpref1 _ hvZero, heZero])
      termsV (fun k p hp => by
        simp only [termsV, List.mem_ofFn] at hp
        rcases hp with ⟨r, rfl⟩
        exact (hym r r.isLt).1)
  have hlen40 : D.gates.length ≤ D4.gates.length :=
    le_trans hlen1 (le_trans hlen2 (le_trans hlen3 hlen4))
  have hpref40 : ∀ u < D.gates.length, D4.evalWire u = D.evalWire u := fun u hu => by
    have hu1 := lt_of_lt_of_le hu hlen1
    have hu2 := lt_of_lt_of_le hu1 hlen2
    have hu3 := lt_of_lt_of_le hu2 hlen3
    rw [hpref4 u hu3, hpref3 u hu2, hpref2 u hu1, hpref1 u hu]
  have hconst_mul : ∀ (c : F) (X : NCPoly F n) (w : List (Fin n)),
      ncCoeff w (ncConst c * X) = c * ncCoeff w X := fun c X w => by
    rw [ncCoeff_mul, Finset.sum_eq_single ⟨0, by simp⟩]
    · simp [ncCoeff_ncConst]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have htake : w.take j.val ≠ [] := fun h => by
        have hl := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hl
        have := j.isLt
        omega
      simp [ncCoeff_ncConst, htake]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨D4, vc, hWF4, by omega, hpref40, hlen40, fun k => ?_⟩
  refine ⟨(hvc k).1, ?_⟩
  apply ncCoeff_ext; intro w
  let A_ext : Nat → NCPoly F n := fun i => if h : i < a + 1 then D.evalWire (va ⟨i, h⟩) else 0
  let B_ext : Nat → NCPoly F n := fun j => if h : j < b + 1 then D.evalWire (vb ⟨j, h⟩) else 0
  have hA_supp : ∀ i, a + 1 ≤ i → A_ext i = 0 := fun i hi => by
    simp only [A_ext, show ¬ i < a + 1 by omega, ↓reduceDIte]
  have hB_supp : ∀ j, b + 1 ≤ j → B_ext j = 0 := fun j hj => by
    simp only [B_ext, show ¬ j < b + 1 by omega, ↓reduceDIte]
  let cVec : Fin M → F := fun t =>
    ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
      if i.val + j.val = t.val then ncCoeff w (A_ext i.val * B_ext j.val) else 0
  let yVec : Fin M → F := fun r => ncCoeff w (D3.evalWire (ym r))
  have hy_eq : yVec = V *ᵥ cVec := by
    ext r
    have hEAr : D2.evalWire (ea r) = ∑ i : Fin (a + 1), ncConst (α r ^ i.val) * A_ext i.val := by
      rw [hpref2 _ (hea r).1, (hea r).2]
      simp only [termsA, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A_ext, i.isLt, ↓reduceDIte]
    have hEBr : D2.evalWire (eb r) = ∑ j : Fin (b + 1), ncConst (α r ^ j.val) * B_ext j.val := by
      rw [(heb r).2]
      simp only [termsB, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [B_ext, j.isLt, ↓reduceDIte, hpref1 _ (hvb j)]
    have hmul_sum : D3.evalWire (ym r) =
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          ncConst (α r ^ (i.val + j.val)) * (A_ext i.val * B_ext j.val) := by
      rw [(hym r r.isLt).2, hEAr, hEBr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      apply ncCoeff_ext; intro u
      rw [hconst_mul, ncCoeff_mul, ncCoeff_mul]
      calc ∑ p : Fin (u.length + 1),
            ncCoeff (u.take p.val) (ncConst (α r ^ i.val) * A_ext i.val) *
              ncCoeff (u.drop p.val) (ncConst (α r ^ j.val) * B_ext j.val)
          = ∑ p : Fin (u.length + 1),
              (α r ^ i.val * ncCoeff (u.take p.val) (A_ext i.val)) *
                (α r ^ j.val * ncCoeff (u.drop p.val) (B_ext j.val)) := by
            refine Finset.sum_congr rfl fun p _ => by rw [hconst_mul, hconst_mul]
        _ = ∑ p : Fin (u.length + 1),
              α r ^ (i.val + j.val) *
                (ncCoeff (u.take p.val) (A_ext i.val) * ncCoeff (u.drop p.val) (B_ext j.val)) := by
            refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
        _ = α r ^ (i.val + j.val) *
              ∑ p : Fin (u.length + 1),
                ncCoeff (u.take p.val) (A_ext i.val) * ncCoeff (u.drop p.val) (B_ext j.val) :=
            (Finset.mul_sum _ _ _).symm
    dsimp only [yVec]
    rw [hmul_sum, ncCoeff_sum]
    simp_rw [ncCoeff_sum, hconst_mul]
    have hVmul : (V *ᵥ cVec) r = ∑ t : Fin M,
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          if i.val + j.val = t.val then α r ^ t.val * ncCoeff w (A_ext i.val * B_ext j.val)
          else 0 := by
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, cVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by
          split_ifs <;> simp
    have hVmul_swap : (V *ᵥ cVec) r =
        ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
          α r ^ (i.val + j.val) * ncCoeff w (A_ext i.val * B_ext j.val) := by
      rw [hVmul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij_lt : i.val + j.val < M := by have := i.isLt; have := j.isLt; omega
      rw [Finset.sum_eq_single ⟨i.val + j.val, hij_lt⟩]
      · simp
      · intro t _ ht
        have hne : i.val + j.val ≠ t.val := fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hVmul_swap]
  have hvc_w : ncCoeff w (D4.evalWire (vc k)) = (V⁻¹ *ᵥ yVec) k := by
    rw [(hvc k).2]
    simp only [termsV, List.map_ofFn, Function.comp_def, Fin.sum_ofFn, ncCoeff_sum]
    simp only [Matrix.mulVec, dotProduct, yVec]
    refine Finset.sum_congr rfl fun r _ => hconst_mul _ _ w
  rw [hvc_w, hy_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mulVec]
  dsimp only [cVec]
  rw [polyConv_eq_of_support (by omega : a + 1 ≤ M) (by omega : b + 1 ≤ M) A_ext B_ext hA_supp hB_supp,
    ncCoeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ncCoeff_sum]
  refine Finset.sum_congr rfl fun j _ => by
    by_cases h : i.val + j.val = k.val <;> simp [h]

/-- Divide-and-conquer Vandermonde tree builder computing `prodRangeCoeffs F n l len` for
`1 ≤ len` and `l + len ≤ n` using `≤ len * Nat.clog 2 len + 2 * len - 2` non-scalar gates. -/
private theorem vandermondeTree_exists {F : Type*} [Field F] {n : Nat}
    (pts : Fin (n + 1) ↪ F) (len : Nat) :
    ∀ l : Nat, 1 ≤ len → l + len ≤ n →
      ∀ (D : NCArithDAG F n) (_hWF : D.WellFormed = true)
        (vZero vOne : Nat) (_hvZero : vZero < D.gates.length) (_hvOne : vOne < D.gates.length)
        (_heZero : D.evalWire vZero = 0) (_heOne : D.evalWire vOne = 1),
        ∃ (D' : NCArithDAG F n) (w : Fin (len + 1) → Nat),
          D'.WellFormed = true ∧
          D'.nonScalarSize + 2 ≤ D.nonScalarSize + len * Nat.clog 2 len + 2 * len ∧
          (∀ u < D.gates.length, D'.evalWire u = D.evalWire u) ∧
          D.gates.length ≤ D'.gates.length ∧
          (∀ r : Fin (len + 1), w r < D'.gates.length ∧
            D'.evalWire (w r) = prodRangeCoeffs F n l len r.val) := by
  induction len using Nat.strong_induction_on with
  | h len ih =>
      intro l hlen hln D hWF vZero vOne hvZero hvOne heZero heOne
      by_cases h1 : len = 1
      · subst h1
        have hl_lt : l < n := by omega
        obtain ⟨hWF1, _, _, hns1_eq, hpref1, hlen1, hev1⟩ :=
          dag_ext_gate D hWF (.var ⟨l, hl_lt⟩) rfl
        dsimp only at hev1
        have hns1 : (⟨D.gates ++ [.var ⟨l, hl_lt⟩]⟩ : NCArithDAG F n).nonScalarSize =
            D.nonScalarSize := hns1_eq fun _ _ h => by cases h
        let D1 : NCArithDAG F n := ⟨D.gates ++ [.var ⟨l, hl_lt⟩]⟩
        let w : Fin 2 → Nat := fun r => if r.val = 0 then D.gates.length else vOne
        refine ⟨D1, w, hWF1, ?_, hpref1, hlen1.le, fun r => ?_⟩
        · have hc1 : Nat.clog 2 1 = 0 := by simp
          rw [hns1, hc1]
        · have hp : ∀ r : Fin 2, prodRangeCoeffs F n l 1 r.val =
              if r.val = 0 then ncVar F ⟨l, hl_lt⟩ else 1 := fun t => by
            rw [prodRangeCoeffs_succ]
            rw [polyConv_eq_of_support (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) _ _
              (prodRangeCoeffs_support F n l 0) (factorPolyCoeffs_support F n (l + 0))]
            fin_cases t <;> simp [prodRangeCoeffs, factorPolyCoeffs, hl_lt]
          rw [hp r]
          fin_cases r
          · simp only [w, ↓reduceIte]
            exact ⟨hlen1, hev1⟩
          · simp only [w, Nat.one_ne_zero, ↓reduceIte]
            exact ⟨lt_trans hvOne hlen1, by rw [hpref1 _ hvOne, heOne]⟩
      · have hlen2 : 2 ≤ len := by omega
        let len1 : Nat := len / 2
        let len2 : Nat := len - len1
        have hl1_pos : 1 ≤ len1 := by omega
        have hl2_pos : 1 ≤ len2 := by omega
        have hl1_lt : len1 < len := by omega
        have hl2_lt : len2 < len := by omega
        have hl_sum : len1 + len2 = len := by omega
        obtain ⟨D1, va, hWF1, hns1, hpref1, hlen_1, hva⟩ :=
          ih len1 hl1_lt l hl1_pos (by omega) D hWF vZero vOne hvZero hvOne heZero heOne
        obtain ⟨D2, vb, hWF2, hns2, hpref2, hlen_2, hvb⟩ :=
          ih len2 hl2_lt (l + len1) hl2_pos (by omega) D1 hWF1 vZero vOne
            (lt_of_lt_of_le hvZero hlen_1) (lt_of_lt_of_le hvOne hlen_1)
            (by rw [hpref1 _ hvZero, heZero]) (by rw [hpref1 _ hvOne, heOne])
        obtain ⟨D3, vc, hWF3, hns3, hpref3, hlen_3, hvc⟩ :=
          vandermondeMul_exists pts D2 hWF2 vZero
            (lt_of_lt_of_le (lt_of_lt_of_le hvZero hlen_1) hlen_2)
            (by rw [hpref2 _ (lt_of_lt_of_le hvZero hlen_1), hpref1 _ hvZero, heZero])
            (by omega : len1 + len2 ≤ n) va vb
            (fun i => lt_of_lt_of_le (hva i).1 hlen_2) (fun j => (hvb j).1)
        have hc_pos : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by decide) (by omega)
        have hlen_pow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by decide) len
        have h2pow : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
          conv_lhs => rw [show Nat.clog 2 len = (Nat.clog 2 len - 1) + 1 by omega, pow_succ']
        have hclog1 : Nat.clog 2 len1 ≤ Nat.clog 2 len - 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr (by dsimp only [len1]; omega)
        have hclog2 : Nat.clog 2 len2 ≤ Nat.clog 2 len - 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr (by dsimp only [len2, len1]; omega)
        have hm1 : len1 * Nat.clog 2 len1 ≤ len1 * (Nat.clog 2 len - 1) := Nat.mul_le_mul_left _ hclog1
        have hm2 : len2 * Nat.clog 2 len2 ≤ len2 * (Nat.clog 2 len - 1) := Nat.mul_le_mul_left _ hclog2
        have hmul_sum : len1 * (Nat.clog 2 len - 1) + len2 * (Nat.clog 2 len - 1) + len =
            len * Nat.clog 2 len := by
          calc len1 * (Nat.clog 2 len - 1) + len2 * (Nat.clog 2 len - 1) + len
              = (len1 + len2) * (Nat.clog 2 len - 1) + len := by rw [← add_mul]
            _ = len * (Nat.clog 2 len - 1) + len := by rw [hl_sum]
            _ = len * (Nat.clog 2 len - 1 + 1) := by rw [mul_add, mul_one]
            _ = len * Nat.clog 2 len := by rw [Nat.sub_add_cancel hc_pos]
        refine ⟨D3, fun r => vc ⟨r.val, by omega⟩, hWF3, ?_, ?_,
          le_trans hlen_1 (le_trans hlen_2 hlen_3), fun r => ?_⟩
        · omega
        · intro u hu
          exact (hpref3 u (lt_of_lt_of_le (lt_of_lt_of_le hu hlen_1) hlen_2)).trans
            ((hpref2 u (lt_of_lt_of_le hu hlen_1)).trans (hpref1 u hu))
        · obtain ⟨hvr, hevr⟩ := hvc ⟨r.val, by omega⟩
          refine ⟨hvr, ?_⟩
          rw [hevr]
          have hA : (fun i => if h : i < len1 + 1 then D2.evalWire (va ⟨i, h⟩) else 0) =
              prodRangeCoeffs F n l len1 := by
            funext i; by_cases hi : i < len1 + 1
            · simp only [hi, ↓reduceDIte, hpref2 _ (hva _).1, (hva _).2]
            · simp only [hi, ↓reduceDIte]; exact (prodRangeCoeffs_support F n l len1 i (by omega)).symm
          have hB : (fun j => if h : j < len2 + 1 then D2.evalWire (vb ⟨j, h⟩) else 0) =
              prodRangeCoeffs F n (l + len1) len2 := by
            funext j; by_cases hj : j < len2 + 1
            · simp only [hj, ↓reduceDIte, (hvb _).2]
            · simp only [hj, ↓reduceDIte]
              exact (prodRangeCoeffs_support F n (l + len1) len2 j (by omega)).symm
          have hidx_eq : (⟨r.val, by omega⟩ : Fin (len1 + len2 + 1)).val = r.val := rfl
          rw [hA, hB, hidx_eq]
          have hsp := prodRangeCoeffs_split F n l len1 len2 (len + 1) (by omega) r.val
          have hL_eq : polyConv (len1 + len2 + 1)
              (prodRangeCoeffs F n l len1) (prodRangeCoeffs F n (l + len1) len2) r.val =
              polyConv (len + 1)
              (prodRangeCoeffs F n l len1) (prodRangeCoeffs F n (l + len1) len2) r.val := by
            rw [hl_sum]
          rw [hl_sum] at hsp
          exact hL_eq.trans hsp.symm

/-- **CH '23 Proposition 4b — `O(n log n)` Non-Scalar Upper Bound (`prop4b_vandermonde_nonscalar_ub`):**
Whenever `F` has at least `n + 1` distinct points (`pts : Fin (n + 1) ↪ F`) and `1 ≤ n`, ONE
(non-homogeneous) DAG `C : NCArithDAG F n` of non-scalar size `C.nonScalarSize ≤ n * Nat.clog 2 n + 2 * n`
simultaneously computes `orderedSymPoly F n d.val` for every `d : Fin (n + 1)`. -/
theorem prop4b_vandermonde_nonscalar_ub {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    (pts : Fin (n + 1) ↪ F) :
    ∃ C : NCArithDAG F n,
      C.WellFormed = true ∧
      C.nonScalarSize ≤ n * Nat.clog 2 n + 2 * n ∧
      C.ComputesFamily (fun d : Fin (n + 1) => orderedSymPoly F n d.val) := by
  let D0 : NCArithDAG F n := ⟨[.const 0, .const 1]⟩
  have hWF0 : D0.WellFormed = true := rfl
  have he0 : D0.evalWire 0 = 0 := by rw [D0.evalWire_const 0 rfl, ncConst_zero]
  have he1 : D0.evalWire 1 = 1 := by rw [D0.evalWire_const 1 rfl, ncConst_one]
  obtain ⟨D, w, hWF, hns, _, _, hw⟩ :=
    vandermondeTree_exists pts n 0 hn (by omega) D0 hWF0 0 1 (by simp [D0]) (by simp [D0]) he0 he1
  have hns0 : D0.nonScalarSize = 0 := Nat.eq_zero_of_le_zero (by
    have hni0 : D0.nonInputSize = 0 := by simp [D0, NCArithDAG.nonInputSize, NCFlatGate.isNonInput]
    exact hni0 ▸ D0.nonScalarSize_le_nonInputSize)
  have hns_le : D.nonScalarSize ≤ n * Nat.clog 2 n + 2 * n := by omega
  refine ⟨D, hWF, hns_le, fun d => ?_⟩
  refine ⟨w ⟨n - d.val, by omega⟩, (hw _).1, ?_⟩
  rw [(hw _).2, prodRangeCoeffs_zero_ge F (le_refl n) (Nat.le_of_lt_succ d.isLt)]

end PNP.CH23OrderedSetSplittingAndKaratsubaTheorem


