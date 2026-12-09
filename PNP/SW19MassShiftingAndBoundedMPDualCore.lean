/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import PNP.SW19SmoothORDualCore

/-!
# Multi-Neighborhood Discrete Mass-Shifting & Bounded `MP*_{m,r}` Dual Polynomials

This module formalizes the symmetrized Razborov–Sherstov correctors, dominant-component
decomposition, multi-neighborhood discrete mass-shifting, and bounded `MP*_{m,r}` dual polynomials
from Sections 3–4 of Alexander A. Sherstov and Pei Wu, *Near-Optimal Lower Bounds on the Threshold
Degree and Sign-Rank of AC⁰* (*STOC '19*, pp. 401–412, `doi:10.1145/3313276.3316408`;
*SIAM J. Comput.* 52(2):349–408, 2023, `doi:10.1137/20M1312459`):

1. **Symmetrized Razborov–Sherstov Correctors (`Section 1`):**
   - Proves Lemma 3.1 (`rsCorrectorBool`) and its `ℕⁿ` lift Lemma 3.2 (`rsCorrectorNat`).
2. **Dominant Components (`Section 2`):**
   - Proves Lemmas 3.4–3.5 (`dominantComponents`, `dominantComponents_ext`) via sorting and
     maximal regular subsets.
3. **Multi-Neighborhood Discrete Mass-Shifting (`Section 3`):**
   - Defines `B(r, c, α)` and `B(r, c, α, Δ)` and proves Theorem 4.1 and Corollary 4.2.
4. **Bounded Dual Polynomial for `MP*_{m,r}` (`Section 4`):**
   - Defines `B*(r, c, α)` and `B*(r, c, α, Δ)` and proves Lemma 4.3 and Theorem 4.4.

## References

- Alexander A. Sherstov and Pei Wu (2019/2023), *Near-Optimal Lower Bounds on the Threshold
  Degree and Sign-Rank of AC⁰*, *STOC '19* (`doi:10.1145/3313276.3316408`) / *SIAM J. Comput.*
  (`doi:10.1137/20M1312459`).
-/

set_option autoImplicit false

namespace PNP.SW19MassShiftingAndBoundedMPDualCore

open scoped BigOperators
open Finset
open PNP.SW19SmoothORDualCore

private theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

/-! ## Section 1: Symmetrized Razborov–Sherstov Correctors (Lemmas 3.1 & 3.2) -/

/-- Lagrange interpolation weight on `{0, ..., d}` evaluated at node `n`:
`∏_{j ∈ {0..d}\{w}} (n - j) / (w - j)`. -/
def rsLagWeight (n d : ℕ) (w : Fin (d + 1)) : ℚ :=
  ∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w,
    ((n : ℚ) - (j.val : ℚ)) / ((w.val : ℚ) - (j.val : ℚ))

private theorem rsLagWeight_eq_basis_eval (n d : ℕ) (w : Fin (d + 1)) :
    rsLagWeight n d w =
      (Lagrange.basis Finset.univ (fun k : Fin (d + 1) => (k.val : ℚ)) w).eval (n : ℚ) := by
  dsimp only [rsLagWeight, Lagrange.basis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]

private theorem poly_eval_rsLagWeight (n d : ℕ) (P : Polynomial ℚ)
    (hP : P.degree < ((d + 1 : ℕ) : WithBot ℕ)) :
    P.eval (n : ℚ) = ∑ w : Fin (d + 1), P.eval (w.val : ℚ) * rsLagWeight n d w := by
  have hinj : Function.Injective (fun k : Fin (d + 1) => (k.val : ℚ)) := fun a b h => by
    dsimp only at h
    exact Fin.ext (by exact_mod_cast h)
  have hcard : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := by simp
  have hdeg' : P.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    rwa [hcard]
  have hinterp := Lagrange.eq_interpolate hinj.injOn hdeg'
  have hev := congrArg (fun Q : Polynomial ℚ => Q.eval (n : ℚ)) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev
  conv_lhs => rw [hev]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, rsLagWeight_eq_basis_eval]

/-- Univariate rational weight sequence supported on `{0, ..., d} ∪ {n}` (`0 ≤ d < n`)
taking value `1` at `n` and `-rsLagWeight n d w` on `{0, ..., d}`. -/
def rsWeightQ (n d w : ℕ) : ℚ :=
  if w = n then 1
  else if hw : w ≤ d then -rsLagWeight n d ⟨w, Nat.lt_succ_of_le hw⟩
  else 0

private theorem sum_rsWeightQ_eval {n d : ℕ} (hdn : d < n) (P : Polynomial ℚ)
    (hP : P.degree < ((d + 1 : ℕ) : WithBot ℕ)) :
    (∑ w ∈ Finset.range (n + 1), rsWeightQ n d w * P.eval (w : ℚ)) = 0 := by
  have hmem_n : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  rw [← Finset.add_sum_erase _ _ hmem_n]
  have hn : rsWeightQ n d n * P.eval (n : ℚ) = P.eval (n : ℚ) := by simp [rsWeightQ]
  have hsub : (Finset.range (d + 1)) ⊆ (Finset.range (n + 1)).erase n := fun w hw => by
    have hwd := Finset.mem_range.mp hw
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hrest : (∑ w ∈ (Finset.range (n + 1)).erase n, rsWeightQ n d w * P.eval (w : ℚ)) =
      ∑ w ∈ Finset.range (d + 1), rsWeightQ n d w * P.eval (w : ℚ) := by
    refine (Finset.sum_subset hsub fun w hw hnd => ?_).symm
    have hnw : w ≠ n := (Finset.mem_erase.mp hw).1
    have hgt : ¬ (w ≤ d) := fun h => hnd (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [rsWeightQ, hnw, hgt]
  have hlow : (∑ w ∈ Finset.range (d + 1), rsWeightQ n d w * P.eval (w : ℚ)) =
      -∑ w : Fin (d + 1), P.eval (w.val : ℚ) * rsLagWeight n d w := by
    rw [← Fin.sum_univ_eq_sum_range (f := fun k => rsWeightQ n d k * P.eval (k : ℚ)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hnw : w.val ≠ n := by omega
    have hwd : w.val ≤ d := Nat.lt_succ_iff.mp w.isLt
    simp only [rsWeightQ, hnw, ↓reduceIte, hwd, ↓reduceDIte]
    ring
  rw [hn, hrest, hlow, ← poly_eval_rsLagWeight n d P hP]
  ring

private theorem prod_abs_sub_eq_factorials {d : ℕ} (w : Fin (d + 1)) :
    (∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, |(w.val : ℚ) - (j.val : ℚ)|) =
      (w.val.factorial : ℚ) * ((d - w.val).factorial : ℚ) := by
  let S := (Finset.univ : Finset (Fin (d + 1))).erase w
  let S₁ := S.filter fun j : Fin (d + 1) => j.val < w.val
  let S₂ := S.filter fun j : Fin (d + 1) => w.val < j.val
  have hunion : S = S₁ ∪ S₂ := by
    ext j
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · intro hne
      rcases Nat.lt_trichotomy j.val w.val with hlt | heq | hgt
      · left; exact ⟨hne, hlt⟩
      · exact absurd (Fin.ext heq) hne
      · right; exact ⟨hne, hgt⟩
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ => by
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    omega
  change (∏ j ∈ S, |(w.val : ℚ) - (j.val : ℚ)|) = _
  rw [hunion, Finset.prod_union hdisj]
  have hp1 : (∏ j ∈ S₁, |(w.val : ℚ) - (j.val : ℚ)|) = (w.val.factorial : ℚ) := by
    have hbij : (∏ j ∈ S₁, |(w.val : ℚ) - (j.val : ℚ)|) = ∏ k ∈ Finset.range w.val, ((k + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun j _ => w.val - j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro k hk
        have hkw := Finset.mem_range.mp hk
        have hjlt : w.val - (k + 1) < d + 1 := by omega
        refine ⟨⟨w.val - (k + 1), hjlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩,
            by dsimp; omega⟩, by dsimp; omega⟩
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hpos : (0 : ℚ) ≤ (w.val : ℚ) - (j.val : ℚ) :=
          sub_nonneg.mpr (by exact_mod_cast le_of_lt hlt)
        rw [abs_of_nonneg hpos, ← Nat.cast_sub (le_of_lt hlt)]
        exact_mod_cast (by omega : w.val - j.val = (w.val - j.val - 1) + 1)
    rw [hbij]
    clear hbij
    induction w.val with
    | zero => simp
    | succ r ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have hp2 : (∏ j ∈ S₂, |(w.val : ℚ) - (j.val : ℚ)|) = ((d - w.val).factorial : ℚ) := by
    have hbij : (∏ j ∈ S₂, |(w.val : ℚ) - (j.val : ℚ)|) =
        ∏ k ∈ Finset.range (d - w.val), ((k + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun j _ => j.val - w.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hgt := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro k hk
        have hkdw := Finset.mem_range.mp hk
        have hjlt : w.val + k + 1 < d + 1 := by omega
        refine ⟨⟨w.val + k + 1, hjlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩,
            by dsimp; omega⟩, by dsimp; omega⟩
      · intro j hj
        have hgt := (Finset.mem_filter.mp hj).2
        have hneg : (w.val : ℚ) - (j.val : ℚ) ≤ 0 :=
          sub_nonpos.mpr (by exact_mod_cast le_of_lt hgt)
        rw [abs_of_nonpos hneg, neg_sub, ← Nat.cast_sub (le_of_lt hgt)]
        exact_mod_cast (by omega : j.val - w.val = (j.val - w.val - 1) + 1)
    rw [hbij]
    clear hbij
    induction (d - w.val) with
    | zero => simp
    | succ r ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [hp1, hp2]

private theorem abs_rsLagWeight_le {n d : ℕ} (hdn : d < n) (w : Fin (d + 1)) :
    |rsLagWeight n d w| ≤ (d.choose w.val : ℚ) * (n.choose d : ℚ) := by
  dsimp only [rsLagWeight]
  rw [Finset.abs_prod]
  have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w,
      |((n : ℚ) - (j.val : ℚ)) / ((w.val : ℚ) - (j.val : ℚ))| =
        ((n - j.val : ℕ) : ℚ) / |(w.val : ℚ) - (j.val : ℚ)| := fun j _ => by
    have hjn : j.val ≤ n := by omega
    have hpos : (0 : ℚ) ≤ ((n : ℚ) - (j.val : ℚ)) := sub_nonneg.mpr (by exact_mod_cast hjn)
    rw [abs_div, abs_of_nonneg hpos, Nat.cast_sub hjn]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_div_distrib, prod_abs_sub_eq_factorials w]
  have hnum_nat : ∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, (n - j.val) ≤
      Nat.descFactorial n d := by
    have hw_mem : w ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ w
    have hprod_all : (n - w.val) * (∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, (n - j.val)) =
        ∏ j : Fin (d + 1), (n - j.val) :=
      Finset.mul_prod_erase Finset.univ (fun j : Fin (d + 1) => n - j.val) hw_mem
    have hprod_range : (∏ j : Fin (d + 1), (n - j.val)) = Nat.descFactorial n (d + 1) := by
      rw [Fin.prod_univ_eq_prod_range (f := fun k => n - k)]
      clear hw_mem hprod_all
      induction (d + 1) with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]; ring
    have hdesc_succ : Nat.descFactorial n (d + 1) = (n - d) * Nat.descFactorial n d := by
      rw [Nat.descFactorial_succ]
    have hnw_pos : 0 < n - w.val := by have := w.isLt; omega
    have hnw_ge : n - d ≤ n - w.val := by have := w.isLt; omega
    have hmul : (n - w.val) * (∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, (n - j.val)) ≤
        (n - w.val) * Nat.descFactorial n d := by
      rw [hprod_all, hprod_range, hdesc_succ]
      exact Nat.mul_le_mul_right _ hnw_ge
    exact Nat.le_of_mul_le_mul_left hmul hnw_pos
  have hnum_q : (∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, ((n - j.val : ℕ) : ℚ)) ≤
      (Nat.descFactorial n d : ℚ) := by
    have hcast : ((∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, (n - j.val) : ℕ) : ℚ) =
        ∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, ((n - j.val : ℕ) : ℚ) := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hnum_nat
  have hden_pos : (0 : ℚ) < (w.val.factorial : ℚ) * ((d - w.val).factorial : ℚ) := by positivity
  have hfac_eq : (Nat.descFactorial n d : ℚ) = (d.factorial : ℚ) * (n.choose d : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
  have hch_eq : (d.choose w.val : ℚ) * ((w.val.factorial : ℚ) * ((d - w.val).factorial : ℚ)) =
      (d.factorial : ℚ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (show w.val ≤ d by exact Nat.lt_succ_iff.mp w.isLt)
      linarith)
  rw [div_le_iff₀ hden_pos]
  calc (∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase w, ((n - j.val : ℕ) : ℚ))
      ≤ (Nat.descFactorial n d : ℚ) := hnum_q
    _ = (d.factorial : ℚ) * (n.choose d : ℚ) := hfac_eq
    _ = ((d.choose w.val : ℚ) * ((w.val.factorial : ℚ) * ((d - w.val).factorial : ℚ))) * (n.choose d : ℚ) := by
        rw [hch_eq]
    _ = (d.choose w.val : ℚ) * (n.choose d : ℚ) * ((w.val.factorial : ℚ) * ((d - w.val).factorial : ℚ)) := by
        ring

/-- **Razborov–Sherstov Lemma 3.1 (`rsCorrectorBool`):** explicit corrector `ζ : (Fin n → Bool) → ℝ`
defined for `0 ≤ d < n` via `symmDual n (rsWeightQ n d)`. -/
def rsCorrectorBool (n d : ℕ) (x : Fin n → Bool) : ℝ :=
  ((BunThalerAndOrDualConstruction.symmDual n (rsWeightQ n d) x : ℚ) : ℝ)

/-- Support, value at `1^n`, `ℓ₁`-norm, and orthogonal content (`> d`) of `rsCorrectorBool`
(Lemma 3.1 of Sherstov–Wu / Razborov–Sherstov). -/
theorem rsCorrectorBool_spec {n d : ℕ} (hdn : d < n) :
    (∀ x : Fin n → Bool, rsCorrectorBool n d x ≠ 0 →
      BunThalerAndOrDualConstruction.hammingWeight x ≤ d ∨ x = fun _ => true) ∧
    rsCorrectorBool n d (fun _ => true) = 1 ∧
    (∑ x : Fin n → Bool, |rsCorrectorBool n d x|) ≤ 1 + (2 : ℝ) ^ d * (n.choose d : ℝ) ∧
    HasOrthGeOn (boolNatCube n) (d + 1) (liftBoolFun (rsCorrectorBool n d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hq : BunThalerAndOrDualConstruction.symmDual n (rsWeightQ n d) x ≠ 0 := by
      intro h0; apply hx; simp [rsCorrectorBool, h0]
    have hw0 : rsWeightQ n d (BunThalerAndOrDualConstruction.hammingWeight x) ≠ 0 := by
      intro h0; apply hq; simp [BunThalerAndOrDualConstruction.symmDual, h0]
    dsimp only [rsWeightQ] at hw0
    split_ifs at hw0 with hwn hwd
    · right
      funext i
      by_contra hi
      have hf : x i = false := Bool.eq_false_iff.mpr hi
      have hcard : (Finset.univ.filter fun j : Fin n => x j = true).card ≤ n - 1 := by
        have hsub : (Finset.univ.filter fun j : Fin n => x j = true) ⊆ Finset.univ.erase i := fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          exact Finset.mem_erase.mpr ⟨fun heq => by rw [heq, hf] at hj'; exact Bool.false_ne_true hj',
            Finset.mem_univ _⟩
        exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
      change (Finset.univ.filter fun j : Fin n => x j = true).card = n at hwn
      omega
    · left; exact hwd
    · exact absurd rfl hw0
  · have hw1 : BunThalerAndOrDualConstruction.hammingWeight (fun _ : Fin n => true) = n := by
      simp [BunThalerAndOrDualConstruction.hammingWeight]
    simp [rsCorrectorBool, BunThalerAndOrDualConstruction.symmDual, hw1, rsWeightQ]
  · have hl1Q := BunThalerAndOrDualConstruction.symmDual_l1Norm n (rsWeightQ n d)
    dsimp only [BunThalerDualCompositionCore.l1Norm] at hl1Q
    have hnorm_eq : (∑ x : Fin n → Bool, |rsCorrectorBool n d x|) =
        ((∑ w ∈ Finset.range (n + 1), |rsWeightQ n d w| : ℚ) : ℝ) := by
      rw [← hl1Q, Rat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [rsCorrectorBool]
    rw [hnorm_eq]
    suffices hQ : ∑ w ∈ Finset.range (n + 1), |rsWeightQ n d w| ≤
        1 + (2 : ℚ) ^ d * (n.choose d : ℚ) by
      exact_mod_cast hQ
    have hmem_n : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    rw [← Finset.add_sum_erase _ _ hmem_n]
    have hn1 : |rsWeightQ n d n| = 1 := by simp [rsWeightQ]
    have hsub : Finset.range (d + 1) ⊆ (Finset.range (n + 1)).erase n := fun w hw => by
      have := Finset.mem_range.mp hw
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hrest : (∑ w ∈ (Finset.range (n + 1)).erase n, |rsWeightQ n d w|) =
        ∑ w ∈ Finset.range (d + 1), |rsWeightQ n d w| := by
      refine (Finset.sum_subset hsub fun w hw hnd => ?_).symm
      have hnw : w ≠ n := (Finset.mem_erase.mp hw).1
      have hgt : ¬ (w ≤ d) := fun h => hnd (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [rsWeightQ, hnw, hgt]
    have hlow : (∑ w ∈ Finset.range (d + 1), |rsWeightQ n d w|) =
        ∑ w : Fin (d + 1), |rsLagWeight n d w| := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hwd : w.val ≤ d := Nat.lt_succ_iff.mp w.isLt
      have hwn : w.val ≠ n := by omega
      simp only [rsWeightQ, hwn, ↓reduceIte, hwd, ↓reduceDIte, abs_neg]
    rw [hn1, hrest, hlow]
    refine add_le_add le_rfl ?_
    calc ∑ w : Fin (d + 1), |rsLagWeight n d w|
        ≤ ∑ w : Fin (d + 1), (d.choose w.val : ℚ) * (n.choose d : ℚ) :=
          Finset.sum_le_sum fun w _ => abs_rsLagWeight_le hdn w
      _ = (∑ w : Fin (d + 1), (d.choose w.val : ℚ)) * (n.choose d : ℚ) := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℚ) ^ d * (n.choose d : ℚ) := by
          congr 1
          have hch : (∑ w : Fin (d + 1), (d.choose w.val : ℚ)) =
              ((∑ w ∈ Finset.range (d + 1), d.choose w : ℕ) : ℚ) := by
            rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range]
          rw [hch, Nat.sum_range_choose]
          push_cast; rfl
  · have hpure : BunThalerDualCompositionCore.PureHighDeg ℚ
        (BunThalerAndOrDualConstruction.symmDual n (rsWeightQ n d)) (d + 1) :=
      BunThalerAndOrDualConstruction.symmDual_pureHighDeg (by omega) (rsWeightQ n d)
        (fun q hq => sum_rsWeightQ_eval hdn q hq)
    refine (hasOrthGeOn_liftBoolFun_iff (rsCorrectorBool n d)).mpr fun S hS => ?_
    have h0 := hpure S (Nat.lt_succ_iff.mpr hS)
    dsimp only [BunThalerDualCompositionCore.dotFun] at h0
    have hwalsh_fourier : ∀ x : Fin n → Bool,
        SherstovApproxDegreeDualCore.walshChi S x =
          (-1 : ℝ) ^ S.card * ((BunThalerDualCompositionCore.fourierChar ℚ S x : ℚ) : ℝ) := by
      intro x
      dsimp only [SherstovApproxDegreeDualCore.walshChi, BunThalerDualCompositionCore.fourierChar]
      push_cast
      have hterm : ∀ i ∈ S, SherstovApproxDegreeDualCore.sgn (x i) =
          (-1 : ℝ) * ((BunThalerDualCompositionCore.boolPM ℚ (x i) : ℚ) : ℝ) := fun i _ => by
        cases x i <;>
          norm_num [SherstovApproxDegreeDualCore.sgn, BunThalerDualCompositionCore.boolPM]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    have hcast : (∑ x : Fin n → Bool, rsCorrectorBool n d x * SherstovApproxDegreeDualCore.walshChi S x) =
        (-1 : ℝ) ^ S.card * ((∑ x : Fin n → Bool,
          BunThalerAndOrDualConstruction.symmDual n (rsWeightQ n d) x *
            BunThalerDualCompositionCore.fourierChar ℚ S x : ℚ) : ℝ) := by
      have hfac : ∀ x : Fin n → Bool,
          rsCorrectorBool n d x * SherstovApproxDegreeDualCore.walshChi S x =
            (-1 : ℝ) ^ S.card * (rsCorrectorBool n d x *
              ((BunThalerDualCompositionCore.fourierChar ℚ S x : ℚ) : ℝ)) := fun x => by
        rw [hwalsh_fourier x]; ring
      simp_rw [hfac]
      rw [← Finset.mul_sum]
      congr 1
      push_cast
      rfl
    rw [hcast, h0, Rat.cast_zero, mul_zero]

private def blockAssignEquiv {n : ℕ} (u : Fin n → ℕ) :
    ((i : Fin n) → Fin (u i) → Bool) ≃ ((Σ i : Fin n, Fin (u i)) → Bool) where
  toFun y p := y p.1 p.2
  invFun z i j := z ⟨i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def rsSigEquiv {n : ℕ} (u : Fin n → ℕ) :
    (Σ i : Fin n, Fin (u i)) ≃ Fin (vecWeight u) :=
  Fintype.equivFinOfCardEq (by simp [vecWeight])

/-- **Symmetrized Razborov–Sherstov Corrector on `ℕⁿ` (Lemma 3.2):**
for `u : Fin n → ℕ` and `d < vecWeight u`, constructs `rsCorrectorNat u d : (Fin n → ℕ) → ℝ`
supported on `{u} ∪ {v | v ≤ u ∧ vecWeight v ≤ d}`, with value `1` at `u`, `ℓ₁`-norm at most
`1 + 2^d C(|u|₁, d)`, and `HasOrthGeOn (boxSet u) (d + 1)`. -/
noncomputable def rsCorrectorNat {n : ℕ} (u : Fin n → ℕ) (d : ℕ) (v : Fin n → ℕ) : ℝ :=
  if ∀ i, v i ≤ u i then
    ∑ y : (i : Fin n) → Fin (u i) → Bool,
      if ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i then
        rsCorrectorBool (vecWeight u) d
          (fun k => let p := (rsSigEquiv u).symm k; y p.1 p.2)
      else 0
  else 0

/-- Complete specification of `rsCorrectorNat` (Lemma 3.2 of Sherstov–Wu). -/
theorem rsCorrectorNat_spec {n : ℕ} (u : Fin n → ℕ) (d : ℕ) (hd : d < vecWeight u) :
    (∀ v : Fin n → ℕ, rsCorrectorNat u d v ≠ 0 →
      v = u ∨ ((∀ i, v i ≤ u i) ∧ vecWeight v ≤ d)) ∧
    rsCorrectorNat u d u = 1 ∧
    l1On (boxSet u) (rsCorrectorNat u d) ≤ 1 + (2 : ℝ) ^ d * ((vecWeight u).choose d : ℝ) ∧
    HasOrthGeOn (boxSet u) (d + 1) (rsCorrectorNat u d) := by
  classical
  let N := vecWeight u
  let e := rsSigEquiv u
  let encode (y : (i : Fin n) → Fin (u i) → Bool) : Fin N → Bool :=
    fun k => let p := e.symm k; y p.1 p.2
  have henc_bij : Function.Bijective encode := by
    have hcomp : encode =
        (fun (z : (Σ i : Fin n, Fin (u i)) → Bool) (k : Fin N) => z (e.symm k)) ∘
          (blockAssignEquiv u) := rfl
    rw [hcomp]
    refine Function.Bijective.comp ?_ (blockAssignEquiv u).bijective
    exact ⟨fun f g h => funext fun p => by simpa using congrFun h (e p),
      fun z => ⟨fun p => z (e p), funext fun k => by simp⟩⟩
  let encEquiv : ((i : Fin n) → Fin (u i) → Bool) ≃ (Fin N → Bool) :=
    Equiv.ofBijective encode henc_bij
  have hwt_encode : ∀ y : (i : Fin n) → Fin (u i) → Bool,
      BunThalerAndOrDualConstruction.hammingWeight (encode y) =
        ∑ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) := by
    intro y
    dsimp only [BunThalerAndOrDualConstruction.hammingWeight]
    have hcard : (Finset.univ.filter fun k : Fin N => encode y k = true).card =
        (Finset.univ.filter fun p : Σ i : Fin n, Fin (u i) => y p.1 p.2 = true).card := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun p : Σ i : Fin n, Fin (u i) => y p.1 p.2 = true)
        (t := Finset.univ.filter fun k : Fin N => encode y k = true)
        (fun p _ => e p) ?_ ?_ ?_).symm
      · intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [encode]
        rw [e.symm_apply_apply]
        exact (Finset.mem_filter.mp hp).2
      · intro _ _ _ _ h; exact e.injective h
      · intro k hk
        refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply k⟩
        exact (Finset.mem_filter.mp hk).2
    rw [hcard]
    have hfib : (Finset.univ.filter fun p : Σ i : Fin n, Fin (u i) => y p.1 p.2 = true).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin (u i) => y i j = true).card := by
      have heq_set : (Finset.univ.filter fun p : Σ i : Fin n, Fin (u i) => y p.1 p.2 = true) =
          (Finset.univ : Finset (Fin n)).sigma
            (fun i => Finset.univ.filter fun j : Fin (u i) => y i j = true) := by
        ext ⟨i, j⟩; simp
      rw [heq_set, Finset.card_sigma]
    rw [hfib]
  obtain ⟨hsuppB, honesB, hl1B, horthB⟩ := rsCorrectorBool_spec hd
  have hmem_prof : ∀ y : (i : Fin n) → Fin (u i) → Bool,
      (fun i => BunThalerAndOrDualConstruction.hammingWeight (y i)) ∈ boxSet u := fun y =>
    (mem_boxSet _ _).mpr fun i => BunThalerAndOrDualConstruction.hammingWeight_le (y i)
  have hsum_split : ∀ g : (Fin N → Bool) → (Fin n → ℕ) → ℝ,
      (∑ v ∈ boxSet u, ∑ y : (i : Fin n) → Fin (u i) → Bool,
        if ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i then
          g (encode y) v
        else 0) =
      ∑ y : (i : Fin n) → Fin (u i) → Bool,
        g (encode y) (fun i => BunThalerAndOrDualConstruction.hammingWeight (y i)) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcon : ∀ v ∈ boxSet u,
        (if ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i then
          g (encode y) v else 0) =
        if v = (fun i => BunThalerAndOrDualConstruction.hammingWeight (y i)) then
          g (encode y) (fun i => BunThalerAndOrDualConstruction.hammingWeight (y i))
        else 0 := fun v _ => by
      by_cases h : v = fun i => BunThalerAndOrDualConstruction.hammingWeight (y i)
      · subst h; simp
      · have hne : ¬ ∀ i, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i := fun hf =>
          h (funext fun i => (hf i).symm)
        simp [h, hne]
    rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
    simp [hmem_prof y]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hnot
    rw [not_or] at hnot
    dsimp only [rsCorrectorNat] at hv
    split_ifs at hv with hvu
    · have hex : ∃ y : (i : Fin n) → Fin (u i) → Bool,
          (∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i) ∧
            rsCorrectorBool N d (encode y) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hv (Finset.sum_eq_zero fun y _ => by split_ifs with hy; exact hnone y hy; rfl)
      obtain ⟨y, hy, hnz⟩ := hex
      rcases hsuppB (encode y) hnz with hwt | hall
      · have hvw : vecWeight v ≤ d := by
          have hsum : vecWeight v = ∑ i, BunThalerAndOrDualConstruction.hammingWeight (y i) := by
            dsimp only [vecWeight]; refine Finset.sum_congr rfl fun i _ => (hy i).symm
          rw [hsum, ← hwt_encode y]; exact hwt
        exact hnot.2 ⟨hvu, hvw⟩
      · have hveq : v = u := funext fun i => by
          have htrue : ∀ j : Fin (u i), y i j = true := fun j => by
            have hk := congrFun hall (e ⟨i, j⟩)
            dsimp only [encode] at hk
            rw [e.symm_apply_apply] at hk
            exact hk
          rw [← hy i]
          simp [BunThalerAndOrDualConstruction.hammingWeight, htrue]
        exact hnot.1 hveq
    · exact absurd rfl hv
  · dsimp only [rsCorrectorNat]
    have hle_u : ∀ i : Fin n, u i ≤ u i := fun _ => le_rfl
    rw [ite_t hle_u]
    let yAll : (i : Fin n) → Fin (u i) → Bool := fun _ _ => true
    have hcon : ∀ y : (i : Fin n) → Fin (u i) → Bool,
        (if ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = u i then
          rsCorrectorBool N d (encode y) else 0) =
        if y = yAll then 1 else 0 := fun y => by
      by_cases hy : ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = u i
      · have hyeq : y = yAll := funext fun i => funext fun j => by
          by_contra hnt
          have hfalse : y i j = false := Bool.eq_false_iff.mpr hnt
          have hsub : (Finset.univ.filter fun r : Fin (u i) => y i r = true) ⊆
              Finset.univ.erase j := fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_erase.mpr
              ⟨fun h => by rw [h, hfalse] at hr; exact Bool.false_ne_true hr, Finset.mem_univ _⟩
          have hc : (Finset.univ.filter fun r : Fin (u i) => y i r = true).card ≤ u i - 1 :=
            (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
          have hlt := hy i
          dsimp only [BunThalerAndOrDualConstruction.hammingWeight] at hlt
          have hpos : 0 < u i := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          omega
        subst hyeq
        have hall_true : ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (yAll i) = u i :=
          fun i => by simp [yAll, BunThalerAndOrDualConstruction.hammingWeight]
        have henc1 : encode yAll = fun _ => true := funext fun _ => rfl
        have hyr : yAll = yAll := rfl
        rw [ite_t hall_true, ite_t hyr, henc1]
        exact honesB
      · have hne : y ≠ yAll := fun h => by
          subst h; exact hy fun i => by simp [yAll, BunThalerAndOrDualConstruction.hammingWeight]
        simp [hy, hne]
    rw [Finset.sum_congr rfl fun y _ => hcon y]
    simp
  · dsimp only [l1On]
    have htri : ∀ v ∈ boxSet u, |rsCorrectorNat u d v| ≤
        ∑ y : (i : Fin n) → Fin (u i) → Bool,
          if ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i then
            |rsCorrectorBool N d (encode y)|
          else 0 := fun v hv => by
      have hvu := (mem_boxSet _ _).mp hv
      dsimp only [rsCorrectorNat]
      rw [ite_t hvu]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp [N, e, encode]
    refine (Finset.sum_le_sum htri).trans ?_
    rw [hsum_split (fun z _ => |rsCorrectorBool N d z|)]
    have heqv : (∑ y : (i : Fin n) → Fin (u i) → Bool, |rsCorrectorBool N d (encode y)|) =
        ∑ z : Fin N → Bool, |rsCorrectorBool N d z| :=
      Fintype.sum_equiv encEquiv _ (fun z => |rsCorrectorBool N d z|) fun _ => rfl
    rw [heqv]
    exact hl1B
  · refine hasOrthGeOn_of_monomials (fun v hv => ?_) (fun m hm => ?_)
    · by_contra hnot
      have hnv : ¬ ∀ i, v i ≤ u i := fun h => hnot ((mem_boxSet _ _).mpr h)
      exact hv (by simp [rsCorrectorNat, hnv])
    · have hcon : ∀ v ∈ boxSet u,
          rsCorrectorNat u d v * ∏ i : Fin n, (v i : ℝ) ^ (m i) =
            ∑ y : (i : Fin n) → Fin (u i) → Bool,
              if ∀ i : Fin n, BunThalerAndOrDualConstruction.hammingWeight (y i) = v i then
                rsCorrectorBool N d (encode y) * ∏ i : Fin n, (v i : ℝ) ^ (m i)
              else 0 := fun v hv => by
        dsimp only [rsCorrectorNat]
        rw [ite_t ((mem_boxSet _ _).mp hv), Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by
          split_ifs
          · rfl
          · ring
      trans (∑ y : (i : Fin n) → Fin (u i) → Bool,
          rsCorrectorBool N d (encode y) *
            ∏ i : Fin n, (BunThalerAndOrDualConstruction.hammingWeight (y i) : ℝ) ^ (m i))
      · rw [Finset.sum_congr rfl hcon]
        exact hsum_split (fun z w => rsCorrectorBool N d z * ∏ i : Fin n, (w i : ℝ) ^ (m i))
      let L (i : Fin n) : MvPolynomial (Fin N) ℝ :=
        ∑ j : Fin (u i), MvPolynomial.X (e ⟨i, j⟩)
      let Q : MvPolynomial (Fin N) ℝ := ∏ i : Fin n, (L i) ^ (m i)
      have hL_deg : ∀ i : Fin n, (L i).totalDegree ≤ 1 := fun i => by
        dsimp only [L]
        have hgen : ∀ s : Finset (Fin (u i)),
            (∑ j ∈ s, (MvPolynomial.X (e ⟨i, j⟩) : MvPolynomial (Fin N) ℝ)).totalDegree ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              rw [Finset.sum_insert ha]
              exact (MvPolynomial.totalDegree_add _ _).trans
                (max_le (MvPolynomial.totalDegree_X (R := ℝ) (e ⟨i, a⟩)).le ih)
        exact hgen Finset.univ
      have hQ_deg : Q.totalDegree ≤ m.sum (fun _ k => k) := by
        dsimp only [Q]
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        have hsum_eq : (∑ i : Fin n, (L i ^ m i).totalDegree) ≤ ∑ i : Fin n, m i := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith [hL_deg i])
        exact hsum_eq.trans_eq (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
      have hQ_eval : ∀ y : (i : Fin n) → Fin (u i) → Bool,
          MvPolynomial.eval (fun k : Fin N => ((boolToNatVec (encode y) k : ℕ) : ℝ)) Q =
            ∏ i : Fin n, (BunThalerAndOrDualConstruction.hammingWeight (y i) : ℝ) ^ (m i) := by
        intro y
        dsimp only [Q]
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow]
        congr 1
        dsimp only [L]
        rw [map_sum]
        have hterm : ∀ j : Fin (u i),
            MvPolynomial.eval (fun k : Fin N => ((boolToNatVec (encode y) k : ℕ) : ℝ))
              (MvPolynomial.X (e ⟨i, j⟩)) = if y i j = true then (1 : ℝ) else 0 := fun j => by
          rw [MvPolynomial.eval_X]
          have hbit : encode y (e ⟨i, j⟩) = y i j := by
            dsimp only [encode]; rw [Equiv.symm_apply_apply]
          dsimp only [boolToNatVec]
          rw [hbit]
          cases y i j <;> simp
        rw [Finset.sum_congr rfl fun j _ => hterm j]
        simp [BunThalerAndOrDualConstruction.hammingWeight, Finset.sum_boole]
      have hsum_eq :
          (∑ y : (i : Fin n) → Fin (u i) → Bool,
            rsCorrectorBool N d (encode y) *
              ∏ i : Fin n, (BunThalerAndOrDualConstruction.hammingWeight (y i) : ℝ) ^ (m i)) =
          innerPolyOn (boolNatCube N) (liftBoolFun (rsCorrectorBool N d)) Q := by
        rw [innerPolyOn, sum_boolNatCube]
        exact Fintype.sum_equiv encEquiv _ _ fun y => by
          change rsCorrectorBool N d (encode y) *
              ∏ i : Fin n, (BunThalerAndOrDualConstruction.hammingWeight (y i) : ℝ) ^ (m i) =
            liftBoolFun (rsCorrectorBool N d) (boolToNatVec (encode y)) *
              MvPolynomial.eval (fun k => ((boolToNatVec (encode y) k : ℕ) : ℝ)) Q
          rw [liftBoolFun_boolToNatVec, hQ_eval y]
      rw [hsum_eq]
      exact horthB.2 Q (lt_of_le_of_lt hQ_deg hm)

/-! ## Section 2: Dominant Components (Lemmas 3.4 & 3.5) -/

/-- Elementary harmonic-sum upper bound `∑_{i=1}^n 1/i ≤ 1 + ln n` for `n ≥ 1`. -/
theorem harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ)) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have hexp : 1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            have := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
            linarith [neg_div ((m + 1 : ℕ) : ℝ) (1 : ℝ)]
          have hfrac : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
          rw [← hfrac] at hexp
          have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
          rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp] at hlog
          linarith [neg_div ((m + 1 : ℕ) : ℝ) (1 : ℝ)]
        linarith [ih hm1]

/-- **Lemma 3.4 of Sherstov–Wu (Bun–Thaler dominant components):** for any nonzero vector
`v : Fin n → ℝ`, there is a subset `S ⊆ Fin n` with `|S| ≥ ‖v‖₁ / (2 ‖v‖_∞)` and
`|S| * min_{i ∈ S} |v i| ≥ ‖v‖₁ / (2 (1 + ln n))`. -/
theorem dominantComponents {n : ℕ} (v : Fin n → ℝ) (hv : ∃ i, v i ≠ 0) :
    let l1 : ℝ := ∑ i : Fin n, |v i|
    let linf : ℝ := Finset.univ.sup'
      (by obtain ⟨i, _⟩ := hv; exact ⟨i, Finset.mem_univ i⟩) (fun i : Fin n => |v i|)
    ∃ S : Finset (Fin n), S.Nonempty ∧
      l1 / (2 * linf) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, l1 / (2 * (1 + Real.log n)) ≤ (S.card : ℝ) * |v i| := by
  classical
  have hn1 : 1 ≤ n := by obtain ⟨i, _⟩ := hv; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨i, _⟩ := hv; exact ⟨i, Finset.mem_univ i⟩
  let l1 : ℝ := ∑ i : Fin n, |v i|
  let linf : ℝ := Finset.univ.sup' huniv_ne (fun i : Fin n => |v i|)
  have hl1_pos : 0 < l1 := by
    obtain ⟨i0, hi0⟩ := hv
    exact lt_of_lt_of_le (abs_pos.mpr hi0)
      (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i0))
  have hlinf_pos : 0 < linf := by
    obtain ⟨i0, hi0⟩ := hv
    exact lt_of_lt_of_le (abs_pos.mpr hi0)
      (Finset.le_sup' (f := fun i => |v i|) (Finset.mem_univ i0))
  have hle_linf : ∀ i : Fin n, |v i| ≤ linf := fun i =>
    Finset.le_sup' (f := fun j => |v j|) (Finset.mem_univ i)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hden_pos : 0 < 2 * (1 + Real.log n) := by linarith
  -- Sort `Fin n` in descending order of `|v i|` with index tie-breaking (total, transitive, antisymmetric):
  let r (a b : Fin n) : Prop := |v b| < |v a| ∨ (|v b| = |v a| ∧ a.val ≤ b.val)
  have hr_tot : Std.Total r := ⟨fun a b => by
    rcases lt_trichotomy |v b| |v a| with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.val b.val with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)⟩
  have hr_trans : IsTrans (Fin n) r := ⟨fun a b c hab hbc => by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩⟩
  have hr_anti : Std.Antisymm r := ⟨fun a b hab hba => by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · linarith
    · linarith
    · exact Fin.ext (le_antisymm h1' h2')⟩
  let L : List (Fin n) := (Finset.univ : Finset (Fin n)).sort r
  have hL_nodup : L.Nodup := Finset.sort_nodup _ r
  have hL_len : L.length = n := by
    dsimp only [L]; rw [Finset.length_sort]; simp
  have hL_mem : ∀ i : Fin n, i ∈ L := fun i => (Finset.mem_sort r).mpr (Finset.mem_univ i)
  have hL_sorted : L.Pairwise r := Finset.pairwise_sort _ r
  let ord : Fin n → Fin n := fun k => L.get (k.cast hL_len.symm)
  have hord_inj : Function.Injective ord := fun a b hab => by
    have hidx := (List.nodup_iff_injective_get.mp hL_nodup) hab
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  have hord_bij : Function.Bijective ord := Finite.injective_iff_bijective.mp hord_inj
  have hord_anti : ∀ a b : Fin n, a.val ≤ b.val → |v (ord b)| ≤ |v (ord a)| := fun a b hab => by
    rcases eq_or_lt_of_le hab with heq | hlt
    · have : a = b := Fin.ext heq; rw [this]
    · have hrel := List.pairwise_iff_get.mp hL_sorted (a.cast hL_len.symm) (b.cast hL_len.symm) hlt
      exact hrel.elim le_of_lt fun ⟨he, _⟩ => he.le
  dsimp only
  by_contra hno
  push Not at hno
  -- For every prefix of size `m ≥ l1 / (2 * linf)`, the `m`-th element must violate the lower bound.
  have hbad : ∀ k : Fin n, l1 / (2 * linf) ≤ ((k.val + 1 : ℕ) : ℝ) →
      |v (ord k)| < l1 / (2 * (1 + Real.log n)) / ((k.val + 1 : ℕ) : ℝ) := fun k hk => by
    let S : Finset (Fin n) := (Finset.univ.filter fun j : Fin n => j.val ≤ k.val).image ord
    have hS_ne : S.Nonempty := ⟨ord k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩⟩
    have hS_card : S.card = k.val + 1 := by
      rw [Finset.card_image_of_injective _ hord_inj]
      have hbij : (Finset.univ.filter fun j : Fin n => j.val ≤ k.val).card = (Finset.range (k.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun a _ b _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    obtain ⟨i0, hi0S, hi0_lt⟩ := hno S hS_ne (hS_card ▸ hk)
    obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hi0S
    have hle_j : |v (ord k)| ≤ |v (ord j0)| := hord_anti j0 k (Finset.mem_filter.mp hj0).2
    have hkp : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hkp]
    rw [hS_card] at hi0_lt
    nlinarith [mul_le_mul_of_nonneg_left hle_j hkp.le]
  let A : Finset (Fin n) := Finset.univ.filter fun k : Fin n => ((k.val + 1 : ℕ) : ℝ) < l1 / (2 * linf)
  let B : Finset (Fin n) := Finset.univ.filter fun k : Fin n => l1 / (2 * linf) ≤ ((k.val + 1 : ℕ) : ℝ)
  have hsum_split : l1 = (∑ k ∈ A, |v (ord k)|) + ∑ k ∈ B, |v (ord k)| := by
    have h1 : l1 = ∑ k : Fin n, |v (ord k)| :=
      (Fintype.sum_equiv (Equiv.ofBijective ord hord_bij) (fun k => |v (ord k)|) (fun i => |v i|)
        fun _ => rfl).symm
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin n => ((k.val + 1 : ℕ) : ℝ) < l1 / (2 * linf))]
    congr 2; ext k; simp [B]
  have hA_card : (A.card : ℝ) < l1 / (2 * linf) := by
    by_cases hAe : A.Nonempty
    · obtain ⟨km, hkmA, hkm_max⟩ := A.exists_max_image (fun k : Fin n => k.val) hAe
      have hsub : A.image Fin.val ⊆ Finset.range (km.val + 1) := fun m hm => by
        obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hkm_max j hjA))
      have hc : A.card ≤ km.val + 1 := by
        calc A.card = (A.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (km.val + 1)).card := Finset.card_le_card hsub
          _ = km.val + 1 := Finset.card_range _
      exact lt_of_le_of_lt (by exact_mod_cast hc) (Finset.mem_filter.mp hkmA).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAe]; simp; positivity
  have hA_sum : ∑ k ∈ A, |v (ord k)| ≤ l1 / 2 := by
    have h1 : ∑ k ∈ A, |v (ord k)| ≤ ∑ _k ∈ A, linf := Finset.sum_le_sum fun k _ => hle_linf (ord k)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (A.card : ℝ) * linf < l1 / 2 := by
      have := mul_lt_mul_of_pos_right hA_card hlinf_pos
      rwa [div_mul_eq_mul_div, show l1 * linf / (2 * linf) = l1 / 2 by field_simp [hlinf_pos.ne']] at this
    exact h1.trans h2.le
  have hB_ne : B.Nonempty := by
    have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hl1_le : l1 ≤ (n : ℝ) * linf := by
        calc l1 = ∑ i : Fin n, |v i| := rfl
          _ ≤ ∑ _i : Fin n, linf := Finset.sum_le_sum fun i _ => hle_linf i
          _ = (n : ℝ) * linf := by simp
      rw [show (n - 1 + 1 : ℕ) = n by omega, div_le_iff₀ (by positivity)]
      nlinarith
    exact ⟨⟨n - 1, by omega⟩, hlast⟩
  have hB_sum : ∑ k ∈ B, |v (ord k)| < l1 / 2 := by
    have h1 : ∑ k ∈ B, |v (ord k)| <
        ∑ k ∈ B, (l1 / (2 * (1 + Real.log n))) * ((1 : ℝ) / ((k.val + 1 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hB_ne fun k hk => by
        rw [mul_one_div]; exact hbad k (Finset.mem_filter.mp hk).2
    have h2 : ∑ k ∈ B, (1 : ℝ) / ((k.val + 1 : ℕ) : ℝ) ≤ 1 + Real.log n := by
      have hle_icc : ∑ k ∈ B, (1 : ℝ) / ((k.val + 1 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) :=
        Finset.sum_le_sum_of_injOn (g := fun i : ℕ => (1 : ℝ) / (i : ℝ)) (fun k => k.val + 1)
          (fun a _ b _ h => Fin.ext (by dsimp at h; omega))
          (fun i hi => by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)
          (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
      exact hle_icc.trans (harmonic_sum_le_one_add_log hn1)
    rw [← Finset.mul_sum] at h1
    calc ∑ k ∈ B, |v (ord k)|
        < (l1 / (2 * (1 + Real.log n))) * ∑ k ∈ B, (1 : ℝ) / ((k.val + 1 : ℕ) : ℝ) := h1
      _ ≤ (l1 / (2 * (1 + Real.log n))) * (1 + Real.log n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = l1 / 2 := by field_simp [show (1 : ℝ) + Real.log n ≠ 0 by linarith]
  linarith

/-- **Lemma 3.5 of Sherstov–Wu (extremal dominant components):** for any `θ > 0` and vector
`v : Fin n → ℝ` with `‖v‖₁ ≥ θ`, there exists a nonempty subset `S ⊆ Fin n` satisfying:
(3.9) `|S| ≥ ‖v‖₁ / (2 ‖v‖_∞)`,
(3.10) `|S| * min_{i ∈ S} |v i| ≥ θ / (2 (1 + ln n))`, and
(3.11) `∑_{i ∉ S} |v i| < θ`. -/
theorem dominantComponents_ext {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (v : Fin n → ℝ)
    (hl1 : θ ≤ ∑ i : Fin n, |v i|) :
    let l1 : ℝ := ∑ i : Fin n, |v i|
    let linf : ℝ := Finset.univ.sup' (by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have : (∑ i : Fin n, |v i|) = 0 := by rw [← Finset.sum_empty (f := fun i : Fin n => |v i|), ← he]
      linarith) (fun i : Fin n => |v i|)
    ∃ S : Finset (Fin n), S.Nonempty ∧
      l1 / (2 * linf) ≤ (S.card : ℝ) ∧
      (∀ i ∈ S, θ / (2 * (1 + Real.log n)) ≤ (S.card : ℝ) * |v i|) ∧
      (∑ i ∈ Finset.univ \ S, |v i|) < θ := by
  classical
  have hv_ne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h0; push Not at h0
    have : (∑ i : Fin n, |v i|) = 0 := Finset.sum_eq_zero fun i _ => by simp [h0 i]
    linarith
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨i, _⟩ := hv_ne; exact ⟨i, Finset.mem_univ i⟩
  have hn1 : 1 ≤ n := by obtain ⟨i, _⟩ := hv_ne; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  let l1 : ℝ := ∑ i : Fin n, |v i|
  let linf : ℝ := Finset.univ.sup' huniv_ne (fun i : Fin n => |v i|)
  let Reg (S : Finset (Fin n)) : Prop :=
    S.Nonempty ∧ l1 / (2 * linf) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, θ / (2 * (1 + Real.log n)) ≤ (S.card : ℝ) * |v i|
  have hReg_ne : ((Finset.univ : Finset (Fin n)).powerset.filter Reg).Nonempty := by
    obtain ⟨S0, hS0_ne, hS0_card, hS0_min⟩ := dominantComponents v hv_ne
    refine ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS0_ne, hS0_card,
      fun i hi => le_trans (div_le_div_of_nonneg_right hl1 (by linarith)) (hS0_min i hi)⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    ((Finset.univ : Finset (Fin n)).powerset.filter Reg).exists_max_image Finset.card hReg_ne
  obtain ⟨_, hS_ne, hS_card, hS_min⟩ := Finset.mem_filter.mp hS_mem
  refine ⟨S, hS_ne, hS_card, hS_min, ?_⟩
  by_contra hge
  push Not at hge
  let w : Fin n → ℝ := fun i => if i ∈ S then 0 else v i
  have hw_l1 : ∑ i : Fin n, |w i| = ∑ i ∈ Finset.univ \ S, |v i| := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS0 : ∑ i ∈ S, |w i| = 0 := Finset.sum_eq_zero fun i hi => by simp [w, hi]
    have hSc : ∑ i ∈ Finset.univ \ S, |w i| = ∑ i ∈ Finset.univ \ S, |v i| :=
      Finset.sum_congr rfl fun i hi => by simp [w, (Finset.mem_sdiff.mp hi).2]
    rw [hS0, add_zero, hSc]
  have hw_ne : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h0; push Not at h0
    have : ∑ i : Fin n, |w i| = 0 := Finset.sum_eq_zero fun i _ => by simp [h0 i]
    linarith
  obtain ⟨T, hT_ne, _, hT_min⟩ := dominantComponents w hw_ne
  let T' : Finset (Fin n) := T \ S
  have hT'_ne : T'.Nonempty := by
    obtain ⟨i0, hi0⟩ := hT_ne
    by_cases hi0S : i0 ∈ S
    · have h0 := hT_min i0 hi0
      have hwi0 : w i0 = 0 := by simp [w, hi0S]
      rw [hwi0, abs_zero, mul_zero] at h0
      have hpos : 0 < (∑ i : Fin n, |w i|) / (2 * (1 + Real.log n)) := div_pos (by linarith) (by linarith)
      linarith
    · exact ⟨i0, Finset.mem_sdiff.mpr ⟨hi0, hi0S⟩⟩
  have hT'_sub : T' ⊆ T := Finset.sdiff_subset
  have hdisj : Disjoint S T' := Finset.disjoint_sdiff
  have hST_card : (S ∪ T').card = S.card + T'.card := Finset.card_union_of_disjoint hdisj
  have hST_gt : S.card < (S ∪ T').card := by rw [hST_card]; have := hT'_ne.card_pos; omega
  have hST_reg : Reg (S ∪ T') := by
    refine ⟨hS_ne.mono Finset.subset_union_left,
      hS_card.trans (by exact_mod_cast le_of_lt hST_gt), fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hiS | hiT'
    · exact (hS_min i hiS).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hST_gt) (abs_nonneg _))
    · obtain ⟨hiT, hiNS⟩ := Finset.mem_sdiff.mp hiT'
      have hwi : |w i| = |v i| := by simp [w, hiNS]
      have hle_card : (T.card : ℝ) ≤ ((S ∪ T').card : ℝ) := by
        have hsub : T ⊆ S ∪ T' := fun x hx => by
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_left _ hxS
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        exact_mod_cast Finset.card_le_card hsub
      calc θ / (2 * (1 + Real.log n))
          ≤ (∑ j : Fin n, |w j|) / (2 * (1 + Real.log n)) :=
            div_le_div_of_nonneg_right (hw_l1 ▸ hge) (by linarith)
        _ ≤ (T.card : ℝ) * |w i| := hT_min i hiT
        _ = (T.card : ℝ) * |v i| := by rw [hwi]
        _ ≤ ((S ∪ T').card : ℝ) * |v i| := mul_le_mul_of_nonneg_right hle_card (abs_nonneg _)
  have hle_max := hS_max (S ∪ T') (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hST_reg⟩)
  omega

/-! ## Section 3: Multi-Neighborhood Discrete Mass-Shifting (Theorem 4.1 & Corollary 4.2) -/

/-- The family `B(r, c, α)` of bounded univariate probability distributions on `ℕ` (eq. 4.1):
supported on `{0, ..., r'}` for some `r' ≤ r`, with `c^{t+1} / ((t+1)^2 2^{α t}) ≤ λ(t) ≤
1 / (c (t+1)^2 2^{α t})` for every `t ≤ r'`. -/
def InBRCA (r : ℕ) (c α : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ r' : ℕ, r' ≤ r ∧
    (∀ t : ℕ, r' < t → lam t = 0) ∧
    (∀ t : ℕ, 0 ≤ lam t) ∧
    (∑ t ∈ Finset.range (r' + 1), lam t) = 1 ∧
    ∀ t : ℕ, t ≤ r' →
      c ^ (t + 1) / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) ≤ lam t ∧
      lam t ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ)))

/-- The translated bounded family `B(r, c, α, Δ)`: translates `lam(t) = lam'(t - a)` of
distributions `lam' ∈ B(r, c, α)` by an integer shift `a ≤ Δ`. -/
def InBRCADelta (r : ℕ) (c α : ℝ) (Δ : ℕ) (lam : ℕ → ℝ) : Prop :=
  ∃ (lam' : ℕ → ℝ) (a : ℕ), InBRCA r c α lam' ∧ a ≤ Δ ∧
    ∀ t : ℕ, lam t = if a ≤ t then lam' (t - a) else 0

/-- Finite convex combination of `n`-fold product distributions with marginals in `P`. -/
def InConvProd (P : (ℕ → ℝ) → Prop) (n : ℕ) (Λ : (Fin n → ℕ) → ℝ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (comp : Fin k → Fin n → ℕ → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j i, P (comp j i)) ∧
    ∀ v : Fin n → ℕ, Λ v = ∑ j : Fin k, w j * vecTensorFun (comp j) v

private theorem inBRCA_c_le_one {r : ℕ} {c α : ℝ} {lam : ℕ → ℝ}
    (hc : 0 < c) (h : InBRCA r c α lam) : c ≤ 1 := by
  obtain ⟨r', _, _, _, _, hbd⟩ := h
  have h0 := hbd 0 (Nat.zero_le r')
  simp only [zero_add, pow_one, Nat.cast_zero, one_pow, mul_zero, Real.rpow_zero, mul_one, div_one] at h0
  have hle : c ≤ 1 / c := h0.1.trans h0.2
  have hsq : c ^ 2 ≤ 1 := by
    have := (le_div_iff₀ hc).mp hle
    nlinarith
  nlinarith

private theorem sum_inv_sq_tail_le {L : ℕ} (hL : 1 ≤ L) (R : ℕ) :
    (∑ t ∈ Finset.Icc L R, (1 : ℝ) / ((t : ℝ) + 1) ^ 2) ≤ 1 / (L : ℝ) := by
  by_cases hLR : L ≤ R
  · have haux : ∀ k : ℕ,
        (∑ t ∈ Finset.Icc L (L + k), (1 : ℝ) / ((t : ℝ) + 1) ^ 2) ≤
          1 / (L : ℝ) - 1 / ((L + k + 1 : ℕ) : ℝ) := fun k => by
      induction k with
      | zero =>
          simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
          have hLp : (0 : ℝ) < L := by exact_mod_cast hL
          have h1 : 1 / (L : ℝ) - 1 / ((L + 1 : ℕ) : ℝ) = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
            push_cast; field_simp [hLp.ne', show (L : ℝ) + 1 ≠ 0 by linarith]; ring
          rw [h1]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      | succ k ih =>
          have hsplit : Finset.Icc L (L + (k + 1)) = insert (L + k + 1) (Finset.Icc L (L + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hp1 : (0 : ℝ) < ((L + k + 1 : ℕ) : ℝ) := by positivity
          have hp2 : (0 : ℝ) < ((L + k + 1 : ℕ) : ℝ) + 1 := by linarith
          have hstep : (1 : ℝ) / (((L + k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
              1 / ((L + k + 1 : ℕ) : ℝ) - 1 / ((L + (k + 1) + 1 : ℕ) : ℝ) := by
            have heq : 1 / ((L + k + 1 : ℕ) : ℝ) - 1 / ((L + (k + 1) + 1 : ℕ) : ℝ) =
                1 / (((L + k + 1 : ℕ) : ℝ) * (((L + k + 1 : ℕ) : ℝ) + 1)) := by
              rw [show ((L + (k + 1) + 1 : ℕ) : ℝ) = ((L + k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
              field_simp [hp1.ne', hp2.ne']; ring
            rw [heq]
            exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp1 hp2) (by nlinarith)
          linarith
    have hR : R = L + (R - L) := by omega
    rw [hR]
    linarith [haux (R - L), show (0 : ℝ) ≤ 1 / ((L + (R - L) + 1 : ℕ) : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

private theorem choose_le_exp_div_pow (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hdesc : (n.choose s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
    have hnat : n.choose s * s.factorial ≤ n ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n s
    exact_mod_cast hnat
  have hexp_s : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) := by
    have hsingle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (s + 1), (s : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => (s : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))
    exact hsingle.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 1))
  have hexp_pow : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp_s
  have hch_le : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdesc
  calc (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := hch_le
    _ = ((n : ℝ) ^ s / (s : ℝ) ^ s) * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
        field_simp [pow_ne_zero s hs_pos.ne']
    _ ≤ ((n : ℝ) ^ s / (s : ℝ) ^ s) * (Real.exp 1) ^ s :=
        mul_le_mul_of_nonneg_left hexp_s (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by rw [div_pow, mul_pow]; ring

private theorem geom_half_tail_le (L n : ℕ) :
    (∑ s ∈ Finset.Icc L n, (1 / 2 : ℝ) ^ s) ≤ 2 * (1 / 2 : ℝ) ^ L := by
  by_cases hLn : L ≤ n
  · have haux : ∀ k : ℕ,
        (∑ s ∈ Finset.Icc L (L + k), (1 / 2 : ℝ) ^ s) =
          2 * (1 / 2 : ℝ) ^ L - (1 / 2 : ℝ) ^ (L + k) := fun k => by
      induction k with
      | zero => simp; ring
      | succ k ih =>
          have hsplit : Finset.Icc L (L + (k + 1)) = insert (L + k + 1) (Finset.Icc L (L + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih,
            show L + (k + 1) = (L + k) + 1 by omega, pow_succ]
          ring
    rw [show n = L + (n - L) by omega, haux (n - L)]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + (n - L)) by positivity]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

private theorem two_pow_le_two_mul_factorial (d : ℕ) : 2 ^ d ≤ 2 * d.factorial := by
  induction d with
  | zero => norm_num
  | succ k ih =>
      cases k with
      | zero => norm_num
      | succ k' =>
          rw [pow_succ, Nat.factorial_succ]
          have hle : 2 ≤ k' + 2 := by omega
          calc 2 ^ (k' + 1) * 2 ≤ (2 * (k' + 1).factorial) * 2 := Nat.mul_le_mul_right 2 ih
            _ = 2 * (2 * (k' + 1).factorial) := by ring
            _ ≤ 2 * ((k' + 2) * (k' + 1).factorial) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hle)

private theorem rsCorrectorNat_abs_le {k : ℕ} (u : Fin k → ℕ) (d : ℕ) (hd : d < vecWeight u)
    (hd1 : 1 ≤ d) (w : Fin k → ℕ) :
    |rsCorrectorNat u d w| ≤ 2 * (vecWeight u : ℝ) ^ d := by
  obtain ⟨hsupp, hval_u, hl1, _⟩ := rsCorrectorNat_spec u d hd
  have hwt_pos : (1 : ℝ) ≤ vecWeight u := by exact_mod_cast (by omega : 1 ≤ vecWeight u)
  have hpow_ge1 : (1 : ℝ) ≤ (vecWeight u : ℝ) ^ d := one_le_pow₀ hwt_pos
  by_cases hwu : w = u
  · subst hwu; rw [hval_u, abs_one]; linarith
  · by_cases hwB : w ∈ boxSet u
    · have huB : u ∈ boxSet u := (mem_boxSet _ _).mpr fun _ => le_rfl
      have hpair : |rsCorrectorNat u d u| + |rsCorrectorNat u d w| ≤ l1On (boxSet u) (rsCorrectorNat u d) := by
        dsimp only [l1On]
        rw [← Finset.add_sum_erase _ _ huB]
        exact add_le_add le_rfl (Finset.single_le_sum (f := fun v => |rsCorrectorNat u d v|)
          (fun _ _ => abs_nonneg _) (Finset.mem_erase.mpr ⟨hwu, hwB⟩))
      rw [hval_u, abs_one] at hpair
      have hch_le : (2 : ℝ) ^ d * ((vecWeight u).choose d : ℝ) ≤ 2 * (vecWeight u : ℝ) ^ d := by
        have hnat : 2 ^ d * (vecWeight u).choose d ≤ 2 * (vecWeight u) ^ d := by
          calc 2 ^ d * (vecWeight u).choose d
              ≤ (2 * d.factorial) * (vecWeight u).choose d :=
                Nat.mul_le_mul_right _ (two_pow_le_two_mul_factorial d)
            _ = 2 * ((vecWeight u).descFactorial d) := by
                rw [mul_assoc, Nat.descFactorial_eq_factorial_mul_choose]
            _ ≤ 2 * (vecWeight u) ^ d := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow _ _)
        exact_mod_cast hnat
      linarith
    · have h0 : rsCorrectorNat u d w = 0 := by_contra fun h => by
        rcases hsupp w h with rfl | ⟨hle, _⟩
        · exact hwu rfl
        · exact hwB ((mem_boxSet _ _).mpr hle)
      rw [h0, abs_zero]; positivity

private noncomputable def restrictS {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) : Fin S.card → ℕ :=
  fun k => x (S.equivFin.symm k).1

private theorem vecWeight_restrictS {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ) :
    vecWeight (restrictS S x) = ∑ i ∈ S, x i := by
  dsimp only [vecWeight, restrictS]
  rw [← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv S.equivFin.symm (fun k => x (S.equivFin.symm k).1) (fun i => x i.1) fun _ => rfl

private noncomputable def coordLift {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℕ)
    (φ : (Fin S.card → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  if ∀ i : Fin n, i ∉ S → x i = v i then φ (restrictS S x) else 0

private theorem hasOrthGeOn_coordLift {n D : ℕ} (R : Fin n → ℕ) (S : Finset (Fin n))
    (v : Fin n → ℕ) (hvR : v ∈ boxSet R) (φ : (Fin S.card → ℕ) → ℝ)
    (hφ : HasOrthGeOn (boxSet (restrictS S v)) D φ) :
    HasOrthGeOn (boxSet R) D (coordLift S v φ) := by
  classical
  let Sc := {i : Fin n // i ∉ S}
  let e : Fin S.card ⊕ Sc ≃ Fin n :=
    { toFun := Sum.elim (fun k => (S.equivFin.symm k).1) Subtype.val
      invFun := fun i => if h : i ∈ S then Sum.inl (S.equivFin ⟨i, h⟩) else Sum.inr ⟨i, h⟩
      left_inv := fun s => by
        rcases s with k | ⟨i, hi⟩
        · simp [(S.equivFin.symm k).2]
        · simp [hi]
      right_inv := fun i => by
        by_cases h : i ∈ S
        · simp [h]
        · simp [h] }
  let vSc : Sc → ℕ := fun j => v j.1
  let δ : (Sc → ℕ) → ℝ := fun y => if y = vSc then 1 else 0
  have hδ : HasOrthGeOn {vSc} 0 δ :=
    ⟨fun y hy => Finset.mem_singleton.mpr (by by_contra hne; exact hy (by simp [δ, hne])),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hten := hasOrthGeOn_tensor hφ hδ
  rw [add_zero] at hten
  have hren := hasOrthGe_rename e ⟨_, hten⟩
  obtain ⟨T, hT⟩ := hren
  have heq : (fun x : Fin n → ℕ => tensorFun φ δ (fun s => x (e s))) = coordLift S v φ := by
    funext x
    simp only [tensorFun, coordLift, δ, vSc, e, Equiv.coe_fn_mk, Sum.elim]
    by_cases h : ∀ i : Fin n, i ∉ S → x i = v i
    · have h2 : (fun j : Sc => x j.1) = fun j : Sc => v j.1 := funext fun j => h j.1 j.2
      rw [ite_t h, ite_t h2, mul_one]; rfl
    · have h2 : ¬ ((fun j : Sc => x j.1) = fun j : Sc => v j.1) := fun heq =>
        h fun i hi => congrFun heq ⟨i, hi⟩
      rw [ite_f h, ite_f h2, mul_zero]
  rw [heq] at hT
  have hsuppR : ∀ x, coordLift S v φ x ≠ 0 → x ∈ boxSet R := fun x hx => by
    dsimp only [coordLift] at hx
    split_ifs at hx with hSc
    · have hSmem := (mem_boxSet _ _).mp (hφ.1 _ hx)
      refine (mem_boxSet _ _).mpr fun i => ?_
      by_cases hi : i ∈ S
      · have hk := hSmem (S.equivFin ⟨i, hi⟩)
        dsimp only [restrictS] at hk
        simp only [Equiv.symm_apply_apply] at hk
        exact hk.trans ((mem_boxSet _ _).mp hvR i)
      · rw [hSc i hi]; exact (mem_boxSet _ _).mp hvR i
    · exact absurd rfl hx
  refine ⟨hsuppR, fun P hP => ?_⟩
  rw [← innerPolyOn_subset (Finset.subset_union_left (s₁ := boxSet R) (s₂ := T)) hsuppR P,
    innerPolyOn_subset (Finset.subset_union_right (s₁ := boxSet R) (s₂ := T)) hT.1 P]
  exact hT.2 P hP

private theorem shiftPoly_eval {n : ℕ} (a : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) (y : Fin n → ℕ) :
    MvPolynomial.eval (fun i => ((y i + a i : ℕ) : ℝ)) P =
      MvPolynomial.eval (fun i => (y i : ℝ))
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X,
        map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Nat.cast_add]

private theorem shiftPoly_totalDegree_le {n : ℕ} (a : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) P).totalDegree ≤
      P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hgen : ∀ s : Finset (Fin n →₀ ℕ),
      (∀ m ∈ s, m.sum (fun _ k => k) ≤ P.totalDegree) →
      (∑ m ∈ s, (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) (P.coeff m) *
        ∏ i : Fin n, (MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ m i).totalDegree ≤
        P.totalDegree := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
        rw [Finset.sum_insert hm]
        refine (MvPolynomial.totalDegree_add _ _).trans
          (max_le ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')))
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        have hsum_le :
            (∑ i : Fin n, ((MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) ^ m i).totalDegree) ≤
              ∑ i : Fin n, m i := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hlin :
              (MvPolynomial.X i + MvPolynomial.C (a i : ℝ) :
                MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_add _ _).trans
              (max_le (MvPolynomial.totalDegree_X (R := ℝ) i).le
                (by rw [MvPolynomial.totalDegree_C]; omega))
          simpa using Nat.mul_le_mul_left (m i) hlin
        exact hsum_le.trans ((Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm.trans_le
          (hs m (Finset.mem_insert_self m s)))
  exact hgen P.support fun m hm => MvPolynomial.le_totalDegree hm

private theorem hasOrthGe_shift {n D : ℕ} (a : Fin n → ℕ) {φ : (Fin n → ℕ) → ℝ}
    (hφ : HasOrthGe D φ) :
    HasOrthGe D (fun x : Fin n → ℕ => if ∀ i, a i ≤ x i then φ (fun i => x i - a i) else 0) := by
  classical
  obtain ⟨S, hS⟩ := hφ
  let shiftEmb : (Fin n → ℕ) ↪ (Fin n → ℕ) :=
    ⟨fun y i => y i + a i, fun y₁ y₂ h => funext fun i => by
      have := congrFun h i; dsimp only at this; omega⟩
  refine ⟨S.map shiftEmb, fun x hx => ?_, fun P hP => ?_⟩
  · dsimp only at hx
    split_ifs at hx with ha
    · refine Finset.mem_map.mpr ⟨fun i => x i - a i, hS.1 _ hx, funext fun i => ?_⟩
      change x i - a i + a i = x i; have := ha i; omega
    · exact absurd rfl hx
  · dsimp only [innerPolyOn]
    rw [Finset.sum_map]
    let Q : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i : ℝ)) P
    have hQ_eval := shiftPoly_eval a P
    have hQ_deg := shiftPoly_totalDegree_le a P
    have hsum_eq : (∑ y ∈ S, (if ∀ i, a i ≤ shiftEmb y i then φ (fun i => shiftEmb y i - a i) else 0) *
          MvPolynomial.eval (fun i => ((shiftEmb y i : ℕ) : ℝ)) P) = innerPolyOn S φ Q := by
      dsimp only [innerPolyOn]
      refine Finset.sum_congr rfl fun y _ => ?_
      have ha : ∀ i, a i ≤ shiftEmb y i := fun i => Nat.le_add_left (a i) (y i)
      have hsub : (fun i => shiftEmb y i - a i) = y := funext fun i => Nat.add_sub_cancel (y i) (a i)
      rw [ite_t ha, hsub,
        show (fun i => ((shiftEmb y i : ℕ) : ℝ)) = fun i => ((y i + a i : ℕ) : ℝ) from rfl,
        hQ_eval y]
    rw [hsum_eq]
    exact hS.2 Q (lt_of_le_of_lt hQ_deg hP)

private theorem piFinset_dep_prod_sum {n : ℕ} (t : Fin n → Finset ℕ) (f : Fin n → ℕ → ℝ) :
    (∑ X ∈ Fintype.piFinset t, ∏ i : Fin n, f i (X i)) =
      ∏ i : Fin n, ∑ x ∈ t i, f i x := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hbij :
          (∑ X ∈ Fintype.piFinset t, ∏ i : Fin (m + 1), f i (X i)) =
            ∑ p ∈ t 0 ×ˢ Fintype.piFinset (fun i : Fin m => t i.succ),
              f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
        refine Finset.sum_bij (fun X _ => (X 0, fun i : Fin m => X i.succ))
          (fun X hX => by
            rw [Fintype.mem_piFinset] at hX
            exact Finset.mem_product.mpr ⟨hX 0, Fintype.mem_piFinset.mpr fun i => hX i.succ⟩)
          (fun X₁ _ X₂ _ h => funext fun i => Fin.cases (Prod.mk.inj h).1
            (fun j => congrFun (Prod.mk.inj h).2 j) i)
          (fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            exact ⟨Fin.cons p.1 p.2,
              Fintype.mem_piFinset.mpr (Fin.cases hp1 fun j => Fintype.mem_piFinset.mp hp2 j),
              Prod.ext (by dsimp only; exact Fin.cons_zero _ _)
                (funext fun j => by dsimp only; exact Fin.cons_succ _ _ _)⟩)
          (fun X _ => by simp [Fin.prod_univ_succ])
      rw [hbij, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ih (fun i => t i.succ) (fun i => f i.succ)]
      rw [Fin.prod_univ_succ]

private theorem prod_le_prod_nonneg_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem multiNeighborhoodMassShift_perS {n d θ : ℕ} {c α : ℝ} (hn : 1 ≤ n)
    (hc : 0 < c) (hc1 : c ≤ 1) (hα : 0 ≤ α) (hθd : 2 * d ≤ θ) (hθ_pos : 1 ≤ θ)
    (lam : Fin n → ℕ → ℝ) (r' : Fin n → ℕ)
    (hr'_nn : ∀ i t, 0 ≤ lam i t)
    (hr'_bd : ∀ i t, t ≤ r' i →
      c ^ (t + 1) / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) ≤ lam i t ∧
      lam i t ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))))
    (H : Finset (Fin n → ℕ)) (Sv : (Fin n → ℕ) → Finset (Fin n))
    (hH_sub : ∀ v ∈ H, v ∈ boxSet r' ∧ 2 * θ ≤ vecWeight v)
    (hSv_spec : ∀ v ∈ H,
      (∀ i ∈ Sv v, (θ : ℝ) / (2 * (1 + Real.log n)) ≤ ((Sv v).card : ℝ) * (v i : ℝ)) ∧
      (∑ i ∈ Finset.univ \ Sv v, v i) < θ)
    (x : Fin n → ℕ) (hxB : x ∈ boxSet r')
    (S : Finset (Fin n)) (hScard_pos : 1 ≤ S.card) :
    (∑ v ∈ H.filter (fun v => Sv v = S),
      if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then vecTensorFun lam v else 0) ≤
    ((Real.exp 1) ^ 2 / c) ^ d * (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) *
      (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card * vecTensorFun lam x := by
  classical
  let Λ : (Fin n → ℕ) → ℝ := vecTensorFun lam
  have hΛ_nn : ∀ y, 0 ≤ Λ y := fun y => Finset.prod_nonneg fun i _ => hr'_nn i (y i)
  have hθr_pos : (0 : ℝ) < θ := by exact_mod_cast hθ_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hScard_rpos : (0 : ℝ) < S.card := by exact_mod_cast hScard_pos
  by_cases hxS_le : (∑ i ∈ S, x i) ≤ d
  · have h425 : (∏ i ∈ S, (lam i (x i))⁻¹) ≤
        c ^ (-(S.card : ℤ)) * ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ d := by
      have h1 : ∀ i ∈ S, (lam i (x i))⁻¹ ≤
          c⁻¹ * ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ (x i) := fun i _ => by
        have hlb := (hr'_bd i (x i) ((mem_boxSet _ _).mp hxB i)).1
        have hinv := inv_anti₀ (by positivity) hlb
        rw [inv_div] at hinv
        have hexp_x : ((x i : ℝ) + 1) ^ 2 ≤ ((Real.exp 1) ^ 2) ^ (x i) := by
          have hle : (x i : ℝ) + 1 ≤ Real.exp (x i : ℝ) := Real.add_one_le_exp (x i : ℝ)
          have hexp_pow : Real.exp (x i : ℝ) = (Real.exp 1) ^ (x i) := by
            rw [← Real.exp_nat_mul, mul_one]
          calc ((x i : ℝ) + 1) ^ 2 ≤ (Real.exp (x i : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hle 2
            _ = ((Real.exp 1) ^ (x i)) ^ 2 := by rw [hexp_pow]
            _ = ((Real.exp 1) ^ 2) ^ (x i) := by rw [← pow_mul, mul_comm, pow_mul]
        have h2α : (2 : ℝ) ^ (α * (x i : ℝ)) = ((2 : ℝ) ^ α) ^ (x i) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hcx : c ^ (x i + 1) = c * c ^ (x i) := by rw [pow_succ, mul_comm]
        calc (lam i (x i))⁻¹
            ≤ (((x i : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (x i : ℝ))) / c ^ (x i + 1) := hinv
          _ ≤ (((Real.exp 1) ^ 2) ^ (x i) * ((2 : ℝ) ^ α) ^ (x i)) / (c * c ^ (x i)) := by
              rw [h2α, hcx]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_x (by positivity))
                (by positivity)
          _ = c⁻¹ * ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ (x i) := by
              rw [div_pow, mul_pow]; field_simp [hc.ne']
      have hprod := prod_le_prod_nonneg_real S _ _
        (fun i _ => inv_nonneg.mpr (hr'_nn i (x i))) h1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum] at hprod
      have hbase_ge1 : 1 ≤ (2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c := by
        rw [one_le_div hc]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα
        have he : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := one_le_pow₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
        nlinarith
      have hpow_le : ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ (∑ i ∈ S, x i) ≤
          ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ d := pow_le_pow_right₀ hbase_ge1 hxS_le
      have hcz : (c⁻¹) ^ S.card = c ^ (-(S.card : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hcz] at hprod
      exact hprod.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    let HS : Finset (Fin n → ℕ) :=
      (H.filter fun v => Sv v = S).filter fun v => ∀ i, i ∉ S → x i = v i
    have hsum_HS : (∑ v ∈ H.filter (fun v => Sv v = S),
        if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0) =
        ∑ v ∈ HS, Λ v := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hSv := (Finset.mem_filter.mp hv).2
      rw [hSv]
      by_cases hSc : ∀ i, i ∉ S → x i = v i
      · rw [ite_t hSc, ite_t ⟨hxS_le, hSc⟩]
      · rw [ite_f hSc, ite_f fun h => hSc h.2]
    let Lmin : ℕ := Nat.ceil ((θ : ℝ) / (2 * (S.card : ℝ) * (1 + Real.log n)))
    have hLmin_pos : 1 ≤ Lmin := Nat.ceil_pos.mpr (by positivity)
    have hLmin_ge : (θ : ℝ) / (2 * (S.card : ℝ) * (1 + Real.log n)) ≤ (Lmin : ℝ) := Nat.le_ceil _
    let tS (i : Fin n) : Finset ℕ := if i ∈ S then Finset.Icc Lmin (r' i) else {x i}
    let BoxS : Finset (Fin n → ℕ) := Fintype.piFinset tS
    have hHS_sub : HS ⊆ BoxS := fun v hv => by
      obtain ⟨hvH', hSc⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvH, hSv_eq⟩ := Finset.mem_filter.mp hvH'
      have hvB := (hH_sub v hvH).1
      have hspec := hSv_spec v hvH
      rw [hSv_eq] at hspec
      refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [tS]
      by_cases hi : i ∈ S
      · rw [ite_t hi]
        refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, (mem_boxSet _ _).mp hvB i⟩
        have hmin := hspec.1 i hi
        have hden1 : (0 : ℝ) < 2 * (1 + Real.log n) := by linarith
        have hden2 : (0 : ℝ) < 2 * (S.card : ℝ) * (1 + Real.log n) := by positivity
        rw [div_le_iff₀ hden2]
        have hmul := (div_le_iff₀ hden1).mp hmin
        linarith
      · rw [ite_f hi, Finset.mem_singleton]; exact (hSc i hi).symm
    have hΛv_ratio : ∀ v ∈ HS,
        Λ v ≤ (2 : ℝ) ^ (-(α * (θ : ℝ))) *
          (∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) *
          (∏ i ∈ S, (lam i (x i))⁻¹) * Λ x := fun v hv => by
      obtain ⟨hvH', hSc⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvH, hSv_eq⟩ := Finset.mem_filter.mp hvH'
      obtain ⟨hvB, hvW⟩ := hH_sub v hvH
      have hrem := (hSv_spec v hvH).2
      rw [hSv_eq] at hrem
      have hvS_ge : θ ≤ ∑ i ∈ S, v i := by
        have hsplit : vecWeight v = (∑ i ∈ S, v i) + ∑ i ∈ Finset.univ \ S, v i := by
          dsimp only [vecWeight]; symm; rw [add_comm]
          exact Finset.sum_sdiff (Finset.subset_univ S)
        omega
      have hΛ_fac : Λ v = (∏ i ∈ S, lam i (v i)) * (∏ i ∈ S, (lam i (x i))⁻¹) * Λ x := by
        have hvx : Λ v = (∏ i ∈ S, lam i (v i)) * ∏ i ∈ Finset.univ \ S, lam i (x i) := by
          dsimp only [Λ, vecTensorFun]
          rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
          congr 1; exact Finset.prod_congr rfl fun i hi => by rw [hSc i (Finset.mem_sdiff.mp hi).2]
        have hx_split : Λ x = (∏ i ∈ S, lam i (x i)) * ∏ i ∈ Finset.univ \ S, lam i (x i) := by
          dsimp only [Λ, vecTensorFun]; rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
        have hcancel : (∏ i ∈ S, (lam i (x i))⁻¹) * (∏ i ∈ S, lam i (x i)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ =>
            inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le (by positivity)
              (hr'_bd i (x i) ((mem_boxSet _ _).mp hxB i)).1))
        rw [hvx, hx_split]; linear_combination
          -(∏ i ∈ S, lam i (v i)) * (∏ i ∈ Finset.univ \ S, lam i (x i)) * hcancel
      have hprod_v : ∏ i ∈ S, lam i (v i) ≤ (2 : ℝ) ^ (-(α * (θ : ℝ))) *
          ∏ i ∈ S, (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) := by
        have hpt : ∀ i ∈ S, lam i (v i) ≤
            (2 : ℝ) ^ (-(α * (v i : ℝ))) * ((1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2)) := fun i _ => by
          have hub := (hr'_bd i (v i) ((mem_boxSet _ _).mp hvB i)).2
          refine hub.trans_eq ?_
          rw [Real.rpow_neg (by norm_num)]
          field_simp [hc.ne']
        have hp := prod_le_prod_nonneg_real S _ _ (fun i _ => hr'_nn i (v i)) hpt
        rw [Finset.prod_mul_distrib] at hp
        have hpow_prod : ∏ i ∈ S, (2 : ℝ) ^ (-(α * (v i : ℝ))) =
            (2 : ℝ) ^ (-(α * ((∑ i ∈ S, v i : ℕ) : ℝ))) := by
          rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [hpow_prod] at hp
        have h2le : (2 : ℝ) ^ (-(α * ((∑ i ∈ S, v i : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-(α * (θ : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hvS_ge) hα))
        exact hp.trans (mul_le_mul_of_nonneg_right h2le (Finset.prod_nonneg fun _ _ => by positivity))
      have hprod_univ : (∏ i ∈ S, (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2)) =
          ∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext i; simp
      rw [hΛ_fac, ← hprod_univ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod_v (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hr'_nn i (x i))))
        (hΛ_nn x)
    have hBox_sum : (∑ v ∈ BoxS, ∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) ≤
        (2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ))) ^ S.card := by
      rw [piFinset_dep_prod_sum tS (fun i t => if i ∈ S then (1 : ℝ) / (c * ((t : ℝ) + 1) ^ 2) else 1)]
      have hterm_le : ∀ i : Fin n,
          (∑ t ∈ tS i, if i ∈ S then (1 : ℝ) / (c * ((t : ℝ) + 1) ^ 2) else 1) ≤
            if i ∈ S then 2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ)) else 1 := fun i => by
        by_cases hi : i ∈ S
        · simp only [tS, ite_t hi]
          have hfac : (∑ t ∈ Finset.Icc Lmin (r' i), (1 : ℝ) / (c * ((t : ℝ) + 1) ^ 2)) =
              c⁻¹ * ∑ t ∈ Finset.Icc Lmin (r' i), (1 : ℝ) / ((t : ℝ) + 1) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by field_simp [hc.ne']
          rw [hfac]
          have htail := sum_inv_sq_tail_le hLmin_pos (r' i)
          have hL_inv : 1 / (Lmin : ℝ) ≤ 2 * (S.card : ℝ) * (1 + Real.log n) / (θ : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hθr_pos, one_mul]
            have hmul := (div_le_iff₀ (show (0 : ℝ) < 2 * (S.card : ℝ) * (1 + Real.log n) by positivity)).mp hLmin_ge
            linarith
          calc c⁻¹ * ∑ t ∈ Finset.Icc Lmin (r' i), (1 : ℝ) / ((t : ℝ) + 1) ^ 2
              ≤ c⁻¹ * (1 / (Lmin : ℝ)) := mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hc.le)
            _ ≤ c⁻¹ * (2 * (S.card : ℝ) * (1 + Real.log n) / (θ : ℝ)) :=
                mul_le_mul_of_nonneg_left hL_inv (inv_nonneg.mpr hc.le)
            _ = 2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ)) := by field_simp [hc.ne']
        · simp only [tS, ite_f hi, Finset.sum_singleton]; exact le_rfl
      have hprod_le := prod_le_prod_nonneg_real Finset.univ _ _
        (fun i _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (fun i _ => hterm_le i)
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; simp
    have hinv_nn : 0 ≤ ∏ i ∈ S, (lam i (x i))⁻¹ :=
      Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hr'_nn i (x i))
    have hHS_sub_sum :
        (∑ v ∈ HS, ∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) ≤
        (∑ v ∈ BoxS, ∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hHS_sub fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
    have hHS_bound : (∑ v ∈ HS, Λ v) ≤
        (2 : ℝ) ^ (-(α * (θ : ℝ))) * (2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ))) ^ S.card *
          (∏ i ∈ S, (lam i (x i))⁻¹) * Λ x := by
      calc ∑ v ∈ HS, Λ v
          ≤ ∑ v ∈ HS, (2 : ℝ) ^ (-(α * (θ : ℝ))) *
              (∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) *
              (∏ i ∈ S, (lam i (x i))⁻¹) * Λ x := Finset.sum_le_sum hΛv_ratio
        _ = (2 : ℝ) ^ (-(α * (θ : ℝ))) *
              (∑ v ∈ HS, ∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) *
              (∏ i ∈ S, (lam i (x i))⁻¹) * Λ x := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ (-(α * (θ : ℝ))) *
              (∑ v ∈ BoxS, ∏ i : Fin n, if i ∈ S then (1 : ℝ) / (c * ((v i : ℝ) + 1) ^ 2) else 1) *
              (∏ i ∈ S, (lam i (x i))⁻¹) * Λ x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hHS_sub_sum (by positivity)) hinv_nn) (hΛ_nn x)
        _ ≤ _ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hBox_sum (by positivity)) hinv_nn) (hΛ_nn x)
    have hpow_comb : (2 : ℝ) ^ (-(α * (θ : ℝ))) * ((2 : ℝ) ^ α) ^ d ≤
        (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ α) d, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hθ2 : (((θ + 1) / 2 : ℕ) : ℝ) + (d : ℝ) ≤ (θ : ℝ) := by
        exact_mod_cast (by omega : (θ + 1) / 2 + d ≤ θ)
      nlinarith
    have hc_comb : (2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ))) ^ S.card * c ^ (-(S.card : ℤ)) =
        (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
      congr 1; field_simp [hc.ne', hθr_pos.ne']
    have hterm_nn : 0 ≤ (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card := by positivity
    have hbase_nn : 0 ≤ ((Real.exp 1) ^ 2 / c) ^ d := by positivity
    rw [hsum_HS]
    calc ∑ v ∈ HS, Λ v
        ≤ (2 : ℝ) ^ (-(α * (θ : ℝ))) * (2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ))) ^ S.card *
            (c ^ (-(S.card : ℤ)) * ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ d) * Λ x :=
          hHS_bound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h425 (by positivity)) (hΛ_nn x))
      _ = ((Real.exp 1) ^ 2 / c) ^ d * ((2 : ℝ) ^ (-(α * (θ : ℝ))) * ((2 : ℝ) ^ α) ^ d) *
            ((2 * (S.card : ℝ) * (1 + Real.log n) / (c * (θ : ℝ))) ^ S.card * c ^ (-(S.card : ℤ))) * Λ x := by
          rw [show ((2 : ℝ) ^ α * (Real.exp 1) ^ 2 / c) ^ d =
              ((2 : ℝ) ^ α) ^ d * ((Real.exp 1) ^ 2 / c) ^ d by rw [mul_div_assoc, mul_pow]]
          ring
      _ ≤ ((Real.exp 1) ^ 2 / c) ^ d * (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) *
            (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card * Λ x := by
          rw [hc_comb]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_comb hbase_nn) hterm_nn) (hΛ_nn x)
  · have hzero : (∑ v ∈ H.filter (fun v => Sv v = S),
        if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        rw [(Finset.mem_filter.mp hv).2, ite_f fun h => hxS_le h.1]
    rw [hzero]
    exact mul_nonneg (by positivity) (hΛ_nn x)

/-- **Theorem 4.1 of Sherstov–Wu (multi-neighborhood discrete mass-shifting):**
for any product distribution `Λ = ⊗_{i=1}^n lam_i` with `lam_i ∈ B(r, c, α)` (`c > 0, α ≥ 0`)
and positive integers `d, θ` satisfying `θ ≥ 2d` and `θ ≥ 4 e n (1 + ln n) / c^2`, there exists
a function `lamTilde : (Fin n → ℕ) → ℝ` supported on `(supp Λ)|_{< 2θ}` with
`HasOrthGe (d + 1) (Λ - lamTilde)` and pointwise error
`|Λ x - lamTilde x| ≤ (8 n r / c)^d * 2^{-⌈θ/r⌉ - α ⌈θ/2⌉ + 2} * Λ x` on `vecWeight x < 2θ`. -/
theorem multiNeighborhoodMassShift {n r d θ : ℕ} {c α : ℝ} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hc : 0 < c) (hα : 0 ≤ α) (hθd : 2 * d ≤ θ)
    (hθc : 4 * Real.exp 1 * (n : ℝ) * (1 + Real.log n) / c ^ 2 ≤ (θ : ℝ))
    (lam : Fin n → ℕ → ℝ) (hlam : ∀ i, InBRCA r c α (lam i)) :
    let Λ : (Fin n → ℕ) → ℝ := vecTensorFun lam
    ∃ lamTilde : (Fin n → ℕ) → ℝ,
      (∀ x, lamTilde x ≠ 0 → Λ x ≠ 0 ∧ vecWeight x < 2 * θ) ∧
      HasOrthGe (d + 1) (fun x => Λ x - lamTilde x) ∧
      ∀ x, vecWeight x < 2 * θ →
        |Λ x - lamTilde x| ≤
          (8 * (n : ℝ) * (r : ℝ) / c) ^ d *
            (2 : ℝ) ^ (-((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) -
              α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) * Λ x := by
  classical
  let Λ : (Fin n → ℕ) → ℝ := vecTensorFun lam
  have hc1 : c ≤ 1 := inBRCA_c_le_one hc (hlam ⟨0, hn⟩)
  have hθ_pos : 1 ≤ θ := by omega
  have hθr_pos : (0 : ℝ) < θ := by exact_mod_cast hθ_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  -- Degenerate case `r = 0`: `Λ` is the point mass at `0`, so `lamTilde = Λ` works trivially.
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨Λ, fun x hx => ⟨hx, ?_⟩,
      ⟨∅, fun x hx => absurd (sub_self (Λ x)) hx, fun _ _ => by simp [innerPolyOn]⟩,
      fun x _ => by
        rw [sub_self, abs_zero]
        have hΛnn : 0 ≤ Λ x := Finset.prod_nonneg fun i _ => by
          obtain ⟨_, _, _, hnn, _, _⟩ := hlam i; exact hnn (x i)
        positivity⟩
    have hx0 : ∀ i, x i = 0 := fun i => by
      obtain ⟨r', hr'0, hsupp, _, _, _⟩ := hlam i
      by_contra hne
      have h0 : lam i (x i) = 0 := hsupp (x i) (by omega)
      have hprod0 : Λ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      exact hx hprod0
    have hwt0 : vecWeight x = 0 := Finset.sum_eq_zero fun i _ => hx0 i
    omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  -- Extract exact support upper bounds `r' i ≤ r` for each coordinate `i`.
  choose r' hr'_le hr'_supp hr'_nn hr'_sum hr'_bd using hlam
  have hΛ_nn : ∀ x, 0 ≤ Λ x := fun x => Finset.prod_nonneg fun i _ => hr'_nn i (x i)
  have hΛ_pos_iff : ∀ x, Λ x ≠ 0 ↔ x ∈ boxSet r' := fun x => by
    constructor
    · intro hx
      refine (mem_boxSet _ _).mpr fun i => ?_
      by_contra hgt
      exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (hr'_supp i (x i) (Nat.lt_of_not_ge hgt)))
    · intro hx
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hlb := (hr'_bd i (x i) ((mem_boxSet _ _).mp hx i)).1
      exact ne_of_gt (lt_of_lt_of_le (by positivity) hlb)
  -- Heavy set `H := (boxSet r')|_{≥ 2θ}`:
  let H : Finset (Fin n → ℕ) := (boxSet r').filter fun v => 2 * θ ≤ vecWeight v
  -- For every `v ∈ H`, choose dominant coordinate subset `S(v)` from Lemma 3.5:
  have hdom : ∀ v : Fin n → ℕ, v ∈ H →
      ∃ S : Finset (Fin n), S.Nonempty ∧
        (θ : ℝ) / (r : ℝ) ≤ (S.card : ℝ) ∧
        (∀ i ∈ S, (θ : ℝ) / (2 * (1 + Real.log n)) ≤ (S.card : ℝ) * (v i : ℝ)) ∧
        (∑ i ∈ Finset.univ \ S, v i) < θ := fun v hv => by
    have hvB := (Finset.mem_filter.mp hv).1
    have hvW := (Finset.mem_filter.mp hv).2
    have hl1_eq : (∑ i : Fin n, |(v i : ℝ)|) = (vecWeight v : ℝ) := by
      dsimp only [vecWeight]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
    have hl1_ge : (θ : ℝ) ≤ ∑ i : Fin n, |(v i : ℝ)| := by
      rw [hl1_eq]; exact_mod_cast (by omega : θ ≤ vecWeight v)
    obtain ⟨S, hSne, hScard, hSmin, hSrem⟩ :=
      dominantComponents_ext hθr_pos (fun i => (v i : ℝ)) hl1_ge
    have hlinf_le : Finset.univ.sup' (⟨⟨0, hn⟩, Finset.mem_univ _⟩) (fun i : Fin n => |(v i : ℝ)|) ≤ (r : ℝ) := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast ((mem_boxSet _ _).mp hvB i).trans (hr'_le i)
    have hlinf_pos : 0 < Finset.univ.sup' (⟨⟨0, hn⟩, Finset.mem_univ _⟩) (fun i : Fin n => |(v i : ℝ)|) := by
      have hne : ∃ i, (v i : ℝ) ≠ 0 := by
        by_contra h0; push Not at h0
        have : (vecWeight v : ℝ) = 0 := by rw [← hl1_eq]; exact Finset.sum_eq_zero fun i _ => by simp [h0 i]
        have : (0 : ℝ) < vecWeight v := by exact_mod_cast (by omega : 0 < vecWeight v)
        linarith
      obtain ⟨i0, hi0⟩ := hne
      exact lt_of_lt_of_le (abs_pos.mpr hi0) (Finset.le_sup' (f := fun i => |(v i : ℝ)|) (Finset.mem_univ i0))
    have hcard_ge : (θ : ℝ) / (r : ℝ) ≤ (S.card : ℝ) := by
      calc (θ : ℝ) / (r : ℝ) = (2 * (θ : ℝ)) / (2 * (r : ℝ)) := by ring
        _ ≤ (vecWeight v : ℝ) / (2 * (r : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hvW) (by positivity)
        _ = (∑ i : Fin n, |(v i : ℝ)|) / (2 * (r : ℝ)) := by rw [hl1_eq]
        _ ≤ (∑ i : Fin n, |(v i : ℝ)|) / (2 * Finset.univ.sup' _ (fun i : Fin n => |(v i : ℝ)|)) :=
            div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity) (by linarith)
        _ ≤ (S.card : ℝ) := hScard
    refine ⟨S, hSne, hcard_ge,
      fun i hi => by simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (v i))] using hSmin i hi, ?_⟩
    have hrem_eq : (∑ i ∈ Finset.univ \ S, |(v i : ℝ)|) = ((∑ i ∈ Finset.univ \ S, v i : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
    rw [hrem_eq] at hSrem
    exact_mod_cast hSrem
  let Sv (v : Fin n → ℕ) : Finset (Fin n) := if hv : v ∈ H then (hdom v hv).choose else Finset.univ
  have hSv_spec : ∀ v (hv : v ∈ H),
      (Sv v).Nonempty ∧ (θ : ℝ) / (r : ℝ) ≤ ((Sv v).card : ℝ) ∧
      (∀ i ∈ Sv v, (θ : ℝ) / (2 * (1 + Real.log n)) ≤ ((Sv v).card : ℝ) * (v i : ℝ)) ∧
      (∑ i ∈ Finset.univ \ Sv v, v i) < θ := fun v hv => by
    simp only [Sv, hv, dite_true]; exact (hdom v hv).choose_spec
  have hSv_wt : ∀ v ∈ H, d < vecWeight (restrictS (Sv v) v) := fun v hv => by
    have hrem := (hSv_spec v hv).2.2.2
    have hvW := (Finset.mem_filter.mp hv).2
    have hsplit : vecWeight v = (∑ i ∈ Sv v, v i) + ∑ i ∈ Finset.univ \ Sv v, v i := by
      dsimp only [vecWeight]; symm; rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ (Sv v))
    rw [vecWeight_restrictS]; omega
  -- Define corrector `ζ` (eq. 4.17) and `lamTilde := Λ - ζ`:
  let term (v : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
    Λ v * coordLift (Sv v) v (rsCorrectorNat (restrictS (Sv v) v) d) x
  let ζ (x : Fin n → ℕ) : ℝ := ∑ v ∈ H, term v x
  let lamTilde (x : Fin n → ℕ) : ℝ := Λ x - ζ x
  -- Step 1: Orthogonality `orth(Λ - lamTilde) = orth(ζ) ≥ d + 1`:
  have hζ_orth : HasOrthGe (d + 1) ζ := by
    refine hasOrthGe_finsetSum H (d + 1) term fun v hv => ?_
    obtain ⟨_, _, _, horth⟩ := rsCorrectorNat_spec (restrictS (Sv v) v) d (hSv_wt v hv)
    exact ⟨boxSet r', hasOrthGeOn_smul (Λ v)
      (hasOrthGeOn_coordLift r' (Sv v) v (Finset.mem_filter.mp hv).1 _ horth)⟩
  -- Support of `term v` lies in `boxSet r'` and splits into `x = v` plus `‖x|_{S(v)}‖₁ ≤ d`:
  have hterm_supp : ∀ v ∈ H, ∀ x, term v x ≠ 0 → x ∈ boxSet r' := fun v hv x hx => by
    have hlift_ne : coordLift (Sv v) v (rsCorrectorNat (restrictS (Sv v) v) d) x ≠ 0 :=
      right_ne_zero_of_mul hx
    dsimp only [coordLift] at hlift_ne
    split_ifs at hlift_ne with hSc
    · obtain ⟨hsupp, _, _, _⟩ := rsCorrectorNat_spec (restrictS (Sv v) v) d (hSv_wt v hv)
      have hvB := (Finset.mem_filter.mp hv).1
      refine (mem_boxSet _ _).mpr fun i => ?_
      by_cases hi : i ∈ Sv v
      · rcases hsupp _ hlift_ne with heq | ⟨hle, _⟩
        · have hk := congrFun heq ((Sv v).equivFin ⟨i, hi⟩)
          dsimp only [restrictS] at hk; simp only [Equiv.symm_apply_apply] at hk
          rw [hk]; exact (mem_boxSet _ _).mp hvB i
        · have hk := hle ((Sv v).equivFin ⟨i, hi⟩)
          dsimp only [restrictS] at hk; simp only [Equiv.symm_apply_apply] at hk
          exact hk.trans ((mem_boxSet _ _).mp hvB i)
      · rw [hSc i hi]; exact (mem_boxSet _ _).mp hvB i
    · exact absurd rfl hlift_ne
  -- Step 2: Heavy inputs `vecWeight x ≥ 2θ` satisfy `ζ x = Λ x`:
  have hζ_heavy : ∀ x, 2 * θ ≤ vecWeight x → ζ x = Λ x := fun x hxW => by
    have hterm_eq : ∀ v ∈ H, term v x = if x = v then Λ v else 0 := fun v hv => by
      dsimp only [term, coordLift]
      by_cases hxv : x = v
      · subst hxv
        have hSc : ∀ i, i ∉ Sv x → x i = x i := fun _ _ => rfl
        rw [ite_t hSc, ite_t rfl, (rsCorrectorNat_spec (restrictS (Sv x) x) d (hSv_wt x hv)).2.1, mul_one]
      · rw [ite_f hxv]
        by_cases hSc : ∀ i, i ∉ Sv v → x i = v i
        · rw [ite_t hSc]
          have hneS : restrictS (Sv v) x ≠ restrictS (Sv v) v := fun heq => hxv (funext fun i => by
            by_cases hi : i ∈ Sv v
            · have hk := congrFun heq ((Sv v).equivFin ⟨i, hi⟩)
              dsimp only [restrictS] at hk; simpa using hk
            · exact hSc i hi)
          have hrem_x : ∑ i ∈ Finset.univ \ Sv v, x i < θ := by
            have heq_rem : ∑ i ∈ Finset.univ \ Sv v, x i = ∑ i ∈ Finset.univ \ Sv v, v i :=
              Finset.sum_congr rfl fun i hi => hSc i (Finset.mem_sdiff.mp hi).2
            rw [heq_rem]; exact (hSv_spec v hv).2.2.2
          have hwt_xS : d < vecWeight (restrictS (Sv v) x) := by
            have hsplit : vecWeight x = (∑ i ∈ Sv v, x i) + ∑ i ∈ Finset.univ \ Sv v, x i := by
              dsimp only [vecWeight]; symm; rw [add_comm]
              exact Finset.sum_sdiff (Finset.subset_univ (Sv v))
            rw [vecWeight_restrictS]; omega
          have h0 : rsCorrectorNat (restrictS (Sv v) v) d (restrictS (Sv v) x) = 0 := by_contra fun h => by
            rcases (rsCorrectorNat_spec (restrictS (Sv v) v) d (hSv_wt v hv)).1 _ h with he | ⟨_, hle⟩
            · exact hneS he
            · omega
          rw [h0, mul_zero]
        · rw [ite_f hSc, mul_zero]
    dsimp only [ζ]
    rw [Finset.sum_congr rfl hterm_eq]
    by_cases hxB : x ∈ boxSet r'
    · have hxH : x ∈ H := Finset.mem_filter.mpr ⟨hxB, hxW⟩
      rw [Finset.sum_ite_eq H x Λ, ite_t hxH]
    · have hxNH : x ∉ H := fun h => hxB (Finset.mem_filter.mp h).1
      rw [Finset.sum_ite_eq H x Λ, ite_f hxNH]
      exact (by_contra fun hne => hxB ((hΛ_pos_iff x).mp hne)).symm
  -- Step 3: Light inputs `vecWeight x < 2θ`:
  have hζ_light : ∀ x, vecWeight x < 2 * θ →
      |ζ x| ≤ (8 * (n : ℝ) * (r : ℝ) / c) ^ d *
        (2 : ℝ) ^ (-((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) -
          α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) * Λ x := fun x hxW => by
    by_cases hxB : x ∈ boxSet r'
    · -- Bound each `|term v x|` for `v ∈ H`: since `x ∉ H`, `x ≠ v`, so `‖x|_{S(v)}‖₁ ≤ d`.
      have hterm_abs : ∀ v ∈ H,
          |term v x| ≤ 2 * ((n : ℝ) * (r : ℝ)) ^ d *
            (if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0) := fun v hv => by
        dsimp only [term, coordLift]
        by_cases hSc : ∀ i, i ∉ Sv v → x i = v i
        · rw [ite_t hSc, abs_mul, abs_of_nonneg (hΛ_nn v)]
          by_cases hxS_le : (∑ i ∈ Sv v, x i) ≤ d
          · rw [ite_t ⟨hxS_le, hSc⟩]
            have hnr : (vecWeight (restrictS (Sv v) v) : ℝ) ≤ (n : ℝ) * (r : ℝ) := by
              have hnat : vecWeight (restrictS (Sv v) v) ≤ n * r := by
                rw [vecWeight_restrictS]
                calc ∑ i ∈ Sv v, v i ≤ ∑ _i ∈ Sv v, r := Finset.sum_le_sum fun i _ =>
                      ((mem_boxSet _ _).mp (Finset.mem_filter.mp hv).1 i).trans (hr'_le i)
                  _ = (Sv v).card * r := by simp
                  _ ≤ n * r := Nat.mul_le_mul_right r (by simpa using Finset.card_le_univ (Sv v))
              exact_mod_cast hnat
            have habs := (rsCorrectorNat_abs_le (restrictS (Sv v) v) d (hSv_wt v hv) hd1
              (restrictS (Sv v) x)).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hnr d) (by norm_num))
            calc Λ v * |rsCorrectorNat (restrictS (Sv v) v) d (restrictS (Sv v) x)|
                ≤ Λ v * (2 * ((n : ℝ) * (r : ℝ)) ^ d) := mul_le_mul_of_nonneg_left habs (hΛ_nn v)
              _ = 2 * ((n : ℝ) * (r : ℝ)) ^ d * Λ v := by ring
          · rw [ite_f fun h => hxS_le h.1, mul_zero]
            have h0 : rsCorrectorNat (restrictS (Sv v) v) d (restrictS (Sv v) x) = 0 := by_contra fun h => by
              rcases (rsCorrectorNat_spec (restrictS (Sv v) v) d (hSv_wt v hv)).1 _ h with heq | ⟨_, hle⟩
              · have hxv : x = v := funext fun i => by
                  by_cases hi : i ∈ Sv v
                  · have hk := congrFun heq ((Sv v).equivFin ⟨i, hi⟩)
                    dsimp only [restrictS] at hk; simpa using hk
                  · exact hSc i hi
                have hvW := (Finset.mem_filter.mp hv).2
                rw [hxv] at hxW; omega
              · rw [vecWeight_restrictS] at hle; exact hxS_le hle
            rw [h0, abs_zero, mul_zero]
        · rw [ite_f hSc, ite_f fun h => hSc h.2, mul_zero, abs_zero, mul_zero]
      -- Group by `S = Sv v` over subsets `S ⊆ Fin n` of size `|S| ≥ ⌈θ / r⌉`:
      let Lcard : ℕ := Nat.ceil ((θ : ℝ) / (r : ℝ))
      have hLcard_pos : 1 ≤ Lcard := Nat.ceil_pos.mpr (div_pos hθr_pos hr_pos)
      let SubSets : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin n)).powerset.filter fun S => Lcard ≤ S.card
      have hperS : ∀ S ∈ SubSets,
          (∑ v ∈ H.filter (fun v => Sv v = S),
            if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0) ≤
          ((Real.exp 1) ^ 2 / c) ^ d * (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) *
            (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card * Λ x :=
        fun S hS => multiNeighborhoodMassShift_perS hn hc hc1 hα hθd hθ_pos lam r' hr'_nn hr'_bd
          H Sv (fun v hv => Finset.mem_filter.mp hv)
          (fun v hv => ⟨(hSv_spec v hv).2.2.1, (hSv_spec v hv).2.2.2⟩) x hxB S
          (hLcard_pos.trans (Finset.mem_filter.mp hS).2)
      -- Sum `hperS` over `S ∈ SubSets`, grouping by `s = S.card ∈ Finset.Icc Lcard n`:
      have hSv_mem : ∀ v ∈ H, Sv v ∈ SubSets := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Nat.ceil_le.mpr (hSv_spec v hv).2.1⟩
      have hsum_group : (∑ v ∈ H, if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0) =
          ∑ S ∈ SubSets, ∑ v ∈ H.filter (fun v => Sv v = S),
            if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0 :=
        (Finset.sum_fiberwise_of_maps_to hSv_mem _).symm
      have hSub_bound : (∑ S ∈ SubSets,
          (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card) ≤
          2 * (1 / 2 : ℝ) ^ Lcard := by
        have hmaps : ∀ S ∈ SubSets, S.card ∈ Finset.Icc Lcard n := fun S hS =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, by simpa using Finset.card_le_univ S⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hbyS : ∀ s ∈ Finset.Icc Lcard n,
            (∑ S ∈ SubSets.filter (fun S => S.card = s),
              (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card) ≤ (1 / 2 : ℝ) ^ s := fun s hs => by
          have hs1 : 1 ≤ s := hLcard_pos.trans (Finset.mem_Icc.mp hs).1
          have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
          have hfilt_eq : SubSets.filter (fun S => S.card = s) =
              Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
            ext S
            simp only [SubSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
              Finset.mem_powersetCard]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_Icc.mp hs).1, h⟩⟩
          rw [hfilt_eq]
          have hcon : (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
              (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card) =
              (n.choose s : ℝ) * (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ s := by
            have h1 : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
                (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card =
                  (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ s := fun S hS => by
              rw [(Finset.mem_powersetCard.mp hS).2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hcon]
          have hch := choose_le_exp_div_pow n hs1
          have hbase : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
              (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ≤ 1 / 2 := by
            have hsimp : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
                (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) =
                (2 * Real.exp 1 * (n : ℝ) * (1 + Real.log n) / c ^ 2) / (θ : ℝ) := by
              field_simp [hs_pos.ne', hc.ne', hθr_pos.ne']
            rw [hsimp, div_le_iff₀ hθr_pos]
            have h2x : 2 * (2 * Real.exp 1 * (n : ℝ) * (1 + Real.log n) / c ^ 2) =
                4 * Real.exp 1 * (n : ℝ) * (1 + Real.log n) / c ^ 2 := by ring
            linarith [hθc, h2x]
          calc (n.choose s : ℝ) * (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ s
              ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
                  (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ s :=
                mul_le_mul_of_nonneg_right hch (by positivity)
            _ = ((Real.exp 1 * (n : ℝ) / (s : ℝ)) *
                  (2 * (s : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ)))) ^ s := (mul_pow _ _ _).symm
            _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase s
        exact (Finset.sum_le_sum hbyS).trans (geom_half_tail_le Lcard n)
      have he2_lt8 : (Real.exp 1) ^ 2 ≤ 8 := by
        have hlt := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hpow_combine : 4 * (((n : ℝ) * (r : ℝ)) ^ d * ((Real.exp 1) ^ 2 / c) ^ d) *
          ((2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ Lcard) ≤
          (8 * (n : ℝ) * (r : ℝ) / c) ^ d *
            (2 : ℝ) ^ (-((Lcard : ℕ) : ℝ) - α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) := by
        have hd_le : ((n : ℝ) * (r : ℝ)) ^ d * ((Real.exp 1) ^ 2 / c) ^ d ≤
            (8 * (n : ℝ) * (r : ℝ) / c) ^ d := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ d
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (r : ℝ) by positivity]) hc.le
        have h2_eq : 4 * ((2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ Lcard) =
            (2 : ℝ) ^ (-((Lcard : ℕ) : ℝ) - α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) := by
          have hhalf : (1 / 2 : ℝ) ^ Lcard = (2 : ℝ) ^ (-((Lcard : ℕ) : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [hhalf, h4, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        calc 4 * (((n : ℝ) * (r : ℝ)) ^ d * ((Real.exp 1) ^ 2 / c) ^ d) *
              ((2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ Lcard)
            = (((n : ℝ) * (r : ℝ)) ^ d * ((Real.exp 1) ^ 2 / c) ^ d) *
                (4 * ((2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ Lcard)) := by ring
          _ ≤ (8 * (n : ℝ) * (r : ℝ) / c) ^ d *
                (2 : ℝ) ^ (-((Lcard : ℕ) : ℝ) - α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) := by
              rw [h2_eq]; exact mul_le_mul_of_nonneg_right hd_le (by positivity)
      calc |ζ x| ≤ ∑ v ∈ H, |term v x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ H, 2 * ((n : ℝ) * (r : ℝ)) ^ d *
              (if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0) :=
            Finset.sum_le_sum hterm_abs
        _ = 2 * ((n : ℝ) * (r : ℝ)) ^ d *
              ∑ S ∈ SubSets, ∑ v ∈ H.filter (fun v => Sv v = S),
                if (∑ i ∈ Sv v, x i) ≤ d ∧ (∀ i, i ∉ Sv v → x i = v i) then Λ v else 0 := by
            rw [← Finset.mul_sum, hsum_group]
        _ ≤ 2 * ((n : ℝ) * (r : ℝ)) ^ d *
              ∑ S ∈ SubSets, ((Real.exp 1) ^ 2 / c) ^ d * (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) *
                (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card * Λ x :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hperS) (by positivity)
        _ = 2 * ((n : ℝ) * (r : ℝ)) ^ d *
              (((Real.exp 1) ^ 2 / c) ^ d * (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) *
                (∑ S ∈ SubSets, (2 * (S.card : ℝ) * (1 + Real.log n) / (c ^ 2 * (θ : ℝ))) ^ S.card) * Λ x) := by
            congr 1; rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ 2 * ((n : ℝ) * (r : ℝ)) ^ d *
              (((Real.exp 1) ^ 2 / c) ^ d * (2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) *
                (2 * (1 / 2 : ℝ) ^ Lcard) * Λ x) := by
            gcongr; exact hΛ_nn x
        _ = (4 * (((n : ℝ) * (r : ℝ)) ^ d * ((Real.exp 1) ^ 2 / c) ^ d) *
              ((2 : ℝ) ^ (-(α * (((θ + 1) / 2 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ Lcard)) * Λ x := by ring
        _ ≤ (8 * (n : ℝ) * (r : ℝ) / c) ^ d *
              (2 : ℝ) ^ (-((Lcard : ℕ) : ℝ) - α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) * Λ x :=
            mul_le_mul_of_nonneg_right hpow_combine (hΛ_nn x)
    · -- `x ∉ boxSet r'`: `Λ x = 0` and every `term v x = 0` by `hterm_supp`!
      have h0 : ζ x = 0 := Finset.sum_eq_zero fun v hv => by_contra fun h => hxB (hterm_supp v hv x h)
      rw [h0, abs_zero]
      have hΛ0 : Λ x = 0 := by_contra fun h => hxB ((hΛ_pos_iff x).mp h)
      rw [hΛ0, mul_zero]
  refine ⟨lamTilde, fun x hx => ?_, ?_, fun x hxW => ?_⟩
  · by_cases hxW : vecWeight x < 2 * θ
    · refine ⟨?_, hxW⟩
      by_contra hΛ0
      change Λ x = 0 at hΛ0
      have hζ0 : ζ x = 0 := by
        have hlt := hζ_light x hxW
        rw [hΛ0, mul_zero] at hlt
        exact abs_nonpos_iff.mp hlt
      exact hx (by dsimp only [lamTilde]; rw [hΛ0, hζ0, sub_zero])
    · exfalso
      have hge : 2 * θ ≤ vecWeight x := Nat.le_of_not_lt hxW
      exact hx (by dsimp only [lamTilde]; rw [hζ_heavy x hge, sub_self])
  · convert hζ_orth using 1
    funext x; dsimp only [lamTilde]; ring
  · convert hζ_light x hxW using 1
    congr 1; dsimp only [lamTilde]; ring

/-- **Corollary 4.2 of Sherstov–Wu:** for any `Λ ∈ conv(B(r, c, α, Δ)^{⊗ n})` and parameters
`d, θ ≥ 1` satisfying (4.28)–(4.30), there exists a probability distribution `lamTilde` on
`boxSet (fun _ => r + Δ)` supported on `(supp Λ)|_{< 2θ + n Δ}` with `HasOrthGe (d + 1) (Λ - lamTilde)`. -/
theorem multiNeighborhoodMassShift_conv {n r Δ d θ : ℕ} {c α : ℝ} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hc : 0 < c) (hα : 0 ≤ α) (hθd : 2 * d ≤ θ)
    (hθc : 4 * Real.exp 1 * (n : ℝ) * (1 + Real.log n) / c ^ 2 ≤ (θ : ℝ))
    (hθp : 4 * (8 * (n : ℝ) * (r : ℝ) / c) ^ d ≤
      (2 : ℝ) ^ (((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) + α * (((θ + 1) / 2 : ℕ) : ℝ)))
    {Λ : (Fin n → ℕ) → ℝ} (hΛ : InConvProd (InBRCADelta r c α Δ) n Λ) :
    ∃ lamTilde : (Fin n → ℕ) → ℝ,
      IsProbOn (boxSet (fun _ : Fin n => r + Δ)) lamTilde ∧
      (∀ x, lamTilde x ≠ 0 → Λ x ≠ 0 ∧ vecWeight x < 2 * θ + n * Δ) ∧
      HasOrthGe (d + 1) (fun x => Λ x - lamTilde x) := by
  classical
  -- First handle a single shifted product distribution `Λ₀ ∈ B(r, c, α, Δ)^{⊗ n}`:
  have hsingle : ∀ lam : Fin n → ℕ → ℝ, (∀ i, InBRCADelta r c α Δ (lam i)) →
      ∃ lt : (Fin n → ℕ) → ℝ,
        IsProbOn (boxSet (fun _ : Fin n => r + Δ)) lt ∧
        (∀ x, lt x ≠ 0 → vecTensorFun lam x ≠ 0 ∧ vecWeight x < 2 * θ + n * Δ) ∧
        HasOrthGe (d + 1) (fun x => vecTensorFun lam x - lt x) := fun lam hlam => by
    choose lam' a hlam' ha_le hlam_eq using hlam
    obtain ⟨lt', hlt'_supp, hlt'_orth, hlt'_err⟩ :=
      multiNeighborhoodMassShift hn hd1 hc hα hθd hθc lam' hlam'
    have hcoeff_le1 : (8 * (n : ℝ) * (r : ℝ) / c) ^ d *
        (2 : ℝ) ^ (-((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) -
          α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) ≤ 1 := by
      have hrew : (2 : ℝ) ^ (-((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) -
          α * (((θ + 1) / 2 : ℕ) : ℝ) + 2) =
          4 / (2 : ℝ) ^ (((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) +
            α * (((θ + 1) / 2 : ℕ) : ℝ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub (by norm_num)]
        congr 1; ring
      rw [hrew, mul_div_assoc', div_le_one (by positivity)]; linarith
    have hΛ'_prob : IsProbOn (boxSet (fun _ : Fin n => r)) (vecTensorFun lam') := by
      choose r' hr'_le hr'_supp hr'_nn hr'_sum _ using hlam'
      refine ⟨fun x hx => ?_, fun x => Finset.prod_nonneg fun i _ => hr'_nn i (x i), ?_⟩
      · have hnot : ¬ ∀ i, x i ≤ r := fun h => hx ((mem_boxSet _ _).mpr h)
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hr'_supp i (x i) (lt_of_le_of_lt (hr'_le i) hi))
      · dsimp only [vecTensorFun, boxSet]
        rw [piFinset_dep_prod_sum]
        refine Finset.prod_eq_one fun i _ => ?_
        have hsub : Finset.range (r' i + 1) ⊆ Finset.Icc 0 r := fun t ht =>
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans (hr'_le i)⟩
        rw [← Finset.sum_subset hsub fun t _ hnt => hr'_supp i t (by
          have := Finset.mem_range.not.mp hnt; omega)]
        exact hr'_sum i
    have hlt'_nn : ∀ x, 0 ≤ lt' x := fun x => by
      by_cases hlt0 : lt' x = 0
      · rw [hlt0]
      · have hxW := (hlt'_supp x hlt0).2
        have herr := hlt'_err x hxW
        have hΛ'nn := hΛ'_prob.2.1 x
        have h1 := herr.trans (mul_le_of_le_one_left hΛ'nn hcoeff_le1)
        linarith [(abs_le.mp h1).2]
    have hlt'_suppR : ∀ x, x ∉ boxSet (fun _ : Fin n => r) → lt' x = 0 := fun x hx => by
      by_contra hne; exact (hlt'_supp x hne).1 (hΛ'_prob.1 x hx)
    have hlt'_orthR : HasOrthGeOn (boxSet (fun _ : Fin n => r)) 1 (fun x => vecTensorFun lam' x - lt' x) := by
      obtain ⟨T, hT⟩ := hasOrthGe_mono (by omega : 1 ≤ d + 1) hlt'_orth
      have hsuppR : ∀ x, vecTensorFun lam' x - lt' x ≠ 0 → x ∈ boxSet (fun _ : Fin n => r) := fun x hx => by
        by_contra hnot; exact hx (by rw [hΛ'_prob.1 x hnot, hlt'_suppR x hnot, sub_zero])
      refine ⟨hsuppR, fun P hP => ?_⟩
      rw [← innerPolyOn_subset (Finset.subset_union_left (s₁ := boxSet _) (s₂ := T)) hsuppR P,
        innerPolyOn_subset (Finset.subset_union_right (s₁ := boxSet _) (s₂ := T)) hT.1 P]
      exact hT.2 P hP
    have hlt'_prob : IsProbOn (boxSet (fun _ : Fin n => r)) lt' :=
      isProbOn_of_orth_sub hΛ'_prob hlt'_suppR hlt'_nn hlt'_orthR
    let lt (x : Fin n → ℕ) : ℝ := if ∀ i, a i ≤ x i then lt' (fun i => x i - a i) else 0
    have hlam_shift : ∀ x, vecTensorFun lam x =
        if ∀ i, a i ≤ x i then vecTensorFun lam' (fun i => x i - a i) else 0 := fun x => by
      dsimp only [vecTensorFun]
      by_cases ha : ∀ i, a i ≤ x i
      · rw [ite_t ha]; exact Finset.prod_congr rfl fun i _ => by rw [hlam_eq i (x i), ite_t (ha i)]
      · rw [ite_f ha]; push Not at ha; obtain ⟨i, hi⟩ := ha
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hlam_eq i (x i), ite_f (not_le.mpr hi)])
    refine ⟨lt, ?_, fun x hx => ?_, ?_⟩
    · refine ⟨fun x hx => ?_, fun x => by dsimp only [lt]; split_ifs; exact hlt'_prob.2.1 _; exact le_rfl, ?_⟩
      · dsimp only [lt]; split_ifs with ha
        · refine hlt'_prob.1 _ fun hmem => hx ((mem_boxSet _ _).mpr fun i => ?_)
          have h1 := (mem_boxSet _ _).mp hmem i; have h2 := ha_le i; have h3 := ha i; omega
        · rfl
      · let shiftEmb : (Fin n → ℕ) ↪ (Fin n → ℕ) :=
          ⟨fun y i => y i + a i, fun y₁ y₂ h => funext fun i => by
            have := congrFun h i; dsimp only at this; omega⟩
        have hsub : (boxSet (fun _ : Fin n => r)).map shiftEmb ⊆ boxSet (fun _ : Fin n => r + Δ) := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          refine (mem_boxSet _ _).mpr fun i => ?_
          have h1 := (mem_boxSet _ _).mp hy i; have h2 := ha_le i
          change y i + a i ≤ r + Δ; omega
        rw [← Finset.sum_subset hsub fun x _ hnt => ?_, Finset.sum_map]
        · have hcon : ∀ y ∈ boxSet (fun _ : Fin n => r), lt (shiftEmb y) = lt' y := fun y _ => by
            change (if ∀ i, a i ≤ y i + a i then lt' (fun i => y i + a i - a i) else 0) = lt' y
            have ha : ∀ i, a i ≤ y i + a i := fun i => Nat.le_add_left _ _
            rw [ite_t ha]; congr 1; funext i; exact Nat.add_sub_cancel _ _
          rw [Finset.sum_congr rfl hcon, hlt'_prob.2.2]
        · dsimp only [lt]; split_ifs with ha
          · refine hlt'_prob.1 _ fun hmem => hnt (Finset.mem_map.mpr ⟨fun i => x i - a i, hmem,
              funext fun i => by change x i - a i + a i = x i; have := ha i; omega⟩)
          · rfl
    · dsimp only [lt] at hx; split_ifs at hx with ha
      · obtain ⟨hΛ'ne, hwt'⟩ := hlt'_supp _ hx
        refine ⟨by rw [hlam_shift x, ite_t ha]; exact hΛ'ne, ?_⟩
        have hwt_eq : vecWeight x = vecWeight (fun i => x i - a i) + ∑ i : Fin n, a i := by
          dsimp only [vecWeight]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by have := ha i; omega
        have ha_sum : ∑ i : Fin n, a i ≤ n * Δ :=
          (Finset.sum_le_sum fun i _ => ha_le i).trans (by simp)
        omega
      · exact absurd rfl hx
    · have hsub_eq : (fun x => vecTensorFun lam x - lt x) =
          fun x => if ∀ i, a i ≤ x i then
            (vecTensorFun lam' (fun i => x i - a i) - lt' (fun i => x i - a i)) else 0 := by
        funext x; rw [hlam_shift x]; dsimp only [lt]; split_ifs <;> ring
      rw [hsub_eq]
      exact hasOrthGe_shift a hlt'_orth
  -- Extend to convex combinations `Λ = ∑ j, w j * vecTensorFun (comp j)`:
  obtain ⟨k, w, comp, hw_nn, hw_sum, hcomp, hΛ_eq⟩ := hΛ
  choose lt hlt_prob hlt_supp hlt_orth using fun j : Fin k => hsingle (comp j) (hcomp j)
  let lamTilde (x : Fin n → ℕ) : ℝ := ∑ j : Fin k, w j * lt j x
  refine ⟨lamTilde, ?_, fun x hx => ?_, ?_⟩
  · refine ⟨fun x hx => Finset.sum_eq_zero fun j _ => by rw [(hlt_prob j).1 x hx, mul_zero],
      fun x => Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) ((hlt_prob j).2.1 x), ?_⟩
    dsimp only [lamTilde]; rw [Finset.sum_comm]
    calc ∑ j : Fin k, ∑ x ∈ boxSet (fun _ : Fin n => r + Δ), w j * lt j x
        = ∑ j : Fin k, w j * ∑ x ∈ boxSet (fun _ : Fin n => r + Δ), lt j x :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin k, w j * 1 := Finset.sum_congr rfl fun j _ => by rw [(hlt_prob j).2.2]
      _ = 1 := by simp [hw_sum]
  · have hex : ∃ j : Fin k, w j * lt j x ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (Finset.sum_eq_zero fun j _ => h0 j)
    obtain ⟨j0, hj0⟩ := hex
    have hw0_pos : 0 < w j0 := lt_of_le_of_ne (hw_nn j0) (Ne.symm (left_ne_zero_of_mul hj0))
    obtain ⟨hcomp_ne, hwt_lt⟩ := hlt_supp j0 x (right_ne_zero_of_mul hj0)
    have hcomp_pos : 0 < vecTensorFun (comp j0) x := by
      have hnn : 0 ≤ vecTensorFun (comp j0) x := Finset.prod_nonneg fun i _ => by
        obtain ⟨lam', a, ⟨_, _, _, hnn', _, _⟩, _, hle⟩ := hcomp j0 i
        rw [hle (x i)]; split_ifs; exact hnn' _; exact le_rfl
      exact lt_of_le_of_ne hnn (Ne.symm hcomp_ne)
    refine ⟨ne_of_gt ?_, hwt_lt⟩
    rw [hΛ_eq x]
    exact lt_of_lt_of_le (mul_pos hw0_pos hcomp_pos)
      (Finset.single_le_sum (f := fun j => w j * vecTensorFun (comp j) x)
        (fun j _ => mul_nonneg (hw_nn j) (Finset.prod_nonneg fun i _ => by
          obtain ⟨lam', a, ⟨_, _, _, hnn', _, _⟩, _, hle⟩ := hcomp j i
          rw [hle (x i)]; split_ifs; exact hnn' _; exact le_rfl))
        (Finset.mem_univ j0))
  · have hdiff_eq : (fun x => Λ x - lamTilde x) =
        fun x => ∑ j : Fin k, w j * (vecTensorFun (comp j) x - lt j x) := by
      funext x; rw [hΛ_eq x]; dsimp only [lamTilde]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_eq]
    refine hasOrthGe_finsetSum Finset.univ (d + 1)
      (fun j x => w j * (vecTensorFun (comp j) x - lt j x)) fun j _ => ?_
    obtain ⟨S, hS⟩ := hlt_orth j
    exact ⟨S, hasOrthGeOn_smul (w j) hS⟩

/-! ## Section 4: Bounded Dual Polynomial for `MP*_{m,r}` (Lemma 4.3 & Theorem 4.4) -/

/-- The tightly bounded distribution family `B*(r, c, α)` (§4.2): supported on `{0, ..., r'}`
for some `r' ≤ r`, with `c / ((t+1)^2 2^{α t}) ≤ λ(t) ≤ 1 / (c (t+1)^2 2^{α t})` on `{0..r'}`. -/
def InBStarRCA (r : ℕ) (c α : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ r' : ℕ, r' ≤ r ∧
    (∀ t : ℕ, r' < t → lam t = 0) ∧
    (∀ t : ℕ, 0 ≤ lam t) ∧
    (∑ t ∈ Finset.range (r' + 1), lam t) = 1 ∧
    ∀ t : ℕ, t ≤ r' →
      c / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ))) ≤ lam t ∧
      lam t ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (α * (t : ℝ)))

/-- The translated tightly bounded family `B*(r, c, α, Δ)`: translates `lam(t) = lam'(t - a)` of
`lam' ∈ B*(r, c, α)` by an integer shift `a ≤ Δ`. -/
def InBStarRCADelta (r : ℕ) (c α : ℝ) (Δ : ℕ) (lam : ℕ → ℝ) : Prop :=
  ∃ (lam' : ℕ → ℝ) (a : ℕ), InBStarRCA r c α lam' ∧ a ≤ Δ ∧
    ∀ t : ℕ, lam t = if a ≤ t then lam' (t - a) else 0

/-- Inclusion `B*(r, c, α) ⊆ B(r, c, α)` (eq. 4.36). -/
theorem inBStarRCA_subset_inBRCA {r : ℕ} {c α : ℝ} (hc : 0 < c) {lam : ℕ → ℝ}
    (h : InBStarRCA r c α lam) : InBRCA r c α lam := by
  obtain ⟨r', hr', hsupp, hnn, hsum, hbd⟩ := h
  have hc1 : c ≤ 1 := by
    have h0 := hbd 0 (Nat.zero_le r')
    simp only [Nat.cast_zero, zero_add, one_pow, mul_zero, Real.rpow_zero, mul_one, div_one] at h0
    have hsq : c ^ 2 ≤ 1 := by have := (le_div_iff₀ hc).mp (h0.1.trans h0.2); nlinarith
    nlinarith
  refine ⟨r', hr', hsupp, hnn, hsum, fun t ht => ⟨?_, (hbd t ht).2⟩⟩
  have hpow : c ^ (t + 1) ≤ c := by
    rw [pow_succ]; exact mul_le_of_le_one_left hc.le (pow_le_one₀ hc.le hc1)
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans (hbd t ht).1

/-- Translated inclusion `B*(r, c, α, Δ) ⊆ B(r, c, α, Δ)`. -/
theorem inBStarRCADelta_subset_inBRCADelta {r Δ : ℕ} {c α : ℝ} (hc : 0 < c) {lam : ℕ → ℝ}
    (h : InBStarRCADelta r c α Δ lam) : InBRCADelta r c α Δ lam := by
  obtain ⟨lam', a, hlam', ha, heq⟩ := h
  exact ⟨lam', a, inBStarRCA_subset_inBRCA hc hlam', ha, heq⟩

private theorem lemma43_coeff_bounds {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ_nn : 0 ≤ δ) (hδ_lt : δ < ε / 2) :
    let a₁ : ℝ := 2 * (1 - ε * δ) / (1 - δ ^ 2)
    let b₁ : ℝ := 2 * (ε - δ) / (1 - δ ^ 2)
    let a₂ : ℝ := 2 * (ε - δ) / (ε * (1 - δ ^ 2))
    let b₂ : ℝ := 2 * (1 - ε * δ) / (ε * (1 - δ ^ 2))
    (ε ≤ a₁ ∧ a₁ ≤ 4 / ε) ∧ (ε ≤ b₁ ∧ b₁ ≤ 4 / ε) ∧
    (ε ≤ a₂ ∧ a₂ ≤ 4 / ε) ∧ (ε ≤ b₂ ∧ b₂ ≤ 4 / ε) := by
  have hδ_half : δ < 1 / 2 := by linarith
  have hden_gt : (3 : ℝ) / 4 < 1 - δ ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - δ ^ 2 := by linarith
  have hden_le : 1 - δ ^ 2 ≤ 1 := by nlinarith
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hεδ_le : ε * δ ≤ 1 / 2 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_div_iff₀ hden_pos hε0]; nlinarith
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_div_iff₀ hden_pos hε0]; nlinarith
  · rw [le_div_iff₀ (mul_pos hε0 hden_pos)]
    have h1 : ε * (ε * (1 - δ ^ 2)) ≤ ε := by nlinarith
    linarith
  · rw [div_le_div_iff₀ (mul_pos hε0 hden_pos) hε0]
    have h1 : 2 * (ε - δ) ≤ 4 * (1 - δ ^ 2) := by linarith
    nlinarith
  · rw [le_div_iff₀ (mul_pos hε0 hden_pos)]
    have h1 : ε * (ε * (1 - δ ^ 2)) ≤ 1 := by nlinarith
    linarith
  · rw [div_le_div_iff₀ (mul_pos hε0 hden_pos) hε0]
    have hεδ_nn : 0 ≤ ε * δ := mul_nonneg hε0.le hδ_nn
    have h1 : 2 * (1 - ε * δ) ≤ 4 * (1 - δ ^ 2) := by linarith
    nlinarith

private theorem lemma43_mkBStar {R r : ℕ} {ε c' c'' c₁ : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    (hε0 : 0 < ε) (hc'0 : 0 < c') (hc''0 : 0 < c'') (hc''1 : c'' < 1)
    (hc₁0 : 0 < c₁) (hc₁_le : c₁ ≤ c' * ε / 32)
    (ψ : ℕ → ℝ)
    (hψ_bd : ∀ t ≤ R,
      c' / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' * (t : ℝ) / Real.sqrt r)) ≤ |ψ t| ∧
      |ψ t| ≤ 1 / (c' * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' * (t : ℝ) / Real.sqrt r)))
    (f : ℕ → ℝ)
    (hf0 : ∀ t, ¬ (1 ≤ t ∧ t ≤ R) → f t = 0)
    (hfsum : (∑ t ∈ Finset.Icc 1 R, f t) = 1)
    (hfbd : ∀ t, 1 ≤ t → t ≤ R → ε * |ψ t| ≤ f t ∧ f t ≤ (4 / ε) * |ψ t|) :
    InBStarRCADelta R c₁ (c'' / Real.sqrt r) 1 f := by
  let f' (s : ℕ) : ℝ := f (s + 1)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt r := by linarith
  have hpow_step_le : (2 : ℝ) ^ (c'' / Real.sqrt r) ≤ 2 := by
    calc (2 : ℝ) ^ (c'' / Real.sqrt r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            ((div_le_one hsqrt_pos).mpr (hc''1.le.trans hsqrt1))
      _ = 2 := Real.rpow_one 2
  have hpow_step_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (c'' / Real.sqrt r) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨f', 1, ⟨R - 1, Nat.sub_le R 1, fun s hs => hf0 (s + 1) (by omega),
    fun s => by
      by_cases h : s + 1 ≤ R
      · exact le_trans (mul_nonneg hε0.le (abs_nonneg _)) (hfbd (s + 1) (by omega) h).1
      · rw [show f' s = 0 from hf0 (s + 1) (by omega)],
    ?_, fun s hs => ?_⟩, le_rfl, fun t => ?_⟩
  · have hbij : ∑ s ∈ Finset.range (R - 1 + 1), f' s = ∑ t ∈ Finset.Icc 1 R, f t :=
      Finset.sum_bij (fun s _ => s + 1)
        (fun s hs => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨t - 1, Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp ht with ⟨a, b⟩; omega),
          by rcases Finset.mem_Icc.mp ht with ⟨a, _⟩; omega⟩)
        fun _ _ => rfl
    rw [hbij, hfsum]
  · have ht1 : 1 ≤ s + 1 := by omega
    have htR : s + 1 ≤ R := by omega
    obtain ⟨hlb_f, hub_f⟩ := hfbd (s + 1) ht1 htR
    obtain ⟨hlb_ψ, hub_ψ⟩ := hψ_bd (s + 1) htR
    have hsq_le : (((s + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((s : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [show (0 : ℝ) ≤ s by positivity]
    have hsq_ge : ((s : ℝ) + 1) ^ 2 ≤ (((s + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [show (0 : ℝ) ≤ s by positivity]
    have hpow_eq : (2 : ℝ) ^ (c'' * ((s + 1 : ℕ) : ℝ) / Real.sqrt r) =
        (2 : ℝ) ^ (c'' / Real.sqrt r) * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)) := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)) := by positivity
    refine ⟨?_, ?_⟩
    · calc c₁ / (((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)))
          ≤ (c' * ε / 8) / (((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ))) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = ε * (c' / (4 * ((s : ℝ) + 1) ^ 2 * (2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ))))) := by
            field_simp; ring
        _ ≤ ε * (c' / ((((s + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' * ((s + 1 : ℕ) : ℝ) / Real.sqrt r))) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc'0.le (by positivity) ?_) hε0.le
            rw [hpow_eq]
            exact mul_le_mul hsq_le (mul_le_mul_of_nonneg_right hpow_step_le hpow_nn)
              (by positivity) (by positivity)
        _ ≤ ε * |ψ (s + 1)| := mul_le_mul_of_nonneg_left hlb_ψ hε0.le
        _ ≤ f' s := hlb_f
    · calc f' s ≤ (4 / ε) * |ψ (s + 1)| := hub_f
        _ ≤ (4 / ε) * (1 / (c' * (((s + 1 : ℕ) : ℝ) + 1) ^ 2 *
              (2 : ℝ) ^ (c'' * ((s + 1 : ℕ) : ℝ) / Real.sqrt r))) :=
            mul_le_mul_of_nonneg_left hub_ψ (by positivity)
        _ ≤ (4 / ε) * (1 / (c' * ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
              (by positivity)
            rw [hpow_eq, mul_assoc c', mul_assoc c']
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hsq_ge (le_mul_of_one_le_left hpow_nn hpow_step_ge) (by positivity) (by positivity))
              hc'0.le
        _ ≤ 1 / (c₁ * ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ))) := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            have hcoeff : 4 * c₁ ≤ ε * c' := by linarith
            calc 4 * (c₁ * ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)))
                = (4 * c₁) * (((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ))) := by ring
              _ ≤ (ε * c') * (((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcoeff (by positivity)
              _ = 1 * (ε * (c' * ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' / Real.sqrt r * (s : ℝ)))) := by ring
  · by_cases h1t : 1 ≤ t
    · rw [ite_t h1t]; dsimp only [f']; congr 1; omega
    · rw [ite_f h1t]; exact hf0 t (by omega)

/-- **Lemma 4.3 of Sherstov–Wu:** for every `ε ∈ (0, 1)`, there exist constants `c₁, c₂ ∈ (0, 1)`
such that for all integers `R ≥ r ≥ 1`, there are probability distributions `lam₀, lam₁, lam₂` on
`ℕ` with `supp lam₀ = {0}`, `supp lam₁ = supp lam₂ = {1, ..., R}`,
`lam_i ∈ B*(R, c₁, c₂ / √r, 1)` for `i = 0, 1, 2`, and
`orth((1 - ε) lam₀ + ε lam₂ - lam₁) ≥ D > c₁ √r`. -/
theorem lemma43_dual {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧
      ∀ R r : ℕ, 1 ≤ r → r ≤ R →
        ∃ lam₀ lam₁ lam₂ : ℕ → ℝ,
          (∀ t, lam₀ t = if t = 0 then 1 else 0) ∧
          (∀ t, lam₁ t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R) ∧
          (∀ t, lam₂ t ≠ 0 ↔ 1 ≤ t ∧ t ≤ R) ∧
          InBStarRCADelta R c₁ (c₂ / Real.sqrt r) 1 lam₀ ∧
          InBStarRCADelta R c₁ (c₂ / Real.sqrt r) 1 lam₁ ∧
          InBStarRCADelta R c₁ (c₂ / Real.sqrt r) 1 lam₂ ∧
          ∃ D : ℕ, c₁ * Real.sqrt r < (D : ℝ) ∧
            HasOrthGeOn (boxSet (fun _ : Fin 1 => R)) D
              (fun v : Fin 1 → ℕ => (1 - ε) * lam₀ (v 0) + ε * lam₂ (v 0) - lam₁ (v 0)) := by
  obtain ⟨c', c'', hc'0, hc'1, hc''0, hc''1, hOR⟩ :=
    sw19ORDual (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
  let c₁ : ℝ := min c' (c' * ε / 32)
  have hc₁0 : 0 < c₁ := lt_min hc'0 (by positivity)
  have hc₁1 : c₁ < 1 := lt_of_le_of_lt (min_le_left _ _) hc'1
  refine ⟨c₁, c'', hc₁0, hc₁1, hc''0, hc''1, fun R r hr hrR => ?_⟩
  obtain ⟨ψ, hψ_supp, hψ_l1, hψ0, hψ_sign, hψ_bd, ⟨D, hD_gt, hD_orth⟩⟩ := hOR R r hr hrR
  have hD_ge1 : 1 ≤ D := by
    by_contra h0; have : D = 0 := by omega
    rw [this, Nat.cast_zero] at hD_gt
    have : 0 < c' * Real.sqrt r := mul_pos hc'0 (Real.sqrt_pos.mpr (by exact_mod_cast hr))
    linarith
  have hψ_sum0 : (∑ t ∈ Finset.range (R + 1), ψ t) = 0 := by
    have h0 := poly1D_orth_of_fin1 hD_orth (1 : Polynomial ℝ) (by simp; exact hD_ge1)
    simpa using h0
  -- Split `∑ |ψ t|` into `t = 0`, odd `t ∈ {1..R}` (`ψ t < 0`), and even `t ∈ {1..R}` (`ψ t > 0`):
  let Sodd : Finset ℕ := (Finset.Icc 1 R).filter fun t => t % 2 = 1
  let Seven : Finset ℕ := (Finset.Icc 1 R).filter fun t => t % 2 = 0
  have hev_eq : (Finset.Icc 1 R).filter (fun t => ¬ t % 2 = 1) = Seven := by
    ext t; simp only [Seven, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hrange_split : ∀ f : ℕ → ℝ,
      (∑ t ∈ Finset.range (R + 1), f t) = f 0 + (∑ t ∈ Sodd, f t) + ∑ t ∈ Seven, f t := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ R))]
    have herase : (Finset.range (R + 1)).erase 0 = Finset.Icc 1 R := by
      ext t; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [herase, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun t => t % 2 = 1),
      hev_eq, add_assoc]
  have hodd_neg : ∀ t ∈ Sodd, ψ t < 0 := fun t ht => by
    have h := hψ_sign t (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    have hp : (-1 : ℝ) ^ t = -1 := by
      rw [neg_one_pow_eq_pow_mod_two, (Finset.mem_filter.mp ht).2]; norm_num
    rw [hp] at h; linarith
  have heven_pos : ∀ t ∈ Seven, 0 < ψ t := fun t ht => by
    have h := hψ_sign t (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    have hp : (-1 : ℝ) ^ t = 1 := by
      rw [neg_one_pow_eq_pow_mod_two, (Finset.mem_filter.mp ht).2]; norm_num
    rw [hp] at h; linarith
  have hψ0_pos : 0 < ψ 0 := by linarith
  have hsum_odd : (∑ t ∈ Sodd, |ψ t|) = 1 / 2 := by
    have h1 := hrange_split (fun t => |ψ t|)
    have h2 := hrange_split ψ
    rw [hψ_l1, abs_of_pos hψ0_pos] at h1
    rw [hψ_sum0] at h2
    have ho : ∑ t ∈ Sodd, |ψ t| = -(∑ t ∈ Sodd, ψ t) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t ht => abs_of_neg (hodd_neg t ht)
    have he : ∑ t ∈ Seven, |ψ t| = ∑ t ∈ Seven, ψ t :=
      Finset.sum_congr rfl fun t ht => abs_of_pos (heven_pos t ht)
    linarith
  let δ : ℝ := 1 - 2 * ψ 0
  have hsum_even : (∑ t ∈ Seven, |ψ t|) = δ / 2 := by
    have h1 := hrange_split (fun t => |ψ t|)
    rw [hψ_l1, abs_of_pos hψ0_pos, hsum_odd] at h1
    dsimp only [δ]; linarith
  have hδ_nn : 0 ≤ δ := by
    have : 0 ≤ ∑ t ∈ Seven, |ψ t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hδ_lt : δ < ε / 2 := by dsimp only [δ]; linarith
  have hδ_lt1 : δ < 1 := by linarith
  have hden_pos : 0 < 1 - δ ^ 2 := by nlinarith
  -- Direct division-by-`δ`-free formulas for `lam₀, lam₁, lam₂`:
  let a₁ : ℝ := 2 * (1 - ε * δ) / (1 - δ ^ 2)
  let b₁ : ℝ := 2 * (ε - δ) / (1 - δ ^ 2)
  let a₂ : ℝ := 2 * (ε - δ) / (ε * (1 - δ ^ 2))
  let b₂ : ℝ := 2 * (1 - ε * δ) / (ε * (1 - δ ^ 2))
  obtain ⟨ha₁_bd, hb₁_bd, ha₂_bd, hb₂_bd⟩ := lemma43_coeff_bounds hε0 hε1 hδ_nn hδ_lt
  let lam₀ (t : ℕ) : ℝ := if t = 0 then 1 else 0
  let lam₁ (t : ℕ) : ℝ :=
    if 1 ≤ t ∧ t ≤ R then (if t % 2 = 1 then a₁ else b₁) * |ψ t| else 0
  let lam₂ (t : ℕ) : ℝ :=
    if 1 ≤ t ∧ t ≤ R then (if t % 2 = 1 then a₂ else b₂) * |ψ t| else 0
  have hsum_lam₁ : (∑ t ∈ Finset.Icc 1 R, lam₁ t) = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun t => t % 2 = 1), hev_eq]
    have ho : ∑ t ∈ Sodd, lam₁ t = a₁ * (1 / 2) := by
      rw [← hsum_odd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by
        obtain ⟨hIcc, hodd⟩ := Finset.mem_filter.mp ht
        dsimp only [lam₁]; rw [ite_t (Finset.mem_Icc.mp hIcc), ite_t hodd]
    have he : ∑ t ∈ Seven, lam₁ t = b₁ * (δ / 2) := by
      rw [← hsum_even, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by
        obtain ⟨hIcc, heven⟩ := Finset.mem_filter.mp ht
        dsimp only [lam₁]; rw [ite_t (Finset.mem_Icc.mp hIcc), ite_f (by omega)]
    rw [ho, he]; dsimp only [a₁, b₁]; field_simp [hden_pos.ne']; ring
  have hsum_lam₂ : (∑ t ∈ Finset.Icc 1 R, lam₂ t) = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun t => t % 2 = 1), hev_eq]
    have ho : ∑ t ∈ Sodd, lam₂ t = a₂ * (1 / 2) := by
      rw [← hsum_odd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by
        obtain ⟨hIcc, hodd⟩ := Finset.mem_filter.mp ht
        dsimp only [lam₂]; rw [ite_t (Finset.mem_Icc.mp hIcc), ite_t hodd]
    have he : ∑ t ∈ Seven, lam₂ t = b₂ * (δ / 2) := by
      rw [← hsum_even, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht => by
        obtain ⟨hIcc, heven⟩ := Finset.mem_filter.mp ht
        dsimp only [lam₂]; rw [ite_t (Finset.mem_Icc.mp hIcc), ite_f (by omega)]
    rw [ho, he]; dsimp only [a₂, b₂]; field_simp [hε0.ne', hden_pos.ne']; ring
  have hmkBStar := lemma43_mkBStar hr hrR hε0 hc'0 hc''0 hc''1 hc₁0 (min_le_right _ _) ψ hψ_bd
  -- Check exact linear combination `(1 - ε) lam₀ + ε lam₂ - lam₁ = (2 (1 - ε) / (1 - δ)) ψ`:
  have hlin_comb : ∀ t : ℕ,
      (1 - ε) * lam₀ t + ε * lam₂ t - lam₁ t = (2 * (1 - ε) / (1 - δ)) * ψ t := fun t => by
    by_cases ht0 : t = 0
    · subst ht0
      have hψ0_eq : ψ 0 = (1 - δ) / 2 := by dsimp only [δ]; ring
      dsimp only [lam₀, lam₁, lam₂]
      rw [ite_t rfl, ite_f (by omega), ite_f (by omega), hψ0_eq]
      field_simp [show 1 - δ ≠ 0 by linarith]; ring
    · by_cases htR : t ≤ R
      · have h1R : 1 ≤ t ∧ t ≤ R := ⟨Nat.pos_of_ne_zero ht0, htR⟩
        dsimp only [lam₀, lam₁, lam₂]
        rw [ite_f ht0, ite_t h1R, ite_t h1R, mul_zero, zero_add]
        by_cases hodd : t % 2 = 1
        · rw [ite_t hodd, ite_t hodd]
          have hneg : ψ t < 0 := hodd_neg t (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h1R, hodd⟩)
          rw [abs_of_neg hneg]; dsimp only [a₁, a₂]
          field_simp [hε0.ne', hden_pos.ne', show 1 - δ ≠ 0 by linarith]; ring
        · rw [ite_f hodd, ite_f hodd]
          have hpos : 0 < ψ t := heven_pos t (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h1R, by omega⟩)
          rw [abs_of_pos hpos]; dsimp only [b₁, b₂]
          field_simp [hε0.ne', hden_pos.ne', show 1 - δ ≠ 0 by linarith]; ring
      · have hψz : ψ t = 0 := by_contra fun h => htR (hψ_supp t h)
        dsimp only [lam₀, lam₁, lam₂]
        rw [ite_f ht0, ite_f (by omega), ite_f (by omega), hψz]; ring
  refine ⟨lam₀, lam₁, lam₂, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ⟨D, ?_, ?_⟩⟩
  · intro t; constructor
    · intro h; by_contra hn; exact h (by dsimp only [lam₁]; rw [ite_f hn])
    · intro h; dsimp only [lam₁]; rw [ite_t h]
      have hψ_ne : |ψ t| ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) (hψ_bd t h.2).1)
      have hm_pos : 0 < (if t % 2 = 1 then a₁ else b₁) := by split_ifs <;> linarith
      exact mul_ne_zero hm_pos.ne' hψ_ne
  · intro t; constructor
    · intro h; by_contra hn; exact h (by dsimp only [lam₂]; rw [ite_f hn])
    · intro h; dsimp only [lam₂]; rw [ite_t h]
      have hψ_ne : |ψ t| ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) (hψ_bd t h.2).1)
      have hm_pos : 0 < (if t % 2 = 1 then a₂ else b₂) := by split_ifs <;> linarith
      exact mul_ne_zero hm_pos.ne' hψ_ne
  · refine ⟨lam₀, 0, ⟨0, Nat.zero_le R, fun t ht => by dsimp only [lam₀]; rw [ite_f (by omega)],
      fun t => by dsimp only [lam₀]; split_ifs <;> norm_num, by simp [lam₀], fun t ht => ?_⟩,
      Nat.zero_le 1, fun t => by simp [lam₀]⟩
    have ht0 : t = 0 := by omega
    subst ht0; simp only [lam₀, ite_t rfl, Nat.cast_zero, zero_add, one_pow, mul_zero,
      Real.rpow_zero, mul_one, div_one]
    exact ⟨hc₁1.le, (one_le_div hc₁0).mpr hc₁1.le⟩
  · exact hmkBStar lam₁ (fun t h => by dsimp only [lam₁]; rw [ite_f h]) hsum_lam₁ fun t ht1 htR => by
      dsimp only [lam₁]; rw [ite_t ⟨ht1, htR⟩]
      split_ifs <;> constructor <;> exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · exact hmkBStar lam₂ (fun t h => by dsimp only [lam₂]; rw [ite_f h]) hsum_lam₂ fun t ht1 htR => by
      dsimp only [lam₂]; rw [ite_t ⟨ht1, htR⟩]
      split_ifs <;> constructor <;> exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) hD_gt
  · have heq : (fun v : Fin 1 → ℕ => (1 - ε) * lam₀ (v 0) + ε * lam₂ (v 0) - lam₁ (v 0)) =
        fun v => (2 * (1 - ε) / (1 - δ)) * ψ (v 0) := funext fun v => hlin_comb (v 0)
    rw [heq]
    exact hasOrthGeOn_smul _ hD_orth

/-- The integer-domain Minsky–Papert function `MP*_{m,r}(v) := ∧_{i=1}^m (v_i ≥ 1)` on `Fin m → ℕ`. -/
def mpStarFun {m : ℕ} (v : Fin m → ℕ) : Bool :=
  decide (∀ i : Fin m, 1 ≤ v i)

/-- **Theorem 4.4 of Sherstov–Wu (bounded dual polynomial for `MP*_{m,r}`):**
there exist absolute constants `c₁, c₂ ∈ (0, 1)` such that for all positive integers `m, r ≥ 1`,
there exist probability distributions `Λ₀, Λ₁ ∈ conv(B*(r, c₁, c₂ / √r, 1)^{⊗ m})` supported on
`(MP*_{m,r})⁻¹(false)` and `(MP*_{m,r})⁻¹(true)` respectively (within `{0, ..., r}^m`), with
`HasOrthGe D (Λ₁ - Λ₀)` for some `D ≥ min(m, c₁ √r)`. -/
theorem boundedMPDual :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧
      ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
        ∃ Λ₀ Λ₁ : (Fin m → ℕ) → ℝ,
          InConvProd (InBStarRCADelta r c₁ (c₂ / Real.sqrt r) 1) m Λ₀ ∧
          InConvProd (InBStarRCADelta r c₁ (c₂ / Real.sqrt r) 1) m Λ₁ ∧
          IsProbOn (boxSet (fun _ : Fin m => r)) Λ₀ ∧
          IsProbOn (boxSet (fun _ : Fin m => r)) Λ₁ ∧
          (∀ v, Λ₀ v ≠ 0 → mpStarFun v = false) ∧
          (∀ v, Λ₁ v ≠ 0 → mpStarFun v = true) ∧
          ∃ D : ℕ, min (m : ℝ) (c₁ * Real.sqrt r) ≤ (D : ℝ) ∧
            HasOrthGe D (fun v => Λ₁ v - Λ₀ v) := by
  classical
  obtain ⟨c₁, c₂, hc₁0, hc₁1, hc₂0, hc₂1, hL43⟩ := lemma43_dual (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨c₁, c₂, hc₁0, hc₁1, hc₂0, hc₂1, fun m r hm hr => ?_⟩
  obtain ⟨lam₀, lam₁, lam₂, hlam₀_eq, hlam₁_supp, hlam₂_supp, hB₀, hB₁, hB₂, ⟨D₀, hD₀_gt, hD₀_orth⟩⟩ :=
    hL43 r r hr le_rfl
  let OddSets : Finset (Finset (Fin m)) := Finset.univ.filter fun S => S.card % 2 = 1
  have hOdd_card : OddSets.card = 2 ^ (m - 1) := by
    let EvenSets : Finset (Finset (Fin m)) := Finset.univ.filter fun S => S.card % 2 = 0
    have hdisj : Disjoint OddSets EvenSets := Finset.disjoint_left.mpr fun S h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : OddSets ∪ EvenSets = Finset.univ := by
      ext S; simp only [OddSets, EvenSets, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    let i0 : Fin m := ⟨0, hm⟩
    let flip (S : Finset (Fin m)) : Finset (Fin m) := if i0 ∈ S then S.erase i0 else insert i0 S
    have hflip_inv : ∀ S, flip (flip S) = S := fun S => by
      dsimp only [flip]
      by_cases h : i0 ∈ S
      · rw [ite_t h, ite_f (Finset.notMem_erase i0 S), Finset.insert_erase h]
      · rw [ite_f h, ite_t (Finset.mem_insert_self i0 S), Finset.erase_insert h]
    have hcard_eq : OddSets.card = EvenSets.card :=
      Finset.card_bij (fun S _ => flip S)
        (fun S hS => by
          have hodd := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [flip]
          by_cases h : i0 ∈ S
          · rw [ite_t h, Finset.card_erase_of_mem h]; have := Finset.card_pos.mpr ⟨i0, h⟩; omega
          · rw [ite_f h, Finset.card_insert_of_notMem h]; omega)
        (fun a _ b _ h => by simpa [hflip_inv] using congrArg flip h)
        (fun S hS => by
          have hev := (Finset.mem_filter.mp hS).2
          refine ⟨flip S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv S⟩
          dsimp only [flip]
          by_cases h : i0 ∈ S
          · rw [ite_t h, Finset.card_erase_of_mem h]; have := Finset.card_pos.mpr ⟨i0, h⟩; omega
          · rw [ite_f h, Finset.card_insert_of_notMem h]; omega)
    have htot : OddSets.card + EvenSets.card = 2 ^ m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have h2pow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  let Λ₁ (v : Fin m → ℕ) : ℝ := vecTensorFun (fun _ : Fin m => lam₁) v
  let Λ₀ (v : Fin m → ℕ) : ℝ :=
    ((2 : ℝ) ^ (m - 1))⁻¹ * ∑ S ∈ OddSets, vecTensorFun (fun i => if i ∈ S then lam₀ else lam₂) v
  -- Helper: each univariate `lam_j` (`j = 0, 1, 2`) is a probability distribution on `{0..r}`:
  have hlam_prob : ∀ lam : ℕ → ℝ, InBStarRCADelta r c₁ (c₂ / Real.sqrt r) 1 lam →
      (∀ t, r < t → lam t = 0) →
      (∀ t, 0 ≤ lam t) ∧ (∑ t ∈ Finset.Icc 0 r, lam t) = 1 := fun lam hB hsupp => by
    obtain ⟨lam', a, ⟨r', hr', hsupp', hnn', hsum', _⟩, _, heq⟩ := hB
    refine ⟨fun t => by rw [heq t]; split_ifs; exact hnn' _; exact le_rfl, ?_⟩
    have hsum_range : ∑ t ∈ Finset.range (r' + 1), lam' t = 1 := hsum'
    have hbij : ∑ t ∈ Finset.Icc a (a + r'), lam t = ∑ s ∈ Finset.range (r' + 1), lam' s :=
      Finset.sum_bij (fun t _ => t - a)
        (fun t ht => Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; omega))
        (fun x hx y hy h => by
          have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hy).1; omega)
        (fun s hs => ⟨s + a, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
        fun t ht => by rw [heq t, ite_t (Finset.mem_Icc.mp ht).1]
    have hIcc_eq : ∑ t ∈ Finset.Icc 0 r, lam t = ∑ t ∈ Finset.Icc a (a + r'), lam t := by
      let U := Finset.Icc 0 (max r (a + r'))
      have h1 : Finset.Icc 0 r ⊆ U := Finset.Icc_subset_Icc_right (le_max_left _ _)
      have h2 : Finset.Icc a (a + r') ⊆ U :=
        Finset.Icc_subset_Icc (Nat.zero_le _) (le_max_right _ _)
      rw [Finset.sum_subset h1 fun t _ hnt => hsupp t (by simp [Finset.mem_Icc] at hnt; omega),
        ← Finset.sum_subset h2 fun t _ hnt => by
          rw [heq t]; split_ifs with ha
          · exact hsupp' (t - a) (by simp [Finset.mem_Icc] at hnt; omega)
          · rfl]
    rw [hIcc_eq, hbij, hsum_range]
  have hlam₀_p := hlam_prob lam₀ hB₀ fun t ht => by rw [hlam₀_eq t, ite_f (by omega)]
  have hlam₁_p := hlam_prob lam₁ hB₁ fun t ht => by_contra fun h => by have := (hlam₁_supp t).mp h; omega
  have hlam₂_p := hlam_prob lam₂ hB₂ fun t ht => by_contra fun h => by have := (hlam₂_supp t).mp h; omega
  -- Key algebraic identity: `Λ₀ = ((lam₂ + lam₀)/2)^{⊗ m} - ((lam₂ - lam₀)/2)^{⊗ m}`:
  have hΛ₀_alg : ∀ v : Fin m → ℕ,
      Λ₀ v = vecTensorFun (fun _ => fun t => (lam₂ t + lam₀ t) / 2) v -
        vecTensorFun (fun _ => fun t => (lam₂ t - lam₀ t) / 2) v := fun v => by
    dsimp only [Λ₀, vecTensorFun]
    have h1 : ∏ i : Fin m, ((lam₂ (v i) + lam₀ (v i)) / 2) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ S : Finset (Fin m),
          ∏ i : Fin m, if i ∈ S then lam₀ (v i) else lam₂ (v i) := by
      have hp : ∏ i : Fin m, ((lam₂ (v i) + lam₀ (v i)) / 2) =
          ((2 : ℝ) ^ m)⁻¹ * ∏ i : Fin m, (lam₀ (v i) + lam₂ (v i)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]
        congr 1; exact Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hp, Finset.prod_add]; congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_ite]; congr 1
      · congr 1; ext i; simp
      · congr 1; ext i; simp
    have h2 : ∏ i : Fin m, ((lam₂ (v i) - lam₀ (v i)) / 2) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ S : Finset (Fin m),
          (-1 : ℝ) ^ S.card * ∏ i : Fin m, if i ∈ S then lam₀ (v i) else lam₂ (v i) := by
      have hp : ∏ i : Fin m, ((lam₂ (v i) - lam₀ (v i)) / 2) =
          ((2 : ℝ) ^ m)⁻¹ * ∏ i : Fin m, (-(lam₀ (v i)) + lam₂ (v i)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]
        congr 1; exact Finset.prod_congr rfl fun i _ => by ring
      rw [hp, Finset.prod_add]; congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_neg, Finset.prod_ite, mul_assoc]; congr 1; congr 1
      · congr 1; ext i; simp
      · congr 1; ext i; simp
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ S : Finset (Fin m),
        (∏ i : Fin m, if i ∈ S then lam₀ (v i) else lam₂ (v i)) -
          (-1 : ℝ) ^ S.card * (∏ i : Fin m, if i ∈ S then lam₀ (v i) else lam₂ (v i)) =
        if S.card % 2 = 1 then 2 * ∏ i : Fin m, if i ∈ S then lam₀ (v i) else lam₂ (v i) else 0 := fun S => by
      by_cases ho : S.card % 2 = 1
      · rw [ite_t ho, neg_one_pow_eq_pow_mod_two, ho]; ring
      · rw [ite_f ho, neg_one_pow_eq_pow_mod_two, show S.card % 2 = 0 by omega]; ring
    rw [Finset.sum_congr rfl fun S _ => hterm S, ← Finset.sum_filter, ← Finset.mul_sum]
    have h2m : ((2 : ℝ) ^ m)⁻¹ * 2 = ((2 : ℝ) ^ (m - 1))⁻¹ := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]; field_simp
    rw [← mul_assoc, h2m]
    congr 1; exact Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  -- Orthogonality of `Λ₁ - Λ₀ = (lam₁^{⊗ m} - ((lam₀ + lam₂)/2)^{⊗ m}) + ((lam₂ - lam₀)/2)^{⊗ m}`:
  have hD_orth : HasOrthGe (min m D₀) (fun v => Λ₁ v - Λ₀ v) := by
    let avg (t : ℕ) : ℝ := (lam₂ t + lam₀ t) / 2
    let hdiff (t : ℕ) : ℝ := (lam₂ t - lam₀ t) / 2
    have hsplit : (fun v => Λ₁ v - Λ₀ v) =
        fun v => (vecTensorFun (fun _ => lam₁) v - vecTensorFun (fun _ => avg) v) +
          vecTensorFun (fun _ => hdiff) v := by
      funext v; rw [hΛ₀_alg v]; dsimp only [Λ₁, avg, hdiff]; ring
    -- Term 1: `orth(lam₁^{⊗ m} - avg^{⊗ m}) ≥ D₀` by `hasOrthGe_tensorPow_sub`:
    have h1_orth : HasOrthGe D₀ (fun v : Fin m → ℕ =>
        vecTensorFun (fun _ : Fin m => lam₁) v - vecTensorFun (fun _ : Fin m => avg) v) := by
      let e1 : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun () => rfl, fun i => by fin_cases i; rfl⟩
      have hsub_u : HasOrthGe D₀ (fun u : Unit → ℕ => lam₁ (u ()) - avg (u ())) := by
        have hneg := hasOrthGeOn_neg hD₀_orth
        have heq_f : (fun v : Fin 1 → ℕ => -((1 - (1 / 2 : ℝ)) * lam₀ (v 0) + (1 / 2 : ℝ) * lam₂ (v 0) - lam₁ (v 0))) =
            fun v => lam₁ (v 0) - avg (v 0) := by funext v; dsimp only [avg]; ring
        rw [heq_f] at hneg
        exact hasOrthGe_rename e1.symm ⟨_, hneg⟩
      have htp := hasOrthGe_tensorPow_sub hm (boxSet (fun _ : Unit => r))
        (φ := fun u : Unit → ℕ => lam₁ (u ())) (ψ := fun u : Unit → ℕ => avg (u ()))
        (fun u hu => (mem_boxSet _ _).mpr fun ⟨⟩ => (hlam₁_supp (u ())).mp hu |>.2)
        (fun u hu => (mem_boxSet _ _).mpr fun ⟨⟩ => by
          by_contra hgt; push Not at hgt
          change r < u () at hgt
          have h0 : lam₀ (u ()) = 0 := by rw [hlam₀_eq, ite_f (by omega)]
          have h2 : lam₂ (u ()) = 0 := by_contra fun h => by have := (hlam₂_supp _).mp h; omega
          exact hu (by dsimp only [avg]; rw [h0, h2]; ring))
        hsub_u
      let eProd : Fin m × Unit ≃ Fin m := ⟨Prod.fst, fun i => (i, ()), fun ⟨_, ()⟩ => rfl, fun _ => rfl⟩
      exact hasOrthGe_rename eProd htp
    -- Term 2: `orth(hdiff^{⊗ m}) ≥ m` by `hasOrthGe_vecTensor`:
    have h2_orth : HasOrthGe m (vecTensorFun (fun _ : Fin m => hdiff)) := by
      have h1u : HasOrthGe 1 (fun u : Unit → ℕ => hdiff (u ())) := by
        let e1 : Fin 1 ≃ Unit := ⟨fun _ => (), fun _ => 0, fun i => by fin_cases i; rfl, fun () => rfl⟩
        refine hasOrthGe_rename e1 ⟨boxSet (fun _ : Fin 1 => r),
          hasOrthGeOn_fin1_of_poly1D (fun t ht => by
            by_contra hgt; push Not at hgt
            have h0 : lam₀ t = 0 := by rw [hlam₀_eq, ite_f (by omega)]
            have h2 : lam₂ t = 0 := by_contra fun h => by have := (hlam₂_supp t).mp h; omega
            exact ht (by dsimp only [hdiff]; rw [h0, h2]; ring)) fun P hP => ?_⟩
        have hPconst : ∀ t : ℝ, P.eval t = P.coeff 0 := fun t => by
          conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hP)]
          exact Polynomial.eval_C
        have hrange_eq : Finset.range (r + 1) = Finset.Icc 0 r := by
          ext t; simp only [Finset.mem_range, Finset.mem_Icc]; omega
        rw [hrange_eq, Finset.sum_congr rfl fun t _ => by rw [hPconst (t : ℝ)], ← Finset.sum_mul]
        have hsum0 : ∑ t ∈ Finset.Icc 0 r, hdiff t = 0 := by
          dsimp only [hdiff]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hlam₂_p.2, hlam₀_p.2, sub_self, zero_div]
        rw [hsum0, zero_mul]
      have hvt := hasOrthGe_vecTensor (fun _ : Fin m => 1) (fun _ : Fin m => hdiff) fun _ => h1u
      simpa using hvt
    rw [hsplit]
    obtain ⟨S₁, hS₁⟩ := hasOrthGe_mono (min_le_right m D₀) h1_orth
    obtain ⟨S₂, hS₂⟩ := hasOrthGe_mono (min_le_left m D₀) h2_orth
    exact ⟨_, hasOrthGeOn_add hS₁ hS₂⟩
  -- Assemble all 7 conclusions of Theorem 4.4:
  refine ⟨Λ₀, Λ₁, ?_, ?_, ?_, ?_, ?_, ?_, ⟨min m D₀, ?_, hD_orth⟩⟩
  · let eOdd : Fin OddSets.card ≃ {S : Finset (Fin m) // S ∈ OddSets} := OddSets.equivFin.symm
    refine ⟨OddSets.card, fun _ => ((2 : ℝ) ^ (m - 1))⁻¹,
      fun j i => if i ∈ (eOdd j).1 then lam₀ else lam₂,
      fun _ => by positivity,
      by simp [hOdd_card],
      fun j i => by dsimp only; split_ifs; exact hB₀; exact hB₂,
      fun v => ?_⟩
    dsimp only [Λ₀]; rw [Finset.mul_sum]
    have hsum_eq := Fintype.sum_equiv eOdd
      (fun j => ((2 : ℝ) ^ (m - 1))⁻¹ * vecTensorFun (fun i => if i ∈ (eOdd j).1 then lam₀ else lam₂) v)
      (fun S : {S // S ∈ OddSets} => ((2 : ℝ) ^ (m - 1))⁻¹ * vecTensorFun (fun i => if i ∈ S.1 then lam₀ else lam₂) v)
      fun _ => rfl
    rw [hsum_eq]
    exact (Finset.sum_coe_sort OddSets (fun S =>
      ((2 : ℝ) ^ (m - 1))⁻¹ * vecTensorFun (fun i => if i ∈ S then lam₀ else lam₂) v)).symm
  · exact ⟨1, fun _ => 1, fun _ _ => lam₁, fun _ => zero_le_one, by simp, fun _ _ => hB₁, fun v => by simp [Λ₁]⟩
  · -- `IsProbOn (boxSet (fun _ => r)) Λ₀`:
    refine ⟨fun v hv => ?_,
      fun v => mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ =>
        Finset.prod_nonneg fun i _ => by dsimp only; split_ifs; exact hlam₀_p.1 _; exact hlam₂_p.1 _),
      ?_⟩
    · have hnot : ¬ ∀ i, v i ≤ r := fun h => hv ((mem_boxSet _ _).mpr h)
      push Not at hnot; obtain ⟨i, hi⟩ := hnot
      dsimp only [Λ₀]
      rw [Finset.sum_eq_zero fun S _ => Finset.prod_eq_zero (Finset.mem_univ i) (by
        dsimp only; split_ifs
        · rw [hlam₀_eq, ite_f (by omega)]
        · exact by_contra fun h => by have := (hlam₂_supp (v i)).mp h; omega), mul_zero]
    · dsimp only [Λ₀]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hterm1 : ∀ S ∈ OddSets,
          ∑ v ∈ boxSet (fun _ : Fin m => r), vecTensorFun (fun i => if i ∈ S then lam₀ else lam₂) v = 1 :=
        fun S _ => by
          dsimp only [boxSet, vecTensorFun]; rw [piFinset_dep_prod_sum]
          exact Finset.prod_eq_one fun i _ => by split_ifs; exact hlam₀_p.2; exact hlam₂_p.2
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul, mul_one, hOdd_card]
      push_cast
      exact inv_mul_cancel₀ (pow_ne_zero (m - 1) (by norm_num : (2 : ℝ) ≠ 0))
  · -- `IsProbOn (boxSet (fun _ => r)) Λ₁`:
    refine ⟨fun v hv => ?_,
      fun v => Finset.prod_nonneg fun i _ => hlam₁_p.1 (v i),
      ?_⟩
    · have hnot : ¬ ∀ i, v i ≤ r := fun h => hv ((mem_boxSet _ _).mpr h)
      push Not at hnot; obtain ⟨i, hi⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun h => by have := (hlam₁_supp (v i)).mp h; omega)
    · dsimp only [Λ₁, boxSet, vecTensorFun]; rw [piFinset_dep_prod_sum]
      exact Finset.prod_eq_one fun _ _ => hlam₁_p.2
  · intro v hv
    dsimp only [Λ₀] at hv
    have hex : ∃ S ∈ OddSets, vecTensorFun (fun i => if i ∈ S then lam₀ else lam₂) v ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv (by rw [Finset.sum_eq_zero h0, mul_zero])
    obtain ⟨S, hS, hS_ne⟩ := hex
    have hSne : S.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hS).2; omega)
    obtain ⟨i0, hi0⟩ := hSne
    have hi0_ne : lam₀ (v i0) ≠ 0 := by
      have := (Finset.prod_ne_zero_iff.mp hS_ne) i0 (Finset.mem_univ i0)
      simpa [hi0] using this
    have hvi0 : v i0 = 0 := by_contra fun h => hi0_ne (by rw [hlam₀_eq, ite_f h])
    dsimp only [mpStarFun]; rw [decide_eq_false_iff_not]; intro hall; have := hall i0; omega
  · intro v hv
    dsimp only [mpStarFun]; rw [decide_eq_true_eq]
    intro i
    exact ((hlam₁_supp (v i)).mp (Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ i))).1
  · push_cast; exact le_min (min_le_left _ _) ((min_le_right _ _).trans hD₀_gt.le)

end PNP.SW19MassShiftingAndBoundedMPDualCore
