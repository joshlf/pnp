/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Nullstellensatz, Pfaffian Determinant Square Identity, and Meshulam Rank Bounds

This module provides a self-contained formalization (without external axioms) of the algebraic
and combinatorial foundations used in Roy Meshulam, *Maximal rank in matrix spaces via graph
matchings* (*Linear Algebra Appl.* **529**:1–11, 2017, `doi:10.1016/j.laa.2017.04.016`,
`arXiv:1703.05551v1`):

1. **Alon's Combinatorial Nullstellensatz (`Section 1`):**
   - Proves `alon_combinatorial_nullstellensatz` directly by strong induction on the total degree
     budget `∑ i, d i` via single-variable linear division `X - C a` over integral domains.
2. **Alternating Matrices, Pfaffians, and `det(A) = Pf(A)^2` (`Section 2`):**
   - Defines `IsAlternating` (valid in every characteristic, including `char = 2`), canonical
     sorted-matching permutations `PfPerm t`, and `pfaffian A`.
   - Proves `det_eq_pfaffian_sq` over every commutative ring `R` via symplectic normal-form
     reduction over `FractionRing (MvPolynomial _ ℤ)` and polynomial evaluation specialization.
3. **Meshulam (2017) Graph-Matching Maximal Rank Bounds (`Section 3`):**
   - Defines `IsWeaklySymmetric`, colexicographic leading positions `colexMaxPos` / `colexEdge`,
     graphs with loops, matching number `matchingCount`, and total matching weight
     `loopMatchingWeight`.
   - Proves `meshulam17_thm1_1_weakly_symm` (`|F| ≥ 3`), `meshulam17_thm1_2_alternating`
     (arbitrary field `F`), `meshulam17_cor1_3_gf2_symmetric` (`H_n(GF(2))`), and the
     `GF(2)` sharpness counterexamples (`meshulam17_rem2_gf2_counterexamples`).
-/

set_option autoImplicit false

namespace PNP.Meshulam17PfaffianNullstellensatzCore

open scoped BigOperators Matrix

/-! ## Section 1: Inline Alon's Combinatorial Nullstellensatz -/

section CombinatorialNullstellensatz

open MvPolynomial

/-- Cardinality threshold predicate `HasAtLeastCard K c`: `K` contains a finite subset of size
at least `c`. Works uniformly for both finite and infinite types. -/
def HasAtLeastCard (K : Type*) (c : ℕ) : Prop :=
  ∃ s : Finset K, c ≤ s.card

/-- Every `Fintype` with at least `c` elements satisfies `HasAtLeastCard`. -/
theorem hasAtLeastCard_of_fintype {K : Type*} [Fintype K] {c : ℕ}
    (h : c ≤ Fintype.card K) : HasAtLeastCard K c :=
  ⟨Finset.univ, by simpa using h⟩

/-- Every `Infinite` type satisfies `HasAtLeastCard K c` for all `c`. -/
theorem hasAtLeastCard_of_infinite {K : Type*} [Infinite K] (c : ℕ) :
    HasAtLeastCard K c := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K c
  exact ⟨s, hs.ge⟩

/-- Every field satisfies `HasAtLeastCard F 2`. -/
theorem hasAtLeastCard_two_of_field (F : Type*) [Field F] : HasAtLeastCard F 2 := by
  classical
  exact ⟨({0, 1} : Finset F), by rw [Finset.card_pair zero_ne_one]⟩

/-- Any field with `2 ≠ 0` has at least `3` distinct elements (`0, 1, -1`). -/
theorem hasAtLeastCard_three_of_char_ne_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    HasAtLeastCard F 3 := by
  classical
  have h10 : (1 : F) ≠ 0 := one_ne_zero
  have hm10 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1m1 : (1 : F) ≠ -1 := by
    intro h
    apply h2
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel 1
  refine ⟨({0, 1, -1} : Finset F), ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_pair h1m1]
  simp [h10.symm, hm10.symm]

/-- A constant polynomial (`totalDegree = 0`) equals `C (coeff 0)`. -/
private theorem eq_C_of_totalDegree_zero {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {p : MvPolynomial σ R} (hp : p.totalDegree = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right (fun h0 => absurd h0.symm hm)]
    by_contra hne
    have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : m.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hmem
    rw [hp, Nat.le_zero] at hle
    apply hm
    ext x
    by_cases hx0 : m x = 0
    · exact hx0
    · have hsub : m x ≤ m.sum (fun _ e => e) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx0)
      omega

/-- Helper: `finSuccEquiv` of `f` divided by `X - C (C a)` satisfies degree drop and
exact coefficient shift when `d 0 > 0`. -/
private theorem alon_step_zero {R : Type*} [CommRing R] [IsDomain R] {m D : ℕ}
    (f : MvPolynomial (Fin (m + 1)) R) (d : Fin (m + 1) → ℕ)
    (hD : ∑ i, d i = D + 1) (hd0 : 0 < d 0)
    (hdeg : f.totalDegree ≤ D + 1)
    (hcoeff : f.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0)
    (S : Fin (m + 1) → Finset R) (hS : ∀ i, d i < (S i).card)
    (hzero : ∀ x : Fin (m + 1) → R, (∀ i, x i ∈ S i) → MvPolynomial.eval x f = 0) :
    ∃ (Q : MvPolynomial (Fin (m + 1)) R) (d' : Fin (m + 1) → ℕ) (S' : Fin (m + 1) → Finset R),
      ∑ i, d' i = D ∧ Q.totalDegree ≤ D ∧
      Q.coeff (Finsupp.equivFunOnFinite.symm d') ≠ 0 ∧
      (∀ i, d' i < (S' i).card) ∧
      (∀ x : Fin (m + 1) → R, (∀ i, x i ∈ S' i) → MvPolynomial.eval x Q = 0) := by
  classical
  have hS0 : (S 0).Nonempty := Finset.card_pos.mp (by have := hS 0; omega)
  obtain ⟨a, ha⟩ := hS0
  let p : Polynomial (MvPolynomial (Fin m) R) := MvPolynomial.finSuccEquiv R m f
  let lin : Polynomial (MvPolynomial (Fin m) R) := Polynomial.X - Polynomial.C (MvPolynomial.C a)
  have hlin_monic : lin.Monic := Polynomial.monic_X_sub_C _
  have hdiv : lin * (p /ₘ lin) + (p %ₘ lin) = p := by
    rw [Polynomial.modByMonic_eq_sub_mul_div p lin, add_sub_cancel]
  have hrem_deg : (p %ₘ lin).natDegree = 0 := by
    have hlt : (p %ₘ lin).natDegree < lin.natDegree := by
      apply Polynomial.natDegree_modByMonic_lt p hlin_monic
      intro h1
      have hdeg1 := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_one] at hdeg1
      omega
    rw [Polynomial.natDegree_X_sub_C] at hlt
    omega
  let r₀ : MvPolynomial (Fin m) R := (p %ₘ lin).coeff 0
  have hrem_eq : p %ₘ lin = Polynomial.C r₀ := Polynomial.eq_C_of_natDegree_eq_zero hrem_deg
  let Q : MvPolynomial (Fin (m + 1)) R := (MvPolynomial.finSuccEquiv R m).symm (p /ₘ lin)
  let Rpoly : MvPolynomial (Fin (m + 1)) R := (MvPolynomial.finSuccEquiv R m).symm (p %ₘ lin)
  have hf_eq : f = (MvPolynomial.X 0 - MvPolynomial.C a) * Q + Rpoly := by
    apply (MvPolynomial.finSuccEquiv R m).injective
    have hC : MvPolynomial.finSuccEquiv R m (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := by
      simp [MvPolynomial.finSuccEquiv_apply]
    rw [map_add, map_mul, map_sub, MvPolynomial.finSuccEquiv_X_zero, hC,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact hdiv.symm
  have hR_cons : ∀ (y₀ : R) (y : Fin m → R),
      MvPolynomial.eval (Fin.cons y₀ y) Rpoly = MvPolynomial.eval y r₀ := by
    intro y₀ y
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    simp [Rpoly, hrem_eq]
  have hr0_zero : ∀ y : Fin m → R, (∀ j, y j ∈ S j.succ) → MvPolynomial.eval y r₀ = 0 := by
    intro y hy
    have hev := hzero (Fin.cons a y) (fun i => by
      refine Fin.cases ?_ ?_ i
      · exact ha
      · intro j; exact hy j)
    have hcons : MvPolynomial.eval (Fin.cons a y) f =
        (a - a) * MvPolynomial.eval (Fin.cons a y) Q +
          MvPolynomial.eval (Fin.cons a y) Rpoly := by
      rw [hf_eq, map_add, map_mul, map_sub, eval_X, eval_C, Fin.cons_zero]
    rw [sub_self, zero_mul, zero_add, hR_cons] at hcons
    rw [← hcons]
    exact hev
  have hR_eval : ∀ x : Fin (m + 1) → R, (∀ i, x i ∈ S i) → MvPolynomial.eval x Rpoly = 0 := by
    intro x hx
    have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hx_eq, hR_cons]
    exact hr0_zero (Fin.tail x) (fun j => hx j.succ)
  have hR_coeff : ∀ t : Fin (m + 1) →₀ ℕ, 0 < t 0 → Rpoly.coeff t = 0 := by
    intro t ht0
    have h1 : (MvPolynomial.finSuccEquiv R m Rpoly).coeff (t 0) =
        (Polynomial.C r₀).coeff (t 0) := by
      simp [Rpoly, hrem_eq]
    rw [Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt ht0)] at h1
    have ht_eq : t = Finsupp.cons (t 0) (Finsupp.tail t) := (Finsupp.cons_tail t).symm
    rw [ht_eq, ← MvPolynomial.finSuccEquiv_coeff_coeff, h1]
    simp
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hcoeff
    rw [hf_eq, hQ0, mul_zero, zero_add]
    exact hR_coeff _ (by simpa using hd0)
  have hQ_deg : Q.totalDegree ≤ D := by
    have hsup : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
    obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_mem_eq_sup Q.support hsup
      (fun t => t.sum fun _ e => e)
    have hQ_td : Q.totalDegree = s.sum (fun _ e => e) := hs_max
    let s1 : Fin (m + 1) →₀ ℕ := s + Finsupp.single 0 1
    have hs1_deg : s1.sum (fun _ e => e) = Q.totalDegree + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hQ_td,
        Finsupp.sum_single_index rfl]
    have hcoeff_s1 : f.coeff s1 = Q.coeff s := by
      rw [hf_eq, sub_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub]
      have hC_s1 : (MvPolynomial.C a * Q).coeff s1 = 0 := by
        by_contra hne
        have hm : s1 ∈ (MvPolynomial.C a * Q).support := MvPolynomial.mem_support_iff.mpr hne
        have hle := MvPolynomial.le_totalDegree hm
        have htd : (MvPolynomial.C a * Q).totalDegree ≤ Q.totalDegree := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
        omega
      have hR_s1 : Rpoly.coeff s1 = 0 := by
        apply hR_coeff
        simp [s1]
      have hX_s1 : (MvPolynomial.X 0 * Q).coeff s1 = Q.coeff s := by
        rw [show s1 = Finsupp.single 0 1 + s from add_comm s _, MvPolynomial.coeff_X_mul]
      rw [hX_s1, hC_s1, hR_s1, sub_zero, add_zero]
    have hs1_supp : s1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_s1]
      exact MvPolynomial.mem_support_iff.mp hs_mem
    have hle := MvPolynomial.le_totalDegree hs1_supp
    omega
  let d' : Fin (m + 1) → ℕ := Function.update d 0 (d 0 - 1)
  let S' : Fin (m + 1) → Finset R := Function.update S 0 ((S 0).erase a)
  have hd'_sum : ∑ i, d' i = D := by
    rw [Fin.sum_univ_succ] at hD ⊢
    have h0 : d' 0 = d 0 - 1 := Function.update_self 0 (d 0 - 1) d
    have htail : ∀ j : Fin m, d' j.succ = d j.succ := fun j =>
      Function.update_of_ne (Fin.succ_ne_zero j) _ d
    simp only [h0, htail] at *
    omega
  have hd_eq_s : Finsupp.equivFunOnFinite.symm d =
      Finsupp.equivFunOnFinite.symm d' + Finsupp.single 0 1 := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      change d 0 = d' 0 + 1
      simp only [d', Function.update_self]
      omega
    · intro j
      simp [d']
  have hQ_coeff : Q.coeff (Finsupp.equivFunOnFinite.symm d') ≠ 0 := by
    have hfeq : f.coeff (Finsupp.equivFunOnFinite.symm d) =
        Q.coeff (Finsupp.equivFunOnFinite.symm d') := by
      rw [hf_eq, sub_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub]
      have hX : (MvPolynomial.X 0 * Q).coeff (Finsupp.equivFunOnFinite.symm d) =
          Q.coeff (Finsupp.equivFunOnFinite.symm d') := by
        rw [hd_eq_s, add_comm (Finsupp.equivFunOnFinite.symm d'), MvPolynomial.coeff_X_mul]
      have hC : (MvPolynomial.C a * Q).coeff (Finsupp.equivFunOnFinite.symm d) = 0 := by
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        have htd : (MvPolynomial.C a * Q).totalDegree ≤ D := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact hQ_deg
        have hdeg_d : (Finsupp.equivFunOnFinite.symm d).sum (fun _ e => e) = D + 1 := by
          rw [← hD]
          simp [Finsupp.sum_fintype]
        change (MvPolynomial.C a * Q).totalDegree <
          (Finsupp.equivFunOnFinite.symm d).sum (fun _ e => e)
        omega
      have hR : Rpoly.coeff (Finsupp.equivFunOnFinite.symm d) = 0 :=
        hR_coeff _ (by simpa using hd0)
      rw [hX, hC, hR, sub_zero, add_zero]
    rw [← hfeq]
    exact hcoeff
  have hS'_card : ∀ i, d' i < (S' i).card := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [d', S', Function.update_self, Finset.card_erase_of_mem ha]
      have := hS 0
      omega
    · intro j
      simp only [d', S', Function.update_of_ne (Fin.succ_ne_zero j)]
      exact hS j.succ
  have hQ_zero : ∀ x : Fin (m + 1) → R, (∀ i, x i ∈ S' i) → MvPolynomial.eval x Q = 0 := by
    intro x hx
    have hx_in_S : ∀ i, x i ∈ S i := fun i => by
      refine Fin.cases ?_ ?_ i
      · have h0 := hx 0
        simp only [S', Function.update_self, Finset.mem_erase] at h0
        exact h0.2
      · intro j
        have hj := hx j.succ
        simp only [S', Function.update_of_ne (Fin.succ_ne_zero j)] at hj
        exact hj
    have hx0_ne : x 0 ≠ a := by
      have h0 := hx 0
      simp only [S', Function.update_self, Finset.mem_erase] at h0
      exact h0.1
    have hfx := hzero x hx_in_S
    have hRx := hR_eval x hx_in_S
    rw [hf_eq, map_add, map_mul, map_sub, eval_X, eval_C, hRx, add_zero] at hfx
    exact (mul_eq_zero.mp hfx).resolve_left (sub_ne_zero.mpr hx0_ne)
  exact ⟨Q, d', S', hd'_sum, hQ_deg, hQ_coeff, hS'_card, hQ_zero⟩

/-- **Alon's Combinatorial Nullstellensatz (`Theorem 1.2`, Alon 1999):**
Over any integral domain `R`, if `f ∈ R[x_0, ..., x_{n-1}]` has `totalDegree ≤ ∑ i, d i` and
nonzero coefficient at monomial `∏ i, x_i^{d_i}`, and `|S_i| > d_i` for every `i`, then there
exists `x ∈ ∏_i S_i` with `f(x) ≠ 0`. -/
theorem alon_combinatorial_nullstellensatz {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (d : Fin n → ℕ)
    (hdeg : f.totalDegree ≤ ∑ i, d i)
    (hcoeff : f.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0)
    (S : Fin n → Finset R) (hS : ∀ i, d i < (S i).card) :
    ∃ x : Fin n → R, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x f ≠ 0 := by
  classical
  by_contra hzero
  push Not at hzero
  have haux : ∀ (D : ℕ) (f : MvPolynomial (Fin n) R) (d : Fin n → ℕ) (S : Fin n → Finset R),
      ∑ i, d i = D → f.totalDegree ≤ D →
      f.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 →
      (∀ i, d i < (S i).card) →
      (∀ x : Fin n → R, (∀ i, x i ∈ S i) → MvPolynomial.eval x f = 0) → False := by
    intro D
    induction D with
    | zero =>
        intro f d S hD hdeg hcoeff hS hzero
        have hd0 : ∀ i, d i = 0 := fun i => by
          have hle : d i ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hdm : Finsupp.equivFunOnFinite.symm d = 0 := by
          ext i; simp [hd0 i]
        have hf0 : f.totalDegree = 0 := Nat.le_zero.mp hdeg
        have hfC : f = MvPolynomial.C (f.coeff 0) := eq_C_of_totalDegree_zero hf0
        have hx : ∀ i : Fin n, ∃ y : R, y ∈ S i := fun i => Finset.card_pos.mp (by have := hS i; omega)
        choose x hx_mem using hx
        have hev := hzero x hx_mem
        rw [hfC, eval_C] at hev
        rw [hdm] at hcoeff
        exact hcoeff hev
    | succ D ih =>
        intro f d S hD hdeg hcoeff hS hzero
        have hex : ∃ i₀ : Fin n, 0 < d i₀ := by
          by_contra hno
          push Not at hno
          have h0 : ∑ i : Fin n, d i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hno i)
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        cases n with
        | zero => exact Fin.elim0 i₀
        | succ m =>
            let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
            let f' : MvPolynomial (Fin (m + 1)) R := MvPolynomial.rename e f
            let d' : Fin (m + 1) → ℕ := d ∘ e
            let S' : Fin (m + 1) → Finset R := S ∘ e
            have hD' : ∑ i, d' i = D + 1 := by
              rw [← hD]
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
            have hd'0 : 0 < d' 0 := by
              simpa [d', e] using hi₀
            have hdeg' : f'.totalDegree ≤ D + 1 :=
              (MvPolynomial.totalDegree_rename_le e f).trans hdeg
            have hcoeff' : f'.coeff (Finsupp.equivFunOnFinite.symm d') ≠ 0 := by
              have hmap : Finsupp.mapDomain e (Finsupp.equivFunOnFinite.symm d) =
                  Finsupp.equivFunOnFinite.symm d' := by
                ext i
                rw [Finsupp.mapDomain_equiv_apply]
                simp [d', e]
              have hc : f'.coeff (Finsupp.equivFunOnFinite.symm d') =
                  f.coeff (Finsupp.equivFunOnFinite.symm d) := by
                rw [← hmap]
                exact MvPolynomial.coeff_rename_mapDomain e e.injective f _
              rwa [hc]
            have hS' : ∀ i, d' i < (S' i).card := fun i => hS (e i)
            have hzero' : ∀ x : Fin (m + 1) → R, (∀ i, x i ∈ S' i) →
                MvPolynomial.eval x f' = 0 := by
              intro x hx
              rw [MvPolynomial.eval_rename]
              apply hzero (x ∘ e.symm)
              intro i
              simpa [S', e] using hx (e.symm i)
            obtain ⟨Q, d'', S'', hD'', hQ_deg, hQ_coeff, hS'', hQ_zero⟩ :=
              alon_step_zero f' d' hD' hd'0 hdeg' hcoeff' S' hS' hzero'
            exact ih Q d'' S'' hD'' hQ_deg hQ_coeff hS'' hQ_zero
  exact haux (∑ i, d i) f d S rfl hdeg hcoeff hS hzero

end CombinatorialNullstellensatz

/-! ## Section 2: Alternating Matrices, Pfaffians, and `det(A) = Pf(A)^2` -/

section PfaffianSquare

/-- A square matrix `A` over a ring `R` is *alternating* if `A i i = 0` for all `i` and
`A i j = -A j i` for all `i, j` (valid in every characteristic, including `char = 2`). -/
def IsAlternating {n : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = -A j i)

/-- Every alternating matrix satisfies `Aᵀ = -A`. -/
theorem IsAlternating.transpose_eq_neg {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) : Aᵀ = -A := by
  ext i j
  simp [Matrix.transpose_apply, hA.2 j i]

/-- Any symmetric submatrix extraction `A.submatrix φ φ` of an alternating matrix is
alternating (even when `φ` is not injective). -/
theorem IsAlternating.submatrix {m n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (φ : Fin m → Fin n) :
    IsAlternating (A.submatrix φ φ) :=
  ⟨fun i => hA.1 (φ i), fun i j => hA.2 (φ i) (φ j)⟩

/-- Mapping an alternating matrix along a ring homomorphism preserves alternatingness. -/
theorem IsAlternating.map {n : ℕ} {R S : Type*} [Ring R] [Ring S]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (f : R →+* S) :
    IsAlternating (A.map f) :=
  ⟨fun i => by simp [hA.1 i], fun i j => by simp [hA.2 i j]⟩

/-- Quadratic form identity for alternating matrices: `v ⬝ᵥ (A *ᵥ v) = 0` over every
commutative ring (including characteristic `2`). -/
theorem IsAlternating.dotProduct_mulVec_self {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (v : Fin n → R) :
    v ⬝ᵥ (A.mulVec v) = 0 := by
  classical
  let f : Fin n × Fin n → R := fun p => v p.1 * A p.1 p.2 * v p.2
  have hsum : v ⬝ᵥ (A.mulVec v) = ∑ p : Fin n × Fin n, f p := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    simp [f, mul_assoc]
  rw [hsum]
  have hpart : (∑ p : Fin n × Fin n, f p) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : Fin n × Fin n => p.1 = p.2)]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 = p.2))
      (p := fun p : Fin n × Fin n => p.1 < p.2)]
    congr 1
    · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hpart]
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    simp [f, heq, hA.1 p.2]
  have hswap_sum : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f (p.2, p.1) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hdiag, zero_add, hswap_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [f]
  rw [hA.2 p.1 p.2]
  ring

/-- Congruence `Eᵀ * A * E` preserves alternatingness over any commutative ring. -/
theorem IsAlternating.cong {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (E : Matrix (Fin n) (Fin n) R) :
    IsAlternating (Eᵀ * A * E) := by
  constructor
  · intro i
    have hmul : (Eᵀ * A * E) i i = (E.col i) ⬝ᵥ (A.mulVec (E.col i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    exact hA.dotProduct_mulVec_self (E.col i)
  · intro i j
    have hT : (Eᵀ * A * E)ᵀ = -(Eᵀ * A * E) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hA.transpose_eq_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have hji := congrArg (fun M : Matrix (Fin n) (Fin n) R => M j i) hT
    simpa [Matrix.transpose_apply] using hji

/-- Canonical matching permutations on `Fin (2 * t)`: each pair `(2r, 2r + 1)` has
`σ (2r) < σ (2r + 1)` and first coordinates `σ (2r)` are strictly increasing in `r`. -/
def PfPerm (t : ℕ) : Type :=
  { σ : Equiv.Perm (Fin (2 * t)) //
    (∀ r : Fin t, σ ⟨2 * r.1, by omega⟩ < σ ⟨2 * r.1 + 1, by omega⟩) ∧
    (∀ r s : Fin t, r < s → σ ⟨2 * r.1, by omega⟩ < σ ⟨2 * s.1, by omega⟩) }

instance (t : ℕ) : Fintype (PfPerm t) :=
  inferInstanceAs (Fintype { σ : Equiv.Perm (Fin (2 * t)) //
    (∀ r : Fin t, σ ⟨2 * r.1, by omega⟩ < σ ⟨2 * r.1 + 1, by omega⟩) ∧
    (∀ r s : Fin t, r < s → σ ⟨2 * r.1, by omega⟩ < σ ⟨2 * s.1, by omega⟩) })

/-- Signed matching product `sign(σ) * ∏ r, A (σ (2r)) (σ (2r + 1))` of a permutation `σ`. -/
def pfTerm {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (σ : Equiv.Perm (Fin (2 * t))) : R :=
  ((Equiv.Perm.sign σ : ℤ) : R) *
    ∏ r : Fin t, A (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩)

/-- The Pfaffian `Pf(A)` of a `(2t) × (2t)` matrix `A`, summed over all canonical perfect
matchings `PfPerm t`. -/
def pfaffian {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) : R :=
  ∑ σ : PfPerm t, pfTerm A σ.1

/-- Ring homomorphisms commute with `pfTerm`. -/
theorem pfTerm_map {R S : Type*} [CommRing R] [CommRing S] {t : ℕ}
    (f : R →+* S) (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R)
    (σ : Equiv.Perm (Fin (2 * t))) :
    pfTerm (A.map f) σ = f (pfTerm A σ) := by
  simp only [pfTerm, map_mul, map_intCast, map_prod, Matrix.map_apply]

/-- Ring homomorphisms commute with `pfaffian`. -/
theorem pfaffian_map {R S : Type*} [CommRing R] [CommRing S] {t : ℕ}
    (f : R →+* S) (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    pfaffian (A.map f) = f (pfaffian A) := by
  simp only [pfaffian, map_sum]
  exact Finset.sum_congr rfl fun σ _ => pfTerm_map f A σ.1

/-- Unordered edge set `pairSet σ` induced by `σ : Equiv.Perm (Fin (2 * t))`. -/
private def pairSet {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) :
    Finset (Sym2 (Fin (2 * t))) :=
  Finset.univ.image fun r : Fin t =>
    s(σ ⟨2 * r.1, by omega⟩, σ ⟨2 * r.1 + 1, by omega⟩)

/-- The `pairSet` map is injective on canonical permutations `PfPerm t`. -/
private theorem pairSet_injective {t : ℕ} {σ₁ σ₂ : PfPerm t}
    (h : pairSet σ₁.1 = pairSet σ₂.1) : σ₁ = σ₂ := by
  let minEnd (e : Sym2 (Fin (2 * t))) : Fin (2 * t) :=
    Sym2.lift ⟨fun a b => min a b, fun a b => min_comm a b⟩ e
  let maxEnd (e : Sym2 (Fin (2 * t))) : Fin (2 * t) :=
    Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩ e
  have hmin : ∀ (σ : PfPerm t) (r : Fin t),
      minEnd s(σ.1 ⟨2 * r.1, by omega⟩, σ.1 ⟨2 * r.1 + 1, by omega⟩) =
        σ.1 ⟨2 * r.1, by omega⟩ := fun σ r => min_eq_left (le_of_lt (σ.2.1 r))
  have hmax : ∀ (σ : PfPerm t) (r : Fin t),
      maxEnd s(σ.1 ⟨2 * r.1, by omega⟩, σ.1 ⟨2 * r.1 + 1, by omega⟩) =
        σ.1 ⟨2 * r.1 + 1, by omega⟩ := fun σ r => max_eq_right (le_of_lt (σ.2.1 r))
  let S₁ : Finset (Fin (2 * t)) :=
    Finset.univ.image (fun r : Fin t => σ₁.1 ⟨2 * r.1, by omega⟩)
  let S₂ : Finset (Fin (2 * t)) :=
    Finset.univ.image (fun r : Fin t => σ₂.1 ⟨2 * r.1, by omega⟩)
  have hS : S₁ = S₂ := by
    have heq := congrArg (Finset.image minEnd) h
    simp only [pairSet, Finset.image_image] at heq
    have hs₁ : (Finset.univ.image (fun r : Fin t =>
        minEnd s(σ₁.1 ⟨2 * r.1, by omega⟩, σ₁.1 ⟨2 * r.1 + 1, by omega⟩))) = S₁ :=
      Finset.image_congr fun r _ => hmin σ₁ r
    have hs₂ : (Finset.univ.image (fun r : Fin t =>
        minEnd s(σ₂.1 ⟨2 * r.1, by omega⟩, σ₂.1 ⟨2 * r.1 + 1, by omega⟩))) = S₂ :=
      Finset.image_congr fun r _ => hmin σ₂ r
    rw [← hs₁, ← hs₂]
    exact heq
  have hfst : ∀ r : Fin t, σ₁.1 ⟨2 * r.1, by omega⟩ = σ₂.1 ⟨2 * r.1, by omega⟩ := by
    have hinj₁ : Function.Injective (fun r : Fin t => σ₁.1 ⟨2 * r.1, by omega⟩) := by
      intro a b hab
      have heq := σ₁.1.injective hab
      ext; have := congrArg Fin.val heq; dsimp at this; omega
    have hinj₂ : Function.Injective (fun r : Fin t => σ₂.1 ⟨2 * r.1, by omega⟩) := by
      intro a b hab
      have heq := σ₂.1.injective hab
      ext; have := congrArg Fin.val heq; dsimp at this; omega
    have hsm₁ : StrictMono (fun r : Fin t => σ₁.1 ⟨2 * r.1, by omega⟩) := σ₁.2.2
    have hsm₂ : StrictMono (fun r : Fin t => σ₂.1 ⟨2 * r.1, by omega⟩) := σ₂.2.2
    have hcard₁ : S₁.card = t := by
      rw [Finset.card_image_of_injective _ hinj₁, Finset.card_univ, Fintype.card_fin]
    have hcard₂ : S₂.card = t := by
      rw [Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_fin]
    have horder : ∀ (σ : PfPerm t)
        (hc : (Finset.univ.image (fun r : Fin t => σ.1 ⟨2 * r.1, by omega⟩)).card = t)
        (r : Fin t),
        (Finset.univ.image (fun r : Fin t => σ.1 ⟨2 * r.1, by omega⟩)).orderEmbOfFin hc r =
          σ.1 ⟨2 * r.1, by omega⟩ := by
      intro σ hc r
      have hsm : StrictMono (fun r : Fin t => σ.1 ⟨2 * r.1, by omega⟩) :=
        fun a b hab => σ.2.2 a b hab
      let emb := (Finset.univ.image (fun r : Fin t => σ.1 ⟨2 * r.1, by omega⟩)).orderEmbOfFin hc
      let f : Fin t ↪o Fin (2 * t) := OrderEmbedding.ofStrictMono _ hsm
      have hf_range : Set.range f =
          (Finset.univ.image (fun r : Fin t => σ.1 ⟨2 * r.1, by omega⟩) : Set (Fin (2 * t))) := by
        ext y; simp [f]
      have hemb_range : Set.range emb =
          (Finset.univ.image (fun r : Fin t => σ.1 ⟨2 * r.1, by omega⟩) : Set (Fin (2 * t))) := by
        ext y; simp [emb]
      have hord_eq : emb = f := OrderEmbedding.eq_of_range_eq (hemb_range.trans hf_range.symm)
      exact congrArg (fun g : Fin t ↪o Fin (2 * t) => g r) hord_eq
    have hord_eq_of_eq : ∀ (A B : Finset (Fin (2 * t))) (hAB : A = B)
        (hA : A.card = t) (hB : B.card = t) (r : Fin t),
        A.orderEmbOfFin hA r = B.orderEmbOfFin hB r := by
      rintro _ _ rfl _ _ r; rfl
    intro r
    have h1 := horder σ₁ hcard₁ r
    have h2 := horder σ₂ hcard₂ r
    rw [← h1, ← h2]
    exact hord_eq_of_eq S₁ S₂ hS hcard₁ hcard₂ r
  have hsnd : ∀ r : Fin t, σ₁.1 ⟨2 * r.1 + 1, by omega⟩ = σ₂.1 ⟨2 * r.1 + 1, by omega⟩ := by
    intro r
    have hmem : s(σ₁.1 ⟨2 * r.1, by omega⟩, σ₁.1 ⟨2 * r.1 + 1, by omega⟩) ∈ pairSet σ₂.1 := by
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    rw [pairSet, Finset.mem_image] at hmem
    obtain ⟨r', _, hr'⟩ := hmem
    have hmin_eq := congrArg minEnd hr'
    rw [hmin σ₂ r', hmin σ₁ r, hfst r] at hmin_eq
    have hr_eq : r' = r := by
      have heq := σ₂.1.injective hmin_eq
      ext
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    rw [hr_eq] at hr'
    have hmax_eq := congrArg maxEnd hr'
    rw [hmax σ₂ r, hmax σ₁ r] at hmax_eq
    exact hmax_eq.symm
  apply Subtype.ext
  ext x'
  have hxlt : x'.1 < 2 * t := x'.2
  by_cases hp : x'.1 % 2 = 0
  · have hidx : x' = ⟨2 * (x'.1 / 2), by omega⟩ := by ext; dsimp; omega
    rw [hidx]
    exact congrArg Fin.val (hfst ⟨x'.1 / 2, by omega⟩)
  · have hidx : x' = ⟨2 * (x'.1 / 2) + 1, by omega⟩ := by ext; dsimp; omega
    rw [hidx]
    exact congrArg Fin.val (hsnd ⟨x'.1 / 2, by omega⟩)

/-- Swapping the two entries of pair `r` preserves `pfTerm A σ` for alternating `A`. -/
private theorem pfTerm_mul_pairFlip {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (σ : Equiv.Perm (Fin (2 * t))) (r : Fin t) :
    pfTerm A (σ * Equiv.swap ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩) = pfTerm A σ := by
  let a : Fin (2 * t) := ⟨2 * r.1, by omega⟩
  let b : Fin (2 * t) := ⟨2 * r.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  unfold pfTerm
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  rw [← Finset.mul_prod_erase Finset.univ (fun s : Fin t =>
    A (σ ⟨2 * s.1, by omega⟩) (σ ⟨2 * s.1 + 1, by omega⟩)) (Finset.mem_univ r)]
  have hprod_rest :
      (∏ s ∈ Finset.univ.erase r,
        A ((σ * Equiv.swap a b) ⟨2 * s.1, by omega⟩)
          ((σ * Equiv.swap a b) ⟨2 * s.1 + 1, by omega⟩)) =
      ∏ s ∈ Finset.univ.erase r, A (σ ⟨2 * s.1, by omega⟩) (σ ⟨2 * s.1 + 1, by omega⟩) := by
    refine Finset.prod_congr rfl fun s hs => ?_
    have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
    have hsne : s.1 ≠ r.1 := fun h => hsr (Fin.ext h)
    have h1a : (⟨2 * s.1, by omega⟩ : Fin (2 * t)) ≠ a := by
      intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
    have h1b : (⟨2 * s.1, by omega⟩ : Fin (2 * t)) ≠ b := by
      intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    have h2a : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * t)) ≠ a := by
      intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
    have h2b : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * t)) ≠ b := by
      intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1a h1b,
      Equiv.swap_apply_of_ne_of_ne h2a h2b]
  have hr_term :
      A ((σ * Equiv.swap a b) ⟨2 * r.1, by omega⟩) ((σ * Equiv.swap a b) ⟨2 * r.1 + 1, by omega⟩) =
        -A (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) := by
    change A (σ (Equiv.swap a b a)) (σ (Equiv.swap a b b)) = -A (σ a) (σ b)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hA.2 (σ b) (σ a)
  rw [hprod_rest, hr_term]
  simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
  ring

/-- Lifting a pair-permutation `π : Equiv.Perm (Fin t)` to `Fin (2 * t)`. -/
private def liftPairPerm {t : ℕ} (π : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (2 * t)) where
  toFun x := ⟨2 * (π ⟨x.1 / 2, by omega⟩).1 + x.1 % 2, by omega⟩
  invFun x := ⟨2 * (π.symm ⟨x.1 / 2, by omega⟩).1 + x.1 % 2, by omega⟩
  left_inv x := by
    ext
    have h1 : (2 * (π ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) / 2 =
        (π ⟨x.1 / 2, by omega⟩).1 := by omega
    have h2 : (2 * (π ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
    simp only [h1, h2]
    have heq : (⟨(π ⟨x.1 / 2, by omega⟩).1, (π ⟨x.1 / 2, by omega⟩).2⟩ : Fin t) =
        π ⟨x.1 / 2, by omega⟩ := rfl
    rw [heq, Equiv.symm_apply_apply]
    dsimp
    omega
  right_inv x := by
    ext
    have h1 : (2 * (π.symm ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) / 2 =
        (π.symm ⟨x.1 / 2, by omega⟩).1 := by omega
    have h2 : (2 * (π.symm ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
    simp only [h1, h2]
    have heq : (⟨(π.symm ⟨x.1 / 2, by omega⟩).1, (π.symm ⟨x.1 / 2, by omega⟩).2⟩ : Fin t) =
        π.symm ⟨x.1 / 2, by omega⟩ := rfl
    rw [heq, Equiv.apply_symm_apply]
    dsimp
    omega

private theorem liftPairPerm_mul {t : ℕ} (π₁ π₂ : Equiv.Perm (Fin t)) :
    liftPairPerm (π₁ * π₂) = liftPairPerm π₁ * liftPairPerm π₂ := by
  ext x
  simp only [liftPairPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
  have h1 : (2 * (π₂ ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) / 2 =
      (π₂ ⟨x.1 / 2, by omega⟩).1 := by omega
  have h2 : (2 * (π₂ ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
  simp only [h1, h2, Fin.eta]

private theorem liftPairPerm_one {t : ℕ} :
    liftPairPerm (1 : Equiv.Perm (Fin t)) = 1 := by
  ext x
  simp [liftPairPerm]
  omega

private theorem liftPairPerm_swap {t : ℕ} {a b : Fin t} (hab : a ≠ b) :
    liftPairPerm (Equiv.swap a b) =
      Equiv.swap ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩ *
      Equiv.swap ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ := by
  ext x
  have hxlt : x.1 < 2 * t := x.2
  have halt : a.1 < t := a.2
  have hblt : b.1 < t := b.2
  simp only [liftPairPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
  let q : Fin t := ⟨x.1 / 2, by omega⟩
  have hqval : q.1 = x.1 / 2 := rfl
  by_cases hqa : q = a
  · have hqb : q ≠ b := hqa ▸ hab
    have hqa' : x.1 / 2 = a.1 := congrArg Fin.val hqa
    rw [show (⟨x.1 / 2, by omega⟩ : Fin t) = q from rfl, hqa, Equiv.swap_apply_left]
    by_cases hm : x.1 % 2 = 0
    · have hx : x = ⟨2 * a.1, by omega⟩ := by ext; dsimp; omega
      rw [hx]
      have hne1 : (⟨2 * a.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * a.1 + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have hne2 : (⟨2 * a.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left]
      dsimp; omega
    · have hx : x = ⟨2 * a.1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [hx, Equiv.swap_apply_left]
      have hne1 : (⟨2 * b.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * a.1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have hne2 : (⟨2 * b.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * b.1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      dsimp; omega
  · by_cases hqb : q = b
    · have hqb' : x.1 / 2 = b.1 := congrArg Fin.val hqb
      rw [show (⟨x.1 / 2, by omega⟩ : Fin t) = q from rfl, hqb, Equiv.swap_apply_right]
      by_cases hm : x.1 % 2 = 0
      · have hx : x = ⟨2 * b.1, by omega⟩ := by ext; dsimp; omega
        rw [hx]
        have hne1 : (⟨2 * b.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * a.1 + 1, by omega⟩ := by
          intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
        have hne2 : (⟨2 * b.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
          intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
        dsimp; omega
      · have hx : x = ⟨2 * b.1 + 1, by omega⟩ := by ext; dsimp; omega
        rw [hx, Equiv.swap_apply_right]
        have hne1 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * a.1, by omega⟩ := by
          intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
        have hne2 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * b.1, by omega⟩ := by
          intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        dsimp; omega
    · rw [show (⟨x.1 / 2, by omega⟩ : Fin t) = q from rfl, Equiv.swap_apply_of_ne_of_ne hqa hqb]
      have hne1 : x ≠ ⟨2 * a.1 + 1, by omega⟩ := by
        intro h; apply hqa; ext; have h1 := congrArg Fin.val h; dsimp at h1; rw [hqval, h1]; omega
      have hne2 : x ≠ ⟨2 * b.1 + 1, by omega⟩ := by
        intro h; apply hqb; ext; have h1 := congrArg Fin.val h; dsimp at h1; rw [hqval, h1]; omega
      have hne3 : x ≠ ⟨2 * a.1, by omega⟩ := by
        intro h; apply hqa; ext; have h1 := congrArg Fin.val h; dsimp at h1; rw [hqval, h1]; omega
      have hne4 : x ≠ ⟨2 * b.1, by omega⟩ := by
        intro h; apply hqb; ext; have h1 := congrArg Fin.val h; dsimp at h1; rw [hqval, h1]; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      dsimp [q]; omega

private theorem sign_liftPairPerm {t : ℕ} (π : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (liftPairPerm π) = 1 := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [liftPairPerm_one, Equiv.Perm.sign_one]
  | swap_mul f a b hab ih =>
      have halt : a.1 < t := a.2
      have hblt : b.1 < t := b.2
      rw [liftPairPerm_mul, Equiv.Perm.sign_mul, ih, mul_one, liftPairPerm_swap hab,
        Equiv.Perm.sign_mul]
      have h0 : (⟨2 * a.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * b.1, by omega⟩ := by
        intro h; apply hab; ext; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h1 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
        intro h; apply hab; ext; have h1 := congrArg Fin.val h; dsimp at h1; omega
      rw [Equiv.Perm.sign_swap h0, Equiv.Perm.sign_swap h1]
      decide

private theorem pfTerm_mul_liftPairPerm {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R)
    (σ : Equiv.Perm (Fin (2 * t))) (π : Equiv.Perm (Fin t)) :
    pfTerm A (σ * liftPairPerm π) = pfTerm A σ := by
  unfold pfTerm
  rw [Equiv.Perm.sign_mul, sign_liftPairPerm π, mul_one]
  congr 1
  refine Fintype.prod_equiv π _ _ fun r => ?_
  have hrlt : r.1 < t := r.2
  have hprlt : (π r).1 < t := (π r).2
  have h1 : (liftPairPerm π) ⟨2 * r.1, by omega⟩ = ⟨2 * (π r).1, by omega⟩ := by
    ext
    simp only [liftPairPerm, Equiv.coe_fn_mk]
    have hm : (2 * r.1) % 2 = 0 := by omega
    simp [hm]
  have h2 : (liftPairPerm π) ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (π r).1 + 1, by omega⟩ := by
    ext
    simp only [liftPairPerm, Equiv.coe_fn_mk]
    have hdiv : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin t) = r := by ext; dsimp; omega
    simp [hdiv]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]

private theorem pairSet_mul_pairFlip {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (r : Fin t) :
    pairSet (σ * Equiv.swap ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩) = pairSet σ := by
  have hrlt : r.1 < t := r.2
  ext e
  simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    have hslt : s.1 < t := s.2
    refine ⟨s, ?_⟩
    by_cases hs : s = r
    · subst hs
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact Sym2.eq_swap
    · have hsr : s.1 ≠ r.1 := fun h => hs (Fin.ext h)
      have h1a : (⟨2 * s.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h1b : (⟨2 * s.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h2a : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h2b : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      simp [Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_of_ne_of_ne h2a h2b]
  · rintro ⟨s, rfl⟩
    have hslt : s.1 < t := s.2
    refine ⟨s, ?_⟩
    by_cases hs : s = r
    · subst hs
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact Sym2.eq_swap
    · have hsr : s.1 ≠ r.1 := fun h => hs (Fin.ext h)
      have h1a : (⟨2 * s.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h1b : (⟨2 * s.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h2a : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      have h2b : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      simp [Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_of_ne_of_ne h2a h2b]

private theorem pairSet_mul_liftPairPerm {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (π : Equiv.Perm (Fin t)) :
    pairSet (σ * liftPairPerm π) = pairSet σ := by
  ext e
  simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    have hrlt : r.1 < t := r.2
    have hprlt : (π r).1 < t := (π r).2
    refine ⟨π r, ?_⟩
    have h1 : (liftPairPerm π) ⟨2 * r.1, by omega⟩ = ⟨2 * (π r).1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hm : (2 * r.1) % 2 = 0 := by omega
      simp [hm]
    have h2 : (liftPairPerm π) ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (π r).1 + 1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hdiv : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin t) = r := by ext; dsimp; omega
      simp [hdiv]
    simp [h1, h2]
  · rintro ⟨r, rfl⟩
    have hrlt : r.1 < t := r.2
    have hprlt : (π.symm r).1 < t := (π.symm r).2
    refine ⟨π.symm r, ?_⟩
    have h1 : (liftPairPerm π) ⟨2 * (π.symm r).1, by omega⟩ = ⟨2 * r.1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hm : (2 * (π.symm r).1) % 2 = 0 := by omega
      simp [hm]
    have h2 : (liftPairPerm π) ⟨2 * (π.symm r).1 + 1, by omega⟩ = ⟨2 * r.1 + 1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hdiv : (⟨(2 * (π.symm r).1 + 1) / 2, by omega⟩ : Fin t) = π.symm r := by
        ext; dsimp; omega
      simp [hdiv]
    simp [h1, h2]

/-- Recursively orient pairs `0..k-1` so `σ (2r) < σ (2r + 1)`. -/
private def orientPairsAux {t : ℕ} : ℕ → Equiv.Perm (Fin (2 * t)) → Equiv.Perm (Fin (2 * t))
  | 0, σ => σ
  | k + 1, σ =>
      let σ' := orientPairsAux k σ
      if hk : k < t then
        if σ' ⟨2 * k + 1, by omega⟩ < σ' ⟨2 * k, by omega⟩ then
          σ' * Equiv.swap ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩
        else σ'
      else σ'

private theorem orientPairsAux_pfTerm {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (k : ℕ) (σ : Equiv.Perm (Fin (2 * t))) :
    pfTerm A (orientPairsAux k σ) = pfTerm A σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [orientPairsAux]
      split_ifs with hk hlt
      · exact (pfTerm_mul_pairFlip hA _ ⟨k, hk⟩).trans ih
      · exact ih
      · exact ih

private theorem orientPairsAux_pairSet {t : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin (2 * t))) :
    pairSet (orientPairsAux k σ) = pairSet σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [orientPairsAux]
      split_ifs with hk hlt
      · exact (pairSet_mul_pairFlip _ ⟨k, hk⟩).trans ih
      · exact ih
      · exact ih

private theorem orientPairsAux_lt {t : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin (2 * t))) :
    ∀ r : Fin t, r.1 < k →
      (orientPairsAux k σ) ⟨2 * r.1, by omega⟩ < (orientPairsAux k σ) ⟨2 * r.1 + 1, by omega⟩ := by
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
      intro r hr
      have hrlt : r.1 < t := r.2
      simp only [orientPairsAux]
      by_cases hrk : r.1 < k
      · have hprev := ih r hrk
        split_ifs with hk hlt
        · have hne1 : (⟨2 * r.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * k, by omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
          have hne2 : (⟨2 * r.1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * k + 1, by omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
          have hne3 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * k, by omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
          have hne4 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * k + 1, by omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
          simpa [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
            using hprev
        · exact hprev
        · exact hprev
      · have hr_eq : r.1 = k := by omega
        have hk : k < t := hr_eq ▸ r.2
        simp only [hk, ↓reduceDIte]
        have hidx0 : (⟨2 * r.1, by omega⟩ : Fin (2 * t)) = ⟨2 * k, by omega⟩ := by ext; dsimp; omega
        have hidx1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * t)) = ⟨2 * k + 1, by omega⟩ := by
          ext; dsimp; omega
        split_ifs with hlt
        · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hidx0, hidx1,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact hlt
        · have hne : (orientPairsAux k σ) ⟨2 * k, by omega⟩ ≠
              (orientPairsAux k σ) ⟨2 * k + 1, by omega⟩ := by
            intro h
            have heq := (orientPairsAux k σ).injective h
            have h1 := congrArg Fin.val heq
            dsimp at h1
            omega
          rw [hidx0, hidx1]
          exact lt_of_le_of_ne (not_lt.mp hlt) hne

/- Canonize any permutation `σ : Equiv.Perm (Fin (2 * t))` into a canonical `PfPerm t`
preserving its unordered pair set and `pfTerm A σ`. -/
private noncomputable def canonizePerm {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) : PfPerm t := by
  classical
  let σ₁ := orientPairsAux t σ
  let f : Fin t → Fin (2 * t) := fun r => σ₁ ⟨2 * r.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have heq := σ₁.injective hab
    ext; have h1 := congrArg Fin.val heq; dsimp at h1; omega
  let S : Finset (Fin (2 * t)) := Finset.univ.image f
  have hS : S.card = t := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin t ↪o Fin (2 * t) := S.orderEmbOfFin hS
  have hex : ∀ r : Fin t, ∃ r' : Fin t, f r' = emb r := by
    intro r
    have hmem : emb r ∈ S := Finset.orderEmbOfFin_mem S hS r
    exact Finset.mem_image.mp hmem |>.imp fun r' hr' => hr'.2
  let g : Fin t → Fin t := fun r => Classical.choose (hex r)
  have hg_spec : ∀ r, f (g r) = emb r := fun r => Classical.choose_spec (hex r)
  have hg_inj : Function.Injective g := by
    intro a b hab
    apply emb.injective
    rw [← hg_spec a, ← hg_spec b, hab]
  let π : Equiv.Perm (Fin t) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ₁ * liftPairPerm π, ?_, ?_⟩
  · intro r
    have hrlt : r.1 < t := r.2
    have hprlt : (π r).1 < t := (π r).2
    have h1 : (liftPairPerm π) ⟨2 * r.1, by omega⟩ = ⟨2 * (π r).1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hm : (2 * r.1) % 2 = 0 := by omega
      simp [hm]
    have h2 : (liftPairPerm π) ⟨2 * r.1 + 1, by omega⟩ = ⟨2 * (π r).1 + 1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hdiv : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin t) = r := by ext; dsimp; omega
      simp [hdiv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
    exact orientPairsAux_lt t σ (π r) (π r).2
  · intro r s hrs
    have hrlt : r.1 < t := r.2
    have hslt : s.1 < t := s.2
    have hprlt : (π r).1 < t := (π r).2
    have hpslt : (π s).1 < t := (π s).2
    have h1 : (liftPairPerm π) ⟨2 * r.1, by omega⟩ = ⟨2 * (π r).1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hm : (2 * r.1) % 2 = 0 := by omega
      simp [hm]
    have h2 : (liftPairPerm π) ⟨2 * s.1, by omega⟩ = ⟨2 * (π s).1, by omega⟩ := by
      ext
      simp only [liftPairPerm, Equiv.coe_fn_mk]
      have hm : (2 * s.1) % 2 = 0 := by omega
      simp [hm]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
    change f (g r) < f (g s)
    rw [hg_spec r, hg_spec s]
    exact emb.strictMono hrs

private theorem canonizePerm_pfTerm {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (σ : Equiv.Perm (Fin (2 * t))) :
    pfTerm A (canonizePerm σ).1 = pfTerm A σ := by
  dsimp [canonizePerm]
  rw [pfTerm_mul_liftPairPerm, orientPairsAux_pfTerm hA]

private theorem canonizePerm_pairSet {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) :
    pairSet (canonizePerm σ).1 = pairSet σ := by
  dsimp [canonizePerm]
  rw [pairSet_mul_liftPairPerm, orientPairsAux_pairSet]

/-- Swapping two indices `p ≠ q` negates the Pfaffian of an alternating matrix over any
commutative ring. -/
theorem pfaffian_submatrix_swap {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    {p q : Fin (2 * t)} (hpq : p ≠ q) :
    pfaffian (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian A := by
  classical
  let τ : Equiv.Perm (Fin (2 * t)) := Equiv.swap p q
  let φ : PfPerm t → PfPerm t := fun σ => canonizePerm (τ * σ.1)
  have hφ_inv : ∀ σ : PfPerm t, φ (φ σ) = σ := by
    intro σ
    apply pairSet_injective
    have h1 : pairSet (φ σ).1 = (pairSet σ.1).image (Sym2.map τ) := by
      rw [canonizePerm_pairSet]
      ext e
      simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨s(σ.1 ⟨2 * r.1, by omega⟩, σ.1 ⟨2 * r.1 + 1, by omega⟩), ⟨r, rfl⟩, rfl⟩
      · rintro ⟨e', ⟨r, rfl⟩, rfl⟩
        exact ⟨r, rfl⟩
    have h2 : pairSet (φ (φ σ)).1 = (pairSet (φ σ).1).image (Sym2.map τ) := by
      rw [canonizePerm_pairSet]
      ext e
      simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨s((φ σ).1 ⟨2 * r.1, by omega⟩, (φ σ).1 ⟨2 * r.1 + 1, by omega⟩), ⟨r, rfl⟩, rfl⟩
      · rintro ⟨e', ⟨r, rfl⟩, rfl⟩
        exact ⟨r, rfl⟩
    rw [h2, h1, Finset.image_image]
    have hid : (Sym2.map τ ∘ Sym2.map τ : Sym2 (Fin (2 * t)) → Sym2 (Fin (2 * t))) = id := by
      funext e
      simp only [Function.comp_apply, Sym2.map_map, id_eq]
      have hτ2 : (fun x => τ (τ x)) = fun x => x := funext fun x => Equiv.swap_apply_self p q x
      rw [hτ2]
      exact congrFun Sym2.map_id' e
    rw [hid, Finset.image_id]
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun b => ⟨φ b, hφ_inv b⟩⟩
    calc a = φ (φ a) := (hφ_inv a).symm
      _ = φ (φ b) := by rw [hab]
      _ = b := hφ_inv b
  have hterm : ∀ σ : PfPerm t,
      pfTerm (A.submatrix τ τ) σ.1 = -pfTerm A (φ σ).1 := by
    intro σ
    rw [canonizePerm_pfTerm hA]
    unfold pfTerm
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hpq]
    simp only [Matrix.submatrix_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring
  unfold pfaffian
  calc ∑ σ : PfPerm t, pfTerm (A.submatrix τ τ) σ.1
      = ∑ σ : PfPerm t, -pfTerm A (φ σ).1 := Finset.sum_congr rfl fun σ _ => hterm σ
    _ = -∑ σ : PfPerm t, pfTerm A (φ σ).1 := by simp only [Finset.sum_neg_distrib]
    _ = -∑ σ : PfPerm t, pfTerm A σ.1 := by
          congr 1
          exact Fintype.sum_bijective φ hbij _ _ fun _ => rfl

/-- If two rows/columns `p ≠ q` are identified by `ψ : Fin (2 * t) → Fin (2 * t)`, then
`pfaffian (A.submatrix ψ ψ) = 0` over any field of characteristic `≠ 2`. -/
private theorem pfaffian_submatrix_eq_zero_of_swap {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {t : ℕ} {A : Matrix (Fin (2 * t)) (Fin (2 * t)) K} (hA : IsAlternating A)
    (ψ : Fin (2 * t) → Fin (2 * t)) {p q : Fin (2 * t)} (hpq : p ≠ q)
    (hψ : ∀ x, ψ (Equiv.swap p q x) = ψ x) :
    pfaffian (A.submatrix ψ ψ) = 0 := by
  let B := A.submatrix ψ ψ
  have hB : IsAlternating B := hA.submatrix ψ
  have hB_swap : B.submatrix (Equiv.swap p q) (Equiv.swap p q) = B := by
    ext i j
    simp [B, hψ i, hψ j]
  have hneg := pfaffian_submatrix_swap hB hpq
  rw [hB_swap] at hneg
  have h2pf : (2 : K) * pfaffian B = 0 := by
    calc (2 : K) * pfaffian B = pfaffian B + pfaffian B := two_mul _
      _ = pfaffian B + (-pfaffian B) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2pf).resolve_left h2

/-- Congruence by a transvection `T := Matrix.transvection p q c` (`p ≠ q`) preserves the
Pfaffian of an alternating matrix over any field of characteristic `≠ 2`. -/
private theorem pfaffian_transvection {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) K} (hA : IsAlternating A)
    {p q : Fin (2 * t)} (hpq : p ≠ q) (c : K) :
    pfaffian ((Matrix.transvection p q c)ᵀ * A * Matrix.transvection p q c) = pfaffian A := by
  let ψ : Fin (2 * t) → Fin (2 * t) := fun x => if x = q then p else x
  have hψ : ∀ x, ψ (Equiv.swap p q x) = ψ x := by
    intro x
    by_cases hxp : x = p
    · subst hxp; simp [ψ]
    · by_cases hxq : x = q
      · subst hxq; simp [ψ]
      · simp [ψ, Equiv.swap_apply_of_ne_of_ne hxp hxq, hxq]
  let B : Matrix (Fin (2 * t)) (Fin (2 * t)) K := A.submatrix ψ ψ
  have hB0 : pfaffian B = 0 := pfaffian_submatrix_eq_zero_of_swap h2 hA ψ hpq hψ
  let M : Matrix (Fin (2 * t)) (Fin (2 * t)) K :=
    (Matrix.transvection p q c)ᵀ * A * Matrix.transvection p q c
  have hM_entry : ∀ i j, M i j =
      A i j + (if i = q then c * A p j else 0) + (if j = q then c * A i p else 0) := by
    intro i j
    have hT : ∀ r s : Fin (2 * t),
        Matrix.transvection p q c r s = (if r = s then 1 else 0) + (if p = r ∧ q = s then c else 0) := by
      intro r s
      simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    have hcol : ∀ u : Fin (2 * t),
        (∑ k : Fin (2 * t), Matrix.transvection p q c k i * A k u) =
          A i u + (if i = q then c * A p u else 0) := by
      intro u
      have hsum : (∑ k : Fin (2 * t), Matrix.transvection p q c k i * A k u) =
          ∑ k : Fin (2 * t), ((if k = i then A k u else 0) +
            (if p = k ∧ q = i then c * A k u else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hT k i]
        split_ifs <;> ring
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun k => A k u)]
      simp only [Finset.mem_univ, ↓reduceIte, add_right_inj]
      by_cases hiq : i = q
      · simp [hiq]
      · simp only [hiq, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ => by
          rw [ite_eq_right_iff]
          intro hk
          exact absurd hk.2.symm hiq
    simp_rw [hcol]
    have hright :
        (∑ u : Fin (2 * t), (A i u + (if i = q then c * A p u else 0)) *
          Matrix.transvection p q c u j) =
          (A i j + (if i = q then c * A p j else 0)) +
            (if j = q then c * (A i p + (if i = q then c * A p p else 0)) else 0) := by
      have hsum :
          (∑ u : Fin (2 * t), (A i u + (if i = q then c * A p u else 0)) *
            Matrix.transvection p q c u j) =
          ∑ u : Fin (2 * t),
            ((if u = j then A i u + (if i = q then c * A p u else 0) else 0) +
              (if p = u ∧ q = j then c * (A i u + (if i = q then c * A p u else 0)) else 0)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hT u j]
        split_ifs <;> ring
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte, add_right_inj]
      by_cases hjq : j = q
      · simp [hjq, eq_comm]
      · simp only [hjq, ↓reduceIte]
        exact Finset.sum_eq_zero fun u _ => by
          rw [ite_eq_right_iff]
          intro hu
          exact absurd hu.2.symm hjq
    rw [hright]
    rw [hA.1 p]
    simp
  have hterm : ∀ σ : PfPerm t, pfTerm M σ.1 = pfTerm A σ.1 + c * pfTerm B σ.1 := by
    intro σ
    cases t with
    | zero => exact False.elim (Fin.elim0 p)
    | succ t' =>
        let kq : Fin (2 * (t' + 1)) := σ.1.symm q
        let r₀ : Fin (t' + 1) := ⟨kq.1 / 2, by omega⟩
        have hq_in_r0 : σ.1 ⟨2 * r₀.1, by omega⟩ = q ∨ σ.1 ⟨2 * r₀.1 + 1, by omega⟩ = q := by
          have hk : kq = ⟨2 * r₀.1, by omega⟩ ∨ kq = ⟨2 * r₀.1 + 1, by omega⟩ := by
            by_cases hm : kq.1 % 2 = 0
            · left; ext; dsimp [r₀]; omega
            · right; ext; dsimp [r₀]; omega
          rcases hk with h0 | h1
          · left; rw [← h0]; simp [kq]
          · right; rw [← h1]; simp [kq]
        have hnot_q : ∀ r : Fin (t' + 1), r ≠ r₀ →
            σ.1 ⟨2 * r.1, by omega⟩ ≠ q ∧ σ.1 ⟨2 * r.1 + 1, by omega⟩ ≠ q := by
          intro r hr
          constructor <;> intro heq <;> apply hr <;> ext
          · have hkeq : (⟨2 * r.1, by omega⟩ : Fin (2 * (t' + 1))) = kq := by
              apply σ.1.injective; simpa [kq] using heq
            have hkval : 2 * r.1 = kq.1 := by simpa using congrArg Fin.val hkeq
            dsimp [r₀]; omega
          · have hkeq : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * (t' + 1))) = kq := by
              apply σ.1.injective; simpa [kq] using heq
            have hkval : 2 * r.1 + 1 = kq.1 := by simpa using congrArg Fin.val hkeq
            dsimp [r₀]; omega
        have hprod_rest : ∀ (N : Matrix (Fin (2 * (t' + 1))) (Fin (2 * (t' + 1))) K),
            (∀ r : Fin (t' + 1), r ≠ r₀ →
              N (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) =
                A (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩)) →
            (∏ r : Fin (t' + 1), N (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩)) =
              N (σ.1 ⟨2 * r₀.1, by omega⟩) (σ.1 ⟨2 * r₀.1 + 1, by omega⟩) *
              ∏ r ∈ Finset.univ.erase r₀,
                A (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) := by
          intro N hN
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          congr 1
          refine Finset.prod_congr rfl fun r hr => hN r (Finset.mem_erase.mp hr).1
        have hM_rest : ∀ r ≠ r₀,
            M (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) =
              A (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) := by
          intro r hr
          obtain ⟨h1, h2⟩ := hnot_q r hr
          simp only [hM_entry, h1, h2, ↓reduceIte, add_zero]
        have hB_rest : ∀ r ≠ r₀,
            B (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) =
              A (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) := by
          intro r hr
          obtain ⟨h1, h2⟩ := hnot_q r hr
          simp [B, ψ, h1, h2]
        have hr0_eq :
            M (σ.1 ⟨2 * r₀.1, by omega⟩) (σ.1 ⟨2 * r₀.1 + 1, by omega⟩) =
              A (σ.1 ⟨2 * r₀.1, by omega⟩) (σ.1 ⟨2 * r₀.1 + 1, by omega⟩) +
              c * B (σ.1 ⟨2 * r₀.1, by omega⟩) (σ.1 ⟨2 * r₀.1 + 1, by omega⟩) := by
          have hne_pair : σ.1 ⟨2 * r₀.1, by omega⟩ ≠ σ.1 ⟨2 * r₀.1 + 1, by omega⟩ :=
            ne_of_lt (σ.2.1 r₀)
          rcases hq_in_r0 with hq0 | hq1
          · have hq1_ne : σ.1 ⟨2 * r₀.1 + 1, by omega⟩ ≠ q :=
              fun heq => hne_pair (hq0.trans heq.symm)
            simp only [hM_entry, hq0, hq1_ne, ↓reduceIte, add_zero]
            simp [B, ψ, hq1_ne]
          · have hq0_ne : σ.1 ⟨2 * r₀.1, by omega⟩ ≠ q :=
              fun heq => hne_pair (heq.trans hq1.symm)
            simp only [hM_entry, hq0_ne, hq1, ↓reduceIte, add_zero]
            simp [B, ψ, hq0_ne]
        unfold pfTerm
        rw [hprod_rest M hM_rest, hprod_rest A (fun _ _ => rfl), hprod_rest B hB_rest, hr0_eq]
        ring
  unfold pfaffian
  have hsum : (∑ σ : PfPerm t, pfTerm M σ.1) =
      ∑ σ : PfPerm t, (pfTerm A σ.1 + c * pfTerm B σ.1) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  change pfaffian A + c * pfaffian B = pfaffian A
  rw [hB0, mul_zero, add_zero]

/-- Congruence by a diagonal matrix scales the Pfaffian by `∏ i, d i`. -/
private theorem pfaffian_diagonal {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (d : Fin (2 * t) → R) :
    pfaffian ((Matrix.diagonal d)ᵀ * A * Matrix.diagonal d) = (∏ i, d i) * pfaffian A := by
  have hM : (Matrix.diagonal d)ᵀ * A * Matrix.diagonal d =
      Matrix.of (fun i j => d i * A i j * d j) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  rw [hM]
  unfold pfaffian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold pfTerm
  have hprod_d : (∏ i : Fin (2 * t), d i) =
      ∏ r : Fin t, d (σ.1 ⟨2 * r.1, by omega⟩) * d (σ.1 ⟨2 * r.1 + 1, by omega⟩) := by
    rw [← Fintype.prod_equiv σ.1 _ _ (fun _ => rfl)]
    let e : Fin t × Fin 2 ≃ Fin (2 * t) :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun x => (⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by omega⟩)
        left_inv := fun ⟨r, k⟩ => by ext <;> dsimp <;> omega
        right_inv := fun x => by ext; dsimp; omega }
    rw [← Fintype.prod_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod_d]
  have hprod_A :
      (∏ r : Fin t, (Matrix.of fun i j => d i * A i j * d j)
        (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩)) =
      (∏ r : Fin t, d (σ.1 ⟨2 * r.1, by omega⟩) * d (σ.1 ⟨2 * r.1 + 1, by omega⟩)) *
        ∏ r : Fin t, A (σ.1 ⟨2 * r.1, by omega⟩) (σ.1 ⟨2 * r.1 + 1, by omega⟩) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Matrix.of_apply]
    ring
  rw [hprod_A]
  ring

/-- Canonical `J₂ ⊕ B` block alternating matrix of size `2 * (t + 1)`. -/
private def j2Block {R : Type*} [CommRing R] {t : ℕ}
    (B : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    Matrix (Fin (2 * (t + 1))) (Fin (2 * (t + 1))) R :=
  Matrix.of fun i j =>
    if i.1 = 0 then (if j.1 = 1 then 1 else 0)
    else if i.1 = 1 then (if j.1 = 0 then -1 else 0)
    else if h : 2 ≤ i.1 ∧ 2 ≤ j.1 then B ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
    else 0

private theorem j2Block_det {R : Type*} [CommRing R] {t : ℕ}
    (B : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    (j2Block B).det = B.det := by
  have hmod : (1 : ℕ) < 2 * t + 2 := by omega
  have hrow0 : ∀ j : Fin (2 * t + 2), j ≠ ⟨1, by omega⟩ → j2Block B 0 j = 0 := by
    intro j hj
    have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
    simp [j2Block, hj1]
  have hsum0 : (∑ j : Fin (2 * t + 2), (-1) ^ (j : ℕ) * j2Block B 0 j *
      ((j2Block B).submatrix Fin.succ j.succAbove).det) =
      (-1) ^ (1 : ℕ) * j2Block B 0 ⟨1, by omega⟩ *
        ((j2Block B).submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩)).det := by
    refine Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * t + 2)) ?_ ?_
    · intro j _ hj1
      rw [hrow0 j hj1]
      simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h01 : j2Block B 0 ⟨1, by omega⟩ = 1 := by
    simp [j2Block, Nat.mod_eq_of_lt (show 1 < 2 * (t + 1) by omega)]
  let M1 := (j2Block B).submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩)
  have hrow1 : ∀ j : Fin (2 * t + 1), j ≠ 0 → M1 0 j = 0 := by
    intro j hj
    have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    have hsucc : (Fin.succAbove (⟨1, by omega⟩ : Fin (2 * t + 2)) j) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.succAbove, Fin.val_zero] at hv
      split_ifs at hv with hlt
      · have hjlt : j.1 < 1 := Fin.lt_def.mp hlt
        omega
      · dsimp at hv; omega
    simp only [M1, Matrix.submatrix_apply, Fin.succ_zero_eq_one, j2Block, Matrix.of_apply]
    have hmod' : (1 : ℕ) < 2 * (t + 1) := by omega
    have h1val : ((1 : Fin (2 * t + 2)) : ℕ) = 1 := Nat.mod_eq_of_lt hmod'
    have hne0 : ((⟨1, hmod⟩ : Fin (2 * t + 2)).succAbove j).1 ≠ 0 :=
      fun h => hsucc (Fin.ext (by rw [h, Fin.val_zero]))
    have hsucc_eq : ((1 : Fin (2 * t + 2)).succAbove j).1 ≠ 0 := by
      have h1 : (⟨1, hmod⟩ : Fin (2 * t + 2)) = (1 : Fin (2 * t + 2)) :=
        Fin.ext (Nat.mod_eq_of_lt hmod').symm
      rw [← h1]
      exact hne0
    simp [Nat.mod_eq_of_lt hmod', hsucc_eq]
  have hsum1 : (∑ j : Fin (2 * t + 1), (-1) ^ (j : ℕ) * M1 0 j *
      (M1.submatrix Fin.succ j.succAbove).det) =
      (-1) ^ (0 : ℕ) * M1 0 0 * (M1.submatrix Fin.succ (Fin.succAbove 0)).det := by
    refine Finset.sum_eq_single (0 : Fin (2 * t + 1)) ?_ ?_
    · intro j _ hj0
      rw [hrow1 j hj0]
      simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h10 : M1 0 0 = -1 := by
    simp [M1, Fin.succAbove, j2Block, Nat.mod_eq_of_lt (show 1 < 2 * (t + 1) by omega)]
  have hsub : M1.submatrix Fin.succ (Fin.succAbove 0) = B := by
    ext i j
    have hilt : i.1 < 2 * t := i.2
    have hjlt : j.1 < 2 * t := j.2
    have hi : (Fin.succ (Fin.succ i)).1 = i.1 + 2 := rfl
    have hj : (Fin.succAbove (⟨1, by omega⟩ : Fin (2 * t + 2))
        (Fin.succAbove 0 j)).1 = j.1 + 2 := by
      simp [Fin.succAbove]
    simp only [M1, Matrix.submatrix_apply, j2Block, Matrix.of_apply]
    have hi2 : (Fin.succ (Fin.succ i)).1 ≠ 0 ∧ (Fin.succ (Fin.succ i)).1 ≠ 1 ∧
        2 ≤ (Fin.succ (Fin.succ i)).1 := by dsimp [hi]; omega
    have hj2 : 2 ≤ (Fin.succAbove (⟨1, by omega⟩ : Fin (2 * t + 2))
        (Fin.succAbove 0 j)).1 := by omega
    simp only [hi2.1, ↓reduceIte, hi2.2.1, hi2.2.2, hj2, and_self, ↓reduceDIte]
    congr 1
  calc (j2Block B).det
      = ∑ j : Fin (2 * t + 2), (-1) ^ (j : ℕ) * j2Block B 0 j *
          ((j2Block B).submatrix Fin.succ j.succAbove).det := Matrix.det_succ_row_zero (j2Block B)
    _ = (-1) ^ (1 : ℕ) * j2Block B 0 ⟨1, by omega⟩ * M1.det := hsum0
    _ = -M1.det := by rw [h01]; ring
    _ = -(∑ j : Fin (2 * t + 1), (-1) ^ (j : ℕ) * M1 0 j *
          (M1.submatrix Fin.succ j.succAbove).det) :=
          congrArg Neg.neg (Matrix.det_succ_row_zero M1)
    _ = -((-1) ^ (0 : ℕ) * M1 0 0 * (M1.submatrix Fin.succ (Fin.succAbove 0)).det) := by
          rw [hsum1]
    _ = B.det := by rw [h10, hsub]; ring

private theorem pfPerm_zero_eq_zero {t : ℕ} (σ : PfPerm (t + 1)) :
    σ.1 ⟨0, by omega⟩ = 0 := by
  let k := σ.1.symm 0
  have hklt : k.1 < 2 * (t + 1) := k.2
  have hk_eq : σ.1 k = 0 := Equiv.apply_symm_apply σ.1 0
  by_cases hmod : k.1 % 2 = 0
  · let r : Fin (t + 1) := ⟨k.1 / 2, by omega⟩
    by_cases hr0 : r.1 = 0
    · have hk0 : k = ⟨0, by omega⟩ := by ext; change k.1 = 0; dsimp [r] at hr0; omega
      rw [← hk0]; exact hk_eq
    · have hlt := σ.2.2 ⟨0, by omega⟩ r (Fin.mk_lt_mk.mpr (by change 0 < r.1; omega))
      have hk_r : k = ⟨2 * r.1, by omega⟩ := by ext; dsimp [r]; omega
      rw [← hk_r, hk_eq] at hlt
      exact absurd hlt (Fin.not_lt_zero _)
  · let r : Fin (t + 1) := ⟨k.1 / 2, by omega⟩
    have hlt := σ.2.1 r
    have hk_r : k = ⟨2 * r.1 + 1, by omega⟩ := by ext; dsimp [r]; omega
    rw [← hk_r, hk_eq] at hlt
    exact absurd hlt (Fin.not_lt_zero _)

private def liftTwoPerm {t : ℕ} (τ : Equiv.Perm (Fin (2 * t))) :
    Equiv.Perm (Fin (2 * (t + 1))) where
  toFun x := if h : x.1 < 2 then x else ⟨(τ ⟨x.1 - 2, by omega⟩).1 + 2, by omega⟩
  invFun x := if h : x.1 < 2 then x else ⟨(τ.symm ⟨x.1 - 2, by omega⟩).1 + 2, by omega⟩
  left_inv x := by
    have hxlt : x.1 < 2 * (t + 1) := x.2
    by_cases hx : x.1 < 2
    · simp [hx]
    · have hx2 : ¬ ((τ ⟨x.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      simp only [hx, ↓reduceDIte, hx2]
      ext
      have htau : (τ ⟨x.1 - 2, by omega⟩).1 < 2 * t := (τ ⟨x.1 - 2, by omega⟩).2
      have hsub : (⟨(τ ⟨x.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin (2 * t)) =
          τ ⟨x.1 - 2, by omega⟩ := by ext; dsimp; omega
      have hinv : τ.symm ⟨(τ ⟨x.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ =
          ⟨x.1 - 2, by omega⟩ := by rw [hsub, Equiv.symm_apply_apply]
      change (τ.symm ⟨(τ ⟨x.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩).1 + 2 = x.1
      rw [hinv]
      dsimp; omega
  right_inv x := by
    have hxlt : x.1 < 2 * (t + 1) := x.2
    by_cases hx : x.1 < 2
    · simp [hx]
    · have hx2 : ¬ ((τ.symm ⟨x.1 - 2, by omega⟩).1 + 2 < 2) := by omega
      simp only [hx, ↓reduceDIte, hx2]
      ext
      have htau : (τ.symm ⟨x.1 - 2, by omega⟩).1 < 2 * t := (τ.symm ⟨x.1 - 2, by omega⟩).2
      have hsub : (⟨(τ.symm ⟨x.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ : Fin (2 * t)) =
          τ.symm ⟨x.1 - 2, by omega⟩ := by ext; dsimp; omega
      have hinv : τ ⟨(τ.symm ⟨x.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩ =
          ⟨x.1 - 2, by omega⟩ := by rw [hsub, Equiv.apply_symm_apply]
      change (τ ⟨(τ.symm ⟨x.1 - 2, by omega⟩).1 + 2 - 2, by omega⟩).1 + 2 = x.1
      rw [hinv]
      dsimp; omega

private theorem liftTwoPerm_sign {t : ℕ} (τ : Equiv.Perm (Fin (2 * t))) :
    Equiv.Perm.sign (liftTwoPerm τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
      have h1 : liftTwoPerm (1 : Equiv.Perm (Fin (2 * t))) = 1 := by
        ext x
        simp only [liftTwoPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
        split_ifs with hx
        · rfl
        · dsimp; omega
      rw [h1, Equiv.Perm.sign_one, Equiv.Perm.sign_one]
  | swap_mul f a b hab ih =>
      have halt : a.1 < 2 * t := a.2
      have hblt : b.1 < 2 * t := b.2
      have hmul : liftTwoPerm (Equiv.swap a b * f) =
          Equiv.swap ⟨a.1 + 2, by omega⟩ ⟨b.1 + 2, by omega⟩ * liftTwoPerm f := by
        ext x
        have hxlt : x.1 < 2 * (t + 1) := x.2
        simp only [liftTwoPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hx : x.1 < 2
        · have hne1 : x ≠ ⟨a.1 + 2, by omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
          have hne2 : x ≠ ⟨b.1 + 2, by omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
          simp [hx, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · simp only [hx, ↓reduceDIte]
          let y := f ⟨x.1 - 2, by omega⟩
          have hylt : y.1 < 2 * t := y.2
          change (Equiv.swap a b y).1 + 2 =
            ((Equiv.swap (⟨a.1 + 2, by omega⟩ : Fin (2 * (t + 1)))
              (⟨b.1 + 2, by omega⟩ : Fin (2 * (t + 1)))) ⟨y.1 + 2, by omega⟩).1
          by_cases ha : y = a
          · have hL : (Equiv.swap a b y).1 + 2 = b.1 + 2 := by rw [ha, Equiv.swap_apply_left]
            have hyx : (⟨y.1 + 2, by omega⟩ : Fin (2 * (t + 1))) = ⟨a.1 + 2, by omega⟩ := by
              ext; dsimp; exact congrArg (· + 2) (congrArg Fin.val ha)
            have hR : ((Equiv.swap (⟨a.1 + 2, by omega⟩ : Fin (2 * (t + 1)))
                (⟨b.1 + 2, by omega⟩ : Fin (2 * (t + 1)))) ⟨y.1 + 2, by omega⟩).1 =
                b.1 + 2 := by
              rw [hyx, Equiv.swap_apply_left]
            rw [hL, hR]
          · by_cases hb : y = b
            · have hL : (Equiv.swap a b y).1 + 2 = a.1 + 2 := by rw [hb, Equiv.swap_apply_right]
              have hyx : (⟨y.1 + 2, by omega⟩ : Fin (2 * (t + 1))) = ⟨b.1 + 2, by omega⟩ := by
                ext; dsimp; exact congrArg (· + 2) (congrArg Fin.val hb)
              have hR : ((Equiv.swap (⟨a.1 + 2, by omega⟩ : Fin (2 * (t + 1)))
                  (⟨b.1 + 2, by omega⟩ : Fin (2 * (t + 1)))) ⟨y.1 + 2, by omega⟩).1 =
                  a.1 + 2 := by
                rw [hyx, Equiv.swap_apply_right]
              rw [hL, hR]
            · have hne1 : (⟨y.1 + 2, by omega⟩ : Fin (2 * (t + 1))) ≠
                  ⟨a.1 + 2, by omega⟩ := by
                intro h; apply ha; ext; have h1 := congrArg Fin.val h; dsimp at h1; omega
              have hne2 : (⟨y.1 + 2, by omega⟩ : Fin (2 * (t + 1))) ≠
                  ⟨b.1 + 2, by omega⟩ := by
                intro h; apply hb; ext; have h1 := congrArg Fin.val h; dsimp at h1; omega
              rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hab' : (⟨a.1 + 2, by omega⟩ : Fin (2 * (t + 1))) ≠ ⟨b.1 + 2, by omega⟩ := by
        intro h; apply hab; ext; have h1 := congrArg Fin.val h; dsimp at h1; omega
      rw [hmul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, ih, Equiv.Perm.sign_swap hab,
        Equiv.Perm.sign_swap hab']

private theorem j2Block_pfaffian {R : Type*} [CommRing R] {t : ℕ}
    (B : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    pfaffian (j2Block B) = pfaffian B := by
  classical
  let ι : PfPerm t → PfPerm (t + 1) := fun τ =>
    ⟨liftTwoPerm τ.1,
      fun r => by
        refine Fin.cases ?_ ?_ r
        · have h0lt : (⟨2 * (0 : Fin (t + 1)).1, by omega⟩ : Fin (2 * (t + 1))).1 < 2 := by simp
          have h1lt : (⟨2 * (0 : Fin (t + 1)).1 + 1, by omega⟩ : Fin (2 * (t + 1))).1 < 2 := by
            simp
          simp only [liftTwoPerm, Equiv.coe_fn_mk, h0lt, h1lt, ↓reduceDIte]
          exact Fin.mk_lt_mk.mpr (by simp)
        · intro s
          have hs := τ.2.1 s
          have h1 : ¬ (2 * s.succ.1 < 2) := by simp; omega
          have h2 : ¬ (2 * s.succ.1 + 1 < 2) := by simp
          simp only [liftTwoPerm, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
          have hsub1 : (⟨2 * s.succ.1 - 2, by omega⟩ : Fin (2 * t)) = ⟨2 * s.1, by omega⟩ := by
            ext; simp; omega
          have hsub2 : (⟨2 * s.succ.1 + 1 - 2, by omega⟩ : Fin (2 * t)) =
              ⟨2 * s.1 + 1, by omega⟩ := by
            ext; simp; omega
          change (⟨(τ.1 ⟨2 * s.succ.1 - 2, by omega⟩).1 + 2, by omega⟩ : Fin (2 * (t + 1))) <
            ⟨(τ.1 ⟨2 * s.succ.1 + 1 - 2, by omega⟩).1 + 2, by omega⟩
          rw [Fin.mk_lt_mk]
          have hltv := Fin.lt_def.mp hs
          rw [show τ.1 ⟨2 * s.succ.1 - 2, by omega⟩ = τ.1 ⟨2 * s.1, by omega⟩ from
              congrArg τ.1 hsub1,
            show τ.1 ⟨2 * s.succ.1 + 1 - 2, by omega⟩ = τ.1 ⟨2 * s.1 + 1, by omega⟩ from
              congrArg τ.1 hsub2]
          omega,
      fun r s hrs => by
        cases r using Fin.cases with
        | zero =>
            cases s using Fin.cases with
            | zero => exact absurd hrs (lt_irrefl _)
            | succ s'' =>
                have h0lt : (⟨2 * (0 : Fin (t + 1)).1, by omega⟩ : Fin (2 * (t + 1))).1 < 2 := by
                  dsimp; omega
                have hs' : ¬ (2 * s''.succ.1 < 2) := by simp; omega
                simp only [liftTwoPerm, Equiv.coe_fn_mk, h0lt, hs', ↓reduceDIte]
                exact Fin.mk_lt_mk.mpr (by dsimp; omega)
        | succ r' =>
            cases s using Fin.cases with
            | zero => exact absurd hrs (Fin.not_lt_zero _)
            | succ s'' =>
                have hlt := τ.2.2 r' s'' (Fin.succ_lt_succ_iff.mp hrs)
                have h1 : ¬ (2 * r'.succ.1 < 2) := by simp; omega
                have h2 : ¬ (2 * s''.succ.1 < 2) := by simp; omega
                simp only [liftTwoPerm, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
                have hr2 : (⟨2 * r'.succ.1 - 2, by omega⟩ : Fin (2 * t)) =
                    ⟨2 * r'.1, by omega⟩ := by ext; simp; omega
                have hs2 : (⟨2 * s''.succ.1 - 2, by omega⟩ : Fin (2 * t)) =
                    ⟨2 * s''.1, by omega⟩ := by ext; simp; omega
                change (⟨(τ.1 ⟨2 * r'.succ.1 - 2, by omega⟩).1 + 2, by omega⟩ : Fin (2 * (t + 1))) <
                  ⟨(τ.1 ⟨2 * s''.succ.1 - 2, by omega⟩).1 + 2, by omega⟩
                rw [Fin.mk_lt_mk]
                have hltv := Fin.lt_def.mp hlt
                rw [show τ.1 ⟨2 * r'.succ.1 - 2, by omega⟩ = τ.1 ⟨2 * r'.1, by omega⟩ from
                    congrArg τ.1 hr2,
                  show τ.1 ⟨2 * s''.succ.1 - 2, by omega⟩ = τ.1 ⟨2 * s''.1, by omega⟩ from
                    congrArg τ.1 hs2]
                omega⟩
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    ext y
    have hylt : y.1 < 2 * t := y.2
    have hxy := congrArg (fun p : PfPerm (t + 1) => p.1 ⟨y.1 + 2, by omega⟩) hab
    have hn : ¬ (y.1 + 2 < 2) := by omega
    simp only [ι, liftTwoPerm, Equiv.coe_fn_mk, hn, ↓reduceDIte] at hxy
    have hval := congrArg Fin.val hxy
    dsimp at hval
    have heq : (⟨y.1 + 2 - 2, by omega⟩ : Fin (2 * t)) = y := by ext; dsimp; omega
    rw [heq] at hval
    omega
  unfold pfaffian
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun σ : PfPerm (t + 1) => σ.1 ⟨1, by omega⟩ = ⟨1, by omega⟩)]
  have h00 : (⟨2 * (0 : Fin (t + 1)).1, by omega⟩ : Fin (2 * (t + 1))) = ⟨0, by omega⟩ := by
    ext; simp
  have h01 : (⟨2 * (0 : Fin (t + 1)).1 + 1, by omega⟩ : Fin (2 * (t + 1))) = ⟨1, by omega⟩ := by
    ext; simp
  have hzero : (∑ σ ∈ Finset.univ.filter (fun σ : PfPerm (t + 1) =>
      ¬ σ.1 ⟨1, by omega⟩ = ⟨1, by omega⟩), pfTerm (j2Block B) σ.1) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne1 : σ.1 ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := (Finset.mem_filter.mp hσ).2
    have h0 := pfPerm_zero_eq_zero σ
    unfold pfTerm
    rw [Fin.prod_univ_succ, h00, h01]
    have hentry : j2Block B (σ.1 ⟨0, by omega⟩) (σ.1 ⟨1, by omega⟩) = 0 := by
      have hne1' : (σ.1 ⟨1, by omega⟩).1 ≠ 1 := fun h => hne1 (Fin.ext (by change _ = 1; exact h))
      have h0val : (σ.1 ⟨0, by omega⟩).1 = 0 := by
        simpa using congrArg Fin.val h0
      simp only [j2Block, Matrix.of_apply, h0val, ↓reduceIte, hne1']
    rw [hentry, zero_mul, mul_zero]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun τ _ => ι τ) ?_ (fun _ _ _ _ h => hι_inj h) ?_ ?_).symm
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (liftTwoPerm τ.1) ⟨1, by omega⟩ = ⟨1, by omega⟩
    have hmod : (1 : ℕ) < 2 * (t + 1) := by omega
    simp [liftTwoPerm, Nat.mod_eq_of_lt hmod]
  · intro σ hσ
    have h0 := pfPerm_zero_eq_zero σ
    have h1 : σ.1 ⟨1, by omega⟩ = ⟨1, by omega⟩ := (Finset.mem_filter.mp hσ).2
    have hge2 : ∀ x : Fin (2 * t), 2 ≤ (σ.1 ⟨x.1 + 2, by omega⟩).1 := by
      intro x
      have hxlt : x.1 < 2 * t := x.2
      by_contra hlt
      have hv : (σ.1 ⟨x.1 + 2, by omega⟩).1 = 0 ∨ (σ.1 ⟨x.1 + 2, by omega⟩).1 = 1 := by omega
      rcases hv with hv0 | hv1
      · have heq : σ.1 ⟨x.1 + 2, by omega⟩ = σ.1 ⟨0, by omega⟩ := by
          rw [h0]; apply Fin.ext; simpa using hv0
        have hidx := σ.1.injective heq
        have h1' : x.1 + 2 = 0 := congrArg Fin.val hidx
        omega
      · have heq : σ.1 ⟨x.1 + 2, by omega⟩ = σ.1 ⟨1, by omega⟩ := by
          rw [h1]; apply Fin.ext
          have hmod : (1 : ℕ) < 2 * (t + 1) := by omega
          simpa [Nat.mod_eq_of_lt hmod] using hv1
        have hidx := σ.1.injective heq
        have h1' : x.1 + 2 = 1 := congrArg Fin.val hidx
        omega
    let f : Fin (2 * t) → Fin (2 * t) := fun x =>
      have hxlt : x.1 < 2 * t := x.2
      have hslt : (σ.1 ⟨x.1 + 2, by omega⟩).1 < 2 * (t + 1) := (σ.1 ⟨x.1 + 2, by omega⟩).2
      have hge := hge2 x
      ⟨(σ.1 ⟨x.1 + 2, by omega⟩).1 - 2, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have halt : a.1 < 2 * t := a.2
      have hblt : b.1 < 2 * t := b.2
      have heq : σ.1 ⟨a.1 + 2, by omega⟩ = σ.1 ⟨b.1 + 2, by omega⟩ := by
        ext
        have ha := hge2 a
        have hb := hge2 b
        have h1' := congrArg Fin.val hab
        dsimp [f] at h1'
        omega
      have hab2 := σ.1.injective heq
      ext; have h1' := congrArg Fin.val hab2; dsimp at h1'; omega
    let τperm : Equiv.Perm (Fin (2 * t)) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let τ : PfPerm t := ⟨τperm,
      fun r => by
        have hrlt : r.1 < t := r.2
        have hlt := σ.2.1 r.succ
        have ha := hge2 ⟨2 * r.1, by omega⟩
        have hb := hge2 ⟨2 * r.1 + 1, by omega⟩
        dsimp at ha hb
        change (⟨(σ.1 ⟨2 * r.1 + 2, by omega⟩).1 - 2, by omega⟩ : Fin (2 * t)) <
          ⟨(σ.1 ⟨2 * r.1 + 1 + 2, by omega⟩).1 - 2, by omega⟩
        have hlt_v := Fin.lt_def.mp hlt
        have heq1 : (⟨2 * r.succ.1, by omega⟩ : Fin (2 * (t + 1))) = ⟨2 * r.1 + 2, by omega⟩ := by
          ext; simp; omega
        have heq2 : (⟨2 * r.succ.1 + 1, by omega⟩ : Fin (2 * (t + 1))) =
            ⟨2 * r.1 + 1 + 2, by omega⟩ := by
          ext; simp; omega
        rw [heq1, heq2] at hlt_v
        exact Fin.mk_lt_mk.mpr (by omega),
      fun r s hrs => by
        have hrlt : r.1 < t := r.2
        have hslt : s.1 < t := s.2
        have hlt := σ.2.2 r.succ s.succ (Fin.succ_lt_succ_iff.mpr hrs)
        have ha := hge2 ⟨2 * r.1, by omega⟩
        have hb := hge2 ⟨2 * s.1, by omega⟩
        dsimp at ha hb
        change (⟨(σ.1 ⟨2 * r.1 + 2, by omega⟩).1 - 2, by omega⟩ : Fin (2 * t)) <
          ⟨(σ.1 ⟨2 * s.1 + 2, by omega⟩).1 - 2, by omega⟩
        have hlt_v := Fin.lt_def.mp hlt
        have heq1 : (⟨2 * r.succ.1, by omega⟩ : Fin (2 * (t + 1))) = ⟨2 * r.1 + 2, by omega⟩ := by
          ext; simp; omega
        have heq2 : (⟨2 * s.succ.1, by omega⟩ : Fin (2 * (t + 1))) = ⟨2 * s.1 + 2, by omega⟩ := by
          ext; simp; omega
        rw [heq1, heq2] at hlt_v
        exact Fin.mk_lt_mk.mpr (by omega)⟩
    refine ⟨τ, Finset.mem_univ τ, ?_⟩
    apply Subtype.ext
    ext x
    have hxlt : x.1 < 2 * (t + 1) := x.2
    by_cases hx : x.1 < 2
    · have hx01 : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
        by_cases hx0 : x.1 = 0
        · left; ext; exact hx0
        · right; apply Fin.ext; change x.1 = 1; omega
      rcases hx01 with h0eq | h1eq
      · rw [h0eq]
        have heq : (ι τ).1 ⟨0, by omega⟩ = σ.1 ⟨0, by omega⟩ := by
          change liftTwoPerm τ.1 ⟨0, by omega⟩ = σ.1 ⟨0, by omega⟩
          simp [liftTwoPerm]; exact h0.symm
        exact congrArg Fin.val heq
      · rw [h1eq]
        have heq : (ι τ).1 ⟨1, by omega⟩ = σ.1 ⟨1, by omega⟩ := by
          change liftTwoPerm τ.1 ⟨1, by omega⟩ = σ.1 ⟨1, by omega⟩
          have hmod : (1 : ℕ) < 2 * (t + 1) := by omega
          simp [liftTwoPerm, Nat.mod_eq_of_lt hmod]; exact h1.symm
        exact congrArg Fin.val heq
    · simp only [ι, liftTwoPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      have hidx : (⟨x.1 - 2 + 2, by omega⟩ : Fin (2 * (t + 1))) = x := by ext; dsimp; omega
      have ha' := hge2 ⟨x.1 - 2, by omega⟩
      dsimp [τ, τperm, f]
      rw [hidx] at ha' ⊢
      omega
  · intro τ _
    unfold pfTerm
    have hsign : Equiv.Perm.sign (ι τ).1 = Equiv.Perm.sign τ.1 := liftTwoPerm_sign τ.1
    rw [hsign, Fin.prod_univ_succ, h00, h01]
    have h01_val : j2Block B ((ι τ).1 ⟨0, by omega⟩) ((ι τ).1 ⟨1, by omega⟩) = 1 := by
      have hmod : (1 : ℕ) < 2 * (t + 1) := by omega
      change j2Block B (liftTwoPerm τ.1 ⟨0, by omega⟩) (liftTwoPerm τ.1 ⟨1, by omega⟩) = 1
      simp [liftTwoPerm, Nat.mod_eq_of_lt hmod, j2Block]
    rw [h01_val, one_mul]
    apply congrArg (fun p : R => ((Equiv.Perm.sign τ.1 : ℤ) : R) * p)
    refine Finset.prod_congr rfl fun r _ => ?_
    have hrlt : r.1 < t := r.2
    have h1 : ¬ (2 * r.succ.1 < 2) := by simp; omega
    have h2 : ¬ (2 * r.succ.1 + 1 < 2) := by simp
    simp only [ι, liftTwoPerm, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2, j2Block, Matrix.of_apply]
    have hne0 : (τ.1 ⟨2 * r.succ.1 - 2, by omega⟩).1 + 2 ≠ 0 := by omega
    have hne1 : (τ.1 ⟨2 * r.succ.1 - 2, by omega⟩).1 + 2 ≠ 1 := by omega
    have hge1 : 2 ≤ (τ.1 ⟨2 * r.succ.1 - 2, by omega⟩).1 + 2 := by omega
    have hge2 : 2 ≤ (τ.1 ⟨2 * r.succ.1 + 1 - 2, by omega⟩).1 + 2 := by omega
    simp only [hne0, ↓reduceIte, hne1, hge1, hge2, and_self, ↓reduceDIte]
    congr 1

/-- Inductive clearance of rows/columns `0` and `1` in an alternating matrix over a field `K`
with `(2 : K) ≠ 0`, preserving `det = pfaffian^2`. -/
private theorem clear_rows01_step {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {t : ℕ}
    (M : Matrix (Fin (2 * (t + 1))) (Fin (2 * (t + 1))) K)
    (hM : IsAlternating M) (h01 : M 0 ⟨1, by omega⟩ = 1) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 2 * (t + 1) →
      ∃ M' : Matrix (Fin (2 * (t + 1))) (Fin (2 * (t + 1))) K,
        IsAlternating M' ∧ M' 0 ⟨1, by omega⟩ = 1 ∧
        M'.det = M.det ∧ (pfaffian M') ^ 2 = (pfaffian M) ^ 2 ∧
        (∀ j : Fin (2 * (t + 1)), 2 ≤ j.1 → j.1 < m → M' 0 j = 0 ∧ M' ⟨1, by omega⟩ j = 0) := by
  intro m hm2 hmle
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm2' : m < 2
      · refine ⟨M, hM, h01, rfl, rfl, fun j hj1 hj2 => by omega⟩
      · obtain ⟨M₁, hM₁, hM₁01, hM₁det, hM₁pf, hM₁zero⟩ := ih (by omega) (by omega)
        let jm : Fin (2 * (t + 1)) := ⟨m, hmle⟩
        have h1jm : (⟨1, by omega⟩ : Fin (2 * (t + 1))) ≠ jm := by
          intro h; have h1 := congrArg Fin.val h; change 1 = m at h1; omega
        have h0jm : (0 : Fin (2 * (t + 1))) ≠ jm := by
          intro h; have h1 := congrArg Fin.val h; change 0 = m at h1; omega
        let T₁ := Matrix.transvection (⟨1, by omega⟩ : Fin (2 * (t + 1))) jm (-M₁ 0 jm)
        let M₂ := T₁ᵀ * M₁ * T₁
        have hM₂ : IsAlternating M₂ := hM₁.cong T₁
        have hT₁det : T₁.det = 1 := Matrix.det_transvection_of_ne ⟨1, by omega⟩ jm h1jm _
        have hM₂det : M₂.det = M₁.det := by
          simp [M₂, Matrix.det_mul, Matrix.det_transpose, hT₁det]
        have hM₂pf : pfaffian M₂ = pfaffian M₁ := pfaffian_transvection h2 hM₁ h1jm _
        have hT₁_trans : T₁ᵀ = Matrix.transvection jm ⟨1, by omega⟩ (-M₁ 0 jm) := by
          ext a b
          simp only [T₁, Matrix.transpose_apply, Matrix.transvection, Matrix.add_apply,
            Matrix.one_apply, Matrix.single_apply]
          congr 1
          · by_cases hab : a = b
            · simp [hab]
            · simp [hab, Ne.symm hab]
          · by_cases h1 : ⟨1, by omega⟩ = b <;> by_cases h2 : jm = a <;>
              simp [h1, h2]
        have hT₁_0j : ∀ j : Fin (2 * (t + 1)), j ≠ jm → M₂ 0 j = M₁ 0 j := by
          intro j hj
          have h0_row : ∀ k, (T₁ᵀ * M₁) 0 k = M₁ 0 k := fun k => by
            rw [hT₁_trans, Matrix.transvection_mul_apply_of_ne jm ⟨1, by omega⟩ 0 k h0jm _ M₁]
          rw [show M₂ 0 j = (T₁ᵀ * M₁ * T₁) 0 j from rfl,
            Matrix.mul_transvection_apply_of_ne ⟨1, by omega⟩ jm 0 j hj _ (T₁ᵀ * M₁), h0_row]
        have hM₂01 : M₂ 0 ⟨1, by omega⟩ = 1 := by
          rw [hT₁_0j ⟨1, by omega⟩ h1jm, hM₁01]
        have hM₂0m : M₂ 0 jm = 0 := by
          have h0_row : ∀ k, (T₁ᵀ * M₁) 0 k = M₁ 0 k := fun k => by
            rw [hT₁_trans, Matrix.transvection_mul_apply_of_ne jm ⟨1, by omega⟩ 0 k h0jm _ M₁]
          rw [show M₂ 0 jm = (T₁ᵀ * M₁ * T₁) 0 jm from rfl,
            Matrix.mul_transvection_apply_same ⟨1, by omega⟩ jm 0 _ (T₁ᵀ * M₁),
            h0_row, h0_row, hM₁01]
          ring
        let T₂ := Matrix.transvection (0 : Fin (2 * (t + 1))) jm (M₂ ⟨1, by omega⟩ jm)
        let M₃ := T₂ᵀ * M₂ * T₂
        have hM₃ : IsAlternating M₃ := hM₂.cong T₂
        have hT₂det : T₂.det = 1 := Matrix.det_transvection_of_ne (0 : Fin (2 * (t + 1))) jm h0jm _
        have hM₃det : M₃.det = M₂.det := by
          simp [M₃, Matrix.det_mul, Matrix.det_transpose, hT₂det]
        have hM₃pf : pfaffian M₃ = pfaffian M₂ := pfaffian_transvection h2 hM₂ h0jm _
        have hT₂_trans : T₂ᵀ = Matrix.transvection jm 0 (M₂ ⟨1, by omega⟩ jm) := by
          ext a b
          simp only [T₂, Matrix.transpose_apply, Matrix.transvection, Matrix.add_apply,
            Matrix.one_apply, Matrix.single_apply]
          congr 1
          · by_cases hab : a = b
            · simp [hab]
            · simp [hab, Ne.symm hab]
          · by_cases h1 : (0 : Fin (2 * (t + 1))) = b <;> by_cases h2 : jm = a <;>
              simp [h1, h2]
        have hT₂_row01 : ∀ (i j : Fin (2 * (t + 1))),
            i ≠ jm → j ≠ jm → M₃ i j = M₂ i j := by
          intro i j hi hj
          have hi_row : ∀ k, (T₂ᵀ * M₂) i k = M₂ i k := fun k => by
            rw [hT₂_trans, Matrix.transvection_mul_apply_of_ne jm 0 i k hi _ M₂]
          rw [show M₃ i j = (T₂ᵀ * M₂ * T₂) i j from rfl,
            Matrix.mul_transvection_apply_of_ne 0 jm i j hj _ (T₂ᵀ * M₂), hi_row]
        have hM₃01 : M₃ 0 ⟨1, by omega⟩ = 1 := by
          rw [hT₂_row01 0 ⟨1, by omega⟩ h0jm h1jm, hM₂01]
        have hM₃0m : M₃ 0 jm = 0 := by
          have h0_row : ∀ k, (T₂ᵀ * M₂) 0 k = M₂ 0 k := fun k => by
            rw [hT₂_trans, Matrix.transvection_mul_apply_of_ne jm 0 0 k h0jm _ M₂]
          rw [show M₃ 0 jm = (T₂ᵀ * M₂ * T₂) 0 jm from rfl,
            Matrix.mul_transvection_apply_same 0 jm 0 _ (T₂ᵀ * M₂), h0_row, h0_row, hM₂0m, hM₂.1 0]
          ring
        have hM₃1m : M₃ ⟨1, by omega⟩ jm = 0 := by
          have h1_row : ∀ k, (T₂ᵀ * M₂) ⟨1, by omega⟩ k = M₂ ⟨1, by omega⟩ k := fun k => by
            rw [hT₂_trans, Matrix.transvection_mul_apply_of_ne jm 0 ⟨1, by omega⟩ k h1jm _ M₂]
          rw [show M₃ ⟨1, by omega⟩ jm = (T₂ᵀ * M₂ * T₂) ⟨1, by omega⟩ jm from rfl,
            Matrix.mul_transvection_apply_same 0 jm ⟨1, by omega⟩ _ (T₂ᵀ * M₂), h1_row, h1_row]
          have h10 : M₂ ⟨1, by omega⟩ 0 = -1 := by
            rw [hM₂.2 ⟨1, by omega⟩ 0, hM₂01]
          rw [h10]
          ring
        refine ⟨M₃, hM₃, hM₃01, hM₃det.trans (hM₂det.trans hM₁det),
          by rw [hM₃pf, hM₂pf, hM₁pf], fun j hj2 hjm => ?_⟩
        by_cases hjm_eq : j = jm
        · subst hjm_eq; exact ⟨hM₃0m, hM₃1m⟩
        · have hjm_lt : j.1 < m := by
            have hne : j.1 ≠ m := fun h => hjm_eq (Fin.ext h)
            omega
          have hT₁_1j : M₂ ⟨1, by omega⟩ j = M₁ ⟨1, by omega⟩ j := by
            have h1_row : ∀ k, (T₁ᵀ * M₁) ⟨1, by omega⟩ k = M₁ ⟨1, by omega⟩ k := fun k => by
              rw [hT₁_trans,
                Matrix.transvection_mul_apply_of_ne jm ⟨1, by omega⟩ ⟨1, by omega⟩ k h1jm _ M₁]
            rw [show M₂ ⟨1, by omega⟩ j = (T₁ᵀ * M₁ * T₁) ⟨1, by omega⟩ j from rfl,
              Matrix.mul_transvection_apply_of_ne ⟨1, by omega⟩ jm ⟨1, by omega⟩ j hjm_eq _
                (T₁ᵀ * M₁),
              h1_row]
          rw [hT₂_row01 0 j h0jm hjm_eq, hT₂_row01 ⟨1, by omega⟩ j h1jm hjm_eq,
            hT₁_0j j hjm_eq, hT₁_1j]
          exact hM₁zero j hj2 hjm_lt

/-- Field version of `det(A) = Pf(A)^2` when `2 ≠ 0`, proved by symplectic reduction. -/
private theorem det_eq_pfaffian_sq_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ (t : ℕ) (A : Matrix (Fin (2 * t)) (Fin (2 * t)) K),
      IsAlternating A → A.det = (pfaffian A) ^ 2 := by
  intro t
  induction t with
  | zero =>
      intro A _
      have : IsEmpty (Fin (2 * 0)) := ⟨fun x => by have := x.2; omega⟩
      have hdet : A.det = 1 := Matrix.det_isEmpty
      have hpf : pfaffian A = 1 := by
        unfold pfaffian
        let σ₀ : PfPerm 0 := ⟨1, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
        have huniq : ∀ σ : PfPerm 0, σ = σ₀ := by
          intro σ; apply Subtype.ext; ext x; exact absurd x.2 (by omega)
        have huniv : (Finset.univ : Finset (PfPerm 0)) = {σ₀} := by
          ext σ
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact huniq σ
        rw [huniv, Finset.sum_singleton]
        simp [pfTerm, σ₀]
      rw [hdet, hpf, one_pow]
  | succ t ih =>
      intro A hA
      have h00 : (⟨2 * (0 : Fin (t + 1)).1, by omega⟩ : Fin (2 * (t + 1))) = ⟨0, by omega⟩ := by
        ext; simp
      have h01 : (⟨2 * (0 : Fin (t + 1)).1 + 1, by omega⟩ : Fin (2 * (t + 1))) = ⟨1, by omega⟩ := by
        ext; simp
      by_cases hrow0 : ∀ j : Fin (2 * (t + 1)), A 0 j = 0
      · have hdet : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
        have hpf : pfaffian A = 0 := by
          unfold pfaffian
          refine Finset.sum_eq_zero fun σ _ => ?_
          unfold pfTerm
          rw [Fin.prod_univ_succ, h00, h01]
          have h0 := pfPerm_zero_eq_zero σ
          have hA0 : A (σ.1 ⟨0, by omega⟩) (σ.1 ⟨1, by omega⟩) = 0 := by
            rw [h0]; exact hrow0 _
          rw [hA0, zero_mul, mul_zero]
        rw [hdet, hpf]
        ring
      · push Not at hrow0
        obtain ⟨k, hk0⟩ := hrow0
        have hk_ne0 : k ≠ 0 := fun h => hk0 (h ▸ hA.1 0)
        let τ := Equiv.swap (⟨1, by omega⟩ : Fin (2 * (t + 1))) k
        let A₁ : Matrix (Fin (2 * (t + 1))) (Fin (2 * (t + 1))) K := A.submatrix τ τ
        have hA₁ : IsAlternating A₁ := hA.submatrix τ
        have hA₁det : A₁.det = A.det := Matrix.det_submatrix_equiv_self τ A
        have hA₁pf : (pfaffian A₁) ^ 2 = (pfaffian A) ^ 2 := by
          by_cases hk1 : (⟨1, by omega⟩ : Fin (2 * (t + 1))) = k
          · have hτ1 : τ = Equiv.refl _ := by simp [τ, hk1]
            have hA₁eq : A₁ = A := by ext i j; simp [A₁, hτ1]
            rw [hA₁eq]
          · rw [pfaffian_submatrix_swap hA hk1]
            ring
        have hA₁_01 : A₁ 0 ⟨1, by omega⟩ ≠ 0 := by
          have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne
            (by intro h; have h1 := congrArg Fin.val h; change 0 = 1 at h1; omega) hk_ne0.symm
          have hτ1 : τ ⟨1, by omega⟩ = k := Equiv.swap_apply_left _ _
          have hval : A₁ 0 ⟨1, by omega⟩ = A 0 k := by
            simp only [A₁, Matrix.submatrix_apply]
            rw [hτ0, hτ1]
          rw [hval]
          exact hk0
        let c := (A₁ 0 ⟨1, by omega⟩)⁻¹
        let d : Fin (2 * (t + 1)) → K := fun x => if x = (1 : Fin (2 * (t + 1))) then c else 1
        let A₂ := (Matrix.diagonal d)ᵀ * A₁ * Matrix.diagonal d
        have hA₂ : IsAlternating A₂ := hA₁.cong (Matrix.diagonal d)
        have h1eq : (⟨1, by omega⟩ : Fin (2 * (t + 1))) = 1 :=
          Fin.ext (Nat.mod_eq_of_lt (show 1 < 2 * (t + 1) by omega)).symm
        have hprod_d : (∏ i, d i) = c := by
          rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (1 : Fin (2 * (t + 1))))]
          have hrest : (∏ i ∈ Finset.univ.erase (1 : Fin (2 * (t + 1))), d i) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hne : i ≠ (1 : Fin (2 * (t + 1))) := (Finset.mem_erase.mp hi).1
            simp [d, hne]
          rw [hrest, mul_one]
          simp [d]
        have hc_ne0 : c ≠ 0 := inv_ne_zero hA₁_01
        have hA₂det : A₂.det = c ^ 2 * A₁.det := by
          simp only [A₂, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hprod_d]
          ring
        have hA₂pf : pfaffian A₂ = c * pfaffian A₁ := by
          rw [pfaffian_diagonal, hprod_d]
        have htd : (Matrix.diagonal d)ᵀ = Matrix.diagonal d := by
          ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
        have hA₂01 : A₂ 0 ⟨1, by omega⟩ = 1 := by
          have h0ne1 : (0 : Fin (2 * (t + 1))) ≠ (1 : Fin (2 * (t + 1))) := by
            intro h; have h1 := congrArg Fin.val h
            simp [Nat.mod_eq_of_lt (show 1 < 2 * (t + 1) by omega)] at h1
          change ((Matrix.diagonal d)ᵀ * A₁ * Matrix.diagonal d) 0 ⟨1, by omega⟩ = 1
          rw [htd, Matrix.mul_diagonal, Matrix.diagonal_mul]
          have hd0 : d 0 = 1 := by simp [d, h0ne1]
          have hd1 : d ⟨1, by omega⟩ = c := by rw [h1eq]; simp [d]
          rw [hd0, hd1, one_mul]
          exact mul_inv_cancel₀ hA₁_01
        obtain ⟨A₃, hA₃, hA₃01, hA₃det, hA₃pf, hA₃zero⟩ :=
          clear_rows01_step h2 A₂ hA₂ hA₂01 (2 * (t + 1)) (by omega) le_rfl
        let B : Matrix (Fin (2 * t)) (Fin (2 * t)) K :=
          Matrix.of fun i j => A₃ ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
        have hB : IsAlternating B := ⟨fun i => hA₃.1 _, fun i j => hA₃.2 _ _⟩
        have hA₃_eq : A₃ = j2Block B := by
          ext i j
          simp only [j2Block, Matrix.of_apply]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = 0 := Fin.ext hi0
            rw [hi_eq]
            simp only [Fin.val_zero, ↓reduceIte]
            by_cases hj1 : j.1 = 1
            · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [hj_eq]
              simp only [↓reduceIte]
              exact hA₃01
            · simp only [hj1, ↓reduceIte]
              by_cases hj0 : j.1 = 0
              · have hj_eq : j = 0 := Fin.ext hj0
                rw [hj_eq]
                exact hA₃.1 0
              · exact (hA₃zero j (by omega) j.2).1
          · by_cases hi1 : i.1 = 1
            · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
              rw [hi_eq]
              have h1ne0 : (⟨1, by omega⟩ : Fin (2 * (t + 1))).1 ≠ 0 := by
                change 1 ≠ 0; omega
              simp only [h1ne0, ↓reduceIte]
              by_cases hj0 : j.1 = 0
              · have hj_eq : j = 0 := Fin.ext hj0
                rw [hj_eq]
                have h0eq0 : (0 : Fin (2 * (t + 1))).1 = 0 := Fin.val_zero _
                simp only [h0eq0, ↓reduceIte]
                rw [hA₃.2 ⟨1, by omega⟩ 0, hA₃01]
              · simp only [hj0, ↓reduceIte]
                by_cases hj1 : j.1 = 1
                · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
                  rw [hj_eq]
                  exact hA₃.1 ⟨1, by omega⟩
                · exact (hA₃zero j (by omega) j.2).2
            · have hi2 : 2 ≤ i.1 := by omega
              simp only [hi0, ↓reduceIte, hi1]
              by_cases hj2 : 2 ≤ j.1
              · simp only [hi2, hj2, and_self, ↓reduceDIte, B, Matrix.of_apply]
                congr 1 <;> ext <;> dsimp <;> omega
              · have hnot : ¬ (2 ≤ i.1 ∧ 2 ≤ j.1) := fun h => hj2 h.2
                simp only [hnot, ↓reduceDIte]
                by_cases hj0 : j.1 = 0
                · have hj_eq : j = 0 := Fin.ext hj0
                  rw [hj_eq, hA₃.2 i 0, (hA₃zero i hi2 i.2).1, neg_zero]
                · have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by change j.1 = 1; omega)
                  rw [hj1, hA₃.2 i ⟨1, by omega⟩, (hA₃zero i hi2 i.2).2, neg_zero]
        have h3_eq : A₃.det = (pfaffian A₃) ^ 2 := by
          rw [hA₃_eq, j2Block_det, j2Block_pfaffian]
          exact ih B hB
        rw [hA₃det, hA₂det, hA₃pf, hA₂pf] at h3_eq
        have h1_eq : c ^ 2 * A₁.det = c ^ 2 * (pfaffian A₁) ^ 2 := by
          calc c ^ 2 * A₁.det = (c * pfaffian A₁) ^ 2 := h3_eq
            _ = c ^ 2 * (pfaffian A₁) ^ 2 := by ring
        have hdet_pf1 : A₁.det = (pfaffian A₁) ^ 2 :=
          mul_left_cancel₀ (pow_ne_zero 2 hc_ne0) h1_eq
        rw [hA₁det, hA₁pf] at hdet_pf1
        exact hdet_pf1

/-- **Universal Pfaffian Determinant Square Identity (`det_eq_pfaffian_sq`):**
For every `t : ℕ`, every commutative ring `R` (including finite fields of characteristic `2`),
and every alternating matrix `A : Matrix (Fin (2 * t)) (Fin (2 * t)) R`,
`A.det = (pfaffian A) ^ 2`. -/
theorem det_eq_pfaffian_sq {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (hA : IsAlternating A) :
    A.det = (pfaffian A) ^ 2 := by
  let UpperIdx := { p : Fin (2 * t) × Fin (2 * t) // p.1 < p.2 }
  let R₀ := MvPolynomial UpperIdx ℤ
  let K := FractionRing R₀
  let Agen : Matrix (Fin (2 * t)) (Fin (2 * t)) R₀ :=
    Matrix.of fun i j =>
      if hij : i < j then MvPolynomial.X ⟨(i, j), hij⟩
      else if hji : j < i then -MvPolynomial.X ⟨(j, i), hji⟩
      else 0
  have hAgen : IsAlternating Agen := by
    constructor
    · intro i
      simp [Agen]
    · intro i j
      simp only [Agen, Matrix.of_apply]
      by_cases hij : i < j
      · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
        simp only [hij, hnot, ↓reduceDIte]
        exact (neg_neg _).symm
      · by_cases hji : j < i
        · simp [hij, hji]
        · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
          subst heq
          simp
  let fK : R₀ →+* K := algebraMap R₀ K
  have hfK_inj : Function.Injective fK := IsFractionRing.injective R₀ K
  have h2R₀ : (2 : R₀) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : UpperIdx => (0 : ℤ))) h
    have h2ev : MvPolynomial.eval (fun _ : UpperIdx => (0 : ℤ)) (2 : R₀) = (2 : ℤ) :=
      map_ofNat _ 2
    rw [h2ev, map_zero] at h0
    omega
  have h2K : (2 : K) ≠ 0 := by
    intro h
    apply h2R₀
    apply hfK_inj
    rw [map_ofNat fK 2, h, map_zero]
  have hK : (Agen.map fK).det = (pfaffian (Agen.map fK)) ^ 2 :=
    det_eq_pfaffian_sq_field h2K t (Agen.map fK) (hAgen.map fK)
  have hR₀ : Agen.det = (pfaffian Agen) ^ 2 := by
    apply hfK_inj
    rw [RingHom.map_det, map_pow]
    change (Agen.map fK).det = (fK (pfaffian Agen)) ^ 2
    rw [← pfaffian_map fK Agen]
    exact hK
  let ev : R₀ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : UpperIdx => A p.1.1 p.1.2)
  have hev : Agen.map ev = A := by
    ext i j
    simp only [Matrix.map_apply, Agen, Matrix.of_apply]
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte]
      change MvPolynomial.eval₂ (Int.castRingHom R) (fun p : UpperIdx => A p.1.1 p.1.2)
        (MvPolynomial.X ⟨(i, j), hij⟩) = A i j
      rw [MvPolynomial.eval₂_X]
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceDIte, map_neg]
        change -(MvPolynomial.eval₂ (Int.castRingHom R) (fun p : UpperIdx => A p.1.1 p.1.2)
          (MvPolynomial.X ⟨(j, i), hji⟩)) = A i j
        rw [MvPolynomial.eval₂_X]
        exact (hA.2 i j).symm
      · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq
        simp [hA.1 i]
  have hres := congrArg ev hR₀
  rw [RingHom.map_det, map_pow] at hres
  change (Agen.map ev).det = (ev (pfaffian Agen)) ^ 2 at hres
  rw [← pfaffian_map ev Agen, hev] at hres
  exact hres

end PfaffianSquare

/-! ## Section 3: Meshulam (2017) Graph-Matching Maximal Rank Bounds -/

section MeshulamRankBounds

open scoped Classical

/-- A square matrix `A` is *weakly symmetric* when `A i j = 0 ↔ A j i = 0` for all `i, j`.
Symmetric matrices and alternating matrices are weakly symmetric. -/
def IsWeaklySymmetric {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, A i j = 0 ↔ A j i = 0

/-- Every transpose-symmetric matrix (`Aᵀ = A`) is weakly symmetric. -/
theorem IsWeaklySymmetric.of_transpose_eq {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : Aᵀ = A) : IsWeaklySymmetric A := by
  intro i j
  have hij : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  rw [hij]

/-- Every alternating matrix is weakly symmetric. -/
theorem IsAlternating.weaklySymmetric {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) : IsWeaklySymmetric A := by
  intro i j
  rw [hA.2 j i, neg_eq_zero]

/-- Colexicographic order on `Fin n × Fin n`: `(i₁, j₁) ≤_colex (i₂, j₂)` iff
`j₁ < j₂ ∨ (j₁ = j₂ ∧ i₁ ≤ i₂)`. -/
def colexLe {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)

/-- Linear integer rank function for `colexLe` on `Fin n × Fin n`. -/
def colexIdx {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  p.2.1 * n + p.1.1

/-- `colexIdx` is an order embedding from `colexLe` into `ℕ`. -/
theorem colexIdx_le_iff {n : ℕ} (p q : Fin n × Fin n) :
    colexIdx p ≤ colexIdx q ↔ colexLe p q := by
  have hp1 : p.1.1 < n := p.1.2; have hq1 : q.1.1 < n := q.1.2
  unfold colexIdx colexLe
  constructor
  · intro h; rcases lt_trichotomy p.2.1 q.2.1 with hlt | heq | hgt
    · exact Or.inl hlt
    · right; refine ⟨Fin.ext heq, ?_⟩; rw [heq] at h; exact Fin.le_def.mpr (by omega)
    · have : q.2.1 + 1 ≤ p.2.1 := hgt; exfalso; nlinarith
  · intro h; rcases h with hlt | ⟨heq, hle⟩
    · have : p.2.1 + 1 ≤ q.2.1 := hlt; nlinarith
    · have h1 : p.2.1 = q.2.1 := congrArg Fin.val heq
      have h2 : p.1.1 ≤ q.1.1 := Fin.le_def.mp hle; rw [h1]; omega

/-- Antisymmetry of colexicographic order `colexLe`. -/
theorem colexLe_antisymm {n : ℕ} {p q : Fin n × Fin n}
    (hpq : colexLe p q) (hqp : colexLe q p) : p = q := by
  have h1 := (colexIdx_le_iff p q).mpr hpq; have h2 := (colexIdx_le_iff q p).mpr hqp
  have hidx : colexIdx p = colexIdx q := Nat.le_antisymm h1 h2
  have hp1 : p.1.1 < n := p.1.2; have hq1 : q.1.1 < n := q.1.2
  unfold colexIdx at hidx
  have hj : p.2.1 = q.2.1 := by
    rcases lt_trichotomy p.2.1 q.2.1 with h | h | h <;> first | exact h | (exfalso; nlinarith)
  have hi : p.1.1 = q.1.1 := by rw [hj] at hidx; omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Colex order on ordered pairs `(a, b)` (`a ≤ b`) coincides with `2^a + 2^b ≤ 2^c + 2^d`. -/
theorem colexLe_iff_two_pow_add {n : ℕ} {a b c d : Fin n} (hab : a ≤ b) (hcd : c ≤ d) :
    colexLe (a, b) (c, d) ↔ 2 ^ a.1 + 2 ^ b.1 ≤ 2 ^ c.1 + 2 ^ d.1 := by
  have hab' : a.1 ≤ b.1 := hab
  have hcd' : c.1 ≤ d.1 := hcd
  constructor
  · intro h
    rcases h with hlt | ⟨heq, hle⟩
    · have hbd : b.1 + 1 ≤ d.1 := hlt
      have h2a : 2 ^ a.1 ≤ 2 ^ b.1 := Nat.pow_le_pow_right (by omega) hab'
      have h2bd : 2 ^ (b.1 + 1) ≤ 2 ^ d.1 := Nat.pow_le_pow_right (by omega) hbd
      have hsucc : 2 ^ b.1 + 2 ^ b.1 = 2 ^ (b.1 + 1) := by ring
      have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
      omega
    · have hbd : b.1 = d.1 := congrArg Fin.val heq
      have h2ac : 2 ^ a.1 ≤ 2 ^ c.1 := Nat.pow_le_pow_right (by omega) hle
      rw [hbd]
      omega
  · intro h
    rcases lt_trichotomy b.1 d.1 with hlt | heq | hgt
    · left; exact hlt
    · right
      refine ⟨Fin.ext heq, Fin.le_def.mpr ?_⟩
      dsimp
      rw [heq] at h
      by_contra hnot
      have hca : c.1 < a.1 := by omega
      have hlt2 : 2 ^ c.1 + 2 ^ d.1 < 2 ^ a.1 + 2 ^ d.1 :=
        Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) hca) _
      omega
    · exfalso
      have hdb : d.1 + 1 ≤ b.1 := hgt
      have h2c : 2 ^ c.1 ≤ 2 ^ d.1 := Nat.pow_le_pow_right (by omega) hcd'
      have h2db : 2 ^ (d.1 + 1) ≤ 2 ^ b.1 := Nat.pow_le_pow_right (by omega) hdb
      have hsucc : 2 ^ d.1 + 2 ^ d.1 = 2 ^ (d.1 + 1) := by ring
      have hpos : 0 < 2 ^ a.1 := Nat.two_pow_pos a.1
      omega

/-- Uniqueness of exponent multisets `{a, b}` from `2^a + 2^b = 2^c + 2^d`. -/
theorem two_pow_add_eq_iff (a b c d : ℕ) :
    2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    let N := max (max a b) (max c d) + 1
    let fa : Fin N := ⟨a, by omega⟩
    let fb : Fin N := ⟨b, by omega⟩
    let fc : Fin N := ⟨c, by omega⟩
    let fd : Fin N := ⟨d, by omega⟩
    let u₁ := min fa fb
    let v₁ := max fa fb
    let u₂ := min fc fd
    let v₂ := max fc fd
    have hsum1 : 2 ^ u₁.1 + 2 ^ v₁.1 = 2 ^ a + 2 ^ b := by
      rcases le_total a b with hab | hba
      · have hmin : u₁ = fa := min_eq_left hab
        have hmax : v₁ = fb := max_eq_right hab
        rw [hmin, hmax]
      · have hmin : u₁ = fb := min_eq_right hba
        have hmax : v₁ = fa := max_eq_left hba
        rw [hmin, hmax, add_comm]
    have hsum2 : 2 ^ u₂.1 + 2 ^ v₂.1 = 2 ^ c + 2 ^ d := by
      rcases le_total c d with hcd | hdc
      · have hmin : u₂ = fc := min_eq_left hcd
        have hmax : v₂ = fd := max_eq_right hcd
        rw [hmin, hmax]
      · have hmin : u₂ = fd := min_eq_right hdc
        have hmax : v₂ = fc := max_eq_left hdc
        rw [hmin, hmax, add_comm]
    have heq_sum : 2 ^ u₁.1 + 2 ^ v₁.1 = 2 ^ u₂.1 + 2 ^ v₂.1 := by omega
    have hle1 : colexLe (u₁, v₁) (u₂, v₂) :=
      (colexLe_iff_two_pow_add min_le_max min_le_max).mpr (le_of_eq heq_sum)
    have hle2 : colexLe (u₂, v₂) (u₁, v₁) :=
      (colexLe_iff_two_pow_add min_le_max min_le_max).mpr (le_of_eq heq_sum.symm)
    have hpair := colexLe_antisymm hle1 hle2
    have hu : u₁.1 = u₂.1 := congrArg (fun p => p.1.1) hpair
    have hv : v₁.1 = v₂.1 := congrArg (fun p => p.2.1) hpair
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · left
      have hmin1 : u₁ = fa := min_eq_left hab
      have hmax1 : v₁ = fb := max_eq_right hab
      have hmin2 : u₂ = fc := min_eq_left hcd
      have hmax2 : v₂ = fd := max_eq_right hcd
      rw [hmin1, hmin2] at hu; rw [hmax1, hmax2] at hv
      exact ⟨hu, hv⟩
    · right
      have hmin1 : u₁ = fa := min_eq_left hab
      have hmax1 : v₁ = fb := max_eq_right hab
      have hmin2 : u₂ = fd := min_eq_right hdc
      have hmax2 : v₂ = fc := max_eq_left hdc
      rw [hmin1, hmin2] at hu; rw [hmax1, hmax2] at hv
      exact ⟨hu, hv⟩
    · right
      have hmin1 : u₁ = fb := min_eq_right hba
      have hmax1 : v₁ = fa := max_eq_left hba
      have hmin2 : u₂ = fc := min_eq_left hcd
      have hmax2 : v₂ = fd := max_eq_right hcd
      rw [hmin1, hmin2] at hu; rw [hmax1, hmax2] at hv
      exact ⟨hv, hu⟩
    · left
      have hmin1 : u₁ = fb := min_eq_right hba
      have hmax1 : v₁ = fa := max_eq_left hba
      have hmin2 : u₂ = fd := min_eq_right hdc
      have hmax2 : v₂ = fc := max_eq_left hdc
      rw [hmin1, hmin2] at hu; rw [hmax1, hmax2] at hv
      exact ⟨hv, hu⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ring

private theorem exists_nonzero_entry {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A ≠ 0) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 ≠ 0)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hA
  ext i j
  by_contra hij
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

/-- The colexicographically largest position `(i, j)` where a nonzero matrix `A` is nonzero. -/
noncomputable def colexMaxPos {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A ≠ 0) : Fin n × Fin n :=
  Classical.choose <|
    Finset.exists_max_image
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 ≠ 0))
      colexIdx (exists_nonzero_entry hA)

/-- The colex-leading entry `A (colexMaxPos A hA).1 (colexMaxPos A hA).2` is nonzero. -/
theorem colexMaxPos_ne_zero {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A ≠ 0) :
    A (colexMaxPos A hA).1 (colexMaxPos A hA).2 ≠ 0 := by
  have hspec := Classical.choose_spec <| Finset.exists_max_image
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 ≠ 0))
    colexIdx (exists_nonzero_entry hA)
  exact (Finset.mem_filter.mp hspec.1).2

/-- Every nonzero entry position of `A` precedes `colexMaxPos A hA` in colex order. -/
theorem colexLe_colexMaxPos {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A ≠ 0) {i j : Fin n} (hij : A i j ≠ 0) :
    colexLe (i, j) (colexMaxPos A hA) := by
  have hspec := Classical.choose_spec <| Finset.exists_max_image
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 ≠ 0))
    colexIdx (exists_nonzero_entry hA)
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact (colexIdx_le_iff (i, j) (colexMaxPos A hA)).mp (hspec.2 (i, j) hmem)

/-- For weakly symmetric `A ≠ 0`, `colexMaxPos A hA` lies in the upper triangle (`i ≤ j`). -/
theorem colexMaxPos_fst_le_snd {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hws : IsWeaklySymmetric A) (hA : A ≠ 0) :
    (colexMaxPos A hA).1 ≤ (colexMaxPos A hA).2 := by
  let p := colexMaxPos A hA
  have hp : A p.1 p.2 ≠ 0 := colexMaxPos_ne_zero A hA
  have hp_rev : A p.2 p.1 ≠ 0 := fun h => hp ((hws p.1 p.2).mpr h)
  rcases colexLe_colexMaxPos A hA hp_rev with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- For alternating `A ≠ 0`, `colexMaxPos A hA` lies strictly above the diagonal (`i < j`). -/
theorem colexMaxPos_fst_lt_snd {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA_alt : IsAlternating A) (hA : A ≠ 0) :
    (colexMaxPos A hA).1 < (colexMaxPos A hA).2 := by
  refine lt_of_le_of_ne (colexMaxPos_fst_le_snd hA_alt.weaklySymmetric hA) fun heq => ?_
  have hp := colexMaxPos_ne_zero A hA; rw [heq, hA_alt.1] at hp; exact hp rfl

/-- Binary edge weight `2^i + 2^j` is maximized over nonzero entries of weakly symmetric `A`
at `colexMaxPos A hA`. -/
theorem two_pow_add_le_colexMaxPos {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hws : IsWeaklySymmetric A) (hA : A ≠ 0)
    {i j : Fin n} (hij : A i j ≠ 0) :
    2 ^ i.1 + 2 ^ j.1 ≤ 2 ^ (colexMaxPos A hA).1.1 + 2 ^ (colexMaxPos A hA).2.1 := by
  have hαβ : (colexMaxPos A hA).1 ≤ (colexMaxPos A hA).2 := colexMaxPos_fst_le_snd hws hA
  let u := min i j
  let v := max i j
  have huv_le : u ≤ v := min_le_max
  have huv_nz : A u v ≠ 0 := by
    rcases le_total i j with h | h
    · have hu : u = i := min_eq_left h
      have hv : v = j := max_eq_right h
      rwa [hu, hv]
    · have hu : u = j := min_eq_right h
      have hv : v = i := max_eq_left h
      rw [hu, hv]
      exact fun h0 => hij ((hws i j).mpr h0)
  have hcolex : colexLe (u, v) (colexMaxPos A hA) := colexLe_colexMaxPos A hA huv_nz
  have hpow := (colexLe_iff_two_pow_add huv_le hαβ).mp hcolex
  rcases le_total i j with h | h
  · have hu : u = i := min_eq_left h
    have hv : v = j := max_eq_right h
    rwa [hu, hv] at hpow
  · have hu : u = j := min_eq_right h
    have hv : v = i := max_eq_left h
    rw [hu, hv, add_comm] at hpow
    exact hpow

/-- The undirected edge (or loop, when `i = j`) associated to `colexMaxPos A hA`. -/
noncomputable def colexEdge {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A ≠ 0) : Sym2 (Fin n) :=
  s((colexMaxPos A hA).1, (colexMaxPos A hA).2)

/-- The finite set of colex-leading edges/loops realized by nonzero elements of a subspace `S`. -/
noncomputable def matchingEdges {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e =>
    ∃ (A : Matrix (Fin n) (Fin n) F) (_ : A ∈ S) (h0 : A ≠ 0), colexEdge A h0 = e

/-- A set of undirected edges (possibly including loops) `M ⊆ E` is a matching when distinct
elements of `M` share no vertices. -/
def IsLoopMatching {n : ℕ} (E M : Finset (Sym2 (Fin n))) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : Fin n, v ∈ e₁ → v ∈ e₂ → False

/-- Vertex set of a single edge or loop `e : Sym2 (Fin n)`. -/
def edgeFinset {n : ℕ} (e : Sym2 (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (· ∈ e)

/-- `edgeFinset s(a, b)` equals the doubleton `{a, b}`. -/
theorem edgeFinset_pair {n : ℕ} (a b : Fin n) :
    edgeFinset s(a, b) = ({a, b} : Finset (Fin n)) := by
  ext x; simp [edgeFinset, Sym2.mem_iff]

/-- Cardinality of `edgeFinset s(a, b)`: `1` for loops and `2` for non-loop edges. -/
theorem edgeFinset_card {n : ℕ} (a b : Fin n) :
    (edgeFinset s(a, b)).card = if a = b then 1 else 2 := by
  rw [edgeFinset_pair]
  by_cases hab : a = b <;> first | (subst hab; simp) | simp [hab, Finset.card_pair hab]

/-- Vertices covered by a loop-edge matching `M`. -/
def coveredVerts {n : ℕ} (M : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ e ∈ M, v ∈ e

/-- Number of edges/loops in the largest matching of `E`. -/
noncomputable def matchingCount {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (Finset.univ.filter (IsLoopMatching E)).sup Finset.card

/-- Maximum number of vertices covered by a loop-edge matching in `E` (`μ(G)`). -/
noncomputable def loopMatchingWeight {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  (Finset.univ.filter (IsLoopMatching E)).sup (fun M => (coveredVerts M).card)

private theorem exists_mem_sup_eq {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, s.sup f = f a := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s has ih =>
      rw [Finset.sup_insert]
      by_cases hne : s.Nonempty
      · obtain ⟨b, hb, hsup⟩ := ih hne
        rw [hsup]
        rcases le_total (f a) (f b) with hle | hle
        · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
          simp [max_eq_right hle]
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          simp [max_eq_left hle]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩

private theorem coveredVerts_biUnion {n : ℕ} (M : Finset (Sym2 (Fin n))) :
    coveredVerts M = M.biUnion edgeFinset := by
  ext v
  simp [coveredVerts, edgeFinset]

private theorem edgeFinset_pairwiseDisjoint {n : ℕ} {E M : Finset (Sym2 (Fin n))}
    (hM : IsLoopMatching E M) :
    (M : Set (Sym2 (Fin n))).PairwiseDisjoint edgeFinset := by
  intro e₁ he₁ e₂ he₂ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hM.2 e₁ he₁ e₂ he₂ hne v (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2

private lemma prod_X_eq_monomial {k t : ℕ} {R : Type*} [CommRing R] (φ : Fin k → Fin t) :
    (∏ r : Fin k, (MvPolynomial.X (φ r) : MvPolynomial (Fin t) R)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter (fun r => φ r = j)).card)
        1 := by
  have hgen : ∀ S : Finset (Fin k),
      (∏ r ∈ S, (MvPolynomial.X (φ r) : MvPolynomial (Fin t) R)) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j => (S.filter (fun r => φ r = j)).card) 1 := by
    intro S
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
        have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin t => 0) = (0 : Fin t →₀ ℕ) := by
          ext j; simp
        rw [h0, MvPolynomial.monomial_zero']
        rfl
    | insert a S has ih =>
        rw [Finset.prod_insert has, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun m => MvPolynomial.monomial m (1 : R)) ?_
        ext j
        have hev : ∀ f : Fin t → ℕ, (Finsupp.equivFunOnFinite.symm f) j = f j :=
          fun f => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) j
        rw [Finsupp.add_apply, hev _, hev _, Finsupp.single_apply, Finset.filter_insert]
        by_cases hφ : φ a = j
        · have hnot : a ∉ S.filter (fun r => φ r = j) :=
            fun h => has (Finset.mem_filter.mp h).1
          simp [hφ, Finset.card_insert_of_notMem hnot, add_comm]
        · simp [hφ]
  exact hgen Finset.univ

private lemma sum_eq_sum_iff_of_le_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) (hsum : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  induction s using Finset.induction with
  | empty => intro i hi; exact absurd hi (Finset.notMem_empty _)
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has] at hsum
      have ha : f a ≤ g a := hle a (Finset.mem_insert_self _ _)
      have hs_le : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
        Finset.sum_le_sum fun i hi => hle i (Finset.mem_insert_of_mem hi)
      have ha_eq : f a = g a := by omega
      have hs_eq : ∑ i ∈ s, f i = ∑ i ∈ s, g i := by omega
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha_eq
      · exact ih (fun x hx => hle x (Finset.mem_insert_of_mem hx)) hs_eq i his

private structure MatchingData {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F)) (M : Finset (Sym2 (Fin n))) where
  -- Enumeration of edges in `M`.
  eEquiv : M ≃ Fin M.card
  -- Edge family indexed by `Fin M.card`.
  edges : Fin M.card → Sym2 (Fin n)
  -- Definition of `edges` via `eEquiv`.
  hedges_def : ∀ j : Fin M.card, edges j = (eEquiv.symm j).1
  -- Injectivity of `edges`.
  hedges_inj : Function.Injective edges
  -- Membership of `edges j` in `M`.
  hedges_mem : ∀ j : Fin M.card, edges j ∈ M
  -- Matrix in `S` witnessing each edge `edges j`.
  A : Fin M.card → Matrix (Fin n) (Fin n) F
  -- Subspace membership for `A j`.
  hAS : ∀ j : Fin M.card, A j ∈ S
  -- Nonzero property for `A j`.
  hA0 : ∀ j : Fin M.card, A j ≠ 0
  -- Colex-leading edge equality for `A j`.
  hAedge : ∀ j : Fin M.card, colexEdge (A j) (hA0 j) = edges j

private noncomputable def mkMatchingData {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F)) {M : Finset (Sym2 (Fin n))}
    (hM : IsLoopMatching (matchingEdges S) M) : MatchingData S M :=
  let eEquiv : M ≃ Fin M.card :=
    (Fintype.equivFin M).trans (Fin.castOrderIso (Fintype.card_coe M)).toEquiv
  let edges : Fin M.card → Sym2 (Fin n) := fun j => (eEquiv.symm j).1
  have hedges_mem : ∀ j : Fin M.card, edges j ∈ M := fun j => (eEquiv.symm j).2
  have hmat_ex : ∀ j : Fin M.card,
      ∃ (A : Matrix (Fin n) (Fin n) F) (_ : A ∈ S) (h0 : A ≠ 0), colexEdge A h0 = edges j :=
    fun j => (Finset.mem_filter.mp (hM.1 (hedges_mem j))).2
  { eEquiv := eEquiv
    edges := edges
    hedges_def := fun _ => rfl
    hedges_inj := fun _ _ h => eEquiv.symm.injective (Subtype.ext h)
    hedges_mem := hedges_mem
    A := fun j => Classical.choose (hmat_ex j)
    hAS := fun j => Classical.choose (Classical.choose_spec (hmat_ex j))
    hA0 := fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (hmat_ex j)))
    hAedge := fun j =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hmat_ex j))) }

private lemma linComboEntry_totalDegree_le {t : ℕ} {F : Type*} [CommRing F] [Nontrivial F]
    (c : Fin t → F) :
    (∑ j : Fin t, (MvPolynomial.X j : MvPolynomial (Fin t) F) * MvPolynomial.C (c j)).totalDegree ≤
      1 := by
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
  calc (MvPolynomial.X j * MvPolynomial.C (c j) : MvPolynomial (Fin t) F).totalDegree
      ≤ (MvPolynomial.X j : MvPolynomial (Fin t) F).totalDegree +
          (MvPolynomial.C (c j)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = 1 + 0 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

private lemma prod_linCombo_poly {k t : ℕ} {F : Type*} [CommRing F] (c : Fin t → Fin k → F) :
    (∏ r : Fin k, ∑ j : Fin t,
        (MvPolynomial.X j : MvPolynomial (Fin t) F) * MvPolynomial.C (c j r)) =
      ∑ φ : Fin k → Fin t, MvPolynomial.C (∏ r : Fin k, c (φ r) r) *
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j =>
            (Finset.univ.filter (fun r : Fin k => φ r = j)).card) 1 := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, mul_comm, prod_X_eq_monomial]

private lemma coeff_prod_linCombo_sum {k t : ℕ} {P : Type*} [Fintype P]
    {F : Type*} [CommRing F]
    (c0 : P → (Fin k → Fin t) → F) (deg : Fin t → ℕ) (p₀ : P) (φ₀ : Fin k → Fin t)
    (hcnt₀ : ∀ j : Fin t, (Finset.univ.filter (fun r : Fin k => φ₀ r = j)).card = deg j)
    (huniq : ∀ p φ, c0 p φ ≠ 0 →
      (∀ j : Fin t, (Finset.univ.filter (fun r : Fin k => φ r = j)).card = deg j) →
      p = p₀ ∧ φ = φ₀) :
    (∑ p : P, ∑ φ : Fin k → Fin t,
      MvPolynomial.C (c0 p φ) *
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j =>
            (Finset.univ.filter (fun r : Fin k => φ r = j)).card) 1).coeff
      (Finsupp.equivFunOnFinite.symm deg) = c0 p₀ φ₀ := by
  let μ : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm deg
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have hev : ∀ (f : Fin t → ℕ) (j : Fin t), (Finsupp.equivFunOnFinite.symm f) j = f j :=
    fun f j => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) j
  have hzero : ∀ p φ, p ≠ p₀ ∨ φ ≠ φ₀ →
      c0 p φ * (if Finsupp.equivFunOnFinite.symm
        (fun j => (Finset.univ.filter (fun r : Fin k => φ r = j)).card) = μ then 1 else 0) = 0 := by
    intro p φ hne
    split_ifs with hcond
    · have hcnt : ∀ j, (Finset.univ.filter (fun r : Fin k => φ r = j)).card = deg j := fun j => by
        simpa [μ, hev] using congrArg (fun m : Fin t →₀ ℕ => m j) hcond
      by_cases hc : c0 p φ = 0
      · simp [hc]
      · obtain ⟨rfl, rfl⟩ := huniq p φ hc hcnt
        rcases hne with h | h <;> exact absurd rfl h
    · simp
  rw [Finset.sum_eq_single p₀ (fun p _ hp => Finset.sum_eq_zero fun φ _ => hzero p φ (Or.inl hp))
    (fun h => absurd (Finset.mem_univ _) h)]
  refine (Finset.sum_eq_single φ₀ (fun φ _ hφ => hzero p₀ φ (Or.inr hφ))
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  have hcond0 : Finsupp.equivFunOnFinite.symm
      (fun j => (Finset.univ.filter (fun r : Fin k => φ₀ r = j)).card) = μ := by
    ext j; simpa [μ, hev] using hcnt₀ j
  simp [hcond0]

private lemma sum_pow_coveredVerts {n k : ℕ} {F : Type*} [Field F]
    {S : Submodule F (Matrix (Fin n) (Fin n) F)} {M : Finset (Sym2 (Fin n))}
    (hM : IsLoopMatching (matchingEdges S) M) (md : MatchingData S M)
    (embIso : Fin k ≃o coveredVerts M) :
    (∑ j : Fin M.card, ∑ v ∈ edgeFinset (md.edges j), 2 ^ v.1) =
      ∑ r : Fin k, 2 ^ (embIso r).1.1 := by
  have hcov : coveredVerts M = M.biUnion edgeFinset := coveredVerts_biUnion M
  have hbiU : (∑ j : Fin M.card, ∑ v ∈ edgeFinset (md.edges j), 2 ^ v.1) =
      ∑ v ∈ coveredVerts M, 2 ^ v.1 := by
    rw [hcov, Finset.sum_biUnion (edgeFinset_pairwiseDisjoint hM), ← Finset.sum_coe_sort M]
    exact Fintype.sum_equiv md.eEquiv.symm _ _ fun j => by rw [md.hedges_def]
  rw [hbiU, ← Finset.sum_coe_sort (coveredVerts M)]
  exact (Fintype.sum_equiv embIso (fun r => 2 ^ (embIso r).1.1)
    (fun v : coveredVerts M => 2 ^ v.1.1) fun _ => rfl).symm

private lemma linCombo_submatrix_map_eval {n t k : ℕ} {F : Type*} [CommRing F]
    (A : Fin t → Matrix (Fin n) (Fin n) F) (emb : Fin k → Fin n) (x : Fin t → F) :
    ((∑ j : Fin t, x j • A j).submatrix emb emb) =
      (Matrix.of fun r c =>
        ∑ j : Fin t, MvPolynomial.X j * MvPolynomial.C (A j (emb r) (emb c))).map
        (MvPolynomial.eval x) := by
  ext r c
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    mul_comm]

private lemma sum_fin_two_mul {t : ℕ} (g : Fin (2 * t) → ℕ) :
    (∑ s : Fin t, (g ⟨2 * s.1, by omega⟩ + g ⟨2 * s.1 + 1, by omega⟩)) = ∑ x : Fin (2 * t), g x := by
  let e : Fin t × Fin 2 ≃ Fin (2 * t) :=
    { toFun := fun sb => ⟨2 * sb.1.1 + sb.2.1, by have := sb.1.2; have := sb.2.2; omega⟩
      invFun := fun x => (⟨x.1 / 2, by have := x.2; omega⟩, ⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨s, b⟩ => by have := b.2; ext <;> dsimp <;> omega
      right_inv := fun x => by ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun sb => g (e sb)) g fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Meshulam (2017) Theorem 1.1: over any field with at least `3` elements, any weakly symmetric
matrix subspace `S` contains a matrix of rank at least the loop-matching vertex weight
`loopMatchingWeight (matchingEdges S)`. -/
theorem meshulam17_thm1_1_weakly_symm {n : ℕ} {F : Type*} [Field F]
    (hF3 : HasAtLeastCard F 3) (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (hws : ∀ A ∈ S, IsWeaklySymmetric A) :
    ∃ A ∈ S, loopMatchingWeight (matchingEdges S) ≤ A.rank := by
  have hnonempty : (Finset.univ.filter (IsLoopMatching (matchingEdges S))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hsup_eq⟩ :=
    exists_mem_sup_eq _ hnonempty (fun M => (coveredVerts M).card)
  have hM : IsLoopMatching (matchingEdges S) M := (Finset.mem_filter.mp hM_mem).2
  unfold loopMatchingWeight
  rw [hsup_eq]
  by_cases hM_empty : M = ∅
  · subst hM_empty; exact ⟨0, S.zero_mem, by simp [coveredVerts]⟩
  let md := mkMatchingData S hM
  let t := M.card
  let α : Fin t → Fin n := fun j => (colexMaxPos (md.A j) (md.hA0 j)).1
  let β : Fin t → Fin n := fun j => (colexMaxPos (md.A j) (md.hA0 j)).2
  have hαβ : ∀ j : Fin t, α j ≤ β j :=
    fun j => colexMaxPos_fst_le_snd (hws (md.A j) (md.hAS j)) (md.hA0 j)
  have hαβ_nz : ∀ j : Fin t, md.A j (α j) (β j) ≠ 0 := fun j => colexMaxPos_ne_zero (md.A j) (md.hA0 j)
  have hβα_nz : ∀ j : Fin t, md.A j (β j) (α j) ≠ 0 :=
    fun j h => hαβ_nz j ((hws (md.A j) (md.hAS j) (α j) (β j)).mpr h)
  let I := coveredVerts M
  let k := I.card
  let embIso : Fin k ≃o I := I.orderIsoOfFin rfl
  let emb : Fin k → Fin n := fun r => (embIso r).1
  have hemb_inj : Function.Injective emb := fun _ _ h => embIso.injective (Subtype.ext h)
  have hemb_mem : ∀ r : Fin k, emb r ∈ I := fun r => (embIso r).2
  let d : Fin t → ℕ := fun j => (edgeFinset (md.edges j)).card
  have hsum_d : ∑ j : Fin t, d j = k := by
    have hcard : k = ∑ e ∈ M, (edgeFinset e).card := by
      dsimp [k, I]; rw [coveredVerts_biUnion M, Finset.card_biUnion (edgeFinset_pairwiseDisjoint hM)]
    rw [hcard, ← Finset.sum_coe_sort M]
    exact Fintype.sum_equiv md.eEquiv.symm d (fun e : M => (edgeFinset e.1).card)
      fun j => by dsimp [d]; rw [md.hedges_def]
  let matPoly : Matrix (Fin k) (Fin k) (MvPolynomial (Fin t) F) :=
    Matrix.of fun r c => ∑ j : Fin t, MvPolynomial.X j * MvPolynomial.C (md.A j (emb r) (emb c))
  let f : MvPolynomial (Fin t) F := matPoly.det
  have hdeg : f.totalDegree ≤ ∑ j : Fin t, d j := by
    rw [hsum_d]; unfold f; rw [Matrix.det_apply']
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun σ _ => ?_)
    have hmul_le : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin t) F) *
        ∏ r : Fin k, matPoly (σ r) r).totalDegree ≤ (∏ r : Fin k, matPoly (σ r) r).totalDegree := by
      rw [← zsmul_eq_mul]; exact MvPolynomial.totalDegree_smul_le _ _
    refine le_trans hmul_le (le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_)
    calc (∑ r : Fin k, (matPoly (σ r) r).totalDegree)
        ≤ ∑ _r : Fin k, 1 := Finset.sum_le_sum fun r _ => linComboEntry_totalDegree_le _
      _ = k := by simp
  have huniq_v : ∀ r : Fin k, ∃! j : Fin t, emb r ∈ md.edges j := fun r => by
    obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp (hemb_mem r)).2
    refine ⟨md.eEquiv ⟨e, heM⟩, by simpa [md.hedges_def] using hve, fun j' hj' => ?_⟩
    by_contra hne
    exact hM.2 (md.edges j') (md.hedges_mem j') e heM
      (fun h => hne (md.eEquiv.symm.injective (Subtype.ext (by simpa [md.hedges_def] using h)))) (emb r) hj' hve
  let φ₀ : Fin k → Fin t := fun r => Classical.choose (huniq_v r)
  have hφ₀_mem : ∀ r : Fin k, emb r ∈ md.edges (φ₀ r) := fun r => (Classical.choose_spec (huniq_v r)).1
  have hφ₀_uniq : ∀ r : Fin k, ∀ j : Fin t, emb r ∈ md.edges j → j = φ₀ r :=
    fun r j hj => (Classical.choose_spec (huniq_v r)).2 j hj
  let partner : Fin k → Fin n := fun r => if emb r = α (φ₀ r) then β (φ₀ r) else α (φ₀ r)
  have hpartner_mem : ∀ r : Fin k, partner r ∈ I := fun r => by
    have hmem_e : partner r ∈ md.edges (φ₀ r) := by
      rw [← md.hAedge (φ₀ r)]; dsimp [partner, colexEdge, α, β]; split_ifs <;> simp [Sym2.mem_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, md.edges (φ₀ r), md.hedges_mem (φ₀ r), hmem_e⟩
  let σ₀Fun : Fin k → Fin k := fun r => embIso.symm ⟨partner r, hpartner_mem r⟩
  have hσ₀_emb : ∀ r : Fin k, emb (σ₀Fun r) = partner r := fun r =>
    congrArg Subtype.val (embIso.apply_symm_apply ⟨partner r, hpartner_mem r⟩)
  have hσ₀_inv : ∀ r : Fin k, σ₀Fun (σ₀Fun r) = r := fun r => by
    apply hemb_inj; rw [hσ₀_emb (σ₀Fun r)]
    have hmem_e : emb (σ₀Fun r) ∈ md.edges (φ₀ r) := by
      rw [hσ₀_emb r, ← md.hAedge (φ₀ r)]; dsimp [partner, colexEdge, α, β]; split_ifs <;> simp [Sym2.mem_iff]
    have hφ_eq : φ₀ (σ₀Fun r) = φ₀ r := (hφ₀_uniq (σ₀Fun r) (φ₀ r) hmem_e).symm
    have hcases : emb r = α (φ₀ r) ∨ emb r = β (φ₀ r) := by
      have hm := hφ₀_mem r; rw [← md.hAedge (φ₀ r)] at hm; simpa [colexEdge, α, β, Sym2.mem_iff] using hm
    dsimp [partner]; rw [hφ_eq, hσ₀_emb r]; dsimp [partner]
    by_cases h1 : emb r = α (φ₀ r)
    · by_cases h2 : β (φ₀ r) = α (φ₀ r) <;> simp [h1, h2]
    · rcases hcases with h | h
      · exact absurd h h1
      · simp [h1, h.symm]
  let σ₀ : Equiv.Perm (Fin k) := ⟨σ₀Fun, σ₀Fun, hσ₀_inv, hσ₀_inv⟩
  have hdeg_φ₀ : ∀ j : Fin t, (Finset.univ.filter (fun r : Fin k => φ₀ r = j)).card = d j := fun j => by
    refine Finset.card_bij (fun r _ => emb r)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2 ▸ hφ₀_mem r⟩)
      (fun _ _ _ _ h => hemb_inj h) fun v hv => ?_
    have hv_e : v ∈ md.edges j := (Finset.mem_filter.mp hv).2
    have hv_I : v ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, md.edges j, md.hedges_mem j, hv_e⟩
    let r : Fin k := embIso.symm ⟨v, hv_I⟩
    have hr_emb : emb r = v := congrArg Subtype.val (embIso.apply_symm_apply ⟨v, hv_I⟩)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ₀_uniq r j (by rwa [hr_emb])).symm⟩, hr_emb⟩
  have hterm_coeff : ∀ (σ : Equiv.Perm (Fin k)) (φ : Fin k → Fin t),
      ((Equiv.Perm.sign σ : ℤ) : F) * (∏ r : Fin k, md.A (φ r) (emb (σ r)) (emb r)) ≠ 0 →
      (∀ j : Fin t, (Finset.univ.filter (fun r : Fin k => φ r = j)).card = d j) →
      σ = σ₀ ∧ φ = φ₀ := by
    intro σ φ hprod hcnt
    have hfactor : ∀ r : Fin k, md.A (φ r) (emb (σ r)) (emb r) ≠ 0 := fun r hr =>
      hprod (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r) hr))
    have hsum_lhs : (∑ r : Fin k, (2 ^ (emb (σ r)).1 + 2 ^ (emb r).1)) = 2 * ∑ r : Fin k, 2 ^ (emb r).1 := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun r => 2 ^ (emb r).1), two_mul]
    have hsum_rhs : (∑ r : Fin k, (2 ^ (α (φ r)).1 + 2 ^ (β (φ r)).1)) = 2 * ∑ r : Fin k, 2 ^ (emb r).1 := by
      have hfib : (∑ r : Fin k, (2 ^ (α (φ r)).1 + 2 ^ (β (φ r)).1)) =
          ∑ j : Fin t, d j * (2 ^ (α j).1 + 2 ^ (β j).1) := by
        rw [← Finset.sum_fiberwise Finset.univ φ (fun r => 2 ^ (α (φ r)).1 + 2 ^ (β (φ r)).1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : (∑ r ∈ Finset.univ.filter (fun r => φ r = j), (2 ^ (α (φ r)).1 + 2 ^ (β (φ r)).1)) =
            ∑ _r ∈ Finset.univ.filter (fun r => φ r = j), (2 ^ (α j).1 + 2 ^ (β j).1) :=
          Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        rw [hc, Finset.sum_const, smul_eq_mul, hcnt j]
      have hpart : (∑ j : Fin t, d j * (2 ^ (α j).1 + 2 ^ (β j).1)) =
          2 * ∑ j : Fin t, ∑ v ∈ edgeFinset (md.edges j), 2 ^ v.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [d]; rw [← md.hAedge j, colexEdge, edgeFinset_card, edgeFinset_pair]
        change (if α j = β j then 1 else 2) * (2 ^ (α j).1 + 2 ^ (β j).1) =
          2 * ∑ v ∈ ({α j, β j} : Finset (Fin n)), 2 ^ v.1
        by_cases hαβ_eq : α j = β j
        · rw [hαβ_eq]; simp; ring
        · simp only [hαβ_eq, ↓reduceIte, Finset.sum_pair hαβ_eq]
      rw [hfib, hpart, sum_pow_coveredVerts hM md embIso]
    have heq_r := sum_eq_sum_iff_of_le_nat Finset.univ
      (fun r => 2 ^ (emb (σ r)).1 + 2 ^ (emb r).1) (fun r => 2 ^ (α (φ r)).1 + 2 ^ (β (φ r)).1)
      (fun r _ => two_pow_add_le_colexMaxPos (hws (md.A (φ r)) (md.hAS (φ r))) (md.hA0 (φ r)) (hfactor r))
      (hsum_lhs.trans hsum_rhs.symm)
    have hmatch_r : ∀ r : Fin k,
        (emb (σ r) = α (φ r) ∧ emb r = β (φ r)) ∨ (emb (σ r) = β (φ r) ∧ emb r = α (φ r)) := fun r => by
      rcases (two_pow_add_eq_iff _ _ _ _).mp (heq_r r (Finset.mem_univ r)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Fin.ext h1, Fin.ext h2⟩
      · right; exact ⟨Fin.ext h1, Fin.ext h2⟩
    have hφ_eq : φ = φ₀ := funext fun r => hφ₀_uniq r (φ r) <| by
      rw [← md.hAedge (φ r)]; dsimp [colexEdge, α, β] at *
      rcases hmatch_r r with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, Sym2.mem_iff]
    refine ⟨?_, hφ_eq⟩; ext r
    have hm := hmatch_r r; rw [hφ_eq] at hm
    have hpart_eq : emb (σ r) = partner r := by
      dsimp [partner]
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · split_ifs with h_eq
        · exact (h1.trans h_eq.symm).trans h2
        · exact h1
      · simp [h2, h1]
    exact congrArg Fin.val (hemb_inj (hpart_eq.trans (hσ₀_emb r).symm))
  have hf_exp : f = ∑ σ : Equiv.Perm (Fin k), ∑ φ : Fin k → Fin t,
      MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : F) * ∏ r : Fin k, md.A (φ r) (emb (σ r)) (emb r)) *
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter (fun r => φ r = j)).card) 1 := by
    unfold f; rw [Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ => ?_
    have hps := prod_linCombo_poly (F := F) (fun j r => md.A j (emb (σ r)) (emb r))
    have hsgn : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin t) F)) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
    simp only [matPoly, Matrix.of_apply] at *
    rw [hps, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ => ?_
    rw [hsgn, ← mul_assoc, ← map_mul]
  let μ : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  have hcoeff : f.coeff μ =
      ((Equiv.Perm.sign σ₀ : ℤ) : F) * ∏ r : Fin k, md.A (φ₀ r) (emb (σ₀ r)) (emb r) :=
    hf_exp ▸ coeff_prod_linCombo_sum _ d σ₀ φ₀ hdeg_φ₀ hterm_coeff
  have hcoeff_ne0 : f.coeff μ ≠ 0 := by
    rw [hcoeff]; apply mul_ne_zero
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
    · refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
      change md.A (φ₀ r) (emb (σ₀Fun r)) (emb r) ≠ 0; rw [hσ₀_emb r]
      have hm := hφ₀_mem r; rw [← md.hAedge (φ₀ r)] at hm
      have hcases : emb r = α (φ₀ r) ∨ emb r = β (φ₀ r) := by simpa [colexEdge, α, β, Sym2.mem_iff] using hm
      dsimp [partner]
      by_cases h1 : emb r = α (φ₀ r)
      · have hpos : (if emb r = α (φ₀ r) then β (φ₀ r) else α (φ₀ r)) = β (φ₀ r) := by simp [h1]
        rw [hpos, h1]; exact hβα_nz (φ₀ r)
      · have h2 : emb r = β (φ₀ r) := hcases.resolve_left h1
        have hneg : (if emb r = α (φ₀ r) then β (φ₀ r) else α (φ₀ r)) = α (φ₀ r) := by simp [h1]
        rw [hneg, h2]; exact hαβ_nz (φ₀ r)
  obtain ⟨S₀, hS₀⟩ := hF3
  have hd_lt : ∀ j : Fin t, d j < S₀.card := fun j => by
    dsimp [d]; rw [← md.hAedge j, colexEdge, edgeFinset_card]; split_ifs <;> omega
  obtain ⟨x, _, hx_eval⟩ := alon_combinatorial_nullstellensatz f d hdeg hcoeff_ne0 (fun _ => S₀) hd_lt
  let B : Matrix (Fin n) (Fin n) F := ∑ j : Fin t, x j • md.A j
  have hBdet : (B.submatrix emb emb).det ≠ 0 := by
    rw [linCombo_submatrix_map_eval md.A emb x]
    change ((MvPolynomial.eval x).mapMatrix matPoly).det ≠ 0
    rw [← RingHom.map_det]; exact hx_eval
  refine ⟨B, S.sum_mem fun j _ => S.smul_mem (x j) (md.hAS j), ?_⟩
  have hrk_sub : (B.submatrix emb emb).rank = k := by simpa using Matrix.rank_of_det_ne_zero hBdet
  exact le_trans (le_of_eq hrk_sub.symm) (Matrix.rank_submatrix_le B emb emb)



/-- Meshulam (2017) Theorem 1.2: over *every* field `F` (including `GF(2)`), any alternating
matrix subspace `S` contains a matrix of rank at least `2 * matchingCount (matchingEdges S)`. -/
theorem meshulam17_thm1_2_alternating {n : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin n) (Fin n) F))
    (halt : ∀ A ∈ S, IsAlternating A) :
    ∃ A ∈ S, 2 * matchingCount (matchingEdges S) ≤ A.rank := by
  have hnonempty : (Finset.univ.filter (IsLoopMatching (matchingEdges S))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hsup_eq⟩ := exists_mem_sup_eq _ hnonempty Finset.card
  have hM : IsLoopMatching (matchingEdges S) M := (Finset.mem_filter.mp hM_mem).2
  unfold matchingCount; rw [hsup_eq]
  by_cases hM_empty : M = ∅
  · subst hM_empty; exact ⟨0, S.zero_mem, by simp⟩
  let md := mkMatchingData S hM
  let t := M.card
  let α : Fin t → Fin n := fun j => (colexMaxPos (md.A j) (md.hA0 j)).1
  let β : Fin t → Fin n := fun j => (colexMaxPos (md.A j) (md.hA0 j)).2
  have hαβ : ∀ j : Fin t, α j < β j :=
    fun j => colexMaxPos_fst_lt_snd (halt (md.A j) (md.hAS j)) (md.hA0 j)
  have hαβ_nz : ∀ j : Fin t, md.A j (α j) (β j) ≠ 0 := fun j => colexMaxPos_ne_zero (md.A j) (md.hA0 j)
  let I := coveredVerts M
  have hI_card : I.card = 2 * t := by
    dsimp [I]
    rw [coveredVerts_biUnion M, Finset.card_biUnion (edgeFinset_pairwiseDisjoint hM), ← Finset.sum_coe_sort M,
      ← Fintype.sum_equiv md.eEquiv.symm (fun j => (edgeFinset (md.edges j)).card)
        (fun e : M => (edgeFinset e.1).card) fun j => by rw [md.hedges_def]]
    have htwo : ∀ j : Fin t, (edgeFinset (md.edges j)).card = 2 := fun j => by
      rw [← md.hAedge j, colexEdge, edgeFinset_card]
      change (if α j = β j then 1 else 2) = 2
      simp only [ne_of_lt (hαβ j), ↓reduceIte]
    simp [htwo, mul_comm, t]
  let embIso : Fin (2 * t) ≃o I := I.orderIsoOfFin hI_card
  let emb : Fin (2 * t) → Fin n := fun r => (embIso r).1
  have hemb_inj : Function.Injective emb := fun _ _ h => embIso.injective (Subtype.ext h)
  have hemb_strict : StrictMono emb := fun _ _ h => embIso.strictMono h
  have hdisj_pt : ∀ {j₁ j₂ : Fin t} {v : Fin n}, v ∈ md.edges j₁ → v ∈ md.edges j₂ → j₁ = j₂ := by
    intro j₁ j₂ v h1 h2; by_contra hne
    exact hM.2 (md.edges j₁) (md.hedges_mem j₁) (md.edges j₂) (md.hedges_mem j₂)
      (fun h => hne (md.hedges_inj h)) v h1 h2
  have hα_inj : Function.Injective α := fun j₁ j₂ hj =>
    hdisj_pt (v := α j₁) (by rw [← md.hAedge j₁]; dsimp [α, colexEdge]; simp [Sym2.mem_iff])
      (by rw [← md.hAedge j₂, hj]; dsimp [α, colexEdge]; simp [Sym2.mem_iff])
  let S_α : Finset (Fin n) := Finset.univ.image α
  have hSα_card : S_α.card = t := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
  let αIso : Fin t ≃o S_α := S_α.orderIsoOfFin hSα_card
  have hα_bij : ∀ s : Fin t, ∃! j : Fin t, α j = (αIso s).1 := fun s => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (αIso s).2
    exact ⟨j, hj, fun j' hj' => hα_inj (hj'.trans hj.symm)⟩
  let φ₀ : Fin t → Fin t := fun s => Classical.choose (hα_bij s)
  have hφ₀_spec : ∀ s : Fin t, α (φ₀ s) = (αIso s).1 := fun s => (Classical.choose_spec (hα_bij s)).1
  have hφ₀_inj : Function.Injective φ₀ := fun s₁ s₂ h =>
    αIso.injective (Subtype.ext (by rw [← hφ₀_spec s₁, h, hφ₀_spec s₂]))
  have hφ₀_strict : StrictMono (fun s => α (φ₀ s)) := fun s₁ s₂ hrs => by
    dsimp; rw [hφ₀_spec s₁, hφ₀_spec s₂]; exact αIso.strictMono hrs
  have hj_mem_I : ∀ j : Fin t, α j ∈ I ∧ β j ∈ I := fun j =>
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, md.edges j, md.hedges_mem j,
        by rw [← md.hAedge j]; dsimp [α, colexEdge]; simp [Sym2.mem_iff]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, md.edges j, md.hedges_mem j,
        by rw [← md.hAedge j]; dsimp [β, colexEdge]; simp [Sym2.mem_iff]⟩⟩
  let π₀Map : Fin (2 * t) → Fin (2 * t) := fun x =>
    let s : Fin t := ⟨x.1 / 2, by have := x.2; omega⟩
    if x.1 % 2 = 0 then embIso.symm ⟨α (φ₀ s), (hj_mem_I (φ₀ s)).1⟩
    else embIso.symm ⟨β (φ₀ s), (hj_mem_I (φ₀ s)).2⟩
  have hπ₀_inj : Function.Injective π₀Map := by
    intro x₁ x₂ hx
    let s₁ : Fin t := ⟨x₁.1 / 2, by have := x₁.2; omega⟩; let s₂ : Fin t := ⟨x₂.1 / 2, by have := x₂.2; omega⟩
    have hme : ∀ x : Fin (2 * t),
        emb (π₀Map x) = if x.1 % 2 = 0 then α (φ₀ ⟨x.1 / 2, by have := x.2; omega⟩)
          else β (φ₀ ⟨x.1 / 2, by have := x.2; omega⟩) := fun x => by
      dsimp [π₀Map, emb]; split_ifs <;> exact congrArg Subtype.val (embIso.apply_symm_apply _)
    have hv := congrArg emb hx; rw [hme x₁, hme x₂] at hv
    have hm_edge : ∀ j₁ j₂ : Fin t, α j₁ ≠ β j₂ := fun j₁ j₂ h => by
      have hjeq : j₁ = j₂ := hdisj_pt (v := α j₁)
        (by rw [← md.hAedge j₁]; dsimp [α, colexEdge]; simp [Sym2.mem_iff])
        (by rw [← md.hAedge j₂, h]; dsimp [β, colexEdge]; simp [Sym2.mem_iff])
      rw [hjeq] at h; exact ne_of_lt (hαβ j₂) h
    have hβ_inj : Function.Injective β := fun j₁ j₂ h =>
      hdisj_pt (v := β j₁) (by rw [← md.hAedge j₁]; dsimp [β, colexEdge]; simp [Sym2.mem_iff])
        (by rw [← md.hAedge j₂, h]; dsimp [β, colexEdge]; simp [Sym2.mem_iff])
    by_cases hp1 : x₁.1 % 2 = 0 <;> by_cases hp2 : x₂.1 % 2 = 0 <;> simp only [hp1, hp2, ↓reduceIte] at hv
    · have hss := congrArg Fin.val (hφ₀_inj (hα_inj hv)); ext; dsimp [s₁, s₂] at hss; omega
    · exact absurd hv (hm_edge (φ₀ s₁) (φ₀ s₂))
    · exact absurd hv.symm (hm_edge (φ₀ s₂) (φ₀ s₁))
    · have hss := congrArg Fin.val (hφ₀_inj (hβ_inj hv)); ext; dsimp [s₁, s₂] at hss; omega
  let π₀Perm : Equiv.Perm (Fin (2 * t)) := Equiv.ofBijective π₀Map (Finite.injective_iff_bijective.mp hπ₀_inj)
  have hπ₀_even : ∀ s : Fin t, emb (π₀Perm ⟨2 * s.1, by have := s.2; omega⟩) = α (φ₀ s) := fun s => by
    have hmod : (2 * s.1) % 2 = 0 := by omega
    have hdiv : (⟨(2 * s.1) / 2, by have := s.2; omega⟩ : Fin t) = s := by ext; simp
    change emb (π₀Map ⟨2 * s.1, by have := s.2; omega⟩) = α (φ₀ s)
    dsimp [π₀Map, emb]; simp only [hmod, ↓reduceIte, hdiv]
    exact congrArg Subtype.val (embIso.apply_symm_apply _)
  have hπ₀_odd : ∀ s : Fin t, emb (π₀Perm ⟨2 * s.1 + 1, by have := s.2; omega⟩) = β (φ₀ s) := fun s => by
    have hmod : ¬ (2 * s.1 + 1) % 2 = 0 := by omega
    have hdiv : (⟨(2 * s.1 + 1) / 2, by have := s.2; omega⟩ : Fin t) = s := by ext; simp; omega
    change emb (π₀Map ⟨2 * s.1 + 1, by have := s.2; omega⟩) = β (φ₀ s)
    dsimp [π₀Map, emb]; simp only [hmod, ↓reduceIte, hdiv]
    exact congrArg Subtype.val (embIso.apply_symm_apply _)
  let π₀ : PfPerm t := ⟨π₀Perm,
    fun s => by rw [← hemb_strict.lt_iff_lt, hπ₀_even s, hπ₀_odd s]; exact hαβ (φ₀ s),
    fun r s hrs => by rw [← hemb_strict.lt_iff_lt, hπ₀_even r, hπ₀_even s]; exact hφ₀_strict hrs⟩
  let matPoly : Matrix (Fin (2 * t)) (Fin (2 * t)) (MvPolynomial (Fin t) F) :=
    Matrix.of fun r c => ∑ j : Fin t, MvPolynomial.X j * MvPolynomial.C (md.A j (emb r) (emb c))
  let f : MvPolynomial (Fin t) F := pfaffian matPoly
  let d : Fin t → ℕ := fun _ => 1
  have hdeg : f.totalDegree ≤ ∑ j : Fin t, d j := by
    rw [show (∑ j : Fin t, d j) = t by simp [d]]; unfold f pfaffian
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun π _ => ?_); unfold pfTerm
    have hmul_le : (((Equiv.Perm.sign π.1 : ℤ) : MvPolynomial (Fin t) F) *
        ∏ s : Fin t, matPoly (π.1 ⟨2 * s.1, by have := s.2; omega⟩)
          (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)).totalDegree ≤
        (∏ s : Fin t, matPoly (π.1 ⟨2 * s.1, by have := s.2; omega⟩)
          (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)).totalDegree := by
      rw [← zsmul_eq_mul]; exact MvPolynomial.totalDegree_smul_le _ _
    refine le_trans hmul_le (le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_)
    calc (∑ s : Fin t, (matPoly (π.1 ⟨2 * s.1, by have := s.2; omega⟩)
            (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)).totalDegree)
        ≤ ∑ _s : Fin t, 1 := Finset.sum_le_sum fun s _ => linComboEntry_totalDegree_le _
      _ = t := by simp
  have hterm_coeff : ∀ (π : PfPerm t) (φ : Fin t → Fin t),
      ((Equiv.Perm.sign π.1 : ℤ) : F) *
        (∏ s : Fin t, md.A (φ s) (emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩))
          (emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩))) ≠ 0 →
      (∀ j : Fin t, (Finset.univ.filter (fun s : Fin t => φ s = j)).card = 1) →
      π = π₀ ∧ φ = φ₀ := by
    intro π φ hprod hcnt
    have hfactor : ∀ s : Fin t,
        md.A (φ s) (emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩))
          (emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)) ≠ 0 :=
      fun s hs => hprod (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) hs))
    have hsum_lhs : (∑ s : Fin t, (2 ^ (emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩)).1 +
        2 ^ (emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)).1)) = ∑ r : Fin (2 * t), 2 ^ (emb r).1 := by
      rw [sum_fin_two_mul (fun x => 2 ^ (emb (π.1 x)).1)]; exact Equiv.sum_comp π.1 (fun x => 2 ^ (emb x).1)
    have hsum_rhs : (∑ s : Fin t, (2 ^ (α (φ s)).1 + 2 ^ (β (φ s)).1)) = ∑ r : Fin (2 * t), 2 ^ (emb r).1 := by
      have hbij : Function.Bijective φ := by
        rw [← Finite.injective_iff_bijective]; intro s₁ s₂ h; by_contra hne
        have hsub : ({s₁, s₂} : Finset (Fin t)) ⊆ Finset.univ.filter (fun s => φ s = φ s₁) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩
        have h2 := calc 2 = ({s₁, s₂} : Finset (Fin t)).card := (Finset.card_pair hne).symm
          _ ≤ (Finset.univ.filter (fun s => φ s = φ s₁)).card := Finset.card_le_card hsub
        have h1 := hcnt (φ s₁); omega
      have hpart : (∑ j : Fin t, (2 ^ (α j).1 + 2 ^ (β j).1)) =
          ∑ j : Fin t, ∑ v ∈ edgeFinset (md.edges j), 2 ^ v.1 :=
        Finset.sum_congr rfl fun j _ => by
          rw [← md.hAedge j, colexEdge, edgeFinset_pair]
          change 2 ^ (α j).1 + 2 ^ (β j).1 = ∑ v ∈ ({α j, β j} : Finset (Fin n)), 2 ^ v.1
          exact (Finset.sum_pair (f := fun v : Fin n => 2 ^ v.1) (ne_of_lt (hαβ j))).symm
      rw [Fintype.sum_bijective φ hbij (fun s => 2 ^ (α (φ s)).1 + 2 ^ (β (φ s)).1)
          (fun j => 2 ^ (α j).1 + 2 ^ (β j).1) (fun _ => rfl), hpart, sum_pow_coveredVerts hM md embIso]
    have heq_s := sum_eq_sum_iff_of_le_nat Finset.univ
      (fun s => 2 ^ (emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩)).1 +
        2 ^ (emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)).1)
      (fun s => 2 ^ (α (φ s)).1 + 2 ^ (β (φ s)).1)
      (fun s _ => two_pow_add_le_colexMaxPos (halt (md.A (φ s)) (md.hAS (φ s))).weaklySymmetric
        (md.hA0 (φ s)) (hfactor s))
      (hsum_lhs.trans hsum_rhs.symm)
    have hmatch_s : ∀ s : Fin t,
        emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩) = α (φ s) ∧
        emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩) = β (φ s) := fun s => by
      have hord_emb := hemb_strict (π.2.1 s)
      rcases (two_pow_add_eq_iff _ _ _ _).mp (heq_s s (Finset.mem_univ s)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Fin.ext h1, Fin.ext h2⟩
      · exfalso
        have h1' : emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩) = β (φ s) := Fin.ext h1
        have h2' : emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩) = α (φ s) := Fin.ext h2
        rw [h1', h2'] at hord_emb; exact absurd (lt_trans (hαβ (φ s)) hord_emb) (lt_irrefl _)
    have hφ_strict : StrictMono (fun s => α (φ s)) := fun r s hrs => by
      dsimp; rw [← (hmatch_s r).1, ← (hmatch_s s).1]; exact hemb_strict (π.2.2 r s hrs)
    have hφ_eq : φ = φ₀ := by
      let emb1 : Fin t ↪o Fin n := OrderEmbedding.ofStrictMono (fun s => α (φ s)) hφ_strict
      let emb2 : Fin t ↪o Fin n := OrderEmbedding.ofStrictMono (fun s => α (φ₀ s)) hφ₀_strict
      have hbij : Function.Bijective φ := (Finite.injective_iff_bijective).mp fun _ _ h =>
        hφ_strict.injective (by simp [h])
      have hbij0 : Function.Bijective φ₀ := (Finite.injective_iff_bijective).mp hφ₀_inj
      have hr : Set.range emb1 = Set.range emb2 := by
        ext v
        change (∃ s : Fin t, α (φ s) = v) ↔ (∃ s : Fin t, α (φ₀ s) = v)
        exact ⟨fun ⟨s, hs⟩ => ⟨(hbij0.2 (φ s)).choose, by rw [(hbij0.2 (φ s)).choose_spec]; exact hs⟩,
          fun ⟨s, hs⟩ => ⟨(hbij.2 (φ₀ s)).choose, by rw [(hbij.2 (φ₀ s)).choose_spec]; exact hs⟩⟩
      exact funext fun s => hα_inj (congrArg (fun g : Fin t ↪o Fin n => g s) (OrderEmbedding.eq_of_range_eq hr))
    refine ⟨Subtype.ext (Equiv.ext fun x => ?_), hφ_eq⟩
    have hxlt : x.1 < 2 * t := x.2
    by_cases hp : x.1 % 2 = 0
    · have hidx : x = ⟨2 * (x.1 / 2), by omega⟩ := by ext; dsimp; omega
      rw [hidx]; apply hemb_inj
      have hm := (hmatch_s ⟨x.1 / 2, by omega⟩).1; rw [hφ_eq] at hm
      change emb (π.1 ⟨2 * (x.1 / 2), by omega⟩) = emb (π₀Perm ⟨2 * (x.1 / 2), by omega⟩)
      rw [hm, hπ₀_even ⟨x.1 / 2, by omega⟩]
    · have hidx : x = ⟨2 * (x.1 / 2) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx]; apply hemb_inj
      have hm := (hmatch_s ⟨x.1 / 2, by omega⟩).2; rw [hφ_eq] at hm
      change emb (π.1 ⟨2 * (x.1 / 2) + 1, by omega⟩) = emb (π₀Perm ⟨2 * (x.1 / 2) + 1, by omega⟩)
      rw [hm, hπ₀_odd ⟨x.1 / 2, by omega⟩]
  have hf_exp : f = ∑ π : PfPerm t, ∑ φ : Fin t → Fin t,
      MvPolynomial.C (((Equiv.Perm.sign π.1 : ℤ) : F) *
        ∏ s : Fin t, md.A (φ s) (emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩))
          (emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩))) *
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter (fun s => φ s = j)).card) 1 := by
    unfold f pfaffian; refine Finset.sum_congr rfl fun π _ => ?_; unfold pfTerm
    have hps := prod_linCombo_poly (F := F)
      (fun j (s : Fin t) => md.A j (emb (π.1 ⟨2 * s.1, by have := s.2; omega⟩))
        (emb (π.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)))
    have hsgn : (((Equiv.Perm.sign π.1 : ℤ) : MvPolynomial (Fin t) F)) =
        MvPolynomial.C ((Equiv.Perm.sign π.1 : ℤ) : F) := by simp
    simp only [matPoly, Matrix.of_apply] at *
    rw [hps, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ => ?_
    rw [hsgn, ← mul_assoc, ← map_mul]
  let μ : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  have hcnt_φ₀ : ∀ j : Fin t, (Finset.univ.filter (fun s : Fin t => φ₀ s = j)).card = 1 := fun j => by
    obtain ⟨s₀, hs₀⟩ := (Finite.injective_iff_bijective.mp hφ₀_inj).2 j
    have heq : Finset.univ.filter (fun s : Fin t => φ₀ s = j) = {s₀} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hφ₀_inj (h.trans hs₀.symm), fun h => h ▸ hs₀⟩
    rw [heq, Finset.card_singleton]
  have hcoeff : f.coeff μ =
      ((Equiv.Perm.sign π₀.1 : ℤ) : F) *
        ∏ s : Fin t, md.A (φ₀ s) (emb (π₀.1 ⟨2 * s.1, by have := s.2; omega⟩))
          (emb (π₀.1 ⟨2 * s.1 + 1, by have := s.2; omega⟩)) :=
    hf_exp ▸ coeff_prod_linCombo_sum _ d π₀ φ₀ hcnt_φ₀ hterm_coeff
  have hcoeff_ne0 : f.coeff μ ≠ 0 := by
    rw [hcoeff]; apply mul_ne_zero
    · rcases Int.units_eq_one_or (Equiv.Perm.sign π₀.1) with h | h <;> simp [h]
    · refine Finset.prod_ne_zero_iff.mpr fun s _ => ?_
      change md.A (φ₀ s) (emb (π₀Perm ⟨2 * s.1, by have := s.2; omega⟩))
        (emb (π₀Perm ⟨2 * s.1 + 1, by have := s.2; omega⟩)) ≠ 0
      rw [hπ₀_even s, hπ₀_odd s]; exact hαβ_nz (φ₀ s)
  let S₀ : Finset F := {0, 1}
  have hd_lt : ∀ j : Fin t, d j < S₀.card := fun j => by simp [d, S₀, Finset.card_pair zero_ne_one]
  obtain ⟨x, _, hx_eval⟩ := alon_combinatorial_nullstellensatz f d hdeg hcoeff_ne0 (fun _ => S₀) hd_lt
  let B : Matrix (Fin n) (Fin n) F := ∑ j : Fin t, x j • md.A j
  have hBsub_alt : IsAlternating (B.submatrix emb emb) := by
    constructor
    · intro r; have h0 : ∀ j : Fin t, md.A j (emb r) (emb r) = 0 := fun j => (halt _ (md.hAS j)).1 _
      simp [B, Matrix.sum_apply, h0]
    · intro r c
      simp only [Matrix.submatrix_apply, B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [(halt (md.A j) (md.hAS j)).2, mul_neg]
  have hBpf : pfaffian (B.submatrix emb emb) ≠ 0 := by
    rw [linCombo_submatrix_map_eval md.A emb x, pfaffian_map (MvPolynomial.eval x)]; exact hx_eval
  have hBdet : (B.submatrix emb emb).det ≠ 0 := by
    rw [det_eq_pfaffian_sq _ hBsub_alt]; exact pow_ne_zero 2 hBpf
  refine ⟨B, S.sum_mem fun j _ => S.smul_mem (x j) (md.hAS j), ?_⟩
  have hrk_sub : (B.submatrix emb emb).rank = 2 * t := by simpa using Matrix.rank_of_det_ne_zero hBdet
  exact le_trans (le_of_eq hrk_sub.symm) (Matrix.rank_submatrix_le B emb emb)




/-- Block anti-diagonal lift `[[0, A], [A, 0]]` of an `n × n` matrix to a `2n × 2n` matrix. -/
def symBlockLift {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j =>
    if h1 : i.1 < n then
      if h2 : n ≤ j.1 then A ⟨i.1, h1⟩ ⟨j.1 - n, by omega⟩ else 0
    else
      if h2 : j.1 < n then A ⟨i.1 - n, by omega⟩ ⟨j.1, h2⟩ else 0

/-- Over `ZMod 2`, the off-diagonal block lift `symBlockLift A` of a symmetric matrix `A` is alternating. -/
theorem symBlockLift_isAlternating_gf2 {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hsym : Aᵀ = A) : IsAlternating (symBlockLift A) := by
  constructor
  · intro i; dsimp [symBlockLift]
    by_cases hi : i.1 < n
    · simp [hi, show ¬ n ≤ i.1 by omega]
    · simp [hi]
  · intro i j
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    have hsym_entry : ∀ a b : Fin n, A a b = A b a :=
      fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym b) a
    rw [hneg]; dsimp [symBlockLift]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · simp [hi, hj, show ¬ n ≤ i.1 by omega, show ¬ n ≤ j.1 by omega]
    · simp [hi, hj, show n ≤ j.1 by omega, hsym_entry]
    · simp [hi, hj, show n ≤ i.1 by omega, hsym_entry]
    · simp [hi, hj]

/-- Colex-leading position of `symBlockLift A` shifts the column coordinate of `colexMaxPos A` by `n`. -/
theorem colexMaxPos_symBlockLift {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (_hws : IsWeaklySymmetric A) (hA : A ≠ 0) (hL : symBlockLift A ≠ 0) :
    colexMaxPos (symBlockLift A) hL =
      (⟨(colexMaxPos A hA).1.1, by omega⟩, ⟨n + (colexMaxPos A hA).2.1, by omega⟩) := by
  let α := (colexMaxPos A hA).1; let β := (colexMaxPos A hA).2
  let target : Fin (2 * n) × Fin (2 * n) := (⟨α.1, by omega⟩, ⟨n + β.1, by omega⟩)
  have htarget_nz : symBlockLift A target.1 target.2 ≠ 0 := by
    have heq : (⟨n + β.1 - n, by omega⟩ : Fin n) = β := by ext; simp
    have ha : (⟨α.1, by omega⟩ : Fin n) = α := by ext; rfl
    simpa [symBlockLift, target, α.2, show n ≤ n + β.1 by omega, heq, ha] using colexMaxPos_ne_zero A hA
  have hle1 := colexLe_colexMaxPos (symBlockLift A) hL htarget_nz
  have hle2 : colexLe (colexMaxPos (symBlockLift A) hL) target := by
    let q := colexMaxPos (symBlockLift A) hL
    have hq_nz : symBlockLift A q.1 q.2 ≠ 0 := colexMaxPos_ne_zero (symBlockLift A) hL
    dsimp [symBlockLift] at hq_nz
    by_cases h1 : q.1.1 < n
    · simp only [h1, ↓reduceDIte] at hq_nz
      split_ifs at hq_nz with h2
      · rcases colexLe_colexMaxPos A hA hq_nz with hlt | ⟨heq, hle⟩
        · left; exact Fin.lt_def.mpr (by have : q.2.1 - n < β.1 := hlt; change q.2.1 < n + β.1; omega)
        · right; refine ⟨Fin.ext ?_, Fin.le_def.mpr hle⟩
          have := congrArg Fin.val heq; dsimp at this; change q.2.1 = n + β.1; omega
      · exact absurd rfl hq_nz
    · simp only [h1, ↓reduceDIte] at hq_nz
      split_ifs at hq_nz with h2
      · left; exact Fin.lt_def.mpr (by change q.2.1 < n + β.1; omega)
      · exact absurd rfl hq_nz
  exact colexLe_antisymm hle2 hle1

private theorem symBlockLift_rank_le {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) : (symBlockLift A).rank ≤ 2 * A.rank := by
  let M := symBlockLift A
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  let topMap : (Fin n → F) →ₗ[F] (Fin (2 * n) → F) :=
    { toFun := fun v j => if h : n ≤ j.1 then v ⟨j.1 - n, by omega⟩ else 0
      map_add' := fun _ _ => by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ => by ext j; dsimp; split_ifs <;> simp }
  let botMap : (Fin n → F) →ₗ[F] (Fin (2 * n) → F) :=
    { toFun := fun v j => if h : j.1 < n then v ⟨j.1, h⟩ else 0
      map_add' := fun _ _ => by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ => by ext j; dsimp; split_ifs <;> simp }
  let rowSpanA : Submodule F (Fin n → F) := Submodule.span F (Set.range fun i => A i)
  let U := rowSpanA.map topMap; let V := rowSpanA.map botMap
  have hspan_le : Submodule.span F (Set.range (Mᵀ).col) ≤ U ⊔ V := by
    rw [Submodule.span_le]; rintro v ⟨i, rfl⟩
    by_cases hi : i.1 < n
    · refine Submodule.mem_sup_left ⟨A ⟨i.1, hi⟩, Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
      ext j; dsimp [Matrix.col_apply, Matrix.transpose_apply, M, symBlockLift, topMap]
      simp only [hi, ↓reduceDIte]
    · refine Submodule.mem_sup_right ⟨A ⟨i.1 - n, by omega⟩, Submodule.subset_span ⟨⟨i.1 - n, by omega⟩, rfl⟩, ?_⟩
      ext j; dsimp [Matrix.col_apply, Matrix.transpose_apply, M, symBlockLift, botMap]
      simp only [hi, ↓reduceDIte]
  have hrkA : Module.finrank F rowSpanA = A.rank := by rw [Matrix.rank_eq_finrank_span_row]; rfl
  calc Module.finrank F (Submodule.span F (Set.range (Mᵀ).col))
      ≤ Module.finrank F ↥(U ⊔ V) := Submodule.finrank_mono hspan_le
    _ ≤ Module.finrank F ↥(U ⊔ V) + Module.finrank F ↥(U ⊓ V) := Nat.le_add_right _ _
    _ = Module.finrank F ↥U + Module.finrank F ↥V := Submodule.finrank_sup_add_finrank_inf_eq U V
    _ ≤ Module.finrank F ↥rowSpanA + Module.finrank F ↥rowSpanA :=
        Nat.add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)
    _ = 2 * A.rank := by rw [hrkA, two_mul]

private lemma mem_matchingEdges {n : ℕ} {F : Type*} [Field F]
    {S : Submodule F (Matrix (Fin n) (Fin n) F)} {e : Sym2 (Fin n)} :
    e ∈ matchingEdges S ↔
      ∃ (A : Matrix (Fin n) (Fin n) F) (_ : A ∈ S) (h0 : A ≠ 0), colexEdge A h0 = e := by
  unfold matchingEdges; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Meshulam (2017) Corollary 1.3: for any subspace `S` of symmetric `n × n` matrices over `GF(2)`,
some `A ∈ S` satisfies `matchingCount (matchingEdges S) ≤ A.rank`. -/
theorem meshulam17_cor1_3_gf2_symmetric {n : ℕ}
    (S : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hsym : ∀ A ∈ S, Aᵀ = A) : ∃ A ∈ S, matchingCount (matchingEdges S) ≤ A.rank := by
  have hnonempty : (Finset.univ.filter (IsLoopMatching (matchingEdges S))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hsup_eq⟩ := exists_mem_sup_eq _ hnonempty Finset.card
  have hM : IsLoopMatching (matchingEdges S) M := (Finset.mem_filter.mp hM_mem).2
  unfold matchingCount; rw [hsup_eq]
  by_cases hM_empty : M = ∅
  · subst hM_empty; exact ⟨0, S.zero_mem, by simp⟩
  let md := mkMatchingData S hM
  let liftHom : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
    { toFun := symBlockLift
      map_add' := fun A B => by ext i j; simp only [symBlockLift, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
      map_smul' := fun c A => by
        ext i j; simp only [symBlockLift, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
  let S_lift := S.map liftHom
  have hS_lift_alt : ∀ L ∈ S_lift, IsAlternating L := by
    rintro L ⟨A, hA, rfl⟩; exact symBlockLift_isAlternating_gf2 (hsym A hA)
  let α : Fin M.card → Fin n := fun j => (colexMaxPos (md.A j) (md.hA0 j)).1
  let β : Fin M.card → Fin n := fun j => (colexMaxPos (md.A j) (md.hA0 j)).2
  let liftEdge : Fin M.card → Sym2 (Fin (2 * n)) := fun j => s(⟨(α j).1, by omega⟩, ⟨n + (β j).1, by omega⟩)
  let M_lift : Finset (Sym2 (Fin (2 * n))) := Finset.univ.image liftEdge
  have hM_lift_in : M_lift ⊆ matchingEdges S_lift := by
    intro e' he'; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'
    have hL0 : symBlockLift (md.A j) ≠ 0 := fun h => by
      apply md.hA0 j; ext i k
      simpa [symBlockLift, i.2, show n ≤ n + k.1 by omega] using
        congrFun (congrFun h ⟨i.1, by omega⟩) ⟨n + k.1, by omega⟩
    have hmax := colexMaxPos_symBlockLift
      (IsWeaklySymmetric.of_transpose_eq (hsym (md.A j) (md.hAS j))) (md.hA0 j) hL0
    rw [mem_matchingEdges]
    refine ⟨symBlockLift (md.A j), ⟨md.A j, md.hAS j, rfl⟩, hL0, ?_⟩
    unfold colexEdge; rw [hmax]
  have hdisj_idx : ∀ {j₁ j₂ : Fin M.card} {v : Fin (2 * n)},
      j₁ ≠ j₂ → v ∈ liftEdge j₁ → v ∈ liftEdge j₂ → False := by
    intro j₁ j₂ v hjne hv1 hv2
    have hpt : ∀ {a b : Fin M.card} {x : Fin n}, x ∈ md.edges a → x ∈ md.edges b → a = b :=
      fun {a b x} h1 h2 => by
        by_contra hne
        exact hM.2 (md.edges a) (md.hedges_mem a) (md.edges b) (md.hedges_mem b)
          (fun h => hne (md.hedges_inj h)) x h1 h2
    simp only [liftEdge, Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · have hα : α j₁ = α j₂ := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      exact hjne (hpt (x := α j₁) (by rw [← md.hAedge j₁]; dsimp [α, colexEdge]; simp [Sym2.mem_iff])
        (by rw [← md.hAedge j₂, hα]; dsimp [α, colexEdge]; simp [Sym2.mem_iff]))
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega
    · have hβ : β j₁ = β j₂ := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      exact hjne (hpt (x := β j₁) (by rw [← md.hAedge j₁]; dsimp [β, colexEdge]; simp [Sym2.mem_iff])
        (by rw [← md.hAedge j₂, hβ]; dsimp [β, colexEdge]; simp [Sym2.mem_iff]))
  have hlift_inj : Function.Injective liftEdge := fun j₁ j₂ h => by
    by_contra hjne
    apply hdisj_idx (v := ⟨(α j₁).1, by omega⟩) hjne (by simp [liftEdge, Sym2.mem_iff])
    rw [← h]; simp [liftEdge, Sym2.mem_iff]
  have hM_lift_match : IsLoopMatching (matchingEdges S_lift) M_lift := by
    refine ⟨hM_lift_in, fun l₁ hl1 l₂ hl2 hlne v hv1 hv2 => ?_⟩
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hl1; obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hl2
    exact hdisj_idx (fun h => hlne (congrArg liftEdge h)) hv1 hv2
  have hcnt_le : M.card ≤ matchingCount (matchingEdges S_lift) := by
    have hcard : M_lift.card = M.card := by
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fin]
    unfold matchingCount; exact hcard ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_lift_match⟩)
  obtain ⟨L, ⟨A, hAS, rfl⟩, hLrk⟩ := meshulam17_thm1_2_alternating S_lift hS_lift_alt
  refine ⟨A, hAS, ?_⟩
  have h2m : 2 * M.card ≤ (symBlockLift A).rank := le_trans (Nat.mul_le_mul_left 2 hcnt_le) hLrk
  have hrk_le : (symBlockLift A).rank ≤ 2 * A.rank := symBlockLift_rank_le A
  omega

private lemma colexMaxPos_eq_of_le {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A ≠ 0) {p : Fin n × Fin n} (hp : A p.1 p.2 ≠ 0)
    (hmax : ∀ q : Fin n × Fin n, A q.1 q.2 ≠ 0 → colexLe q p) : colexMaxPos A hA = p :=
  colexLe_antisymm (hmax _ (colexMaxPos_ne_zero A hA)) (colexLe_colexMaxPos A hA hp)

private lemma card_le_loopMatchingWeight {n : ℕ} {E M : Finset (Sym2 (Fin n))}
    (hM : IsLoopMatching E M) : (coveredVerts M).card ≤ loopMatchingWeight E := by
  unfold loopMatchingWeight
  exact Finset.le_sup (f := fun S0 => (coveredVerts S0).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)

/-- Negative control for Meshulam (2017) Theorem 1.1:
1. Over `GF(2)`, the `3 × 3` symmetric subspace `span {A₁, A₂}` with
   `A₁ = !![0,0,0; 0,0,1; 0,1,1]` and `A₂ = !![1,1,0; 1,0,0; 0,0,0]` has
   `loopMatchingWeight (matchingEdges S) = 3` yet every matrix in `S` has `rank < 3`.
2. Over any field `F`, the non-weakly-symmetric `2 × 2` subspace `span {!![0, 1; 0, 0]}`
   has `loopMatchingWeight = 2` yet maximum rank `< 2`. -/
theorem meshulam17_rem2_gf2_counterexamples :
    (∃ (S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))),
      (∀ A ∈ S, IsWeaklySymmetric A) ∧ 3 ≤ loopMatchingWeight (matchingEdges S) ∧ ∀ A ∈ S, A.rank < 3) ∧
    (∀ (F : Type*) [Field F], ∃ (S : Submodule F (Matrix (Fin 2) (Fin 2) F)),
      2 ≤ loopMatchingWeight (matchingEdges S) ∧ ∀ A ∈ S, A.rank < 2) := by
  have fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have z2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  constructor
  · let A₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 0; 0, 0, 1; 0, 1, 1]
    let A₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 1, 0, 0; 0, 0, 0]
    let S : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) := Submodule.span (ZMod 2) {A₁, A₂}
    refine ⟨S, ?_, ?_, ?_⟩
    · have hT1 : A₁ᵀ = A₁ := by
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;> simp [Matrix.transpose_apply, A₁]
      have hT2 : A₂ᵀ = A₂ := by
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;> simp [Matrix.transpose_apply, A₂]
      intro A hA; obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hA
      apply IsWeaklySymmetric.of_transpose_eq; simp [Matrix.transpose_add, Matrix.transpose_smul, hT1, hT2]
    · have hA1_ne : A₁ ≠ 0 := fun h => by have := congrFun (congrFun h 2) 2; simp [A₁] at this
      have hA2_ne : A₂ ≠ 0 := fun h => by have := congrFun (congrFun h 0) 1; simp [A₂] at this
      have hpos1 : colexMaxPos A₁ hA1_ne = (2, 2) := by
        refine colexMaxPos_eq_of_le hA1_ne (by simp [A₁]) fun ⟨q1, q2⟩ _ => ?_
        rcases fin3_cases q2 with rfl | rfl | rfl
        · left; exact Fin.lt_def.mpr (by norm_num)
        · left; exact Fin.lt_def.mpr (by norm_num)
        · right; refine ⟨rfl, Fin.le_def.mpr ?_⟩; rcases fin3_cases q1 with rfl | rfl | rfl <;> norm_num
      have hpos2 : colexMaxPos A₂ hA2_ne = (0, 1) := by
        refine colexMaxPos_eq_of_le hA2_ne (by simp [A₂]) fun q hq => ?_
        rcases q with ⟨q1, q2⟩
        rcases fin3_cases q1 with rfl | rfl | rfl <;> rcases fin3_cases q2 with rfl | rfl | rfl
        · exact Or.inl (Fin.lt_def.mpr (by decide))
        · exact Or.inr ⟨rfl, le_rfl⟩
        · exfalso; simp [A₂] at hq
        · exact Or.inl (Fin.lt_def.mpr (by decide))
        · exfalso; simp [A₂] at hq
        · exfalso; simp [A₂] at hq
        · exfalso; simp [A₂] at hq
        · exfalso; simp [A₂] at hq
        · exfalso; simp [A₂] at hq
      let M : Finset (Sym2 (Fin 3)) := {s(0, 1), s(2, 2)}
      have hM_match : IsLoopMatching (matchingEdges S) M := by
        refine ⟨fun e he => ?_, fun e₁ he1 e₂ he2 hne v hv1 hv2 => ?_⟩
        · rw [mem_matchingEdges]; rcases Finset.mem_insert.mp he with rfl | he2
          · refine ⟨A₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), hA2_ne, ?_⟩
            unfold colexEdge; rw [hpos2]
          · rw [Finset.mem_singleton.mp he2]; refine ⟨A₁, Submodule.subset_span (Set.mem_insert _ _), hA1_ne, ?_⟩
            unfold colexEdge; rw [hpos1]
        · simp only [M, Finset.mem_insert, Finset.mem_singleton] at he1 he2
          rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
          · exact hne rfl
          · simp only [Sym2.mem_iff] at hv1 hv2; rcases hv1 with rfl | rfl <;> simp at hv2
          · simp only [Sym2.mem_iff] at hv1 hv2; rcases hv2 with rfl | rfl <;> simp at hv1
          · exact hne rfl
      have hcov : coveredVerts M = Finset.univ := by
        ext v; simp only [coveredVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, M,
          Finset.mem_insert, Finset.mem_singleton]
        rcases fin3_cases v with rfl | rfl | rfl
        · exact ⟨s(0, 1), by simp, by simp⟩
        · exact ⟨s(0, 1), by simp, by simp⟩
        · exact ⟨s(2, 2), by simp, by simp⟩
      have hwt : 3 ≤ (coveredVerts M).card := by rw [hcov, Finset.card_univ, Fintype.card_fin]
      exact le_trans hwt (card_le_loopMatchingWeight hM_match)
    · intro A hA; obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hA
      have hrk_span2 : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (r0 r1 : Fin 3),
          (∀ r : Fin 3, M.row r ∈ Submodule.span (ZMod 2) {M.row r0, M.row r1}) → M.rank < 3 := by
        intro M r0 r1 hr; rw [Matrix.rank_eq_finrank_span_row]
        let rows : Finset (Fin 3 → ZMod 2) := {M.row r0, M.row r1}
        have hle : Submodule.span (ZMod 2) (Set.range M.row) ≤
            Submodule.span (ZMod 2) (rows : Set (Fin 3 → ZMod 2)) := by
          rw [Submodule.span_le]; rintro v ⟨r, rfl⟩; simpa [rows] using hr r
        calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.row))
            ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (rows : Set (Fin 3 → ZMod 2))) :=
              Submodule.finrank_mono hle
          _ ≤ rows.card := finrank_span_finset_le_card rows
          _ ≤ 2 := Finset.card_le_two
          _ < 3 := by omega
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases z2_cases c₁ with rfl | rfl <;> rcases z2_cases c₂ with rfl | rfl
      · rw [zero_smul, zero_smul, add_zero, Matrix.rank_zero]; omega
      · refine hrk_span2 (0 • A₁ + 1 • A₂) 0 1 fun r => ?_; rcases fin3_cases r with rfl | rfl | rfl
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · have hz : ((0 : ZMod 2) • A₁ + (1 : ZMod 2) • A₂).row 2 = 0 := by
            ext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp [A₁, A₂]
          change ((0 : ZMod 2) • A₁ + (1 : ZMod 2) • A₂).row 2 ∈ _
          rw [hz]; exact Submodule.zero_mem _
      · refine hrk_span2 (1 • A₁ + 0 • A₂) 1 2 fun r => ?_; rcases fin3_cases r with rfl | rfl | rfl
        · have hz : ((1 : ZMod 2) • A₁ + (0 : ZMod 2) • A₂).row 0 = 0 := by
            ext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp [A₁, A₂]
          change ((1 : ZMod 2) • A₁ + (0 : ZMod 2) • A₂).row 0 ∈ _
          rw [hz]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      · refine hrk_span2 (1 • A₁ + 1 • A₂) 0 1 fun r => ?_; rcases fin3_cases r with rfl | rfl | rfl
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · have hr2 : ((1 : ZMod 2) • A₁ + (1 : ZMod 2) • A₂).row 2 =
              ((1 : ZMod 2) • A₁ + (1 : ZMod 2) • A₂).row 0 +
                ((1 : ZMod 2) • A₁ + (1 : ZMod 2) • A₂).row 1 := by
            ext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp [A₁, A₂, h11]
          change ((1 : ZMod 2) • A₁ + (1 : ZMod 2) • A₂).row 2 ∈ _
          rw [hr2]
          exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · intro F _; let A₁ : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
    let S : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F {A₁}
    refine ⟨S, ?_, ?_⟩
    · have hA1_ne : A₁ ≠ 0 := fun h => by have h01 := congrFun (congrFun h 0) 1; simp [A₁] at h01
      have hpos1 : colexMaxPos A₁ hA1_ne = (0, 1) := by
        refine colexMaxPos_eq_of_le hA1_ne (by simp [A₁]) fun ⟨q1, q2⟩ hq => ?_
        rcases fin2_cases q1 with rfl | rfl <;> rcases fin2_cases q2 with rfl | rfl <;>
          first | (exfalso; simp [A₁] at hq; done) | (right; exact ⟨rfl, le_rfl⟩)
      let M : Finset (Sym2 (Fin 2)) := {s(0, 1)}
      have hM_match : IsLoopMatching (matchingEdges S) M := by
        refine ⟨fun e he => ?_, fun e₁ he1 e₂ he2 hne _ _ _ => ?_⟩
        · rw [mem_matchingEdges, Finset.mem_singleton.mp he]
          refine ⟨A₁, Submodule.subset_span rfl, hA1_ne, ?_⟩; unfold colexEdge; rw [hpos1]
        · rw [Finset.mem_singleton.mp he1, Finset.mem_singleton.mp he2] at hne; exact hne rfl
      have hcov : coveredVerts M = Finset.univ := by
        ext v; simp only [coveredVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, M, Finset.mem_singleton]
        rcases fin2_cases v with rfl | rfl <;> exact ⟨s(0, 1), rfl, by simp⟩
      have hwt : 2 ≤ (coveredVerts M).card := by rw [hcov, Finset.card_univ, Fintype.card_fin]
      exact le_trans hwt (card_le_loopMatchingWeight hM_match)
    · intro A hA; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
      rw [Matrix.rank_eq_finrank_span_cols]
      have hcol0 : (c • A₁).col 0 = 0 := by ext i; rcases fin2_cases i with rfl | rfl <;> simp [A₁]
      let cols : Finset (Fin 2 → F) := {(c • A₁).col 1}
      have hle : Submodule.span F (Set.range (c • A₁).col) ≤ Submodule.span F (cols : Set (Fin 2 → F)) := by
        rw [Submodule.span_le]; rintro v ⟨j, rfl⟩
        rcases fin2_cases j with rfl | rfl
        · rw [hcol0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (by simp [cols])
      calc Module.finrank F (Submodule.span F (Set.range (c • A₁).col))
          ≤ Module.finrank F (Submodule.span F (cols : Set (Fin 2 → F))) := Submodule.finrank_mono hle
        _ ≤ cols.card := finrank_span_finset_le_card cols
        _ = 1 := Finset.card_singleton _
        _ < 2 := by omega

end MeshulamRankBounds

end PNP.Meshulam17PfaffianNullstellensatzCore
