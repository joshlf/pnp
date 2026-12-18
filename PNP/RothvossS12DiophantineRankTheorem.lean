/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RothvossS12AdditiveBasisKnapsackCore

/-!
# Diophantine Non-Approximability, Theorem 9, and Quadratic Chvatal Rank (Theorem 1)

This module completes the main construction and proof of Thomas Rothvoss and Laura Sanita,
*"0/1 Polytopes with Quadratic Chvatal Rank"* (*IPCO 2013*, `doi:10.1007/978-3-642-36694-9_30`;
*Operations Research* 2017, `doi:10.1287/opre.2016.1549`; `arXiv:1204.4753v1`, Sections 5-6),
entirely over `Rat`, `Int`, and `Nat` on top of `PNP.RothvossS12AdditiveBasisKnapsackCore` with zero
extra Mathlib imports.

## Main Components

1. **Elementary Breakpoint Reduction (`Section 1`):**
   - `breakpoint_exists_rat`: piecewise-linear `l1`-norm minimization over `{a_i / atilde_i}`
     without calculus or real-number limits, plus `breakpoint_nonzero_of_approx`.
2. **Hard-Instance Parameters and Counting Bounds (`Section 2`):**
   - `hardM`, `hardKb`, `hardD`, `hardKJ`, `qMaxBound`, arithmetic bounds for `n >= 2^21`, and the
     union-bound inequality `hard_union_bound_nat` (`kb * (D + 1) * (m * D) * 2^m < 64^kJ`).
3. **Double-Markov Projection and Deterministic Hard Vector Existence (`Section 3`):**
   - `decodeWeights`, `goodValues`, bucket-width cardinality bound `goodValues_card_mul_64_le`,
     `double_markov_good_subset`, `IsHardBase`, and `lem8_exists_hard_base` (repaired Lemma 8).
4. **Theorem 9 and Main Theorem 1 (`Section 4`):**
   - `dyadic_bucket_cover`, `paddedWeights_hard_props`, `thm9_critical_lower_bound`,
     `thm9_minCritical_lower_bound`, `thm1_rank_of_hard_base`, `thm1_quadratic_chvatal_rank`, and
     `thm1_all_pos_n_quadratic_rank`.
-/

set_option autoImplicit false

namespace PNP.RothvossS12

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore

/-! ## Section 1: Elementary Breakpoint Reduction for `l1NormRat` -/

section BreakpointReduction

private theorem abs_sub_of_le {x y : Rat} (h : y <= x) : |x - y| = x - y :=
  abs_of_nonneg (sub_nonneg.mpr h)

private theorem abs_sub_of_ge {x y : Rat} (h : x <= y) : |x - y| = y - x := by
  rw [abs_sub_comm]
  exact abs_of_nonneg (sub_nonneg.mpr h)

private theorem sum_disjoint_three {n : Nat} (S L R : Finset (Fin n)) (f : Fin n -> Rat)
    (hLR : Disjoint L R) (hU : Union.union L R = S) :
    Finset.sum Finset.univ f =
      Finset.sum L f + Finset.sum R f + Finset.sum (Finset.univ \ S) f := by
  have hsplit : Finset.sum (Finset.univ \ S) f + Finset.sum S f = Finset.sum Finset.univ f :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have hLR_sum : Finset.sum S f = Finset.sum L f + Finset.sum R f := by
    rw [<- hU, Finset.sum_union hLR]
  rw [hLR_sum] at hsplit
  linarith

/-- Elementary breakpoint reduction: if `atilde : Fin m -> Nat` is nonzero, then
`lam -> ||lam * atilde - a||_1` attains a value `<= f(lam)` at some ratio `a iStar / atilde iStar`
with `0 < atilde iStar`. -/
theorem breakpoint_exists_rat {m : Nat} (a atilde : Fin m -> Nat)
    (hne : exists i : Fin m, 0 < atilde i) (lam : Rat) :
    exists iStar : Fin m, 0 < atilde iStar /\
      l1NormRat (scaleVec ((a iStar : Rat) / (atilde iStar : Rat)) (natVecToRat atilde) -
        natVecToRat a) <=
        l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a) := by
  let S_pos : Finset (Fin m) := Finset.univ.filter (fun i => 0 < atilde i)
  let rho : Fin m -> Rat := fun i => (a i : Rat) / (atilde i : Rat)
  let L_set : Finset (Fin m) := S_pos.filter (fun i => rho i <= lam)
  let R_set : Finset (Fin m) := S_pos.filter (fun i => lam < rho i)
  have hS_ne : S_pos.Nonempty := by
    cases hne with | intro i hi =>
    exact Exists.intro i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))
  have hLR_disj : Disjoint L_set R_set := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    have h1 := (Finset.mem_filter.mp hiL).2
    have h2 := (Finset.mem_filter.mp hiR).2
    linarith
  have hLR_eq : Union.union L_set R_set = S_pos := by
    ext i
    simp only [L_set, R_set, Finset.mem_union, Finset.mem_filter]
    constructor
    . intro h
      rcases h with h1 | h2
      . exact h1.1
      . exact h2.1
    . intro hi
      by_cases hle : rho i <= lam
      . exact Or.inl (And.intro hi hle)
      . exact Or.inr (And.intro hi (lt_of_not_ge hle))
  have hL_mul : forall (t : Rat) (i : Fin m), Membership.mem L_set i -> rho i <= t ->
      (a i : Rat) <= t * (atilde i : Rat) := by
    intro t i hi hrt
    have hi_pos : (0 : Rat) < (atilde i : Rat) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have heq : (a i : Rat) = rho i * (atilde i : Rat) := by
      unfold rho
      field_simp [ne_of_gt hi_pos]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hrt (le_of_lt hi_pos)
  have hR_mul : forall (t : Rat) (i : Fin m), Membership.mem R_set i -> t <= rho i ->
      t * (atilde i : Rat) <= (a i : Rat) := by
    intro t i hi htr
    have hi_pos : (0 : Rat) < (atilde i : Rat) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have heq : (a i : Rat) = rho i * (atilde i : Rat) := by
      unfold rho
      field_simp [ne_of_gt hi_pos]
    rw [heq]
    exact mul_le_mul_of_nonneg_right htr (le_of_lt hi_pos)
  by_cases hL_ne : L_set.Nonempty
  . by_cases hR_ne : R_set.Nonempty
    . cases Finset.exists_max_image L_set rho hL_ne with | intro iL hiL =>
      cases Finset.exists_min_image R_set rho hR_ne with | intro iR hiR =>
      let tL : Rat := rho iL
      let tR : Rat := rho iR
      have htL_le : tL <= lam := (Finset.mem_filter.mp hiL.1).2
      have hlam_lt_tR : lam < tR := (Finset.mem_filter.mp hiR.1).2
      have heval : forall t : Rat, tL <= t -> t <= tR ->
          l1NormRat (scaleVec t (natVecToRat atilde) - natVecToRat a) =
            (Finset.sum L_set (fun i => (atilde i : Rat)) -
              Finset.sum R_set (fun i => (atilde i : Rat))) * t +
            (Finset.sum R_set (fun i => (a i : Rat)) -
              Finset.sum L_set (fun i => (a i : Rat)) +
              Finset.sum (Finset.univ \ S_pos) (fun i => (a i : Rat))) := by
        intro t h1 h2
        unfold l1NormRat
        rw [sum_disjoint_three S_pos L_set R_set _ hLR_disj hLR_eq]
        have hsumL : Finset.sum L_set (fun i =>
            |(scaleVec t (natVecToRat atilde) - natVecToRat a) i|) =
            Finset.sum L_set (fun i => t * (atilde i : Rat) - (a i : Rat)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Pi.sub_apply, scaleVec, natVecToRat]
          exact abs_sub_of_le (hL_mul t i hi (le_trans (hiL.2 i hi) h1))
        have hsumR : Finset.sum R_set (fun i =>
            |(scaleVec t (natVecToRat atilde) - natVecToRat a) i|) =
            Finset.sum R_set (fun i => (a i : Rat) - t * (atilde i : Rat)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Pi.sub_apply, scaleVec, natVecToRat]
          exact abs_sub_of_ge (hR_mul t i hi (le_trans h2 (hiR.2 i hi)))
        have hsumZ : Finset.sum (Finset.univ \ S_pos) (fun i =>
            |(scaleVec t (natVecToRat atilde) - natVecToRat a) i|) =
            Finset.sum (Finset.univ \ S_pos) (fun i => (a i : Rat)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnot : Not (0 < atilde i) := fun hp =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hp))
          have hz : atilde i = 0 := Nat.eq_zero_of_not_pos hnot
          have hnn : (0 : Rat) <= (a i : Rat) := Nat.cast_nonneg (a i)
          simp only [Pi.sub_apply, scaleVec, natVecToRat, hz, Nat.cast_zero, mul_zero, zero_sub,
            abs_neg]
          exact abs_of_nonneg hnn
        rw [hsumL, hsumR, hsumZ, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          <- Finset.mul_sum, <- Finset.mul_sum]
        ring
      let A : Rat :=
        Finset.sum L_set (fun i => (atilde i : Rat)) -
          Finset.sum R_set (fun i => (atilde i : Rat))
      by_cases hA : 0 <= A
      . refine Exists.intro iL
          (And.intro (Finset.mem_filter.mp (Finset.mem_filter.mp hiL.1).1).2 ?_)
        rw [heval tL (le_refl tL) (le_trans htL_le (le_of_lt hlam_lt_tR)),
          heval lam htL_le (le_of_lt hlam_lt_tR)]
        change A * tL + _ <= A * lam + _
        linarith [mul_le_mul_of_nonneg_left htL_le hA]
      . refine Exists.intro iR
          (And.intro (Finset.mem_filter.mp (Finset.mem_filter.mp hiR.1).1).2 ?_)
        rw [heval tR (le_trans htL_le (le_of_lt hlam_lt_tR)) (le_refl tR),
          heval lam htL_le (le_of_lt hlam_lt_tR)]
        change A * tR + _ <= A * lam + _
        have hAneg : A <= 0 := le_of_not_ge hA
        have hm := mul_le_mul_of_nonpos_left (le_of_lt hlam_lt_tR) hAneg
        linarith
    . have hR_empty : R_set = EmptyCollection.emptyCollection := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact hR_ne (Exists.intro i hi)
      have hL_eq : L_set = S_pos := by
        rw [<- hLR_eq, hR_empty, Finset.union_empty]
      have hL_ne2 : L_set.Nonempty := by rw [hL_eq]; exact hS_ne
      cases Finset.exists_max_image L_set rho hL_ne2 with | intro iL hiL =>
      let tL : Rat := rho iL
      have htL_le : tL <= lam := (Finset.mem_filter.mp hiL.1).2
      refine Exists.intro iL
        (And.intro (Finset.mem_filter.mp (Finset.mem_filter.mp hiL.1).1).2 ?_)
      unfold l1NormRat
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply, scaleVec, natVecToRat]
      by_cases hi : 0 < atilde i
      . have hiLset : Membership.mem L_set i := by
          rw [hL_eq]
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi)
        have h1 : (a i : Rat) <= tL * (atilde i : Rat) :=
          hL_mul tL i hiLset (hiL.2 i hiLset)
        have h2 : (a i : Rat) <= lam * (atilde i : Rat) :=
          hL_mul lam i hiLset (le_trans (hiL.2 i hiLset) htL_le)
        rw [abs_sub_of_le h1, abs_sub_of_le h2]
        have hm := mul_le_mul_of_nonneg_right htL_le (Nat.cast_nonneg (atilde i))
        linarith
      . have hz : atilde i = 0 := Nat.eq_zero_of_not_pos hi
        simp only [hz, Nat.cast_zero, mul_zero, le_refl]
  . have hL_empty : L_set = EmptyCollection.emptyCollection := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact hL_ne (Exists.intro i hi)
    have hR_eq : R_set = S_pos := by
      rw [<- hLR_eq, hL_empty, Finset.empty_union]
    have hR_ne2 : R_set.Nonempty := by rw [hR_eq]; exact hS_ne
    cases Finset.exists_min_image R_set rho hR_ne2 with | intro iR hiR =>
    let tR : Rat := rho iR
    have hlam_lt : lam < tR := (Finset.mem_filter.mp hiR.1).2
    refine Exists.intro iR
      (And.intro (Finset.mem_filter.mp (Finset.mem_filter.mp hiR.1).1).2 ?_)
    unfold l1NormRat
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply, scaleVec, natVecToRat]
    by_cases hi : 0 < atilde i
    . have hiRset : Membership.mem R_set i := by
        rw [hR_eq]
        exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi)
      have h1 : tR * (atilde i : Rat) <= (a i : Rat) :=
        hR_mul tR i hiRset (hiR.2 i hiRset)
      have h2 : lam * (atilde i : Rat) <= (a i : Rat) :=
        hR_mul lam i hiRset (le_trans (le_of_lt hlam_lt) (hiR.2 i hiRset))
      rw [abs_sub_of_ge h1, abs_sub_of_ge h2]
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hlam_lt) (Nat.cast_nonneg (atilde i))
      linarith
    . have hz : atilde i = 0 := Nat.eq_zero_of_not_pos hi
      simp only [hz, Nat.cast_zero, mul_zero, le_refl]

/-- If `10 <= r` and `||lam * atilde - a||_1 <= 100 * (1 / 2^r) * m * D` with `a_i >= D > 0`
and `m > 0`, then `atilde` cannot be identically `0`. -/
theorem breakpoint_nonzero_of_approx {m D r : Nat} (hm : 0 < m) (hD : 0 < D) (hr : 10 <= r)
    {a atilde : Fin m -> Nat} (ha : forall i : Fin m, D <= a i) {lam : Rat}
    (happrox : l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a) <=
      100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat)) :
    exists i : Fin m, 0 < atilde i := by
  by_cases hex : exists i : Fin m, 0 < atilde i
  . exact hex
  . exfalso
    have hall0 : forall i : Fin m, atilde i = 0 := fun i =>
      Nat.eq_zero_of_not_pos (fun hpos => hex (Exists.intro i hpos))
    have hnorm_eq : l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a) =
        (l1NormNat a : Rat) := by
      unfold l1NormRat l1NormNat
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnn : (0 : Rat) <= (a i : Rat) := Nat.cast_nonneg (a i)
      simp only [Pi.sub_apply, scaleVec, natVecToRat, hall0 i, Nat.cast_zero, mul_zero, zero_sub,
        abs_neg]
      exact abs_of_nonneg hnn
    have ha_sum : m * D <= l1NormNat a := by
      unfold l1NormNat
      calc m * D = Finset.sum (Finset.univ : Finset (Fin m)) (fun _ => D) := by simp
        _ <= Finset.sum Finset.univ a := Finset.sum_le_sum fun i _ => ha i
    have hpow : (1024 : Rat) <= (2 ^ r : Rat) := by
      have hnat : 2 ^ 10 <= 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      have hq : ((2 ^ 10 : Nat) : Rat) <= ((2 ^ r : Nat) : Rat) := Nat.cast_le.mpr hnat
      push_cast at hq
      exact hq
    have hpow_pos : (0 : Rat) < (2 ^ r : Rat) := by linarith
    have hm_pos : (0 : Rat) < (m : Rat) := Nat.cast_pos.mpr hm
    have hD_pos : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hD
    have h100 : 100 * ((1 : Rat) / (2 ^ r : Rat)) < 1 := by
      have hdiv : (1 : Rat) / (2 ^ r : Rat) <= (1 : Rat) / 1024 :=
        one_div_le_one_div_of_le (by norm_num) hpow
      linarith
    have hlt : 100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat) < (m : Rat) * (D : Rat) := by
      have hmd : (0 : Rat) < (m : Rat) * (D : Rat) := mul_pos hm_pos hD_pos
      have hmul := mul_lt_mul_of_pos_right h100 hmd
      linarith
    have hle_a : (m : Rat) * (D : Rat) <= (l1NormNat a : Rat) := by exact_mod_cast ha_sum
    linarith

end BreakpointReduction

/-! ## Section 2: Hard-Instance Parameters and Counting Inequalities -/

section HardParams

/-- Half-dimension `m = n / 2` for the semi-random knapsack block. -/
def hardM (n : Nat) : Nat := n / 2

/-- Bit-width exponent `kb = n / 16 - 1` (`2^(kb + 1) = 2^(n / 16)`). -/
def hardKb (n : Nat) : Nat := n / 16 - 1

/-- Range scale `D = 2^kb` so `a_j in [D, 2*D] <= [1, 2^(n / 16)]`. -/
def hardD (n : Nat) : Nat := 2 ^ (hardKb n)

/-- Subset size `kJ = ceil(m / 4) = (m + 3) / 4` used in the double-Markov projection. -/
def hardKJ (n : Nat) : Nat := (hardM n + 3) / 4

/-- Exact `Nat` cap on `q = atilde_i` in `goodValues`: `0` when `r < 16`, else `2^(r - 16)`. -/
def qMaxBound (r : Nat) : Nat := if r < 16 then 0 else 2 ^ (r - 16)

private theorem sixteen_mul_add_lt_pow (t : Nat) (ht : 9 <= t) :
    16 * t + 16 < 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hbase : t + 1 = 9
    . rw [hbase]; decide
    . have ht9 : 9 <= t := by omega
      have hih := ih ht9
      have hpow : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
        have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]; ring
      rw [hpow]
      omega

private theorem poly_lt_pow_two (s : Nat) (hs : 16 <= s) :
    32 * (s + 1) ^ 2 < 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hbase : s + 1 = 16
    . rw [hbase]; decide
    . have hs16 : 16 <= s := by omega
      have hih := ih hs16
      have hstep : (s + 2) ^ 2 <= 2 * (s + 1) ^ 2 := by nlinarith
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; ring
      rw [hpow]
      nlinarith

/-- Parameter bounds for `n >= 2^21`: positivity, padding fit, `n + 1 <= D`, and `8 * kb <= m`. -/
theorem hardParams_bounds (n : Nat) (hn : 2 ^ 21 <= n) :
    2 ^ 20 <= hardM n /\
    16 <= hardKb n /\
    hardKb n + 1 = n / 16 /\
    0 < hardD n /\
    hardM n + 3 * (hardKb n + 2) + 2 <= n /\
    n + 1 <= hardD n /\
    8 * hardKb n <= hardM n /\
    4 * hardKJ n >= hardM n := by
  have hn_val : 2097152 <= n := by
    have hpow : 2 ^ 21 = 2097152 := by decide
    omega
  have hm_lo : 2 ^ 20 <= hardM n := by unfold hardM; omega
  have hkb_lo : 16 <= hardKb n := by unfold hardKb; omega
  have hkb_succ : hardKb n + 1 = n / 16 := by unfold hardKb; omega
  have hD_pos : 0 < hardD n := Nat.pow_pos (by decide)
  have hfit : hardM n + 3 * (hardKb n + 2) + 2 <= n := by
    unfold hardM hardKb; omega
  have hn1_le_D : n + 1 <= hardD n := by
    unfold hardD hardKb
    have hdiv_ge : 9 <= n / 16 := by omega
    have hlt_mod : n + 1 <= 16 * (n / 16) + 16 := by omega
    exact le_trans hlt_mod (le_of_lt (sixteen_mul_add_lt_pow (n / 16) hdiv_ge))
  have h8kb : 8 * hardKb n <= hardM n := by
    unfold hardM hardKb; omega
  have h4kJ : 4 * hardKJ n >= hardM n := by
    unfold hardKJ; omega
  exact And.intro hm_lo (And.intro hkb_lo (And.intro hkb_succ (And.intro hD_pos
    (And.intro hfit (And.intro hn1_le_D (And.intro h8kb h4kJ))))))

/-- Core union-bound inequality: `kb * (D + 1) * (m * D) * 2^m < 64^kJ` for `n >= 2^21`. -/
theorem hard_union_bound_nat (n : Nat) (hn : 2 ^ 21 <= n) :
    hardKb n * (hardD n + 1) * (hardM n * hardD n) * 2 ^ hardM n < 64 ^ hardKJ n := by
  have hb := hardParams_bounds n hn
  let m := hardM n
  let kb := hardKb n
  let D := hardD n
  let kJ := hardKJ n
  have hm_lo : 2 ^ 20 <= m := hb.1
  have hD_pos : 0 < D := hb.2.2.2.1
  have h8kb : 8 * kb <= m := hb.2.2.2.2.2.2.1
  have h4kJ : m <= 4 * kJ := hb.2.2.2.2.2.2.2
  let s : Nat := m / 4
  have hs16 : 16 <= s := by
    have h20 : 2 ^ 20 = 1048576 := by decide
    change 16 <= m / 4; omega
  have hpoly : 32 * (s + 1) ^ 2 < 2 ^ s := poly_lt_pow_two s hs16
  have hm_lt : m < 4 * (s + 1) := by change m < 4 * (m / 4 + 1); omega
  have hkb_le_m : kb <= m := by omega
  have h2kbm_lt : 2 * kb * m < 2 ^ s := by
    have h1 : 2 * kb * m <= 2 * m * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hkb_le_m)
    have h2 : 2 * m * m <= 32 * (s + 1) ^ 2 := by nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) hpoly
  have hD1_le : D + 1 <= 2 * D := by omega
  have h2kb_le_s : 2 * kb <= s := by change 2 * kb <= m / 4; omega
  have hD2_le : D * D <= 2 ^ s := by
    have hDeq : D * D = 2 ^ (2 * kb) := by
      dsimp [D, hardD]; rw [<- Nat.pow_add]; congr 1; omega
    rw [hDeq]
    exact Nat.pow_le_pow_right (by decide) h2kb_le_s
  have hpre : kb * (D + 1) * (m * D) < 2 ^ (m / 2) := by
    have hstep1 : kb * (D + 1) * (m * D) <= (2 * kb * m) * (D * D) := by
      calc kb * (D + 1) * (m * D)
          <= kb * (2 * D) * (m * D) :=
            Nat.mul_le_mul_right (m * D) (Nat.mul_le_mul_left kb hD1_le)
        _ = (2 * kb * m) * (D * D) := by ring
    have hstep2 : (2 * kb * m) * (D * D) < 2 ^ s * 2 ^ s := by
      have hpos : 0 < D * D := Nat.mul_pos hD_pos hD_pos
      calc (2 * kb * m) * (D * D)
          < 2 ^ s * (D * D) := Nat.mul_lt_mul_of_pos_right h2kbm_lt hpos
        _ <= 2 ^ s * 2 ^ s := Nat.mul_le_mul_left (2 ^ s) hD2_le
    have hpow_le : 2 ^ s * 2 ^ s <= 2 ^ (m / 2) := by
      rw [<- Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change m / 4 + m / 4 <= m / 2
      omega
    exact lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hpow_le)
  have hpow64 : 2 ^ (m / 2) * 2 ^ m <= 64 ^ kJ := by
    have h64 : (64 : Nat) = 2 ^ 6 := by decide
    rw [<- Nat.pow_add, h64, <- Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hmul : kb * (D + 1) * (m * D) * 2 ^ m < 2 ^ (m / 2) * 2 ^ m :=
    Nat.mul_lt_mul_of_pos_right hpre (Nat.pow_pos (by decide))
  exact lt_of_lt_of_le hmul hpow64

end HardParams

/-! ## Section 3: Double-Markov Projection and Deterministic Hard Vector Existence -/

section CountingHardness

/-- Decode a choice vector `x : Fin m -> Fin (D + 1)` into weights `a j = D + (x j).val`
lying in `[D, 2 * D]`. -/
def decodeWeights (m D : Nat) (x : Fin m -> Fin (D + 1)) : Fin m -> Nat :=
  fun j => D + (x j).val

/-- Every decoded weight lies in `[D, 2 * D]`. -/
theorem decodeWeights_bounds {m D : Nat} (x : Fin m -> Fin (D + 1)) (j : Fin m) :
    D <= decodeWeights m D x j /\ decodeWeights m D x j <= 2 * D := by
  unfold decodeWeights
  have hlt : (x j).val < D + 1 := (x j).isLt
  omega

/-- Bucket of values `x : Fin (D + 1)` whose decoded weight `D + x.val` lies within `400 * D / 2^r`
of `(u / v) * q`. -/
def goodBucket (D r u v q : Nat) : Finset (Fin (D + 1)) :=
  Finset.univ.filter (fun x : Fin (D + 1) =>
    |((u : Rat) / (v : Rat)) * (q : Rat) - ((D + x.val : Nat) : Rat)| <=
      400 * ((1 : Rat) / (2 ^ r : Rat)) * (D : Rat))

/-- Set of coordinates `x : Fin (D + 1)` approximated by some `q in [1, qMaxBound r]` at
multiplier `u / v` within tolerance `400 * D / 2^r`. -/
def goodValues (D r u v : Nat) : Finset (Fin (D + 1)) :=
  Finset.univ.filter (fun x : Fin (D + 1) =>
    ((Finset.Icc 1 (qMaxBound r)).filter (fun q : Nat =>
      |((u : Rat) / (v : Rat)) * (q : Rat) - ((D + x.val : Nat) : Rat)| <=
        400 * ((1 : Rat) / (2 ^ r : Rat)) * (D : Rat))).Nonempty)

private theorem goodBucket_card_le {kb r u v q : Nat} (hr : r <= kb) :
    (goodBucket (2 ^ kb) r u v q).card <= 801 * 2 ^ (kb - r) := by
  let D : Nat := 2 ^ kb
  let S : Finset Nat := (goodBucket D r u v q).image Fin.val
  have hcard_eq : (goodBucket D r u v q).card = S.card :=
    (Finset.card_image_of_injective (goodBucket D r u v q) Fin.val_injective).symm
  rw [hcard_eq]
  by_cases hne : S.Nonempty
  . let xmin : Nat := S.min' hne
    have hxmin_mem : Membership.mem S xmin := Finset.min'_mem S hne
    rw [Finset.mem_image] at hxmin_mem
    cases hxmin_mem with | intro x0 hx0 =>
    have hx0_filt : |((u : Rat) / (v : Rat)) * (q : Rat) - ((D + x0.val : Nat) : Rat)| <=
        400 * ((1 : Rat) / (2 ^ r : Rat)) * (D : Rat) := (Finset.mem_filter.mp hx0.1).2
    have hS_sub : S <= Finset.Icc xmin (xmin + 800 * 2 ^ (kb - r)) := by
      intro y hy
      have hxmin_le : xmin <= y := Finset.min'_le S y hy
      have hy_mem := Finset.mem_image.mp hy
      cases hy_mem with | intro x1 hx1 =>
      have hx1_filt : |((u : Rat) / (v : Rat)) * (q : Rat) - ((D + x1.val : Nat) : Rat)| <=
          400 * ((1 : Rat) / (2 ^ r : Rat)) * (D : Rat) := (Finset.mem_filter.mp hx1.1).2
      have hdiff_abs : |((y : Rat) - (xmin : Rat))| <=
          800 * ((1 : Rat) / (2 ^ r : Rat)) * (D : Rat) := by
        let target : Rat := ((u : Rat) / (v : Rat)) * (q : Rat)
        have hstep : ((y : Rat) - (xmin : Rat)) =
            (target - ((D + x0.val : Nat) : Rat)) - (target - ((D + x1.val : Nat) : Rat)) := by
          rw [hx0.2, hx1.2]; push_cast; ring
        have htri : |((y : Rat) - (xmin : Rat))| <=
            |target - ((D + x0.val : Nat) : Rat)| + |target - ((D + x1.val : Nat) : Rat)| := by
          rw [hstep]
          exact abs_sub _ _
        linarith
      have hpow_split : D = 2 ^ r * 2 ^ (kb - r) := by
        unfold D; rw [<- Nat.pow_add]; congr 1; omega
      have h800_eq : 800 * ((1 : Rat) / (2 ^ r : Rat)) * (D : Rat) =
          ((800 * 2 ^ (kb - r) : Nat) : Rat) := by
        have hDcast : (D : Rat) = ((2 ^ r : Nat) : Rat) * ((2 ^ (kb - r) : Nat) : Rat) := by
          exact_mod_cast hpow_split
        have hpow_nat : 0 < (2 ^ r : Nat) := Nat.pow_pos (by decide)
        have hpos : (0 : Rat) < (2 ^ r : Rat) := by
          have : (0 : Rat) < ((2 ^ r : Nat) : Rat) := Nat.cast_pos.mpr hpow_nat
          push_cast at this; exact this
        rw [hDcast]
        push_cast
        field_simp [ne_of_gt hpos]
      have hnonneg : (0 : Rat) <= (y : Rat) - (xmin : Rat) := by
        have hq : (xmin : Rat) <= (y : Rat) := Nat.cast_le.mpr hxmin_le
        linarith
      rw [abs_of_nonneg hnonneg, h800_eq] at hdiff_abs
      have hy_cast : (y : Rat) <= ((xmin + 800 * 2 ^ (kb - r) : Nat) : Rat) := by
        have hadd : ((xmin + 800 * 2 ^ (kb - r) : Nat) : Rat) =
            (xmin : Rat) + ((800 * 2 ^ (kb - r) : Nat) : Rat) := by push_cast; rfl
        rw [hadd]
        linarith
      exact Finset.mem_Icc.mpr (And.intro hxmin_le (Nat.cast_le.mp hy_cast))
    have hcard_le : S.card <= 800 * 2 ^ (kb - r) + 1 := by
      have hc := Finset.card_le_card hS_sub
      rw [Nat.card_Icc] at hc
      omega
    have hpow_pos : 1 <= 2 ^ (kb - r) := Nat.pow_pos (by decide)
    omega
  . have hS_empty : S = EmptyCollection.emptyCollection := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact hne (Exists.intro y hy)
    rw [hS_empty, Finset.card_empty]
    exact Nat.zero_le _

/-- Density bound for `goodValues`: `64 * (goodValues (2^kb) r u v).card <= 2^kb + 1` whenever
`16 <= kb` and `r <= kb`. -/
theorem goodValues_card_mul_64_le {kb r u v : Nat} (hkb : 16 <= kb) (hr : r <= kb) :
    64 * (goodValues (2 ^ kb) r u v).card <= 2 ^ kb + 1 := by
  by_cases hr16 : r < 16
  . have hempty : goodValues (2 ^ kb) r u v = EmptyCollection.emptyCollection := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      cases hne with | intro q hq =>
      have hq_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have hqm : qMaxBound r = 0 := by unfold qMaxBound; simp [hr16]
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  . have hr_ge16 : 16 <= r := Nat.le_of_not_lt hr16
    have hqm : qMaxBound r = 2 ^ (r - 16) := by unfold qMaxBound; simp [hr16]
    have hsub : goodValues (2 ^ kb) r u v <=
        (Finset.Icc 1 (2 ^ (r - 16))).biUnion (goodBucket (2 ^ kb) r u v) := by
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      cases hne with | intro q hq =>
      have hqf := Finset.mem_filter.mp hq
      rw [hqm] at hqf
      exact Finset.mem_biUnion.mpr (Exists.intro q
        (And.intro hqf.1
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ x) hqf.2))))
    have hcard_union : (goodValues (2 ^ kb) r u v).card <=
        (Finset.Icc 1 (2 ^ (r - 16))).card * (801 * 2 ^ (kb - r)) := by
      calc (goodValues (2 ^ kb) r u v).card
          <= ((Finset.Icc 1 (2 ^ (r - 16))).biUnion (goodBucket (2 ^ kb) r u v)).card :=
            Finset.card_le_card hsub
        _ <= Finset.sum (Finset.Icc 1 (2 ^ (r - 16)))
              (fun q => (goodBucket (2 ^ kb) r u v q).card) := Finset.card_biUnion_le
        _ <= Finset.sum (Finset.Icc 1 (2 ^ (r - 16))) (fun _ => 801 * 2 ^ (kb - r)) :=
            Finset.sum_le_sum fun _ _ => goodBucket_card_le hr
        _ = (Finset.Icc 1 (2 ^ (r - 16))).card * (801 * 2 ^ (kb - r)) := by simp
    have hIcc : (Finset.Icc 1 (2 ^ (r - 16))).card = 2 ^ (r - 16) := by
      rw [Nat.card_Icc]; omega
    rw [hIcc] at hcard_union
    have hpow_merge : 2 ^ (r - 16) * (801 * 2 ^ (kb - r)) = 801 * 2 ^ (kb - 16) := by
      have hexp : (r - 16) + (kb - r) = kb - 16 := by omega
      calc 2 ^ (r - 16) * (801 * 2 ^ (kb - r))
          = 801 * (2 ^ (r - 16) * 2 ^ (kb - r)) := by ring
        _ = 801 * 2 ^ ((r - 16) + (kb - r)) := by rw [<- Nat.pow_add]
        _ = 801 * 2 ^ (kb - 16) := by rw [hexp]
    have hpow16 : 2 ^ 16 * 2 ^ (kb - 16) = 2 ^ kb := by
      rw [<- Nat.pow_add]; congr 1; omega
    calc 64 * (goodValues (2 ^ kb) r u v).card
        <= 64 * (801 * 2 ^ (kb - 16)) :=
          Nat.mul_le_mul_left 64 (le_trans hcard_union (le_of_eq hpow_merge))
      _ = 51264 * 2 ^ (kb - 16) := by ring
      _ <= 65536 * 2 ^ (kb - 16) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 16 * 2 ^ (kb - 16) := by
          have h65536 : (65536 : Nat) = 2 ^ 16 := by decide
          rw [h65536]
      _ = 2 ^ kb := hpow16
      _ <= 2 ^ kb + 1 := Nat.le_succ _

/-- Double-Markov projection: any `atilde` with `||atilde||_1 <= (m / 2^17) * 2^r` and
`||(u / v) * atilde - decodeWeights m D x||_1 <= 100 * (1 / 2^r) * m * D` forces a subset
`J` of size `(m + 3) / 4` on which every coordinate `x i` lands in `goodValues D r u v`. -/
theorem double_markov_good_subset {m D r u v : Nat}
    (_hm : 0 < m) (hD : 0 < D) (hr10 : 10 <= r)
    (x : Fin m -> Fin (D + 1)) (atilde : Fin m -> Nat)
    (hl1 : (l1NormNat atilde : Rat) <= ((m : Rat) / 2 ^ 17) * (2 ^ r : Rat))
    (happrox : l1NormRat (scaleVec ((u : Rat) / (v : Rat)) (natVecToRat atilde) -
        natVecToRat (decodeWeights m D x)) <=
      100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat)) :
    exists J : Finset (Fin m), J.card = (m + 3) / 4 /\
      forall i : Fin m, Membership.mem J i -> Membership.mem (goodValues D r u v) (x i) := by
  let Q_rat : Rat := (2 : Rat) * (2 ^ r : Rat) / 2 ^ 17
  have hQ_pos : 0 < Q_rat := by unfold Q_rat; positivity
  let I : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (atilde i : Rat) <= Q_rat)
  have hI_card : m <= 2 * I.card := by
    by_cases hle : m <= 2 * I.card
    . exact hle
    . exfalso
      let Ic : Finset (Fin m) := Finset.univ \ I
      have hIc_card : I.card + Ic.card = m := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) I
        have hinter : Inter.inter Finset.univ I = I := Finset.univ_inter I
        rw [hinter, Finset.card_univ, Fintype.card_fin] at h
        change Ic.card + I.card = m at h
        omega
      have hIc_gt : m < 2 * Ic.card := by omega
      have hm_lt_Ic : (m : Rat) / 2 < (Ic.card : Rat) := by
        have hq : (m : Rat) < 2 * (Ic.card : Rat) := by exact_mod_cast hIc_gt
        linarith
      have hsum_gt : ((m : Rat) / 2) * Q_rat < (Ic.card : Rat) * Q_rat :=
        mul_lt_mul_of_pos_right hm_lt_Ic hQ_pos
      have hIc_lb : (Ic.card : Rat) * Q_rat <= (l1NormNat atilde : Rat) := by
        calc (Ic.card : Rat) * Q_rat
            = Finset.sum Ic (fun _ => Q_rat) := by simp
          _ <= Finset.sum Ic (fun i => (atilde i : Rat)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnotI : Not (Membership.mem I i) := (Finset.mem_sdiff.mp hi).2
              have hnotle : Not ((atilde i : Rat) <= Q_rat) := fun hle_i =>
                hnotI (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hle_i))
              exact le_of_lt (lt_of_not_ge hnotle)
          _ <= Finset.sum Finset.univ (fun i => (atilde i : Rat)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ic)
                (fun i _ _ => Nat.cast_nonneg (atilde i))
          _ = (l1NormNat atilde : Rat) := by unfold l1NormNat; rw [Nat.cast_sum]
      have hmul_eq : ((m : Rat) / 2) * Q_rat = ((m : Rat) / 2 ^ 17) * (2 ^ r : Rat) := by
        unfold Q_rat; ring
      linarith
  let eps_r : Rat := (1 : Rat) / (2 ^ r : Rat)
  have heps_r_pos : 0 < eps_r := by
    have hpow_nat : 0 < (2 ^ r : Nat) := Nat.pow_pos (by decide)
    have hpow_rat : (0 : Rat) < (2 ^ r : Rat) := by
      have : (0 : Rat) < ((2 ^ r : Nat) : Rat) := Nat.cast_pos.mpr hpow_nat
      push_cast at this; exact this
    unfold eps_r; exact one_div_pos.mpr hpow_rat
  have hD_pos : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hD
  let tol : Rat := 400 * eps_r * (D : Rat)
  have htol_pos : 0 < tol := by unfold tol; positivity
  let J_full : Finset (Fin m) := I.filter (fun i : Fin m =>
    |((u : Rat) / (v : Rat)) * (atilde i : Rat) - ((decodeWeights m D x i : Nat) : Rat)| <= tol)
  have hJ_card : m <= 4 * J_full.card := by
    by_cases hle : m <= 4 * J_full.card
    . exact hle
    . exfalso
      have hJ_sub_I : J_full <= I := Finset.filter_subset _ I
      let Jc : Finset (Fin m) := I \ J_full
      have hJc_card : J_full.card + Jc.card = I.card := by
        have h := Finset.card_sdiff_add_card_inter I J_full
        have hinter : Inter.inter I J_full = J_full := Finset.inter_eq_right.mpr hJ_sub_I
        rw [hinter] at h
        change Jc.card + J_full.card = I.card at h
        omega
      have hJc_gt : m < 4 * Jc.card := by omega
      have hm_lt_Jc : (m : Rat) / 4 < (Jc.card : Rat) := by
        have hq : (m : Rat) < 4 * (Jc.card : Rat) := by exact_mod_cast hJc_gt
        linarith
      have hsum_gt : ((m : Rat) / 4) * tol < (Jc.card : Rat) * tol :=
        mul_lt_mul_of_pos_right hm_lt_Jc htol_pos
      have hJc_lb : (Jc.card : Rat) * tol <=
          l1NormRat (scaleVec ((u : Rat) / (v : Rat)) (natVecToRat atilde) -
            natVecToRat (decodeWeights m D x)) := by
        calc (Jc.card : Rat) * tol
            = Finset.sum Jc (fun _ => tol) := by simp
          _ <= Finset.sum Jc (fun i =>
                |(scaleVec ((u : Rat) / (v : Rat)) (natVecToRat atilde) -
                  natVecToRat (decodeWeights m D x)) i|) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiI : Membership.mem I i := (Finset.mem_sdiff.mp hi).1
              have hnotJ : Not (Membership.mem J_full i) := (Finset.mem_sdiff.mp hi).2
              have hnotle : Not (|((u : Rat) / (v : Rat)) * (atilde i : Rat) -
                  ((decodeWeights m D x i : Nat) : Rat)| <= tol) := fun hle_i =>
                hnotJ (Finset.mem_filter.mpr (And.intro hiI hle_i))
              exact le_of_lt (lt_of_not_ge hnotle)
          _ <= Finset.sum Finset.univ (fun i =>
                |(scaleVec ((u : Rat) / (v : Rat)) (natVecToRat atilde) -
                  natVecToRat (decodeWeights m D x)) i|) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Jc)
                (fun i _ _ => abs_nonneg _)
      have hmul_eq : ((m : Rat) / 4) * tol = 100 * eps_r * (m : Rat) * (D : Rat) := by
        unfold tol; ring
      linarith
  have hkJ_le : (m + 3) / 4 <= J_full.card := by omega
  cases Finset.exists_subset_card_eq hkJ_le with | intro J hJ =>
  refine Exists.intro J (And.intro hJ.2 fun i hiJ => ?_)
  have hi_full : Membership.mem J_full i := hJ.1 hiJ
  have hiI : Membership.mem I i := (Finset.mem_filter.mp hi_full).1
  have hq_rat : (atilde i : Rat) <= Q_rat := (Finset.mem_filter.mp hiI).2
  have hq_bound : atilde i <= qMaxBound r := by
    by_cases hr16 : r < 16
    . have hq_lt1 : Q_rat < 1 := by
        have hpow : 2 ^ r <= 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
        have hq : ((2 ^ r : Nat) : Rat) <= ((2 ^ 15 : Nat) : Rat) := Nat.cast_le.mpr hpow
        push_cast at hq
        unfold Q_rat
        linarith
      have hzero : atilde i = 0 := by
        by_cases h0 : atilde i = 0
        . exact h0
        . exfalso
          have hge1 : (1 : Rat) <= (atilde i : Rat) :=
            Nat.cast_le.mpr (Nat.pos_of_ne_zero h0)
          linarith
      unfold qMaxBound; simp [hr16, hzero]
    . have hqm : (qMaxBound r : Rat) = Q_rat := by
        have hr16' : 16 <= r := Nat.le_of_not_lt hr16
        have hpow_split : 2 ^ (r + 1) = 2 ^ 17 * 2 ^ (r - 16) := by
          rw [<- Nat.pow_add]; congr 1; omega
        have hq_split : (2 : Rat) * (2 ^ r : Rat) = 2 ^ 17 * ((2 ^ (r - 16) : Nat) : Rat) := by
          have hcast : ((2 ^ (r + 1) : Nat) : Rat) =
              ((2 ^ 17 : Nat) : Rat) * ((2 ^ (r - 16) : Nat) : Rat) := by
            exact_mod_cast hpow_split
          push_cast at hcast
          rw [pow_succ'] at hcast
          push_cast
          exact hcast
        unfold qMaxBound Q_rat
        simp only [hr16, ite_false]
        rw [hq_split]
        ring
      rw [<- hqm] at hq_rat
      exact Nat.cast_le.mp hq_rat
  have htol_i : |((u : Rat) / (v : Rat)) * (atilde i : Rat) -
      ((D + (x i).val : Nat) : Rat)| <= tol := (Finset.mem_filter.mp hi_full).2
  have hq_pos : 1 <= atilde i := by
    by_cases h0 : atilde i = 0
    . exfalso
      have hnn : (0 : Rat) <= ((D + (x i).val : Nat) : Rat) := Nat.cast_nonneg _
      rw [h0, Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg hnn] at htol_i
      have hpow10 : (1024 : Rat) <= (2 ^ r : Rat) := by
        have hnat : 2 ^ 10 <= 2 ^ r := Nat.pow_le_pow_right (by decide) hr10
        have hq : ((2 ^ 10 : Nat) : Rat) <= ((2 ^ r : Nat) : Rat) := Nat.cast_le.mpr hnat
        push_cast at hq; exact hq
      have heps_le : eps_r <= (1 : Rat) / 1024 := by
        unfold eps_r; exact one_div_le_one_div_of_le (by norm_num) hpow10
      have htol_lt : tol < (D : Rat) := by
        unfold tol
        have h1 : 400 * eps_r <= (400 : Rat) / 1024 := by linarith
        nlinarith
      have hD_le : (D : Rat) <= ((D + (x i).val : Nat) : Rat) := by
        exact_mod_cast (Nat.le_add_right D (x i).val)
      linarith
    . exact Nat.pos_of_ne_zero h0
  exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ (x i))
    (Exists.intro (atilde i) (Finset.mem_filter.mpr
      (And.intro (Finset.mem_Icc.mpr (And.intro hq_pos hq_bound)) htol_i))))

private theorem prod_ite_const {m : Nat} (J : Finset (Fin m)) (a : Nat) :
    Finset.prod Finset.univ (fun i : Fin m => if Membership.mem J i then a else 1) = a ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert k J hk ih =>
    have hsplit : (fun i : Fin m => if Membership.mem (insert k J) i then a else 1) =
        fun i : Fin m =>
          (if i = k then a else 1) * (if Membership.mem J i then a else 1) := by
      ext i
      by_cases hik : i = k
      . subst hik; simp [hk]
      . have hmem : Membership.mem (insert k J) i <-> Membership.mem J i :=
          Iff.intro (fun h => Or.resolve_left (Finset.mem_insert.mp h) hik)
            (fun h => Finset.mem_insert_of_mem h)
        simp [hik, hmem]
    rw [hsplit, Finset.prod_mul_distrib, ih, Finset.card_insert_of_notMem hk, pow_succ']
    congr 1
    rw [Finset.prod_eq_single k]
    . simp
    . intro b _ hbk; simp [hbk]
    . intro hk0; exact False.elim (hk0 (Finset.mem_univ k))

/-- Predicate asserting that `a : Fin (hardM n) -> Nat` lies in `[D, 2*D]` and admits no
simultaneous Diophantine approximation by any vector `atilde` of `l1` norm `<= (m / 2^17) * 2^r`
within `100 * (1 / 2^r) * m * D` across all `10 <= r <= kb` and `lam > 0`. -/
def IsHardBase (n : Nat) (a : Fin (hardM n) -> Nat) : Prop :=
  (forall j : Fin (hardM n), hardD n <= a j /\ a j <= 2 * hardD n) /\
  (forall r : Nat, 10 <= r -> r <= hardKb n ->
    forall lam : Rat, 0 < lam -> forall atilde : Fin (hardM n) -> Nat,
      (l1NormNat atilde : Rat) <= ((hardM n : Rat) / 2 ^ 17) * (2 ^ r : Rat) ->
      100 * ((1 : Rat) / (2 ^ r : Rat)) * (hardM n : Rat) * (hardD n : Rat) <
        l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a))

/-- **Repaired Lemma 8 (`lem8_exists_hard_base`).** For every `n >= 2^21`, there exists an exact
deterministic base vector `a : Fin (hardM n) -> Nat` satisfying `IsHardBase n a`. -/
theorem lem8_exists_hard_base (n : Nat) (hn : 2 ^ 21 <= n) :
    exists a : Fin (hardM n) -> Nat, IsHardBase n a := by
  have hb := hardParams_bounds n hn
  let m := hardM n
  let kb := hardKb n
  let D := hardD n
  let kJ := hardKJ n
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide)) hb.1
  have hkb16 : 16 <= kb := hb.2.1
  have hD_pos : 0 < D := hb.2.2.2.1
  let badTuple (r u v : Nat) (J : Finset (Fin m)) : Finset (Fin m -> Fin (D + 1)) :=
    Fintype.piFinset (fun i : Fin m =>
      if Membership.mem J i then goodValues D r u v else Finset.univ)
  let allJ : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Fin m)).powerset.filter (fun J => J.card = kJ)
  let allR : Finset Nat := Finset.Icc 10 kb
  let allU : Finset Nat := Finset.Icc D (2 * D)
  let allV : Finset Nat := Finset.Icc 1 (m * D)
  let allBad : Finset (Fin m -> Fin (D + 1)) :=
    allR.biUnion fun r =>
      allU.biUnion fun u =>
        allV.biUnion fun v =>
          allJ.biUnion fun J => badTuple r u v J
  have htuple_bound : forall r u v : Nat, Membership.mem allR r ->
      forall J : Finset (Fin m), Membership.mem allJ J ->
      64 ^ kJ * (badTuple r u v J).card <= (D + 1) ^ m := by
    intro r u v hr J hJ
    have hJk : J.card = kJ := (Finset.mem_filter.mp hJ).2
    have hr_le : r <= kb := (Finset.mem_Icc.mp hr).2
    have hgood : 64 * (goodValues D r u v).card <= D + 1 :=
      goodValues_card_mul_64_le hkb16 hr_le
    rw [<- hJk, <- prod_ite_const J 64]
    unfold badTuple
    rw [Fintype.card_piFinset, <- Finset.prod_mul_distrib]
    calc Finset.prod Finset.univ (fun i : Fin m =>
          (if Membership.mem J i then 64 else 1) *
          (if Membership.mem J i then goodValues D r u v else Finset.univ).card)
        <= Finset.prod Finset.univ (fun _ : Fin m => D + 1) := by
          refine Finset.prod_le_prod fun i _ => ?_
          by_cases hi : Membership.mem J i
          . simp only [hi, ite_true]
            exact hgood
          . simp only [hi, ite_false, one_mul, Finset.card_univ, Fintype.card_fin]
            exact le_refl (D + 1)
      _ = (D + 1) ^ m := by simp
  have hallBad_bound : 64 ^ kJ * allBad.card <= kb * (D + 1) * (m * D) * 2 ^ m * (D + 1) ^ m := by
    have hJ_card : allJ.card <= 2 ^ m := by
      calc allJ.card <= (Finset.univ : Finset (Fin m)).powerset.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have hR_card : allR.card <= kb := by unfold allR; rw [Nat.card_Icc]; omega
    have hU_card : allU.card <= D + 1 := by unfold allU; rw [Nat.card_Icc]; omega
    have hV_card : allV.card <= m * D := by unfold allV; rw [Nat.card_Icc]; omega
    have h1 : forall r u v : Nat, Membership.mem allR r ->
        64 ^ kJ * (allJ.biUnion fun J => badTuple r u v J).card <= 2 ^ m * (D + 1) ^ m := by
      intro r u v hr
      calc 64 ^ kJ * (allJ.biUnion fun J => badTuple r u v J).card
          <= 64 ^ kJ * Finset.sum allJ (fun J => (badTuple r u v J).card) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = Finset.sum allJ (fun J => 64 ^ kJ * (badTuple r u v J).card) := Finset.mul_sum ..
        _ <= Finset.sum allJ (fun _ => (D + 1) ^ m) :=
            Finset.sum_le_sum fun J hJ => htuple_bound r u v hr J hJ
        _ = allJ.card * (D + 1) ^ m := by simp
        _ <= 2 ^ m * (D + 1) ^ m := Nat.mul_le_mul_right _ hJ_card
    have h2 : forall r u : Nat, Membership.mem allR r ->
        64 ^ kJ * (allV.biUnion fun v => allJ.biUnion fun J => badTuple r u v J).card <=
          (m * D) * (2 ^ m * (D + 1) ^ m) := by
      intro r u hr
      calc 64 ^ kJ * (allV.biUnion fun v => allJ.biUnion fun J => badTuple r u v J).card
          <= 64 ^ kJ * Finset.sum allV
              (fun v => (allJ.biUnion fun J => badTuple r u v J).card) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = Finset.sum allV
              (fun v => 64 ^ kJ * (allJ.biUnion fun J => badTuple r u v J).card) :=
            Finset.mul_sum ..
        _ <= Finset.sum allV (fun _ => 2 ^ m * (D + 1) ^ m) :=
            Finset.sum_le_sum fun v _ => h1 r u v hr
        _ = allV.card * (2 ^ m * (D + 1) ^ m) := by simp
        _ <= (m * D) * (2 ^ m * (D + 1) ^ m) := Nat.mul_le_mul_right _ hV_card
    have h3 : forall r : Nat, Membership.mem allR r ->
        64 ^ kJ * (allU.biUnion fun u => allV.biUnion fun v =>
          allJ.biUnion fun J => badTuple r u v J).card <=
          (D + 1) * ((m * D) * (2 ^ m * (D + 1) ^ m)) := by
      intro r hr
      calc 64 ^ kJ * (allU.biUnion fun u => allV.biUnion fun v =>
            allJ.biUnion fun J => badTuple r u v J).card
          <= 64 ^ kJ * Finset.sum allU (fun u =>
              (allV.biUnion fun v => allJ.biUnion fun J => badTuple r u v J).card) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = Finset.sum allU (fun u => 64 ^ kJ *
              (allV.biUnion fun v => allJ.biUnion fun J => badTuple r u v J).card) :=
            Finset.mul_sum ..
        _ <= Finset.sum allU (fun _ => (m * D) * (2 ^ m * (D + 1) ^ m)) :=
            Finset.sum_le_sum fun u _ => h2 r u hr
        _ = allU.card * ((m * D) * (2 ^ m * (D + 1) ^ m)) := by simp
        _ <= (D + 1) * ((m * D) * (2 ^ m * (D + 1) ^ m)) := Nat.mul_le_mul_right _ hU_card
    calc 64 ^ kJ * allBad.card
        <= 64 ^ kJ * Finset.sum allR (fun r => (allU.biUnion fun u =>
            allV.biUnion fun v => allJ.biUnion fun J => badTuple r u v J).card) :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = Finset.sum allR (fun r => 64 ^ kJ * (allU.biUnion fun u =>
            allV.biUnion fun v => allJ.biUnion fun J => badTuple r u v J).card) :=
          Finset.mul_sum ..
      _ <= Finset.sum allR (fun _ => (D + 1) * ((m * D) * (2 ^ m * (D + 1) ^ m))) :=
          Finset.sum_le_sum fun r hr => h3 r hr
      _ = allR.card * ((D + 1) * ((m * D) * (2 ^ m * (D + 1) ^ m))) := by simp
      _ <= kb * ((D + 1) * ((m * D) * (2 ^ m * (D + 1) ^ m))) := Nat.mul_le_mul_right _ hR_card
      _ = kb * (D + 1) * (m * D) * 2 ^ m * (D + 1) ^ m := by ring
  have hlt_univ : allBad.card < (Finset.univ : Finset (Fin m -> Fin (D + 1))).card := by
    have hunion := hard_union_bound_nat n hn
    have hDp_pos : 0 < (D + 1) ^ m := Nat.pow_pos (Nat.succ_pos D)
    have hstrict : 64 ^ kJ * allBad.card < 64 ^ kJ * (D + 1) ^ m :=
      lt_of_le_of_lt hallBad_bound (Nat.mul_lt_mul_of_pos_right hunion hDp_pos)
    have hlt_dp : allBad.card < (D + 1) ^ m := Nat.lt_of_mul_lt_mul_left hstrict
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hlt_dp
  have hex_good : (Finset.univ \ allBad).Nonempty := by
    by_cases hsub : (Finset.univ : Finset (Fin m -> Fin (D + 1))) <= allBad
    . exfalso
      have hc := Finset.card_le_card hsub
      omega
    . exact Finset.sdiff_nonempty.mpr hsub
  cases hex_good with | intro x_hard hx_hard =>
  have hx_not_bad : Not (Membership.mem allBad x_hard) := (Finset.mem_sdiff.mp hx_hard).2
  let a_hard : Fin m -> Nat := decodeWeights m D x_hard
  refine Exists.intro a_hard (And.intro (decodeWeights_bounds x_hard) ?_)
  intro r hr10 hrkb lam _hlam atilde hl1
  by_cases hgt : 100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat) <
      l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a_hard)
  . exact hgt
  . exfalso
    have happrox : l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a_hard) <=
        100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat) := le_of_not_gt hgt
    have ha_ge : forall j : Fin m, D <= a_hard j := fun j => (decodeWeights_bounds x_hard j).1
    have hne := breakpoint_nonzero_of_approx hm_pos hD_pos hr10 ha_ge happrox
    cases breakpoint_exists_rat a_hard atilde hne lam with | intro iStar hiStar =>
    let u : Nat := a_hard iStar
    let v : Nat := atilde iStar
    have hu_bounds : D <= u /\ u <= 2 * D := decodeWeights_bounds x_hard iStar
    have hv_lo : 1 <= v := hiStar.1
    have hv_hi : v <= m * D := by
      have hpow_le : (2 ^ r : Rat) <= (D : Rat) := by
        unfold D; exact_mod_cast (Nat.pow_le_pow_right (by decide) hrkb)
      have hl1_md : (l1NormNat atilde : Rat) <= (m : Rat) * (D : Rat) := by
        have hstep : ((m : Rat) / 2 ^ 17) * (2 ^ r : Rat) <= (m : Rat) * (D : Rat) := by
          have h1 : (m : Rat) / 2 ^ 17 <= (m : Rat) := by
            have : (0 : Rat) <= (m : Rat) := Nat.cast_nonneg m
            linarith
          exact mul_le_mul h1 hpow_le (by positivity) (Nat.cast_nonneg m)
        exact le_trans hl1 hstep
      have hl1_nat : l1NormNat atilde <= m * D := by
        have hq : (l1NormNat atilde : Rat) <= ((m * D : Nat) : Rat) := by
          push_cast; exact hl1_md
        exact Nat.cast_le.mp hq
      have hvi : v <= l1NormNat atilde := by
        unfold v l1NormNat
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ iStar)
      exact le_trans hvi hl1_nat
    have happrox_star : l1NormRat (scaleVec ((u : Rat) / (v : Rat)) (natVecToRat atilde) -
        natVecToRat a_hard) <= 100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat) :=
      le_trans hiStar.2 happrox
    cases double_markov_good_subset hm_pos hD_pos hr10 x_hard atilde hl1 happrox_star with
      | intro J hJ =>
    have hx_in_bad : Membership.mem allBad x_hard := by
      refine Finset.mem_biUnion.mpr (Exists.intro r
        (And.intro (Finset.mem_Icc.mpr (And.intro hr10 hrkb)) ?_))
      refine Finset.mem_biUnion.mpr (Exists.intro u
        (And.intro (Finset.mem_Icc.mpr hu_bounds) ?_))
      refine Finset.mem_biUnion.mpr (Exists.intro v
        (And.intro (Finset.mem_Icc.mpr (And.intro hv_lo hv_hi)) ?_))
      refine Finset.mem_biUnion.mpr (Exists.intro J
        (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ J |> fun _ =>
          Finset.mem_powerset.mpr (Finset.subset_univ J)) hJ.1)) ?_))
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : Membership.mem J i
      . simp only [hi, ite_true]; exact hJ.2 i hi
      . simp only [hi, ite_false]; exact Finset.mem_univ (x_hard i)
    exact hx_not_bad hx_in_bad

end CountingHardness

/-! ## Section 4: Theorem 9 and Quadratic Chvatal Rank (Main Theorem 1) -/

section MainTheorems

/-- Dyadic interval covering `[1 / 2^kb, 1 / 1024]` by `[1 / (2 * 2^r), 1 / 2^r]` (`10 <= r <= kb`). -/
theorem dyadic_bucket_cover {kb : Nat} (hkb : 10 <= kb) {eps : Rat}
    (hlo : (1 : Rat) / (2 ^ kb : Rat) <= eps) (hhi : eps <= (1 : Rat) / 1024) :
    exists r : Nat, 10 <= r /\ r <= kb /\
      (1 : Rat) / (2 * (2 ^ r : Rat)) <= eps /\ eps <= (1 : Rat) / (2 ^ r : Rat) := by
  have haux : forall k : Nat, 10 <= k ->
      (1 : Rat) / (2 * (2 ^ k : Rat)) <= eps ->
      exists r : Nat, 10 <= r /\ r <= k /\
        (1 : Rat) / (2 * (2 ^ r : Rat)) <= eps /\ eps <= (1 : Rat) / (2 ^ r : Rat) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hbot
      by_cases hle : eps <= (1 : Rat) / (2 ^ (k + 1) : Rat)
      . exact Exists.intro (k + 1) (And.intro hk (And.intro (le_refl _) (And.intro hbot hle)))
      . have hgt : (1 : Rat) / (2 ^ (k + 1) : Rat) < eps := lt_of_not_ge hle
        have hk10 : 10 <= k := by
          by_cases hk9 : k + 1 = 10
          . exfalso; rw [hk9] at hgt
            norm_num at hgt
            linarith
          . omega
        have hbot_prev : (1 : Rat) / (2 * (2 ^ k : Rat)) <= eps := by
          have heq : (2 : Rat) * (2 ^ k : Rat) = (2 ^ (k + 1) : Rat) := by
            rw [pow_succ']
          rw [heq]; exact le_of_lt hgt
        cases ih hk10 hbot_prev with | intro r hr =>
        exact Exists.intro r (And.intro hr.1 (And.intro (Nat.le_succ_of_le hr.2.1) hr.2.2))
  have hbot_kb : (1 : Rat) / (2 * (2 ^ kb : Rat)) <= eps := by
    have hpow_nat : 0 < (2 ^ kb : Nat) := Nat.pow_pos (by decide)
    have hpos : (0 : Rat) < (2 ^ kb : Rat) := by
      have : (0 : Rat) < ((2 ^ kb : Nat) : Rat) := Nat.cast_pos.mpr hpow_nat
      push_cast at this; exact this
    have h2 : (2 ^ kb : Rat) <= 2 * (2 ^ kb : Rat) := by linarith
    exact le_trans (one_div_le_one_div_of_le hpos h2) hlo
  exact haux kb hkb hbot_kb

/-- Complete verified properties of `paddedWeights n (hardM n) (hardKb n) a` for `n >= 2^21`
and `forall j, hardD n <= a j <= 2 * hardD n`. -/
theorem paddedWeights_hard_props {n : Nat} (hn : 2 ^ 21 <= n) {a : Fin (hardM n) -> Nat}
    (ha : forall j : Fin (hardM n), hardD n <= a j /\ a j <= 2 * hardD n) :
    let m := hardM n
    let kb := hardKb n
    let D := hardD n
    let c := paddedWeights n m kb a
    (forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16)) /\
    (forall i : Fin n, 0 < c i) /\
    Even (l1NormNat c) /\
    100 * linfNormNat c <= l1NormNat c /\
    m * D <= l1NormNat c /\
    l1NormNat c <= 3 * m * D /\
    Disjoint (padSetB1 n m kb) (padSetB2 n m kb) /\
    Disjoint (padSetB1 n m kb) (padSetB3 n m kb) /\
    Disjoint (padSetB2 n m kb) (padSetB3 n m kb) /\
    IsIndexBasis c (padSetB1 n m kb) (linfNormNat c) /\
    IsIndexBasis c (padSetB2 n m kb) (linfNormNat c) /\
    IsIndexBasis c (padSetB3 n m kb) (linfNormNat c) /\
    100 * Finset.sum (padSetB1 n m kb) c <= l1NormNat c /\
    100 * Finset.sum (padSetB2 n m kb) c <= l1NormNat c /\
    100 * Finset.sum (padSetB3 n m kb) c <= l1NormNat c /\
    (exists J : Finset (Fin n), 2 * Finset.sum J c = l1NormNat c) /\
    Membership.mem (knapsackIntHull c) (halfOnesVec n) := by
  intro m kb D c
  have hb := hardParams_bounds n hn
  have hm_lo : 2 ^ 20 <= m := hb.1
  have hkb_succ : kb + 1 = n / 16 := hb.2.2.1
  have hD_pos : 0 < D := hb.2.2.2.1
  have hfit2 : m + 3 * (kb + 2) + 2 <= n := hb.2.2.2.2.1
  have hfit1 : m + 3 * (kb + 2) + 1 <= n := by omega
  have hn1_le_D : n + 1 <= D := hb.2.2.2.2.2.1
  have ha_pow : forall j : Fin m, 1 <= a j /\ a j <= 2 ^ (kb + 1) := by
    intro j
    have hj := ha j
    have hpow : 2 * D = 2 ^ (kb + 1) := by dsimp [D, hardD]; rw [Nat.pow_succ]; ring
    omega
  have hc_bounds := paddedWeights_bounds hfit1 a ha_pow
  have hc_pos : forall i : Fin n, 0 < c i := fun i => Nat.lt_of_lt_of_le (by decide) (hc_bounds i).1
  have hc_pow : forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16) := by
    intro i; rw [<- hkb_succ]; exact hc_bounds i
  have hlinf_le : linfNormNat c <= 2 ^ (kb + 1) := paddedWeights_linf_le hfit1 a ha_pow
  have h2D : 2 ^ (kb + 1) = 2 * D := by dsimp [D, hardD]; rw [Nat.pow_succ]; ring
  have h4D : 2 ^ (kb + 2) - 1 <= 4 * D := by
    have hpow : 2 ^ (kb + 2) = 4 * D := by
      dsimp [D, hardD]; rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega
  have ha_l1_lo : m * D <= l1NormNat a := by
    unfold l1NormNat
    calc m * D = Finset.sum (Finset.univ : Finset (Fin m)) (fun _ => D) := by simp
      _ <= Finset.sum Finset.univ a := Finset.sum_le_sum fun j _ => (ha j).1
  have ha_l1_hi : l1NormNat a <= 2 * m * D := by
    unfold l1NormNat
    calc Finset.sum Finset.univ a
        <= Finset.sum (Finset.univ : Finset (Fin m)) (fun _ => 2 * D) :=
          Finset.sum_le_sum fun j _ => (ha j).2
      _ = 2 * m * D := by simp; ring
  have hc_l1 := paddedWeights_l1_bounds hfit1 a
  have hc_l1_lo : m * D <= l1NormNat c := le_trans ha_l1_lo hc_l1.1
  have hc_l1_hi : l1NormNat c <= 3 * m * D := by
    have hpad : 3 * (2 ^ (kb + 2) - 1) + n + 1 <= 13 * D := by
      calc 3 * (2 ^ (kb + 2) - 1) + n + 1 <= 3 * (4 * D) + D := by omega
        _ = 13 * D := by ring
    have hm13 : 13 * D <= m * D := by
      have hm13_nat : 13 <= m := by
        have h20 : 2 ^ 20 = 1048576 := by decide
        omega
      exact Nat.mul_le_mul_right D hm13_nat
    calc l1NormNat c
        <= l1NormNat a + 3 * (2 ^ (kb + 2) - 1) + n + 1 := hc_l1.2
      _ <= 2 * m * D + 13 * D := by omega
      _ <= 2 * m * D + m * D := Nat.add_le_add_left hm13 _
      _ = 3 * m * D := by ring
  have heven : Even (l1NormNat c) := paddedWeights_even_l1 (by omega : 0 < n) a
  have h100_linf : 100 * linfNormNat c <= l1NormNat c := by
    have hm200 : 200 <= m := by
      have h20 : 2 ^ 20 = 1048576 := by decide
      omega
    calc 100 * linfNormNat c <= 100 * (2 * D) := Nat.mul_le_mul_left 100 (by omega)
      _ = 200 * D := by ring
      _ <= m * D := Nat.mul_le_mul_right D hm200
      _ <= l1NormNat c := hc_l1_lo
  have h3B := paddedWeights_three_bases hfit2 a
  have hlinf_mono : linfNormNat c <= 2 ^ (kb + 2) - 1 := by
    have hle : 2 ^ (kb + 1) <= 2 ^ (kb + 2) - 1 := by
      have hpow : 2 ^ (kb + 2) = 2 * 2 ^ (kb + 1) := by rw [Nat.pow_succ]; ring
      have hpos : 1 <= 2 ^ (kb + 1) := Nat.pow_pos (by decide)
      omega
    exact le_trans hlinf_le hle
  have hB1 := isIndexBasis_mono hlinf_mono h3B.2.2.2.1.1
  have hB2 := isIndexBasis_mono hlinf_mono h3B.2.2.2.2.1.1
  have hB3 := isIndexBasis_mono hlinf_mono h3B.2.2.2.2.2.1
  have hm400 : 400 <= m := by
    have : 2 ^ 20 = 1048576 := by decide
    omega
  have hBc1 : 100 * Finset.sum (padSetB1 n m kb) c <= l1NormNat c := by
    rw [h3B.2.2.2.1.2]
    calc 100 * (2 ^ (kb + 2) - 1) <= 100 * (4 * D) := Nat.mul_le_mul_left 100 h4D
      _ = 400 * D := by ring
      _ <= m * D := Nat.mul_le_mul_right D hm400
      _ <= l1NormNat c := hc_l1_lo
  have hBc2 : 100 * Finset.sum (padSetB2 n m kb) c <= l1NormNat c := by
    rw [h3B.2.2.2.2.1.2]
    calc 100 * (2 ^ (kb + 2) - 1) <= 100 * (4 * D) := Nat.mul_le_mul_left 100 h4D
      _ = 400 * D := by ring
      _ <= m * D := Nat.mul_le_mul_right D hm400
      _ <= l1NormNat c := hc_l1_lo
  have hBc3 : 100 * Finset.sum (padSetB3 n m kb) c <= l1NormNat c := by
    rw [h3B.2.2.2.2.2.2]
    calc 100 * (2 ^ (kb + 2) - 1) <= 100 * (4 * D) := Nat.mul_le_mul_left 100 h4D
      _ = 400 * D := by ring
      _ <= m * D := Nat.mul_le_mul_right D hm400
      _ <= l1NormNat c := hc_l1_lo
  have hhalf := even_basis_exists_half_subset heven hB1 (by omega)
  have hhalf_mem := half_mem_knapsackIntHull_of_half_subset hhalf
  exact And.intro hc_pow (And.intro hc_pos (And.intro heven (And.intro h100_linf
    (And.intro hc_l1_lo (And.intro hc_l1_hi (And.intro h3B.1 (And.intro h3B.2.1
      (And.intro h3B.2.2.1 (And.intro hB1 (And.intro hB2 (And.intro hB3
        (And.intro hBc1 (And.intro hBc2 (And.intro hBc3
          (And.intro hhalf hhalf_mem)))))))))))))))

private theorem l1NormRat_restrict_padSetA {n m kb : Nat} (hfit : m + 3 * (kb + 2) + 2 <= n)
    (lam : Rat) (cp : Fin n -> Nat) (a : Fin m -> Nat) :
    let atilde : Fin m -> Nat := fun j => cp (Fin.mk j.val (by omega))
    l1NormNat atilde <= l1NormNat cp /\
    l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a) <=
      l1NormRat (scaleVec lam (natVecToRat cp) - natVecToRat (paddedWeights n m kb a)) := by
  intro atilde
  let emb : Fin m -> Fin n := fun j => Fin.mk j.val (by omega)
  have hemb_inj : forall j1 j2 : Fin m, emb j1 = emb j2 -> j1 = j2 := fun _ _ h =>
    Fin.ext (Fin.mk.inj h)
  have hemb_mem : forall j : Fin m, Membership.mem (padSetA n m) (emb j) := fun j =>
    Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) j.isLt)
  have hemb_surj : forall i : Fin n, Membership.mem (padSetA n m) i ->
      exists j : Fin m, emb j = i := fun i hi =>
    Exists.intro (Fin.mk i.val (Finset.mem_filter.mp hi).2) (Fin.ext rfl)
  have hpad_eq : forall j : Fin m, paddedWeights n m kb a (emb j) = a j := by
    intro j
    have hne : Ne ((emb j).val + 1) n := by simp only [emb]; omega
    unfold paddedWeights rawPadEntry
    simp only [hne, ite_false, emb, j.isLt]
    rfl
  constructor
  . have hbij : l1NormNat atilde = Finset.sum (padSetA n m) cp := by
      unfold l1NormNat
      refine Finset.sum_bij (fun j _ => emb j) (fun j _ => hemb_mem j)
        (fun j1 _ j2 _ h => hemb_inj j1 j2 h)
        (fun i hi => by
          cases hemb_surj i hi with | intro j hj =>
          exact Exists.intro j (Exists.intro (Finset.mem_univ j) hj))
        (fun _ _ => rfl)
    rw [hbij]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ (padSetA n m))
  . have hbij : l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a) =
        Finset.sum (padSetA n m) (fun i =>
          |(scaleVec lam (natVecToRat cp) - natVecToRat (paddedWeights n m kb a)) i|) := by
      unfold l1NormRat
      refine Finset.sum_bij (fun j _ => emb j) (fun j _ => hemb_mem j)
        (fun j1 _ j2 _ h => hemb_inj j1 j2 h)
        (fun i hi => by
          cases hemb_surj i hi with | intro j hj =>
          exact Exists.intro j (Exists.intro (Finset.mem_univ j) hj))
        (fun j _ => by
          have heq : (Fin.mk j.val (by omega) : Fin n) = emb j := rfl
          simp only [Pi.sub_apply, scaleVec, natVecToRat, atilde, heq, hpad_eq j])
    rw [hbij]
    unfold l1NormRat
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (padSetA n m))
      (fun i _ _ => abs_nonneg _)

/-- **Theorem 9 (Critical-Vector Length Lower Bound).** For `n >= 2^21`, any hard base vector
`a` with `IsHardBase n a`, `c := paddedWeights n (hardM n) (hardKb n) a`, and any `eps` in
`[1 / D, 1 / 1024]`, EVERY `x*(eps)`-critical vector `ctilde : Fin n -> Int` satisfies
`((hardM n : Rat) / 2^18) / eps < (l1NormInt ctilde : Rat)`. -/
theorem thm9_critical_lower_bound {n : Nat} (hn : 2 ^ 21 <= n) {a : Fin (hardM n) -> Nat}
    (ha : IsHardBase n a) {eps : Rat}
    (heps_lo : (1 : Rat) / (hardD n : Rat) <= eps) (heps_hi : eps <= (1 : Rat) / 1024)
    {ctilde : Fin n -> Int} (hcrit : IsCritical (paddedWeights n (hardM n) (hardKb n) a) eps ctilde) :
    ((hardM n : Rat) / 2 ^ 18) / eps < (l1NormInt ctilde : Rat) := by
  let m := hardM n
  let kb := hardKb n
  let D := hardD n
  let c := paddedWeights n m kb a
  have hb := hardParams_bounds n hn
  have hprops := paddedWeights_hard_props hn ha.1
  have hD_pos : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hb.2.2.2.1
  have heps_pos : 0 < eps := lt_of_lt_of_le (one_div_pos.mpr hD_pos) heps_lo
  have heps32 : eps <= (1 : Rat) / 32 := by linarith
  have heps0 : 0 <= eps := le_of_lt heps_pos
  by_cases hgt : ((m : Rat) / 2 ^ 18) / eps < (l1NormInt ctilde : Rat)
  . exact hgt
  . exfalso
    have hle : (l1NormInt ctilde : Rat) <= ((m : Rat) / 2 ^ 18) / eps := le_of_not_gt hgt
    have hpos_res := lem2_posPart_critical (by linarith) hcrit
    let cp : Fin n -> Nat := posPartNat ctilde
    have hcp_crit : IsCritical c eps (fun i => (cp i : Int)) := hpos_res.1
    have hcp_l1 : l1NormNat cp <= l1NormInt ctilde := l1NormNat_posPart_le ctilde
    have hc_pos := hprops.2.1
    have heven := hprops.2.2.1
    have hlinf := hprops.2.2.2.1
    have hc_l1_hi := hprops.2.2.2.2.2.1
    have hB1 := hprops.2.2.2.2.2.2.2.2.2.1
    have hB2 := hprops.2.2.2.2.2.2.2.2.2.2.1
    have hB3 := hprops.2.2.2.2.2.2.2.2.2.2.2.1
    have hBc1 := hprops.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBc2 := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBc3 := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have happrox := lem5_critical_diophantine_approx hc_pos hlinf heven
      hprops.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2.1
      hB1 hB2 hB3 hBc1 hBc2 hBc3 heps0 heps32 hcp_crit
    cases happrox with | intro lam hlam =>
    have heps_lo_pow : (1 : Rat) / (2 ^ kb : Rat) <= eps := by
      have hDeq : ((D : Nat) : Rat) = (2 ^ kb : Rat) := by
        dsimp [D, hardD]; push_cast; rfl
      rw [<- hDeq]; exact heps_lo
    cases dyadic_bucket_cover (by omega : 10 <= kb) heps_lo_pow heps_hi with | intro r hr =>
    have hr10 := hr.1
    have hrkb := hr.2.1
    have hr_lo := hr.2.2.1
    have hr_hi := hr.2.2.2
    have hfit2 : m + 3 * (kb + 2) + 2 <= n := hb.2.2.2.2.1
    have hrest := l1NormRat_restrict_padSetA hfit2 lam cp a
    let atilde : Fin m -> Nat := fun j => cp (Fin.mk j.val (by omega))
    have hatilde_l1 : (l1NormNat atilde : Rat) <= ((m : Rat) / 2 ^ 17) * (2 ^ r : Rat) := by
      have h1 : (l1NormNat atilde : Rat) <= (l1NormNat cp : Rat) := Nat.cast_le.mpr hrest.1
      have h2 : (l1NormNat cp : Rat) <= (l1NormInt ctilde : Rat) := Nat.cast_le.mpr hcp_l1
      have hinv : (1 : Rat) / eps <= 2 * (2 ^ r : Rat) := by
        have hpos_r : (0 : Rat) < 2 * (2 ^ r : Rat) := by
          have hpow_rat : (0 : Rat) < ((2 ^ r : Nat) : Rat) :=
            Nat.cast_pos.mpr (Nat.pow_pos (by decide))
          push_cast at hpow_rat
          linarith
        have h1 : 1 = (2 * (2 ^ r : Rat)) * ((1 : Rat) / (2 * (2 ^ r : Rat))) := by
          field_simp [ne_of_gt hpos_r]
        have h2 : (2 * (2 ^ r : Rat)) * ((1 : Rat) / (2 * (2 ^ r : Rat))) <=
            (2 * (2 ^ r : Rat)) * eps := mul_le_mul_of_nonneg_left hr_lo (le_of_lt hpos_r)
        have h3 : (1 : Rat) / eps * eps = 1 := by field_simp [ne_of_gt heps_pos]
        nlinarith
      have hm_nn : (0 : Rat) <= (m : Rat) / 2 ^ 18 := by positivity
      have hdiv_eq : ((m : Rat) / 2 ^ 18) / eps = ((m : Rat) / 2 ^ 18) * ((1 : Rat) / eps) := by
        ring
      have hmul : ((m : Rat) / 2 ^ 18) * ((1 : Rat) / eps) <=
          ((m : Rat) / 2 ^ 18) * (2 * (2 ^ r : Rat)) := mul_le_mul_of_nonneg_left hinv hm_nn
      have hrhs : ((m : Rat) / 2 ^ 18) * (2 * (2 ^ r : Rat)) =
          ((m : Rat) / 2 ^ 17) * (2 ^ r : Rat) := by ring
      linarith
    have hhard := ha.2 r hr10 hrkb lam hlam.1 atilde hatilde_l1
    have hsub_approx : l1NormRat (scaleVec lam (natVecToRat atilde) - natVecToRat a) <=
        100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat) := by
      have h96 : 32 * eps * (l1NormNat c : Rat) <=
          100 * ((1 : Rat) / (2 ^ r : Rat)) * (m : Rat) * (D : Rat) := by
        have hc_q : (l1NormNat c : Rat) <= 3 * (m : Rat) * (D : Rat) := by
          exact_mod_cast hc_l1_hi
        have hmD_nn : 0 <= (m : Rat) * (D : Rat) := by positivity
        have h1 : 32 * eps * (l1NormNat c : Rat) <= 32 * eps * (3 * (m : Rat) * (D : Rat)) :=
          mul_le_mul_of_nonneg_left hc_q (by linarith)
        have h2 : 96 * eps * ((m : Rat) * (D : Rat)) <=
            96 * ((1 : Rat) / (2 ^ r : Rat)) * ((m : Rat) * (D : Rat)) :=
          mul_le_mul_of_nonneg_right (by linarith) hmD_nn
        have h3 : 96 * ((1 : Rat) / (2 ^ r : Rat)) * ((m : Rat) * (D : Rat)) <=
            100 * ((1 : Rat) / (2 ^ r : Rat)) * ((m : Rat) * (D : Rat)) := by
          have hr_pos : 0 <= (1 : Rat) / (2 ^ r : Rat) := by positivity
          have hprod : 0 <= ((1 : Rat) / (2 ^ r : Rat)) * ((m : Rat) * (D : Rat)) :=
            mul_nonneg hr_pos hmD_nn
          nlinarith
        linarith
      exact le_trans hrest.2 (le_trans hlam.2 h96)
    linarith

/-- **Theorem 9 (`minCriticalL1` Form).** Under the hypotheses of `thm9_critical_lower_bound`,
`((hardM n : Rat) / 2^18) / eps < (minCriticalL1 c eps : Rat)` and
`(n : Rat) / (2^20 * eps) < (minCriticalL1 c eps : Rat)`. -/
theorem thm9_minCritical_lower_bound {n : Nat} (hn : 2 ^ 21 <= n) {a : Fin (hardM n) -> Nat}
    (ha : IsHardBase n a) {eps : Rat}
    (heps_lo : (1 : Rat) / (hardD n : Rat) <= eps) (heps_hi : eps <= (1 : Rat) / 1024) :
    let c := paddedWeights n (hardM n) (hardKb n) a
    ((hardM n : Rat) / 2 ^ 18) / eps < (minCriticalL1 c eps : Rat) /\
    (n : Rat) / (2 ^ 20 * eps) < (minCriticalL1 c eps : Rat) := by
  intro c
  have hb := hardParams_bounds n hn
  have hprops := paddedWeights_hard_props hn ha.1
  have hD_pos : (0 : Rat) < (hardD n : Rat) := Nat.cast_pos.mpr hb.2.2.2.1
  have heps_pos : 0 < eps := lt_of_lt_of_le (one_div_pos.mpr hD_pos) heps_lo
  have h0_mem : 0 < n := by omega
  have hc_ne : Ne c 0 := by
    intro h0
    have hz := hprops.2.1 (Fin.mk 0 h0_mem)
    have heq := congrFun h0 (Fin.mk 0 h0_mem)
    dsimp [c] at hz heq
    rw [heq] at hz
    exact Nat.lt_irrefl 0 hz
  cases exists_minCritical_witness hc_ne (le_of_lt heps_pos) with | intro ctilde hct =>
  have hm_lb := thm9_critical_lower_bound hn ha heps_lo heps_hi hct.2.1
  rw [hct.2.2] at hm_lb
  have hn_le_4m : n <= 4 * hardM n := by unfold hardM; omega
  have hn_div : (n : Rat) / (2 ^ 20 * eps) <= ((hardM n : Rat) / 2 ^ 18) / eps := by
    have hq : (n : Rat) <= 4 * (hardM n : Rat) := by exact_mod_cast hn_le_4m
    have heps_ne : Ne eps 0 := ne_of_gt heps_pos
    have h1 : (n : Rat) / (2 ^ 20 * eps) <= (4 * (hardM n : Rat)) / (2 ^ 20 * eps) :=
      div_le_div_of_nonneg_right hq (by positivity)
    have h2 : (4 * (hardM n : Rat)) / (2 ^ 20 * eps) = ((hardM n : Rat) / 2 ^ 18) / eps := by
      field_simp [heps_ne]; ring
    linarith
  exact And.intro hm_lb (lt_of_le_of_lt hn_div hm_lb)

/-- Rank lower bound from any hard base vector `a`: `n^2 <= 2^26 * chvatalRank (P(c, 1/4))`. -/
theorem thm1_rank_of_hard_base {n : Nat} (hn : 2 ^ 21 <= n) {a : Fin (hardM n) -> Nat}
    (ha : IsHardBase n a) :
    let c := paddedWeights n (hardM n) (hardKb n) a
    n ^ 2 <= 2 ^ 26 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) /\
    (n : Rat) ^ 2 / (2 ^ 26 : Rat) <=
      (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat) := by
  intro c
  have hb := hardParams_bounds n hn
  have hprops := paddedWeights_hard_props hn ha.1
  let m := hardM n
  let kb := hardKb n
  let D := hardD n
  let delta_0 : Rat := (1 : Rat) / 1024
  let delta_1 : Rat := (1 : Rat) / (D : Rat)
  let gamma : Rat := (m : Rat) / 2 ^ 18
  let g : Nat := m / (3 * 2 ^ 18)
  let h : Nat := kb - 10
  have hD_pos : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hb.2.2.2.1
  have hd1_pos : 0 < delta_1 := one_div_pos.mpr hD_pos
  have hd10 : delta_1 <= delta_0 := by
    have hpow : 2 ^ 10 <= D := by unfold D; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hq : (1024 : Rat) <= (D : Rat) := by exact_mod_cast hpow
    exact one_div_le_one_div_of_le (by norm_num) hq
  have hd04 : delta_0 <= (1 : Rat) / 4 := by unfold delta_0; norm_num
  have hgamma : 3 <= gamma := by
    have hm_q : (2 ^ 20 : Rat) <= (m : Rat) := by exact_mod_cast hb.1
    unfold gamma; linarith
  have hL : forall eps : Rat, delta_1 <= eps -> eps <= delta_0 ->
      gamma / eps <= (minCriticalL1 c eps : Rat) := fun eps hlo hhi =>
    le_of_lt (thm9_minCritical_lower_bound hn ha hlo hhi).1
  have hg : 3 * (g : Rat) <= gamma := by
    have hnat : 3 * 2 ^ 18 * g <= m := by unfold g; exact Nat.mul_div_le m (3 * 2 ^ 18)
    have hq : ((3 * 2 ^ 18 * g : Nat) : Rat) <= (m : Rat) := Nat.cast_le.mpr hnat
    push_cast at hq
    unfold gamma
    linarith
  have hh : delta_1 <= delta_0 * ((1 : Rat) / 2) ^ h := by
    have hpow : 2 ^ 10 * 2 ^ h = D := by
      unfold D h; rw [<- Nat.pow_add]; congr 1; omega
    have hq : ((2 ^ 10 * 2 ^ h : Nat) : Rat) = (D : Rat) := by exact_mod_cast hpow
    have hprod : (1024 : Rat) * (2 : Rat) ^ h = (D : Rat) := by
      push_cast at hq; exact hq
    have heq : delta_0 * ((1 : Rat) / 2) ^ h = delta_1 := by
      unfold delta_0 delta_1
      rw [<- hprod]
      have h2h : ((1 : Rat) / 2) ^ h * (2 : Rat) ^ h = 1 := by
        rw [<- mul_pow]; norm_num
      have h2h_ne : Ne ((2 : Rat) ^ h) 0 := pow_ne_zero h (by norm_num)
      calc ((1 : Rat) / 1024) * ((1 : Rat) / 2) ^ h
          = ((1 : Rat) / 1024) * (((1 : Rat) / 2) ^ h * (2 : Rat) ^ h) / (2 : Rat) ^ h := by
              field_simp [h2h_ne]
        _ = (1 : Rat) / (1024 * (2 : Rat) ^ h) := by rw [h2h]; ring
    exact le_of_eq heq.symm
  have hn_pos : 0 < n := by omega
  have hhalf := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhalf_mem := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hiter := lem3_lowerBound_iter hn_pos hhalf hd1_pos hd10 hd04 hgamma hL hg hh
  let step : Rat := 1 - 3 / (2 * gamma)
  let eps_end : Rat := delta_0 * step ^ (h * g)
  have hx_in_d0 : Membership.mem (gcClosureIter (knapsackPolytope c delta_0) (h * g))
      (xStar eps_end) := hiter.1
  have hmono_P : knapsackPolytope c delta_0 <= knapsackPolytope c ((1 : Rat) / 4) :=
    knapsackPolytope_mono_eps hhalf_mem (by unfold delta_0; norm_num) (by unfold delta_0; norm_num)
  have hx_in_4 : Membership.mem (gcClosureIter (knapsackPolytope c ((1 : Rat) / 4)) (h * g))
      (xStar eps_end) := gcClosureIter_mono hmono_P (h * g) hx_in_d0
  have heps_end_pos : 0 < eps_end := by
    have hstep_pos : 0 < step := by
      unfold step
      have hdiv : 3 / (2 * gamma) <= (1 : Rat) / 2 := by
        have hpos : 0 < 2 * gamma := by linarith
        have heq : 3 = (3 / (2 * gamma)) * (2 * gamma) := by
          field_simp [(by linarith : Ne gamma 0)]
        nlinarith
      linarith
    exact mul_pos (by unfold delta_0; norm_num) (pow_pos hstep_pos (h * g))
  have hx_not_int : Not (Membership.mem
      (integerHull (knapsackPolytope c ((1 : Rat) / 4))) (xStar eps_end)) := by
    intro hxI
    rw [integerHull_knapsackPolytope hn_pos c (by norm_num) (by norm_num)] at hxI
    have hdot := dotProduct_le_half_of_mem_knapsackIntHull c hxI
    rw [dotProduct_natVec_xStar] at hdot
    have hc_l1_pos : (0 : Rat) < (l1NormNat c : Rat) := by
      have hc1 : 0 < m * D := Nat.mul_pos (by
        have : 2 ^ 20 <= m := hb.1; omega) hb.2.2.2.1
      exact Nat.cast_pos.mpr (lt_of_lt_of_le hc1 hprops.2.2.2.2.1)
    nlinarith
  have hfin := knapsackPolytope_finite_chvatalRank hn_pos c (by norm_num : -(1 : Rat) / 2 < (1 : Rat) / 4)
    (by norm_num : (1 : Rat) / 4 < (1 : Rat) / 2)
  have hrank_succ := chvatalRank_ge_of_witness (K := h * g + 1) (convex_convexHull Rat _) hfin
    (Or.inr (Exists.intro (xStar eps_end) (And.intro hx_in_4 hx_not_int)))
  have hrank_hg : h * g <= chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) :=
    Nat.le_of_succ_le hrank_succ
  have h17h : n <= 17 * h := by
    have hn_val : 2097152 <= n := by
      have : 2 ^ 21 = 2097152 := by decide
      omega
    have heq_h : h = n / 16 - 11 := by unfold h kb hardKb; omega
    omega
  have hg_ge1 : 1 <= g := by
    unfold g
    have : 2 ^ 20 = 1048576 := by decide
    have hm_val : 1048576 <= m := by omega
    have hc_val : 3 * 2 ^ 18 = 786432 := by decide
    omega
  have hm_lt_g : m < 6 * 2 ^ 18 * g := by
    have hrem : m < (g + 1) * (3 * 2 ^ 18) := by
      unfold g
      have hdiv := Nat.lt_mul_div_succ m (by decide : 0 < 3 * 2 ^ 18)
      rw [mul_comm] at hdiv
      exact hdiv
    have h2g : g + 1 <= 2 * g := by omega
    calc m < (g + 1) * (3 * 2 ^ 18) := hrem
      _ <= (2 * g) * (3 * 2 ^ 18) := Nat.mul_le_mul_right _ h2g
      _ = 6 * 2 ^ 18 * g := by ring
  have h12g : n <= 12 * 2 ^ 18 * g := by
    have hn2m : n <= 2 * m + 1 := by unfold m hardM; omega
    omega
  have hn2_nat : n ^ 2 <= 2 ^ 26 * (h * g) := by
    calc n ^ 2 = n * n := by ring
      _ <= (17 * h) * (12 * 2 ^ 18 * g) := Nat.mul_le_mul h17h h12g
      _ = 204 * 2 ^ 18 * (h * g) := by ring
      _ <= 256 * 2 ^ 18 * (h * g) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 26 * (h * g) := by
          have : (256 : Nat) * 2 ^ 18 = 2 ^ 26 := by decide
          rw [this]
  have hnat_final : n ^ 2 <= 2 ^ 26 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) :=
    le_trans hn2_nat (Nat.mul_le_mul_left _ hrank_hg)
  have hrat_final : (n : Rat) ^ 2 / (2 ^ 26 : Rat) <=
      (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat) := by
    have hq : ((n ^ 2 : Nat) : Rat) <=
        ((2 ^ 26 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Nat) : Rat) :=
      Nat.cast_le.mpr hnat_final
    push_cast at hq
    linarith
  exact And.intro hnat_final hrat_final

/-- **Main Theorem 1 (Rothvoss-Sanita Quadratic Chvatal Rank).** For every `n >= 2^21`, there
exists a positive even-parity weight vector `c : Fin n -> Nat` with `1 <= c i <= 2^(n / 16)`,
`(1/2) 1 in knapsackIntHull c`, Theorem 9 critical-vector lower bounds across `[1/D, 1/1024]`,
and `chvatalRank (knapsackPolytope c (1/4)) >= n^2 / 2^26`. -/
theorem thm1_quadratic_chvatal_rank (n : Nat) (hn : 2 ^ 21 <= n) :
    exists c : Fin n -> Nat,
      (forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16)) /\
      Even (l1NormNat c) /\
      Membership.mem (knapsackIntHull c) (halfOnesVec n) /\
      (forall eps : Rat, (1 : Rat) / (hardD n : Rat) <= eps -> eps <= (1 : Rat) / 1024 ->
        ((hardM n : Rat) / 2 ^ 18) / eps < (minCriticalL1 c eps : Rat) /\
        (n : Rat) / (2 ^ 20 * eps) < (minCriticalL1 c eps : Rat)) /\
      n ^ 2 <= 2 ^ 26 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) /\
      (n : Rat) ^ 2 / (2 ^ 26 : Rat) <=
        (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat) := by
  cases lem8_exists_hard_base n hn with | intro a ha =>
  let c := paddedWeights n (hardM n) (hardKb n) a
  have hprops := paddedWeights_hard_props hn ha.1
  have hrank := thm1_rank_of_hard_base hn ha
  refine Exists.intro c (And.intro hprops.1 (And.intro hprops.2.2.1
    (And.intro hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (And.intro (fun eps hlo hhi => thm9_minCritical_lower_bound hn ha hlo hhi) hrank))))

/-- Universal positive-dimension form (`forall n >= 1`): `chvatalRank >= n^2 / 2^42` with
`1 <= c i <= 2^(n / 16)` (witnessed by `c = 1` for `1 <= n < 2^21` and `thm1_quadratic_chvatal_rank`
for `n >= 2^21`). -/
theorem thm1_all_pos_n_quadratic_rank (n : Nat) (hn : 1 <= n) :
    exists c : Fin n -> Nat,
      (forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16)) /\
      n ^ 2 <= 2 ^ 42 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) /\
      (n : Rat) ^ 2 / (2 ^ 42 : Rat) <=
        (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat) := by
  by_cases hbig : 2 ^ 21 <= n
  . cases thm1_quadratic_chvatal_rank n hbig with | intro c hc =>
    have hpow : 2 ^ 26 <= 2 ^ 42 := Nat.pow_le_pow_right (by decide) (by decide)
    have hrank_nat : n ^ 2 <= 2 ^ 42 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) :=
      le_trans hc.2.2.2.2.1 (Nat.mul_le_mul_right _ hpow)
    have hrank_rat : (n : Rat) ^ 2 / (2 ^ 42 : Rat) <=
        (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat) := by
      have hq : ((n ^ 2 : Nat) : Rat) <=
          ((2 ^ 42 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Nat) : Rat) :=
        Nat.cast_le.mpr hrank_nat
      push_cast at hq
      linarith
    exact Exists.intro c (And.intro hc.1 (And.intro hrank_nat hrank_rat))
  . let c : Fin n -> Nat := fun _ => 1
    have hbounds : forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16) := fun _ =>
      And.intro (le_refl 1) (Nat.pow_pos (by decide))
    have hx_in : Membership.mem (gcClosureIter (knapsackPolytope c ((1 : Rat) / 4)) 0)
        (xStar ((1 : Rat) / 4)) := subset_convexHull Rat _ (Set.mem_insert _ _)
    have hx_not_int : Not (Membership.mem
        (integerHull (knapsackPolytope c ((1 : Rat) / 4))) (xStar ((1 : Rat) / 4))) := by
      intro hxI
      rw [integerHull_knapsackPolytope hn c (by norm_num) (by norm_num)] at hxI
      have hdot := dotProduct_le_half_of_mem_knapsackIntHull c hxI
      rw [dotProduct_natVec_xStar] at hdot
      have hl1 : l1NormNat c = n := by unfold l1NormNat c; simp
      rw [hl1] at hdot
      have hn_q : (1 : Rat) <= (n : Rat) := by exact_mod_cast hn
      linarith
    have hfin := knapsackPolytope_finite_chvatalRank hn c (by norm_num : -(1 : Rat) / 2 < (1 : Rat) / 4)
      (by norm_num : (1 : Rat) / 4 < (1 : Rat) / 2)
    have h1_le : 1 <= chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) :=
      chvatalRank_ge_of_witness (K := 1) (convex_convexHull Rat _) hfin
        (Or.inr (Exists.intro (xStar ((1 : Rat) / 4)) (And.intro hx_in hx_not_int)))
    have hn_lt : n < 2 ^ 21 := Nat.lt_of_not_ge hbig
    have hn2_le : n ^ 2 <= 2 ^ 42 := by
      calc n ^ 2 = n * n := by ring
        _ <= 2 ^ 21 * 2 ^ 21 := Nat.mul_le_mul (le_of_lt hn_lt) (le_of_lt hn_lt)
        _ = 2 ^ 42 := by decide
    have hrank_nat : n ^ 2 <= 2 ^ 42 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) :=
      le_trans hn2_le (Nat.le_mul_of_pos_right (2 ^ 42) h1_le)
    have hrank_rat : (n : Rat) ^ 2 / (2 ^ 42 : Rat) <=
        (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat) := by
      have hq : ((n ^ 2 : Nat) : Rat) <=
          ((2 ^ 42 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Nat) : Rat) :=
        Nat.cast_le.mpr hrank_nat
      push_cast at hq
      linarith
    exact Exists.intro c (And.intro hbounds (And.intro hrank_nat hrank_rat))

end MainTheorems

end PNP.RothvossS12
