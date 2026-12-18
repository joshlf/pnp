/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RothvossS12DiophantineRankTheorem

/-!
# Rothvoss-Sanita Quadratic Chvatal Rank Atlas and Audit Witnesses

This module packages the end-to-end formalization of Thomas Rothvoss and Laura Sanita,
*"0/1 Polytopes with Quadratic Chvatal Rank"* (*IPCO 2013*, `doi:10.1007/978-3-642-36694-9_30`;
*Operations Research* 2017, `doi:10.1287/opre.2016.1549`; `arXiv:1204.4753v1`), entirely over
`Rat`, `Int`, and `Nat` on top of `PNP.RothvossS12DiophantineRankTheorem` with zero extra
Mathlib imports.

## Main Components

1. **Concrete Paper-Defect and Contrast Witnesses (`Section 1`):**
   - `lem8_q0_published_bound_refutation`: refutes the published Lemma 8 `q = 0` inclusion at
     `eps = 1/4` (`density = 1`) and verifies that `eps <= 1/1024` excludes `q = 0`.
   - `thm9_published_128_vs_repaired_96`: contrasts the repaired `32 * 3 = 96 <= 100` bound for
     `paddedWeights` against the published `64 * n * D = 128 * m * D` constant.
   - `allOnes_n4_eps_quarter_witness` and `allOnes_n2_eps_quarter_rank1`: concrete all-ones
     witnesses (`minCriticalL1 = 3`, uniform `L_c(eps) <= 4`, and exact rank `1` at `n = 2`)
     contrasting with Theorem 9 (`Omega(n / eps)`) and Theorem 1 (`Omega(n^2)`).
2. **Bundled Formal Certificate (`Section 2`):**
   - `RothvossS12QuadraticChvatalCert`: structured certificate aggregating Theorem 1 (`n >= 2^21`
     and `n >= 1`), Theorem 9, Lemma 5, Lemma 8, Appendix A Lemma 10, Appendix B Lemma 11, and
     all refutation / contrast witnesses, instantiated by `rothvossS12_quadratic_chvatal_cert`.
-/

set_option autoImplicit false

namespace PNP.RothvossS12

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore

/-! ## Section 1: Concrete Defect Refutations and All-Ones Contrast Witnesses -/

section Witnesses

/-- Refutation of the published Lemma 8 `q = 0` density claim at `eps = 1/4` (`[RS12-P2-1]`):
at `eps = 1/4`, EVERY `D >= 1`, EVERY `lam : Rat`, and EVERY `a_val in [D, 2*D]` satisfies
`|lam * 0 - a_val| <= 400 * eps * D`, giving unit density `1` on `[D, 2*D]`; contrastingly,
for `eps <= 1/1024`, `q = 0` is impossible (`400 * eps * D < |lam * 0 - a_val|`). -/
theorem lem8_q0_published_bound_refutation :
    (forall (D : Nat), 1 <= D -> forall (lam : Rat) (a_val : Nat),
      D <= a_val -> a_val <= 2 * D ->
      |lam * (0 : Rat) - (a_val : Rat)| <= 400 * ((1 : Rat) / 4) * (D : Rat)) /\
    (forall (D : Nat), 1 <= D -> forall (lam : Rat) (a_val : Nat) (eps : Rat),
      D <= a_val -> eps <= (1 : Rat) / 1024 ->
      400 * eps * (D : Rat) < |lam * (0 : Rat) - (a_val : Rat)|) := by
  constructor
  . intro D _hD lam a_val _hlo hhi
    have hnn : (0 : Rat) <= (a_val : Rat) := Nat.cast_nonneg a_val
    rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg hnn]
    have hq : (a_val : Rat) <= 2 * (D : Rat) := by exact_mod_cast hhi
    have hD0 : (0 : Rat) <= (D : Rat) := Nat.cast_nonneg D
    linarith
  . intro D hD lam a_val eps hlo heps
    have hnn : (0 : Rat) <= (a_val : Rat) := Nat.cast_nonneg a_val
    rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg hnn]
    have hD1 : (1 : Rat) <= (D : Rat) := by exact_mod_cast hD
    have hD_pos : (0 : Rat) < (D : Rat) := by linarith
    have hDq : (D : Rat) <= (a_val : Rat) := by exact_mod_cast hlo
    have h400 : 400 * eps <= (400 : Rat) / 1024 := by linarith
    have hmul : 400 * eps * (D : Rat) <= ((400 : Rat) / 1024) * (D : Rat) :=
      mul_le_mul_of_nonneg_right h400 (le_of_lt hD_pos)
    linarith

/-- Theorem 9 constant reconciliation (`[RS12-P2-2]`): with `||c||_1 <= 3 * m * D` and
`0 <= eps <= eps_r`, the repaired bound `32 * eps * ||c||_1 <= 96 * eps_r * m * D <= 100 * eps_r * m * D`
holds, whereas the published constant `64 * n * D = 128 * m * D` exceeds `100` (`100 < 128`). -/
theorem thm9_published_128_vs_repaired_96 :
    (100 : Rat) < 128 /\
    forall (n m D : Nat) (c : Fin n -> Nat) (eps eps_r : Rat),
      0 <= eps -> eps <= eps_r -> l1NormNat c <= 3 * m * D ->
      32 * eps * (l1NormNat c : Rat) <= 96 * eps_r * (m : Rat) * (D : Rat) /\
      96 * eps_r * (m : Rat) * (D : Rat) <= 100 * eps_r * (m : Rat) * (D : Rat) := by
  refine And.intro (by norm_num) ?_
  intro n m D c eps eps_r heps0 heps_le hc_le
  have h1 : 0 <= (l1NormNat c : Rat) := Nat.cast_nonneg _
  have hmD : 0 <= (m : Rat) * (D : Rat) := mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg D)
  have heps_r0 : 0 <= eps_r := le_trans heps0 heps_le
  have hcq : (l1NormNat c : Rat) <= 3 * (m : Rat) * (D : Rat) := by exact_mod_cast hc_le
  have hstep1 : 32 * eps * (l1NormNat c : Rat) <= 32 * eps * (3 * (m : Rat) * (D : Rat)) :=
    mul_le_mul_of_nonneg_left hcq (by linarith)
  have hstep2 : 96 * eps * ((m : Rat) * (D : Rat)) <= 96 * eps_r * ((m : Rat) * (D : Rat)) :=
    mul_le_mul_of_nonneg_right (by linarith) hmD
  have hprod : 0 <= eps_r * ((m : Rat) * (D : Rat)) := mul_nonneg heps_r0 hmD
  have hb1 : 32 * eps * (l1NormNat c : Rat) <= 96 * eps_r * (m : Rat) * (D : Rat) := by
    linarith
  have hb2 : 96 * eps_r * (m : Rat) * (D : Rat) <= 100 * eps_r * (m : Rat) * (D : Rat) := by
    nlinarith
  exact And.intro hb1 hb2

/-- All-ones critical-vector witness at `n = 4, c = (1, 1, 1, 1)` (`[RS12-E3, E5]`):
`ctilde = (1, 1, 1, 0)` is `x*(1/4)`-critical of norm `3`, giving `minCriticalL1 c (1/4) = 3`
(between `4/2 < 3` from Lemma 11 and `3 <= 4 / (1/4) = 16` from Lemma 10), and for every
`0 <= eps < 1/2`, `minCriticalL1 c eps <= 4` (uniform `O(n)` behavior vs Theorem 9's `Omega(n/eps)`). -/
theorem allOnes_n4_eps_quarter_witness :
    let c : Fin 4 -> Nat := fun _ => 1
    let ctilde3 : Fin 4 -> Int := ![1, 1, 1, 0]
    IsCritical c ((1 : Rat) / 4) ctilde3 /\
    minCriticalL1 c ((1 : Rat) / 4) = 3 /\
    forall eps : Rat, 0 <= eps -> eps < (1 : Rat) / 2 -> minCriticalL1 c eps <= 4 := by
  intro c ctilde3
  have hcrit3 : IsCritical c ((1 : Rat) / 4) ctilde3 := by
    constructor
    . intro h0
      have h := congrFun h0 0
      simp [ctilde3] at h
    . intro x hx
      have hsum : x 0 + x 1 + x 2 + x 3 <= 2 := by
        have hd := hx.2
        have hl1 : l1NormNat c = 4 := by decide
        rw [hl1] at hd
        unfold dotProduct natVecToRat c at hd
        simp only [Fin.sum_univ_four, Nat.cast_one, one_mul] at hd
        linarith
      have h3 : 0 <= x 3 := (hx.1 3).nonneg
      unfold dotProduct intVecToRat ctilde3 xStar
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      linarith
  have hle3 : minCriticalL1 c ((1 : Rat) / 4) <= 3 := by
    have hl1 : l1NormInt ctilde3 = 3 := by decide
    rw [<- hl1]
    exact minCriticalL1_le_of_isCritical (by norm_num) hcrit3
  have hgt2 : 2 < minCriticalL1 c ((1 : Rat) / 4) := by
    have hc_ne : Ne c 0 := by
      intro h0
      have h := congrFun h0 0
      simp [c] at h
    cases exists_minCritical_witness hc_ne (by norm_num : (0 : Rat) <= (1 : Rat) / 4) with
      | intro ct hct =>
    have hlb := lem11_allOnes_lower_bound (n := 4) (by norm_num) (by norm_num) hct.2.1
    rw [hct.2.2] at hlb
    have hq : (2 : Rat) < (minCriticalL1 c ((1 : Rat) / 4) : Rat) := by linarith
    exact Nat.cast_lt.mp hq
  have heq3 : minCriticalL1 c ((1 : Rat) / 4) = 3 := by omega
  refine And.intro hcrit3 (And.intro heq3 ?_)
  intro eps heps0 heps2
  let cInt : Fin 4 -> Int := fun _ => 1
  have hcrit4 : IsCritical c eps cInt := by
    constructor
    . intro h0
      have h := congrFun h0 0
      simp [cInt] at h
    . intro x hx
      have hd := hx.2
      have hcEq : intVecToRat cInt = natVecToRat c := rfl
      rw [hcEq, dotProduct_natVec_xStar]
      have hl1 : l1NormNat c = 4 := by decide
      rw [hl1] at hd
      rw [hl1]
      linarith
  have hl1_4 : l1NormInt cInt = 4 := by decide
  exact le_trans (minCriticalL1_le_of_isCritical (by linarith) hcrit4) (le_of_eq hl1_4)

/-- Exact rank-1 all-ones contrast at `n = 2, c = (1, 1), eps = 1/4`:
`chvatalRank (knapsackPolytope (fun _ : Fin 2 => 1) (1/4)) = 1`. -/
theorem allOnes_n2_eps_quarter_rank1 :
    chvatalRank (knapsackPolytope (fun _ : Fin 2 => 1) ((1 : Rat) / 4)) = 1 := by
  let c : Fin 2 -> Nat := fun _ => 1
  let P := knapsackPolytope c ((1 : Rat) / 4)
  have hn : 0 < (2 : Nat) := by decide
  have hlo : -(1 : Rat) / 2 < (1 : Rat) / 4 := by norm_num
  have hhi : (1 : Rat) / 4 < (1 : Rat) / 2 := by norm_num
  have hfin := knapsackPolytope_finite_chvatalRank hn c hlo hhi
  have hx_in : Membership.mem (gcClosureIter P 0) (xStar ((1 : Rat) / 4)) :=
    subset_convexHull Rat _ (Set.mem_insert _ _)
  have hx_not_int : Not (Membership.mem (integerHull P) (xStar ((1 : Rat) / 4))) := by
    intro hxI
    rw [integerHull_knapsackPolytope hn c hlo hhi] at hxI
    have hdot := dotProduct_le_half_of_mem_knapsackIntHull c hxI
    rw [dotProduct_natVec_xStar] at hdot
    have hl1 : l1NormNat c = 2 := by decide
    rw [hl1] at hdot
    norm_num at hdot
  have hge1 : 1 <= chvatalRank P :=
    chvatalRank_ge_of_witness (K := 1) (convex_convexHull Rat _) hfin
      (Or.inr (Exists.intro (xStar ((1 : Rat) / 4)) (And.intro hx_in hx_not_int)))
  have hclos_eq : gcClosureIter P 1 = integerHull P := by
    apply Set.Subset.antisymm
    . intro x hx
      rw [integerHull_knapsackPolytope hn c hlo hhi]
      have hxP : Membership.mem P x := hx.1
      have hcube := knapsackPolytope_subset_unitCube c (le_of_lt hlo) (le_of_lt hhi) hxP
      have hx0_lo : 0 <= x 0 := (hcube 0).1
      have hx1_lo : 0 <= x 1 := (hcube 1).1
      let onesInt : Fin 2 -> Int := fun _ => 1
      have hvalid : forall y : Fin 2 -> Rat, Membership.mem P y ->
          dotProduct (intVecToRat onesInt) y <= (3 : Rat) / 2 := by
        intro y hy
        have hconv : Convex Rat {z : Fin 2 -> Rat |
            dotProduct (intVecToRat onesInt) z <= (3 : Rat) / 2} :=
          convex_halfSpace_le
            (IsLinearMap.mk (dotProduct_add _) (fun t v => dotProduct_smul t _ v)) _
        refine convexHull_min (fun v hv => ?_) hconv hy
        rcases hv with rfl | hvI
        . unfold dotProduct intVecToRat onesInt xStar
          simp only [Fin.sum_univ_two, Int.cast_one, one_mul]
          norm_num
        . have hd := hvI.2
          have hl1 : l1NormNat c = 2 := by decide
          rw [hl1] at hd
          have hdot_eq : dotProduct (intVecToRat onesInt) v = dotProduct (natVecToRat c) v := rfl
          change dotProduct (intVecToRat onesInt) v <= (3 : Rat) / 2
          rw [hdot_eq]
          linarith
      have hcut := hx.2 onesInt ((3 : Rat) / 2) hvalid
      have hfl : Int.floor ((3 : Rat) / 2) = 1 := Int.floor_eq_iff.mpr (by norm_num)
      rw [hfl] at hcut
      have hsum_le : x 0 + x 1 <= 1 := by
        unfold dotProduct intVecToRat onesInt at hcut
        simp only [Fin.sum_univ_two, Int.cast_one, one_mul] at hcut
        exact hcut
      let S00 : Finset (Fin 2) := EmptyCollection.emptyCollection
      let S10 : Finset (Fin 2) := Finset.univ.filter (fun i : Fin 2 => i = 0)
      let S01 : Finset (Fin 2) := Finset.univ.filter (fun i : Fin 2 => i = 1)
      have h00_mem : Membership.mem (knapsackIntHull c) (zeroOneVec S00) := by
        refine subset_convexHull Rat _ (And.intro (zeroOneVec_isZeroOne S00) ?_)
        rw [dotProduct_natVec_zeroOneVec]
        have hs0 : Finset.sum S00 c = 0 := by decide
        have hl1 : l1NormNat c = 2 := by decide
        rw [hs0, hl1]; norm_num
      have h10_mem : Membership.mem (knapsackIntHull c) (zeroOneVec S10) := by
        refine subset_convexHull Rat _ (And.intro (zeroOneVec_isZeroOne S10) ?_)
        rw [dotProduct_natVec_zeroOneVec]
        have hs1 : Finset.sum S10 c = 1 := by decide
        have hl1 : l1NormNat c = 2 := by decide
        rw [hs1, hl1]; norm_num
      have h01_mem : Membership.mem (knapsackIntHull c) (zeroOneVec S01) := by
        refine subset_convexHull Rat _ (And.intro (zeroOneVec_isZeroOne S01) ?_)
        rw [dotProduct_natVec_zeroOneVec]
        have hs1 : Finset.sum S01 c = 1 := by decide
        have hl1 : l1NormNat c = 2 := by decide
        rw [hs1, hl1]; norm_num
      by_cases hsum0 : x 0 + x 1 = 0
      . have hx_eq : x = zeroOneVec S00 := by
          ext i
          have hi : i.val = 0 \/ i.val = 1 := by omega
          rcases hi with h0 | h1
          . have hi0 : i = 0 := Fin.ext h0
            rw [hi0]; simp only [zeroOneVec, S00, Finset.notMem_empty, ite_false]; linarith
          . have hi1 : i = 1 := Fin.ext h1
            rw [hi1]; simp only [zeroOneVec, S00, Finset.notMem_empty, ite_false]; linarith
        rw [hx_eq]; exact h00_mem
      . let s : Rat := x 0 + x 1
        have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
        let t : Rat := x 1 / s
        have ht0 : 0 <= t := div_nonneg hx1_lo (le_of_lt hs_pos)
        have ht1 : t <= 1 := (div_le_one hs_pos).mpr (by unfold s; linarith)
        let w : Fin 2 -> Rat := scaleVec (1 - t) (zeroOneVec S10) + scaleVec t (zeroOneVec S01)
        have hw_mem : Membership.mem (knapsackIntHull c) w := by
          unfold w; rw [scaleVec_eq_smul, scaleVec_eq_smul]
          exact convex_convexHull Rat _ h10_mem h01_mem (by linarith) ht0 (by linarith)
        have hx_eq : x = scaleVec (1 - s) (zeroOneVec S00) + scaleVec s w := by
          ext i
          have hi : i.val = 0 \/ i.val = 1 := by omega
          rcases hi with h0 | h1
          . have hi0 : i = 0 := Fin.ext h0
            rw [hi0]
            have hnot0 : Not (Membership.mem S00 0) := Finset.notMem_empty 0
            have hin10 : Membership.mem S10 0 := by decide
            have hnot01 : Not (Membership.mem S01 0) := by decide
            simp only [Pi.add_apply, scaleVec, w, zeroOneVec, hnot0, hin10, hnot01,
              ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero]
            have hs_ne : Ne s 0 := ne_of_gt hs_pos
            unfold t
            have hx0_eq : x 0 = s * (1 - x 1 / s) := by unfold s; field_simp [hs_ne]; ring
            exact hx0_eq
          . have hi1 : i = 1 := Fin.ext h1
            rw [hi1]
            have hnot0 : Not (Membership.mem S00 1) := Finset.notMem_empty 1
            have hnot10 : Not (Membership.mem S10 1) := by decide
            have hin01 : Membership.mem S01 1 := by decide
            simp only [Pi.add_apply, scaleVec, w, zeroOneVec, hnot0, hnot10, hin01,
              ite_true, ite_false, mul_zero, mul_one, zero_add]
            have hs_ne : Ne s 0 := ne_of_gt hs_pos
            unfold t
            field_simp [hs_ne]
        rw [hx_eq, scaleVec_eq_smul, scaleVec_eq_smul]
        exact convex_convexHull Rat _ h00_mem hw_mem (by unfold s; linarith) (le_of_lt hs_pos)
          (by unfold s; linarith)
    . exact integerHull_subset_gcClosureIter (convex_convexHull Rat _) 1
  have hle1 : chvatalRank P <= 1 := Nat.sInf_le hclos_eq
  change chvatalRank P = 1
  exact le_antisymm hle1 hge1

end Witnesses

/-! ## Section 2: End-to-End Rothvoss-Sanita Quadratic Chvatal Certificate -/

section AtlasCert

/-- Complete verified certificate bundling Rothvoss-Sanita's Main Theorem 1 (`n >= 2^21` and
`n >= 1`), Theorem 9, repaired Lemma 5, repaired Lemma 8, Appendix A Lemma 10, Appendix B Lemma 11,
and all concrete paper-defect refutations and all-ones contrast witnesses. -/
structure RothvossS12QuadraticChvatalCert : Prop where
  -- Main Theorem 1 (`n >= 2^21`): explicit `c_i in [1, 2^(n / 16)]` with `(1/2) 1 in K_I(c)`,
  -- Theorem 9 bounds across `[1 / D, 1 / 1024]`, and `chvatalRank (P(c, 1/4)) >= n^2 / 2^26`.
  main_thm1 : forall n : Nat, 2 ^ 21 <= n ->
    exists c : Fin n -> Nat,
      (forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16)) /\
      Even (l1NormNat c) /\
      Membership.mem (knapsackIntHull c) (halfOnesVec n) /\
      (forall eps : Rat, (1 : Rat) / (hardD n : Rat) <= eps -> eps <= (1 : Rat) / 1024 ->
        ((hardM n : Rat) / 2 ^ 18) / eps < (minCriticalL1 c eps : Rat) /\
        (n : Rat) / (2 ^ 20 * eps) < (minCriticalL1 c eps : Rat)) /\
      n ^ 2 <= 2 ^ 26 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) /\
      (n : Rat) ^ 2 / (2 ^ 26 : Rat) <=
        (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat)
  -- Total positive-dimension form (`forall n >= 1`) with `chvatalRank >= n^2 / 2^42`.
  main_thm1_all_pos : forall n : Nat, 1 <= n ->
    exists c : Fin n -> Nat,
      (forall i : Fin n, 1 <= c i /\ c i <= 2 ^ (n / 16)) /\
      n ^ 2 <= 2 ^ 42 * chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) /\
      (n : Rat) ^ 2 / (2 ^ 42 : Rat) <=
        (chvatalRank (knapsackPolytope c ((1 : Rat) / 4)) : Rat)
  -- Theorem 9 for every critical vector over any hard base vector `a`.
  thm9_all_critical : forall {n : Nat}, 2 ^ 21 <= n -> forall {a : Fin (hardM n) -> Nat},
    IsHardBase n a -> forall {eps : Rat},
      (1 : Rat) / (hardD n : Rat) <= eps -> eps <= (1 : Rat) / 1024 ->
      forall {ctilde : Fin n -> Int},
        IsCritical (paddedWeights n (hardM n) (hardKb n) a) eps ctilde ->
        ((hardM n : Rat) / 2 ^ 18) / eps < (l1NormInt ctilde : Rat)
  -- Repaired Lemma 5 simultaneous Diophantine approximation corollary (`<= 32 * eps * ||c||_1`).
  lem5_diophantine : forall {n : Nat} {c ctilde : Fin n -> Nat},
    (forall i, 0 < c i) -> 100 * linfNormNat c <= l1NormNat c -> Even (l1NormNat c) ->
    forall {B1 B2 B3 : Finset (Fin n)},
      Disjoint B1 B2 -> Disjoint B1 B3 -> Disjoint B2 B3 ->
      IsIndexBasis c B1 (linfNormNat c) -> IsIndexBasis c B2 (linfNormNat c) ->
      IsIndexBasis c B3 (linfNormNat c) ->
      100 * Finset.sum B1 c <= l1NormNat c ->
      100 * Finset.sum B2 c <= l1NormNat c ->
      100 * Finset.sum B3 c <= l1NormNat c ->
      forall {eps : Rat}, 0 <= eps -> eps <= (1 : Rat) / 32 ->
        IsCritical c eps (fun i => (ctilde i : Int)) ->
        exists lam : Rat, 0 < lam /\
          l1NormRat (scaleVec lam (natVecToRat ctilde) - natVecToRat c) <=
            32 * eps * (l1NormNat c : Rat)
  -- Repaired Lemma 8 deterministic hard base vector existence (`n >= 2^21`).
  lem8_hard_base : forall n : Nat, 2 ^ 21 <= n ->
    exists a : Fin (hardM n) -> Nat, IsHardBase n a
  -- Appendix A Lemma 10 general upper bound `L_c(eps) <= n / eps`.
  lem10_upper_bound : forall {n : Nat} {c : Fin n -> Nat}, Ne c 0 ->
    forall {eps : Rat}, 0 < eps -> eps < (1 : Rat) / 2 ->
      (minCriticalL1 c eps : Rat) <= (n : Rat) / eps
  -- Appendix B Lemma 11 all-ones critical lower bound `n / 2 < ||ctilde||_1`.
  lem11_allOnes_lower : forall {n : Nat} {eps : Rat}, 0 <= eps -> eps < (1 : Rat) / 2 ->
    forall {ctilde : Fin n -> Int}, IsCritical (fun _ : Fin n => 1) eps ctilde ->
      (n : Rat) / 2 < (l1NormInt ctilde : Rat)
  -- Page-5 non-monotonicity refutation witness (`n = 3`).
  p5_nonmonotone :
    let c : Fin 3 -> Nat := fun _ => 1
    let eps : Rat := (1 : Rat) / 4
    let y : Fin 3 -> Rat := ![((3 : Rat) / 4), ((3 : Rat) / 4), 0]
    Membership.mem (knapsackPolytope c eps) (xStar eps) /\
    (forall i : Fin 3, 0 <= y i /\ y i <= xStar eps i) /\
    Not (Membership.mem (knapsackPolytope c eps) y)
  -- Page-6 mixed-sign slope refutation and repaired `2/3` lower bound (`n = 4`).
  p6_mixed_sign :
    let c : Fin 4 -> Nat := fun _ => 1
    let eps : Rat := (1 : Rat) / 4
    let ctilde : Fin 4 -> Int := ![5, 5, 5, -1]
    IsCritical c eps ctilde /\
    Ne (dotProduct (intVecToRat ctilde) (allOnesVec 4)) (l1NormInt ctilde : Rat) /\
    ((2 : Rat) / 3) * (l1NormNat (posPartNat ctilde) : Rat) <=
      dotProduct (intVecToRat ctilde) (allOnesVec 4)
  -- Published Lemma 8 `q = 0` refutation at `eps = 1/4` vs `eps <= 1/1024` separation.
  lem8_q0_refutation :
    (forall (D : Nat), 1 <= D -> forall (lam : Rat) (a_val : Nat),
      D <= a_val -> a_val <= 2 * D ->
      |lam * (0 : Rat) - (a_val : Rat)| <= 400 * ((1 : Rat) / 4) * (D : Rat)) /\
    (forall (D : Nat), 1 <= D -> forall (lam : Rat) (a_val : Nat) (eps : Rat),
      D <= a_val -> eps <= (1 : Rat) / 1024 ->
      400 * eps * (D : Rat) < |lam * (0 : Rat) - (a_val : Rat)|)
  -- Published `128` vs repaired `96 <= 100` Theorem 9 constant reconciliation.
  thm9_const_reconciliation :
    (100 : Rat) < 128 /\
    forall (n m D : Nat) (c : Fin n -> Nat) (eps eps_r : Rat),
      0 <= eps -> eps <= eps_r -> l1NormNat c <= 3 * m * D ->
      32 * eps * (l1NormNat c : Rat) <= 96 * eps_r * (m : Rat) * (D : Rat) /\
      96 * eps_r * (m : Rat) * (D : Rat) <= 100 * eps_r * (m : Rat) * (D : Rat)
  -- Concrete all-ones `n = 4` critical-vector contrast (`minCriticalL1 = 3`, uniform `<= 4`).
  allOnes_n4_contrast :
    let c : Fin 4 -> Nat := fun _ => 1
    let ctilde3 : Fin 4 -> Int := ![1, 1, 1, 0]
    IsCritical c ((1 : Rat) / 4) ctilde3 /\
    minCriticalL1 c ((1 : Rat) / 4) = 3 /\
    forall eps : Rat, 0 <= eps -> eps < (1 : Rat) / 2 -> minCriticalL1 c eps <= 4
  -- Concrete all-ones `n = 2` exact Chvatal rank-1 witness.
  allOnes_n2_rank1 :
    chvatalRank (knapsackPolytope (fun _ : Fin 2 => 1) ((1 : Rat) / 4)) = 1

/-- Verified canonical instance of `RothvossS12QuadraticChvatalCert`. -/
theorem rothvossS12_quadratic_chvatal_cert : RothvossS12QuadraticChvatalCert where
  main_thm1 := thm1_quadratic_chvatal_rank
  main_thm1_all_pos := thm1_all_pos_n_quadratic_rank
  thm9_all_critical := fun hn _ ha _ hlo hhi _ hcrit =>
    thm9_critical_lower_bound hn ha hlo hhi hcrit
  lem5_diophantine := fun hc hlinf heven _ _ _ h12 h13 h23 hB1 hB2 hB3 hBc1 hBc2 hBc3
    _ heps0 heps32 hcrit =>
    lem5_critical_diophantine_approx hc hlinf heven h12 h13 h23 hB1 hB2 hB3 hBc1 hBc2 hBc3
      heps0 heps32 hcrit
  lem8_hard_base := lem8_exists_hard_base
  lem10_upper_bound := fun hc _ heps0 heps2 => lem10_critical_upper_bound hc heps0 heps2
  lem11_allOnes_lower := fun heps0 heps2 _ hcrit => lem11_allOnes_lower_bound heps0 heps2 hcrit
  p5_nonmonotone := p5_nonmonotone_witness
  p6_mixed_sign := p6_mixed_sign_slope_witness
  lem8_q0_refutation := lem8_q0_published_bound_refutation
  thm9_const_reconciliation := thm9_published_128_vs_repaired_96
  allOnes_n4_contrast := allOnes_n4_eps_quarter_witness
  allOnes_n2_rank1 := allOnes_n2_eps_quarter_rank1

end AtlasCert

end PNP.RothvossS12
