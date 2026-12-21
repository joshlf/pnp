/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KranjcLMS15TernarySquareFreeCore
import PNP.KranjcLMS15KThueConstructionCore

/-!
# Cyclic 2-Thue Sequences, Lemma 7, Table 1, and Repaired Theorem 13 (Kranjc et al. 2015)

This module formalizes Section 3 (cyclic `k`-Thue sequences, Lemma 7, Table 1, and Theorem 13) of:
- Jaka Kranjc, Borut Luzar, Martina Mockovciakova, and Roman Sotak,
  *"On a generalization of Thue sequences"*,
  *The Electronic Journal of Combinatorics*, Vol. 22(2) (2015), Paper P2.33,
  `doi:10.37236/4817`.

## Main Components

1. **Cyclic `k`-Thue Definitions and Computable Checkers (Section 1):**
   - `rotateFin`, `HasCyclicJRepetition`, `IsCyclicKThueFin`, symmetry preservation under cyclic
     rotations, injective symbol maps, and reversal, plus the exact length criteria
     `cyclic_step1_inj_iff` and `cyclic_step2_inj_iff`.
   - Equivalence of cyclic `1`-Thue with conjugate Thue-ness (`isCyclicKThueFin_one_iff_conjugates`),
     the general `(2k + 1)`-symbol lower bound for cyclic `k`-Thue sequences of length `2k + 1`
     (`cyclicKThue_twoKPlusOne_min_symbols`), and sound/complete Boolean checkers
     `isCyclic2ThueBool` and `isCyclic2ThueListBool`.
2. **Lemma 7: Exceptional Lengths `5, 7, 11` (Section 2):**
   - `lemma7_len5_no_four`, `lemma7_len7_no_four`, `lemma7_len11_no_four`: no `4`-symbol cyclic
     `2`-Thue word exists for lengths `5`, `7`, or `11`, together with explicit `5`-symbol
     witnesses (`abcde`, `abcabde`, `abcabdcbace`).
3. **Table 1 Explicit Words (Section 3):**
   - Machine-checked `4`-symbol cyclic `2`-Thue words for all `11` exceptional small lengths
     `{4, 6, 8, 9, 10, 13, 14, 15, 17, 18, 19}`.
4. **Repaired Theorem 13, Full Coverage, and Negative Controls NC3-NC4 (Section 4):**
   - Drops the unproved assumption `xi_5 xi_6 xi_7 xi_8 = bacd` and replaces the defective
     paper block `A_15 = cbadbcadcabcdba` with the certified replacement `A_15' = cbadcabcadbcdba`.
   - Certifies all `16` words for `t = 1` (`l = 12`) and all `64` parity- and alternation-aware
     boundary windows for `t >= 2` (`l >= 20`), establishing `theorem13_cyclic2Thue` for every
     `l >= 4` with `l != 5, 7, 11`.
   - **NC3 (`nc3_orig_A15_fails_BADCDAB`):** concrete `t = 3` length-`43` counterexample showing
     the original `A_15` fails cyclic `2`-Thue (`(c d a c b)^2` in a cyclic `2`-subsequence).
   - **NC4 (`nc4_line436_A13_bc_followed_by_a`):** concrete refutation of the paper's claim on
     page 10 that `bc` in `A_13` is immediately followed by a different symbol from `bc` at
     indices `(2, 4)` when `B_1 = bacd` (both are followed by `a`, diverging one step later at
     `b` vs. `d`).
-/

set_option autoImplicit false

namespace PNP.KranjcLMS15CyclicTwoThueTheorem

open PNP.KranjcLMS15TernarySquareFreeCore
open PNP.KranjcLMS15KThueConstructionCore

/-! ## Section 1: Cyclic k-Thue Definitions, Symmetry Lemmas, and Checkers -/

/-- Cyclic rotation (conjugate) of a finite sequence `w : Fin n -> alpha` starting at offset `i`. -/
def rotateFin {alpha : Type} {n : Nat} (i : Nat) (w : Fin n -> alpha) : Fin n -> alpha :=
  fun p => w (Fin.mk ((i + p.val) % n) (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)))

/-- A finite sequence `w : Fin n -> alpha` has a repetition in some cyclic `j`-subsequence:
a repetition of positive block length `t` along `(i + m * j) % n` (`0 <= m < 2 * t`) visiting
pairwise distinct positions in `Fin n`. -/
def HasCyclicJRepetition {alpha : Type} {n : Nat} (j : Nat) (w : Fin n -> alpha) : Prop :=
  Exists fun (hn : 0 < n) =>
    Exists fun i => Exists fun t =>
      0 < t /\
      (forall a b, a < 2 * t -> b < 2 * t -> (i + a * j) % n = (i + b * j) % n -> a = b) /\
      (forall m, m < t ->
        w (Fin.mk ((i + m * j) % n) (Nat.mod_lt _ hn)) =
        w (Fin.mk ((i + (t + m) * j) % n) (Nat.mod_lt _ hn)))

/-- A finite sequence `w : Fin n -> alpha` is cyclic `k`-Thue if every cyclic `j`-subsequence
(`1 <= j <= k`) is nonrepetitive. -/
def IsCyclicKThueFin {alpha : Type} {n : Nat} (k : Nat) (w : Fin n -> alpha) : Prop :=
  forall j, 1 <= j -> j <= k -> Not (HasCyclicJRepetition j w)

/-- Modular shift cancellation: `(i + x) % n = (i + y) % n <-> x % n = y % n`. -/
theorem mod_add_left_cancel_iff {n : Nat} (hn : 0 < n) (i x y : Nat) :
    (i + x) % n = (i + y) % n <-> x % n = y % n := by
  constructor
  . intro h
    have hx := Nat.mod_lt x hn; have hy := Nat.mod_lt y hn; have hi := Nat.mod_lt i hn
    have h1 : (i % n + x % n) % n = (i % n + y % n) % n := by
      rw [<- Nat.add_mod, <- Nat.add_mod]; exact h
    by_cases hlt1 : i % n + x % n < n <;> by_cases hlt2 : i % n + y % n < n
    . rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
    . rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt2),
          Nat.mod_eq_of_lt (a := i % n + y % n - n) (by omega)] at h1; omega
    . rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt1),
          Nat.mod_eq_of_lt (a := i % n + x % n - n) (by omega),
          Nat.mod_eq_of_lt hlt2] at h1; omega
    . rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt1),
          Nat.mod_eq_of_lt (a := i % n + x % n - n) (by omega),
          Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt2),
          Nat.mod_eq_of_lt (a := i % n + y % n - n) (by omega)] at h1; omega
  . intro h; rw [Nat.add_mod i x, Nat.add_mod i y, h]

/-- Exact length criterion for distinct cyclic step-`1` positions: `L <= n`. -/
theorem cyclic_step1_inj_iff {n L : Nat} (hn : 0 < n) (i : Nat) :
    (forall a b, a < L -> b < L -> (i + a * 1) % n = (i + b * 1) % n -> a = b) <-> L <= n := by
  constructor
  . intro hinj; cases Nat.lt_or_ge n L with
    | inr hle => exact hle
    | inl hlt =>
      have := hinj 0 n (by omega) hlt (by rw [mod_add_left_cancel_iff hn]; simp); omega
  . intro hle a b ha hb hmod
    rw [mod_add_left_cancel_iff hn, Nat.mul_one, Nat.mul_one,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod

/-- Exact length criterion for distinct cyclic step-`2` positions: `L <= n / 2` for even `n`, and
`L <= n` for odd `n`. -/
theorem cyclic_step2_inj_iff {n L : Nat} (hn : 0 < n) (i : Nat) :
    (forall a b, a < L -> b < L -> (i + a * 2) % n = (i + b * 2) % n -> a = b) <->
      (if n % 2 = 0 then L <= n / 2 else L <= n) := by
  by_cases hev : n % 2 = 0
  . simp only [hev, ite_true]; constructor
    . intro hinj; cases Nat.lt_or_ge (n / 2) L with
      | inr hle => exact hle
      | inl hlt =>
        have := hinj 0 (n / 2) (by omega) hlt
          (by rw [mod_add_left_cancel_iff hn, show n / 2 * 2 = n by omega]; simp); omega
    . intro hle a b ha hb hmod
      rw [mod_add_left_cancel_iff hn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  . simp only [hev, ite_false]; have hodd : n % 2 = 1 := (by omega); constructor
    . intro hinj; cases Nat.lt_or_ge n L with
      | inr hle => exact hle
      | inl hlt =>
        have := hinj 0 n (by omega) hlt (by rw [mod_add_left_cancel_iff hn]; simp); omega
    . intro hle a b ha hb hmod; rw [mod_add_left_cancel_iff hn] at hmod
      cases Nat.lt_or_ge (a * 2) n with
      | inl ha_lt => cases Nat.lt_or_ge (b * 2) n with
        | inl hb_lt => rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod; omega
        | inr hb_ge =>
          rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_sub_mod hb_ge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      | inr ha_ge => cases Nat.lt_or_ge (b * 2) n with
        | inl hb_lt =>
          rw [Nat.mod_eq_sub_mod ha_ge, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb_lt] at hmod; omega
        | inr hb_ge =>
          rw [Nat.mod_eq_sub_mod ha_ge, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod hb_ge, Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- A finite sequence is cyclic `1`-Thue if and only if every conjugate `rotateFin i w` is Thue. -/
theorem isCyclicKThueFin_one_iff_conjugates {alpha : Type} {n : Nat} (w : Fin n -> alpha) :
    IsCyclicKThueFin 1 w <-> forall i, IsThueFin (rotateFin i w) := by
  constructor
  . intro h i hrep; apply h 1 (Nat.le_refl 1) (Nat.le_refl 1)
    cases hrep with | intro s hs => cases hs with | intro t ht =>
      have hn : 0 < n := (by omega)
      refine Exists.intro hn (Exists.intro (i + s) (Exists.intro t
        (And.intro ht.1 (And.intro ((cyclic_step1_inj_iff hn (i + s)).mpr (by omega)) ?_))))
      intro m hm; have hEq := ht.2.2 m hm (by omega) (by omega); simp only [rotateFin] at hEq
      rw [show Fin.mk ((i + s + m * 1) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((i + (s + m)) % n) (Nat.mod_lt _ hn) from Fin.ext (congrArg (fun x => x % n) (by omega)),
          show Fin.mk ((i + s + (t + m) * 1) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((i + (s + t + m)) % n) (Nat.mod_lt _ hn) from Fin.ext (congrArg (fun x => x % n) (by omega))]
      exact hEq
  . intro h j hj1 hjk hrep; have hj : j = 1 := (by omega); subst hj
    cases hrep with | intro hn h1 => cases h1 with | intro i h2 => cases h2 with | intro t ht =>
      have h2t : 2 * t <= n := (cyclic_step1_inj_iff hn i).mp ht.2.1; apply h i
      refine Exists.intro 0 (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
      intro m hm _ _; simp only [rotateFin]
      rw [show Fin.mk ((i + (0 + m)) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((i + m * 1) % n) (Nat.mod_lt _ hn) from Fin.ext (congrArg (fun x => x % n) (by omega)),
          show Fin.mk ((i + (0 + t + m)) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((i + (t + m) * 1) % n) (Nat.mod_lt _ hn) from Fin.ext (congrArg (fun x => x % n) (by omega))]
      exact ht.2.2 m hm

/-- Cyclic `k`-Thue-ness is invariant under cyclic rotation. -/
theorem isCyclicKThueFin_rotate {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (d : Nat) (hw : IsCyclicKThueFin k w) : IsCyclicKThueFin k (rotateFin d w) := by
  intro j hj1 hjk hrep; apply hw j hj1 hjk
  cases hrep with | intro hn h1 => cases h1 with | intro i h2 => cases h2 with | intro t ht =>
    refine Exists.intro hn (Exists.intro (d + i) (Exists.intro t (And.intro ht.1 (And.intro ?_ ?_))))
    . intro a b ha hb hmod
      exact ht.2.1 a b ha hb ((mod_add_left_cancel_iff hn d _ _).mp (by simpa [Nat.add_assoc] using hmod))
    . intro m hm; have hEq := ht.2.2 m hm; simp only [rotateFin] at hEq
      have hf : forall x, (d + i + x) % n = (d + (i + x) % n) % n := fun x => by
        rw [Nat.add_assoc, Nat.add_mod d (i + x), Nat.add_mod d ((i + x) % n), Nat.mod_mod]
      rw [show Fin.mk ((d + i + m * j) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((d + (i + m * j) % n) % n) (Nat.mod_lt _ hn) from Fin.ext (hf (m * j)),
          show Fin.mk ((d + i + (t + m) * j) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((d + (i + (t + m) * j) % n) % n) (Nat.mod_lt _ hn) from Fin.ext (hf ((t + m) * j))]
      exact hEq

/-- Applying an injective symbol map preserves cyclic `k`-Thue-ness. -/
theorem isCyclicKThueFin_comp_inj {alpha beta : Type} {n k : Nat} {w : Fin n -> alpha}
    {f : alpha -> beta} (hinj : forall x y, f x = f y -> x = y)
    (hw : IsCyclicKThueFin k w) : IsCyclicKThueFin k (fun p => f (w p)) := by
  intro j hj1 hjk hrep; apply hw j hj1 hjk
  cases hrep with | intro hn h1 => cases h1 with | intro i h2 => cases h2 with | intro t ht =>
    exact Exists.intro hn (Exists.intro i (Exists.intro t
      (And.intro ht.1 (And.intro ht.2.1 fun m hm => hinj _ _ (ht.2.2 m hm)))))

/-- Reversing a finite sequence preserves cyclic `k`-Thue-ness. -/
theorem isCyclicKThueFin_reverse {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hw : IsCyclicKThueFin k w) : IsCyclicKThueFin k (reverseFin w) := by
  intro j hj1 hjk hrep; apply hw j hj1 hjk
  cases hrep with | intro hn h1 => cases h1 with | intro i h2 => cases h2 with | intro t ht =>
    let r0 := (i + (2 * t - 1) * j) % n; let i' := n - 1 - r0; have hr0_lt : r0 < n := Nat.mod_lt _ hn
    have hstep_rev : forall p, p <= 2 * t - 1 ->
        (i' + p * j) % n = n - 1 - (i + (2 * t - 1 - p) * j) % n := by
      intro p hp
      have hsum_mod : ((i' + p * j) + (i + (2 * t - 1 - p) * j)) % n = (n - 1) % n := by
        have hmul : p * j + (2 * t - 1 - p) * j = (2 * t - 1) * j := by rw [<- Nat.add_mul]; congr 1; omega
        rw [show (i' + p * j) + (i + (2 * t - 1 - p) * j) = (n - 1 - r0) + (i + (2 * t - 1) * j) by omega,
            Nat.add_mod, show (i + (2 * t - 1) * j) % n = r0 from rfl,
            Nat.mod_eq_of_lt (by omega : n - 1 - r0 < n), show n - 1 - r0 + r0 = n - 1 by omega]
      have hlt1 := Nat.mod_lt (i' + p * j) hn; have hlt2 := Nat.mod_lt (i + (2 * t - 1 - p) * j) hn
      have hsum_lt : ((i' + p * j) % n + (i + (2 * t - 1 - p) * j) % n) % n = n - 1 := by
        rw [<- Nat.add_mod, hsum_mod, Nat.mod_eq_of_lt (by omega)]
      by_cases hlt_s : (i' + p * j) % n + (i + (2 * t - 1 - p) * j) % n < n
      . rw [Nat.mod_eq_of_lt hlt_s] at hsum_lt; omega
      . rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_lt; omega
    refine Exists.intro hn (Exists.intro i' (Exists.intro t (And.intro ht.1 (And.intro ?_ ?_))))
    . intro a b ha hb hmod; rw [hstep_rev a (by omega), hstep_rev b (by omega)] at hmod
      have := Nat.mod_lt (i + (2 * t - 1 - a) * j) hn; have := Nat.mod_lt (i + (2 * t - 1 - b) * j) hn
      have := ht.2.1 (2 * t - 1 - a) (2 * t - 1 - b) (by omega) (by omega) (by omega); omega
    . intro m hm; have hEq := ht.2.2 (t - 1 - m) (by omega); simp only [reverseFin] at hEq
      have h1 := hstep_rev m (by omega); have h2 := hstep_rev (t + m) (by omega)
      rw [show 2 * t - 1 - m = t + (t - 1 - m) by omega] at h1
      rw [show 2 * t - 1 - (t + m) = t - 1 - m by omega] at h2
      rw [show Fin.mk ((i' + m * j) % n) (Nat.mod_lt _ hn) =
          Fin.mk (n - 1 - (i + (t + (t - 1 - m)) * j) % n) (by omega) from Fin.ext h1,
          show Fin.mk ((i' + (t + m) * j) % n) (Nat.mod_lt _ hn) =
          Fin.mk (n - 1 - (i + (t - 1 - m) * j) % n) (by omega) from Fin.ext h2]
      exact hEq.symm

/-- Every cyclic `k`-Thue sequence is also linear `k`-Thue. -/
theorem isCyclicKThueFin_implies_linear {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hw : IsCyclicKThueFin k w) : IsKThueFin k w := by
  intro j hj1 hjk hrep; apply hw j hj1 hjk
  cases hrep with | intro i hi => cases hi with | intro t ht =>
    have hn : 0 < n := (by omega)
    refine Exists.intro hn (Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro ?_ ?_))))
    . intro a b ha hb hmod
      have ha_lt : i + a * j < n := by have := Nat.mul_le_mul_right j (show a <= 2 * t - 1 by omega); omega
      have hb_lt : i + b * j < n := by have := Nat.mul_le_mul_right j (show b <= 2 * t - 1 by omega); omega
      rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      exact Nat.eq_of_mul_eq_mul_right (by omega) (by omega : a * j = b * j)
    . intro m hm
      have hm1 : i + m * j < n := by have := Nat.mul_le_mul_right j (show m <= 2 * t - 1 by omega); omega
      have hm2 : i + (t + m) * j < n := by
        have := Nat.mul_le_mul_right j (show t + m <= 2 * t - 1 by omega); omega
      rw [show Fin.mk ((i + m * j) % n) (Nat.mod_lt _ hn) = Fin.mk (i + m * j) hm1 from
          Fin.ext (Nat.mod_eq_of_lt hm1),
          show Fin.mk ((i + (t + m) * j) % n) (Nat.mod_lt _ hn) = Fin.mk (i + (t + m) * j) hm2 from
          Fin.ext (Nat.mod_eq_of_lt hm2)]
      exact ht.2.2 m hm hm1 hm2

/-- In any cyclic `k`-Thue word of length `n`, positions at cyclic distance `1 <= d <= k` (with
`d < n`) carry distinct symbols. -/
theorem cyclicKThue_distinct_step {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hw : IsCyclicKThueFin k w) (hn : 0 < n) (i : Nat) {d : Nat}
    (hd1 : 1 <= d) (hdk : d <= k) (hdn : d < n) :
    Not (w (Fin.mk (i % n) (Nat.mod_lt _ hn)) = w (Fin.mk ((i + d) % n) (Nat.mod_lt _ hn))) := by
  intro heq; apply hw d hd1 hdk
  refine Exists.intro hn (Exists.intro i (Exists.intro 1 (And.intro (by omega) (And.intro ?_ ?_))))
  . intro a b ha hb hmod; rw [mod_add_left_cancel_iff hn] at hmod
    have ha_c : a = 0 \/ a = 1 := (by omega); have hb_c : b = 0 \/ b = 1 := (by omega)
    rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl
    all_goals first | rfl | (simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_mod, Nat.mod_eq_of_lt hdn] at hmod; omega)
  . intro m hm; have hm0 : m = 0 := (by omega); subst hm0; simpa using heq

/-- General Section 5 (and Lemma 7 `l = 5`) lower bound: any cyclic `k`-Thue sequence of length
`2 * k + 1` requires at least `2 * k + 1` symbols. -/
theorem cyclicKThue_twoKPlusOne_min_symbols {k m : Nat}
    (w : Fin (2 * k + 1) -> Fin m) (hw : IsCyclicKThueFin k w) : 2 * k + 1 <= m := by
  cases Nat.lt_or_ge m (2 * k + 1) with
  | inr hge => exact hge
  | inl hlt =>
    exfalso; apply fin_no_inj_of_lt hlt w
    have hlt_ne : forall p q : Fin (2 * k + 1), p.val < q.val -> Not (w p = w q) := by
      intro p q hlt_pq hpq
      cases Nat.lt_or_ge (q.val - p.val) (k + 1) with
      | inl hle_k =>
        have hne := cyclicKThue_distinct_step hw (by omega) p.val (d := q.val - p.val) (by omega) (by omega) (by omega)
        rw [show Fin.mk (p.val % (2 * k + 1)) (Nat.mod_lt _ (by omega)) = p from Fin.ext (Nat.mod_eq_of_lt p.isLt),
            show Fin.mk ((p.val + (q.val - p.val)) % (2 * k + 1)) (Nat.mod_lt _ (by omega)) = q from
              Fin.ext (by dsimp only; rw [show p.val + (q.val - p.val) = q.val by omega, Nat.mod_eq_of_lt q.isLt])]
          at hne; exact hne hpq
      | inr hge_k =>
        have hne := cyclicKThue_distinct_step hw (by omega) q.val
          (d := 2 * k + 1 - (q.val - p.val)) (by omega) (by omega) (by omega)
        rw [show Fin.mk (q.val % (2 * k + 1)) (Nat.mod_lt _ (by omega)) = q from Fin.ext (Nat.mod_eq_of_lt q.isLt),
            show Fin.mk ((q.val + (2 * k + 1 - (q.val - p.val))) % (2 * k + 1)) (Nat.mod_lt _ (by omega)) = p from
              Fin.ext (by dsimp only; rw [show q.val + (2 * k + 1 - (q.val - p.val)) = p.val + (2 * k + 1) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt])] at hne; exact hne hpq.symm
    intro p q hpq; cases Nat.lt_or_ge p.val q.val with
    | inl h => exact False.elim (hlt_ne p q h hpq)
    | inr h => cases Nat.lt_or_eq_of_le h with
      | inl h' => exact False.elim (hlt_ne q p h' hpq.symm)
      | inr heq => exact Fin.ext heq.symm

/-- Unified computable Boolean checker for cyclic `j`-subsequence repetition freedom up to
maximum distinct length `maxL`. -/
def isCyclicJThueBool {alpha : Type} [DecidableEq alpha] {n : Nat}
    (j maxL : Nat) (w : Fin n -> alpha) : Bool :=
  if hn : 0 < n then
    (List.range n).all fun i =>
      (List.range (maxL / 2 + 1)).all fun t =>
        if 0 < t then if 2 * t <= maxL then
          !(List.range t).all (fun m =>
            decide (w (Fin.mk ((i + m * j) % n) (Nat.mod_lt _ hn)) =
                    w (Fin.mk ((i + (t + m) * j) % n) (Nat.mod_lt _ hn))))
        else true else true
  else true

/-- Soundness and completeness of `isCyclicJThueBool` whenever `maxL` characterizes distinctness
of cyclic step-`j` positions. -/
theorem isCyclicJThueBool_eq_true_iff {alpha : Type} [DecidableEq alpha] {n : Nat}
    {j maxL : Nat}
    (hchar : 0 < n -> forall i L : Nat,
      (forall a b, a < L -> b < L -> (i + a * j) % n = (i + b * j) % n -> a = b) <-> L <= maxL)
    (w : Fin n -> alpha) :
    isCyclicJThueBool j maxL w = true <-> Not (HasCyclicJRepetition j w) := by
  constructor
  . intro h hrep
    cases hrep with | intro hn h1 => cases h1 with | intro i h2 => cases h2 with | intro t ht =>
      have h2t : 2 * t <= maxL := (hchar hn i (2 * t)).mp ht.2.1
      simp only [isCyclicJThueBool, hn, dite_true] at h
      have hti := (List.all_eq_true.mp ((List.all_eq_true.mp h) (i % n) (List.mem_range.mpr (Nat.mod_lt i hn))))
        t (List.mem_range.mpr (by omega))
      have htpos : 0 < t := ht.1; simp only [htpos, h2t, ite_true, Bool.not_eq_true'] at hti
      have hall : (List.range t).all (fun m =>
          decide (w (Fin.mk ((i % n + m * j) % n) (Nat.mod_lt _ hn)) =
                  w (Fin.mk ((i % n + (t + m) * j) % n) (Nat.mod_lt _ hn)))) = true := by
        rw [List.all_eq_true]; intro m hm
        have hf : forall x, (i % n + x) % n = (i + x) % n := fun x => by
          rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        rw [show Fin.mk ((i % n + m * j) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((i + m * j) % n) (Nat.mod_lt _ hn) from Fin.ext (hf (m * j)),
            show Fin.mk ((i % n + (t + m) * j) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((i + (t + m) * j) % n) (Nat.mod_lt _ hn) from Fin.ext (hf ((t + m) * j))]
        exact decide_eq_true (ht.2.2 m (List.mem_range.mp hm))
      rw [hall] at hti; cases hti
  . intro h; by_cases hn : 0 < n
    . simp only [isCyclicJThueBool, hn, dite_true, List.all_eq_true]; intro i _ t _
      by_cases htpos : 0 < t
      . by_cases h2t : 2 * t <= maxL
        . simp only [htpos, h2t, ite_true, Bool.not_eq_true']
          cases hall : (List.range t).all (fun m =>
              decide (w (Fin.mk ((i + m * j) % n) (Nat.mod_lt _ hn)) =
                      w (Fin.mk ((i + (t + m) * j) % n) (Nat.mod_lt _ hn)))) with
          | false => rfl
          | true =>
            exfalso; apply h
            exact Exists.intro hn (Exists.intro i (Exists.intro t (And.intro htpos
              (And.intro ((hchar hn i (2 * t)).mpr h2t)
                fun m hm => of_decide_eq_true ((List.all_eq_true.mp hall) m (List.mem_range.mpr hm))))))
        . simp only [htpos, h2t, ite_true, ite_false]
      . simp only [htpos, ite_false]
    . simp only [isCyclicJThueBool, hn, dite_false]

/-- Computable Boolean checker for finite cyclic `2`-Thue-ness. -/
def isCyclic2ThueBool {alpha : Type} [DecidableEq alpha] {n : Nat} (w : Fin n -> alpha) : Bool :=
  isCyclicJThueBool 1 n w && isCyclicJThueBool 2 (if n % 2 = 0 then n / 2 else n) w

/-- Soundness and completeness of `isCyclic2ThueBool`. -/
theorem isCyclic2ThueBool_eq_true_iff {alpha : Type} [DecidableEq alpha] {n : Nat}
    (w : Fin n -> alpha) : isCyclic2ThueBool w = true <-> IsCyclicKThueFin 2 w := by
  have h1 := isCyclicJThueBool_eq_true_iff (j := 1) (maxL := n) (fun hn i _ => cyclic_step1_inj_iff hn i) w
  have h2 := isCyclicJThueBool_eq_true_iff (j := 2) (maxL := if n % 2 = 0 then n / 2 else n)
    (fun hn i L => by by_cases hev : n % 2 = 0 <;> simpa [hev] using cyclic_step2_inj_iff (L := L) hn i) w
  simp only [isCyclic2ThueBool, Bool.and_eq_true, h1, h2]; constructor
  . intro h j hj1 hj2; have hc : j = 1 \/ j = 2 := (by omega)
    rcases hc with rfl | rfl; exact h.1; exact h.2
  . intro h; exact And.intro (h 1 (by omega) (by omega)) (h 2 (by omega) (by omega))

/-- Proof-free list-based cyclic `j`-subsequence checker (fast under kernel `decide`). -/
def isCyclicJThueListBool {alpha : Type} [DecidableEq alpha] (dflt : alpha)
    (j maxL : Nat) (xs : List alpha) : Bool :=
  let n := xs.length
  if n = 0 then true else
    (List.range n).all fun i => (List.range (maxL / 2 + 1)).all fun t =>
      if 0 < t && 2 * t <= maxL then
        !(List.range t).all (fun m =>
          decide (xs.getD ((i + m * j) % n) dflt = xs.getD ((i + (t + m) * j) % n) dflt))
      else true

/-- Proof-free list-based cyclic `2`-Thue checker (fast under kernel `decide`). -/
def isCyclic2ThueListBool {alpha : Type} [DecidableEq alpha] (dflt : alpha) (xs : List alpha) : Bool :=
  let n := xs.length
  isCyclicJThueListBool dflt 1 n xs &&
  isCyclicJThueListBool dflt 2 (if n % 2 = 0 then n / 2 else n) xs

/-- On valid indices, `listToFin xs` agrees with `List.getD`. -/
theorem listToFin_eq_getD {alpha : Type} (xs : List alpha) (dflt : alpha) (i : Nat) (hi : i < xs.length) :
    listToFin xs (Fin.mk i hi) = xs.getD i dflt := by
  simp [listToFin, List.getD_eq_getElem?_getD, hi]

/-- Equivalence between `isCyclicJThueListBool` and `isCyclicJThueBool (listToFin xs)`. -/
theorem isCyclicJThueListBool_eq {alpha : Type} [DecidableEq alpha] (dflt : alpha)
    (j maxL : Nat) (xs : List alpha) :
    isCyclicJThueListBool dflt j maxL xs = isCyclicJThueBool j maxL (listToFin xs) := by
  by_cases hn0 : xs.length = 0
  . simp [isCyclicJThueListBool, isCyclicJThueBool, hn0]
  . have hn : 0 < xs.length := (by omega)
    simp only [isCyclicJThueListBool, isCyclicJThueBool, hn0, hn, ite_false, dite_true]
    congr 1; funext i; congr 1; funext t; by_cases ht : 0 < t
    . by_cases h2 : 2 * t <= maxL
      . simp only [ht, h2, decide_true, Bool.and_self, ite_true]
        congr 1; congr 1; funext m; rw [listToFin_eq_getD xs dflt, listToFin_eq_getD xs dflt]
      . simp only [ht, h2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
    . simp only [ht, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- Soundness and completeness of `isCyclic2ThueListBool`. -/
theorem isCyclic2ThueListBool_eq_iff {alpha : Type} [DecidableEq alpha] (dflt : alpha) (xs : List alpha) :
    isCyclic2ThueListBool dflt xs = true <-> IsCyclicKThueFin 2 (listToFin xs) := by
  rw [<- isCyclic2ThueBool_eq_true_iff]
  simp only [isCyclic2ThueListBool, isCyclic2ThueBool, isCyclicJThueListBool_eq]

/-! ## Section 2: Lemma 7 (Lengths 5, 7, and 11 Require at Least 5 Symbols) -/

/-- Bijection on `Fin 4` sending any three pairwise distinct elements `(x0, x1, x2)` to `(0, 1, 2)`
and the remaining fourth element to `3`. -/
def permFin4 (x0 x1 x2 : Fin 4) (y : Fin 4) : Fin 4 :=
  if y = x0 then Fin.mk 0 (by omega)
  else if y = x1 then Fin.mk 1 (by omega)
  else if y = x2 then Fin.mk 2 (by omega)
  else Fin.mk 3 (by omega)

/-- `permFin4 x0 x1 x2` is injective whenever `x0, x1, x2` are pairwise distinct. -/
theorem permFin4_inj (x0 x1 x2 : Fin 4)
    (h01 : Not (x0 = x1)) (h02 : Not (x0 = x2)) (h12 : Not (x1 = x2)) :
    forall u v : Fin 4, permFin4 x0 x1 x2 u = permFin4 x0 x1 x2 v -> u = v := by
  have hall :
      forall a b c u v : Fin 4,
        Not (a = b) -> Not (a = c) -> Not (b = c) ->
        permFin4 a b c u = permFin4 a b c v -> u = v := by
    decide
  intro u v
  exact hall x0 x1 x2 u v h01 h02 h12

/-- Drop an unused symbol `c : Fin 4`, mapping `Fin 4 \ {c}` injectively into `Fin 3`. -/
def dropFin4 (c : Fin 4) (x : Fin 4) : Fin 3 :=
  if h : x.val < c.val then Fin.mk x.val (by have := c.isLt; omega)
  else Fin.mk (x.val - 1) (by have := x.isLt; omega)

/-- `dropFin4 c` is injective on symbols distinct from `c`. -/
theorem dropFin4_inj {c x y : Fin 4} (hx : Not (x = c)) (hy : Not (y = c))
    (heq : dropFin4 c x = dropFin4 c y) : x = y := by
  have hval := Fin.val_eq_of_eq heq
  have hxne : Not (x.val = c.val) := fun h => hx (Fin.ext h)
  have hyne : Not (y.val = c.val) := fun h => hy (Fin.ext h)
  by_cases h1 : x.val < c.val <;> by_cases h2 : y.val < c.val
  . simp only [dropFin4, h1, h2, dite_true] at hval; exact Fin.ext hval
  . simp only [dropFin4, h1, h2, dite_true, dite_false] at hval; omega
  . simp only [dropFin4, h1, h2, dite_true, dite_false] at hval; omega
  . simp only [dropFin4, h1, h2, dite_false] at hval; exact Fin.ext (by omega)

/-- Exhaustive `4^4 = 256`-case check that no length-`7` word `[0, 1, 2, x3..x6]` on `{0, 1, 2, 3}`
is cyclic `2`-Thue. -/
theorem lemma7_len7_cases_false :
    (List.range 4).all (fun a3 =>
      (List.range 4).all (fun a4 =>
        (List.range 4).all (fun a5 =>
          (List.range 4).all (fun a6 =>
            !(isCyclic2ThueListBool 0 [0, 1, 2, a3, a4, a5, a6]))))) = true := by
  decide

/-- Exhaustive `3^4 = 81`-case check that no normalized length-`11` word
`[3, 0, 1, 2, 0, 1, 3, x7..x10]` with `x7..x10 in {0, 1, 2}` is cyclic `2`-Thue. -/
theorem lemma7_len11_cases_false :
    (List.range 3).all (fun a7 =>
      (List.range 3).all (fun a8 =>
        (List.range 3).all (fun a9 =>
          (List.range 3).all (fun a10 =>
            !(isCyclic2ThueListBool 0 [3, 0, 1, 2, 0, 1, 3, a7, a8, a9, a10]))))) = true := by
  decide

/-- **Lemma 7 (`l = 5`)**: no `4`-symbol cyclic `2`-Thue sequence of length `5` exists. -/
theorem lemma7_len5_no_four (w : Fin 5 -> Fin 4) : Not (IsCyclicKThueFin 2 w) := by
  intro hw
  have hge := cyclicKThue_twoKPlusOne_min_symbols (k := 2) (m := 4) w hw
  omega

/-- **Lemma 7 (`l = 7`)**: no `4`-symbol cyclic `2`-Thue sequence of length `7` exists. -/
theorem lemma7_len7_no_four (w : Fin 7 -> Fin 4) : Not (IsCyclicKThueFin 2 w) := by
  intro hw
  let x0 := w (Fin.mk 0 (by omega)); let x1 := w (Fin.mk 1 (by omega)); let x2 := w (Fin.mk 2 (by omega))
  have hlin := isCyclicKThueFin_implies_linear hw
  have h01 : Not (x0 = x1) := kThue_distinct_within_k hlin (by decide) (by decide)
  have h02 : Not (x0 = x2) := kThue_distinct_within_k hlin (by decide) (by decide)
  have h12 : Not (x1 = x2) := kThue_distinct_within_k hlin (by decide) (by decide)
  let w2 : Fin 7 -> Nat := fun i => (permFin4 x0 x1 x2 (w i)).val
  have hw2 : IsCyclicKThueFin 2 w2 :=
    isCyclicKThueFin_comp_inj (fun _ _ h => Fin.ext h)
      (isCyclicKThueFin_comp_inj (permFin4_inj x0 x1 x2 h01 h02 h12) hw)
  have hv0 : w2 (Fin.mk 0 (by omega)) = 0 := by change (permFin4 x0 x1 x2 x0).val = 0; simp [permFin4]
  have hv1 : w2 (Fin.mk 1 (by omega)) = 1 := by
    have hne : Not (x1 = x0) := fun h => h01 h.symm
    change (permFin4 x0 x1 x2 x1).val = 1; simp [permFin4, hne]
  have hv2 : w2 (Fin.mk 2 (by omega)) = 2 := by
    have hne0 : Not (x2 = x0) := fun h => h02 h.symm; have hne1 : Not (x2 = x1) := fun h => h12 h.symm
    change (permFin4 x0 x1 x2 x2).val = 2; simp [permFin4, hne0, hne1]
  have hlst : w2 = listToFin [0, 1, 2, w2 (Fin.mk 3 (by omega)), w2 (Fin.mk 4 (by omega)),
      w2 (Fin.mk 5 (by omega)), w2 (Fin.mk 6 (by omega))] := by
    funext i; match i with
    | Fin.mk 0 _ => exact hv0 | Fin.mk 1 _ => exact hv1 | Fin.mk 2 _ => exact hv2
    | Fin.mk 3 _ => rfl | Fin.mk 4 _ => rfl | Fin.mk 5 _ => rfl | Fin.mk 6 _ => rfl
  rw [hlst] at hw2; have htrue := (isCyclic2ThueListBool_eq_iff 0 _).mpr hw2
  have h3 := (List.all_eq_true.mp lemma7_len7_cases_false) (w2 (Fin.mk 3 (by omega)))
    (List.mem_range.mpr (permFin4 x0 x1 x2 (w (Fin.mk 3 (by omega)))).isLt)
  have h4 := (List.all_eq_true.mp h3) (w2 (Fin.mk 4 (by omega)))
    (List.mem_range.mpr (permFin4 x0 x1 x2 (w (Fin.mk 4 (by omega)))).isLt)
  have h5 := (List.all_eq_true.mp h4) (w2 (Fin.mk 5 (by omega)))
    (List.mem_range.mpr (permFin4 x0 x1 x2 (w (Fin.mk 5 (by omega)))).isLt)
  have h6 := (List.all_eq_true.mp h5) (w2 (Fin.mk 6 (by omega)))
    (List.mem_range.mpr (permFin4 x0 x1 x2 (w (Fin.mk 6 (by omega)))).isLt)
  rw [htrue] at h6; cases h6

/-- Count occurrences of a predicate `b : Fin 11 -> Bool` across `Fin 11`. -/
def sum11 (b : Fin 11 -> Bool) : Nat :=
  (if b (Fin.mk 0 (by omega)) then 1 else 0) + (if b (Fin.mk 1 (by omega)) then 1 else 0) +
  (if b (Fin.mk 2 (by omega)) then 1 else 0) + (if b (Fin.mk 3 (by omega)) then 1 else 0) +
  (if b (Fin.mk 4 (by omega)) then 1 else 0) + (if b (Fin.mk 5 (by omega)) then 1 else 0) +
  (if b (Fin.mk 6 (by omega)) then 1 else 0) + (if b (Fin.mk 7 (by omega)) then 1 else 0) +
  (if b (Fin.mk 8 (by omega)) then 1 else 0) + (if b (Fin.mk 9 (by omega)) then 1 else 0) +
  (if b (Fin.mk 10 (by omega)) then 1 else 0)

/-- Sum of symbol multiplicities across `Fin 4` in a length-`11` sequence equals `11`. -/
theorem sum11_fin4_total (w : Fin 11 -> Fin 4) :
    sum11 (fun i => decide (w i = Fin.mk 0 (by omega))) +
    sum11 (fun i => decide (w i = Fin.mk 1 (by omega))) +
    sum11 (fun i => decide (w i = Fin.mk 2 (by omega))) +
    sum11 (fun i => decide (w i = Fin.mk 3 (by omega))) = 11 := by
  have hpt : forall x : Fin 4,
      (if decide (x = Fin.mk 0 (by omega)) then 1 else 0) +
      (if decide (x = Fin.mk 1 (by omega)) then 1 else 0) +
      (if decide (x = Fin.mk 2 (by omega)) then 1 else 0) +
      (if decide (x = Fin.mk 3 (by omega)) then 1 else 0) = 1 := by decide
  have h0 := hpt (w (Fin.mk 0 (by omega))); have h1 := hpt (w (Fin.mk 1 (by omega)))
  have h2 := hpt (w (Fin.mk 2 (by omega))); have h3 := hpt (w (Fin.mk 3 (by omega)))
  have h4 := hpt (w (Fin.mk 4 (by omega))); have h5 := hpt (w (Fin.mk 5 (by omega)))
  have h6 := hpt (w (Fin.mk 6 (by omega))); have h7 := hpt (w (Fin.mk 7 (by omega)))
  have h8 := hpt (w (Fin.mk 8 (by omega))); have h9 := hpt (w (Fin.mk 9 (by omega)))
  have h10 := hpt (w (Fin.mk 10 (by omega)))
  simp only [sum11]; omega

/-- Every symbol appears at most `3` times in a cyclic `2`-Thue sequence of length `11`. -/
theorem sum11_cyclic2Thue_le_three (w : Fin 11 -> Fin 4) (hw : IsCyclicKThueFin 2 w) (c : Fin 4) :
    sum11 (fun i => decide (w i = c)) <= 3 := by
  have htri : forall i : Nat,
      (if decide (w (Fin.mk (i % 11) (Nat.mod_lt _ (by omega))) = c) then 1 else 0) +
      (if decide (w (Fin.mk ((i + 1) % 11) (Nat.mod_lt _ (by omega))) = c) then 1 else 0) +
      (if decide (w (Fin.mk ((i + 2) % 11) (Nat.mod_lt _ (by omega))) = c) then 1 else 0) <= 1 := by
    intro i
    have h01 := cyclicKThue_distinct_step hw (by omega) i (d := 1) (by omega) (by omega) (by omega)
    have h02 := cyclicKThue_distinct_step hw (by omega) i (d := 2) (by omega) (by omega) (by omega)
    have h12 := cyclicKThue_distinct_step hw (by omega) (i + 1) (d := 1) (by omega) (by omega) (by omega)
    rw [show Fin.mk ((i + 1 + 1) % 11) (Nat.mod_lt _ (by omega)) =
        Fin.mk ((i + 2) % 11) (Nat.mod_lt _ (by omega)) from
      Fin.ext (congrArg (fun x => x % 11) (by omega))] at h12
    by_cases e0 : w (Fin.mk (i % 11) (Nat.mod_lt _ (by omega))) = c <;>
    by_cases e1 : w (Fin.mk ((i + 1) % 11) (Nat.mod_lt _ (by omega))) = c <;>
    by_cases e2 : w (Fin.mk ((i + 2) % 11) (Nat.mod_lt _ (by omega))) = c
    all_goals simp only [e0, e1, e2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | omega | (exfalso; exact h01 (e0.trans e1.symm))
      | (exfalso; exact h02 (e0.trans e2.symm)) | (exfalso; exact h12 (e1.trans e2.symm))
  have t0 := htri 0; have t1 := htri 1; have t2 := htri 2; have t3 := htri 3; have t4 := htri 4
  have t5 := htri 5; have t6 := htri 6; have t7 := htri 7; have t8 := htri 8; have t9 := htri 9
  have t10 := htri 10
  simp only [Nat.reduceAdd, Nat.reduceMod] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  simp only [sum11]; omega

/-- If three pairwise distinct indices of `Fin 11` satisfy `b`, then `3 <= sum11 b`. -/
theorem sum11_ge_three_of_distinct (b : Fin 11 -> Bool) {i j k : Fin 11}
    (hij : Not (i = j)) (hik : Not (i = k)) (hjk : Not (j = k))
    (hi : b i = true) (hj : b j = true) (hk : b k = true) : 3 <= sum11 b := by
  have hdrop : forall (f : Fin 11 -> Bool) (x : Fin 11), f x = true ->
      1 + sum11 (fun y => if y = x then false else f y) = sum11 f := by
    intro f x hx; cases x with | mk xv hxv =>
      have hc : xv = 0 \/ xv = 1 \/ xv = 2 \/ xv = 3 \/ xv = 4 \/ xv = 5 \/
                xv = 6 \/ xv = 7 \/ xv = 8 \/ xv = 9 \/ xv = 10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [sum11, Fin.ext_iff]
        try simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.false_eq_true]
        simp only [hx, ite_true]; omega
  let b1 : Fin 11 -> Bool := fun y => if y = i then false else b y
  let b2 : Fin 11 -> Bool := fun y => if y = j then false else b1 y
  have hs1 : 1 + sum11 b1 = sum11 b := hdrop b i hi
  have hj1 : b1 j = true := by have : Not (j = i) := fun h => hij h.symm; simp [b1, this, hj]
  have hs2 : 1 + sum11 b2 = sum11 b1 := hdrop b1 j hj1
  have hk2 : b2 k = true := by
    have h1 : Not (k = i) := fun h => hik h.symm; have h2 : Not (k = j) := fun h => hjk h.symm
    simp [b2, b1, h1, h2, hk]
  have hs3 : 1 + sum11 (fun y => if y = k then false else b2 y) = sum11 b2 := hdrop b2 k hk2; omega

/-- If `sum11 b > 0`, there is an index `i : Fin 11` with `b i = true`. -/
theorem exists_of_sum11_pos (b : Fin 11 -> Bool) (h : 0 < sum11 b) :
    Exists fun i : Fin 11 => b i = true := by
  by_cases h0 : b (Fin.mk 0 (by omega)) = true; . exact Exists.intro (Fin.mk 0 (by omega)) h0
  by_cases h1 : b (Fin.mk 1 (by omega)) = true; . exact Exists.intro (Fin.mk 1 (by omega)) h1
  by_cases h2 : b (Fin.mk 2 (by omega)) = true; . exact Exists.intro (Fin.mk 2 (by omega)) h2
  by_cases h3 : b (Fin.mk 3 (by omega)) = true; . exact Exists.intro (Fin.mk 3 (by omega)) h3
  by_cases h4 : b (Fin.mk 4 (by omega)) = true; . exact Exists.intro (Fin.mk 4 (by omega)) h4
  by_cases h5 : b (Fin.mk 5 (by omega)) = true; . exact Exists.intro (Fin.mk 5 (by omega)) h5
  by_cases h6 : b (Fin.mk 6 (by omega)) = true; . exact Exists.intro (Fin.mk 6 (by omega)) h6
  by_cases h7 : b (Fin.mk 7 (by omega)) = true; . exact Exists.intro (Fin.mk 7 (by omega)) h7
  by_cases h8 : b (Fin.mk 8 (by omega)) = true; . exact Exists.intro (Fin.mk 8 (by omega)) h8
  by_cases h9 : b (Fin.mk 9 (by omega)) = true; . exact Exists.intro (Fin.mk 9 (by omega)) h9
  by_cases h10 : b (Fin.mk 10 (by omega)) = true; . exact Exists.intro (Fin.mk 10 (by omega)) h10
  exfalso
  simp only [sum11, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.false_eq_true, ite_false] at h
  omega

/-- Any contiguous slice of a cyclic `2`-Thue word avoiding `d : Fin 4` projects via `dropFin4 d`
to a linear `2`-Thue word on `Fin 3`. -/
theorem slice_avoid_twoThue {n s m : Nat} {v : Fin n -> Fin 4} {d : Fin 4}
    (hv : IsCyclicKThueFin 2 v) (hsm : s + m <= n)
    (havoid : forall r (hr : r < m), Not (v (Fin.mk (s + r) (by omega)) = d)) :
    IsKThueFin 2 (fun r : Fin m => dropFin4 d (v (Fin.mk (s + r.val) (by omega)))) := by
  intro j hj1 hj2 hrep; apply (isCyclicKThueFin_implies_linear hv) j hj1 hj2
  cases hrep with | intro i hi => cases hi with | intro t ht =>
    refine Exists.intro (s + i) (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
    intro r hr h1 h2
    have hm1 : r * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
    have hm2 : (t + r) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
    have hinj := dropFin4_inj (havoid (i + r * j) (by omega))
      (havoid (i + (t + r) * j) (by omega)) (ht.2.2 r hr (by omega) (by omega))
    rw [show Fin.mk (s + i + r * j) h1 = Fin.mk (s + (i + r * j)) (by omega) from Fin.ext (by dsimp; omega),
        show Fin.mk (s + i + (t + r) * j) h2 = Fin.mk (s + (i + (t + r) * j)) (by omega) from
          Fin.ext (by dsimp; omega)]
    exact hinj

/-- **Lemma 7 (`l = 11`)**: no `4`-symbol cyclic `2`-Thue sequence of length `11` exists. -/
theorem lemma7_len11_no_four (w : Fin 11 -> Fin 4) : Not (IsCyclicKThueFin 2 w) := by
  intro hw
  have hle0 := sum11_cyclic2Thue_le_three w hw (Fin.mk 0 (by omega))
  have hle1 := sum11_cyclic2Thue_le_three w hw (Fin.mk 1 (by omega))
  have hle2 := sum11_cyclic2Thue_le_three w hw (Fin.mk 2 (by omega))
  have hle3 := sum11_cyclic2Thue_le_three w hw (Fin.mk 3 (by omega))
  have hsum := sum11_fin4_total w
  have hex_d : Exists fun d : Fin 4 => sum11 (fun i => decide (w i = d)) <= 2 := by
    by_cases h0 : sum11 (fun i => decide (w i = Fin.mk 0 (by omega))) <= 2
    . exact Exists.intro (Fin.mk 0 (by omega)) h0
    by_cases h1 : sum11 (fun i => decide (w i = Fin.mk 1 (by omega))) <= 2
    . exact Exists.intro (Fin.mk 1 (by omega)) h1
    by_cases h2 : sum11 (fun i => decide (w i = Fin.mk 2 (by omega))) <= 2
    . exact Exists.intro (Fin.mk 2 (by omega)) h2
    exact Exists.intro (Fin.mk 3 (by omega)) (by omega)
  cases hex_d with
  | intro d hd_le =>
    have hd_pos : 0 < sum11 (fun i => decide (w i = d)) := by
      cases Nat.eq_zero_or_pos (sum11 (fun i => decide (w i = d))) with
      | inr hpos => exact hpos
      | inl hzero =>
        exfalso
        have h5 := twoThue_threeSym_len_le_five _ (slice_avoid_twoThue hw (s := 0) (m := 11)
          (d := d) (by omega) (fun r hr heq => by
            have heq' : w (Fin.mk r hr) = d := by simpa [Nat.zero_add] using heq
            have hc : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
                      r = 6 \/ r = 7 \/ r = 8 \/ r = 9 \/ r = 10 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals simp only [sum11, heq', decide_true, ite_true] at hzero; omega))
        omega
    cases exists_of_sum11_pos (fun i => decide (w i = d)) hd_pos with
    | intro p hp =>
      have hwp : w p = d := of_decide_eq_true hp
      let w1 := rotateFin p.val w
      have hw1 : IsCyclicKThueFin 2 w1 := isCyclicKThueFin_rotate p.val hw
      have hw1_0 : w1 (Fin.mk 0 (by omega)) = d := by
        simp only [w1, rotateFin, Nat.add_zero]
        rw [show Fin.mk (p.val % 11) (Nat.mod_lt _ (by omega)) = p from
          Fin.ext (Nat.mod_eq_of_lt p.isLt)]; exact hwp
      have hex_q : Exists fun q => Exists fun (hq : q < 11) => 1 <= q /\ w1 (Fin.mk q hq) = d := by
        by_cases h : Exists fun q => Exists fun (hq : q < 11) => 1 <= q /\ w1 (Fin.mk q hq) = d
        . exact h
        . exfalso
          have h5 := twoThue_threeSym_len_le_five _ (slice_avoid_twoThue hw1 (s := 1) (m := 10)
            (d := d) (by omega) (fun r hr heq =>
              h (Exists.intro (1 + r) (Exists.intro (by omega) (And.intro (by omega) heq)))))
          omega
      cases hex_q with
      | intro q hq =>
      cases hq with
      | intro hq_hi hq_rest =>
        have hq_lo : 1 <= q := hq_rest.1; have hw1_q : w1 (Fin.mk q hq_hi) = d := hq_rest.2
        have hno_third : forall r : Fin 11, Not (r.val = 0) -> Not (r.val = q) ->
            Not (w1 r = d) := by
          intro r hr0 hrq hwr
          have hrot_inj : forall a b : Nat, a < 11 -> b < 11 ->
              (p.val + a) % 11 = (p.val + b) % 11 -> a = b := fun a b ha hb hm => by
            have := (mod_add_left_cancel_iff (by omega) p.val a b).mp hm
            rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this
          let f2 : Fin 11 := Fin.mk ((p.val + q) % 11) (Nat.mod_lt _ (by omega))
          let f3 : Fin 11 := Fin.mk ((p.val + r.val) % 11) (Nat.mod_lt _ (by omega))
          have h12 : Not (p = f2) := fun h => by
            have := hrot_inj 0 q (by omega) hq_hi
              (by rw [Nat.add_zero, Nat.mod_eq_of_lt p.isLt]; exact Fin.val_eq_of_eq h); omega
          have h13 : Not (p = f3) := fun h => by
            have := hrot_inj 0 r.val (by omega) r.isLt
              (by rw [Nat.add_zero, Nat.mod_eq_of_lt p.isLt]; exact Fin.val_eq_of_eq h); omega
          have h23 : Not (f2 = f3) := fun h => hrq (hrot_inj q r.val hq_hi r.isLt (Fin.val_eq_of_eq h)).symm
          have hge3 := sum11_ge_three_of_distinct (fun i => decide (w i = d)) h12 h13 h23
            (decide_eq_true hwp) (decide_eq_true hw1_q) (decide_eq_true hwr)
          omega
        have hq_le6 : q - 1 <= 5 := twoThue_threeSym_len_le_five _
          (slice_avoid_twoThue hw1 (s := 1) (m := q - 1) (d := d) (by omega)
            (fun r hr => hno_third _ (by dsimp; omega) (by dsimp; omega)))
        have hq_ge5 : 10 - q <= 5 := twoThue_threeSym_len_le_five _
          (slice_avoid_twoThue hw1 (s := q + 1) (m := 10 - q) (d := d) (by omega)
            (fun r hr => hno_third _ (by dsimp; omega) (by dsimp; omega)))
        have hex_w2 : Exists fun w2 : Fin 11 -> Fin 4 =>
            IsCyclicKThueFin 2 w2 /\ w2 (Fin.mk 0 (by omega)) = d /\ w2 (Fin.mk 6 (by omega)) = d /\
            (forall i : Fin 11, Not (i.val = 0) -> Not (i.val = 6) -> Not (w2 i = d)) := by
          have hc : q = 5 \/ q = 6 := by omega
          rcases hc with rfl | rfl
          . let w2 := rotateFin 10 (reverseFin w1)
            refine Exists.intro w2 (And.intro (isCyclicKThueFin_rotate 10 (isCyclicKThueFin_reverse hw1))
              (And.intro (by dsimp only [w2, rotateFin, reverseFin]; exact hw1_0)
                (And.intro (by dsimp only [w2, rotateFin, reverseFin]; exact hw1_q) ?_)))
            intro i hi0 hi6 heq; simp only [w2, rotateFin, reverseFin] at heq
            exact hno_third (Fin.mk (10 - (10 + i.val) % 11) (by omega))
              (by dsimp only; have := i.isLt; omega) (by dsimp only; have := i.isLt; omega) heq
          . exact Exists.intro w1 (And.intro hw1 (And.intro hw1_0 (And.intro hw1_q hno_third)))
        cases hex_w2 with
        | intro w2 hw2_all =>
          have hw2 := hw2_all.1; have hw2_0 := hw2_all.2.1
          have hw2_6 := hw2_all.2.2.1; have hw2_ne := hw2_all.2.2.2
          have hu5 := slice_avoid_twoThue hw2 (s := 1) (m := 5) (d := d) (by omega)
            (fun r hr => hw2_ne _ (by dsimp; omega) (by dsimp; omega))
          have huniq5 := twoThue_threeSym_len_five_unique _ hu5
          let a0 := w2 (Fin.mk 1 (by omega)); let a1 := w2 (Fin.mk 2 (by omega))
          let a2 := w2 (Fin.mk 3 (by omega))
          have ha01 : Not (a0 = a1) := fun h => huniq5.1 (congrArg (dropFin4 d) h)
          have ha02 : Not (a0 = a2) := fun h => huniq5.2.1 (congrArg (dropFin4 d) h)
          have ha12 : Not (a1 = a2) := fun h => huniq5.2.2.1 (congrArg (dropFin4 d) h)
          have hw2_4 : w2 (Fin.mk 4 (by omega)) = a0 := dropFin4_inj
            (hw2_ne _ (by dsimp; omega) (by dsimp; omega))
            (hw2_ne _ (by dsimp; omega) (by dsimp; omega)) huniq5.2.2.2.1
          have hw2_5 : w2 (Fin.mk 5 (by omega)) = a1 := dropFin4_inj
            (hw2_ne _ (by dsimp; omega) (by dsimp; omega))
            (hw2_ne _ (by dsimp; omega) (by dsimp; omega)) huniq5.2.2.2.2
          have hd0 : Not (d = a0) := fun h => hw2_ne (Fin.mk 1 (by omega)) (by dsimp; omega) (by dsimp; omega) h.symm
          have hd1 : Not (d = a1) := fun h => hw2_ne (Fin.mk 2 (by omega)) (by dsimp; omega) (by dsimp; omega) h.symm
          have hd2 : Not (d = a2) := fun h => hw2_ne (Fin.mk 3 (by omega)) (by dsimp; omega) (by dsimp; omega) h.symm
          let w3 : Fin 11 -> Nat := fun i => (permFin4 a0 a1 a2 (w2 i)).val
          have hw3 : IsCyclicKThueFin 2 w3 := isCyclicKThueFin_comp_inj (fun _ _ h => Fin.ext h)
            (isCyclicKThueFin_comp_inj (permFin4_inj a0 a1 a2 ha01 ha02 ha12) hw2)
          have h3_d : (permFin4 a0 a1 a2 d).val = 3 := by simp [permFin4, hd0, hd1, hd2]; rfl
          have h10 : Not (a1 = a0) := fun h => ha01 h.symm
          have h20 : Not (a2 = a0) := fun h => ha02 h.symm
          have h21 : Not (a2 = a1) := fun h => ha12 h.symm
          have hlt3 : forall i : Fin 11, 7 <= i.val -> w3 i < 3 := by
            intro i hi
            have hlt4 : w3 i < 4 := (permFin4 a0 a1 a2 (w2 i)).isLt
            have hne3 : Not (w3 i = 3) := fun h3eq => hw2_ne i (by omega) (by omega)
              (permFin4_inj a0 a1 a2 ha01 ha02 ha12 _ _ (Fin.ext (by rw [h3_d]; exact h3eq)))
            omega
          have hlst : w3 = listToFin [3, 0, 1, 2, 0, 1, 3,
              w3 (Fin.mk 7 (by omega)), w3 (Fin.mk 8 (by omega)),
              w3 (Fin.mk 9 (by omega)), w3 (Fin.mk 10 (by omega))] := by
            funext i
            match i with
            | Fin.mk 0 _ =>
              change (permFin4 a0 a1 a2 (w2 (Fin.mk 0 (by omega)))).val = 3; rw [hw2_0, h3_d]
            | Fin.mk 1 _ => change (permFin4 a0 a1 a2 a0).val = 0; simp [permFin4]
            | Fin.mk 2 _ => change (permFin4 a0 a1 a2 a1).val = 1; simp [permFin4, h10]
            | Fin.mk 3 _ => change (permFin4 a0 a1 a2 a2).val = 2; simp [permFin4, h20, h21]
            | Fin.mk 4 _ =>
              change (permFin4 a0 a1 a2 (w2 (Fin.mk 4 (by omega)))).val = 0; rw [hw2_4]; simp [permFin4]
            | Fin.mk 5 _ =>
              change (permFin4 a0 a1 a2 (w2 (Fin.mk 5 (by omega)))).val = 1; rw [hw2_5]; simp [permFin4, h10]
            | Fin.mk 6 _ =>
              change (permFin4 a0 a1 a2 (w2 (Fin.mk 6 (by omega)))).val = 3; rw [hw2_6, h3_d]
            | Fin.mk 7 _ | Fin.mk 8 _ | Fin.mk 9 _ | Fin.mk 10 _ => rfl
          rw [hlst] at hw3
          have htrue := (isCyclic2ThueListBool_eq_iff 0 _).mpr hw3
          have h7' := (List.all_eq_true.mp lemma7_len11_cases_false) (w3 (Fin.mk 7 (by omega)))
            (List.mem_range.mpr (hlt3 (Fin.mk 7 (by omega)) (by dsimp; omega)))
          have h8' := (List.all_eq_true.mp h7') (w3 (Fin.mk 8 (by omega)))
            (List.mem_range.mpr (hlt3 (Fin.mk 8 (by omega)) (by dsimp; omega)))
          have h9' := (List.all_eq_true.mp h8') (w3 (Fin.mk 9 (by omega)))
            (List.mem_range.mpr (hlt3 (Fin.mk 9 (by omega)) (by dsimp; omega)))
          have h10' := (List.all_eq_true.mp h9') (w3 (Fin.mk 10 (by omega)))
            (List.mem_range.mpr (hlt3 (Fin.mk 10 (by omega)) (by dsimp; omega)))
          rw [htrue] at h10'; cases h10'

/-- **Lemma 7 (5-symbol witness for `l = 5`)**: `abcde` is cyclic `2`-Thue on `Fin 5`. -/
theorem lemma7_len5_witness : Exists fun w : Fin 5 -> Fin 5 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 3, 4])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 5) _).mp (by decide))

/-- **Lemma 7 (5-symbol witness for `l = 7`)**: `abcabde` is cyclic `2`-Thue on `Fin 5`. -/
theorem lemma7_len7_witness : Exists fun w : Fin 7 -> Fin 5 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 4])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 5) _).mp (by decide))

/-- **Lemma 7 (5-symbol witness for `l = 11`)**: `abcabdcbace` is cyclic `2`-Thue on `Fin 5`. -/
theorem lemma7_len11_witness : Exists fun w : Fin 11 -> Fin 5 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 2, 1, 0, 2, 4])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 5) _).mp (by decide))

/-- Combined **Lemma 7**: lengths `5`, `7`, and `11` have no `4`-symbol cyclic `2`-Thue sequence,
and each has an explicit `5`-symbol cyclic `2`-Thue sequence. -/
theorem lemma7_cyclic2Thue_exceptions :
    (forall w : Fin 5 -> Fin 4, Not (IsCyclicKThueFin 2 w)) /\
    (forall w : Fin 7 -> Fin 4, Not (IsCyclicKThueFin 2 w)) /\
    (forall w : Fin 11 -> Fin 4, Not (IsCyclicKThueFin 2 w)) /\
    (Exists fun w : Fin 5 -> Fin 5 => IsCyclicKThueFin 2 w) /\
    (Exists fun w : Fin 7 -> Fin 5 => IsCyclicKThueFin 2 w) /\
    (Exists fun w : Fin 11 -> Fin 5 => IsCyclicKThueFin 2 w) :=
  And.intro lemma7_len5_no_four (And.intro lemma7_len7_no_four (And.intro lemma7_len11_no_four
    (And.intro lemma7_len5_witness (And.intro lemma7_len7_witness lemma7_len11_witness))))

/-! ## Section 3: Table 1 Explicit Cyclic 2-Thue Sequences on 4 Symbols -/

/-- Table 1 (`l = 4`): `abcd`. -/
theorem table1_len4 : Exists fun w : Fin 4 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 3]) ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 6`): `cdbcda`. -/
theorem table1_len6 : Exists fun w : Fin 6 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [2, 3, 1, 2, 3, 0]) ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 8`): `cbadbcda`. -/
theorem table1_len8 : Exists fun w : Fin 8 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [2, 1, 0, 3, 1, 2, 3, 0])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 9`): `abcdbacbd`. -/
theorem table1_len9 : Exists fun w : Fin 9 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 3, 1, 0, 2, 1, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 10`): `cbadcabcda`. -/
theorem table1_len10 : Exists fun w : Fin 10 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [2, 1, 0, 3, 2, 0, 1, 2, 3, 0])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 13`): `abcabdcbadbcd`. -/
theorem table1_len13 : Exists fun w : Fin 13 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 2, 1, 0, 3, 1, 2, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 14`): `abcabdacbadbcd`. -/
theorem table1_len14 : Exists fun w : Fin 14 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 3, 1, 2, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 15`): `abcabdacbdcbacd`. -/
theorem table1_len15 : Exists fun w : Fin 15 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 0, 2, 1, 3, 2, 1, 0, 2, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 17`): `abcabdacbdcbadbcd`. -/
theorem table1_len17 : Exists fun w : Fin 17 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 0, 2, 1, 3, 2, 1, 0, 3, 1, 2, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 18`): `abcabdabcdacbadbcd`. -/
theorem table1_len18 : Exists fun w : Fin 18 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 0, 1, 2, 3, 0, 2, 1, 0, 3, 1, 2, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-- Table 1 (`l = 19`): `abcabdacbadbcabdcbd`. -/
theorem table1_len19 : Exists fun w : Fin 19 -> Fin 4 => IsCyclicKThueFin 2 w :=
  Exists.intro (listToFin [0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 3, 1, 2, 0, 1, 3, 2, 1, 3])
    ((isCyclic2ThueListBool_eq_iff (0 : Fin 4) _).mp (by decide))

/-! ## Section 4: Repaired Theorem 13 (Certified `A_15'`), Coverage, and Negative Controls NC3-NC4 -/

/-- Selector for the eight residue-class appending blocks `A_k` (`k in {0, 4, 9, 10, 11, 13, 14, 15}`)
with the repaired block `A_15' = cbadcabcadbcdba` replacing the defective original `A_15`. -/
inductive AppendKind where
  -- `k = 0` (`A_0 = empty`).
  | k0
  -- `k = 4` (`A_4 = cdba`).
  | k4
  -- `k = 9` (`A_9 = cbadbcdba`).
  | k9
  -- `k = 10` (`A_10 = cbadcabcda`).
  | k10
  -- `k = 11` (`A_11 = cbadcabcdba`).
  | k11
  -- `k = 13` (`A_13 = cdbacbadbcdba`).
  | k13
  -- `k = 14` (`A_14 = cbadbcadcabcda`).
  | k14
  -- `k = 15` (repaired `A_15' = cbadcabcadbcdba`).
  | k15
  deriving DecidableEq, Repr

/-- Conjunction over both Booleans `false` and `true`. -/
def allBool (f : Bool -> Bool) : Bool := f false && f true

/-- Unpack `allBool f = true` at any `b : Bool`. -/
theorem allBool_eq_true {f : Bool -> Bool} (h : allBool f = true) (b : Bool) : f b = true := by
  simp only [allBool, Bool.and_eq_true] at h
  cases b with
  | false => exact h.1
  | true => exact h.2

/-- Explicit symbol list for each appending block `A_k` (with certified `A_15'`). -/
def appendWord : AppendKind -> List Sym4
  | AppendKind.k0 => []
  | AppendKind.k4 => [Sym4.c, Sym4.d, Sym4.b, Sym4.a]
  | AppendKind.k9 => [Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.b, Sym4.c, Sym4.d, Sym4.b, Sym4.a]
  | AppendKind.k10 =>
    [Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.c, Sym4.a, Sym4.b, Sym4.c, Sym4.d, Sym4.a]
  | AppendKind.k11 =>
    [Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.c, Sym4.a, Sym4.b, Sym4.c, Sym4.d, Sym4.b, Sym4.a]
  | AppendKind.k13 =>
    [Sym4.c, Sym4.d, Sym4.b, Sym4.a, Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.b, Sym4.c,
     Sym4.d, Sym4.b, Sym4.a]
  | AppendKind.k14 =>
    [Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.b, Sym4.c, Sym4.a, Sym4.d, Sym4.c, Sym4.a,
     Sym4.b, Sym4.c, Sym4.d, Sym4.a]
  | AppendKind.k15 =>
    [Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.c, Sym4.a, Sym4.b, Sym4.c, Sym4.a, Sym4.d,
     Sym4.b, Sym4.c, Sym4.d, Sym4.b, Sym4.a]

/-- Length `k` of `appendWord ak`. -/
def appendLen (ak : AppendKind) : Nat := (appendWord ak).length

/-- Every `AppendKind` has length at most `15`. -/
theorem appendLen_le_15 (ak : AppendKind) : appendLen ak <= 15 := by
  cases ak <;> decide

/-- Opposite-class normalized 4-block (`false -> abcd`, `true -> bacd`). -/
def blockChoiceOpp (b : Bool) : List Sym4 :=
  if b then [Sym4.b, Sym4.a, Sym4.c, Sym4.d] else [Sym4.a, Sym4.b, Sym4.c, Sym4.d]

/-- Same-class normalized 4-block (`false -> abdc`, `true -> badc`). -/
def blockChoiceSame (b : Bool) : List Sym4 :=
  if b then [Sym4.b, Sym4.a, Sym4.d, Sym4.c] else [Sym4.a, Sym4.b, Sym4.d, Sym4.c]

/-- Concrete `t = 1` (`l = 12`) cyclic word `cbdc ++ B_1 ++ abda ++ A_k` of length `12 + k`. -/
def t1Word (ak : AppendKind) (b1 : Bool) : List Sym4 :=
  [Sym4.c, Sym4.b, Sym4.d, Sym4.c] ++ blockChoiceOpp b1 ++
  [Sym4.a, Sym4.b, Sym4.d, Sym4.a] ++ appendWord ak

/-- Exact length `12 + appendLen ak` of `t1Word ak b1`. -/
theorem t1Word_length (ak : AppendKind) (b1 : Bool) :
    (t1Word ak b1).length = 12 + appendLen ak := by
  cases ak <;> cases b1 <;> rfl

/-- All `16` concrete `t = 1` words (`8` `AppendKind`s x `2` `B_1` choices) are cyclic `2`-Thue. -/
theorem t1_all_cyclic2Thue (ak : AppendKind) (b1 : Bool) :
    isCyclic2ThueListBool Sym4.a (t1Word ak b1) = true := by
  cases ak <;> cases b1 <;> decide

/-- Concrete `t >= 2` seam window `W = B_{2t-1} ++ abda ++ A_k ++ cbdc ++ B_1 ++ B_2` of length
`appendLen ak + 20`. -/
def windowW (ak : AppendKind) (bm1 b1 b2 : Bool) : List Sym4 :=
  blockChoiceOpp bm1 ++ [Sym4.a, Sym4.b, Sym4.d, Sym4.a] ++ appendWord ak ++
  [Sym4.c, Sym4.b, Sym4.d, Sym4.c] ++ blockChoiceOpp b1 ++ blockChoiceSame b2

/-- Exact length `appendLen ak + 20` of `windowW ak bm1 b1 b2`. -/
theorem windowW_length (ak : AppendKind) (bm1 b1 b2 : Bool) :
    (windowW ak bm1 b1 b2).length = appendLen ak + 20 := by
  cases ak <;> cases bm1 <;> cases b1 <;> cases b2 <;> rfl

/-- Fast proof-free list-based linear `j`-subsequence checker on `List Sym4`. -/
def isLinearJThueListBool (j : Nat) (xs : List Sym4) : Bool :=
  let n := xs.length
  (List.range n).all fun i =>
    (List.range (n / 2 + 2)).all fun t =>
      if 0 < t && i + (2 * t - 1) * j < n then
        !(List.range t).all (fun m =>
          decide (xs.getD (i + m * j) Sym4.a = xs.getD (i + (t + m) * j) Sym4.a))
      else true

/-- Soundness of `isLinearJThueListBool` for `j in {1, 2}`. -/
theorem isLinearJThueListBool_sound {j : Nat} {xs : List Sym4}
    (h : isLinearJThueListBool j xs = true) {i t : Nat}
    (hj : 1 <= j) (ht : 0 < t) (hbd : i + (2 * t - 1) * j < xs.length) :
    Not (forall m, m < t -> xs.getD (i + m * j) Sym4.a = xs.getD (i + (t + m) * j) Sym4.a) := by
  intro hrep
  have h1 := (List.all_eq_true.mp h) i (List.mem_range.mpr (by omega))
  have ht_lt : t < xs.length / 2 + 2 := by
    have hm : 2 * t - 1 <= (2 * t - 1) * j := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 := (List.all_eq_true.mp h1) t (List.mem_range.mpr ht_lt)
  have hcond : (decide (0 < t) && decide (i + (2 * t - 1) * j < xs.length)) = true := by
    simp [ht, hbd]
  simp only [hcond, ite_true, Bool.not_eq_true'] at h2
  have hall : (List.range t).all (fun m =>
      decide (xs.getD (i + m * j) Sym4.a = xs.getD (i + (t + m) * j) Sym4.a)) = true := by
    rw [List.all_eq_true]
    intro m hm
    exact decide_eq_true (hrep m (List.mem_range.mp hm))
  rw [hall] at h2; cases h2

/-- Check that `j = 1` triple `(W[u0], W[u0+1], W[u0+2])` has non-interior `AB/CD` pattern and is
unique across `u < k + 18`. -/
def j1TripleOk (k : Nat) (W : List Sym4) (u0 : Nat) : Bool :=
  let a0 := W.getD u0 Sym4.a
  let a1 := W.getD (u0 + 1) Sym4.a
  let a2 := W.getD (u0 + 2) Sym4.a
  let nonInt := (sym4IsAB a0 == sym4IsAB a2) && (sym4IsAB a0 != sym4IsAB a1)
  let uniq := (List.range (k + 18)).all fun u =>
    if W.getD u Sym4.a == a0 && W.getD (u + 1) Sym4.a == a1 && W.getD (u + 2) Sym4.a == a2
    then u == u0 else true
  nonInt && uniq

/-- Check that `j = 1` exit-split at `uMid in {6, 7}` admits no valid repetition half. -/
def j1ExitOk (k : Nat) (W : List Sym4) (uMid : Nat) : Bool :=
  (List.range (10 + k - uMid + 1)).all fun r =>
    if 0 < r then
      !(List.range r).all (fun m =>
        (sym4IsAB (W.getD (uMid + m) Sym4.a) == decide ((40 + uMid + m - r) % 4 < 2)) &&
        (if r <= uMid + m then W.getD (uMid + m) Sym4.a == W.getD (uMid + m - r) Sym4.a
         else true))
    else true

/-- Check that `j = 1` entry-split at `uMid in {9 + k, 10 + k}` admits no valid repetition half. -/
def j1EntryOk (k : Nat) (W : List Sym4) (uMid : Nat) : Bool :=
  (List.range (uMid - 6 + 1)).all fun r =>
    if 0 < r then
      !(List.range r).all (fun m =>
        (sym4IsAB (W.getD (uMid - r + m) Sym4.a) == decide ((uMid - (8 + k) + m) % 4 < 2)) &&
        (if uMid + m < k + 20 then W.getD (uMid - r + m) Sym4.a == W.getD (uMid + m) Sym4.a
         else true))
    else true

/-- Combined `j = 1` uniqueness and split-midpoint checker for seam window `W` of length `k + 20`. -/
def windowJ1Check (k : Nat) (W : List Sym4) : Bool :=
  j1TripleOk k W 5 && j1TripleOk k W (8 + k) &&
  j1ExitOk k W 6 && j1ExitOk k W 7 &&
  j1EntryOk k W (9 + k) && j1EntryOk k W (10 + k)

/-- Check that `j = 2` boundary triple `(W[u0], W[u0+2], W[u0+4])` is non-alternating and
parity-aware unique across `u < k + 16`. -/
def j2TripleOk (k : Nat) (W : List Sym4) (u0 : Nat) : Bool :=
  let a0 := W.getD u0 Sym4.a
  let a1 := W.getD (u0 + 2) Sym4.a
  let a2 := W.getD (u0 + 4) Sym4.a
  let nonAlt := !((sym4IsAB a0 != sym4IsAB a1) && (sym4IsAB a1 != sym4IsAB a2))
  let uniq := (List.range (k + 16)).all fun u =>
    if (k % 2 == 1 || u % 2 == u0 % 2) &&
       W.getD u Sym4.a == a0 && W.getD (u + 2) Sym4.a == a1 && W.getD (u + 4) Sym4.a == a2
    then u == u0 else true
  nonAlt && uniq

/-- Check that `j = 2` exit-split at `uMid in {5, 6, 7, 8}` admits no valid repetition half. -/
def j2ExitOk (k : Nat) (W : List Sym4) (uMid : Nat) : Bool :=
  let vMax := if uMid % 2 == (7 + k) % 2 then 9 + k else 10 + k
  (List.range ((vMax - uMid) / 2 + 2)).all fun r =>
    if 0 < r && uMid + 2 * (r - 1) <= vMax then
      !(List.range r).all (fun m =>
        (sym4IsAB (W.getD (uMid + 2 * m) Sym4.a) ==
          decide ((40 + uMid + 2 * m - 2 * r) % 4 < 2)) &&
        (if 2 * r <= uMid + 2 * m then
          W.getD (uMid + 2 * m) Sym4.a == W.getD (uMid + 2 * m - 2 * r) Sym4.a
         else true))
    else true

/-- Check that `j = 2` entry-split at `uMid in {9+k, 10+k, 11+k, 12+k}` admits no valid half. -/
def j2EntryOk (k : Nat) (W : List Sym4) (uMid : Nat) : Bool :=
  let uMin := if uMid % 2 == 1 then 5 else 6
  (List.range ((uMid - uMin) / 2 + 1)).all fun r =>
    if 0 < r && uMin + 2 * r <= uMid then
      !(List.range r).all (fun m =>
        (sym4IsAB (W.getD (uMid - 2 * r + 2 * m) Sym4.a) ==
          decide ((uMid - (8 + k) + 2 * m) % 4 < 2)) &&
        (if uMid + 2 * m < k + 20 then
          W.getD (uMid - 2 * r + 2 * m) Sym4.a == W.getD (uMid + 2 * m) Sym4.a
         else true))
    else true

/-- Combined `j = 2` boundary-triple non-alternation, parity-aware uniqueness, and split checker. -/
def windowJ2Check (k : Nat) (W : List Sym4) : Bool :=
  j2TripleOk k W 3 && j2TripleOk k W 4 && j2TripleOk k W (7 + k) && j2TripleOk k W (8 + k) &&
  j2ExitOk k W 5 && j2ExitOk k W 6 && j2ExitOk k W 7 && j2ExitOk k W 8 &&
  j2EntryOk k W (9 + k) && j2EntryOk k W (10 + k) &&
  j2EntryOk k W (11 + k) && j2EntryOk k W (12 + k)

/-- Combined per-window checker verifying linear `2`-Thue-ness, `windowJ1Check`, and
`windowJ2Check`. -/
def windowCheckOne (ak : AppendKind) (bm1 b1 b2 : Bool) : Bool :=
  let W := windowW ak bm1 b1 b2
  isLinearJThueListBool 1 W && isLinearJThueListBool 2 W &&
  windowJ1Check (appendLen ak) W && windowJ2Check (appendLen ak) W

/-- All `8` windows for `k = 0` pass `windowCheckOne`. -/
theorem windowCheck_k0 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k0 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 4` pass `windowCheckOne`. -/
theorem windowCheck_k4 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k4 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 9` pass `windowCheckOne`. -/
theorem windowCheck_k9 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k9 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 10` pass `windowCheckOne`. -/
theorem windowCheck_k10 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k10 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 11` pass `windowCheckOne`. -/
theorem windowCheck_k11 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k11 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 13` pass `windowCheckOne`. -/
theorem windowCheck_k13 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k13 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 14` pass `windowCheckOne`. -/
theorem windowCheck_k14 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k14 bm1 b1 b2))) = true := by decide

/-- All `8` windows for `k = 15` (repaired `A_15'`) pass `windowCheckOne`. -/
theorem windowCheck_k15 : allBool (fun bm1 => allBool (fun b1 => allBool (fun b2 =>
    windowCheckOne AppendKind.k15 bm1 b1 b2))) = true := by decide

/-- Unified extraction of all `64` certified seam-window checks for any `(ak, bm1, b1, b2)`. -/
theorem window64_extract (ak : AppendKind) (bm1 b1 b2 : Bool) :
    isLinearJThueListBool 1 (windowW ak bm1 b1 b2) = true /\
    isLinearJThueListBool 2 (windowW ak bm1 b1 b2) = true /\
    windowJ1Check (appendLen ak) (windowW ak bm1 b1 b2) = true /\
    windowJ2Check (appendLen ak) (windowW ak bm1 b1 b2) = true := by
  have hall : allBool (fun x => allBool (fun y => allBool (fun z =>
      windowCheckOne ak x y z))) = true := by
    cases ak
    . exact windowCheck_k0
    . exact windowCheck_k4
    . exact windowCheck_k9
    . exact windowCheck_k10
    . exact windowCheck_k11
    . exact windowCheck_k13
    . exact windowCheck_k14
    . exact windowCheck_k15
  have h1 := allBool_eq_true (allBool_eq_true (allBool_eq_true hall bm1) b1) b2
  simp only [windowCheckOne, Bool.and_eq_true] at h1
  exact And.intro h1.1.1.1 (And.intro h1.1.1.2 (And.intro h1.1.2 h1.2))

/-- Build the cyclic candidate word `S_k^c` of length `8 * t + 4 + appendLen ak` from an infinite
base sequence `w : Nat -> Sym4`. -/
def buildSeq (w : Nat -> Sym4) (t : Nat) (ak : AppendKind) :
    Fin (8 * t + 4 + appendLen ak) -> Sym4 :=
  fun i =>
    let l := 8 * t + 4
    if i.val = 0 then Sym4.c else if i.val < l - 1 then w i.val
    else if i.val = l - 1 then Sym4.a else (appendWord ak).getD (i.val - l) Sym4.a

/-- On the interior `I_int = [1, 8 * t + 2]`, `buildSeq w t ak` agrees identically with `w`. -/
theorem buildSeq_int_eq (w : Nat -> Sym4) (t : Nat) (ak : AppendKind)
    {p : Nat} (hp : p < 8 * t + 4 + appendLen ak) (hp1 : 1 <= p) (hp2 : p <= 8 * t + 2) :
    buildSeq w t ak (Fin.mk p hp) = w p := by
  simp only [buildSeq]; have hne0 : Not (p = 0) := (by omega)
  have hltl : p < 8 * t + 4 - 1 := (by omega); simp only [hne0, hltl, ite_false, ite_true]

/-- Congruence on `Fin` indices of `buildSeq`. -/
theorem buildSeq_idx_eq (w : Nat -> Sym4) (t : Nat) (ak : AppendKind)
    {a b : Nat} {ha : a < 8 * t + 4 + appendLen ak} (h : a = b) :
    buildSeq w t ak (Fin.mk a ha) =
      buildSeq w t ak (Fin.mk b (Eq.mp (congrArg (fun x => x < 8 * t + 4 + appendLen ak) h) ha)) :=
  congrArg (buildSeq w t ak) (Fin.ext h)

/-- Modular step simplification `((x % N) + d) % N = (x + d) % N`. -/
theorem mod_step_add (N x d : Nat) : ((x % N) + d) % N = (x + d) % N := by
  rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]

/-- Anchor-transport modular identity: if `(i0 + m_s * j) % N = (base + u_s) % N` and
`m * j + u_s = m_s * j + u`, then `(i0 + m * j) % N = (base + u) % N`. -/
theorem mod_eq_of_anchor {N i0 j m_s base u_s m u : Nat} (hN : 0 < N)
    (hanc : (i0 + m_s * j) % N = (base + u_s) % N) (hrel : m * j + u_s = m_s * j + u) :
    (i0 + m * j) % N = (base + u) % N := by
  apply (mod_add_left_cancel_iff hN (m_s * j) (i0 + m * j) (base + u)).mp
  have h1 : m_s * j + (i0 + m * j) = m * j + (i0 + m_s * j) := by omega
  have h2 : m * j + (base + u_s) = m_s * j + (base + u) := by omega
  rw [h1, <- h2]; exact (mod_add_left_cancel_iff hN (m * j) (i0 + m_s * j) (base + u_s)).mpr hanc

/-- `List.getD` indexing across list concatenation. -/
theorem getD_append_eq {alpha : Type} (xs ys : List alpha) (i : Nat) (dflt : alpha) :
    (xs ++ ys).getD i dflt =
      if i < xs.length then xs.getD i dflt else ys.getD (i - xs.length) dflt := by
  by_cases hi : i < xs.length
  . simp only [hi, ite_true, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  . have hge : xs.length <= i := by omega
    simp only [hi, ite_false, List.getD_eq_getElem?_getD, List.getElem?_append_right hge]

/-- Construct a normalized infinite `2`-Thue sequence `w : Nat -> Sym4` for any `t >= 1` using
Lemma 9 and Klein-4 normalization, with blocks `0` and `2 * t` equal to `abdc`, blocks `1` and
`2 * t - 1` in `{abcd, bacd}`, and block `2` in `{abdc, badc}`. -/
theorem exists_normalized_base (t : Nat) (ht : 1 <= t) :
    Exists fun w : Nat -> Sym4 =>
      IsKThueInf 2 w /\ (forall p, sym4IsAB (w p) = decide (p % 4 < 2)) /\
      (forall r (hr : r < 4), w r = block4 Quad.beta (Fin.mk r hr)) /\
      (forall r (hr : r < 4), w (8 * t + r) = block4 Quad.beta (Fin.mk r hr)) /\
      (Exists fun bm1 : Bool => forall r, r < 4 ->
        w (8 * t - 4 + r) = (blockChoiceOpp bm1).getD r Sym4.a) /\
      (Exists fun b1 : Bool => forall r, r < 4 -> w (4 + r) = (blockChoiceOpp b1).getD r Sym4.a) /\
      (Exists fun b2 : Bool => forall r, r < 4 -> w (8 + r) = (blockChoiceSame b2).getD r Sym4.a) := by
  cases lemma9_odd_equal_endpoints tau1_isThueInf tau1_strict_alternation (k := 2 * t + 1) (by omega) with
  | intro s0 hs0 =>
    let q0 := tau1 s0; let g := klein4ToBeta q0
    let w : Nat -> Sym4 := fun p => applyKlein4 g (tau2 (4 * s0 + p))
    have hw_thue : IsKThueInf 2 w :=
      isKThueInf_comp_inj (applyKlein4_inj g) (isKThueInf_shift (4 * s0) theorem10_tau2_twoThue)
    have hw_ab : forall p, sym4IsAB (w p) = decide (p % 4 < 2) := fun p => by
      simp only [w, sym4IsAB_applyKlein4, tau2, property1_tau2Of]
      rw [show (4 * s0 + p) % 4 = p % 4 by omega]
    have hw_blk : forall b r (hr : r < 4),
        w (4 * b + r) = applyKlein4 g (block4 (tau1 (s0 + b)) (Fin.mk r hr)) := fun b r hr => by
      simp only [w, tau2, tau2Of]; congr 1
      rw [congrArg tau1 (show (4 * s0 + (4 * b + r)) / 4 = s0 + b by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hblk0 : forall r (hr : r < 4), w r = block4 Quad.beta (Fin.mk r hr) := fun r hr => by
      have h := hw_blk 0 r hr; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
      rw [h]; exact applyKlein4_klein4ToBeta_self q0 (Fin.mk r hr)
    have hblk2t : forall r (hr : r < 4), w (8 * t + r) = block4 Quad.beta (Fin.mk r hr) := fun r hr => by
      have h := hw_blk (2 * t) r hr; rw [show 4 * (2 * t) = 8 * t by omega] at h; rw [h]
      rw [show tau1 (s0 + 2 * t) = q0 from by rw [show 2 * t + 1 - 1 = 2 * t by omega] at hs0; exact hs0.symm]
      exact applyKlein4_klein4ToBeta_self q0 (Fin.mk r hr)
    have hopp : forall b, isAG (tau1 (s0 + b)) = !(isAG q0) ->
        Exists fun ch : Bool => forall r, r < 4 -> w (4 * b + r) = (blockChoiceOpp ch).getD r Sym4.a := fun b hop => by
      rcases applyKlein4_klein4ToBeta_opp hop with ha | hg
      . refine Exists.intro false fun r hr => ?_; rw [hw_blk b r hr, ha]
        rcases (show r = 0 \/ r = 1 \/ r = 2 \/ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
      . refine Exists.intro true fun r hr => ?_; rw [hw_blk b r hr, hg]
        rcases (show r = 0 \/ r = 1 \/ r = 2 \/ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    have hbm1_opp : isAG (tau1 (s0 + (2 * t - 1))) = !(isAG q0) := by
      rw [quad_alt_class tau1_strict_alternation s0 (2 * t - 1)]
      have hp : Not ((2 * t - 1) % 2 = 0) := (by omega); simp only [hp, ite_false]; rfl
    have hb2_same : isAG (tau1 (s0 + 2)) = isAG q0 := by
      rw [quad_alt_class tau1_strict_alternation s0 2]; simp; rfl
    have hbm1 : Exists fun bm1 : Bool => forall r, r < 4 ->
        w (8 * t - 4 + r) = (blockChoiceOpp bm1).getD r Sym4.a := by
      cases hopp (2 * t - 1) hbm1_opp with | intro bm1 h =>
        exact Exists.intro bm1 fun r hr => by rw [show 8 * t - 4 + r = 4 * (2 * t - 1) + r by omega]; exact h r hr
    have hb2 : Exists fun b2 : Bool => forall r, r < 4 -> w (8 + r) = (blockChoiceSame b2).getD r Sym4.a := by
      rcases applyKlein4_klein4ToBeta_same hb2_same with hb | hd
      . refine Exists.intro false fun r hr => ?_; rw [show 8 + r = 4 * 2 + r by omega, hw_blk 2 r hr, hb]
        rcases (show r = 0 \/ r = 1 \/ r = 2 \/ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
      . refine Exists.intro true fun r hr => ?_; rw [show 8 + r = 4 * 2 + r by omega, hw_blk 2 r hr, hd]
        rcases (show r = 0 \/ r = 1 \/ r = 2 \/ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    exact Exists.intro w (And.intro hw_thue (And.intro hw_ab (And.intro hblk0 (And.intro hblk2t
      (And.intro hbm1 (And.intro (hopp 1 (tau1_strict_alternation s0)) hb2))))))

/-- For `t >= 2`, `buildSeq w t ak` agrees with `windowW ak bm1 b1 b2` at every seam-window offset
`u < appendLen ak + 20` via `pos(u) = (8 * t - 4 + u) % (8 * t + 4 + appendLen ak)`. -/
theorem buildSeq_agrees_windowW {w : Nat -> Sym4} {t : Nat} (ht : 2 <= t)
    {ak : AppendKind} {bm1 b1 b2 : Bool}
    (hblk0 : forall r (hr : r < 4), w r = block4 Quad.beta (Fin.mk r hr))
    (hblk2t : forall r (hr : r < 4), w (8 * t + r) = block4 Quad.beta (Fin.mk r hr))
    (hbm1 : forall r, r < 4 -> w (8 * t - 4 + r) = (blockChoiceOpp bm1).getD r Sym4.a)
    (hb1 : forall r, r < 4 -> w (4 + r) = (blockChoiceOpp b1).getD r Sym4.a)
    (hb2 : forall r, r < 4 -> w (8 + r) = (blockChoiceSame b2).getD r Sym4.a)
    {u : Nat} (hu : u < appendLen ak + 20) :
    buildSeq w t ak (Fin.mk ((8 * t - 4 + u) % (8 * t + 4 + appendLen ak))
      (Nat.mod_lt _ (by omega))) = (windowW ak bm1 b1 b2).getD u Sym4.a := by
  let k := appendLen ak; let N := 8 * t + 4 + k
  have hl1 : (blockChoiceOpp bm1).length = 4 := by cases bm1 <;> rfl
  have hl2 : ([Sym4.a, Sym4.b, Sym4.d, Sym4.a] : List Sym4).length = 4 := rfl
  have hl3 : (appendWord ak).length = k := rfl
  have hl4 : ([Sym4.c, Sym4.b, Sym4.d, Sym4.c] : List Sym4).length = 4 := rfl
  have hl5 : (blockChoiceOpp b1).length = 4 := by cases b1 <;> rfl
  simp only [windowW, getD_append_eq, List.length_append, hl1, hl2, hl3, hl4, hl5]
  by_cases h1 : u < 4
  . have hm : (8 * t - 4 + u) % N = 8 * t - 4 + u := Nat.mod_eq_of_lt (by omega)
    have h2 : u < 4 + 4 := (by omega); have h3 : u < 4 + 4 + k := (by omega)
    have h4 : u < 4 + 4 + k + 4 := (by omega); have h5 : u < 4 + 4 + k + 4 + 4 := (by omega)
    simp only [h1, h2, h3, h4, h5, ite_true]
    rw [buildSeq_idx_eq w t ak hm, buildSeq_int_eq w t ak _ (by omega) (by omega)]
    exact hbm1 u h1
  by_cases h2 : u < 8
  . have hm : (8 * t - 4 + u) % (8 * t + 4 + appendLen ak) = 8 * t - 4 + u := Nat.mod_eq_of_lt (by omega)
    have ha : u < 4 + 4 := (by omega); have hb : u < 4 + 4 + k := (by omega)
    have hc : u < 4 + 4 + k + 4 := (by omega); have hd : u < 4 + 4 + k + 4 + 4 := (by omega)
    simp only [h1, ha, hb, hc, hd, ite_false, ite_true]
    have huc : u = 4 \/ u = 5 \/ u = 6 \/ u = 7 := by omega
    rcases huc with rfl | rfl | rfl | rfl
    . rw [buildSeq_idx_eq w t ak (b := 8 * t + 0) (by rw [hm]; omega),
          buildSeq_int_eq w t ak _ (by omega) (by omega), hblk2t 0 (by omega)]; rfl
    . rw [buildSeq_idx_eq w t ak (b := 8 * t + 1) (by rw [hm]; omega),
          buildSeq_int_eq w t ak _ (by omega) (by omega), hblk2t 1 (by omega)]; rfl
    . rw [buildSeq_idx_eq w t ak (b := 8 * t + 2) (by rw [hm]; omega),
          buildSeq_int_eq w t ak _ (by omega) (by omega), hblk2t 2 (by omega)]; rfl
    . have hm' : (8 * t - 4 + 7) % (8 * t + 4 + appendLen ak) = 8 * t + 4 - 1 := by rw [hm]; omega
      simp only [buildSeq, hm']
      have hn0 : Not (8 * t + 4 - 1 = 0) := by omega
      have hnl : Not (8 * t + 4 - 1 < 8 * t + 4 - 1) := by omega
      simp only [hn0, hnl, ite_false, ite_true]; rfl
  by_cases h3 : u < 8 + k
  . have hm : (8 * t - 4 + u) % (8 * t + 4 + appendLen ak) = 8 * t - 4 + u := Nat.mod_eq_of_lt (by omega)
    have ha : Not (u < 4 + 4) := (by omega); have hb : u < 4 + 4 + k := (by omega)
    have hc : u < 4 + 4 + k + 4 := (by omega); have hd : u < 4 + 4 + k + 4 + 4 := (by omega)
    simp only [h1, ha, hb, hc, hd, ite_false, ite_true, buildSeq, hm]
    have hn0 : Not (8 * t - 4 + u = 0) := (by omega); have hnl : Not (8 * t - 4 + u < 8 * t + 4 - 1) := (by omega)
    have hne : Not (8 * t - 4 + u = 8 * t + 4 - 1) := (by omega)
    simp only [hn0, hnl, hne, ite_false]; rw [show 8 * t - 4 + u - (8 * t + 4) = u - (4 + 4) by omega]
  . have hm : (8 * t - 4 + u) % (8 * t + 4 + appendLen ak) = u - (8 + k) := by
      rw [show 8 * t - 4 + u = (u - (8 + k)) + (8 * t + 4 + appendLen ak) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h4 : u < 12 + k
    . have hb : Not (u < 4 + 4 + k) := (by omega); have hc : u < 4 + 4 + k + 4 := (by omega)
      have hd : u < 4 + 4 + k + 4 + 4 := (by omega)
      simp only [hb, hc, hd, ite_false, ite_true]; rw [show u - (4 + 4 + k) = u - (8 + k) by omega]
      have huc : u - (8 + k) = 0 \/ u - (8 + k) = 1 \/ u - (8 + k) = 2 \/ u - (8 + k) = 3 := by omega
      rcases huc with h0 | h0 | h0 | h0
      . simp only [buildSeq, hm, h0, ite_true]; rfl
      . rw [buildSeq_idx_eq w t ak (b := 1) (by rw [hm, h0]),
            buildSeq_int_eq w t ak _ (by omega) (by omega), hblk0 1 (by omega), h0]; rfl
      . rw [buildSeq_idx_eq w t ak (b := 2) (by rw [hm, h0]),
            buildSeq_int_eq w t ak _ (by omega) (by omega), hblk0 2 (by omega), h0]; rfl
      . rw [buildSeq_idx_eq w t ak (b := 3) (by rw [hm, h0]),
            buildSeq_int_eq w t ak _ (by omega) (by omega), hblk0 3 (by omega), h0]; rfl
    by_cases h5 : u < 16 + k
    . have hc : Not (u < 4 + 4 + k + 4) := (by omega); have hd : u < 4 + 4 + k + 4 + 4 := (by omega)
      simp only [hc, hd, ite_false, ite_true]
      rw [buildSeq_idx_eq w t ak (b := 4 + (u - (4 + 4 + k + 4))) (by rw [hm]; omega),
          buildSeq_int_eq w t ak _ (by omega) (by omega)]
      exact hb1 (u - (4 + 4 + k + 4)) (by omega)
    . have hd : Not (u < 4 + 4 + k + 4 + 4) := (by omega); simp only [hd, ite_false]
      rw [buildSeq_idx_eq w t ak (b := 8 + (u - (4 + 4 + k + 4 + 4))) (by rw [hm]; omega),
          buildSeq_int_eq w t ak _ (by omega) (by omega)]
      exact hb2 (u - (4 + 4 + k + 4 + 4)) (by omega)

/-- Any cyclic `j`-repetition (`j in {1, 2}`) in `buildSeq w t ak` (`t >= 2`, `IsKThueInf 2 w`)
must visit the seam `pos([7 .. 8 + k])`. -/
theorem cyclic_hits_seam {w : Nat -> Sym4} {t j i0 r : Nat} {ak : AppendKind}
    (ht : 2 <= t) (hj : j = 1 \/ j = 2) (hw_thue : IsKThueInf 2 w) (hr_pos : 0 < r)
    (hr_eq : forall m, m < r ->
      buildSeq w t ak (Fin.mk ((i0 + m * j) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega))) =
      buildSeq w t ak (Fin.mk ((i0 + (r + m) * j) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega)))) :
    Exists fun m_s => Exists fun u_s =>
      m_s < 2 * r /\ 7 <= u_s /\ u_s <= 8 + appendLen ak /\
      (i0 + m_s * j) % (8 * t + 4 + appendLen ak) =
        (8 * t - 4 + u_s) % (8 * t + 4 + appendLen ak) := by
  let k := appendLen ak; let l := 8 * t + 4; let N := l + k; have hN : 0 < N := by omega
  have hex : Exists fun m_s => m_s < 2 * r /\
      ((i0 + m_s * j) % N = 0 \/ l - 1 <= (i0 + m_s * j) % N) := by
    by_cases h : Exists fun m_s => m_s < 2 * r /\
        ((i0 + m_s * j) % N = 0 \/ l - 1 <= (i0 + m_s * j) % N)
    . exact h
    . exfalso
      have hall : forall m, m < 2 * r -> 1 <= (i0 + m * j) % N /\ (i0 + m * j) % N <= l - 2 := fun m hm => by
        have hn := fun hb => h (Exists.intro m (And.intro hm hb))
        have h0 : Not ((i0 + m * j) % N = 0) := fun hb => hn (Or.inl hb)
        have h1 : Not (l - 1 <= (i0 + m * j) % N) := fun hb => hn (Or.inr hb); omega
      let p0 := (i0 + 0 * j) % N
      have hlin : forall m, m < 2 * r -> (i0 + m * j) % N = p0 + m * j := by
        intro m; induction m with
        | zero => intro _; simp [p0]
        | succ m ih =>
          intro hm; have hprev := ih (by omega); have hbd := hall m (by omega)
          have hstep : (i0 + (m + 1) * j) % N = ((i0 + m * j) % N + j) % N := by
            rw [mod_step_add]; exact congrArg (fun x => x % N) (by rw [Nat.add_mul]; omega)
          by_cases hwrap : p0 + m * j + j < N
          . rw [hstep, hprev, Nat.mod_eq_of_lt hwrap, Nat.add_mul]; omega
          . exfalso; have hnext := hall (m + 1) hm
            have hEqN : p0 + m * j + j = N := by rcases hj with rfl | rfl <;> omega
            rw [hstep, hprev, hEqN, Nat.mod_self] at hnext; omega
      rw [isKThueInf_iff] at hw_thue
      apply hw_thue j (by rcases hj with rfl | rfl <;> omega) (by rcases hj with rfl | rfl <;> omega) p0 r hr_pos
      intro m hm; have hEq := hr_eq m hm; have hi1 := hall m (by omega); have hi2 := hall (r + m) (by omega)
      rw [buildSeq_int_eq w t ak _ hi1.1 (by omega), buildSeq_int_eq w t ak _ hi2.1 (by omega),
          hlin m (by omega), hlin (r + m) (by omega)] at hEq; exact hEq
  cases hex with | intro m_s hms =>
    let p_s := (i0 + m_s * j) % N; let u_s := if p_s = 0 then 8 + k else p_s - (8 * t - 4)
    have hplt : p_s < N := Nat.mod_lt _ hN
    refine Exists.intro m_s (Exists.intro u_s (And.intro hms.1 (And.intro ?_ (And.intro ?_ ?_))))
    . by_cases h0 : p_s = 0 <;> simp only [u_s, h0, ite_true, ite_false]
      . omega
      . rcases hms.2 with hb | hge; exact False.elim (h0 hb); omega
    . by_cases h0 : p_s = 0 <;> simp only [u_s, h0, ite_true, ite_false] <;> omega
    . by_cases h0 : p_s = 0
      . simp only [u_s, h0, ite_true]; rw [show 8 * t - 4 + (8 + k) = N by omega, Nat.mod_self]; exact h0
      . simp only [u_s, h0, ite_false]
        have hge : l - 1 <= p_s := by rcases hms.2 with hb | hge; exact False.elim (h0 hb); exact hge
        rw [show 8 * t - 4 + (p_s - (8 * t - 4)) = p_s by omega, Nat.mod_eq_of_lt hplt]

/-- Shared Claim A helper: a step-`j` boundary triple `(W[u0], W[u0+j], W[u0+2j])` that is unique
on the repetition's parity track cannot lie wholly inside either half `U` or `V` of a cyclic
`j`-repetition. -/
theorem cyclic_no_triple_in_half {w : Nat -> Sym4} {t j i0 r u0 m0 : Nat}
    {ak : AppendKind} {bm1 b1 b2 : Bool}
    (ht : 2 <= t) (hr_inj : forall a b, a < 2 * r -> b < 2 * r ->
      (i0 + a * j) % (8 * t + 4 + appendLen ak) =
      (i0 + b * j) % (8 * t + 4 + appendLen ak) -> a = b)
    (hr_eq : forall m, m < r ->
      buildSeq w t ak (Fin.mk ((i0 + m * j) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega))) =
      buildSeq w t ak (Fin.mk ((i0 + (r + m) * j) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega))))
    (hag : forall u, u < appendLen ak + 20 ->
      buildSeq w t ak (Fin.mk ((8 * t - 4 + u) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega))) = (windowW ak bm1 b1 b2).getD u Sym4.a)
    (hu0_bd : u0 + 2 * j < appendLen ak + 20)
    (hhalf : m0 + 2 < r \/ (r <= m0 /\ m0 + 2 < 2 * r))
    (hanc : (i0 + m0 * j) % (8 * t + 4 + appendLen ak) =
      (8 * t - 4 + u0) % (8 * t + 4 + appendLen ak))
    (huniq : forall m1, m1 < 2 * r ->
      (forall d, d < 3 ->
        buildSeq w t ak (Fin.mk (((i0 + m1 * j) % (8 * t + 4 + appendLen ak) + d * j) %
          (8 * t + 4 + appendLen ak)) (Nat.mod_lt _ (by omega))) =
        (windowW ak bm1 b1 b2).getD (u0 + d * j) Sym4.a) ->
      (i0 + m1 * j) % (8 * t + 4 + appendLen ak) = (8 * t - 4 + u0) % (8 * t + 4 + appendLen ak)) :
    False := by
  let N := 8 * t + 4 + appendLen ak; have hN : 0 < N := (by omega)
  let m1 := if m0 < r then m0 + r else m0 - r
  have hm1_ne : Not (m0 = m1) := by by_cases hlt : m0 < r <;> simp only [m1, hlt, ite_true, ite_false] <;> omega
  have hm1_lt : m1 < 2 * r := by
    by_cases hlt : m0 < r <;> simp only [m1, hlt, ite_true, ite_false] <;> rcases hhalf with h | h <;> omega
  have hm0_lt : m0 < 2 * r := by rcases hhalf with h | h <;> omega
  have hmatch : forall d, d < 3 ->
      buildSeq w t ak (Fin.mk (((i0 + m1 * j) % N + d * j) % N) (Nat.mod_lt _ hN)) =
      (windowW ak bm1 b1 b2).getD (u0 + d * j) Sym4.a := fun d hd => by
    have hstep1 : ((i0 + m1 * j) % N + d * j) % N = (i0 + (m1 + d) * j) % N := by
      rw [mod_step_add]; exact congrArg (fun x => x % N) (by rw [Nat.add_mul]; omega)
    have hstep0 : (i0 + (m0 + d) * j) % N = (8 * t - 4 + (u0 + d * j)) % N :=
      mod_eq_of_anchor hN hanc (by rw [Nat.add_mul]; omega)
    have hdj : d * j <= 2 * j := Nat.mul_le_mul_right j (by omega)
    rw [buildSeq_idx_eq w t ak hstep1, <- hag (u0 + d * j) (by omega),
        <- buildSeq_idx_eq w t ak (ha := Nat.mod_lt _ hN) hstep0]
    by_cases hlt : m0 < r
    . have hreq := hr_eq (m0 + d) (by rcases hhalf with h | h <;> omega)
      have hm1d : m1 + d = r + (m0 + d) := by simp only [m1, hlt, ite_true]; omega
      exact (buildSeq_idx_eq w t ak (by rw [hm1d])).trans hreq.symm
    . have hreq := hr_eq (m0 - r + d) (by rcases hhalf with h | h <;> omega)
      have hm1d : m1 + d = m0 - r + d := by simp only [m1, hlt, ite_false]
      have hrm : r + (m0 - r + d) = m0 + d := by omega
      exact (buildSeq_idx_eq w t ak (by rw [hm1d])).trans
        (hreq.trans (buildSeq_idx_eq w t ak (by rw [hrm])))
  exact hm1_ne (hr_inj m0 m1 hm0_lt hm1_lt ((huniq m1 hm1_lt hmatch).trans hanc.symm).symm)

/-- For `t >= 2`, `buildSeq w t ak` has no cyclic `1`-subsequence repetition. -/
theorem buildSeq_no_cyclic1 {w : Nat -> Sym4} {t : Nat} (ht : 2 <= t)
    {ak : AppendKind} {bm1 b1 b2 : Bool}
    (hw_thue : IsKThueInf 2 w)
    (hw_ab : forall p, sym4IsAB (w p) = decide (p % 4 < 2))
    (hag : forall u, u < appendLen ak + 20 ->
      buildSeq w t ak (Fin.mk ((8 * t - 4 + u) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega))) = (windowW ak bm1 b1 b2).getD u Sym4.a) :
    Not (HasCyclicJRepetition 1 (buildSeq w t ak)) := by
  let k := appendLen ak; let l := 8 * t + 4; let N := l + k; let W := windowW ak bm1 b1 b2
  have hchecks := window64_extract ak bm1 b1 b2
  have hW_lin := hchecks.1; have hW_j1 := hchecks.2.2.1
  simp only [windowJ1Check, Bool.and_eq_true] at hW_j1
  have hT5 := hW_j1.1.1.1.1.1; have hT8k := hW_j1.1.1.1.1.2
  have hEx6 := hW_j1.1.1.1.2; have hEx7 := hW_j1.1.1.2
  have hEn9 := hW_j1.1.2; have hEn10 := hW_j1.2
  intro hrep; cases hrep with | intro hN h1 => cases h1 with | intro i0 h2 => cases h2 with | intro r hr =>
    have hr_pos : 0 < r := hr.1; have hr_inj := hr.2.1; have hr_eq := hr.2.2
    have h_no_half : forall u0 m0, (u0 = 5 \/ u0 = 8 + k) ->
        (m0 + 2 < r \/ (r <= m0 /\ m0 + 2 < 2 * r)) ->
        Not ((i0 + m0 * 1) % N = (8 * t - 4 + u0) % N) := by
      intro u0 m0 hu0 hhalf hanc
      apply cyclic_no_triple_in_half ht hr_inj hr_eq hag (by rcases hu0 with rfl | rfl <;> omega) hhalf hanc
      intro m1 _ hm1
      let p := (i0 + m1 * 1) % (8 * t + 4 + appendLen ak); have hp : p < 8 * t + 4 + appendLen ak := Nat.mod_lt _ hN
      have hTu0 : j1TripleOk k W u0 = true := by rcases hu0 with rfl | rfl; exact hT5; exact hT8k
      simp only [j1TripleOk, Bool.and_eq_true] at hTu0
      have hs0 := hm1 0 (by omega); have hs1 := hm1 1 (by omega); have hs2 := hm1 2 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hs0 hs1
      have hs0' : buildSeq w t ak (Fin.mk p hp) = W.getD u0 Sym4.a :=
        (buildSeq_idx_eq w t ak (Nat.mod_eq_of_lt hp).symm).trans hs0
      by_cases hint : 1 <= p /\ p + 2 <= l - 2
      . exfalso
        rw [buildSeq_int_eq w t ak _ hint.1 (by omega)] at hs0'
        rw [buildSeq_idx_eq w t ak (b := p + 1) (Nat.mod_eq_of_lt (by omega)),
            buildSeq_int_eq w t ak _ (by omega) (by omega)] at hs1
        rw [buildSeq_idx_eq w t ak (b := p + 2) (Nat.mod_eq_of_lt (by omega)),
            buildSeq_int_eq w t ak _ (by omega) (by omega)] at hs2
        have hnon := hTu0.1
        rw [<- hs0', <- hs1, <- hs2, hw_ab p, hw_ab (p + 1), hw_ab (p + 2)] at hnon
        have hm : p % 4 = 0 \/ p % 4 = 1 \/ p % 4 = 2 \/ p % 4 = 3 := by omega
        rcases hm with h | h | h | h
        all_goals rw [show (p + 1) % 4 = (p % 4 + 1) % 4 by omega,
          show (p + 2) % 4 = (p % 4 + 2) % 4 by omega, h] at hnon; simp at hnon
      . let u := if p = 0 then 8 + k else p - (8 * t - 4)
        have hu_lt : u < k + 18 := by by_cases hp0 : p = 0 <;> simp only [u, hp0, ite_true, ite_false] <;> omega
        have hpos0 : (8 * t - 4 + u) % (8 * t + 4 + appendLen ak) = p := by
          by_cases hp0 : p = 0
          . simp only [u, hp0, ite_true]
            rw [show 8 * t - 4 + (8 + k) = 8 * t + 4 + appendLen ak by omega, Nat.mod_self]
          . simp only [u, hp0, ite_false]
            rw [show 8 * t - 4 + (p - (8 * t - 4)) = p by omega, Nat.mod_eq_of_lt hp]
        have hpos1 : (8 * t - 4 + (u + 1)) % (8 * t + 4 + appendLen ak) = (p + 1) % (8 * t + 4 + appendLen ak) := by
          rw [<- hpos0, mod_step_add]; exact congrArg (fun x => x % (8 * t + 4 + appendLen ak)) (by omega)
        have hpos2 : (8 * t - 4 + (u + 2)) % (8 * t + 4 + appendLen ak) = (p + 2) % (8 * t + 4 + appendLen ak) := by
          rw [<- hpos0, mod_step_add]; exact congrArg (fun x => x % (8 * t + 4 + appendLen ak)) (by omega)
        have hw0 : W.getD u Sym4.a = W.getD u0 Sym4.a :=
          (hag u (by omega)).symm.trans ((buildSeq_idx_eq w t ak hpos0).trans hs0')
        have hw1 : W.getD (u + 1) Sym4.a = W.getD (u0 + 1) Sym4.a :=
          (hag (u + 1) (by omega)).symm.trans ((buildSeq_idx_eq w t ak hpos1).trans hs1)
        have hw2 : W.getD (u + 2) Sym4.a = W.getD (u0 + 2) Sym4.a :=
          (hag (u + 2) (by omega)).symm.trans ((buildSeq_idx_eq w t ak hpos2).trans hs2)
        have hchk := (List.all_eq_true.mp hTu0.2) u (List.mem_range.mpr hu_lt)
        rw [hw0, hw1, hw2] at hchk
        exact hpos0.symm.trans (congrArg (fun x => (8 * t - 4 + x) % N) (by simpa using hchk))
    cases cyclic_hits_seam ht (Or.inl rfl) hw_thue hr_pos hr_eq with
    | intro m_s hms => cases hms with | intro u_s hus =>
      have hex_triple : Exists fun u0 => Exists fun m0 =>
          (u0 = 5 \/ u0 = 8 + k) /\ m0 + 2 < 2 * r /\ (i0 + m0 * 1) % N = (8 * t - 4 + u0) % N := by
        by_cases hL : m_s <= u_s
        . by_cases hR : u_s + (2 * r - 1 - m_s) < k + 20
          . exfalso; let u0 := u_s - m_s
            apply isLinearJThueListBool_sound hW_lin (i := u0) (t := r) (by omega) hr_pos
              (by rw [windowW_length]; omega)
            intro m hm
            have hEq := hr_eq m hm
            rw [buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hus.2.2.2 (u := u0 + m * 1) (by omega)),
                hag _ (by omega),
                buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hus.2.2.2 (u := u0 + (r + m) * 1) (by omega)),
                hag _ (by omega)] at hEq; exact hEq
          . exact Exists.intro (8 + k) (Exists.intro (m_s + (8 + k - u_s))
              (And.intro (Or.inr rfl) (And.intro (by omega) (mod_eq_of_anchor hN hus.2.2.2 (by omega)))))
        . exact Exists.intro 5 (Exists.intro (m_s - (u_s - 5))
            (And.intro (Or.inl rfl) (And.intro (by omega) (mod_eq_of_anchor hN hus.2.2.2 (by omega)))))
      cases hex_triple with | intro u0 htr => cases htr with | intro m0 hm0 =>
        have hnotU : Not (m0 + 2 < r) := fun h => h_no_half u0 m0 hm0.1 (Or.inl h) hm0.2.2
        have hnotV : Not (r <= m0) := fun h => h_no_half u0 m0 hm0.1 (Or.inr (And.intro h hm0.2.1)) hm0.2.2
        have hr_split : r = m0 + 1 \/ r = m0 + 2 := by omega
        rcases hm0.1 with rfl | rfl
        . let uMid := 5 + (r - m0)
          have hExit : j1ExitOk k W uMid = true := by
            rcases hr_split with h | h; rw [show uMid = 6 by omega]; exact hEx6
            rw [show uMid = 7 by omega]; exact hEx7
          have hanc_r : (i0 + r * 1) % N = (8 * t - 4 + uMid) % N := mod_eq_of_anchor hN hm0.2.2 (by omega)
          have hr_bd : uMid + r <= 10 + k := by
            cases Nat.lt_or_ge (10 + k) (uMid + r) with
            | inr hle => exact hle
            | inl hlt =>
              exact False.elim (h_no_half (8 + k) (r + (8 + k - uMid)) (Or.inr rfl)
                (Or.inr (And.intro (by omega) (by omega))) (mod_eq_of_anchor hN hanc_r (by omega)))
          have hr_u_bd : r <= 8 * t - 4 + uMid - 1 := by
            cases Nat.lt_or_ge (8 * t - 4 + uMid - 1) r with
            | inr hle => exact hle
            | inl hlt =>
              exfalso; apply h_no_half (8 + k) (r - (8 * t - 4 + uMid)) (Or.inr rfl) (Or.inl (by omega))
              apply (mod_add_left_cancel_iff hN (8 * t - 4 + uMid) _ _).mp
              rw [show (8 * t - 4 + uMid) + (i0 + (r - (8 * t - 4 + uMid)) * 1) = i0 + r * 1 by omega,
                  show (8 * t - 4 + uMid) + (8 * t - 4 + (8 + k)) = (8 * t - 4 + uMid) + N by omega,
                  Nat.add_mod_right]; exact hanc_r
          have hchk := (List.all_eq_true.mp hExit) r (List.mem_range.mpr (by omega))
          simp only [hr_pos, ite_true, Bool.not_eq_true'] at hchk
          have hall : (List.range r).all (fun m =>
              (sym4IsAB (W.getD (uMid + m) Sym4.a) == decide ((40 + uMid + m - r) % 4 < 2)) &&
              (if r <= uMid + m then W.getD (uMid + m) Sym4.a == W.getD (uMid + m - r) Sym4.a
               else true)) = true := by
            rw [List.all_eq_true]; intro m hm; have hmlt : m < r := List.mem_range.mp hm
            have hu_pos : (i0 + m * 1) % N = 8 * t - 4 + uMid + m - r := by
              have h1' : (i0 + m * 1) % N = (8 * t - 4 + uMid + m - r) % N := by
                apply (mod_add_left_cancel_iff hN (r - m) _ _).mp
                rw [show (r - m) + (i0 + m * 1) = i0 + r * 1 by omega,
                    show (r - m) + (8 * t - 4 + uMid + m - r) = 8 * t - 4 + uMid by omega]; exact hanc_r
              rw [h1', Nat.mod_eq_of_lt (by omega)]
            have hEq := hr_eq m hmlt
            rw [buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hanc_r (m := r + m) (u := uMid + m) (by omega)),
                hag _ (by omega), buildSeq_idx_eq w t ak hu_pos,
                buildSeq_int_eq w t ak _ (by omega) (by omega)] at hEq
            simp only [Bool.and_eq_true, beq_iff_eq]; constructor
            . rw [<- hEq, hw_ab]; have hk15 := appendLen_le_15 ak
              rw [show (8 * t - 4 + uMid + m - r) % 4 = (40 + uMid + m - r) % 4 by omega]
            . by_cases hle : r <= uMid + m
              . simp only [hle, ite_true, beq_iff_eq]
                rw [<- hag (uMid + m - r) (by omega),
                    buildSeq_idx_eq w t ak (b := 8 * t - 4 + uMid + m - r) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                    buildSeq_int_eq w t ak _ (by omega) (by omega), hEq]
              . simp only [hle, ite_false]
          rw [hall] at hchk; cases hchk
        . let uMid := (8 + k) + (r - m0)
          have hEntry : j1EntryOk k W uMid = true := by
            rcases hr_split with h | h; rw [show uMid = 9 + k by omega]; exact hEn9
            rw [show uMid = 10 + k by omega]; exact hEn10
          have hanc_r : (i0 + r * 1) % N = (8 * t - 4 + uMid) % N := mod_eq_of_anchor hN hm0.2.2 (by omega)
          have hr_bd : 6 + r <= uMid := by
            cases Nat.lt_or_ge uMid (6 + r) with
            | inr hle => exact hle
            | inl hlt =>
              exact False.elim (h_no_half 5 (r - (uMid - 5)) (Or.inl rfl) (Or.inl (by omega))
                (mod_eq_of_anchor hN hanc_r (by omega)))
          have hr_v_bd : uMid - (8 + k) + (r - 1) <= l - 2 := by
            cases Nat.lt_or_ge (l - 2) (uMid - (8 + k) + (r - 1)) with
            | inr hle => exact hle
            | inl hlt =>
              exfalso; apply h_no_half 5 (r + (l - 3 - (uMid - (8 + k)))) (Or.inl rfl)
                (Or.inr (And.intro (by omega) (by omega)))
              rw [show (i0 + (r + (l - 3 - (uMid - (8 + k)))) * 1) % N =
                  ((i0 + r * 1) % N + (l - 3 - (uMid - (8 + k)))) % N from by
                  rw [mod_step_add]; exact congrArg (fun x => x % N) (by omega), hanc_r, mod_step_add,
                  show 8 * t - 4 + uMid + (l - 3 - (uMid - (8 + k))) = (8 * t - 4 + 5) + N by omega,
                  Nat.add_mod_right]
          have hchk := (List.all_eq_true.mp hEntry) r (List.mem_range.mpr (by omega))
          simp only [hr_pos, ite_true, Bool.not_eq_true'] at hchk
          have hall : (List.range r).all (fun m =>
              (sym4IsAB (W.getD (uMid - r + m) Sym4.a) == decide ((uMid - (8 + k) + m) % 4 < 2)) &&
              (if uMid + m < k + 20 then W.getD (uMid - r + m) Sym4.a == W.getD (uMid + m) Sym4.a
               else true)) = true := by
            rw [List.all_eq_true]; intro m hm; have hmlt : m < r := List.mem_range.mp hm
            have hv_pos : (i0 + (r + m) * 1) % N = uMid - (8 + k) + m := by
              rw [mod_eq_of_anchor hN hanc_r (u := uMid + m) (by omega),
                  show 8 * t - 4 + (uMid + m) = (uMid - (8 + k) + m) + N by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hEq := hr_eq m hmlt
            rw [buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hanc_r (m := m) (u := uMid - r + m) (by omega)),
                hag _ (by omega), buildSeq_idx_eq w t ak hv_pos,
                buildSeq_int_eq w t ak _ (by omega) (by omega)] at hEq
            simp only [Bool.and_eq_true, beq_iff_eq]; constructor
            . rw [hEq, hw_ab]
            . by_cases hltW : uMid + m < k + 20
              . simp only [hltW, ite_true, beq_iff_eq]
                rw [<- hag (uMid + m) hltW, buildSeq_idx_eq w t ak (b := uMid - (8 + k) + m) (by
                    rw [show 8 * t - 4 + (uMid + m) = (uMid - (8 + k) + m) + N by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]),
                    buildSeq_int_eq w t ak _ (by omega) (by omega), hEq]
              . simp only [hltW, ite_false]
          rw [hall] at hchk; cases hchk

/-- For `t >= 2`, `buildSeq w t ak` has no cyclic `2`-subsequence repetition. -/
theorem buildSeq_no_cyclic2 {w : Nat -> Sym4} {t : Nat} (ht : 2 <= t)
    {ak : AppendKind} {bm1 b1 b2 : Bool}
    (hw_thue : IsKThueInf 2 w)
    (hw_ab : forall p, sym4IsAB (w p) = decide (p % 4 < 2))
    (hag : forall u, u < appendLen ak + 20 ->
      buildSeq w t ak (Fin.mk ((8 * t - 4 + u) % (8 * t + 4 + appendLen ak))
        (Nat.mod_lt _ (by omega))) = (windowW ak bm1 b1 b2).getD u Sym4.a) :
    Not (HasCyclicJRepetition 2 (buildSeq w t ak)) := by
  let k := appendLen ak; let l := 8 * t + 4; let N := l + k; let W := windowW ak bm1 b1 b2
  have hchecks := window64_extract ak bm1 b1 b2
  have hW_lin := hchecks.2.1; have hW_j2 := hchecks.2.2.2
  simp only [windowJ2Check, Bool.and_eq_true] at hW_j2
  have hT3 := hW_j2.1.1.1.1.1.1.1.1.1.1.1; have hT4 := hW_j2.1.1.1.1.1.1.1.1.1.1.2
  have hT7 := hW_j2.1.1.1.1.1.1.1.1.1.2; have hT8 := hW_j2.1.1.1.1.1.1.1.1.2
  have hEx5 := hW_j2.1.1.1.1.1.1.1.2; have hEx6 := hW_j2.1.1.1.1.1.1.2
  have hEx7 := hW_j2.1.1.1.1.1.2; have hEx8 := hW_j2.1.1.1.1.2
  have hEn9 := hW_j2.1.1.1.2; have hEn10 := hW_j2.1.1.2
  have hEn11 := hW_j2.1.2; have hEn12 := hW_j2.2
  intro hrep; cases hrep with | intro hN h1 => cases h1 with | intro i0 h2 => cases h2 with | intro r hr =>
    have hr_pos : 0 < r := hr.1; have hr_inj := hr.2.1; have hr_eq := hr.2.2
    have h_no_half : forall u0 m0, (u0 = 3 \/ u0 = 4 \/ u0 = 7 + k \/ u0 = 8 + k) ->
        (m0 + 2 < r \/ (r <= m0 /\ m0 + 2 < 2 * r)) ->
        Not ((i0 + m0 * 2) % N = (8 * t - 4 + u0) % N) := by
      intro u0 m0 hu0 hhalf hanc
      apply cyclic_no_triple_in_half ht hr_inj hr_eq hag
        (by rcases hu0 with rfl | rfl | rfl | rfl <;> omega) hhalf hanc
      intro m1 _ hm1
      let p := (i0 + m1 * 2) % (8 * t + 4 + appendLen ak); have hp : p < 8 * t + 4 + appendLen ak := Nat.mod_lt _ hN
      have hTu0 : j2TripleOk k W u0 = true := by
        rcases hu0 with rfl | rfl | rfl | rfl; exact hT3; exact hT4; exact hT7; exact hT8
      simp only [j2TripleOk, Bool.and_eq_true] at hTu0
      have hs0 := hm1 0 (by omega); have hs2 := hm1 1 (by omega); have hs4 := hm1 2 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hs0 hs2
      have hs0' : buildSeq w t ak (Fin.mk p hp) = W.getD u0 Sym4.a :=
        (buildSeq_idx_eq w t ak (Nat.mod_eq_of_lt hp).symm).trans hs0
      by_cases hint : 1 <= p /\ p + 4 <= l - 2
      . exfalso
        rw [buildSeq_int_eq w t ak _ hint.1 (by omega)] at hs0'
        rw [buildSeq_idx_eq w t ak (b := p + 2) (Nat.mod_eq_of_lt (by omega)),
            buildSeq_int_eq w t ak _ (by omega) (by omega)] at hs2
        rw [buildSeq_idx_eq w t ak (b := p + 4) (Nat.mod_eq_of_lt (by omega)),
            buildSeq_int_eq w t ak _ (by omega) (by omega)] at hs4
        have hnon := hTu0.1
        rw [<- hs0', <- hs2, <- hs4, hw_ab p, hw_ab (p + 2), hw_ab (p + 4)] at hnon
        have hm : p % 4 = 0 \/ p % 4 = 1 \/ p % 4 = 2 \/ p % 4 = 3 := by omega
        rcases hm with h | h | h | h
        all_goals rw [show (p + 2) % 4 = (p % 4 + 2) % 4 by omega,
          show (p + 4) % 4 = p % 4 by omega, h] at hnon; simp at hnon
      . let u := if p = 0 then 8 + k else p - (8 * t - 4)
        have hu_lt : u < k + 16 := by by_cases hp0 : p = 0 <;> simp only [u, hp0, ite_true, ite_false] <;> omega
        have hpos0 : (8 * t - 4 + u) % (8 * t + 4 + appendLen ak) = p := by
          by_cases hp0 : p = 0
          . simp only [u, hp0, ite_true]
            rw [show 8 * t - 4 + (8 + k) = 8 * t + 4 + appendLen ak by omega, Nat.mod_self]
          . simp only [u, hp0, ite_false]
            rw [show 8 * t - 4 + (p - (8 * t - 4)) = p by omega, Nat.mod_eq_of_lt hp]
        have hpos2 : (8 * t - 4 + (u + 2)) % (8 * t + 4 + appendLen ak) = (p + 2) % (8 * t + 4 + appendLen ak) := by
          rw [<- hpos0, mod_step_add]; exact congrArg (fun x => x % (8 * t + 4 + appendLen ak)) (by omega)
        have hpos4 : (8 * t - 4 + (u + 4)) % (8 * t + 4 + appendLen ak) = (p + 4) % (8 * t + 4 + appendLen ak) := by
          rw [<- hpos0, mod_step_add]; exact congrArg (fun x => x % (8 * t + 4 + appendLen ak)) (by omega)
        have hw0 : W.getD u Sym4.a = W.getD u0 Sym4.a :=
          (hag u (by omega)).symm.trans ((buildSeq_idx_eq w t ak hpos0).trans hs0')
        have hw2 : W.getD (u + 2) Sym4.a = W.getD (u0 + 2) Sym4.a :=
          (hag (u + 2) (by omega)).symm.trans ((buildSeq_idx_eq w t ak hpos2).trans hs2)
        have hw4 : W.getD (u + 4) Sym4.a = W.getD (u0 + 4) Sym4.a :=
          (hag (u + 4) (by omega)).symm.trans ((buildSeq_idx_eq w t ak hpos4).trans hs4)
        have hpar_u : (k % 2 == 1 || u % 2 == u0 % 2) = true := by
          by_cases hk1 : k % 2 = 1
          . simp [hk1]
          . have hNev : N % 2 = 0 := by omega
            have hmp : forall x, (x % N) % 2 = x % 2 := fun x => by
              have hq := (Nat.div_add_mod x N).symm
              have h2' : (N * (x / N)) % 2 = 0 := by rw [Nat.mul_mod, hNev]; simp
              omega
            have hup : u % 2 = p % 2 := by
              by_cases hp0 : p = 0 <;> simp only [u, hp0, ite_true, ite_false] <;> omega
            have hpu : p % 2 = u0 % 2 := by
              have h1' : p % 2 = ((i0 + m0 * 2) % N) % 2 := by simp only [p]; rw [hmp, hmp]; omega
              rw [h1', hanc, hmp]; omega
            simp [hup, hpu]
        have hchk := (List.all_eq_true.mp hTu0.2) u (List.mem_range.mpr hu_lt)
        rw [hpar_u, hw0, hw2, hw4] at hchk
        exact hpos0.symm.trans (congrArg (fun x => (8 * t - 4 + x) % N) (by simpa using hchk))
    cases cyclic_hits_seam ht (Or.inr rfl) hw_thue hr_pos hr_eq with
    | intro m_s hms => cases hms with | intro u_s hus =>
      have hex_triple : Exists fun u0 => Exists fun m0 =>
          (u0 = 3 \/ u0 = 4 \/ u0 = 7 + k \/ u0 = 8 + k) /\ m0 + 2 < 2 * r /\
          (i0 + m0 * 2) % N = (8 * t - 4 + u0) % N := by
        by_cases hL : 2 * m_s <= u_s
        . by_cases hR : u_s + 2 * (2 * r - 1 - m_s) < k + 20
          . exfalso; let u0 := u_s - 2 * m_s
            apply isLinearJThueListBool_sound hW_lin (i := u0) (t := r) (by omega) hr_pos
              (by rw [windowW_length]; omega)
            intro m hm; have hEq := hr_eq m hm
            rw [buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hus.2.2.2 (u := u0 + m * 2) (by omega)),
                hag _ (by omega),
                buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hus.2.2.2 (u := u0 + (r + m) * 2) (by omega)),
                hag _ (by omega)] at hEq; exact hEq
          . by_cases hpar7 : u_s % 2 = (7 + k) % 2
            . exact Exists.intro (7 + k) (Exists.intro (m_s + (7 + k - u_s) / 2)
                (And.intro (Or.inr (Or.inr (Or.inl rfl))) (And.intro (by omega)
                  (mod_eq_of_anchor hN hus.2.2.2 (by omega)))))
            . exact Exists.intro (8 + k) (Exists.intro (m_s + (8 + k - u_s) / 2)
                (And.intro (Or.inr (Or.inr (Or.inr rfl))) (And.intro (by omega)
                  (mod_eq_of_anchor hN hus.2.2.2 (by omega)))))
        . by_cases hodd_u : u_s % 2 = 1
          . exact Exists.intro 3 (Exists.intro (m_s - (u_s - 3) / 2)
              (And.intro (Or.inl rfl) (And.intro (by omega) (mod_eq_of_anchor hN hus.2.2.2 (by omega)))))
          . exact Exists.intro 4 (Exists.intro (m_s - (u_s - 4) / 2)
              (And.intro (Or.inr (Or.inl rfl)) (And.intro (by omega) (mod_eq_of_anchor hN hus.2.2.2 (by omega)))))
      cases hex_triple with | intro u0 htr => cases htr with | intro m0 hm0 =>
        have hnotU : Not (m0 + 2 < r) := fun h => h_no_half u0 m0 hm0.1 (Or.inl h) hm0.2.2
        have hnotV : Not (r <= m0) := fun h => h_no_half u0 m0 hm0.1 (Or.inr (And.intro h hm0.2.1)) hm0.2.2
        have hr_split : r = m0 + 1 \/ r = m0 + 2 := by omega
        have h_ee : (u0 = 3 \/ u0 = 4) \/ (u0 = 7 + k \/ u0 = 8 + k) := by
          rcases hm0.1 with h | h | h | h
          exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)
          exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
        rcases h_ee with hexit | hentry
        . let uMid := u0 + 2 * (r - m0)
          let vMax := if uMid % 2 == (7 + k) % 2 then 9 + k else 10 + k
          have huMid_rng : 5 <= uMid /\ uMid <= 8 := by
            rcases hexit with rfl | rfl <;> rcases hr_split with h | h <;> omega
          have hExit : j2ExitOk k W uMid = true := by
            have hc : uMid = 5 \/ uMid = 6 \/ uMid = 7 \/ uMid = 8 := by omega
            rcases hc with h | h | h | h <;> rw [h]; exact hEx5; exact hEx6; exact hEx7; exact hEx8
          have hanc_r : (i0 + r * 2) % N = (8 * t - 4 + uMid) % N := mod_eq_of_anchor hN hm0.2.2 (by omega)
          have hv_bd : uMid + 2 * (r - 1) <= vMax := by
            by_cases hpar : uMid % 2 = (7 + k) % 2
            . rw [show vMax = 9 + k by simp [vMax, hpar]]
              cases Nat.lt_or_ge (9 + k) (uMid + 2 * (r - 1)) with
              | inr hle => exact hle
              | inl hlt =>
                exact False.elim (h_no_half (7 + k) (r + (7 + k - uMid) / 2)
                  (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (And.intro (by omega) (by omega)))
                  (mod_eq_of_anchor hN hanc_r (by omega)))
            . rw [show vMax = 10 + k by simp [vMax, hpar]]
              cases Nat.lt_or_ge (10 + k) (uMid + 2 * (r - 1)) with
              | inr hle => exact hle
              | inl hlt =>
                exact False.elim (h_no_half (8 + k) (r + (8 + k - uMid) / 2)
                  (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (And.intro (by omega) (by omega)))
                  (mod_eq_of_anchor hN hanc_r (by omega)))
          have hu_bd : 2 * r <= 8 * t - 4 + uMid - 1 := by
            cases Nat.lt_or_ge (8 * t - 4 + uMid - 1) (2 * r) with
            | inr hle => exact hle
            | inl hlt =>
              exfalso; let pEnd := 8 * t - 4 + uMid - 2
              by_cases hpOdd : pEnd % 2 = 1
              . apply h_no_half (7 + k) (r - 1 - (pEnd + 1) / 2)
                  (Or.inr (Or.inr (Or.inl rfl))) (Or.inl (by omega))
                apply (mod_add_left_cancel_iff hN (2 * ((pEnd + 1) / 2) + 2) _ _).mp
                rw [show (2 * ((pEnd + 1) / 2) + 2) + (i0 + (r - 1 - (pEnd + 1) / 2) * 2) =
                      i0 + r * 2 by omega,
                    show (2 * ((pEnd + 1) / 2) + 2) + (8 * t - 4 + (7 + k)) =
                      (8 * t - 4 + uMid) + N by omega, Nat.add_mod_right]; exact hanc_r
              . apply h_no_half (8 + k) (r - 1 - pEnd / 2)
                  (Or.inr (Or.inr (Or.inr rfl))) (Or.inl (by omega))
                apply (mod_add_left_cancel_iff hN (2 * (pEnd / 2) + 2) _ _).mp
                rw [show (2 * (pEnd / 2) + 2) + (i0 + (r - 1 - pEnd / 2) * 2) = i0 + r * 2 by omega,
                    show (2 * (pEnd / 2) + 2) + (8 * t - 4 + (8 + k)) =
                      (8 * t - 4 + uMid) + N by omega, Nat.add_mod_right]; exact hanc_r
          have hvMax_le : vMax <= 10 + k := by by_cases h : uMid % 2 = (7 + k) % 2 <;> simp [vMax, h]
          dsimp only [j2ExitOk] at hExit
          have hchk := (List.all_eq_true.mp hExit) r (List.mem_range.mpr (by omega))
          have hcond : (decide (0 < r) &&
              decide (uMid + 2 * (r - 1) <=
                (if (uMid % 2 == (7 + k) % 2) = true then 9 + k else 10 + k))) = true := by
            simpa [vMax] using And.intro hr_pos hv_bd
          simp only [hcond, ite_true, Bool.not_eq_true'] at hchk
          have hall : (List.range r).all (fun m =>
              (sym4IsAB (W.getD (uMid + 2 * m) Sym4.a) ==
                decide ((40 + uMid + 2 * m - 2 * r) % 4 < 2)) &&
              (if 2 * r <= uMid + 2 * m then
                W.getD (uMid + 2 * m) Sym4.a == W.getD (uMid + 2 * m - 2 * r) Sym4.a
               else true)) = true := by
            rw [List.all_eq_true]; intro m hm; have hmlt : m < r := List.mem_range.mp hm
            have hu_pos : (i0 + m * 2) % N = 8 * t - 4 + uMid + 2 * m - 2 * r := by
              have h1' : (i0 + m * 2) % N = (8 * t - 4 + uMid + 2 * m - 2 * r) % N := by
                apply (mod_add_left_cancel_iff hN (2 * (r - m)) _ _).mp
                rw [show 2 * (r - m) + (i0 + m * 2) = i0 + r * 2 by omega,
                    show 2 * (r - m) + (8 * t - 4 + uMid + 2 * m - 2 * r) = 8 * t - 4 + uMid by omega]
                exact hanc_r
              rw [h1', Nat.mod_eq_of_lt (by omega)]
            have hEq := hr_eq m hmlt
            rw [buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hanc_r (m := r + m) (u := uMid + 2 * m) (by omega)),
                hag _ (by omega), buildSeq_idx_eq w t ak hu_pos,
                buildSeq_int_eq w t ak _ (by omega) (by omega)] at hEq
            simp only [Bool.and_eq_true, beq_iff_eq]; constructor
            . rw [<- hEq, hw_ab]; have hk15 := appendLen_le_15 ak
              rw [show (8 * t - 4 + uMid + 2 * m - 2 * r) % 4 = (40 + uMid + 2 * m - 2 * r) % 4 by omega]
            . by_cases hle : 2 * r <= uMid + 2 * m
              . simp only [hle, ite_true, beq_iff_eq]
                rw [<- hag (uMid + 2 * m - 2 * r) (by omega),
                    buildSeq_idx_eq w t ak (b := 8 * t - 4 + uMid + 2 * m - 2 * r)
                      (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                    buildSeq_int_eq w t ak _ (by omega) (by omega), hEq]
              . simp only [hle, ite_false]
          rw [hall] at hchk; cases hchk
        . let uMid := u0 + 2 * (r - m0); let uMin := if uMid % 2 == 1 then 5 else 6
          have huMid_rng : 9 + k <= uMid /\ uMid <= 12 + k := by
            rcases hentry with rfl | rfl <;> rcases hr_split with h | h <;> omega
          have hEntry : j2EntryOk k W uMid = true := by
            have hc : uMid = 9 + k \/ uMid = 10 + k \/ uMid = 11 + k \/ uMid = 12 + k := by omega
            rcases hc with h | h | h | h <;> rw [h]; exact hEn9; exact hEn10; exact hEn11; exact hEn12
          have hanc_r : (i0 + r * 2) % N = (8 * t - 4 + uMid) % N := mod_eq_of_anchor hN hm0.2.2 (by omega)
          have hu_bd : uMin + 2 * r <= uMid := by
            by_cases hodd : uMid % 2 = 1
            . rw [show uMin = 5 by simp [uMin, hodd]]
              cases Nat.lt_or_ge uMid (5 + 2 * r) with
              | inr hle => exact hle
              | inl hlt =>
                exact False.elim (h_no_half 3 (r - (uMid - 3) / 2) (Or.inl rfl) (Or.inl (by omega))
                  (mod_eq_of_anchor hN hanc_r (by omega)))
            . rw [show uMin = 6 by simp [uMin, hodd]]
              cases Nat.lt_or_ge uMid (6 + 2 * r) with
              | inr hle => exact hle
              | inl hlt =>
                exact False.elim (h_no_half 4 (r - (uMid - 4) / 2) (Or.inr (Or.inl rfl))
                  (Or.inl (by omega)) (mod_eq_of_anchor hN hanc_r (by omega)))
          have hv_bd : uMid - (8 + k) + 2 * (r - 1) <= l - 2 := by
            cases Nat.lt_or_ge (l - 2) (uMid - (8 + k) + 2 * (r - 1)) with
            | inr hle => exact hle
            | inl hlt =>
              exfalso; let pSt := uMid - (8 + k)
              by_cases hpOdd : pSt % 2 = 1
              . apply h_no_half 3 (r + (l - 5 - pSt) / 2) (Or.inl rfl)
                  (Or.inr (And.intro (by omega) (by omega)))
                rw [show (i0 + (r + (l - 5 - pSt) / 2) * 2) % N =
                    ((i0 + r * 2) % N + 2 * ((l - 5 - pSt) / 2)) % N from by
                    rw [mod_step_add]; exact congrArg (fun x => x % N) (by omega), hanc_r, mod_step_add,
                    show 8 * t - 4 + uMid + 2 * ((l - 5 - pSt) / 2) = (8 * t - 4 + 3) + N by omega,
                    Nat.add_mod_right]
              . apply h_no_half 4 (r + (l - 4 - pSt) / 2) (Or.inr (Or.inl rfl))
                  (Or.inr (And.intro (by omega) (by omega)))
                rw [show (i0 + (r + (l - 4 - pSt) / 2) * 2) % N =
                    ((i0 + r * 2) % N + 2 * ((l - 4 - pSt) / 2)) % N from by
                    rw [mod_step_add]; exact congrArg (fun x => x % N) (by omega), hanc_r, mod_step_add,
                    show 8 * t - 4 + uMid + 2 * ((l - 4 - pSt) / 2) = (8 * t - 4 + 4) + N by omega,
                    Nat.add_mod_right]
          have huMin_ge : 5 <= uMin := by by_cases h : uMid % 2 = 1 <;> simp [uMin, h]
          dsimp only [j2EntryOk] at hEntry
          have hchk := (List.all_eq_true.mp hEntry) r (List.mem_range.mpr (by omega))
          have hcond : (decide (0 < r) &&
              decide ((if (uMid % 2 == 1) = true then 5 else 6) + 2 * r <= uMid)) = true := by
            simpa [uMin] using And.intro hr_pos hu_bd
          simp only [hcond, ite_true, Bool.not_eq_true'] at hchk
          have hall : (List.range r).all (fun m =>
              (sym4IsAB (W.getD (uMid - 2 * r + 2 * m) Sym4.a) ==
                decide ((uMid - (8 + k) + 2 * m) % 4 < 2)) &&
              (if uMid + 2 * m < k + 20 then
                W.getD (uMid - 2 * r + 2 * m) Sym4.a == W.getD (uMid + 2 * m) Sym4.a
               else true)) = true := by
            rw [List.all_eq_true]; intro m hm; have hmlt : m < r := List.mem_range.mp hm
            have hv_pos : (i0 + (r + m) * 2) % N = uMid - (8 + k) + 2 * m := by
              rw [mod_eq_of_anchor hN hanc_r (u := uMid + 2 * m) (by omega),
                  show 8 * t - 4 + (uMid + 2 * m) = (uMid - (8 + k) + 2 * m) + N by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hEq := hr_eq m hmlt
            rw [buildSeq_idx_eq w t ak (mod_eq_of_anchor hN hanc_r (m := m) (u := uMid - 2 * r + 2 * m) (by omega)),
                hag _ (by omega), buildSeq_idx_eq w t ak hv_pos,
                buildSeq_int_eq w t ak _ (by omega) (by omega)] at hEq
            simp only [Bool.and_eq_true, beq_iff_eq]; constructor
            . rw [hEq, hw_ab]
            . by_cases hltW : uMid + 2 * m < k + 20
              . simp only [hltW, ite_true, beq_iff_eq]
                rw [<- hag (uMid + 2 * m) hltW, buildSeq_idx_eq w t ak (b := uMid - (8 + k) + 2 * m) (by
                    rw [show 8 * t - 4 + (uMid + 2 * m) = (uMid - (8 + k) + 2 * m) + N by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]),
                    buildSeq_int_eq w t ak _ (by omega) (by omega), hEq]
              . simp only [hltW, ite_false]
          rw [hall] at hchk; cases hchk

/-- Repaired constructive cyclic `2`-Thue sequence of length `8 * t + 4 + appendLen ak` for
every `t >= 1` and every `ak : AppendKind` (using certified `A_15'`). -/
theorem theorem13_constructed_len (t : Nat) (ht : 1 <= t) (ak : AppendKind) :
    Exists fun w : Fin (8 * t + 4 + appendLen ak) -> Fin 4 => IsCyclicKThueFin 2 w := by
  cases Nat.lt_or_ge t 2 with
  | inl ht1 =>
    have ht_eq : t = 1 := (by omega); subst ht_eq
    have hcyc := (isCyclic2ThueListBool_eq_iff Sym4.a (t1Word ak false)).mp (t1_all_cyclic2Thue ak false)
    have hlen : (t1Word ak false).length = 8 * 1 + 4 + appendLen ak := t1Word_length ak false
    refine Exists.intro (fun i => sym4ToFin (listToFin (t1Word ak false) (Fin.mk i.val (by omega)))) ?_
    apply isCyclicKThueFin_comp_inj sym4ToFin_inj; intro j hj1 hj2 hrep; apply hcyc j hj1 hj2
    cases hrep with | intro hn h1 => cases h1 with | intro i h2 => cases h2 with | intro r hr =>
      refine Exists.intro (by omega) (Exists.intro i (Exists.intro r (And.intro hr.1 (And.intro ?_ ?_))))
      . intro a b ha hb hmod; rw [hlen] at hmod; exact hr.2.1 a b ha hb hmod
      . intro m hm
        have hm1 : (i + m * j) % (8 * 1 + 4 + appendLen ak) < (t1Word ak false).length := by
          rw [hlen]; exact Nat.mod_lt _ hn
        have hm2 : (i + (r + m) * j) % (8 * 1 + 4 + appendLen ak) < (t1Word ak false).length := by
          rw [hlen]; exact Nat.mod_lt _ hn
        rw [show Fin.mk ((i + m * j) % (t1Word ak false).length) (Nat.mod_lt _ (by omega)) =
            Fin.mk ((i + m * j) % (8 * 1 + 4 + appendLen ak)) hm1 from Fin.ext (by simp [hlen]),
            show Fin.mk ((i + (r + m) * j) % (t1Word ak false).length) (Nat.mod_lt _ (by omega)) =
            Fin.mk ((i + (r + m) * j) % (8 * 1 + 4 + appendLen ak)) hm2 from Fin.ext (by simp [hlen])]
        exact hr.2.2 m hm
  | inr ht2 =>
    cases exists_normalized_base t ht with | intro w hw =>
      cases hw.2.2.2.2.1 with | intro bm1 hbm1 =>
      cases hw.2.2.2.2.2.1 with | intro b1 hb1 =>
      cases hw.2.2.2.2.2.2 with | intro b2 hb2 =>
        have hag : forall u, u < appendLen ak + 20 ->
            buildSeq w t ak (Fin.mk ((8 * t - 4 + u) % (8 * t + 4 + appendLen ak))
              (Nat.mod_lt _ (by omega))) = (windowW ak bm1 b1 b2).getD u Sym4.a :=
          fun u hu => buildSeq_agrees_windowW ht2 hw.2.2.1 hw.2.2.2.1 hbm1 hb1 hb2 hu
        refine Exists.intro (fun i => sym4ToFin (buildSeq w t ak i))
          (isCyclicKThueFin_comp_inj sym4ToFin_inj fun j hj1 hj2 => ?_)
        rcases (show j = 1 \/ j = 2 by omega) with rfl | rfl
        . exact buildSeq_no_cyclic1 ht2 hw.1 hw.2.1 hag
        . exact buildSeq_no_cyclic2 ht2 hw.1 hw.2.1 hag

/-- **Repaired Theorem 13**: for every length `l >= 4` with `l not in {5, 7, 11}`, there exists a
`4`-symbol cyclic `2`-Thue sequence of length `l`. -/
theorem theorem13_cyclic2Thue {l : Nat} (hl4 : 4 <= l)
    (hne5 : Not (l = 5)) (hne7 : Not (l = 7)) (hne11 : Not (l = 11)) :
    Exists fun w : Fin l -> Fin 4 => IsCyclicKThueFin 2 w := by
  have hcast : forall m, m = l -> (Exists fun w : Fin m -> Fin 4 => IsCyclicKThueFin 2 w) ->
      (Exists fun w : Fin l -> Fin 4 => IsCyclicKThueFin 2 w) := fun m hm hex => by subst hm; exact hex
  have hgo : forall t ak, 1 <= t -> 8 * t + 4 + appendLen ak = l ->
      Exists fun w : Fin l -> Fin 4 => IsCyclicKThueFin 2 w :=
    fun t ak ht hm => hcast _ hm (theorem13_constructed_len t ht ak)
  rcases (show l % 8 = 0 \/ l % 8 = 1 \/ l % 8 = 2 \/ l % 8 = 3 \/
      l % 8 = 4 \/ l % 8 = 5 \/ l % 8 = 6 \/ l % 8 = 7 by omega) with
      hm | hm | hm | hm | hm | hm | hm | hm
  . by_cases h8 : l = 8; . exact hcast 8 h8.symm table1_len8
    exact hgo (l / 8 - 1) AppendKind.k4 (by omega) (by change 8 * (l / 8 - 1) + 4 + 4 = l; omega)
  . by_cases h9 : l = 9; . exact hcast 9 h9.symm table1_len9
    by_cases h17 : l = 17; . exact hcast 17 h17.symm table1_len17
    exact hgo (l / 8 - 2) AppendKind.k13 (by omega) (by change 8 * (l / 8 - 2) + 4 + 13 = l; omega)
  . by_cases h10 : l = 10; . exact hcast 10 h10.symm table1_len10
    by_cases h18 : l = 18; . exact hcast 18 h18.symm table1_len18
    exact hgo (l / 8 - 2) AppendKind.k14 (by omega) (by change 8 * (l / 8 - 2) + 4 + 14 = l; omega)
  . by_cases h19 : l = 19; . exact hcast 19 h19.symm table1_len19
    exact hgo (l / 8 - 2) AppendKind.k15 (by omega) (by change 8 * (l / 8 - 2) + 4 + 15 = l; omega)
  . by_cases h4 : l = 4; . exact hcast 4 h4.symm table1_len4
    exact hgo (l / 8) AppendKind.k0 (by omega) (by change 8 * (l / 8) + 4 + 0 = l; omega)
  . by_cases h13 : l = 13; . exact hcast 13 h13.symm table1_len13
    exact hgo (l / 8 - 1) AppendKind.k9 (by omega) (by change 8 * (l / 8 - 1) + 4 + 9 = l; omega)
  . by_cases h6 : l = 6; . exact hcast 6 h6.symm table1_len6
    by_cases h14 : l = 14; . exact hcast 14 h14.symm table1_len14
    exact hgo (l / 8 - 1) AppendKind.k10 (by omega) (by change 8 * (l / 8 - 1) + 4 + 10 = l; omega)
  . by_cases h15 : l = 15; . exact hcast 15 h15.symm table1_len15
    exact hgo (l / 8 - 1) AppendKind.k11 (by omega) (by change 8 * (l / 8 - 1) + 4 + 11 = l; omega)

/-- The paper's original `A_15 = cbadbcadcabcdba` block from Figure 4 (used in NC3). -/
def origPaperA15 : List Sym4 :=
  [Sym4.c, Sym4.b, Sym4.a, Sym4.d, Sym4.b, Sym4.c, Sym4.a, Sym4.d,
   Sym4.c, Sym4.a, Sym4.b, Sym4.c, Sym4.d, Sym4.b, Sym4.a]

/-- Concrete `t = 3` (`l = 28`) word `BADCDAB` with `origPaperA15` appended (length `43`),
certifying that the paper's original `A_15` fails cyclic `2`-Thue. -/
def nc3BadWord : List Sym4 :=
  [Sym4.c, Sym4.b, Sym4.d, Sym4.c, Sym4.a, Sym4.b, Sym4.c, Sym4.d,
   Sym4.b, Sym4.a, Sym4.d, Sym4.c, Sym4.b, Sym4.a, Sym4.c, Sym4.d,
   Sym4.b, Sym4.a, Sym4.d, Sym4.c, Sym4.a, Sym4.b, Sym4.c, Sym4.d,
   Sym4.a, Sym4.b, Sym4.d, Sym4.a] ++ origPaperA15

/-- **Negative Control NC3**: the concrete `t = 3` length-`43` construction `BADCDAB` with the
paper's original `A_15 = cbadbcadcabcdba` is NOT cyclic `2`-Thue (it contains the length-`10`
square `(c d a c b)^2` in its cyclic `2`-subsequence starting at index `33`, i.e. offset `16` from
index `1`). -/
theorem nc3_orig_A15_fails_BADCDAB :
    nc3BadWord.length = 43 /\ Not (IsCyclicKThueFin 2 (listToFin nc3BadWord)) := by
  refine And.intro rfl fun hcyc => ?_
  have htrue := (isCyclic2ThueListBool_eq_iff Sym4.a nc3BadWord).mpr hcyc
  have hfalse : isCyclic2ThueListBool Sym4.a nc3BadWord = false := by decide
  rw [hfalse] at htrue; cases htrue

/-- **Negative Control NC4**: refutes the paper's page-10 claim that `bc` in `A_13` is immediately
followed by a different symbol than `bc` at 1-indexed `(2, 4)` of `S_13^c` when `B_1 = bacd`.
At 0-indexed `(2, 4, 6)` of `A_13 = cdbacbadbcdba` and `(1, 3, 5)` of `cbdc ++ bacd`, BOTH triples
equal `(b, c, a)`, diverging only one step later (`b` vs. `d` at indices `8` vs. `7`). -/
theorem nc4_line436_A13_bc_followed_by_a :
    let a13 := appendWord AppendKind.k13
    let pref := [Sym4.c, Sym4.b, Sym4.d, Sym4.c] ++ blockChoiceOpp true
    a13.getD 2 Sym4.a = Sym4.b /\ a13.getD 4 Sym4.a = Sym4.c /\ a13.getD 6 Sym4.a = Sym4.a /\
    pref.getD 1 Sym4.a = Sym4.b /\ pref.getD 3 Sym4.a = Sym4.c /\ pref.getD 5 Sym4.a = Sym4.a /\
    a13.getD 8 Sym4.a = Sym4.b /\ pref.getD 7 Sym4.a = Sym4.d := by
  decide

end PNP.KranjcLMS15CyclicTwoThueTheorem
