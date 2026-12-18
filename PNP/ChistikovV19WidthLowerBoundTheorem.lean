/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ChistikovV19FactorRecurCore

/-!
# Width Lower Bound Theorem for Stretched-Tree Dyck Words (Lemma 3 and Theorem 4)

This module (`M2b`) completes the Dyck re-pairing width lower bound of Dmitry Chistikov and Mikhail
Vyalyi, *"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*, pp. 312-326,
`doi:10.1145/3373718.3394752`; full 54-page proof version `arXiv:1904.08402v1`), with zero direct
Mathlib imports on top of `PNP.ChistikovV19FactorRecurCore`:

1. **Crossing-Depth Isolation and Repaired `Lemma 3` (`Section 1`):**
   - Traversal-index inversion (`wordIdxPos`), crossing-depth count bounded by `maxHeight`
     (`crossDepth_card_le_height`), crossing-free block isolation via pigeonhole over `8 * H * k + 1`
     blocks, and the unconditional and main factor-length recurrences
     (`lemma3_unconditional_recurrence`, `lemma3_main_length`).
2. **Stretched-Tree Dyck Words (`wordX`, `wordZ`, `wordY`), `Claim 26`, `Facts 1-3`, and Pure-`Nat`
   `Claims 27-30` (`Section 2`):**
   - Inductive stretched-tree Dyck words `wordX`, complete-binary-tree words `wordZ`, and
     two-parameter stretched words `wordY`, together with exact height, suffix/factor structure, and
     pure-`Nat` bounds on `minMinusRun` (`phi`) and `minRiseDist` (`psi`).
3. **Pure-`Nat` `Theorem 4` Width Lower Bounds (`Section 3`):**
   - Unconditional recurrences and closed-form upper bounds on `maxFactorWidthLen` for `wordY` and
     `wordZ`, yielding the concrete lower bounds `ell / 5 <= wordWidth (wordYHard ell)` and
     `ell / 4 <= wordWidth (wordYHard ell) + 1` for all `ell >= 128`, as well as
     `Nat.log 2 n / (8 * Nat.log 2 (Nat.log 2 n)) <= wordWidth (wordZ n)` for all `n >= 2 ^ 64`.
-/

set_option autoImplicit false

namespace PNP.ChistikovV19WidthLowerBoundTheorem

open PNP.ChistikovV19RepairingCore
open PNP.ChistikovV19TreeDerivCore
open PNP.ChistikovV19FactorRecurCore

/-! ## Section 1: Crossing-Depth Isolation and Repaired `Lemma 3` (`main-length`) -/

private theorem foldl_max_ge_init'' {alpha : Type} (f : alpha -> Nat) (xs : List alpha) (acc : Nat) :
    acc <= xs.foldl (fun a x => max a (f x)) acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left acc (f x)) (ih (max acc (f x)))

private theorem foldl_max_mem'' {alpha : Type} {f : alpha -> Nat} {xs : List alpha} {x : alpha}
    {acc : Nat} (hx : Membership.mem xs x) :
    f x <= xs.foldl (fun a y => max a (f y)) acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    . exact le_trans (le_max_right acc (f x)) (foldl_max_ge_init'' f ys (max acc (f x)))
    . exact ih hys

private def wordIdxPos {alpha beta : Type} (f : alpha -> Option beta) :
    List alpha -> Nat -> Nat
  | [], _ => 0
  | _, 0 => 0
  | x :: xs, m + 1 =>
    match f x with
    | none => 1 + wordIdxPos f xs (m + 1)
    | some _ => 1 + wordIdxPos f xs m

private theorem wordIdxPos_le {alpha beta : Type} (f : alpha -> Option beta) :
    forall (xs : List alpha) (m : Nat), wordIdxPos f xs m <= xs.length
  | [], _ => le_rfl
  | _ :: _, 0 => Nat.zero_le _
  | x :: xs, m + 1 => by
    simp only [wordIdxPos, List.length_cons]
    cases f x with
    | none =>
      have := wordIdxPos_le f xs (m + 1)
      linarith
    | some _ =>
      have := wordIdxPos_le f xs m
      linarith

private theorem wordIdxPos_take_filterMap {alpha beta : Type} (f : alpha -> Option beta) :
    forall (xs : List alpha) (m : Nat), m <= (xs.filterMap f).length ->
      (xs.take (wordIdxPos f xs m)).filterMap f = (xs.filterMap f).take m
  | [], m, hm => by
    simp at hm
    subst hm
    rfl
  | _ :: _, 0, _ => rfl
  | x :: xs, m + 1, hm => by
    simp only [List.filterMap_cons] at hm
    simp only [wordIdxPos, List.filterMap_cons]
    cases hfx : f x with
    | none =>
      rw [hfx] at hm
      dsimp only []
      rw [Nat.add_comm 1 _, List.take_succ_cons, List.filterMap_cons, hfx]
      exact wordIdxPos_take_filterMap f xs (m + 1) hm
    | some b =>
      rw [hfx, List.length_cons] at hm
      dsimp only []
      rw [Nat.add_comm 1 _, List.take_succ_cons, List.filterMap_cons, hfx, List.take_succ_cons]
      dsimp only []
      congr 1
      exact wordIdxPos_take_filterMap f xs m (Nat.le_of_succ_le_succ hm)

private theorem wordIdxPos_mono {alpha beta : Type} (f : alpha -> Option beta) :
    forall (xs : List alpha) (m1 m2 : Nat), m1 <= m2 -> wordIdxPos f xs m1 <= wordIdxPos f xs m2
  | [], _, _, _ => le_rfl
  | _ :: _, 0, _, _ => Nat.zero_le _
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, m1 + 1, m2 + 1, h => by
    simp only [wordIdxPos]
    cases f x with
    | none =>
      have := wordIdxPos_mono f xs (m1 + 1) (m2 + 1) h
      linarith
    | some _ =>
      have := wordIdxPos_mono f xs m1 m2 (Nat.le_of_succ_le_succ h)
      linarith

private theorem wordIdxPos_strict {alpha beta : Type} (f : alpha -> Option beta) :
    forall (xs : List alpha) (m1 m2 : Nat), m1 < m2 -> m2 <= (xs.filterMap f).length ->
      wordIdxPos f xs m1 < wordIdxPos f xs m2
  | [], _, _, h1, h2 => by
    simp at h2
    linarith
  | _ :: _, 0, _ + 1, _, _ => by
    simp only [wordIdxPos]
    cases f _ with
    | none => linarith
    | some _ => linarith
  | _ :: _, _ + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: xs, m1 + 1, m2 + 1, h1, h2 => by
    simp only [List.filterMap_cons] at h2
    simp only [wordIdxPos]
    cases hfx : f x with
    | none =>
      rw [hfx] at h2
      have := wordIdxPos_strict f xs (m1 + 1) (m2 + 1) h1 h2
      linarith
    | some _ =>
      rw [hfx, List.length_cons] at h2
      have := wordIdxPos_strict f xs m1 m2 (Nat.lt_of_succ_lt_succ h1) (Nat.le_of_succ_le_succ h2)
      linarith

private theorem wordIdxPos_slice_filterMap {alpha beta : Type} (f : alpha -> Option beta)
    (xs : List alpha) {a b : Nat} (hab : a <= b) (hb : b <= (xs.filterMap f).length) :
    ((xs.drop (wordIdxPos f xs a)).take (wordIdxPos f xs b - wordIdxPos f xs a)).filterMap f =
      ((xs.filterMap f).drop a).take (b - a) := by
  have hpq := wordIdxPos_mono f xs a b hab
  have hq := wordIdxPos_le f xs b
  have h1 : xs.take (wordIdxPos f xs b) =
      xs.take (wordIdxPos f xs a) ++
        (xs.drop (wordIdxPos f xs a)).take (wordIdxPos f xs b - wordIdxPos f xs a) := by
    have ha := List.take_append_drop (wordIdxPos f xs a) xs
    have ht := congrArg (List.take (wordIdxPos f xs b)) ha
    rw [List.take_append, List.take_take, min_eq_right hpq, List.length_take,
      min_eq_left (le_trans hpq hq)] at ht
    exact ht.symm
  have h2 : (xs.filterMap f).take b =
      (xs.filterMap f).take a ++ ((xs.filterMap f).drop a).take (b - a) := by
    have ha := List.take_append_drop a (xs.filterMap f)
    have ht := congrArg (List.take b) ha
    rw [List.take_append, List.take_take, min_eq_right hab, List.length_take,
      min_eq_left (le_trans hab hb)] at ht
    exact ht.symm
  have h3 := congrArg (List.filterMap f) h1
  rw [List.filterMap_append, wordIdxPos_take_filterMap f xs b hb,
    wordIdxPos_take_filterMap f xs a (le_trans hab hb), h2] at h3
  exact (List.append_cancel_left h3).symm

private theorem sliceList_split (T : BinTree) {a b c : Nat} (hab : a <= b) (hbc : b <= c)
    (hc : c <= (traversal T).length) :
    sliceList T a c = sliceList T a b ++ sliceList T b c := by
  unfold sliceList
  have hba : b - a + a = b := Nat.sub_add_cancel hab
  have hca : c - a + a = c := Nat.sub_add_cancel (le_trans hab hbc)
  have hcb : c - b + b = c := Nat.sub_add_cancel hbc
  have hTa : (traversal T).length - a + a = (traversal T).length :=
    Nat.sub_add_cancel (le_trans (le_trans hab hbc) hc)
  have ha := List.take_append_drop (b - a) ((traversal T).drop a)
  have ht := congrArg (List.take (c - a)) ha
  rw [List.take_append, List.take_take, min_eq_right (by linarith), List.length_take,
    List.length_drop, min_eq_left (by linarith), List.drop_drop,
    show a + (b - a) = b by linarith,
    show c - a - (b - a) = c - b by
      have := Nat.sub_add_cancel (by linarith : b - a <= c - a)
      linarith] at ht
  exact ht.symm

private theorem traversal_split_at (T : BinTree) (i : Nat) :
    traversal T = sliceList T 0 i ++ sliceList T i (traversal T).length := by
  have h1 : sliceList T 0 i = (traversal T).take i := by
    unfold sliceList
    rw [List.drop_zero, Nat.sub_zero]
  have h2 : sliceList T i (traversal T).length = (traversal T).drop i := by
    unfold sliceList
    exact List.take_of_length_le (by rw [List.length_drop])
  rw [h1, h2]
  exact (List.take_append_drop i (traversal T)).symm

private theorem crossDepth_card_le_height (T : BinTree) (d : TreeDeriv T) {i : Nat}
    (_hi : i <= (traversal T).length) :
    open Classical in
    ((List.range' 0 (maxTreeDepth T + 1)).filter
      (fun t => decide (Not (DepthNotCrossedAt T d i t)))).length <=
      maxHeight (derivWord T d) := by
  classical
  let D := maxTreeDepth T + 1
  have hpref : forall t : Nat,
      ((sliceList T 0 i).filter (fun p => p.1.length == t)).filterMap d.val = [] \/
      ((sliceList T 0 i).filter (fun p => p.1.length == t)).filterMap d.val = [true] \/
      ((sliceList T 0 i).filter (fun p => p.1.length == t)).filterMap d.val = [true, false] := by
    intro t
    have hsplit : traversal T = sliceList T 0 i ++ sliceList T i (traversal T).length :=
      traversal_split_at T i
    have htot := d.depth_valid t
    rw [hsplit, List.filter_append, List.filterMap_append] at htot
    generalize ((sliceList T 0 i).filter (fun p => p.1.length == t)).filterMap d.val = A at htot
    generalize ((sliceList T i (traversal T).length).filter (fun p => p.1.length == t)).filterMap
      d.val = B at htot
    rcases htot with h0 | htf
    . left
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact List.eq_nil_of_length_eq_zero (by linarith)
    . cases A with
      | nil => left; rfl
      | cons a1 as1 =>
        cases as1 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at htf
          right; left; rw [htf.1]
        | cons a2 as2 =>
          simp only [List.cons_append, List.cons.injEq] at htf
          have hnil : as2 = [] := by
            have hl := congrArg List.length htf.2.2
            simp only [List.length_append, List.length_nil] at hl
            exact List.eq_nil_of_length_eq_zero (by linarith)
          right; right; rw [htf.1, htf.2.1, hnil]
  have hfilAll : (sliceList T 0 i).filter (fun x => decide (0 <= x.1.length /\ x.1.length < 0 + D)) =
      sliceList T 0 i := by
    rw [List.filter_eq_self]
    intro p hp
    have hmemT : Membership.mem (traversal T) p := by
      have hsub : List.Sublist (sliceList T 0 i) (traversal T) :=
        (List.take_sublist _ _).trans (List.drop_sublist _ _)
      exact hsub.subset hp
    have hle : p.1.length <= maxTreeDepth T :=
      foldl_max_mem'' (mem_treeEdgesAux_of_traversalAux [] T p hmemT)
    simp only [decide_eq_true_eq]
    exact And.intro (Nat.zero_le _) (by dsimp only [D]; linarith)
  have hsum := wordDelta_filter_range_eq_sum (sliceList T 0 i) d.val 0 D
  rw [hfilAll] at hsum
  have hsum_eq : ((List.range' 0 D).map (fun t =>
      wordDelta (((sliceList T 0 i).filter (fun x => x.1.length == t)).filterMap d.val))).sum =
      (((List.range' 0 D).filter (fun t => decide (Not (DepthNotCrossedAt T d i t)))).length : Int) := by
    have haux : forall ts : List Nat,
        (ts.map (fun t =>
          wordDelta (((sliceList T 0 i).filter (fun x => x.1.length == t)).filterMap d.val))).sum =
        ((ts.filter (fun t => decide (Not (DepthNotCrossedAt T d i t)))).length : Int) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        rcases hpref t with h0 | h1 | h2
        . have hnc : DepthNotCrossedAt T d i t := Or.inl h0
          have hdec : decide (Not (DepthNotCrossedAt T d i t)) = false :=
            decide_eq_false (fun h => h hnc)
          rw [h0, hdec]; simp
        . have hnot : Not (DepthNotCrossedAt T d i t) := by
            intro hnc; rcases hnc with hc | hc <;> (rw [h1] at hc; cases hc)
          have hdec : decide (Not (DepthNotCrossedAt T d i t)) = true := decide_eq_true hnot
          rw [h1, hdec]
          have hw1 : wordDelta [true] = 1 := rfl
          rw [hw1]; simp; linarith
        . have hnc : DepthNotCrossedAt T d i t := Or.inr h2
          have hdec : decide (Not (DepthNotCrossedAt T d i t)) = false :=
            decide_eq_false (fun h => h hnc)
          rw [h2, hdec]
          have hw2 : wordDelta [true, false] = 0 := rfl
          rw [hw2]; simp
    exact haux (List.range' 0 D)
  have hWtake : (derivWord T d).take (sliceWord T d 0 i).length = sliceWord T d 0 i := by
    have hsplit : traversal T = sliceList T 0 i ++ sliceList T i (traversal T).length :=
      traversal_split_at T i
    unfold derivWord sliceWord
    conv_lhs => rw [hsplit, List.filterMap_append]
    exact List.take_left
  have hht := height_le_maxHeight (derivWord T d) (sliceWord_length_le T d 0 i)
  unfold height at hht
  rw [hWtake] at hht
  have hdwEq : wordDelta (sliceWord T d 0 i) =
      (((List.range' 0 D).filter (fun t => decide (Not (DepthNotCrossedAt T d i t)))).length : Int) := by
    unfold sliceWord; rw [hsum, hsum_eq]
  rw [hdwEq] at hht
  simpa using hht

private theorem finset_card_biUnion_le_const {alpha beta : Type} [DecidableEq beta]
    (s : Finset alpha) (f : alpha -> Finset beta) (C : Nat)
    (hf : forall x, Membership.mem s x -> (f x).card <= C) :
    (s.biUnion f).card <= s.card * C := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    have h1 := Finset.card_union_le (f a) (s.biUnion f)
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    linarith

private theorem slice_exists_max_depth (T : BinTree) {i j : Nat} (hij : i < j)
    (hj : j <= (traversal T).length) :
    Exists (fun m : Nat => i <= m /\ m < j /\
      Exists (fun hm : m < (traversal T).length =>
        forall r : Nat, i <= r -> r < j -> (hr : r < (traversal T).length) ->
          ((traversal T)[r]'hr).1.length <= ((traversal T)[m]'hm).1.length)) := by
  have haux : forall n : Nat, i + (n + 1) <= (traversal T).length ->
      Exists (fun m : Nat => i <= m /\ m < i + (n + 1) /\
        Exists (fun hm : m < (traversal T).length =>
          forall r : Nat, i <= r -> r < i + (n + 1) -> (hr : r < (traversal T).length) ->
            ((traversal T)[r]'hr).1.length <= ((traversal T)[m]'hm).1.length)) := by
    intro n
    induction n with
    | zero =>
      intro hlen
      refine Exists.intro i (And.intro le_rfl (And.intro (by linarith)
        (Exists.intro (by linarith) ?_)))
      intro r hr1 hr2 hr
      have : r = i := by linarith
      subst this; exact le_rfl
    | succ n' ih =>
      intro hlen
      cases ih (by linarith) with | _ m hm =>
      cases hm with | _ hm1 hm2 =>
      cases hm2 with | _ hm3 hm4 =>
      cases hm4 with | _ hmLt hmMax =>
      by_cases hcmp : ((traversal T)[m]'hmLt).1.length <=
          ((traversal T)[i + n' + 1]'(by linarith)).1.length
      . refine Exists.intro (i + n' + 1) (And.intro (by linarith) (And.intro (by linarith)
          (Exists.intro (by linarith) ?_)))
        intro r hr1 hr2 hr
        by_cases hlt : r < i + (n' + 1)
        . exact le_trans (hmMax r hr1 hlt hr) hcmp
        . have : r = i + n' + 1 := by linarith
          subst this; exact le_rfl
      . refine Exists.intro m (And.intro hm1 (And.intro (by linarith)
          (Exists.intro hmLt ?_)))
        intro r hr1 hr2 hr
        by_cases hlt : r < i + (n' + 1)
        . exact hmMax r hr1 hlt hr
        . have : r = i + n' + 1 := by linarith
          subst this; linarith
  have h1 : 1 <= j - i := Nat.le_sub_of_add_le (by linarith)
  have heq : i + (j - i - 1 + 1) = j := by
    rw [Nat.sub_add_cancel h1, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hij)]
  have hres := haux (j - i - 1) (by rw [heq]; exact hj)
  rw [heq] at hres
  exact hres

private theorem slice_exists_min_depth (T : BinTree) {i j : Nat} (hij : i < j)
    (hj : j <= (traversal T).length) :
    Exists (fun m : Nat => i <= m /\ m < j /\
      Exists (fun hm : m < (traversal T).length =>
        forall r : Nat, i <= r -> r < j -> (hr : r < (traversal T).length) ->
          ((traversal T)[m]'hm).1.length <= ((traversal T)[r]'hr).1.length)) := by
  have haux : forall n : Nat, i + (n + 1) <= (traversal T).length ->
      Exists (fun m : Nat => i <= m /\ m < i + (n + 1) /\
        Exists (fun hm : m < (traversal T).length =>
          forall r : Nat, i <= r -> r < i + (n + 1) -> (hr : r < (traversal T).length) ->
            ((traversal T)[m]'hm).1.length <= ((traversal T)[r]'hr).1.length)) := by
    intro n
    induction n with
    | zero =>
      intro hlen
      refine Exists.intro i (And.intro le_rfl (And.intro (by linarith)
        (Exists.intro (by linarith) ?_)))
      intro r hr1 hr2 hr
      have : r = i := by linarith
      subst this; exact le_rfl
    | succ n' ih =>
      intro hlen
      cases ih (by linarith) with | _ m hm =>
      cases hm with | _ hm1 hm2 =>
      cases hm2 with | _ hm3 hm4 =>
      cases hm4 with | _ hmLt hmMin =>
      by_cases hcmp : ((traversal T)[m]'hmLt).1.length <=
          ((traversal T)[i + n' + 1]'(by linarith)).1.length
      . refine Exists.intro m (And.intro hm1 (And.intro (by linarith)
          (Exists.intro hmLt ?_)))
        intro r hr1 hr2 hr
        by_cases hlt : r < i + (n' + 1)
        . exact hmMin r hr1 hlt hr
        . have : r = i + n' + 1 := by linarith
          subst this; exact hcmp
      . refine Exists.intro (i + n' + 1) (And.intro (by linarith) (And.intro (by linarith)
          (Exists.intro (by linarith) ?_)))
        intro r hr1 hr2 hr
        by_cases hlt : r < i + (n' + 1)
        . have := hmMin r hr1 hlt hr; linarith
        . have : r = i + n' + 1 := by linarith
          subst this; exact le_rfl
  have h1 : 1 <= j - i := Nat.le_sub_of_add_le (by linarith)
  have heq : i + (j - i - 1 + 1) = j := by
    rw [Nat.sub_add_cancel h1, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hij)]
  have hres := haux (j - i - 1) (by rw [heq]; exact hj)
  rw [heq] at hres
  exact hres

private theorem lemma3_exists_left_dominant_half {W : List Bool} (hW : IsDyck W)
    (hsym : IsSymmetric W) {k : Nat} (hMpos : 1 <= maxFactorWidthLen W k) :
    Exists (fun T : BinTree => Exists (fun d : TreeDeriv T =>
      derivWord T d = W /\
      Exists (fun i : Nat => Exists (fun m1 : Nat =>
        i < m1 /\ m1 <= (traversal T).length /\
        edgeSetWidth (sliceEdges T i m1) <= k /\
        maxFactorWidthLen W k <= 2 * (sliceWord T d i m1).length /\
        Exists (fun hm1Last : m1 - 1 < (traversal T).length =>
          forall r : Nat, i <= r -> r < m1 -> (hr : r < (traversal T).length) ->
            ((traversal T)[r]'hr).1.length <= ((traversal T)[m1 - 1]'hm1Last).1.length))))) := by
  let M := maxFactorWidthLen W k
  cases exists_maxFactor_witness hW k with | _ T0 hT0 =>
  cases hT0 with | _ d0 hd0 =>
  cases hd0 with | _ hdw0 hspan0 =>
  cases hspan0 with | _ i0 hi0 =>
  cases hi0 with | _ j0 hj0 =>
  cases hj0 with | _ hij0 hj0' =>
  cases hj0' with | _ hjLen0 hj0'' =>
  cases hj0'' with | _ hwd0 hlen0 =>
  have hij_lt : i0 < j0 := by
    have hle := sliceWord_length_le_len T0 d0 i0 j0
    have hsub := Nat.sub_add_cancel hij0
    linarith
  cases slice_exists_max_depth T0 hij_lt hjLen0 with | _ m0 hm0 =>
  cases hm0 with | _ hm0_ge hm0' =>
  cases hm0' with | _ hm0_lt hm0'' =>
  cases hm0'' with | _ hm0_len hm0_max =>
  have hhalf_sum : M <= (sliceWord T0 d0 i0 (m0 + 1)).length + (sliceWord T0 d0 m0 j0).length := by
    have h1 := sliceWord_split_len T0 d0 hm0_ge (Nat.le_of_lt hm0_lt)
    have h2 := sliceWord_split_len T0 d0 hm0_ge (Nat.le_succ m0)
    linarith
  by_cases hleft : M <= 2 * (sliceWord T0 d0 i0 (m0 + 1)).length
  . refine Exists.intro T0 (Exists.intro d0 (And.intro hdw0
      (Exists.intro i0 (Exists.intro (m0 + 1)
        (And.intro (by linarith) (And.intro (by linarith)
          (And.intro (le_trans (edgeSetWidth_mono (sliceEdges_subset_of_subslice T0 le_rfl (by linarith))) hwd0)
            (And.intro hleft (Exists.intro (by simpa using hm0_len) (fun r hr1 hr2 hr => by
              have := hm0_max r hr1 (by linarith) hr
              simpa using this))))))))))
  . let N := (traversal T0).length
    have hNlen : (traversal (mirrorTree T0)).length = N := by
      rw [traversal_mirrorTree, List.length_map, List.length_reverse]
    have hdwM : derivWord (mirrorTree T0) (mirrorDeriv T0 d0) = W := by
      rw [derivWord_mirrorDeriv, hdw0]; exact hsym
    have hwdM : edgeSetWidth (sliceEdges (mirrorTree T0) (N - j0) (N - m0)) <= k := by
      rw [edgeSetWidth_mirror T0 (Nat.le_of_lt hm0_lt) hjLen0]
      exact le_trans (edgeSetWidth_mono (sliceEdges_subset_of_subslice T0 hm0_ge le_rfl)) hwd0
    have hlenM : (sliceWord (mirrorTree T0) (mirrorDeriv T0 d0) (N - j0) (N - m0)).length =
        (sliceWord T0 d0 m0 j0).length := by
      rw [sliceWord_mirrorDeriv T0 d0 (Nat.le_of_lt hm0_lt) hjLen0]; simp [flipRev]
    have hsub_j : N - j0 + j0 = N := Nat.sub_add_cancel hjLen0
    have hsub_m : N - m0 + m0 = N := Nat.sub_add_cancel (by linarith)
    have hNm_pos : 1 <= N - m0 := by linarith
    have hsub_m1 : N - m0 - 1 + 1 = N - m0 := Nat.sub_add_cancel hNm_pos
    have hNm1_lt : N - m0 - 1 < N := by linarith
    refine Exists.intro (mirrorTree T0) (Exists.intro (mirrorDeriv T0 d0) (And.intro hdwM
      (Exists.intro (N - j0) (Exists.intro (N - m0)
        (And.intro (by linarith) (And.intro (by rw [hNlen]; linarith) (And.intro hwdM
          (And.intro (by linarith) (Exists.intro (by rw [hNlen]; exact hNm1_lt) ?_)))))))))
    intro r hr1 hr2 hr
    have hrN : r < N := by rw [<- hNlen]; exact hr
    have hsub_r1 : N - 1 - r + r + 1 = N := by
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by linarith)
      have hr1' : r <= N - 1 := by linarith
      have := Nat.sub_add_cancel hr1'
      linarith
    have hgetR : (traversal (mirrorTree T0))[r]? =
        some (mirrorPath T0 ((traversal T0)[N - 1 - r]'(by linarith)).1,
              !((traversal T0)[N - 1 - r]'(by linarith)).2) := by
      rw [traversal_mirrorTree, List.getElem?_map, List.getElem?_reverse hrN,
        List.getElem?_eq_getElem (by linarith)]
      rfl
    have hidxEq : N - 1 - (N - m0 - 1) = m0 := by
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by linarith)
      have hle1 : N - m0 - 1 <= N - 1 := by linarith
      have := Nat.sub_add_cancel hle1
      linarith
    have hgetL : (traversal (mirrorTree T0))[N - m0 - 1]? =
        some (mirrorPath T0 ((traversal T0)[m0]'hm0_len).1,
              !((traversal T0)[m0]'hm0_len).2) := by
      rw [traversal_mirrorTree, List.getElem?_map, List.getElem?_reverse hNm1_lt,
        hidxEq, List.getElem?_eq_getElem hm0_len]
      rfl
    rw [List.getElem?_eq_getElem hr] at hgetR
    rw [List.getElem?_eq_getElem (by rw [hNlen]; exact hNm1_lt)] at hgetL
    injection hgetR with heqR; injection hgetL with heqL
    rw [heqR, heqL]
    simp only [mirrorPath_length]
    exact hm0_max (N - 1 - r) (by linarith) (by linarith) (by linarith)

private theorem lemma3_exists_isolated_block {T : BinTree} {d : TreeDeriv T} {W : List Bool}
    {i m1 k Q : Nat} (hdw : derivWord T d = W) (him : i < m1) (hm1Len : m1 <= (traversal T).length)
    (hwd : edgeSetWidth (sliceEdges T i m1) <= k) :
    Exists (fun r : Nat => r < 8 * maxHeight W * k + 1 /\
      forall idx : Nat, wordIdxPos d.val (sliceList T i m1) (r * Q) <= idx ->
        idx < wordIdxPos d.val (sliceList T i m1) ((r + 1) * Q) ->
        (hidx : idx < (sliceList T i m1).length) ->
          DepthNotCrossedAt T d i ((sliceList T i m1)[idx]'hidx).1.length) := by
  classical
  let H := maxHeight W
  let B := 8 * H * k + 1
  let S1 := sliceList T i m1
  let badDepths := (List.range' 0 (maxTreeDepth T + 1)).filter
    (fun t => decide (Not (DepthNotCrossedAt T d i t)))
  have hbadD_le : badDepths.length <= H := by
    have := crossDepth_card_le_height T d (i := i) (by linarith)
    rw [hdw] at this; exact this
  let badElems : Finset (Prod (List Bool) Bool) :=
    badDepths.toFinset.biUnion (fun t =>
      Union.union
        (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, false)))
        (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, true))))
  have hbadElems_card : badElems.card <= 2 * k * H := by
    have heach : forall t, Membership.mem badDepths.toFinset t ->
        (Union.union
          (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, false)))
          (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, true)))).card <=
          2 * k := by
      intro t _
      have hu := Finset.card_union_le
        (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, false)))
        (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, true)))
      have h1 := le_trans (Finset.card_image_le (f := fun e : List Bool => (e, false)))
        (le_trans (card_depth_le_edgeSetWidth (S := sliceEdges T i m1) t) hwd)
      have h2 := le_trans (Finset.card_image_le (f := fun e : List Bool => (e, true)))
        (le_trans (card_depth_le_edgeSetWidth (S := sliceEdges T i m1) t) hwd)
      linarith
    have hbi := finset_card_biUnion_le_const badDepths.toFinset
      (fun t => Union.union
        (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, false)))
        (((sliceEdges T i m1).filter (fun e => e.length == t)).image (fun e => (e, true))))
      (2 * k) heach
    have hcardD : badDepths.toFinset.card <= H :=
      le_trans (List.toFinset_card_le _) hbadD_le
    have hmul := Nat.mul_le_mul_right (2 * k) hcardD
    have hcomm : H * (2 * k) = 2 * k * H := by rw [Nat.mul_comm]
    linarith
  refine Classical.byContradiction (fun hAllBad => ?_)
  have hAllBad' : forall r : Nat, r < B ->
      Exists (fun idx : Nat => wordIdxPos d.val S1 (r * Q) <= idx /\
        idx < wordIdxPos d.val S1 ((r + 1) * Q) /\
        Exists (fun hidx : idx < S1.length => Not (DepthNotCrossedAt T d i (S1[idx]'hidx).1.length))) := by
    intro r hr
    refine Classical.byContradiction (fun hno => ?_)
    apply hAllBad
    refine Exists.intro r (And.intro hr (fun idx h1 h2 hidx => ?_))
    exact Classical.byContradiction (fun hnc =>
      hno (Exists.intro idx (And.intro h1 (And.intro h2 (Exists.intro hidx hnc)))))
  let pickBad : Nat -> Prod (List Bool) Bool := fun r =>
    if hr : r < B then
      let idx := Classical.choose (hAllBad' r hr)
      let hidx := Classical.choose (Classical.choose_spec (hAllBad' r hr)).2.2
      S1[idx]'hidx
    else ([], false)
  have hS1_nodup : S1.Nodup :=
    (traversalAux_nodup [] T).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hB_le : (List.range B).length <= badElems.card := by
    refine nodup_card_le_of_inj pickBad ?_ ?_
    . intro a b ha hb heq
      have ha' : a < B := by simp at ha; exact ha
      have hb' : b < B := by simp at hb; exact hb
      simp only [List.getElem_range, pickBad, ha', hb', dite_true] at heq
      let idxA := Classical.choose (hAllBad' a ha')
      let hA := Classical.choose_spec (hAllBad' a ha')
      let hidxA := Classical.choose hA.2.2
      let idxB := Classical.choose (hAllBad' b hb')
      let hB := Classical.choose_spec (hAllBad' b hb')
      let hidxB := Classical.choose hB.2.2
      have hidxEq : idxA = idxB := by
        have hinj := List.nodup_iff_injective_getElem.mp hS1_nodup
        have hfin : (Fin.mk idxA hidxA) = (Fin.mk idxB hidxB) := hinj heq
        exact congrArg Fin.val hfin
      have hA_lo : wordIdxPos d.val S1 (a * Q) <= idxA := hA.1
      have hA_hi : idxA < wordIdxPos d.val S1 ((a + 1) * Q) := hA.2.1
      have hB_lo : wordIdxPos d.val S1 (b * Q) <= idxB := hB.1
      have hB_hi : idxB < wordIdxPos d.val S1 ((b + 1) * Q) := hB.2.1
      by_cases hlt : a < b
      . have hmono := wordIdxPos_mono d.val S1 ((a + 1) * Q) (b * Q)
          (Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hlt))
        linarith
      . by_cases hgt : b < a
        . have hmono := wordIdxPos_mono d.val S1 ((b + 1) * Q) (a * Q)
            (Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hgt))
          linarith
        . exact Nat.le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    . intro r hr
      have hr' : r < B := by rw [List.mem_range] at hr; exact hr
      simp only [pickBad, hr', dite_true]
      let idx := Classical.choose (hAllBad' r hr')
      let hR := Classical.choose_spec (hAllBad' r hr')
      let hidx := Classical.choose hR.2.2
      have hnotC : Not (DepthNotCrossedAt T d i (S1[idx]'hidx).1.length) :=
        Classical.choose_spec hR.2.2
      have hmemS1 : Membership.mem S1 (S1[idx]'hidx) := List.getElem_mem hidx
      have hmemT : Membership.mem (traversal T) (S1[idx]'hidx) :=
        ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset hmemS1
      have hleMax : (S1[idx]'hidx).1.length <= maxTreeDepth T :=
        foldl_max_mem'' (mem_treeEdgesAux_of_traversalAux [] T _ hmemT)
      have htMem : Membership.mem badDepths.toFinset (S1[idx]'hidx).1.length := by
        rw [List.mem_toFinset, List.mem_filter, List.mem_range', decide_eq_true_eq]
        exact And.intro (Exists.intro (S1[idx]'hidx).1.length
          (And.intro (by linarith) (by simp))) hnotC
      have heMem : Membership.mem (sliceEdges T i m1) (S1[idx]'hidx).1 := by
        simp only [sliceEdges, List.mem_toFinset, List.mem_map]
        exact Exists.intro (S1[idx]'hidx) (And.intro hmemS1 rfl)
      dsimp only [badElems]
      rw [Finset.mem_biUnion]
      refine Exists.intro (S1[idx]'hidx).1.length (And.intro htMem ?_)
      rw [Finset.mem_union]
      cases hside : (S1[idx]'hidx).2 with
      | false =>
        left; rw [Finset.mem_image]
        refine Exists.intro (S1[idx]'hidx).1 (And.intro (Finset.mem_filter.mpr (And.intro heMem (by simp))) ?_)
        exact Prod.ext rfl hside.symm
      | true =>
        right; rw [Finset.mem_image]
        refine Exists.intro (S1[idx]'hidx).1 (And.intro (Finset.mem_filter.mpr (And.intro heMem (by simp))) ?_)
        exact Prod.ext rfl hside.symm
  simp only [List.length_range] at hB_le
  dsimp only [B] at hB_le
  have hcomm : 2 * k * H = 2 * (H * k) := by ring
  have hcomm2 : 8 * H * k = 8 * (H * k) := by ring
  linarith

private theorem lemma3_finish_from_minus_run {T : BinTree} {d : TreeDeriv T} {W : List Bool}
    {i m1 k p q dLen x0 : Nat}
    (hdw : derivWord T d = W) (hk : 2 <= k) (hdPos : 1 <= dLen)
    (hx0_pos : 1 <= x0) (hx0_le_d : x0 <= dLen) (hx0_def : x0 = (dLen + 6 * k - 1) / (6 * k))
    (him : i < m1) (hm1Len : m1 <= (traversal T).length)
    (hwd : edgeSetWidth (sliceEdges T i m1) <= k)
    (hmaxD : forall r : Nat, i <= r -> r < m1 -> (hr : r < (traversal T).length) ->
      ((traversal T)[r]'hr).1.length <= ((traversal T)[m1 - 1]'(by
        have := Nat.sub_add_cancel (by linarith : 1 <= m1); linarith)).1.length)
    (hip : i <= p) (hpq_lt : p < q) (hqm1 : q <= m1)
    (hPQ_word : sliceWord T d p q = List.replicate dLen false)
    (hnoCrossPQ : forall w : Nat, p <= w -> w < q -> (hw : w < (traversal T).length) ->
      DepthNotCrossedAt T d i ((traversal T)[w]'hw).1.length) :
    minRiseDist W x0 <= 2 * (k - 1) * maxFactorWidthLen W (k - 1) + maxHeight W + 2 := by
  cases slice_exists_max_depth T hpq_lt (by linarith) with | _ j2 hj2 =>
  cases hj2 with | _ hj2a hj2b =>
  cases hj2b with | _ hj2c hj2d =>
  cases hj2d with | _ hj2lt hj2max =>
  cases slice_exists_min_depth T hpq_lt (by linarith) with | _ j1 hj1 =>
  cases hj1 with | _ hj1a hj1b =>
  cases hj1b with | _ hj1c hj1d =>
  cases hj1d with | _ hj1lt hj1min =>
  let t1 := ((traversal T)[j1]'hj1lt).1.length
  let t2 := ((traversal T)[j2]'hj2lt).1.length
  have ht12 : t1 <= t2 := hj1min j2 hj2a hj2c hj2lt
  have hsub_qp : q - p + p = q := Nat.sub_add_cancel (Nat.le_of_lt hpq_lt)
  have hbandPQ : forall x, Membership.mem (sliceList T p q) x -> t1 <= x.1.length /\ x.1.length <= t2 := by
    intro x hx
    cases List.mem_iff_getElem?.mp hx with | _ r hr =>
    have hrLt : r < q - p := by
      have hlt := (List.getElem?_eq_some_iff.mp hr).1
      simp only [sliceList, List.length_take, List.length_drop] at hlt
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    rw [sliceList_getElem_eq T hrLt, List.getElem?_eq_getElem (by linarith)] at hr
    injection hr with hxEq; rw [<- hxEq]
    exact And.intro (hj1min (p + r) (by linarith) (by linarith) (by linarith))
      (hj2max (p + r) (by linarith) (by linarith) (by linarith))
  have hnoCross : forall t, t1 <= t -> t <= t2 -> DepthNotCrossedAt T d i t := by
    intro t ht1 ht2
    have hexW : Exists (fun w : Nat => p <= w /\ w < q /\
        Exists (fun hw : w < (traversal T).length => ((traversal T)[w]'hw).1.length = t)) := by
      by_cases hord : j1 <= j2
      . cases traversal_ivt T (t := t) hord hj2lt (Or.inl (And.intro ht1 ht2)) with | _ w hw =>
        cases hw with | _ hw1 hw2 =>
        cases hw2 with | _ hw2' hw3 =>
        exact Exists.intro w (And.intro (by linarith) (And.intro (by linarith) hw3))
      . cases traversal_ivt T (t := t) (by linarith : j2 <= j1) hj1lt
            (Or.inr (And.intro ht1 ht2)) with | _ w hw =>
        cases hw with | _ hw1 hw2 =>
        cases hw2 with | _ hw2' hw3 =>
        exact Exists.intro w (And.intro (by linarith) (And.intro (by linarith) hw3))
    cases hexW with | _ w hw =>
    cases hw with | _ hw1 hw2 =>
    cases hw2 with | _ hw3 hw4 =>
    cases hw4 with | _ hwlt hweq =>
    have hok := hnoCrossPQ w hw1 hw3 hwlt
    rw [hweq] at hok
    exact hok
  have hwd_ip : edgeSetWidth (sliceEdges T i p) <= k :=
    le_trans (edgeSetWidth_mono (sliceEdges_subset_of_subslice T le_rfl (by linarith))) hwd
  cases lemma4_raise2left (by linarith : 1 <= k) hdPos ht12 hip (Nat.le_of_lt hpq_lt)
      (by linarith : q <= (traversal T).length) hwd_ip hPQ_word hbandPQ hnoCross
      with | _ uStart huS =>
  cases huS with | _ uEnd huE =>
  cases huE with | _ hu1 huE1 =>
  cases huE1 with | _ hu2 huE2 =>
  cases huE2 with | _ hu3 huE3 =>
  cases huE3 with | _ huBand huDel =>
  have huFirst : t1 <= ((traversal T)[uStart]'(by linarith)).1.length /\
      ((traversal T)[uStart]'(by linarith)).1.length <= t2 := by
    have hsub_u : uEnd - uStart + uStart = uEnd := Nat.sub_add_cancel (Nat.le_of_lt hu2)
    have hget : (sliceList T uStart uEnd)[0]? = some ((traversal T)[uStart]'(by linarith)) := by
      rw [sliceList_getElem_eq T (by linarith), Nat.add_zero]
      exact List.getElem?_eq_getElem (by linarith)
    exact huBand _ (List.mem_of_getElem? hget)
  have hdist := lemma6_overlap_factor_dist_le hdw him hm1Len hwd hmaxD hu1 hu2 hu3 hpq_lt
    hqm1 hPQ_word
    (Exists.intro j1 (And.intro hj1a (And.intro hj1c (Exists.intro hj1lt rfl))))
    (Exists.intro j2 (And.intro hj2a (And.intro hj2c (Exists.intro hj2lt rfl))))
    huFirst
  let u := sliceWord T d uStart uEnd
  let v := sliceWord T d uEnd p
  have hfac_uq : IsFactor (u ++ v ++ List.replicate dLen false) W := by
    have hcat : sliceWord T d uStart q = u ++ v ++ List.replicate dLen false := by
      rw [<- hPQ_word]; unfold sliceWord
      have h1 : sliceList T uStart q = sliceList T uStart p ++ sliceList T p q :=
        sliceList_split T (by linarith) (Nat.le_of_lt hpq_lt) (by linarith)
      have h2 : sliceList T uStart p = sliceList T uStart uEnd ++ sliceList T uEnd p :=
        sliceList_split T (Nat.le_of_lt hu2) hu3 (by linarith)
      rw [h1, h2, List.filterMap_append, List.filterMap_append]
      rfl
    have hdecomp := traversal_split4 T (i := uStart) (p := q) (q := q) (by linarith) le_rfl
    refine Exists.intro ((sliceList T 0 uStart).filterMap d.val)
      (Exists.intro ((sliceList T q (traversal T).length).filterMap d.val) ?_)
    rw [<- hdw, <- hcat]; unfold derivWord sliceWord
    conv_lhs => rw [hdecomp]
    have hnil : sliceList T q q = [] := by
      unfold sliceList; rw [Nat.sub_self, List.take_zero]
    rw [hnil, List.filterMap_append, List.filterMap_append, List.filterMap_append,
      List.filterMap_nil, List.append_nil, List.append_assoc]
  have hfac_x0 : IsFactor (u ++ v ++ List.replicate x0 false) W := by
    refine isFactor_trans ?_ hfac_uq
    refine Exists.intro [] (Exists.intro (List.replicate (dLen - x0) false) ?_)
    rw [List.nil_append, List.append_assoc, List.append_assoc, <- List.replicate_add,
      show x0 + (dLen - x0) = dLen by rw [Nat.add_comm, Nat.sub_add_cancel hx0_le_d],
      List.append_assoc]
  have hdel_x0 : (x0 : Int) <= wordDelta u := by
    have hceil : (dLen : Int) <= (6 * k : Int) * wordDelta u := huDel
    have hmul : (6 * k : Int) * (x0 : Int) <= (dLen : Int) + (6 * k : Int) - 1 := by
      have hnat : 6 * k * x0 <= dLen + 6 * k - 1 := by
        rw [hx0_def]; exact Nat.mul_div_le (dLen + 6 * k - 1) (6 * k)
      have hsub1 : dLen + 6 * k - 1 + 1 = dLen + 6 * k := Nat.sub_add_cancel (by linarith)
      have hnat' : 6 * k * x0 + 1 <= dLen + 6 * k := by linarith
      have hcast : ((6 * k * x0 + 1 : Nat) : Int) <= ((dLen + 6 * k : Nat) : Int) :=
        Int.ofNat_le.mpr hnat'
      push_cast at hcast
      linarith
    have hkpos : (0 : Int) < (6 * k : Int) := by linarith
    refine Classical.byContradiction (fun hlt => ?_)
    have hle1 : wordDelta u + 1 <= (x0 : Int) := Int.add_one_le_iff.mpr (not_le.mp hlt)
    have hmul2 : (6 * k : Int) * (wordDelta u + 1) <= (6 * k : Int) * (x0 : Int) :=
      Int.mul_le_mul_of_nonneg_left hle1 (by linarith)
    rw [mul_add, mul_one] at hmul2
    linarith
  have hpsi_lt := minRiseDist_lt_of_factor hx0_pos hfac_x0 hdel_x0
  have hlen_x0 : (u ++ v ++ List.replicate x0 false).length <= (sliceWord T d uStart q).length := by
    have h1 := sliceWord_split_len T d (by linarith : uStart <= p) (Nat.le_of_lt hpq_lt)
    have h2 := sliceWord_split_len T d (Nat.le_of_lt hu2) hu3
    have h3 : (sliceWord T d p q).length = dLen := by rw [hPQ_word, List.length_replicate]
    simp only [List.length_append, List.length_replicate]
    dsimp only [u, v]
    linarith
  linarith

/-- Unconditional factor-length recurrence (repaired `Lemma 3` of Chistikov & Vyalyi 2020): for
every symmetric Dyck word `W` and `k >= 2`,
`minRiseDist W ((minMinusRun W (maxFactorWidthLen W k / (17 * maxHeight W * k)) + 6 * k - 1) / (6 * k))`
is at most `2 * (k - 1) * maxFactorWidthLen W (k - 1) + maxHeight W + 2`. -/
theorem lemma3_unconditional_recurrence {W : List Bool} (hW : IsDyck W)
    (hsym : IsSymmetric W) {k : Nat} (hk : 2 <= k) :
    minRiseDist W ((minMinusRun W (maxFactorWidthLen W k / (17 * maxHeight W * k)) + 6 * k - 1) /
      (6 * k)) <= 2 * (k - 1) * maxFactorWidthLen W (k - 1) + maxHeight W + 2 := by
  let H := maxHeight W
  let M := maxFactorWidthLen W k
  let Q := M / (17 * H * k)
  let dLen := minMinusRun W Q
  let x0 := (dLen + 6 * k - 1) / (6 * k)
  by_cases hzero : H = 0 \/ Q = 0 \/ dLen = 0
  . have hx0 : x0 = 0 := by
      have hlt6k : 6 * k - 1 < 6 * k := Nat.sub_lt (by linarith) (by linarith)
      rcases hzero with hH | hQ | hd
      . have hQ0 : Q = 0 := by dsimp only [Q]; rw [hH]; simp
        have hd0 : dLen = 0 := by dsimp only [dLen]; rw [hQ0, minMinusRun_zero]
        dsimp only [x0]; rw [hd0, Nat.zero_add]; exact Nat.div_eq_of_lt hlt6k
      . have hd0 : dLen = 0 := by dsimp only [dLen]; rw [hQ, minMinusRun_zero]
        dsimp only [x0]; rw [hd0, Nat.zero_add]; exact Nat.div_eq_of_lt hlt6k
      . dsimp only [x0]; rw [hd, Nat.zero_add]; exact Nat.div_eq_of_lt hlt6k
    change minRiseDist W x0 <= _
    rw [hx0, minRiseDist_zero]
    exact Nat.zero_le _
  have hHpos : 1 <= H := by
    by_cases h0 : H = 0
    . exact False.elim (hzero (Or.inl h0))
    . exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
  have hQpos : 1 <= Q := by
    by_cases h0 : Q = 0
    . exact False.elim (hzero (Or.inr (Or.inl h0)))
    . exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
  have hdPos : 1 <= dLen := by
    by_cases h0 : dLen = 0
    . exact False.elim (hzero (Or.inr (Or.inr h0)))
    . exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
  have hx0_pos : 1 <= x0 := by
    dsimp only [x0]
    have hsub : dLen + 6 * k - 1 + 1 = dLen + 6 * k := Nat.sub_add_cancel (by linarith)
    exact (Nat.le_div_iff_mul_le (by linarith)).mpr (by linarith)
  have hx0_le_d : x0 <= dLen := by
    dsimp only [x0]
    have hsub : dLen + 6 * k - 1 + 1 = dLen + 6 * k := Nat.sub_add_cancel (by linarith)
    have hdm := Nat.sub_add_cancel hdPos
    have hkm : 6 * k - 1 + 1 = 6 * k := Nat.sub_add_cancel (by linarith)
    have hmul : dLen + 6 * k - 1 <= 6 * k * dLen := by nlinarith
    exact Nat.div_le_of_le_mul hmul
  have hMpos : 17 * H * k <= M := by
    have h1 := Nat.mul_le_mul_left (17 * H * k) hQpos
    have hdiv : 17 * H * k * Q <= M := Nat.mul_div_le M (17 * H * k)
    linarith
  have hMpos1 : 1 <= maxFactorWidthLen W k := by
    have hHk : 1 <= H * k := Nat.mul_pos hHpos (by linarith)
    change 1 <= M
    linarith
  cases lemma3_exists_left_dominant_half hW hsym hMpos1 with | _ T hT =>
  cases hT with | _ d hd =>
  cases hd with | _ hdw hhalf =>
  cases hhalf with | _ i hi =>
  cases hi with | _ m1 hm1 =>
  cases hm1 with | _ him hm1' =>
  cases hm1' with | _ hm1Len hm1'' =>
  cases hm1'' with | _ hwd hm1''' =>
  cases hm1''' with | _ h2w1 hm1'''' =>
  cases hm1'''' with | _ hm1Last hmaxD =>
  let B := 8 * H * k + 1
  let w1 := sliceWord T d i m1
  have hBQ_le : B * Q <= w1.length := by
    have h17 : 17 * H * k * Q <= M := Nat.mul_div_le M (17 * H * k)
    have h2B : 2 * B <= 17 * H * k := by
      have : 2 <= H * k := by
        have := Nat.mul_le_mul hHpos hk
        linarith
      dsimp only [B]; linarith
    have hmul : 2 * (B * Q) <= 17 * H * k * Q := by
      rw [<- Nat.mul_assoc]; exact Nat.mul_le_mul_right Q h2B
    change M <= 2 * w1.length at h2w1
    linarith
  let S1 := sliceList T i m1
  have hsub_m1i : m1 - i + i = m1 := Nat.sub_add_cancel (Nat.le_of_lt him)
  have hS1_len : S1.length = m1 - i := by
    have hsub_ti : (traversal T).length - i + i = (traversal T).length :=
      Nat.sub_add_cancel (by linarith)
    simp only [S1, sliceList, List.length_take, List.length_drop]
    exact min_eq_left (by linarith)
  cases lemma3_exists_isolated_block (Q := Q) hdw him hm1Len hwd with | _ rIso hrIso =>
  cases hrIso with | _ hrIso_lt hrIso_ok =>
  let pR := wordIdxPos d.val S1 (rIso * Q)
  let qR := wordIdxPos d.val S1 ((rIso + 1) * Q)
  have hqR_le : qR <= S1.length := wordIdxPos_le d.val S1 _
  have hrQ_lt : rIso * Q < (rIso + 1) * Q := by
    rw [Nat.add_mul, Nat.one_mul]; linarith
  have hr1Q_le : (rIso + 1) * Q <= w1.length :=
    le_trans (Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hrIso_lt)) hBQ_le
  have hpR_lt : pR < qR := wordIdxPos_strict d.val S1 (rIso * Q) ((rIso + 1) * Q) hrQ_lt hr1Q_le
  let blockWord := ((w1.drop (rIso * Q)).take ((rIso + 1) * Q - rIso * Q))
  have hsub_rQ : (rIso + 1) * Q - rIso * Q = Q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  have hblock_len : blockWord.length = Q := by
    have hsub_w : w1.length - rIso * Q + rIso * Q = w1.length :=
      Nat.sub_add_cancel (by linarith)
    dsimp only [blockWord]
    rw [hsub_rQ, List.length_take, List.length_drop]
    exact min_eq_left (by linarith)
  have hblock_fac : IsFactor blockWord W := by
    have hfac1 : IsFactor blockWord w1 := by
      refine Exists.intro (w1.take (rIso * Q)) (Exists.intro (w1.drop ((rIso + 1) * Q)) ?_)
      have h1 := List.take_append_drop (rIso * Q) w1
      have h2 := List.take_append_drop Q (w1.drop (rIso * Q))
      rw [List.drop_drop, show rIso * Q + Q = (rIso + 1) * Q by ring] at h2
      dsimp only [blockWord]
      rw [hsub_rQ, List.append_assoc, h2, h1]
    have hfacW : IsFactor w1 W := by
      have hdecomp := traversal_split4 T (i := i) (p := m1) (q := m1) (Nat.le_of_lt him) le_rfl
      refine Exists.intro ((sliceList T 0 i).filterMap d.val)
        (Exists.intro ((sliceList T m1 (traversal T).length).filterMap d.val) ?_)
      rw [<- hdw]; unfold derivWord; dsimp only [w1]; unfold sliceWord
      conv_lhs => rw [hdecomp]
      have hnil : sliceList T m1 m1 = [] := by
        unfold sliceList; rw [Nat.sub_self, List.take_zero]
      rw [hnil, List.filterMap_append, List.filterMap_append, List.filterMap_append,
        List.filterMap_nil, List.append_nil, List.append_assoc]
    exact isFactor_trans hfac1 hfacW
  have hminus_in_block : IsFactor (List.replicate dLen false) blockWord :=
    isFactor_minMinusRun hblock_fac (by linarith)
  cases hminus_in_block with | _ preB hpreB =>
  cases hpreB with | _ postB hpostB =>
  have hblk_slice : ((S1.drop pR).take (qR - pR)).filterMap d.val = blockWord :=
    wordIdxPos_slice_filterMap d.val S1 (Nat.mul_le_mul_right Q (Nat.le_succ rIso)) hr1Q_le
  let Sblk := (S1.drop pR).take (qR - pR)
  have hblk_len : preB.length + dLen <= (Sblk.filterMap d.val).length := by
    rw [hblk_slice, hpostB]
    simp only [List.length_append, List.length_replicate]
    linarith
  let pOff := wordIdxPos d.val Sblk preB.length
  let qOff := wordIdxPos d.val Sblk (preB.length + dLen)
  have hpOff_lt : pOff < qOff := wordIdxPos_strict d.val Sblk preB.length (preB.length + dLen)
    (by linarith) hblk_len
  have hqOff_le : qOff <= Sblk.length := wordIdxPos_le d.val Sblk _
  have hsub_qpR : qR - pR + pR = qR := Nat.sub_add_cancel (Nat.le_of_lt hpR_lt)
  have hSblk_len : Sblk.length = qR - pR := by
    have hsub_Sp : S1.length - pR + pR = S1.length := Nat.sub_add_cancel (by linarith)
    simp only [Sblk, List.length_take, List.length_drop]
    exact min_eq_left (by linarith)
  let p := i + pR + pOff
  let q := i + pR + qOff
  have hsub_qOff : qOff - pOff + pOff = qOff := Nat.sub_add_cancel (Nat.le_of_lt hpOff_lt)
  have hPQ_slice : sliceList T p q = (Sblk.drop pOff).take (qOff - pOff) := by
    have h1 : Sblk = sliceList T (i + pR) (i + pR + (qR - pR)) :=
      sliceList_subslice T (i := i) (p := m1) (s := pR) (len := qR - pR)
        (Nat.le_of_lt him) (by linarith)
    rw [h1]
    have h2 := sliceList_subslice T (i := i + pR) (p := i + pR + (qR - pR))
      (s := pOff) (len := qOff - pOff) (by linarith) (by
        rw [Nat.add_sub_cancel_left]; linarith)
    rw [show i + pR + pOff + (qOff - pOff) = q by dsimp only [q]; linarith] at h2
    exact h2.symm
  have hPQ_word : sliceWord T d p q = List.replicate dLen false := by
    unfold sliceWord
    rw [hPQ_slice, wordIdxPos_slice_filterMap d.val Sblk (by linarith) hblk_len, hblk_slice, hpostB]
    rw [List.append_assoc, List.drop_left]
    have hlenRep : (List.replicate dLen false).length = preB.length + dLen - preB.length := by
      rw [List.length_replicate, Nat.add_sub_cancel_left]
    exact List.take_left' hlenRep
  have hip : i <= p := by dsimp only [p]; linarith
  have hpq_lt : p < q := by dsimp only [p, q]; linarith
  have hqm1 : q <= m1 := by dsimp only [q]; linarith
  have hnoCrossPQ : forall w : Nat, p <= w -> w < q -> (hw : w < (traversal T).length) ->
      DepthNotCrossedAt T d i ((traversal T)[w]'hw).1.length := by
    intro w hw1 hw3 hwlt
    have hsub_wi : w - i + i = w := Nat.sub_add_cancel (le_trans hip hw1)
    have hwi_lt : w - i < S1.length := by linarith
    have hwi : S1[w - i]'hwi_lt = (traversal T)[w]'hwlt := by
      have h1 : S1[w - i]? = (traversal T)[w]? := by
        dsimp only [S1]
        rw [sliceList_getElem_eq T (by linarith), show i + (w - i) = w by linarith]
      rw [List.getElem?_eq_getElem hwi_lt, List.getElem?_eq_getElem hwlt] at h1
      injection h1
    have hok := hrIso_ok (w - i) (by change i + pR + pOff <= w at hw1; linarith)
      (by change w < i + pR + qOff at hw3; linarith) hwi_lt
    rw [hwi] at hok
    exact hok
  exact lemma3_finish_from_minus_run hdw hk hdPos hx0_pos hx0_le_d rfl him hm1Len hwd hmaxD
    hip hpq_lt hqm1 hPQ_word hnoCrossPQ

/-- Repaired `Lemma 3` (`main-length` of Chistikov & Vyalyi 2020): for every symmetric Dyck word
`W` with `18 <= maxHeight W`, `2 <= k`, and
`17 * 17 * maxHeight W * k <= maxFactorWidthLen W (k - 1)`,
`minRiseDist W ((minMinusRun W (maxFactorWidthLen W k / (17 * maxHeight W * k)) + 6 * k - 1) / (6 * k))`
is at most `3 * k * maxFactorWidthLen W (k - 1)`. -/
theorem lemma3_main_length {W : List Bool} (hW : IsDyck W) (hsym : IsSymmetric W)
    {k : Nat} (hH : 18 <= maxHeight W) (hk : 2 <= k)
    (hLprev : 17 * 17 * maxHeight W * k <= maxFactorWidthLen W (k - 1)) :
    minRiseDist W ((minMinusRun W (maxFactorWidthLen W k / (17 * maxHeight W * k)) + 6 * k - 1) /
      (6 * k)) <= 3 * k * maxFactorWidthLen W (k - 1) := by
  have hrec := lemma3_unconditional_recurrence hW hsym hk
  have h1 : maxHeight W + 2 <= maxFactorWidthLen W (k - 1) := by
    have hmul : 17 * 17 * maxHeight W * 2 <= 17 * 17 * maxHeight W * k :=
      Nat.mul_le_mul_left _ hk
    linarith
  have h2 : 2 * (k - 1) * maxFactorWidthLen W (k - 1) + maxFactorWidthLen W (k - 1) <=
      3 * k * maxFactorWidthLen W (k - 1) := by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith)
    have hcoeff : 2 * (k - 1) + 1 <= 3 * k := by linarith
    have hmul := Nat.mul_le_mul_right (maxFactorWidthLen W (k - 1)) hcoeff
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact hmul
  linarith

/-! ## Section 2: Stretched-Tree Dyck Words (`wordX`, `wordZ`, `wordY`), `Claim 26`, `Facts 1-3`, and `Claims 27-30` -/

/-- Stretched complete-binary-tree Dyck word `X(a_0, ..., a_{k-1})` in outermost-first parameter
order: `wordX [] = []` and
`wordX (a :: rest) = (+^a) ++ wordX rest ++ wordX rest ++ (-^a)`. -/
def wordX : List Nat -> List Bool
  | [] => []
  | a :: rest =>
    List.replicate a true ++ wordX rest ++ wordX rest ++ List.replicate a false

/-- Complete binary tree Dyck word `Z(n) = X(1, ..., 1)` with `n` unit levels. -/
def wordZ (n : Nat) : List Bool :=
  wordX (List.replicate n 1)

/-- Outermost-first multiplicity list for `Y(m, ell)` consisting of `m` blocks of length `ell`
with weights `2^(m-1), ..., 2^0`. -/
def wordYParams : Nat -> Nat -> List Nat
  | 0, _ => []
  | m + 1, ell => List.replicate ell (2 ^ m) ++ wordYParams m ell

/-- Two-parameter stretched-tree Dyck word `Y(m, ell) = X(a_0, ..., a_{m*ell - 1})` where
`a_i = 2^(i / ell)`. -/
def wordY (m ell : Nat) : List Bool :=
  wordX (wordYParams m ell)

private theorem wordDelta_replicate_true (n : Nat) :
    wordDelta (List.replicate n true) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, wordDelta_cons, ih]
    have hs : signWeight true = 1 := rfl
    rw [hs]
    push_cast
    linarith

private theorem wordDelta_replicate_false (n : Nat) :
    wordDelta (List.replicate n false) = - (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, wordDelta_cons, ih]
    have hs : signWeight false = -1 := rfl
    rw [hs]
    push_cast
    linarith

private theorem isDyck_wrap_rep (a : Nat) {w : List Bool} (hw : IsDyck w) :
    IsDyck (List.replicate a true ++ w ++ List.replicate a false) := by
  induction a with
  | zero =>
    simpa using hw
  | succ a ih =>
    rw [List.replicate_succ, List.replicate_succ', List.cons_append, List.cons_append,
      <- List.append_assoc]
    exact isDyck_wrap ih

/-- Every stretched-tree word `wordX as` is a valid Dyck word. -/
theorem wordX_isDyck (as : List Nat) : IsDyck (wordX as) := by
  induction as with
  | nil => exact isDyck_nil
  | cons a rest ih =>
    unfold wordX
    rw [List.append_assoc (List.replicate a true) (wordX rest) (wordX rest)]
    exact isDyck_wrap_rep a (isDyck_append ih ih)

private theorem flipRev_append (u v : List Bool) :
    flipRev (u ++ v) = flipRev v ++ flipRev u := by
  unfold flipRev
  rw [List.reverse_append, List.map_append]

private theorem flipRev_replicate (n : Nat) (b : Bool) :
    flipRev (List.replicate n b) = List.replicate n (!b) := by
  unfold flipRev
  rw [List.reverse_replicate, List.map_replicate]

/-- Every stretched-tree word `wordX as` is symmetric (`flipRev (wordX as) = wordX as`). -/
theorem wordX_isSymmetric (as : List Nat) : IsSymmetric (wordX as) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    unfold IsSymmetric at ih
    unfold IsSymmetric
    unfold wordX
    rw [flipRev_append, flipRev_append, flipRev_append,
      flipRev_replicate, flipRev_replicate, ih]
    simp only [Bool.not_false, Bool.not_true, List.append_assoc]

/-- Every complete-binary-tree word `wordZ n` is a valid Dyck word. -/
theorem wordZ_isDyck (n : Nat) : IsDyck (wordZ n) :=
  wordX_isDyck (List.replicate n 1)

/-- Every complete-binary-tree word `wordZ n` is symmetric. -/
theorem wordZ_isSymmetric (n : Nat) : IsSymmetric (wordZ n) :=
  wordX_isSymmetric (List.replicate n 1)

/-- Every stretched-tree word `wordY m ell` is a valid Dyck word. -/
theorem wordY_isDyck (m ell : Nat) : IsDyck (wordY m ell) :=
  wordX_isDyck (wordYParams m ell)

/-- Every stretched-tree word `wordY m ell` is symmetric. -/
theorem wordY_isSymmetric (m ell : Nat) : IsSymmetric (wordY m ell) :=
  wordX_isSymmetric (wordYParams m ell)

/-- Length recurrence for a single outermost level of `wordX`. -/
theorem wordX_length_cons (a : Nat) (rest : List Nat) :
    (wordX (a :: rest)).length = 2 * (wordX rest).length + 2 * a := by
  change (List.replicate a true ++ wordX rest ++ wordX rest ++ List.replicate a false).length = _
  simp only [List.length_append, List.length_replicate]
  linarith

private theorem wordX_replicate_append_length (k c : Nat) (rest : List Nat) :
    (wordX (List.replicate k c ++ rest)).length =
      2 ^ k * (wordX rest).length + 2 * c * (2 ^ k - 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, wordX_length_cons, ih]
    have hpow1 : 1 <= 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow2 : 1 <= 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hs1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hpow1
    have hs2 : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel hpow2
    have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by linarith
    calc
      2 * (2 ^ k * (wordX rest).length + 2 * c * (2 ^ k - 1)) + 2 * c
          = 2 * 2 ^ k * (wordX rest).length + 2 * c * (2 * (2 ^ k - 1) + 1) := by ring
      _ = 2 ^ (k + 1) * (wordX rest).length + 2 * c * (2 ^ (k + 1) - 1) := by
          rw [<- hsucc, hstep]

/-- Exact length formula `|Z(n)| = 2 * (2^n - 1)`. -/
theorem wordZ_length (n : Nat) : (wordZ n).length = 2 * (2 ^ n - 1) := by
  unfold wordZ
  have h := wordX_replicate_append_length n 1 []
  rw [List.append_nil] at h
  have h0 : (wordX []).length = 0 := rfl
  rw [h0] at h
  simpa using h

/-- Exact length recurrence for `wordY (m + 1) ell` in terms of `wordY m ell`. -/
theorem wordY_length_succ (m ell : Nat) :
    (wordY (m + 1) ell).length =
      2 ^ ell * (wordY m ell).length + 2 ^ (m + 1) * (2 ^ ell - 1) := by
  change (wordX (List.replicate ell (2 ^ m) ++ wordYParams m ell)).length =
    2 ^ ell * (wordX (wordYParams m ell)).length + 2 ^ (m + 1) * (2 ^ ell - 1)
  rw [wordX_replicate_append_length ell (2 ^ m) (wordYParams m ell)]
  have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]

private theorem wordY_length_upper_aux (m : Nat) {ell : Nat} (hell : 2 <= ell) :
    (wordY m ell).length + 3 * 2 ^ m <= 3 * 2 ^ (m * ell) := by
  induction m with
  | zero =>
    have h0 : (wordY 0 ell).length = 0 := rfl
    rw [h0]
    simp
  | succ m ih =>
    rw [wordY_length_succ]
    have h4 : 4 <= 2 ^ ell := by
      have h22 : 2 ^ 2 <= 2 ^ ell := Nat.pow_le_pow_right (by decide) hell
      linarith
    have hsub : 2 ^ ell - 1 + 1 = 2 ^ ell := Nat.sub_add_cancel (by linarith)
    have hpowM : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpowE : 2 ^ ((m + 1) * ell) = 2 ^ ell * 2 ^ (m * ell) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    have hcoeff : 2 * 2 ^ ell + 4 <= 3 * 2 ^ ell := by linarith
    have hmulC : 2 ^ m * (2 * 2 ^ ell + 4) <= 2 ^ m * (3 * 2 ^ ell) :=
      Nat.mul_le_mul_left (2 ^ m) hcoeff
    have hmulIH : 2 ^ ell * ((wordY m ell).length + 3 * 2 ^ m) <=
        2 ^ ell * (3 * 2 ^ (m * ell)) := Nat.mul_le_mul_left (2 ^ ell) ih
    have hstep1 : 2 ^ ell * (wordY m ell).length + 2 ^ (m + 1) * (2 ^ ell - 1) + 3 * 2 ^ (m + 1) =
        2 ^ ell * (wordY m ell).length + 2 ^ m * (2 * 2 ^ ell + 4) := by
      have h1 : 2 ^ (m + 1) * (2 ^ ell - 1) + 2 ^ (m + 1) = 2 ^ (m + 1) * 2 ^ ell := by
        calc
          2 ^ (m + 1) * (2 ^ ell - 1) + 2 ^ (m + 1)
              = 2 ^ (m + 1) * ((2 ^ ell - 1) + 1) := by ring
          _ = 2 ^ (m + 1) * 2 ^ ell := by rw [hsub]
      rw [hpowM] at h1
      rw [hpowM]
      linarith
    rw [hstep1, hpowE]
    linarith

/-- Upper length bound `|Y(m, ell)| <= 3 * 2^(m * ell)` for all `m >= 0` and `ell >= 2`. -/
theorem wordY_length_upper (m : Nat) {ell : Nat} (hell : 2 <= ell) :
    (wordY m ell).length <= 3 * 2 ^ (m * ell) :=
  le_trans (Nat.le_add_right _ _) (wordY_length_upper_aux m hell)

/-- `Claim 26` (`app:lenY` of Chistikov & Vyalyi 2020): for `m >= 1` and `ell >= 2`,
`2^(m * ell) <= |Y(m, ell)| <= 3 * 2^(m * ell)`. -/
theorem claim26_wordY_length_bounds {m ell : Nat} (hm : 1 <= m) (hell : 2 <= ell) :
    2 ^ (m * ell) <= (wordY m ell).length /\ (wordY m ell).length <= 3 * 2 ^ (m * ell) := by
  refine And.intro ?_ (wordY_length_upper m hell)
  cases m with
  | zero => exact absurd hm (by decide)
  | succ m' =>
    clear hm
    induction m' with
    | zero =>
      have h1 : wordY 1 ell = wordZ ell := by
        unfold wordY wordZ
        simp [wordYParams]
      rw [h1, wordZ_length, Nat.one_mul]
      have h4 : 4 <= 2 ^ ell := by
        have h22 : 2 ^ 2 <= 2 ^ ell := Nat.pow_le_pow_right (by decide) hell
        linarith
      have hsub : 2 ^ ell - 1 + 1 = 2 ^ ell := Nat.sub_add_cancel (by linarith)
      linarith
    | succ m'' ih =>
      rw [wordY_length_succ]
      have hpowE : 2 ^ ((m'' + 1 + 1) * ell) = 2 ^ ell * 2 ^ ((m'' + 1) * ell) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      rw [hpowE]
      have hmul := Nat.mul_le_mul_left (2 ^ ell) ih
      exact le_trans hmul (Nat.le_add_right _ _)

private theorem wordYParams_sum (m ell : Nat) :
    (wordYParams m ell).sum = ell * (2 ^ m - 1) := by
  induction m with
  | zero => simp [wordYParams]
  | succ m ih =>
    simp only [wordYParams, List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, ih]
    have hpow1 : 1 <= 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hpow2 : 1 <= 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    have hs1 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel hpow1
    have hs2 : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpow2
    have hsucc : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by linarith
    rw [<- Nat.mul_add, hstep]

private theorem wordYParams_pos (m ell : Nat) :
    forall a, Membership.mem (wordYParams m ell) a -> 1 <= a := by
  induction m with
  | zero => intro a ha; cases ha
  | succ m ih =>
    intro a ha
    simp only [wordYParams, List.mem_append] at ha
    rcases ha with h1 | h2
    . rw [List.mem_replicate] at h1
      rw [h1.2]
      exact Nat.one_le_pow m 2 (by decide)
    . exact ih a h2

private theorem wordYParams_split {s m : Nat} (hsm : s <= m) (ell : Nat) :
    Exists (fun top : List Nat =>
      wordYParams m ell = top ++ wordYParams s ell /\
      forall a, Membership.mem top a -> 1 <= a) := by
  induction m with
  | zero =>
    have hs0 : s = 0 := Nat.le_zero.mp hsm
    subst hs0
    exact Exists.intro [] (And.intro rfl (fun _ ha => by cases ha))
  | succ m ih =>
    by_cases heq : s = m + 1
    . subst heq
      exact Exists.intro [] (And.intro rfl (fun _ ha => by cases ha))
    . have hle : s <= m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hsm heq)
      cases ih hle with | _ top htop =>
      refine Exists.intro (List.replicate ell (2 ^ m) ++ top) (And.intro ?_ ?_)
      . simp only [wordYParams, htop.1, List.append_assoc]
      . intro a ha
        rw [List.mem_append] at ha
        rcases ha with h1 | h2
        . rw [List.mem_replicate] at h1
          rw [h1.2]
          exact Nat.one_le_pow m 2 (by decide)
        . exact htop.2 a h2

private theorem list_take_append_of_ge {xs ys : List Bool} {n : Nat} (h : xs.length <= n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  rw [List.take_append, List.take_of_length_le h]

private theorem list_drop_append_of_ge {xs ys : List Bool} {n : Nat} (h : xs.length <= n) :
    (xs ++ ys).drop n = ys.drop (n - xs.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

/-- Left prefix decomposition of `wordX (as ++ bs)`: `(+^(as.sum)) ++ wordX bs` is a prefix. -/
theorem wordX_append_prefix (as bs : List Nat) :
    List.IsPrefix (List.replicate as.sum true ++ wordX bs) (wordX (as ++ bs)) := by
  induction as with
  | nil =>
    exact Exists.intro [] (by simp)
  | cons a rest ih =>
    cases ih with | _ tail htail =>
    refine Exists.intro (tail ++ wordX (rest ++ bs) ++ List.replicate a false) ?_
    simp only [List.cons_append, List.sum_cons, wordX]
    rw [List.replicate_add, List.append_assoc, List.append_assoc, List.append_assoc,
      <- List.append_assoc (List.replicate rest.sum true),
      <- List.append_assoc (List.replicate rest.sum true ++ wordX bs), htail]
    simp only [List.append_assoc]

/-- Right suffix decomposition of `wordX (as ++ bs)`: `wordX bs ++ (-^(as.sum))` is a suffix. -/
theorem wordX_append_suffix (as bs : List Nat) :
    List.IsSuffix (wordX bs ++ List.replicate as.sum false) (wordX (as ++ bs)) := by
  induction as with
  | nil =>
    simp [List.IsSuffix]
  | cons a rest ih =>
    cases ih with | _ init hinit =>
    refine Exists.intro (List.replicate a true ++ wordX (rest ++ bs) ++ init) ?_
    simp only [List.cons_append, List.sum_cons, wordX]
    rw [Nat.add_comm a rest.sum, List.replicate_add]
    calc
      List.replicate a true ++ wordX (rest ++ bs) ++ init ++
          (wordX bs ++ (List.replicate rest.sum false ++ List.replicate a false))
          = List.replicate a true ++ wordX (rest ++ bs) ++
              (init ++ (wordX bs ++ List.replicate rest.sum false)) ++ List.replicate a false := by
              simp only [List.append_assoc]
      _ = List.replicate a true ++ wordX (rest ++ bs) ++ wordX (rest ++ bs) ++
            List.replicate a false := by rw [hinit]

private theorem factor_of_append_cases {A B u : List Bool} (h : IsFactor u (A ++ B)) :
    IsFactor u A \/ IsFactor u B \/
    Exists (fun s1 : List Bool => Exists (fun p2 : List Bool =>
      u = s1 ++ p2 /\ List.IsSuffix s1 A /\ List.IsPrefix p2 B)) := by
  cases h with | _ pre h1 =>
  cases h1 with | _ post heq =>
  by_cases hA : pre.length + u.length <= A.length
  . left
    have hpreA : pre.length <= A.length := by linarith
    have ht := congrArg (List.take A.length) heq
    rw [List.take_left, List.append_assoc, list_take_append_of_ge hpreA] at ht
    have hlen : u.length <= A.length - pre.length := by
      have := Nat.sub_add_cancel hpreA; linarith
    rw [list_take_append_of_ge hlen] at ht
    exact Exists.intro pre (Exists.intro (post.take (A.length - pre.length - u.length))
      (by rw [List.append_assoc]; exact ht))
  . by_cases hB : A.length <= pre.length
    . right; left
      have hd := congrArg (List.drop A.length) heq
      rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hB] at hd
      exact Exists.intro (pre.drop A.length) (Exists.intro post (by rw [List.append_assoc]; exact hd))
    . right; right
      have hpre_lt : pre.length < A.length := not_le.mp hB
      have hend_gt : A.length < pre.length + u.length := not_le.mp hA
      let k := A.length - pre.length
      have hk_add : k + pre.length = A.length := Nat.sub_add_cancel (Nat.le_of_lt hpre_lt)
      have hk_le : k <= u.length := by linarith
      refine Exists.intro (u.take k) (Exists.intro (u.drop k)
        (And.intro (List.take_append_drop k u).symm (And.intro ?_ ?_)))
      . have ht := congrArg (List.take A.length) heq
        rw [List.take_left, List.append_assoc, list_take_append_of_ge (Nat.le_of_lt hpre_lt),
          List.take_append] at ht
        have hkz : k - u.length = 0 := Nat.sub_eq_zero_of_le hk_le
        rw [hkz, List.take_zero, List.append_nil] at ht
        exact Exists.intro pre ht.symm
      . have hd := congrArg (List.drop A.length) heq
        rw [List.drop_left, List.append_assoc, list_drop_append_of_ge (Nat.le_of_lt hpre_lt),
          List.drop_append] at hd
        have hkz2 : k - u.length = 0 := Nat.sub_eq_zero_of_le hk_le
        rw [hkz2, List.drop_zero] at hd
        exact Exists.intro post hd.symm

private theorem isPrefix_of_isPrefix_le {p1 p2 W : List Bool}
    (h1 : List.IsPrefix p1 W) (h2 : List.IsPrefix p2 W) (hlen : p1.length <= p2.length) :
    List.IsPrefix p1 p2 := by
  cases h1 with | _ t1 ht1 =>
  cases h2 with | _ t2 ht2 =>
  have heq : p1 ++ t1 = p2 ++ t2 := ht1.trans ht2.symm
  have ht := congrArg (List.take p2.length) heq
  rw [List.take_left, list_take_append_of_ge hlen] at ht
  exact Exists.intro (t1.take (p2.length - p1.length)) ht

private theorem isSuffix_of_isSuffix_le {s1 s2 W : List Bool}
    (h1 : List.IsSuffix s1 W) (h2 : List.IsSuffix s2 W) (hlen : s1.length <= s2.length) :
    List.IsSuffix s1 s2 := by
  have hr1 : List.IsPrefix s1.reverse W.reverse := List.reverse_prefix.mpr h1
  have hr2 : List.IsPrefix s2.reverse W.reverse := List.reverse_prefix.mpr h2
  have hlen' : s1.reverse.length <= s2.reverse.length := by simpa using hlen
  exact List.reverse_prefix.mp (isPrefix_of_isPrefix_le hr1 hr2 hlen')

private theorem isFactor_of_isPrefix {p u : List Bool} (h : List.IsPrefix p u) : IsFactor p u := by
  cases h with | _ t ht =>
  exact Exists.intro [] (Exists.intro t (by simpa using ht.symm))

private theorem isFactor_of_isSuffix {s u : List Bool} (h : List.IsSuffix s u) : IsFactor s u := by
  cases h with | _ t ht =>
  exact Exists.intro t (Exists.intro [] (by simpa using ht.symm))

/-- `Fact 1` (`app:subswordsX` of Chistikov & Vyalyi 2020): every factor `u` of `wordX (as ++ bs)`
with length at least `2 * (wordX bs).length + 2 * as.sum` contains `wordX bs` as a factor. -/
theorem fact1_wordX_append_factor_contains (as bs : List Nat) {u : List Bool}
    (hfac : IsFactor u (wordX (as ++ bs)))
    (hlen : 2 * (wordX bs).length + 2 * as.sum <= u.length) :
    IsFactor (wordX bs) u := by
  induction as generalizing u with
  | nil =>
    simp only [List.nil_append, List.sum_nil] at hfac hlen
    have hle := isFactor_length_le hfac
    have hz : (wordX bs).length = 0 := by linarith
    have hnil : wordX bs = [] := List.eq_nil_of_length_eq_zero hz
    rw [hnil]
    exact isFactor_nil u
  | cons a rest ih =>
    simp only [List.cons_append, List.sum_cons] at hfac hlen
    let W1 := wordX (rest ++ bs)
    have hW_eq : wordX (a :: (rest ++ bs)) =
        (List.replicate a true ++ W1) ++ (W1 ++ List.replicate a false) := by
      unfold wordX
      simp only [W1, List.append_assoc]
    rw [hW_eq] at hfac
    have hX_in_W1 : IsFactor (wordX bs) W1 := by
      have hpre := wordX_append_prefix rest bs
      exact isFactor_trans (Exists.intro (List.replicate rest.sum true)
        (Exists.intro [] (by simp))) (isFactor_of_isPrefix hpre)
    rcases factor_of_append_cases hfac with hLeft | hRight | hCross
    . rcases factor_of_append_cases hLeft with hInA | hInW1 | hACross
      . have hle := isFactor_length_le hInA
        rw [List.length_replicate] at hle
        have hz : (wordX bs).length = 0 := by linarith
        rw [List.eq_nil_of_length_eq_zero hz]
        exact isFactor_nil u
      . exact ih hInW1 (by linarith)
      . cases hACross with | _ s1 hs1 =>
        cases hs1 with | _ p2 hp2 =>
        cases hp2 with | _ huEq hsp =>
        cases hsp with | _ hsuf hpre =>
        have hs1_le : s1.length <= a := by
          cases hsuf with | _ t ht =>
          have := congrArg List.length ht
          rw [List.length_append, List.length_replicate] at this
          linarith
        have hu_len : u.length = s1.length + p2.length := by rw [huEq, List.length_append]
        have hp2_fac : IsFactor p2 W1 := isFactor_of_isPrefix hpre
        have hX_in_p2 := ih hp2_fac (by linarith)
        exact isFactor_trans hX_in_p2 (Exists.intro s1 (Exists.intro [] (by simp [huEq])))
    . rcases factor_of_append_cases hRight with hInW1 | hInA | hACross
      . exact ih hInW1 (by linarith)
      . have hle := isFactor_length_le hInA
        rw [List.length_replicate] at hle
        have hz : (wordX bs).length = 0 := by linarith
        rw [List.eq_nil_of_length_eq_zero hz]
        exact isFactor_nil u
      . cases hACross with | _ s1 hs1 =>
        cases hs1 with | _ p2 hp2 =>
        cases hp2 with | _ huEq hsp =>
        cases hsp with | _ hsuf hpre =>
        have hp2_le : p2.length <= a := by
          cases hpre with | _ t ht =>
          have := congrArg List.length ht
          rw [List.length_append, List.length_replicate] at this
          linarith
        have hu_len : u.length = s1.length + p2.length := by rw [huEq, List.length_append]
        have hs1_fac : IsFactor s1 W1 := isFactor_of_isSuffix hsuf
        have hX_in_s1 := ih hs1_fac (by linarith)
        exact isFactor_trans hX_in_s1 (Exists.intro [] (Exists.intro p2 (by simp [huEq])))
    . cases hCross with | _ s1 hs1 =>
      cases hs1 with | _ p2 hp2 =>
      cases hp2 with | _ huEq hsp =>
      cases hsp with | _ hsuf hpre =>
      have hu_len : u.length = s1.length + p2.length := by rw [huEq, List.length_append]
      by_cases hs1_big : W1.length <= s1.length
      . have hW1_suf : List.IsSuffix W1 (List.replicate a true ++ W1) :=
          Exists.intro (List.replicate a true) rfl
        have hW1_in_s1 := isFactor_of_isSuffix (isSuffix_of_isSuffix_le hW1_suf hsuf hs1_big)
        exact isFactor_trans hX_in_W1
          (isFactor_trans hW1_in_s1 (Exists.intro [] (Exists.intro p2 (by simp [huEq]))))
      . by_cases hp2_big : W1.length <= p2.length
        . have hW1_pre : List.IsPrefix W1 (W1 ++ List.replicate a false) :=
            Exists.intro (List.replicate a false) rfl
          have hW1_in_p2 := isFactor_of_isPrefix (isPrefix_of_isPrefix_le hW1_pre hpre hp2_big)
          exact isFactor_trans hX_in_W1
            (isFactor_trans hW1_in_p2 (Exists.intro s1 (Exists.intro [] (by simp [huEq]))))
        . have hs1_lt : s1.length < W1.length := not_le.mp hs1_big
          have hp2_lt : p2.length < W1.length := not_le.mp hp2_big
          have hW1_suf : List.IsSuffix W1 (List.replicate a true ++ W1) :=
            Exists.intro (List.replicate a true) rfl
          have hs1_in_W1 : List.IsSuffix s1 W1 :=
            isSuffix_of_isSuffix_le hsuf hW1_suf (Nat.le_of_lt hs1_lt)
          have hW1_pre : List.IsPrefix W1 (W1 ++ List.replicate a false) :=
            Exists.intro (List.replicate a false) rfl
          have hp2_in_W1 : List.IsPrefix p2 W1 :=
            isPrefix_of_isPrefix_le hpre hW1_pre (Nat.le_of_lt hp2_lt)
          by_cases hcase1 : (wordX bs).length + rest.sum <= s1.length
          . have htail := wordX_append_suffix rest bs
            have htail_len : (wordX bs ++ List.replicate rest.sum false).length <= s1.length := by
              rw [List.length_append, List.length_replicate]; exact hcase1
            have hsub := isSuffix_of_isSuffix_le htail hs1_in_W1 htail_len
            have hX_in_s1 : IsFactor (wordX bs) s1 :=
              isFactor_trans (Exists.intro [] (Exists.intro (List.replicate rest.sum false) (by simp)))
                (isFactor_of_isSuffix hsub)
            exact isFactor_trans hX_in_s1 (Exists.intro [] (Exists.intro p2 (by simp [huEq])))
          . have hcase2 : (wordX bs).length + rest.sum <= p2.length := by linarith
            have hhead := wordX_append_prefix rest bs
            have hhead_len : (List.replicate rest.sum true ++ wordX bs).length <= p2.length := by
              rw [List.length_append, List.length_replicate]; linarith
            have hsub := isPrefix_of_isPrefix_le hhead hp2_in_W1 hhead_len
            have hX_in_p2 : IsFactor (wordX bs) p2 :=
              isFactor_trans (Exists.intro (List.replicate rest.sum true) (Exists.intro [] (by simp)))
                (isFactor_of_isPrefix hsub)
            exact isFactor_trans hX_in_p2 (Exists.intro s1 (Exists.intro [] (by simp [huEq])))

private theorem wordX_prefix_delta_le (as : List Nat) (i : Nat) :
    wordDelta ((wordX as).take i) <= (as.sum : Int) := by
  induction as generalizing i with
  | nil => simp [wordX]
  | cons a rest ih =>
    unfold wordX
    simp only [List.sum_cons]
    have hD : IsDyck (wordX rest) := wordX_isDyck rest
    have hdw0 : wordDelta (wordX rest) = 0 := hD.1
    rw [List.append_assoc, List.append_assoc]
    by_cases h1 : i <= a
    . rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact h1),
        List.take_replicate, min_eq_left h1, wordDelta_replicate_true]
      push_cast
      linarith
    . have ha_le : a <= i := Nat.le_of_lt (not_le.mp h1)
      rw [List.take_append, List.take_of_length_le (by rw [List.length_replicate]; exact ha_le),
        List.length_replicate, wordDelta_append, wordDelta_replicate_true]
      let i1 := i - a
      by_cases h2 : i1 <= (wordX rest).length
      . rw [List.take_append_of_le_length h2]
        have hih := ih i1
        push_cast
        linarith
      . have hw_le : (wordX rest).length <= i1 := Nat.le_of_lt (not_le.mp h2)
        rw [List.take_append, List.take_of_length_le hw_le, wordDelta_append, hdw0]
        let i2 := i1 - (wordX rest).length
        by_cases h3 : i2 <= (wordX rest).length
        . rw [List.take_append_of_le_length h3]
          have hih := ih i2
          push_cast
          linarith
        . have hw2_le : (wordX rest).length <= i2 := Nat.le_of_lt (not_le.mp h3)
          rw [List.take_append, List.take_of_length_le hw2_le, wordDelta_append, hdw0,
            List.take_replicate, wordDelta_replicate_false]
          have hnn : (0 : Int) <= ((min (i2 - (wordX rest).length) a : Nat) : Int) :=
            Int.natCast_nonneg _
          have hnnR : (0 : Int) <= (rest.sum : Int) := Int.natCast_nonneg _
          push_cast at hnn
          push_cast
          linarith

/-- `Fact 2` (part 1, `app:heightX` of Chistikov & Vyalyi 2020): the exact maximum height of
`wordX as` equals `as.sum`. -/
theorem fact2_wordX_maxHeight (as : List Nat) : maxHeight (wordX as) = as.sum := by
  apply Nat.le_antisymm
  . refine maxHeight_le_of_forall (fun i _ => ?_)
    unfold height
    have hle := wordX_prefix_delta_le as i
    exact Int.toNat_le.mpr hle
  . have hpre := wordX_append_prefix as []
    rw [List.append_nil] at hpre
    have hX0 : wordX [] = [] := rfl
    rw [hX0, List.append_nil] at hpre
    cases hpre with | _ tail htail =>
    have hlen : as.sum <= (wordX as).length := by
      rw [<- htail, List.length_append, List.length_replicate]
      linarith
    have htake : (wordX as).take as.sum = List.replicate as.sum true := by
      rw [<- htail]
      have hl : (List.replicate as.sum true).length = as.sum := List.length_replicate
      exact List.take_left' hl
    have hht := height_le_maxHeight (wordX as) hlen
    unfold height at hht
    rw [htake, wordDelta_replicate_true] at hht
    simpa using hht

private theorem wordX_strict_interior_delta_pos {a : Nat} (ha : 1 <= a) (rest : List Nat)
    {i : Nat} (hi1 : 0 < i) (hi2 : i < (wordX (a :: rest)).length) :
    (1 : Int) <= wordDelta ((wordX (a :: rest)).take i) := by
  let W := wordX rest
  have hWW : IsDyck (W ++ W) := isDyck_append (wordX_isDyck rest) (wordX_isDyck rest)
  have hlen : (wordX (a :: rest)).length = a + (W ++ W).length + a := by
    unfold wordX
    simp only [W, List.length_append, List.length_replicate]
    linarith
  have heq : wordX (a :: rest) = List.replicate a true ++ (W ++ W) ++ List.replicate a false := by
    unfold wordX
    simp only [W, List.append_assoc]
  rw [heq]
  rw [List.append_assoc]
  by_cases h1 : i <= a
  . rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact h1),
      List.take_replicate, min_eq_left h1, wordDelta_replicate_true]
    have : 1 <= i := hi1
    exact Int.ofNat_le.mpr this
  . have ha_le : a <= i := Nat.le_of_lt (not_le.mp h1)
    rw [List.take_append, List.take_of_length_le (by rw [List.length_replicate]; exact ha_le),
      List.length_replicate, wordDelta_append, wordDelta_replicate_true]
    by_cases h2 : i - a <= (W ++ W).length
    . rw [List.take_append_of_le_length h2]
      have hnn := hWW.2 (i - a)
      have haI : (1 : Int) <= (a : Int) := Int.ofNat_le.mpr ha
      linarith
    . have hww_le : (W ++ W).length <= i - a := Nat.le_of_lt (not_le.mp h2)
      rw [List.take_append, List.take_of_length_le hww_le, wordDelta_append, hWW.1,
        List.take_replicate, wordDelta_replicate_false]
      have hsub1 : i - a + a = i := Nat.sub_add_cancel ha_le
      have hsub2 : i - a - (W ++ W).length + (W ++ W).length = i - a := Nat.sub_add_cancel hww_le
      have hrem_lt : i - a - (W ++ W).length < a := by linarith
      rw [min_eq_left (Nat.le_of_lt hrem_lt)]
      have hremI : ((i - a - (W ++ W).length : Nat) : Int) + 1 <= (a : Int) := by
        exact_mod_cast (Nat.succ_le_of_lt hrem_lt)
      linarith

/-- `Fact 2` (part 2, `app:heightX` of Chistikov & Vyalyi 2020): every non-prefix factor `u` of
`wordX (a :: rest)` with `1 <= a` has height increase strictly less than `(a :: rest).sum`. -/
theorem fact2_wordX_nonprefix_delta_lt {a : Nat} (ha : 1 <= a) (rest : List Nat)
    {pre u post : List Bool} (heq : wordX (a :: rest) = pre ++ u ++ post)
    (hpre_ne : Ne pre []) :
    wordDelta u < ((a :: rest).sum : Int) := by
  have hpre_pos : 0 < pre.length := List.length_pos_of_ne_nil hpre_ne
  have hlen_tot : pre.length + u.length + post.length = (wordX (a :: rest)).length := by
    rw [heq, List.length_append, List.length_append]
  by_cases hfull : pre.length = (wordX (a :: rest)).length
  . have hu0 : u.length = 0 := by linarith
    have hunil : u = [] := List.eq_nil_of_length_eq_zero hu0
    rw [hunil, wordDelta_nil]
    have hsum_pos : 1 <= (a :: rest).sum := by simp only [List.sum_cons]; linarith
    have : (1 : Int) <= ((a :: rest).sum : Int) := Int.ofNat_le.mpr hsum_pos
    linarith
  . have hpre_lt : pre.length < (wordX (a :: rest)).length :=
      Nat.lt_of_le_of_ne (by linarith) hfull
    have htake1 : (wordX (a :: rest)).take pre.length = pre := by
      rw [heq, List.append_assoc, List.take_left]
    have htake2 : (wordX (a :: rest)).take (pre.length + u.length) = pre ++ u := by
      rw [heq]
      have hl : (pre ++ u).length = pre.length + u.length := List.length_append
      exact List.take_left' hl
    have hdel1 := wordX_strict_interior_delta_pos ha rest hpre_pos hpre_lt
    have hdel2 := wordX_prefix_delta_le (a :: rest) (pre.length + u.length)
    rw [htake1] at hdel1
    rw [htake2, wordDelta_append] at hdel2
    linarith

/-- Exact maximum height `maxHeight (wordZ n) = n`. -/
theorem wordZ_maxHeight (n : Nat) : maxHeight (wordZ n) = n := by
  unfold wordZ
  rw [fact2_wordX_maxHeight]
  simp

/-- Exact maximum height `maxHeight (wordY m ell) = ell * (2^m - 1)`. -/
theorem wordY_maxHeight (m ell : Nat) : maxHeight (wordY m ell) = ell * (2 ^ m - 1) := by
  unfold wordY
  rw [fact2_wordX_maxHeight, wordYParams_sum]

/-- `Fact 3` (part 1, `app:minusesX` of Chistikov & Vyalyi 2020): the suffix of `wordX as` of
length `as.sum` consists exclusively of closing brackets (`false`). -/
theorem fact3_wordX_suffix_minuses (as : List Nat) :
    List.IsSuffix (List.replicate as.sum false) (wordX as) := by
  have h := wordX_append_suffix as []
  rw [List.append_nil] at h
  have h0 : wordX [] = [] := rfl
  rw [h0, List.nil_append] at h
  exact h

private theorem wordX_head_true {as : List Nat} (hne : Ne as [])
    (hpos : forall a, Membership.mem as a -> 1 <= a) :
    Exists (fun rest : List Bool => wordX as = true :: rest) := by
  cases as with
  | nil => exact False.elim (hne rfl)
  | cons a tail =>
    have ha : 1 <= a := hpos a List.mem_cons_self
    cases a with
    | zero => exact absurd ha (by decide)
    | succ a' =>
      unfold wordX
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.cons_append]
      exact Exists.intro _ rfl

private theorem replicate_false_not_touching_replicate_true {a x : Nat} {B pre post : List Bool}
    (hx : 1 <= x) (heq : List.replicate a true ++ B = pre ++ List.replicate x false ++ post) :
    a <= pre.length := by
  refine Classical.byContradiction (fun hlt => ?_)
  have hpa : pre.length < a := not_le.mp hlt
  have hget := congrArg (fun l => l[pre.length]?) heq
  have hlhs : (List.replicate a true ++ B)[pre.length]? = some true := by
    rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hpa),
      List.getElem?_replicate]
    simp [hpa]
  have hrhs : (pre ++ List.replicate x false ++ post)[pre.length]? = some false := by
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by rw [List.length_replicate]; exact hx),
      List.getElem?_replicate]
    have hx0 : 0 < x := hx
    simp [hx0]
  rw [hlhs, hrhs] at hget
  cases hget

private theorem replicate_false_not_crossing_true {A B pre post : List Bool} {x : Nat}
    (heq : A ++ B = pre ++ List.replicate x false ++ post)
    (hB : Exists (fun rest : List Bool => B = true :: rest)) :
    pre.length + x <= A.length \/ A.length <= pre.length := by
  by_cases h1 : pre.length + x <= A.length
  . exact Or.inl h1
  . by_cases h2 : A.length <= pre.length
    . exact Or.inr h2
    . exfalso
      have hlt1 : pre.length < A.length := not_le.mp h2
      have hlt2 : A.length < pre.length + x := not_le.mp h1
      have hsub : A.length - pre.length + pre.length = A.length :=
        Nat.sub_add_cancel (Nat.le_of_lt hlt1)
      have hidx_lt : A.length - pre.length < x := by linarith
      have hget := congrArg (fun l => l[A.length]?) heq
      cases hB with | _ rest hrest =>
      have hlhs : (A ++ B)[A.length]? = some true := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, hrest]
        rfl
      have hrhs : (pre ++ List.replicate x false ++ post)[A.length]? = some false := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_lt hlt1),
          List.getElem?_append_left (by rw [List.length_replicate]; exact hidx_lt),
          List.getElem?_replicate]
        simp [hidx_lt]
      rw [hlhs, hrhs] at hget
      cases hget

private theorem wordX_max_minusRun_is_suffix (bs : List Nat)
    (hpos : forall a, Membership.mem bs a -> 1 <= a)
    {pre post : List Bool} {x : Nat}
    (heq : wordX bs = pre ++ List.replicate x false ++ post)
    (hx : bs.sum <= x) :
    post = [] := by
  have hx_le : x <= bs.sum := by
    have hle := minusRun_len_le_maxHeight (wordX_isDyck bs)
      (Exists.intro pre (Exists.intro post heq))
    rw [fact2_wordX_maxHeight] at hle
    exact hle
  have hxeq : x = bs.sum := Nat.le_antisymm hx_le hx
  cases bs with
  | nil =>
    simp only [wordX, List.sum_nil] at heq hxeq
    subst hxeq
    simp at heq
    exact heq.2
  | cons a rest =>
    have ha : 1 <= a := hpos a List.mem_cons_self
    have hrest_pos : forall b, Membership.mem rest b -> 1 <= b :=
      fun b hb => hpos b (List.mem_cons_of_mem a hb)
    let W1 := wordX rest
    have hx_pos : 1 <= x := by simp only [List.sum_cons] at hxeq; linarith
    have heq' : List.replicate a true ++ (W1 ++ W1 ++ List.replicate a false) =
        pre ++ List.replicate x false ++ post := by
      unfold wordX at heq
      simpa only [W1, List.append_assoc] using heq
    have ha_le_pre : a <= pre.length := replicate_false_not_touching_replicate_true hx_pos heq'
    have hdropA := congrArg (List.drop a) heq'
    rw [List.drop_left' (List.length_replicate), List.append_assoc pre,
      List.drop_append_of_le_length ha_le_pre, <- List.append_assoc] at hdropA
    let pre1 := pre.drop a
    have hpre1_eq : W1 ++ (W1 ++ List.replicate a false) =
        pre1 ++ List.replicate x false ++ post := by
      simpa only [pre1, List.append_assoc] using hdropA
    have hcross1 : pre1.length + x <= W1.length \/ W1.length <= pre1.length := by
      cases rest with
      | nil =>
        have hW1 : W1 = [] := rfl
        right; rw [hW1]; exact Nat.zero_le _
      | cons b rest' =>
        have hhead : Exists (fun tl => W1 ++ List.replicate a false = true :: tl) := by
          cases wordX_head_true (as := b :: rest') (by intro h; cases h) hrest_pos with | _ tl htl =>
          exact Exists.intro (tl ++ List.replicate a false) (by change wordX (b :: rest') ++ _ = _; rw [htl]; rfl)
        exact replicate_false_not_crossing_true hpre1_eq hhead
    rcases hcross1 with hInLeft | hAfterLeft
    . have hfacW1 : IsFactor (List.replicate x false) W1 := by
        have ht := congrArg (List.take W1.length) hpre1_eq
        rw [List.take_left, List.append_assoc pre1, list_take_append_of_ge (by linarith)] at ht
        have hsub : W1.length - pre1.length + pre1.length = W1.length :=
          Nat.sub_add_cancel (by linarith)
        rw [list_take_append_of_ge (by rw [List.length_replicate]; linarith)] at ht
        exact Exists.intro pre1 (Exists.intro _ (by rw [List.append_assoc]; exact ht))
      have hle := minusRun_len_le_maxHeight (wordX_isDyck rest) hfacW1
      rw [fact2_wordX_maxHeight] at hle
      simp only [List.sum_cons] at hxeq
      linarith
    . have hdropW1 := congrArg (List.drop W1.length) hpre1_eq
      rw [List.drop_left, List.append_assoc pre1, List.drop_append_of_le_length hAfterLeft,
        <- List.append_assoc] at hdropW1
      let pre2 := pre1.drop W1.length
      have hpre2_eq : W1 ++ List.replicate a false = pre2 ++ List.replicate x false ++ post := hdropW1
      have hlen2 : W1.length + a = pre2.length + x + post.length := by
        have := congrArg List.length hpre2_eq
        simp only [List.length_append, List.length_replicate] at this
        exact this
      have hpre2_ge : W1.length <= pre2.length + rest.sum := by
        by_cases hlt : pre2.length < W1.length
        . let L1 := min x (W1.length - pre2.length)
          have hsub : W1.length - pre2.length + pre2.length = W1.length :=
            Nat.sub_add_cancel (Nat.le_of_lt hlt)
          have hfacL1 : IsFactor (List.replicate L1 false) W1 := by
            have ht := congrArg (List.take W1.length) hpre2_eq
            rw [List.take_left, List.append_assoc pre2,
              list_take_append_of_ge (Nat.le_of_lt hlt),
              List.take_append, List.take_replicate, min_comm] at ht
            exact Exists.intro pre2 (Exists.intro _ (by rw [List.append_assoc]; exact ht))
          have hL1_le : L1 <= rest.sum := by
            have := minusRun_len_le_maxHeight (wordX_isDyck rest) hfacL1
            rw [fact2_wordX_maxHeight] at this
            exact this
          by_cases hmin : x <= W1.length - pre2.length
          . have hL1eq : L1 = x := min_eq_left hmin
            simp only [List.sum_cons] at hxeq
            linarith
          . have hL1eq : L1 = W1.length - pre2.length := min_eq_right (Nat.le_of_lt (not_le.mp hmin))
            linarith
        . have := not_lt.mp hlt
          linarith
      have hpost0 : post.length = 0 := by
        simp only [List.sum_cons] at hxeq
        linarith
      exact List.eq_nil_of_length_eq_zero hpost0

/-- `Fact 3` (part 2, `app:minusesX` of Chistikov & Vyalyi 2020): whenever `as = top ++ bs` has
all positive entries and `bs.sum <= x`, any occurrence `wordX as = pre ++ (-^x) ++ post` extends
leftwards to `pre ++ (-^x) = pre0 ++ wordX bs ++ (-^r)` for some `pre0` and `r`. -/
theorem fact3_wordX_minusRun_extend_left (top bs : List Nat)
    (hpos : forall a, Membership.mem (top ++ bs) a -> 1 <= a)
    {pre post : List Bool} {x : Nat}
    (heq : wordX (top ++ bs) = pre ++ List.replicate x false ++ post)
    (hx : bs.sum <= x) :
    Exists (fun pre0 : List Bool => Exists (fun r : Nat =>
      pre ++ List.replicate x false = pre0 ++ wordX bs ++ List.replicate r false)) := by
  induction top generalizing pre post with
  | nil =>
    simp only [List.nil_append] at hpos heq
    have hpost0 := wordX_max_minusRun_is_suffix bs hpos heq hx
    rw [hpost0, List.append_nil] at heq
    exact Exists.intro [] (Exists.intro 0 (by simpa using heq.symm))
  | cons a top' ih =>
    by_cases hx0 : x = 0
    . subst hx0
      have hbs0 : bs = [] := by
        cases bs with
        | nil => rfl
        | cons b bs' =>
          have hb : 1 <= b := hpos b (List.mem_append_right _ List.mem_cons_self)
          simp only [List.sum_cons] at hx
          linarith
      subst hbs0
      exact Exists.intro pre (Exists.intro 0 (by simp [wordX]))
    . have hx_pos : 1 <= x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
      have hpos' : forall b, Membership.mem (top' ++ bs) b -> 1 <= b :=
        fun b hb => hpos b (List.mem_cons_of_mem a hb)
      let W1 := wordX (top' ++ bs)
      have heq' : List.replicate a true ++ (W1 ++ W1 ++ List.replicate a false) =
          pre ++ List.replicate x false ++ post := by
        simp only [List.cons_append, wordX] at heq
        simpa only [W1, List.append_assoc] using heq
      have ha_le : a <= pre.length := replicate_false_not_touching_replicate_true hx_pos heq'
      have hpre_split : pre = List.replicate a true ++ pre.drop a := by
        have ht := congrArg (List.take a) heq'
        rw [List.take_left' List.length_replicate, List.append_assoc,
          List.take_append_of_le_length ha_le] at ht
        have hs := List.take_append_drop a pre
        rw [<- ht] at hs
        exact hs.symm
      have hdropA := congrArg (List.drop a) heq'
      rw [List.drop_left' List.length_replicate, List.append_assoc pre,
        List.drop_append_of_le_length ha_le, <- List.append_assoc] at hdropA
      let pre1 := pre.drop a
      have hpre1_eq : W1 ++ (W1 ++ List.replicate a false) =
          pre1 ++ List.replicate x false ++ post := by
        simpa only [pre1, List.append_assoc] using hdropA
      have hcross1 : pre1.length + x <= W1.length \/ W1.length <= pre1.length := by
        cases htb : top' ++ bs with
        | nil =>
          have hW1 : W1 = [] := by dsimp only [W1]; rw [htb]; rfl
          right; rw [hW1]; exact Nat.zero_le _
        | cons b rest' =>
          have hhead : Exists (fun tl => W1 ++ List.replicate a false = true :: tl) := by
            have hne : Ne (top' ++ bs) [] := by rw [htb]; intro h; cases h
            cases wordX_head_true hne hpos' with | _ tl htl =>
            exact Exists.intro (tl ++ List.replicate a false) (by dsimp only [W1]; rw [htl]; rfl)
          exact replicate_false_not_crossing_true hpre1_eq hhead
      rcases hcross1 with hInLeft | hAfterLeft
      . have hW1_eq : W1 = pre1 ++ List.replicate x false ++
            (post.take (W1.length - pre1.length - x)) := by
          have ht := congrArg (List.take W1.length) hpre1_eq
          rw [List.take_left, List.append_assoc pre1,
            list_take_append_of_ge (by linarith)] at ht
          have hsub : W1.length - pre1.length + pre1.length = W1.length :=
            Nat.sub_add_cancel (by linarith)
          rw [list_take_append_of_ge (by rw [List.length_replicate]; linarith),
            List.length_replicate, <- List.append_assoc] at ht
          exact ht
        cases ih hpos' hW1_eq with | _ pre0 hr =>
        cases hr with | _ r hext =>
        refine Exists.intro (List.replicate a true ++ pre0) (Exists.intro r ?_)
        rw [hpre_split, List.append_assoc]
        change List.replicate a true ++ (pre1 ++ List.replicate x false) = _
        rw [hext]
        simp only [List.append_assoc]
      . have hpre1_split : pre1 = W1 ++ pre1.drop W1.length := by
          have ht := congrArg (List.take W1.length) hpre1_eq
          rw [List.take_left, List.append_assoc pre1,
            List.take_append_of_le_length hAfterLeft] at ht
          have hs := List.take_append_drop W1.length pre1
          rw [<- ht] at hs
          exact hs.symm
        have hdropW1 := congrArg (List.drop W1.length) hpre1_eq
        rw [List.drop_left, List.append_assoc pre1,
          List.drop_append_of_le_length hAfterLeft, <- List.append_assoc] at hdropW1
        let pre2 := pre1.drop W1.length
        have hpre2_eq : W1 ++ List.replicate a false =
            pre2 ++ List.replicate x false ++ post := hdropW1
        by_cases hInRight : pre2.length + x <= W1.length
        . have hW1_eq : W1 = pre2 ++ List.replicate x false ++
              (post.take (W1.length - pre2.length - x)) := by
            have ht := congrArg (List.take W1.length) hpre2_eq
            rw [List.take_left, List.append_assoc pre2,
              list_take_append_of_ge (by linarith)] at ht
            have hsub : W1.length - pre2.length + pre2.length = W1.length :=
              Nat.sub_add_cancel (by linarith)
            rw [list_take_append_of_ge (by rw [List.length_replicate]; linarith),
              List.length_replicate, <- List.append_assoc] at ht
            exact ht
          cases ih hpos' hW1_eq with | _ pre0 hr =>
          cases hr with | _ r hext =>
          refine Exists.intro (List.replicate a true ++ W1 ++ pre0) (Exists.intro r ?_)
          rw [hpre_split]
          change (List.replicate a true ++ pre1) ++ List.replicate x false = _
          rw [hpre1_split]
          change (List.replicate a true ++ (W1 ++ pre2)) ++ List.replicate x false = _
          rw [List.append_assoc, List.append_assoc, hext]
          simp only [List.append_assoc]
        . have hW1_le : W1.length <= pre2.length + x := Nat.le_of_lt (not_le.mp hInRight)
          let r1 := pre2.length + x - W1.length
          have hr1_eq : pre2 ++ List.replicate x false = W1 ++ List.replicate r1 false := by
            have ht := congrArg (List.take (pre2.length + x)) hpre2_eq
            have hl : (pre2 ++ List.replicate x false).length = pre2.length + x := by
              rw [List.length_append, List.length_replicate]
            rw [List.take_left' hl, list_take_append_of_ge hW1_le, List.take_replicate] at ht
            have hlen_tot := congrArg List.length hpre2_eq
            simp only [List.length_append, List.length_replicate] at hlen_tot
            have hsub : r1 + W1.length = pre2.length + x := Nat.sub_add_cancel hW1_le
            have hr1_le : r1 <= a := by linarith
            rw [min_eq_left hr1_le] at ht
            exact ht.symm
          cases wordX_append_suffix top' bs with | _ w1pre hw1pre =>
          refine Exists.intro (List.replicate a true ++ W1 ++ w1pre)
            (Exists.intro (top'.sum + r1) ?_)
          rw [hpre_split]
          change (List.replicate a true ++ pre1) ++ List.replicate x false = _
          rw [hpre1_split]
          change (List.replicate a true ++ (W1 ++ pre2)) ++ List.replicate x false = _
          rw [List.append_assoc, List.append_assoc, hr1_eq]
          have hw1 : W1 = w1pre ++ (wordX bs ++ List.replicate top'.sum false) := hw1pre.symm
          conv_lhs => rhs; rhs; lhs; rw [hw1]
          rw [List.replicate_add]
          simp only [List.append_assoc]

private theorem wordX_psiSafe_of_suffix (top bs : List Nat)
    (hpos : forall a, Membership.mem (top ++ bs) a -> 1 <= a)
    {x B : Nat} (hx : bs.sum <= x)
    (hB : (bs.sum < x /\ B <= (wordX bs).length) \/
          (bs.sum = x /\ Ne bs [] /\ B < (wordX bs).length)) :
    PsiSafe (wordX (top ++ bs)) x B := by
  intro u v hfac hdel
  cases hfac with | _ pre0' h1 =>
  cases h1 with | _ post heq =>
  have heq' : wordX (top ++ bs) = (pre0' ++ u ++ v) ++ List.replicate x false ++ post := by
    simpa only [List.append_assoc] using heq
  cases fact3_wordX_minusRun_extend_left top bs hpos heq' hx with | _ pre0 hr =>
  cases hr with | _ r hext =>
  have hlen_ext : pre0'.length + (u ++ v ++ List.replicate x false).length =
      pre0.length + (wordX bs).length + r := by
    have := congrArg List.length hext
    simp only [List.length_append, List.length_replicate] at this
    simp only [List.length_append, List.length_replicate]
    linarith
  have hpre_cmp : forall (hge : pre0.length <= pre0'.length),
      (bs.sum < x -> False) /\
      (bs.sum = x -> Ne bs [] -> pre0.length < pre0'.length -> False) := by
    intro hge
    let skip := pre0'.drop pre0.length
    have hdrop := congrArg (List.drop pre0.length) hext
    rw [List.append_assoc pre0', List.append_assoc pre0',
      List.drop_append_of_le_length hge, List.append_assoc pre0, List.drop_left] at hdrop
    have hskip_len : skip.length + pre0.length = pre0'.length := by
      simp only [skip, List.length_drop]
      exact Nat.sub_add_cancel hge
    let Wbs := wordX bs
    have hDbs : IsDyck Wbs := wordX_isDyck bs
    have hdel_u_le : wordDelta u <= (bs.sum : Int) := by
      have hu_fac : IsFactor u (Wbs ++ List.replicate r false) :=
        Exists.intro skip (Exists.intro (v ++ List.replicate x false)
          (by simpa only [skip, Wbs, List.append_assoc] using hdrop.symm))
      rcases factor_of_append_cases hu_fac with hInW | hInR | hCross
      . cases hInW with | _ p1 hp1 =>
        cases hp1 with | _ p2 hp2 =>
        have ht1 : Wbs.take p1.length = p1 := by rw [hp2, List.append_assoc, List.take_left]
        have ht2 : Wbs.take (p1.length + u.length) = p1 ++ u := by
          rw [hp2]; exact List.take_left' List.length_append
        have h1 := hDbs.2 p1.length
        have h2 := wordX_prefix_delta_le bs (p1.length + u.length)
        rw [ht1] at h1
        rw [ht2, wordDelta_append] at h2
        linarith
      . cases hInR with | _ p1 hp1 =>
        cases hp1 with | _ p2 hp2 =>
        have hrep : u = List.replicate u.length false := by
          have h1 := congrArg (List.drop p1.length) hp2
          rw [List.append_assoc, List.drop_left, List.drop_replicate] at h1
          have h2 := congrArg (List.take u.length) h1
          rw [List.take_left, List.take_replicate] at h2
          have hlenR := congrArg List.length hp2
          simp only [List.length_append, List.length_replicate] at hlenR
          have hsub : r - p1.length + p1.length = r := Nat.sub_add_cancel (by linarith)
          rw [min_eq_left (by linarith)] at h2
          exact h2.symm
        rw [hrep, wordDelta_replicate_false]
        linarith
      . cases hCross with | _ s1 hs1 =>
        cases hs1 with | _ p2 hp2 =>
        cases hp2 with | _ huEq hsp =>
        cases hsp with | _ hsuf hpre =>
        cases hsuf with | _ p1 hp1 =>
        have ht1 : Wbs.take p1.length = p1 := by rw [<- hp1, List.take_left]
        have h1 := hDbs.2 p1.length
        rw [ht1] at h1
        have h2 := hDbs.1
        rw [<- hp1, wordDelta_append] at h2
        have hp2_rep : p2 = List.replicate p2.length false := by
          cases hpre with | _ t ht =>
          have h := congrArg (List.take p2.length) ht
          rw [List.take_left, List.take_replicate] at h
          have hlenR := congrArg List.length ht
          rw [List.length_append, List.length_replicate] at hlenR
          rw [min_eq_left (by linarith)] at h
          exact h
        rw [huEq, wordDelta_append, hp2_rep, wordDelta_replicate_false]
        linarith
    refine And.intro (fun hlt => ?_) (fun heqSum hneBs hltPre => ?_)
    . have hltI : (bs.sum : Int) < (x : Int) := Int.ofNat_lt.mpr hlt
      linarith
    . have hskip_ne : Ne skip [] := by
        intro hnil
        have h0 : skip.length = 0 := by rw [hnil]; rfl
        linarith
      cases bs with
      | nil => exact hneBs rfl
      | cons b bs' =>
        have hb : 1 <= b := hpos b (List.mem_append_right _ List.mem_cons_self)
        have hdrop' : Wbs ++ List.replicate r false =
            skip ++ u ++ (v ++ List.replicate x false) := by
          simpa only [skip, Wbs, List.append_assoc] using hdrop.symm
        by_cases hskip_ge : Wbs.length <= skip.length
        . have hdropW := congrArg (List.drop Wbs.length) hdrop'
          rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hskip_ge] at hdropW
          have hu_in_r : IsFactor u (List.replicate r false) :=
            Exists.intro (skip.drop Wbs.length) (Exists.intro (v ++ List.replicate x false)
              (by simpa only [List.append_assoc] using hdropW))
          cases hu_in_r with | _ p1 hp1 =>
          cases hp1 with | _ p2 hp2 =>
          have hrep : u = List.replicate u.length false := by
            have h1 := congrArg (List.drop p1.length) hp2
            rw [List.append_assoc, List.drop_left, List.drop_replicate] at h1
            have h2 := congrArg (List.take u.length) h1
            rw [List.take_left, List.take_replicate] at h2
            have hlenR := congrArg List.length hp2
            simp only [List.length_append, List.length_replicate] at hlenR
            have hsub : r - p1.length + p1.length = r := Nat.sub_add_cancel (by linarith)
            rw [min_eq_left (by linarith)] at h2
            exact h2.symm
          rw [hrep, wordDelta_replicate_false] at hdel
          have hsum_pos : 1 <= (b :: bs').sum := by simp only [List.sum_cons]; linarith
          have hxI : (1 : Int) <= (x : Int) := by
            rw [<- heqSum]; exact Int.ofNat_le.mpr hsum_pos
          linarith
        . have hskip_lt : skip.length < Wbs.length := not_le.mp hskip_ge
          by_cases hu_in : skip.length + u.length <= Wbs.length
          . have hW_eq : Wbs = skip ++ u ++
                ((v ++ List.replicate x false).take (Wbs.length - skip.length - u.length)) := by
              have ht := congrArg (List.take Wbs.length) hdrop'
              rw [List.take_left, List.append_assoc skip,
                list_take_append_of_ge (Nat.le_of_lt hskip_lt)] at ht
              have hsub : Wbs.length - skip.length + skip.length = Wbs.length :=
                Nat.sub_add_cancel (Nat.le_of_lt hskip_lt)
              rw [list_take_append_of_ge (by linarith), <- List.append_assoc] at ht
              exact ht
            have hltU := fact2_wordX_nonprefix_delta_lt hb bs' hW_eq hskip_ne
            rw [heqSum] at hltU
            linarith
          . have hu_gt : Wbs.length < skip.length + u.length := not_le.mp hu_in
            let k := Wbs.length - skip.length
            have hk_add : k + skip.length = Wbs.length := Nat.sub_add_cancel (Nat.le_of_lt hskip_lt)
            have hk_le : k <= u.length := by linarith
            have hW_eq : Wbs = skip ++ u.take k ++ [] := by
              have ht := congrArg (List.take Wbs.length) hdrop'
              rw [List.take_left, List.append_assoc skip,
                list_take_append_of_ge (Nat.le_of_lt hskip_lt), List.take_append] at ht
              have hkz : k - u.length = 0 := Nat.sub_eq_zero_of_le hk_le
              rw [hkz, List.take_zero, List.append_nil] at ht
              simpa using ht
            have hltU1 := fact2_wordX_nonprefix_delta_lt hb bs' hW_eq hskip_ne
            have hu2_rep : u.drop k = List.replicate (u.drop k).length false := by
              have hd := congrArg (List.drop Wbs.length) hdrop'
              rw [List.drop_left, List.append_assoc, List.drop_append] at hd
              have hsz : skip.drop Wbs.length = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hskip_lt)
              rw [hsz, List.nil_append] at hd
              have hdk : Wbs.length - skip.length = k := rfl
              rw [hdk, List.drop_append] at hd
              have hkz : k - u.length = 0 := Nat.sub_eq_zero_of_le hk_le
              rw [hkz, List.drop_zero] at hd
              have ht := congrArg (List.take (u.drop k).length) hd
              rw [List.take_left, List.take_replicate] at ht
              have hlenD := congrArg List.length hd
              simp only [List.length_append, List.length_replicate] at hlenD
              rw [min_eq_left (by linarith)] at ht
              exact ht.symm
            have hdel_split : wordDelta u = wordDelta (u.take k) + wordDelta (u.drop k) := by
              rw [<- wordDelta_append, List.take_append_drop]
            rw [hdel_split, hu2_rep, wordDelta_replicate_false] at hdel
            rw [heqSum] at hltU1
            linarith
  rcases hB with hB1 | hB2
  . cases hB1 with | _ hltSum hBle =>
    have hpre_lt : pre0'.length < pre0.length := by
      refine Classical.byContradiction (fun hge => ?_)
      exact (hpre_cmp (not_lt.mp hge)).1 hltSum
    linarith
  . cases hB2 with | _ heqSum hB2' =>
    cases hB2' with | _ hneBs hBlt =>
    have hpre_le : pre0'.length <= pre0.length := by
      refine Classical.byContradiction (fun hgt => ?_)
      have hltPre : pre0.length < pre0'.length := not_le.mp hgt
      exact (hpre_cmp (Nat.le_of_lt hltPre)).2 heqSum hneBs hltPre
    linarith

private theorem div_lt_of_lt_mul_right {x d B : Nat} (hd : 0 < d) (h : x / d < B) :
    x < d * B := by
  refine Classical.byContradiction (fun hge => ?_)
  have hle : d * B <= x := not_lt.mp hge
  have hdiv : B <= x / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hle)
  linarith

/-- `Claim 27` (`app:phiZ` of Chistikov & Vyalyi 2020) in pure `Nat`: for `1 <= n`, `6 * n <= x`,
and `x <= (wordZ n).length`, we have `Nat.log 2 (x / 12) <= minMinusRun (wordZ n) x` and
`x < 12 * 2 ^ (minMinusRun (wordZ n) x)`. -/
theorem claim27_phiZ {n x : Nat} (hn : 1 <= n) (hxLo : 6 * n <= x)
    (hxHi : x <= (wordZ n).length) :
    Nat.log 2 (x / 12) <= minMinusRun (wordZ n) x /\
    x < 12 * 2 ^ (minMinusRun (wordZ n) x) := by
  let s := Nat.log 2 (x / 6)
  have hx6_pos : 1 <= x / 6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  have h2s_le : 2 ^ s <= x / 6 := Nat.pow_log_le_self 2 (by linarith)
  have h6_2s : 6 * 2 ^ s <= x := by
    have hmul := Nat.mul_le_mul_left 6 h2s_le
    have hdiv := Nat.mul_div_le x 6
    linarith
  have hs_le_n : s <= n := by
    have hpow : 2 ^ s < 2 ^ (n + 1) := by
      have hlenZ := wordZ_length n
      have hpow1 : 1 <= 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hpow1
      have hsucc : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      linarith
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)
  have hs_le_phi : s <= minMinusRun (wordZ n) x := by
    have hs_len : s <= (wordZ n).length := by
      have hpow1 : 1 <= 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hpow1
      have hn_le : n <= 2 ^ n - 1 := by
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        linarith
      rw [wordZ_length]
      linarith
    refine le_minMinusRun_of_forall hs_len (fun w hw hlen => ?_)
    have hsplit : List.replicate n 1 = List.replicate (n - s) 1 ++ List.replicate s 1 := by
      rw [<- List.replicate_add, Nat.sub_add_cancel hs_le_n]
    have hZ_eq : wordZ n = wordX (List.replicate (n - s) 1 ++ List.replicate s 1) := by
      unfold wordZ; rw [<- hsplit]
    rw [hZ_eq] at hw
    have hneed : 2 * (wordX (List.replicate s 1)).length + 2 * (List.replicate (n - s) 1).sum <=
        w.length := by
      have hlenS : (wordX (List.replicate s 1)).length = 2 * (2 ^ s - 1) := wordZ_length s
      have hsum : (List.replicate (n - s) 1).sum = n - s := by simp
      have hpowS : 1 <= 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have hsubS : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel hpowS
      have hsubNS : n - s + s = n := Nat.sub_add_cancel hs_le_n
      rw [hlenS, hsum]
      linarith
    have hZs_in_w := fact1_wordX_append_factor_contains (List.replicate (n - s) 1)
      (List.replicate s 1) hw hneed
    have hmin_in_Zs : IsFactor (List.replicate s false) (wordX (List.replicate s 1)) := by
      have hsuf := fact3_wordX_suffix_minuses (List.replicate s 1)
      have hsum : (List.replicate s 1).sum = s := by simp
      rw [hsum] at hsuf
      exact isFactor_of_isSuffix hsuf
    exact isFactor_trans hmin_in_Zs hZs_in_w
  refine And.intro ?_ ?_
  . have hdiv_le : x / 12 <= x / 6 := Nat.div_le_div_left (by decide) (by decide)
    exact le_trans (Nat.log_mono_right hdiv_le) hs_le_phi
  . have hlt : x / 6 < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) (x / 6)
    have hlt6 : x < 6 * 2 ^ (s + 1) := div_lt_of_lt_mul_right (by decide) hlt
    have hpow_le : 2 ^ s <= 2 ^ (minMinusRun (wordZ n) x) :=
      Nat.pow_le_pow_right (by decide) hs_le_phi
    have hsucc : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hsucc] at hlt6
    linarith

/-- `Claim 28` (`app:psiZ` of Chistikov & Vyalyi 2020): for `2 <= x` and `x <= n`,
`2^x <= minRiseDist (wordZ n) x`. -/
theorem claim28_psiZ {n x : Nat} (hx : 2 <= x) (hxn : x <= n) :
    2 ^ x <= minRiseDist (wordZ n) x := by
  have hpowX_lt : 2 ^ x < (wordZ x).length := by
    rw [wordZ_length]
    have h4 : 4 <= 2 ^ x := by
      have h22 : 2 ^ 2 <= 2 ^ x := Nat.pow_le_pow_right (by decide) hx
      linarith
    have hsub : 2 ^ x - 1 + 1 = 2 ^ x := Nat.sub_add_cancel (by linarith)
    linarith
  have h2x_le_Zn : 2 ^ x <= (wordZ n).length := by
    rw [wordZ_length]
    have hpow : 2 ^ x <= 2 ^ n := Nat.pow_le_pow_right (by decide) hxn
    have h4 : 4 <= 2 ^ n := by
      have h22 : 2 ^ 2 <= 2 ^ n := Nat.pow_le_pow_right (by decide) (le_trans hx hxn)
      linarith
    have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (by linarith)
    linarith
  refine le_minRiseDist_of_forall h2x_le_Zn ?_
  have hsplit : List.replicate n 1 = List.replicate (n - x) 1 ++ List.replicate x 1 := by
    rw [<- List.replicate_add, Nat.sub_add_cancel hxn]
  unfold wordZ
  rw [hsplit]
  have hpos : forall a, Membership.mem (List.replicate (n - x) 1 ++ List.replicate x 1) a -> 1 <= a := by
    intro a ha
    rw [<- hsplit, List.mem_replicate] at ha
    rw [ha.2]
  have hsum : (List.replicate x 1).sum = x := by simp
  have hne : Ne (List.replicate x 1) [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [List.length_replicate, List.length_nil] at hl
    linarith
  exact wordX_psiSafe_of_suffix (List.replicate (n - x) 1) (List.replicate x 1) hpos
    (by rw [hsum]) (Or.inr (And.intro hsum (And.intro hne hpowX_lt)))

/-- `Claim 29` (`app:phiY` of Chistikov & Vyalyi 2020) in pure `Nat`: for `2 <= ell`, `1 <= m`,
`6 * maxHeight (wordY m ell) <= x`, `9 * 6 ^ ell <= x`, and `x <= (wordY m ell).length`,
`ell ^ ell * x < 9 * (3 * minMinusRun (wordY m ell) x) ^ ell`. -/
theorem claim29_phiY {m ell x : Nat} (hell : 2 <= ell) (_hm : 1 <= m)
    (hxH : 6 * maxHeight (wordY m ell) <= x)
    (hx6 : 9 * 6 ^ ell <= x)
    (hxHi : x <= (wordY m ell).length) :
    ell ^ ell * x < 9 * (3 * minMinusRun (wordY m ell) x) ^ ell := by
  let s := Nat.log 2 (x / 9) / ell
  have h6ell_ge : 1 <= 6 ^ ell := Nat.one_le_pow ell 6 (by decide)
  have hx9_ge : 6 ^ ell <= x / 9 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  have hs_mul_le : s * ell <= Nat.log 2 (x / 9) := by
    dsimp only [s]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have h9_2sell : 9 * 2 ^ (s * ell) <= x := by
    have h1 : 2 ^ (s * ell) <= 2 ^ (Nat.log 2 (x / 9)) :=
      Nat.pow_le_pow_right (by decide) hs_mul_le
    have h2 : 2 ^ (Nat.log 2 (x / 9)) <= x / 9 := Nat.pow_log_le_self 2 (by linarith)
    have h3 : 9 * (x / 9) <= x := Nat.mul_div_le x 9
    have h4 : 9 * 2 ^ (s * ell) <= 9 * (x / 9) := Nat.mul_le_mul_left 9 (le_trans h1 h2)
    linarith
  have hs_le_m : s <= m := by
    have hW_up := wordY_length_upper m hell
    have hpow : 2 ^ (s * ell) < 2 ^ (m * ell) := by
      have hpos : 1 <= 2 ^ (s * ell) := Nat.one_le_pow _ 2 (by decide)
      linarith
    have hlt : s * ell < m * ell := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
  have hd_ge : ell * (2 ^ s - 1) <= minMinusRun (wordY m ell) x := by
    have hlenB : ell * (2 ^ s - 1) <= (wordY m ell).length := by
      have hH_le : ell * (2 ^ s - 1) <= maxHeight (wordY m ell) := by
        rw [wordY_maxHeight]
        have hpow : 2 ^ s <= 2 ^ m := Nat.pow_le_pow_right (by decide) hs_le_m
        have hsub : 2 ^ s - 1 <= 2 ^ m - 1 := Nat.sub_le_sub_right hpow 1
        exact Nat.mul_le_mul_left ell hsub
      linarith
    refine le_minMinusRun_of_forall hlenB (fun w hw hlen => ?_)
    cases wordYParams_split hs_le_m ell with | _ top htop =>
    have hW_eq : wordY m ell = wordX (top ++ wordYParams s ell) := by
      unfold wordY; rw [htop.1]
    rw [hW_eq] at hw
    have htop_le : top.sum <= maxHeight (wordY m ell) := by
      rw [wordY_maxHeight, <- wordYParams_sum, htop.1, List.sum_append]
      linarith
    have hYs_up : (wordY s ell).length <= 3 * 2 ^ (s * ell) := wordY_length_upper s hell
    have hneed : 2 * (wordX (wordYParams s ell)).length + 2 * top.sum <= w.length := by
      change 2 * (wordY s ell).length + 2 * top.sum <= w.length
      linarith
    have hYs_in_w := fact1_wordX_append_factor_contains top (wordYParams s ell) hw hneed
    have hmin_in_Ys : IsFactor (List.replicate (ell * (2 ^ s - 1)) false)
        (wordX (wordYParams s ell)) := by
      have hsuf := fact3_wordX_suffix_minuses (wordYParams s ell)
      rw [wordYParams_sum] at hsuf
      exact isFactor_of_isSuffix hsuf
    exact isFactor_trans hmin_in_Ys hYs_in_w
  have hlog_lt : Nat.log 2 (x / 9) < (s + 1) * ell := by
    have h1 : (Nat.log 2 (x / 9)) / ell * ell + (Nat.log 2 (x / 9)) % ell =
        Nat.log 2 (x / 9) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hmod : Nat.log 2 (x / 9) % ell < ell := Nat.mod_lt _ (by linarith)
    dsimp only [s]
    rw [Nat.add_mul, Nat.one_mul]
    linarith
  have hx_lt_9pow : x < 9 * 2 ^ ((s + 1) * ell) := by
    have h1 : x / 9 < 2 ^ (Nat.log 2 (x / 9) + 1) := Nat.lt_pow_succ_log_self (by decide) (x / 9)
    have h2 : 2 ^ (Nat.log 2 (x / 9) + 1) <= 2 ^ ((s + 1) * ell) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hlog_lt)
    exact div_lt_of_lt_mul_right (by decide) (lt_of_lt_of_le h1 h2)
  have hs_ge2 : 2 <= s := by
    have h4lt : 4 ^ ell < 2 ^ ((s + 1) * ell) := by
      have h46 : 4 ^ ell <= 6 ^ ell := Nat.pow_le_pow_left (by decide) ell
      have hlt : 9 * 6 ^ ell < 9 * 2 ^ ((s + 1) * ell) := lt_of_le_of_lt hx6 hx_lt_9pow
      linarith
    have hpow4 : (2 ^ (s + 1)) ^ ell = 2 ^ ((s + 1) * ell) := (Nat.pow_mul 2 (s + 1) ell).symm
    rw [<- hpow4] at h4lt
    have hlt_base : 4 < 2 ^ (s + 1) := by
      refine Classical.byContradiction (fun hle => ?_)
      have := Nat.pow_le_pow_left (not_lt.mp hle) ell
      linarith
    by_cases hs1 : s <= 1
    . have hle : 2 ^ (s + 1) <= 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by linarith)
      linarith
    . exact not_le.mp hs1
  have h3d_ge : ell * 2 ^ (s + 1) <= 3 * minMinusRun (wordY m ell) x := by
    have h4 : 4 <= 2 ^ s := by
      have h22 : 2 ^ 2 <= 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge2
      linarith
    have hsub : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel (by linarith)
    have hsucc : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : 2 ^ (s + 1) <= 3 * (2 ^ s - 1) := by linarith
    have hmul := Nat.mul_le_mul_left ell hstep
    have hmul3 := Nat.mul_le_mul_left 3 hd_ge
    have hassoc : ell * (3 * (2 ^ s - 1)) = 3 * (ell * (2 ^ s - 1)) := by ring
    linarith
  have hpow_le : ell ^ ell * 2 ^ ((s + 1) * ell) <= (3 * minMinusRun (wordY m ell) x) ^ ell := by
    have h1 := Nat.pow_le_pow_left h3d_ge ell
    rw [Nat.mul_pow, <- Nat.pow_mul] at h1
    exact h1
  have hmul9 := Nat.mul_le_mul_left 9 hpow_le
  have hell_pos : 0 < ell ^ ell := Nat.pow_pos (by linarith)
  have hstrict : ell ^ ell * x < ell ^ ell * (9 * 2 ^ ((s + 1) * ell)) :=
    Nat.mul_lt_mul_of_pos_left hx_lt_9pow hell_pos
  have hcomm : ell ^ ell * (9 * 2 ^ ((s + 1) * ell)) = 9 * (ell ^ ell * 2 ^ ((s + 1) * ell)) := by
    ring
  linarith

private theorem exists_pow2_bracket {ell x : Nat} (hell : 2 <= ell) (hx : ell < x) :
    Exists (fun s : Nat => 1 <= s /\ ell * (2 ^ s - 1) < x /\ x <= ell * (2 ^ (s + 1) - 1)) := by
  let q := (x - 1) / ell + 1
  have hsub1 : x - 1 + 1 = x := Nat.sub_add_cancel (by linarith)
  have hq_ge2 : 2 <= q := by
    have h1 : 1 <= (x - 1) / ell := (Nat.le_div_iff_mul_le (by linarith)).mpr (by linarith)
    dsimp only [q]; linarith
  let s := Nat.log 2 q
  have hs_ge1 : 1 <= s := by
    have h1 : 1 = Nat.log 2 2 := by decide
    rw [h1]
    exact Nat.log_mono_right hq_ge2
  have h2s_le : 2 ^ s <= q := Nat.pow_log_le_self 2 (by linarith)
  have hq_lt : q < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hpow1 : 1 <= 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hsubS : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel hpow1
  have hpow2 : 1 <= 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by decide)
  have hsubS1 : 2 ^ (s + 1) - 1 + 1 = 2 ^ (s + 1) := Nat.sub_add_cancel hpow2
  refine Exists.intro s (And.intro hs_ge1 (And.intro ?_ ?_))
  . have h1 : 2 ^ s - 1 <= (x - 1) / ell := by dsimp only [q] at h2s_le; linarith
    have hmul := Nat.mul_le_mul_left ell h1
    have hdiv := Nat.mul_div_le (x - 1) ell
    linarith
  . have h1 : (x - 1) / ell < 2 ^ (s + 1) - 1 := by dsimp only [q] at hq_lt; linarith
    have h2 : x - 1 < ell * (2 ^ (s + 1) - 1) := div_lt_of_lt_mul_right (by linarith) h1
    linarith

/-- `Claim 30` (`app:psiY` of Chistikov & Vyalyi 2020) in pure `Nat` with explicit `ell >= 2` and
`ell < x` guards: for `2 <= ell`, `1 <= m`, `ell < x`, and `x <= maxHeight (wordY m ell)`,
`x ^ ell <= (2 * ell) ^ ell * minRiseDist (wordY m ell) x`. -/
theorem claim30_psiY {m ell x : Nat} (hell : 2 <= ell) (hm : 1 <= m)
    (hxLo : ell < x) (hxHi : x <= maxHeight (wordY m ell)) :
    x ^ ell <= (2 * ell) ^ ell * minRiseDist (wordY m ell) x := by
  cases exists_pow2_bracket hell hxLo with | _ s hs =>
  cases hs with | _ hs1 hs2 =>
  cases hs2 with | _ hltX hleX =>
  have hs_le_m : s <= m := by
    refine Classical.byContradiction (fun hgt => ?_)
    have hm_le : m <= s := Nat.le_of_lt (not_le.mp hgt)
    have hpow : 2 ^ m <= 2 ^ s := Nat.pow_le_pow_right (by decide) hm_le
    have hsub : 2 ^ m - 1 <= 2 ^ s - 1 := Nat.sub_le_sub_right hpow 1
    have hmul := Nat.mul_le_mul_left ell hsub
    rw [wordY_maxHeight] at hxHi
    linarith
  have h2sell_le_psi : 2 ^ (s * ell) <= minRiseDist (wordY m ell) x := by
    have hYs_lb := (claim26_wordY_length_bounds hs1 hell).1
    have h2sell_le_W : 2 ^ (s * ell) <= (wordY m ell).length := by
      have hWm_lb := (claim26_wordY_length_bounds hm hell).1
      have hpow : 2 ^ (s * ell) <= 2 ^ (m * ell) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ell hs_le_m)
      linarith
    refine le_minRiseDist_of_forall h2sell_le_W ?_
    cases wordYParams_split hs_le_m ell with | _ top htop =>
    unfold wordY
    rw [htop.1]
    have hpos : forall a, Membership.mem (top ++ wordYParams s ell) a -> 1 <= a := by
      intro a ha
      rw [<- htop.1] at ha
      exact wordYParams_pos m ell a ha
    have hsum : (wordYParams s ell).sum = ell * (2 ^ s - 1) := wordYParams_sum s ell
    exact wordX_psiSafe_of_suffix top (wordYParams s ell) hpos (by rw [hsum]; exact Nat.le_of_lt hltX)
      (Or.inl (And.intro (by rw [hsum]; exact hltX) hYs_lb))
  have hx_le_2ell : x <= (2 * ell) * 2 ^ s := by
    have hpow : 1 <= 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by decide)
    have hsub : 2 ^ (s + 1) - 1 + 1 = 2 ^ (s + 1) := Nat.sub_add_cancel hpow
    have hsucc : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 2 ^ (s + 1) - 1 <= 2 * 2 ^ s := by linarith
    have hmul := Nat.mul_le_mul_left ell h1
    have hcomm : ell * (2 * 2 ^ s) = 2 * ell * 2 ^ s := by ring
    linarith
  have hpow := Nat.pow_le_pow_left hx_le_2ell ell
  rw [Nat.mul_pow, <- Nat.pow_mul] at hpow
  exact le_trans hpow (Nat.mul_le_mul_left ((2 * ell) ^ ell) h2sell_le_psi)

/-! ## Section 3: Pure-`Nat` `Theorem 4` Width Lower Bounds (`Y(ell)` and `Z(n)`) -/

private theorem maxFactorWidthLen_le_length (W : List Bool) (k : Nat) :
    maxFactorWidthLen W k <= W.length :=
  maxFactorWidthLen_le_of_forall (fun T d i j hdw _ _ _ => by
    rw [<- hdw]; exact sliceWord_length_le T d i j)

private theorem width_add_one_ge_of_maxFactorWidthLen_lt {W : List Bool} (hW : IsDyck W)
    {k : Nat} (hk : 1 <= k) (hlt : maxFactorWidthLen W k < W.length) :
    k <= wordWidth W + 1 := by
  refine Classical.byContradiction (fun hgt => ?_)
  have hle : wordWidth W + 1 < k := not_le.mp hgt
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hwle : wordWidth W <= k - 1 := by linarith
  have hlen := length_le_maxFactorWidthLen_of_wordWidth hW hwle
  rw [hsub] at hlen
  linarith

private theorem ceil_div_mul_ge (a b : Nat) (hb : 1 <= b) :
    a <= b * ((a + b - 1) / b) := by
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ (by linarith)
  have hsub : a + b - 1 + 1 = a + b := Nat.sub_add_cancel (by linarith)
  linarith

private theorem ceil_div_le_of_le (a b : Nat) (ha : 1 <= a) (hb : 1 <= b) :
    (a + b - 1) / b <= a := by
  have hsub : a + b - 1 + 1 = a + b := Nat.sub_add_cancel (by linarith)
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hmul : a + b - 1 <= b * a := by nlinarith
  exact Nat.div_le_of_le_mul hmul

private theorem minMinusRun_le_maxHeight {W : List Bool} (hW : IsDyck W) {Q : Nat}
    (hQ : Q <= W.length) :
    minMinusRun W Q <= maxHeight W :=
  minusRun_len_le_maxHeight hW (isFactor_minMinusRun (isFactor_refl W) hQ)

private theorem recurrence_rhs_le_3k_max {Lprev H k : Nat} (hk : 2 <= k) (hH : 2 <= H) :
    2 * (k - 1) * Lprev + H + 2 <= 3 * k * max Lprev H := by
  have hM1 : Lprev <= max Lprev H := le_max_left Lprev H
  have hM2 : H <= max Lprev H := le_max_right Lprev H
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith)
  have hmul1 : 2 * (k - 1) * Lprev <= 2 * (k - 1) * max Lprev H :=
    Nat.mul_le_mul_left (2 * (k - 1)) hM1
  have hcoeff : 2 * (k - 1) + 2 <= 3 * k := by linarith
  have hmul2 : (2 * (k - 1) + 2) * max Lprev H <= 3 * k * max Lprev H :=
    Nat.mul_le_mul_right (max Lprev H) hcoeff
  rw [Nat.add_mul] at hmul2
  linarith

/-- Unconditional single-step factor-length recurrence on `wordY m ell`: for `2 <= ell`, `1 <= m`,
`18 <= maxHeight (wordY m ell)`, and `2 <= k`, `maxFactorWidthLen (wordY m ell) k` is bounded by
`max (17 * H * k * max (17 * H) (9 * 6 ^ ell)) (459 * k ^ 2 * H * (36 * k) ^ ell * max Lprev H)`. -/
theorem wordY_recurrence_step {m ell k : Nat} (hell : 2 <= ell) (hm : 1 <= m)
    (hH : 18 <= maxHeight (wordY m ell)) (hk : 2 <= k) :
    maxFactorWidthLen (wordY m ell) k <=
      max (17 * maxHeight (wordY m ell) * k * max (17 * maxHeight (wordY m ell)) (9 * 6 ^ ell))
        (459 * k ^ 2 * maxHeight (wordY m ell) * (36 * k) ^ ell *
          max (maxFactorWidthLen (wordY m ell) (k - 1)) (maxHeight (wordY m ell))) := by
  let W := wordY m ell
  let H := maxHeight W
  let L := maxFactorWidthLen W k
  let Lprev := maxFactorWidthLen W (k - 1)
  let B0 := 17 * H * k * max (17 * H) (9 * 6 ^ ell)
  by_cases hsmall : L <= B0
  . exact le_trans hsmall (le_max_left _ _)
  . refine le_trans ?_ (le_max_right _ _)
    have hbig : B0 < L := not_le.mp hsmall
    let Q := L / (17 * H * k)
    have h17Hk_pos : 0 < 17 * H * k := by
      have h1 : 0 < 17 * H := by linarith
      exact Nat.mul_pos h1 (by linarith)
    have hQ_ge : max (17 * H) (9 * 6 ^ ell) <= Q := by
      dsimp only [Q]
      exact (Nat.le_div_iff_mul_le h17Hk_pos).mpr (by
        rw [Nat.mul_comm]; exact Nat.le_of_lt hbig)
    have hQ_H : 6 * H <= Q := by
      have := le_trans (le_max_left (17 * H) (9 * 6 ^ ell)) hQ_ge
      linarith
    have hQ_6 : 9 * 6 ^ ell <= Q := le_trans (le_max_right (17 * H) (9 * 6 ^ ell)) hQ_ge
    have hQ_le_W : Q <= W.length :=
      le_trans (Nat.div_le_self L (17 * H * k)) (maxFactorWidthLen_le_length W k)
    have hphi := claim29_phiY hell hm hQ_H hQ_6 hQ_le_W
    let d := minMinusRun W Q
    let x0 := (d + 6 * k - 1) / (6 * k)
    have hQ_lt_bound : Q < 27 * k * (36 * k) ^ ell * max Lprev H := by
      by_cases hx0_big : ell < x0
      . have hd_pos : 1 <= d := by
          by_cases hd0 : d = 0
          . have hx0z : x0 = 0 := by
              dsimp only [x0]; rw [hd0, Nat.zero_add]
              exact Nat.div_eq_of_lt (Nat.sub_lt (by linarith) (by linarith))
            linarith
          . exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
        have hd_le_H : d <= H := minMinusRun_le_maxHeight (wordY_isDyck m ell) hQ_le_W
        have hx0_le_H : x0 <= H :=
          le_trans (ceil_div_le_of_le d (6 * k) hd_pos (by linarith)) hd_le_H
        have hpsi := claim30_psiY hell hm hx0_big hx0_le_H
        have hlem3 := lemma3_unconditional_recurrence (wordY_isDyck m ell) (wordY_isSymmetric m ell) hk
        have hrec_le : minRiseDist W x0 <= 3 * k * max Lprev H :=
          le_trans hlem3 (recurrence_rhs_le_3k_max hk (by linarith))
        have hd_le_6kx0 : d <= 6 * k * x0 := ceil_div_mul_ge d (6 * k) (by linarith)
        have h3d_pow : (3 * d) ^ ell <= (18 * k) ^ ell * x0 ^ ell := by
          have h1 : 3 * d <= (18 * k) * x0 := by
            have := Nat.mul_le_mul_left 3 hd_le_6kx0
            have hring : 3 * (6 * k * x0) = 18 * k * x0 := by ring
            linarith
          have h2 := Nat.pow_le_pow_left h1 ell
          rw [Nat.mul_pow (18 * k) x0 ell] at h2
          exact h2
        have hchain : (3 * d) ^ ell <= (36 * k) ^ ell * ell ^ ell * (3 * k * max Lprev H) := by
          have h1 : x0 ^ ell <= (2 * ell) ^ ell * (3 * k * max Lprev H) :=
            le_trans hpsi (Nat.mul_le_mul_left ((2 * ell) ^ ell) hrec_le)
          have h2 := le_trans h3d_pow (Nat.mul_le_mul_left ((18 * k) ^ ell) h1)
          have hmerge : (18 * k) ^ ell * ((2 * ell) ^ ell * (3 * k * max Lprev H)) =
              (36 * k) ^ ell * ell ^ ell * (3 * k * max Lprev H) := by
            have hp : (18 * k) ^ ell * (2 * ell) ^ ell = (36 * k) ^ ell * ell ^ ell := by
              rw [<- Nat.mul_pow, <- Nat.mul_pow]
              congr 1
              ring
            calc
              (18 * k) ^ ell * ((2 * ell) ^ ell * (3 * k * max Lprev H))
                  = ((18 * k) ^ ell * (2 * ell) ^ ell) * (3 * k * max Lprev H) := by ring
              _ = (36 * k) ^ ell * ell ^ ell * (3 * k * max Lprev H) := by rw [hp]
          rw [hmerge] at h2
          exact h2
        have hmul9 := Nat.mul_le_mul_left 9 hchain
        have hstrict : ell ^ ell * Q < ell ^ ell * (27 * k * (36 * k) ^ ell * max Lprev H) := by
          have hring : 9 * ((36 * k) ^ ell * ell ^ ell * (3 * k * max Lprev H)) =
              ell ^ ell * (27 * k * (36 * k) ^ ell * max Lprev H) := by ring
          rw [hring] at hmul9
          exact lt_of_lt_of_le hphi hmul9
        exact Nat.lt_of_mul_lt_mul_left hstrict
      . have hx0_le : x0 <= ell := not_lt.mp hx0_big
        have hd_le_6kell : d <= 6 * k * ell :=
          le_trans (ceil_div_mul_ge d (6 * k) (by linarith)) (Nat.mul_le_mul_left (6 * k) hx0_le)
        have h3d_pow : (3 * d) ^ ell <= (18 * k) ^ ell * ell ^ ell := by
          have h1 : 3 * d <= (18 * k) * ell := by
            have := Nat.mul_le_mul_left 3 hd_le_6kell
            have hring : 3 * (6 * k * ell) = 18 * k * ell := by ring
            linarith
          have h2 := Nat.pow_le_pow_left h1 ell
          rw [Nat.mul_pow (18 * k) ell ell] at h2
          exact h2
        have hmul9 := Nat.mul_le_mul_left 9 h3d_pow
        have hstrict : ell ^ ell * Q < ell ^ ell * (9 * (18 * k) ^ ell) := by
          have hring : 9 * ((18 * k) ^ ell * ell ^ ell) = ell ^ ell * (9 * (18 * k) ^ ell) := by
            ring
          rw [hring] at hmul9
          exact lt_of_lt_of_le hphi hmul9
        have hQ_lt9 := Nat.lt_of_mul_lt_mul_left hstrict
        have h18_le_36 : (18 * k) ^ ell <= (36 * k) ^ ell := Nat.pow_le_pow_left (by linarith) ell
        have hM_ge1 : 1 <= max Lprev H := le_trans (by linarith) (le_max_right Lprev H)
        have h9_le : 9 * (18 * k) ^ ell <= 27 * k * (36 * k) ^ ell * max Lprev H := by
          have h1 : 9 * (18 * k) ^ ell <= 27 * k * (36 * k) ^ ell :=
            Nat.mul_le_mul (by linarith) h18_le_36
          have h2 := Nat.mul_le_mul_left (27 * k * (36 * k) ^ ell) hM_ge1
          linarith
        exact lt_of_lt_of_le hQ_lt9 h9_le
    have hL_lt : L < 17 * H * k * (27 * k * (36 * k) ^ ell * max Lprev H) :=
      div_lt_of_lt_mul_right h17Hk_pos hQ_lt_bound
    have hring : 17 * H * k * (27 * k * (36 * k) ^ ell * max Lprev H) =
        459 * k ^ 2 * H * (36 * k) ^ ell * max Lprev H := by ring
    rw [hring] at hL_lt
    exact Nat.le_of_lt hL_lt

/-- Closed-form pure-`Nat` upper bound on `maxFactorWidthLen (wordY m ell) k`: for `2 <= ell`,
`1 <= m`, `18 <= maxHeight (wordY m ell)`, and `2 <= k`,
`maxFactorWidthLen (wordY m ell) k <= (36 * k) ^ (2 * k * ell) * (maxHeight (wordY m ell)) ^ k`. -/
theorem wordY_maxFactorWidthLen_le {m ell k : Nat} (hell : 2 <= ell) (hm : 1 <= m)
    (hH : 18 <= maxHeight (wordY m ell)) (hk : 2 <= k) :
    maxFactorWidthLen (wordY m ell) k <=
      (36 * k) ^ (2 * k * ell) * (maxHeight (wordY m ell)) ^ k := by
  let W := wordY m ell
  let H := maxHeight W
  have hHpos : 1 <= H := by linarith
  have hstep_b1 : forall j : Nat, 2 <= j ->
      17 * H * j * (17 * H) <= (36 * j) ^ (2 * j * ell) * H ^ j := by
    intro j hj
    have h289 : 289 * j <= (36 * j) ^ (2 * j * ell) := by
      have h1 : 289 * j <= (36 * j) ^ 2 := by nlinarith
      have hexp : 2 <= 2 * j * ell := by nlinarith
      exact le_trans h1 (Nat.pow_le_pow_right (by linarith) hexp)
    have hHpow : H ^ 2 <= H ^ j := Nat.pow_le_pow_right hHpos hj
    have hring : 17 * H * j * (17 * H) = (289 * j) * H ^ 2 := by ring
    rw [hring]
    exact Nat.mul_le_mul h289 hHpow
  have hstep_b2 : forall j : Nat, 2 <= j ->
      17 * H * j * (9 * 6 ^ ell) <= (36 * j) ^ (2 * j * ell) * H ^ j := by
    intro j hj
    have h153 : 153 * j <= (36 * j) ^ ell := by
      have h1 : 153 * j <= (36 * j) ^ 2 := by nlinarith
      exact le_trans h1 (Nat.pow_le_pow_right (by linarith) hell)
    have h6pow : 6 ^ ell <= (36 * j) ^ ell := Nat.pow_le_pow_left (by linarith) ell
    have hprod : 153 * j * 6 ^ ell <= (36 * j) ^ (2 * j * ell) := by
      have h1 := Nat.mul_le_mul h153 h6pow
      rw [<- Nat.pow_add] at h1
      have hexp : ell + ell <= 2 * j * ell := by nlinarith
      exact le_trans h1 (Nat.pow_le_pow_right (by linarith) hexp)
    have hHpow : H <= H ^ j := by
      have h1 : H ^ 1 <= H ^ j := Nat.pow_le_pow_right hHpos (by linarith)
      simpa using h1
    have hring : 17 * H * j * (9 * 6 ^ ell) = (153 * j * 6 ^ ell) * H := by ring
    rw [hring]
    exact Nat.mul_le_mul hprod hHpow
  have hstep_all : forall j : Nat, 2 <= j ->
      maxFactorWidthLen W j <= (36 * j) ^ (2 * j * ell) * H ^ j := by
    intro j
    induction j with
    | zero => intro h0; exact absurd h0 (by decide)
    | succ j' ih =>
      intro hj
      have hrec := wordY_recurrence_step (k := j' + 1) hell hm hH hj
      refine le_trans hrec (max_le ?_ ?_)
      . by_cases hmax : 17 * H <= 9 * 6 ^ ell
        . rw [max_eq_right hmax]; exact hstep_b2 (j' + 1) hj
        . rw [max_eq_left (Nat.le_of_lt (not_le.mp hmax))]; exact hstep_b1 (j' + 1) hj
      . by_cases hj1 : j' = 1
        . subst hj1
          have hL1 : maxFactorWidthLen W 1 <= 4 * H := lemma2_width_one_len_le W
          have hM : max (maxFactorWidthLen W 1) H <= 4 * H := max_le hL1 (by linarith)
          have hmul := Nat.mul_le_mul_left (459 * (1 + 1) ^ 2 * H * (36 * (1 + 1)) ^ ell) hM
          have hring : 459 * (1 + 1) ^ 2 * H * (36 * (1 + 1)) ^ ell * (4 * H) =
              (7344 * 72 ^ ell) * H ^ 2 := by ring
          have hcoeff : 7344 * 72 ^ ell <= 72 ^ (4 * ell) := by
            have h7344 : 7344 <= 72 ^ 3 := by decide
            have hexp : 3 <= 3 * ell := by linarith
            have h1 : 7344 <= 72 ^ (3 * ell) := le_trans h7344 (Nat.pow_le_pow_right (by decide) hexp)
            have h2 := Nat.mul_le_mul_right (72 ^ ell) h1
            rw [<- Nat.pow_add, show 3 * ell + ell = 4 * ell by ring] at h2
            exact h2
          have hmulH := Nat.mul_le_mul_right (H ^ 2) hcoeff
          change _ <= 72 ^ (4 * ell) * H ^ 2
          linarith
        . have hj'2 : 2 <= j' := by
            cases j' with
            | zero => exact absurd hj (by decide)
            | succ j'' =>
              cases j'' with
              | zero => exact False.elim (hj1 rfl)
              | succ _ => linarith
          have hprev := ih hj'2
          have hH_le_prev : H <= (36 * j') ^ (2 * j' * ell) * H ^ j' := by
            have h1 : 1 <= (36 * j') ^ (2 * j' * ell) := Nat.one_le_pow _ _ (by linarith)
            have h2 : H <= H ^ j' := by
              have := Nat.pow_le_pow_right hHpos (by linarith : 1 <= j')
              simpa using this
            have h3 := Nat.mul_le_mul h1 h2
            linarith
          have hM : max (maxFactorWidthLen W j') H <= (36 * j') ^ (2 * j' * ell) * H ^ j' :=
            max_le hprev hH_le_prev
          have hbase : (36 * j') ^ (2 * j' * ell) <= (36 * (j' + 1)) ^ (2 * j' * ell) :=
            Nat.pow_le_pow_left (by linarith) _
          have hM' : max (maxFactorWidthLen W j') H <=
              (36 * (j' + 1)) ^ (2 * j' * ell) * H ^ j' :=
            le_trans hM (Nat.mul_le_mul_right (H ^ j') hbase)
          have h459 : 459 * (j' + 1) ^ 2 <= (36 * (j' + 1)) ^ ell := by
            have h1 : 459 * (j' + 1) ^ 2 <= (36 * (j' + 1)) ^ 2 := by nlinarith
            exact le_trans h1 (Nat.pow_le_pow_right (by linarith) hell)
          have hmul1 := Nat.mul_le_mul_left
            (459 * (j' + 1) ^ 2 * H * (36 * (j' + 1)) ^ ell) hM'
          have hring1 : 459 * (j' + 1) ^ 2 * H * (36 * (j' + 1)) ^ ell *
              ((36 * (j' + 1)) ^ (2 * j' * ell) * H ^ j') =
              459 * (j' + 1) ^ 2 * (36 * (j' + 1)) ^ (ell + 2 * j' * ell) * H ^ (j' + 1) := by
            rw [Nat.pow_add, Nat.pow_succ]
            ring
          rw [hring1] at hmul1
          have hmul2 := Nat.mul_le_mul_right
            ((36 * (j' + 1)) ^ (ell + 2 * j' * ell) * H ^ (j' + 1)) h459
          have hcombine : (36 * (j' + 1)) ^ ell *
              ((36 * (j' + 1)) ^ (ell + 2 * j' * ell) * H ^ (j' + 1)) =
              (36 * (j' + 1)) ^ (2 * (j' + 1) * ell) * H ^ (j' + 1) := by
            rw [<- Nat.mul_assoc, <- Nat.pow_add]
            congr 2
            ring
          rw [hcombine] at hmul2
          rw [<- Nat.mul_assoc (459 * (j' + 1) ^ 2)] at hmul2
          exact le_trans hmul1 hmul2
  exact hstep_all k hk

/-- Hard stretched-tree Dyck word family `Y(ell) := Y(Nat.log 2 (ell ^ ell), ell)` witnessing
`Theorem 4` of Chistikov & Vyalyi 2020 in pure `Nat`. -/
def wordYHard (ell : Nat) : List Bool :=
  wordY (Nat.log 2 (ell ^ ell)) ell

/-- `wordYHard ell` is a valid Dyck word. -/
theorem wordYHard_isDyck (ell : Nat) : IsDyck (wordYHard ell) :=
  wordY_isDyck _ ell

/-- `wordYHard ell` is symmetric. -/
theorem wordYHard_isSymmetric (ell : Nat) : IsSymmetric (wordYHard ell) :=
  wordY_isSymmetric _ ell

/-- Exact pure-`Nat` length bounds for `wordYHard ell`: for `2 <= ell`,
`2 ^ (Nat.log 2 (ell ^ ell) * ell) <= (wordYHard ell).length <= 3 * (ell ^ ell) ^ ell`. -/
theorem wordYHard_length_bounds {ell : Nat} (hell : 2 <= ell) :
    2 ^ (Nat.log 2 (ell ^ ell) * ell) <= (wordYHard ell).length /\
    (wordYHard ell).length <= 3 * (ell ^ ell) ^ ell := by
  let m := Nat.log 2 (ell ^ ell)
  have hm1 : 1 <= m := by
    have h4 : 2 <= ell ^ ell := by
      have h1 : 2 ^ 2 <= ell ^ ell := le_trans (Nat.pow_le_pow_left hell 2)
        (Nat.pow_le_pow_right (by linarith) hell)
      linarith
    have hlog2 : 1 = Nat.log 2 2 := by decide
    rw [hlog2]
    exact Nat.log_mono_right h4
  have h26 := claim26_wordY_length_bounds hm1 hell
  refine And.intro h26.1 ?_
  have h2m : 2 ^ m <= ell ^ ell :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.pow_pos (by linarith)))
  have hpow : 2 ^ (m * ell) <= (ell ^ ell) ^ ell := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left h2m ell
  exact le_trans h26.2 (Nat.mul_le_mul_left 3 hpow)

private theorem pow_81_bound {ell : Nat} (hell : 128 <= ell) :
    8 * ell * 9 ^ (2 * ell) <= ell ^ ell := by
  have hbase : 2 * 81 ^ 2 <= 128 ^ 2 := by decide
  have h10 : 2 ^ 10 * 81 ^ 20 <= 128 ^ 20 := by
    have hp := Nat.pow_le_pow_left hbase 10
    rw [Nat.mul_pow, <- Nat.pow_mul, <- Nat.pow_mul] at hp
    exact hp
  have hrem : 81 ^ (ell - 20) <= 128 ^ (ell - 20) := Nat.pow_le_pow_left (by decide) _
  have hmul := Nat.mul_le_mul h10 hrem
  have hsub20 : ell - 20 + 20 = ell := Nat.sub_add_cancel (by linarith)
  have hL : 2 ^ 10 * 81 ^ 20 * 81 ^ (ell - 20) = 2 ^ 10 * 9 ^ (2 * ell) := by
    rw [Nat.mul_assoc, <- Nat.pow_add, show 20 + (ell - 20) = ell by linarith,
      show (81 : Nat) = 9 ^ 2 by decide, <- Nat.pow_mul]
  have hR : 128 ^ 20 * 128 ^ (ell - 20) = 128 ^ ell := by
    rw [<- Nat.pow_add, show 20 + (ell - 20) = ell by linarith]
  rw [hL, hR] at hmul
  have h128_split : 128 ^ ell = 128 * 128 ^ (ell - 1) := by
    have hsub1 : ell - 1 + 1 = ell := Nat.sub_add_cancel (by linarith)
    conv_lhs => rw [<- hsub1, Nat.pow_succ, Nat.mul_comm]
  have h128_le_ell : 128 ^ (ell - 1) <= ell ^ (ell - 1) := Nat.pow_le_pow_left hell _
  have hmul_ell : 2 ^ 10 * 9 ^ (2 * ell) * ell <= 128 * ell ^ ell := by
    have h1 := Nat.mul_le_mul_right ell hmul
    rw [h128_split] at h1
    have h2 : 128 * 128 ^ (ell - 1) * ell <= 128 * ell ^ (ell - 1) * ell :=
      Nat.mul_le_mul_right ell (Nat.mul_le_mul_left 128 h128_le_ell)
    have hsub1 : ell - 1 + 1 = ell := Nat.sub_add_cancel (by linarith)
    have hpow_ell : ell ^ (ell - 1) * ell = ell ^ ell := by
      rw [<- Nat.pow_succ, Nat.succ_eq_add_one, hsub1]
    rw [Nat.mul_assoc 128 (ell ^ (ell - 1)) ell, hpow_ell] at h2
    exact le_trans h1 h2
  have hringL : 2 ^ 10 * 9 ^ (2 * ell) * ell = 128 * (8 * ell * 9 ^ (2 * ell)) := by ring
  rw [hringL] at hmul_ell
  exact Nat.le_of_mul_le_mul_left hmul_ell (by decide)

/-- Strict factor-length separation for `wordYHard ell`: for every `ell >= 128` and `2 <= k` with
`4 * k <= ell`, `maxFactorWidthLen (wordYHard ell) k < (wordYHard ell).length`. -/
theorem wordYHard_maxFactorWidthLen_lt {ell k : Nat} (hell : 128 <= ell)
    (hk : 2 <= k) (hk4 : 4 * k <= ell) :
    maxFactorWidthLen (wordYHard ell) k < (wordYHard ell).length := by
  let m := Nat.log 2 (ell ^ ell)
  have hell2 : 2 <= ell := by linarith
  have hm1 : 1 <= m := by
    have h2 : 2 <= ell ^ ell := by
      have := Nat.pow_le_pow_left hell 1
      have hpow := Nat.pow_le_pow_right (by linarith : 1 <= ell) (by linarith : 1 <= ell)
      linarith
    have hlog2 : 1 = Nat.log 2 2 := by decide
    rw [hlog2]
    exact Nat.log_mono_right h2
  have hH_ge : 18 <= maxHeight (wordY m ell) := by
    rw [wordY_maxHeight]
    have h2m : 2 <= 2 ^ m := by
      have := Nat.pow_le_pow_right (by decide : 1 <= 2) hm1
      simpa using this
    have hsub : 1 <= 2 ^ m - 1 := by
      have := Nat.sub_add_cancel (by linarith : 1 <= 2 ^ m); linarith
    have hmul := Nat.mul_le_mul_left ell hsub
    linarith
  have hup := wordY_maxFactorWidthLen_le hell2 hm1 hH_ge hk
  have hlb := (wordYHard_length_bounds hell2).1
  change maxFactorWidthLen (wordY m ell) k < (wordY m ell).length
  have hH_lt : maxHeight (wordY m ell) <= ell * 2 ^ m := by
    rw [wordY_maxHeight]
    exact Nat.mul_le_mul_left ell (Nat.sub_le (2 ^ m) 1)
  have hLHS_le : (36 * k) ^ (2 * k * ell) * (maxHeight (wordY m ell)) ^ k <=
      (36 * k) ^ (2 * k * ell) * ell ^ k * 2 ^ (m * k) := by
    have h1 := Nat.pow_le_pow_left hH_lt k
    rw [Nat.mul_pow, <- Nat.pow_mul] at h1
    have h2 := Nat.mul_le_mul_left ((36 * k) ^ (2 * k * ell)) h1
    rw [<- Nat.mul_assoc] at h2
    exact h2
  have hk_lt_ell : k < ell := by linarith
  have hsub_ek : ell - k + k = ell := Nat.sub_add_cancel (Nat.le_of_lt hk_lt_ell)
  have hpow_split : 2 ^ (m * ell) = 2 ^ (m * (ell - k)) * 2 ^ (m * k) := by
    rw [<- Nat.pow_add, <- Nat.mul_add, hsub_ek]
  have hcore : (36 * k) ^ (2 * k * ell) * ell ^ k < 2 ^ (m * (ell - k)) := by
    have hpow4_lt : ((36 * k) ^ (2 * k * ell) * ell ^ k) ^ 4 < (2 ^ (m * (ell - k))) ^ 4 := by
      have h36k : 36 * k <= 9 * ell := by linarith
      have h1 : ((36 * k) ^ (2 * k * ell)) ^ 4 <= (9 * ell) ^ (2 * ell * ell) := by
        rw [<- Nat.pow_mul]
        have ha : (36 * k) ^ (2 * k * ell * 4) <= (9 * ell) ^ (2 * k * ell * 4) :=
          Nat.pow_le_pow_left h36k _
        have hexp : 2 * k * ell * 4 <= 2 * ell * ell := by
          have := Nat.mul_le_mul_left (2 * ell) hk4
          linarith
        exact le_trans ha (Nat.pow_le_pow_right (by linarith) hexp)
      have h2 : (ell ^ k) ^ 4 <= ell ^ ell := by
        rw [<- Nat.pow_mul]
        exact Nat.pow_le_pow_right (by linarith) (by linarith)
      have hL4 : ((36 * k) ^ (2 * k * ell) * ell ^ k) ^ 4 <=
          (9 * ell) ^ (2 * ell * ell) * ell ^ ell := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul h1 h2
      have h3ell_le : 3 * ell <= (ell - k) * 4 := by linarith
      have hR4 : 2 ^ (3 * m * ell) <= (2 ^ (m * (ell - k))) ^ 4 := by
        rw [<- Nat.pow_mul]
        have hexp : 3 * m * ell <= m * (ell - k) * 4 := by
          have := Nat.mul_le_mul_left m h3ell_le
          linarith
        exact Nat.pow_le_pow_right (by decide) hexp
      have hlog_strict : ell ^ ell < 2 * 2 ^ m := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ell ^ ell)
        rw [Nat.pow_succ, Nat.mul_comm] at h
        exact h
      have hpow_strict : (ell ^ ell) ^ (3 * ell) < (2 * 2 ^ m) ^ (3 * ell) :=
        Nat.pow_lt_pow_left hlog_strict (by linarith)
      have hR_mul : (2 * 2 ^ m) ^ (3 * ell) = 2 ^ (3 * ell) * 2 ^ (3 * m * ell) := by
        rw [Nat.mul_pow, <- Nat.pow_mul]
        congr 2
        ring
      rw [hR_mul] at hpow_strict
      have h81 := pow_81_bound hell
      have h81_pow := Nat.pow_le_pow_left h81 ell
      have hL_mul : 2 ^ (3 * ell) * ((9 * ell) ^ (2 * ell * ell) * ell ^ ell) <=
          (ell ^ ell) ^ (3 * ell) := by
        have hlhs_eq : 2 ^ (3 * ell) * ((9 * ell) ^ (2 * ell * ell) * ell ^ ell) =
            (8 * ell * 9 ^ (2 * ell)) ^ ell * ell ^ (2 * ell * ell) := by
          have h23 : 2 ^ (3 * ell) = 8 ^ ell := Nat.pow_mul 2 3 ell
          rw [h23, Nat.mul_pow 9 ell (2 * ell * ell), Nat.mul_pow (8 * ell) (9 ^ (2 * ell)) ell,
            Nat.mul_pow 8 ell ell, <- Nat.pow_mul 9 (2 * ell) ell]
          ring
        have hrhs_eq : (ell ^ ell) ^ (3 * ell) = (ell ^ ell) ^ ell * ell ^ (2 * ell * ell) := by
          rw [<- Nat.pow_mul, <- Nat.pow_mul, <- Nat.pow_add]
          congr 1
          ring
        rw [hlhs_eq, hrhs_eq]
        exact Nat.mul_le_mul_right (ell ^ (2 * ell * ell)) h81_pow
      have hstrict_mul : 2 ^ (3 * ell) * ((36 * k) ^ (2 * k * ell) * ell ^ k) ^ 4 <
          2 ^ (3 * ell) * (2 ^ (m * (ell - k))) ^ 4 := by
        have h1 := Nat.mul_le_mul_left (2 ^ (3 * ell)) hL4
        have h2 := Nat.mul_le_mul_left (2 ^ (3 * ell)) hR4
        exact lt_of_le_of_lt (le_trans h1 hL_mul) (lt_of_lt_of_le hpow_strict h2)
      exact Nat.lt_of_mul_lt_mul_left hstrict_mul
    refine Classical.byContradiction (fun hge => ?_)
    have := Nat.pow_le_pow_left (not_lt.mp hge) 4
    linarith
  have h2mk_pos : 0 < 2 ^ (m * k) := Nat.pow_pos (by decide)
  have hmul_strict := Nat.mul_lt_mul_of_pos_right hcore h2mk_pos
  rw [<- hpow_split] at hmul_strict
  exact lt_of_le_of_lt (le_trans hup hLHS_le) (lt_of_lt_of_le hmul_strict hlb)

/-- `Theorem 4` (`lwr-sqrtlog` of Chistikov & Vyalyi 2020) for `Y(ell)`: for every `ell >= 128`,
`ell / 5 <= wordWidth (wordYHard ell)` and `ell / 4 <= wordWidth (wordYHard ell) + 1`. -/
theorem thm4_wordYHard_width_lower_bound {ell : Nat} (hell : 128 <= ell) :
    ell / 5 <= wordWidth (wordYHard ell) /\ ell / 4 <= wordWidth (wordYHard ell) + 1 := by
  have hk4_ge2 : 2 <= ell / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  have hk4_mul : 4 * (ell / 4) <= ell := Nat.mul_div_le ell 4
  have hlt4 := wordYHard_maxFactorWidthLen_lt hell hk4_ge2 hk4_mul
  have hb4 := width_add_one_ge_of_maxFactorWidthLen_lt (wordYHard_isDyck ell) (by linarith) hlt4
  have hk5_ge2 : 2 <= ell / 5 + 1 := by
    have : 1 <= ell / 5 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
    linarith
  have hk5_mul : 4 * (ell / 5 + 1) <= ell := by
    have hdiv : 5 * (ell / 5) <= ell := Nat.mul_div_le ell 5
    have hge4 : 4 <= ell / 5 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
    linarith
  have hlt5 := wordYHard_maxFactorWidthLen_lt hell hk5_ge2 hk5_mul
  have hb5 := width_add_one_ge_of_maxFactorWidthLen_lt (wordYHard_isDyck ell) (by linarith) hlt5
  exact And.intro (by linarith) hb4

/-- Bundled pure-`Nat` witness form of `Theorem 4` (`lwr-sqrtlog`) for downstream OCA/NFA lower
bounds (`Theorem 5` and `Corollary 2`): for every `ell >= 128`, `wordYHard ell` is a symmetric
Dyck word with `ell / 5 <= wordWidth (wordYHard ell)` and
`2 ^ (Nat.log 2 (ell ^ ell) * ell) <= (wordYHard ell).length <= 3 * (ell ^ ell) ^ ell`. -/
theorem thm4_wordYHard_asymptotic_witness {ell : Nat} (hell : 128 <= ell) :
    IsDyck (wordYHard ell) /\
    IsSymmetric (wordYHard ell) /\
    ell / 5 <= wordWidth (wordYHard ell) /\
    2 ^ (Nat.log 2 (ell ^ ell) * ell) <= (wordYHard ell).length /\
    (wordYHard ell).length <= 3 * (ell ^ ell) ^ ell := by
  have hlen := wordYHard_length_bounds (by linarith : 2 <= ell)
  have hwd := thm4_wordYHard_width_lower_bound hell
  exact And.intro (wordYHard_isDyck ell)
    (And.intro (wordYHard_isSymmetric ell)
      (And.intro hwd.1 (And.intro hlen.1 hlen.2)))

/-- Unconditional single-step factor-length recurrence for complete-binary-tree words `wordZ n`:
for `18 <= n` and `2 <= k`,
`maxFactorWidthLen (wordZ n) k <= 204 * n * k * (3 * k * max (maxFactorWidthLen (wordZ n) (k - 1)) n) ^ (6 * k)`. -/
theorem wordZ_recurrence_step {n k : Nat} (hn : 18 <= n) (hk : 2 <= k) :
    maxFactorWidthLen (wordZ n) k <=
      204 * n * k * (3 * k * max (maxFactorWidthLen (wordZ n) (k - 1)) n) ^ (6 * k) := by
  let W := wordZ n
  let L := maxFactorWidthLen W k
  let Lprev := maxFactorWidthLen W (k - 1)
  let M := max Lprev n
  have hM_ge_n : n <= M := le_max_right Lprev n
  have h3kM_ge : 2 <= 3 * k * M := by nlinarith
  have h17nk_pos : 0 < 17 * n * k := by
    have h1 : 0 < 17 * n := by linarith
    exact Nat.mul_pos h1 (by linarith)
  let Q := L / (17 * n * k)
  by_cases hQ_small : Q < 6 * n
  . have hL_lt : L < 17 * n * k * (6 * n) := div_lt_of_lt_mul_right h17nk_pos hQ_small
    have hpow1 : 3 * k * M <= (3 * k * M) ^ (6 * k) := by
      have h := Nat.pow_le_pow_right (by linarith : 1 <= 3 * k * M) (by linarith : 1 <= 6 * k)
      simpa using h
    have hM_le_pow : n <= (3 * k * M) ^ (6 * k) := by nlinarith
    have hmul := Nat.mul_le_mul_left (204 * n * k) hM_le_pow
    have hring : 17 * n * k * (6 * n) <= 204 * n * k * n := by nlinarith
    exact Nat.le_of_lt (lt_of_lt_of_le hL_lt (le_trans hring hmul))
  . have hQ_ge : 6 * n <= Q := not_lt.mp hQ_small
    have hQ_le_W : Q <= W.length :=
      le_trans (Nat.div_le_self L (17 * n * k)) (maxFactorWidthLen_le_length W k)
    have hphi := (claim27_phiZ (by linarith) hQ_ge hQ_le_W).2
    let d := minMinusRun W Q
    let x0 := (d + 6 * k - 1) / (6 * k)
    have hQ_lt : Q < 12 * (3 * k * M) ^ (6 * k) := by
      by_cases hx0_ge2 : 2 <= x0
      . have hd_pos : 1 <= d := by
          by_cases hd0 : d = 0
          . have hx0z : x0 = 0 := by
              dsimp only [x0]; rw [hd0, Nat.zero_add]
              exact Nat.div_eq_of_lt (Nat.sub_lt (by linarith) (by linarith))
            linarith
          . exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
        have hd_le_n : d <= n := by
          have := minMinusRun_le_maxHeight (wordZ_isDyck n) hQ_le_W
          rw [wordZ_maxHeight] at this
          exact this
        have hx0_le_n : x0 <= n :=
          le_trans (ceil_div_le_of_le d (6 * k) hd_pos (by linarith)) hd_le_n
        have hpsi := claim28_psiZ hx0_ge2 hx0_le_n
        have hlem3 := lemma3_unconditional_recurrence (wordZ_isDyck n) (wordZ_isSymmetric n) hk
        rw [wordZ_maxHeight] at hlem3
        have hrec_le : minRiseDist W x0 <= 3 * k * M :=
          le_trans hlem3 (recurrence_rhs_le_3k_max hk (by linarith))
        have h2x0_le : 2 ^ x0 <= 3 * k * M := le_trans hpsi hrec_le
        have hd_le_6kx0 : d <= 6 * k * x0 := ceil_div_mul_ge d (6 * k) (by linarith)
        have h2d_le : 2 ^ d <= (3 * k * M) ^ (6 * k) := by
          have h1 : 2 ^ d <= 2 ^ (x0 * (6 * k)) :=
            Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hd_le_6kx0)
          rw [Nat.pow_mul] at h1
          exact le_trans h1 (Nat.pow_le_pow_left h2x0_le (6 * k))
        exact lt_of_lt_of_le hphi (Nat.mul_le_mul_left 12 h2d_le)
      . have hx0_le1 : x0 <= 1 := Nat.le_of_lt_succ (not_le.mp hx0_ge2)
        have hd_le_6k : d <= 6 * k := by
          have h1 : d <= 6 * k * x0 := ceil_div_mul_ge d (6 * k) (by linarith)
          have h2 := Nat.mul_le_mul_left (6 * k) hx0_le1
          linarith
        have h2d_le : 2 ^ d <= (3 * k * M) ^ (6 * k) :=
          le_trans (Nat.pow_le_pow_right (by decide) hd_le_6k) (Nat.pow_le_pow_left h3kM_ge (6 * k))
        exact lt_of_lt_of_le hphi (Nat.mul_le_mul_left 12 h2d_le)
    have hL_lt : L < 17 * n * k * (12 * (3 * k * M) ^ (6 * k)) :=
      div_lt_of_lt_mul_right h17nk_pos hQ_lt
    have hring : 17 * n * k * (12 * (3 * k * M) ^ (6 * k)) =
        204 * n * k * (3 * k * M) ^ (6 * k) := by ring
    rw [hring] at hL_lt
    exact Nat.le_of_lt hL_lt

/-- Closed-form pure-`Nat` upper bound on `maxFactorWidthLen (wordZ n) K`: for `18 <= n` and
`2 <= K`, `maxFactorWidthLen (wordZ n) K <= (204 * n * K) ^ ((13 * K) ^ (K - 1))`. -/
theorem wordZ_maxFactorWidthLen_le {n K : Nat} (hn : 18 <= n) (hK : 2 <= K) :
    maxFactorWidthLen (wordZ n) K <= (204 * n * K) ^ ((13 * K) ^ (K - 1)) := by
  let B := 204 * n * K
  have hB_ge : 1 <= B := by dsimp only [B]; nlinarith
  have haux : forall j : Nat, 1 <= j -> j <= K ->
      max (maxFactorWidthLen (wordZ n) j) n <= B ^ ((13 * K) ^ (j - 1)) := by
    intro j
    induction j with
    | zero => intro h0 _; exact absurd h0 (by decide)
    | succ j' ih =>
      intro _ hjK
      cases j' with
      | zero =>
        simp only [Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.pow_one]
        have hL1 : maxFactorWidthLen (wordZ n) 1 <= 4 * n := by
          have := lemma2_width_one_len_le (wordZ n)
          rw [wordZ_maxHeight] at this
          exact this
        have h4n_le : 4 * n <= B := by dsimp only [B]; nlinarith
        exact max_le (le_trans hL1 h4n_le) (by dsimp only [B]; nlinarith)
      | succ j'' =>
        let j1 := j'' + 1
        have hj1_succ : j1 + 1 <= K := hjK
        have hj1_ge1 : 1 <= j1 := by dsimp only [j1]; linarith
        have hj1_leK : j1 <= K := by linarith
        let E := (13 * K) ^ (j1 - 1)
        have hprev : max (maxFactorWidthLen (wordZ n) j1) n <= B ^ E := ih hj1_ge1 hj1_leK
        have hrec := wordZ_recurrence_step (k := j1 + 1) hn (by linarith)
        have hE_ge1 : 1 <= E := Nat.one_le_pow _ _ (by linarith)
        have hcoef1 : 204 * n * (j1 + 1) <= B := by dsimp only [B]; nlinarith
        have hcoef2 : 3 * (j1 + 1) <= B := by dsimp only [B]; nlinarith
        have hbase_le : 3 * (j1 + 1) * max (maxFactorWidthLen (wordZ n) j1) n <= B ^ (E + 1) := by
          have h1 := Nat.mul_le_mul hcoef2 hprev
          rw [Nat.pow_succ, Nat.mul_comm (B ^ E) B]
          exact h1
        have hpow_le : (3 * (j1 + 1) * max (maxFactorWidthLen (wordZ n) j1) n) ^ (6 * (j1 + 1)) <=
            B ^ ((E + 1) * (6 * K)) := by
          have h1 := Nat.pow_le_pow_left hbase_le (6 * (j1 + 1))
          rw [<- Nat.pow_mul] at h1
          have h2 : (E + 1) * (6 * (j1 + 1)) <= (E + 1) * (6 * K) :=
            Nat.mul_le_mul_left (E + 1) (by linarith)
          exact le_trans h1 (Nat.pow_le_pow_right hB_ge h2)
        have hL_le : maxFactorWidthLen (wordZ n) (j1 + 1) <= B ^ (1 + (E + 1) * (6 * K)) := by
          have h1 := Nat.mul_le_mul hcoef1 hpow_le
          have hpow1 : B * B ^ ((E + 1) * (6 * K)) = B ^ (1 + (E + 1) * (6 * K)) := by
            rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
          rw [hpow1] at h1
          exact le_trans hrec h1
        have hexp_le : 1 + (E + 1) * (6 * K) <= (13 * K) ^ j1 := by
          have hsub : j1 - 1 + 1 = j1 := Nat.sub_add_cancel hj1_ge1
          have hpowE : (13 * K) ^ j1 = (13 * K) * E := by
            dsimp only [E]; conv_lhs => rw [<- hsub, Nat.pow_succ, Nat.mul_comm]
          rw [hpowE]
          have h6K1 : 6 * K + 1 <= 7 * K * E := by
            have h1 : 6 * K + 1 <= 7 * K := by linarith
            have h2 := Nat.mul_le_mul_left (7 * K) hE_ge1
            linarith
          nlinarith
        have hL_final : maxFactorWidthLen (wordZ n) (j1 + 1) <= B ^ ((13 * K) ^ j1) :=
          le_trans hL_le (Nat.pow_le_pow_right hB_ge hexp_le)
        have hn_le : n <= B ^ ((13 * K) ^ j1) := by
          have h1 : n <= B := by dsimp only [B]; nlinarith
          have h2 : B <= B ^ ((13 * K) ^ j1) := by
            have h := Nat.pow_le_pow_right hB_ge (Nat.one_le_pow j1 (13 * K) (by linarith))
            simpa using h
          exact le_trans h1 h2
        simpa only [Nat.add_sub_cancel] using max_le hL_final hn_le
  exact le_trans (le_max_left _ _) (haux K (by linarith) le_rfl)

/-- Conditional width lower bound for `wordZ n`: whenever `18 <= n`, `2 <= K`, and
`(13 * K) ^ (K - 1) * (Nat.log 2 (204 * n * K) + 1) <= n`, we have
`maxFactorWidthLen (wordZ n) K < (wordZ n).length` and `K <= wordWidth (wordZ n) + 1`. -/
theorem thm4_wordZ_width_lower_bound_of_cond {n K : Nat} (hn : 18 <= n) (hK : 2 <= K)
    (hcond : (13 * K) ^ (K - 1) * (Nat.log 2 (204 * n * K) + 1) <= n) :
    maxFactorWidthLen (wordZ n) K < (wordZ n).length /\ K <= wordWidth (wordZ n) + 1 := by
  have hup := wordZ_maxFactorWidthLen_le hn hK
  have hlog : 204 * n * K < 2 ^ (Nat.log 2 (204 * n * K) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (204 * n * K)
  have hE_pos : 0 < (13 * K) ^ (K - 1) := Nat.pow_pos (by linarith)
  have hpow_lt : (204 * n * K) ^ ((13 * K) ^ (K - 1)) <
      2 ^ ((Nat.log 2 (204 * n * K) + 1) * (13 * K) ^ (K - 1)) := by
    have h1 := Nat.pow_lt_pow_left hlog (Nat.ne_of_gt hE_pos)
    rw [<- Nat.pow_mul] at h1
    exact h1
  have hpow_le : 2 ^ ((Nat.log 2 (204 * n * K) + 1) * (13 * K) ^ (K - 1)) <= 2 ^ n :=
    Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hcond)
  have h2n_le_Z : 2 ^ n <= (wordZ n).length := by
    rw [wordZ_length]
    have h4 : 4 <= 2 ^ n := by
      have := Nat.pow_le_pow_right (by decide : 1 <= 2) (by linarith : 2 <= n)
      linarith
    have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (by linarith)
    linarith
  have hlt : maxFactorWidthLen (wordZ n) K < (wordZ n).length :=
    lt_of_le_of_lt hup (lt_of_lt_of_le hpow_lt (le_trans hpow_le h2n_le_Z))
  exact And.intro hlt
    (width_add_one_ge_of_maxFactorWidthLen_lt (wordZ_isDyck n) (by linarith) hlt)

private theorem eight_mul_le_two_pow {L : Nat} (hL : 6 <= L) : 8 * L <= 2 ^ L := by
  induction L with
  | zero => exact absurd hL (by decide)
  | succ L' ih =>
    by_cases h6 : L' < 6
    . have hL' : L' = 5 := by linarith
      subst hL'
      decide
    . have hih := ih (not_lt.mp h6)
      rw [Nat.pow_succ, Nat.mul_comm]
      linarith

private theorem three_mul_le_two_pow_half {b : Nat} (hb : 64 <= b) : 3 * b <= 2 ^ (b / 2) := by
  have haux : forall t : Nat, 32 <= t -> 6 * t + 3 <= 2 ^ t := by
    intro t
    induction t with
    | zero => intro h0; exact absurd h0 (by decide)
    | succ t' ih =>
      intro ht
      by_cases h32 : t' < 32
      . have ht' : t' = 31 := by linarith
        subst ht'
        have h1 : 6 * (31 + 1) + 3 <= 2 ^ 8 := by decide
        have h2 : 2 ^ 8 <= 2 ^ (31 + 1) := Nat.pow_le_pow_right (by decide) (by decide)
        exact le_trans h1 h2
      . have hih := ih (not_lt.mp h32)
        rw [Nat.pow_succ, Nat.mul_comm]
        linarith
  have hdiv : 32 <= b / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  have hmod : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
  have hrem : b % 2 < 2 := Nat.mod_lt b (by decide)
  have h1 := haux (b / 2) hdiv
  linarith

/-- Explicit pure-`Nat` `Omega(log n / log log n)` width lower bound (`Eq (14)` of Chistikov &
Vyalyi 2020) for complete binary tree words `wordZ n`: for every `n >= 2 ^ 64`,
`Nat.log 2 n / (8 * Nat.log 2 (Nat.log 2 n)) <= wordWidth (wordZ n)`. -/
theorem thm4_wordZ_width_lower_bound {n : Nat} (hn : 2 ^ 64 <= n) :
    Nat.log 2 n / (8 * Nat.log 2 (Nat.log 2 n)) <= wordWidth (wordZ n) := by
  let b := Nat.log 2 n
  let L := Nat.log 2 b
  have hb64 : 64 <= b := by
    have hlog : 64 = Nat.log 2 (2 ^ 64) := (Nat.log_pow (by decide : 1 < 2) 64).symm
    rw [hlog]
    exact Nat.log_mono_right hn
  have hL6 : 6 <= L := by
    have hlog : 6 = Nat.log 2 (2 ^ 6) := (Nat.log_pow (by decide : 1 < 2) 6).symm
    rw [hlog]
    exact Nat.log_mono_right (by linarith)
  have hn18 : 18 <= n := by
    have h18 : 18 <= 2 ^ 64 := le_trans (by decide : 18 <= 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide))
    linarith
  have h2b_le_n : 2 ^ b <= n := Nat.pow_log_le_self 2 (by linarith)
  have hn_lt_2b1 : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h2L_le_b : 2 ^ L <= b := Nat.pow_log_le_self 2 (by linarith)
  have hb_lt_2L1 : b < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) b
  let K0 := b / (8 * L)
  have h8L_le_b : 8 * L <= b := le_trans (eight_mul_le_two_pow hL6) h2L_le_b
  have hK0_ge1 : 1 <= K0 := (Nat.le_div_iff_mul_le (by linarith)).mpr (by linarith)
  let K := K0 + 1
  have hK_ge2 : 2 <= K := by dsimp only [K]; linarith
  have h4LK_le_b : 4 * L * K <= b := by
    have hdiv : 8 * L * K0 <= b := Nat.mul_div_le b (8 * L)
    have hK_le : K <= 2 * K0 := by dsimp only [K]; linarith
    have h1 := Nat.mul_le_mul_left (4 * L) hK_le
    have hring : 4 * L * (2 * K0) = 8 * L * K0 := by ring
    linarith
  have h13K_lt : 13 * K < 2 ^ (L + 1) := by
    have h13_le : 13 <= 4 * L := by linarith
    have h1 := Nat.mul_le_mul_right K h13_le
    exact lt_of_le_of_lt (le_trans h1 h4LK_le_b) hb_lt_2L1
  have hE_le : (13 * K) ^ (K - 1) <= 2 ^ (b / 2) := by
    have h1 : (13 * K) ^ (K - 1) <= (2 ^ (L + 1)) ^ K := by
      have ha := Nat.pow_le_pow_left (Nat.le_of_lt h13K_lt) (K - 1)
      have hb := Nat.pow_le_pow_right (Nat.one_le_pow (L + 1) 2 (by decide)) (Nat.sub_le K 1)
      exact le_trans ha hb
    rw [<- Nat.pow_mul] at h1
    have hexp : (L + 1) * K <= b / 2 := by
      have hL1_le : L + 1 <= 2 * L := by linarith
      have hmul := Nat.mul_le_mul_right K hL1_le
      have h2mul : 2 * ((L + 1) * K) <= b := by
        have hring : 2 * (2 * L * K) = 4 * L * K := by ring
        linarith
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact h2mul)
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
  have hlog_le : Nat.log 2 (204 * n * K) + 1 <= 2 ^ (b / 2) := by
    have hK_le_b : K <= b := by
      have h1 : 1 <= 4 * L := by linarith
      have h2 := Nat.mul_le_mul_right K h1
      linarith
    have h204_lt : 204 * n * K < 2 ^ (2 * b + 9) := by
      have h204 : 204 <= 2 ^ 8 := by decide
      have hK_lt : K < 2 ^ b := lt_of_le_of_lt hK_le_b Nat.lt_two_pow_self
      have h1 : 204 * n < 2 ^ 8 * 2 ^ (b + 1) := by
        have ha := Nat.mul_le_mul_right n h204
        have hb := Nat.mul_lt_mul_of_pos_left hn_lt_2b1 (by decide : 0 < 2 ^ 8)
        exact lt_of_le_of_lt ha hb
      have h2 : 204 * n * K < 2 ^ 8 * 2 ^ (b + 1) * 2 ^ b := by
        have ha := Nat.mul_lt_mul_of_pos_right h1 (by linarith : 0 < K)
        have hpos8 : 0 < 2 ^ 8 := by decide
        have hposb : 0 < 2 ^ (b + 1) := Nat.pow_pos (by decide)
        have hb := Nat.mul_lt_mul_of_pos_left hK_lt (Nat.mul_pos hpos8 hposb)
        exact lt_trans ha hb
      have hpow : 2 ^ 8 * 2 ^ (b + 1) * 2 ^ b = 2 ^ (2 * b + 9) := by
        rw [<- Nat.pow_add, <- Nat.pow_add]
        congr 1
        ring
      rw [hpow] at h2
      exact h2
    have hlog_lt : Nat.log 2 (204 * n * K) < 2 * b + 9 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by
        have h1 : 0 < 204 * n := by linarith
        exact Nat.ne_of_gt (Nat.mul_pos h1 (by linarith)))).mpr h204_lt
    have h3b := three_mul_le_two_pow_half hb64
    linarith
  have hcond : (13 * K) ^ (K - 1) * (Nat.log 2 (204 * n * K) + 1) <= n := by
    have hmul := Nat.mul_le_mul hE_le hlog_le
    rw [<- Nat.pow_add] at hmul
    have h2half : b / 2 + b / 2 <= b := by
      have := Nat.mul_div_le b 2
      linarith
    exact le_trans hmul (le_trans (Nat.pow_le_pow_right (by decide) h2half) h2b_le_n)
  have hres := (thm4_wordZ_width_lower_bound_of_cond hn18 hK_ge2 hcond).2
  change K0 + 1 <= wordWidth (wordZ n) + 1 at hres
  exact Nat.le_of_succ_le_succ hres

end PNP.ChistikovV19WidthLowerBoundTheorem
